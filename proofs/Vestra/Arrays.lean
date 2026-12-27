import Vestra.JoinedExamples
/-
Step 11. Fixed arrays, with constant and run-time indices (§5.3 rule 4, §5.7).

`[n]T` is written out as a struct of its first element and the rest, so an element at a constant index is
an ordinary place, and what is proved of places holds of it.

A run-time index is a choice between the elements: `a[i] = v` runs as one of `a[0] = v`, `a[1] = v` and so
on, and is checked as an `if` with a branch for each. So whatever a statement may do to one element, it is
taken to have done to all. That alone is more generous than §5.7 with what is known to be `nil`: if every
element is, `a[i]` is. `forget` gives that up, before and after.

The index is chosen anew at each use, so two uses of one `i` are not known to be the same element. There is no
trap for an index out of range of an array; one more way to stop would change nothing.

**A span** of `n` elements is written out as a struct of `n` views, one of each. `split` borrows each of them again, and makes two structs
of them; of a temporary it moves them out, so that the pieces do not hold the span (§5.3 rule 5). `next` moves them out of the sequence.
So a program is written out once for each length that its spans may have, and at an index out of range it stops. All the elements reached
through one span overlap in the text, though not here: `claim` has the checker take one for all.

Loops over arrays are not here, nor a span that has another length each time round a loop.
-/
namespace Vestra.Stores.Joined
open Vestra (Mode)

/-- `[n]T`, for `n` from 1. -/
def arr : Nat → Ty → Ty
  | 0, t | 1, t => t
  | n + 2, t => .pair t (arr (n + 1) t)

/-- The way to element `k` of `n`. -/
def elem : Nat → Nat → Path
  | 0, _ | 1, _ => []
  | _ + 2, 0 => [.fst]
  | n + 2, k + 1 => .snd :: elem (n + 1) k

/-- An index: a constant, or known only when the program runs. -/
inductive Ix | const (n k : Nat) | any (n : Nat)
  | at_ (n k : Nat) | some_ (n : Nat)                 -- the same, in a span of `n`
  deriving Repr

/-- A path with indices in it. -/
abbrev IPath := List (Step ⊕ Ix)

/-- The places that it may lead to. -/
def ways : IPath → List Path
  | [] => [[]]
  | .inl s :: p => (ways p).map (s :: ·)
  | .inr (.const n k) :: p => if k < max n 1 then (ways p).map (elem n k ++ ·) else []
  | .inr (.any n) :: p => (List.range (max n 1)).flatMap fun k => (ways p).map (elem n k ++ ·)
  | .inr (.at_ n k) :: p => if k < n then (ways p).map (elem n k ++ .star :: ·) else []
  | .inr (.some_ n) :: p => (List.range n).flatMap fun k => (ways p).map (elem n k ++ .star :: ·)

/-- The same path, to all elements of each span on the way. -/
def wide : IPath → IPath
  | .inr (.at_ n _) :: p => .inr (.some_ n) :: wide p
  | s :: p => s :: wide p
  | [] => []

/-- One of these. -/
def oneOf (f : Path → Stmt) : List Path → Stmt
  | [] => .panic
  | [p] => f p
  | p :: ps => .ite (f p) (oneOf f ps)

def forgetAll (y : Nat) (ps : List Path) : Stmt := block (ps.map (.forget y ·))
def claimAll (k : Mode) (y : Nat) (ps : List Path) : Stmt := block (ps.map (.claim k y ·))

/-- A statement `f` that uses `y.p` as `k`. With one place to go to and no span on the way, it is that statement. -/
def at_place (k : Mode) (y : Nat) (p : IPath) (f : Path → Stmt) : Stmt := match ways p, ways (wide p) with
  | [q], [_] => f q
  | [q], all => .seq (claimAll k y (all.filter (· != q))) (f q)
  | ps, all => block [claimAll k y all, oneOf f ps, if k = .w then forgetAll y all else .skip]
def reads (y : Nat) (p : IPath) (f : Path → StmtOf Nat) : Stmt := at_place .r y p (.base <| f ·)
def writes (y : Nat) (p : IPath) (f : Path → StmtOf Nat) : Stmt := at_place .w y p (.base <| f ·)
/-- `if y.p == nil {a} else {b}`. At a run-time index nothing is learnt from it, and either way may be taken. -/
def ifNilAt (y : Nat) (p : IPath) (a b : Stmt) : Stmt := match ways p with
  | [q] => .seq (claimAll .r y ((ways (wide p)).filter (· != q))) (.ifNil y q a b)
  | ps => block [claimAll .r y (ways (wide p)), oneOf (.ifNil y · .skip .skip) ps, .ite a b]

/-! ## Spans -/

/-- `Span[t]` or `MutSpan[t]` of `n`. An empty one is an integer, that nothing reads. -/
def span (m : Mode) (n : Nat) (t : Ty) : Ty := if n = 0 then .int else arr n (.view m t)

/-- `var x = [ys...]`, moved. It uses the names from `u` on, as those below do. -/
def tuple (x u : Nat) : List Nat → List Stmt
  | [] => [.base (.int x)]
  | [y] => [.base (.move x y)]
  | [y, z] => [.base (.pair x y z)]
  | y :: ys => tuple u (u + 1) ys ++ [.base (.pair x y u)]

/-- `var x` = views of these places of `y`, together. -/
def views (x u : Nat) (k : Mode) (y : Nat) (ps : List Path) : Stmt :=
  block ((List.range ps.length).zipWith (fun i p => .base (.borrow (u + i) k y p)) ps ++
    tuple x (u + ps.length) ((List.range ps.length).map (u + ·)))

/-- `y.p.span()` or `y.p.mutSpan()`, of an array of `n`, at `y.p`. -/
def spanOf (x u : Nat) (k : Mode) (y : Nat) (n : Nat) (p : Path) : Stmt := views x u k y ((List.range n).map (p ++ elem n ·))
/-- `Span.of(y.p[0..<n])`: again, of the span of `n` at `y.p`. -/
def respan (x u : Nat) (k : Mode) (y : Nat) (n : Nat) (p : Path) : Stmt := views x u k y ((List.range n).map (p ++ elem n · ++ [.star]))
/-- `var x = y.p.split(at: i)`, a struct of the two. -/
def split (x u y n i : Nat) (p : Path) : Stmt :=
  let e := (List.range n).map (p ++ elem n · ++ [.star])
  block [views u (u + 2) .w y (e.take i), views (u + 1) (u + 2 + 2 * n) .w y (e.drop i), .base (.pair x u (u + 1))]
/-- `var (l, r) = y`, a span of `n` parted after `i`. This is `split` of a temporary, and `next`. -/
def part (l r u y n i : Nat) : Stmt :=
  if i = 0 then block [.base (.int l), .base (.move r y)] else if n ≤ i then block [.base (.int r), .base (.move l y)] else
  let from_ j := if j = 0 then y else u + 2 * j
  let heads := (List.range i).map (u + 2 * · + 1)
  block ((List.range i).map (fun j => .base (.unpack (from_ j) (u + 2 * j + 1) (if j + 1 = i then r else from_ (j + 1)))) ++ tuple l (u + 2 * n + 2) heads)

/-! ## The rules of the text, for these -/

theorem arr_at {n k t} (h : k < max n 1) (p : Path) : (arr n t).at_ (elem n k ++ p) = t.at_ p := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => cases n with
    | zero => rfl
    | succ n => cases k with
      | zero => rfl
      | succ k => exact ih (by omega)

/-- §5.3 rule 4: elements at different constants do not overlap, nor does anything in them. -/
theorem elem_apart {n i j} (hi : i < n) (hj : j < n) (h : i ≠ j) (p q : Path) : overlap (elem n i ++ p) (elem n j ++ q) = false := by
  induction n generalizing i j with
  | zero => omega
  | succ n ih => cases n with
    | zero => omega
    | succ n => cases i with
      | zero => cases j with
        | zero => omega
        | succ j => simp [elem, overlap, List.isPrefixOf]
      | succ i => cases j with
        | zero => simp [elem, overlap, List.isPrefixOf]
        | succ j =>
          have := ih (i := i) (j := j) (by omega) (by omega) (by omega)
          simpa [elem, overlap, List.isPrefixOf] using this

/-- §5.3 rule 5: no element of one piece of a span overlaps one of the other. -/
theorem split_apart {n i j k} (hj : j < i) (hk : i ≤ k) (hn : k < n) (p q r : Path) :
    overlap (r ++ (elem n j ++ .star :: p)) (r ++ (elem n k ++ .star :: q)) = false := by
  induction r with
  | nil => exact elem_apart (by omega) hn (by omega) _ _
  | cons s r ih => simpa [overlap, List.isPrefixOf] using ih

/-- After a `claim`, no view is left that it conflicts with. -/
theorem claim_spoils {P : Prog} {ns c k y p L} (h : check P ns c (.claim k y p) = some L) :
    ∃ d, L = [some d] ∧ ∀ z e, c z = some e → hit e (1, y) p k → ∃ f, d z = some f ∧ f.spoiled = true := by
  simp only [check, Option.some.injEq] at h
  refine ⟨_, h.symm, fun z e he hh => ?_⟩
  exact ⟨{ e with spoiled := e.spoiled || hit e (1, y) p k, nils := _ }, by unfold access; rw [he]; rfl, by simp [hh]⟩

/-- A run-time index may lead to each of the elements. -/
theorem any_ways {n k} (h : k < n) (p : IPath) {q} (hq : q ∈ ways p) : elem n k ++ q ∈ ways (.inr (.any n) :: p) := by
  simp only [ways, List.mem_flatMap, List.mem_range, List.mem_map]
  exact ⟨k, by omega, q, hq, rfl⟩

/-- **A statement at a run-time index is accepted only if it is at each element**, and what is known after it
allows for each. -/
theorem oneOf_each {P : Prog} {ns c f} : ∀ {ps L}, Within ns c → (∀ p, ∀ y ∈ sets (f p), y ∈ ns) → check P ns c (oneOf f ps) = some L →
    ∀ p ∈ ps, ∃ M, check P ns c (f p) = some M ∧ LeL M L := by
  letI := P.known
  intro ps
  induction ps with
  | nil => intro L _ _ _ p hp; cases hp
  | cons a ps ih =>
    intro L W hs h p hp
    cases ps with
    | nil => simp only [List.mem_singleton] at hp; subst hp; exact ⟨L, h, .refl L⟩
    | cons b ps =>
      have so : ∀ qs : List Path, ∀ y ∈ sets (oneOf f qs), y ∈ ns := by
        intro qs
        induction qs with
        | nil => intro y hy; cases hy
        | cons q qs iq => cases qs with
          | nil => exact hs q
          | cons r qs => intro y hy; exact (List.mem_append.1 hy).elim (hs q y) (iq y)
      simp only [oneOf, check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨M, h1, N, h2, h3⟩ := h
      have J := joins_ok (within_check W (hs a) h1) (within_check W (so (b :: ps)) h2) h3
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨M, h1, J.1⟩
      · obtain ⟨K, k1, k2⟩ := ih W hs h2 p hp
        refine ⟨K, k1, fun k c hc => ?_⟩
        obtain ⟨c', a1, l1⟩ := k2 k c hc
        obtain ⟨c'', a2, l2⟩ := J.2 k c' a1
        exact ⟨c'', a2, fun y => (l1 y).trans (l2 y)⟩

/-! ## Examples -/
namespace Arrays

def at0 (k : Nat) : IPath := [.inr (.const 3 k)]
def ati : IPath := [.inr (.any 3)]
/-- `var a = [1, 1, 1]` in variable 0, and `[nil, nil, nil]`. -/
def ints : List Stmt := [.base (.int 1), .base (.int 2), .base (.int 3), .base (.pair 4 2 3), .base (.pair 0 1 4)]
def nils : List Stmt := [.base (.nil 1 .lin), .base (.nil 2 .lin), .base (.nil 3 .lin), .base (.pair 4 2 3), .base (.pair 0 1 4)]
def view (x : Nat) (p : IPath) : Stmt := writes 0 p (.borrow x .w 0 ·)
def change (x : Nat) : Stmt := .base (.use .w x [.star])
/-- Refused, and some choices make it go wrong. -/
def bad (b : List Stmt) (picks : List Bool) : Bool := !accepted [main b] && gets_stuck [main b] picks
def good (b : List Stmt) (picks : List Bool) : Bool := accepted [main b] && runs [main b] picks

/-- `MutSpan.of(&a[0])` and `MutSpan.of(&a[1])`, by turns. -/
example : good (ints ++ [view 5 (at0 0), view 6 (at0 1), change 5, change 6, change 5]) [] := by decide
/-- The second at `a[i]`, which may be `a[0]`. -/
example : bad (ints ++ [view 5 (at0 0), view 6 ati, change 6, change 5]) [true] := by decide
/-- `table[i].put(guard); table[0] = nil` (A16). -/
example : bad (nils ++ [.base (.lin 5), writes 0 ati (.put 0 · 5), .base (.nil 6 .lin), writes 0 (at0 0) (.store 0 · 6)]) [true] := by decide
/-- `table[0].put(guard); table[1] = nil`. -/
example : good (nils ++ [.base (.lin 5), writes 0 (at0 0) (.put 0 · 5), .base (.nil 6 .lin), writes 0 (at0 1) (.store 0 · 6),
  writes 0 (at0 0) (.take 7 0 ·), .base (.unwrap 8 7), .base (.consume 8)]) [] := by decide
/-- `table[i] = nil`, where all three are nil: harmless, and refused, as the text says. Without `forget` it would pass. -/
example : let s := fun p => StmtOf.store 0 p 5
    !accepted [main (nils ++ [.base (.nil 5 .lin), writes 0 ati s])] && good (nils ++ [.base (.nil 5 .lin), reads 0 ati s]) [true] := by decide
/-- `if table[i] == nil { table[i] = nil }`: the index may have changed. -/
example : bad (nils ++ [.base (.lin 9), writes 0 (at0 0) (.put 0 · 9),
  ifNilAt 0 ati (block [.base (.nil 5 .lin), writes 0 ati (.store 0 · 5)]) .skip]) [false, true, true, true] := by decide

/-! Spans. The array is variable 0, and its span 10. -/
def sliced : List Stmt := ints ++ [spanOf 10 100 .w 0 3 []]
def s (n k : Nat) : IPath := [.inr (.at_ n k)]
def add (y : Nat) (p : IPath) : Stmt := writes y p (.use .w y ·)
def lft (n k : Nat) : IPath := .inl .fst :: s n k
def rgt (n k : Nat) : IPath := .inl .snd :: s n k
def drops (xs : List Nat) : List Stmt := xs.map (.base <| .drop ·)
/-- The four ways to `split(at: i)`. -/
def splits (f : Nat → List Stmt) : Stmt := .ite (block (f 0)) (.ite (block (f 1)) (.ite (block (f 2)) (block (f 3))))

/-- N4: the array is free again after its span. -/
example : good (sliced ++ [add 10 (s 3 2), add 0 (at0 1)]) [] := by decide
/-- N3: and not before. -/
example : bad (sliced ++ [add 0 (at0 1), add 10 (s 3 1)]) [] := by decide
/-- N5: `&s[0]` and `&s[1]`. Harmless, and refused, as the text says. Without `claim` it would pass. -/
example : let b y := [writes 10 (s 3 0) (.borrow 5 .w 10 ·), y, change 5]
    !accepted [main (sliced ++ b (writes 10 (s 3 1) (.borrow 6 .w 10 ·)))] &&
    good (sliced ++ b (.base (.borrow 6 .w 10 (elem 3 1 ++ [.star])))) [] := by decide
/-- N6, for each `i`: both pieces, by turns, and then the span. An index out of range stops the program. -/
example : let p := sliced ++ [splits fun i => [split 20 200 10 3 i [], add 20 (lft i 0), add 20 (rgt (3 - i) 0), add 20 (lft i 0)] ++ drops [20], add 10 (s 3 0)]
    accepted [main p] && runs [main p] [false, true] && runs [main p] [false, false, true] := by decide
/-- A27: the span between the pieces. -/
example : bad (sliced ++ [splits fun i => [split 20 200 10 3 i [], add 10 (s 3 0), add 20 (lft i 0)] ++ drops [20]]) [false, true] := by decide
/-- N7: `var (l, r) = a.mutSpan().split(at: 1)`. The pieces hold the array, and no span. -/
example : good (sliced ++ [part 20 21 200 10 3 1, add 20 (s 1 0), add 21 (s 2 1), add 20 (s 1 0), add 0 (at0 1)]) [] := by decide
/-- N7c. -/
example : bad (sliced ++ [part 20 21 200 10 3 1, add 0 (at0 0), add 20 (s 1 0)]) [] := by decide

/-- `func fill(_ s: sink MutSpan[Int]) { if s.count > 0 { let (l, r) = s.split(at: 1); fill(r); l[0] = 1 } }`, for a span of `n`,
which calls that for `n - 1`. -/
def fill (n : Nat) : Fn := {
  params := [⟨span .w n .int, false, false⟩], ret := .int, result := 9,
  body := if n = 0 then .base (.int 9) else block [part 1 2 200 0 n 1, .call 3 (n - 1) [2], add 1 (s 1 0), .base (.int 9)] }
def fills : List Fn := (List.range 4).map fill
set_option maxRecDepth 4000 in
example : let p := fills ++ [main (sliced ++ [split 20 200 10 3 1 [], .base (.unpack 20 21 22), .call 23 2 [22], add 21 (s 1 0), .call 24 3 [10], add 0 (at0 2)])]
    accepted p && runs p := by decide

/-- `func tail(_ s: inout MutSpan[Int]) -> MutSpan[Int]`, which gives a piece. It holds the span. -/
def tail : Fn := {
  params := [⟨.view .w (span .w 3 .int), true, false⟩], ret := span .w 2 .int, by_ := [0], result := 2,
  body := block [split 1 200 0 3 1 [.star], .base (.unpack 1 3 2)] }
def tailed (b : Stmt) : List Fn := [tail, main (sliced ++ [.base (.borrow 11 .w 10 []), .call 12 0 [11], b, add 12 (s 2 1), add 10 (s 3 0)])]
example : accepted (tailed .skip) && runs (tailed .skip) := by decide
example : !accepted (tailed (add 0 (at0 2))) && gets_stuck (tailed (add 0 (at0 2))) := by decide

end Arrays
end Vestra.Stores.Joined
