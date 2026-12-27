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
trap for an index out of range; one more way to stop would change nothing. Loops, and spans of more than one element, are
not here.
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
  deriving Repr

/-- A path with indices in it. -/
abbrev IPath := List (Step ⊕ Ix)

/-- The places that it may lead to. -/
def ways : IPath → List Path
  | [] => [[]]
  | .inl s :: p => (ways p).map (s :: ·)
  | .inr (.const n k) :: p => if k < max n 1 then (ways p).map (elem n k ++ ·) else []
  | .inr (.any n) :: p => (List.range (max n 1)).flatMap fun k => (ways p).map (elem n k ++ ·)

/-- One of these. -/
def oneOf (f : Path → Stmt) : List Path → Stmt
  | [] => .panic
  | [p] => f p
  | p :: ps => .ite (f p) (oneOf f ps)

def forgetAll (y : Nat) (ps : List Path) : Stmt := block (ps.map (.forget y ·))

/-- A statement that reads `y.p`, and one that writes it. With one place to go to, it is that statement. -/
def reads (p : IPath) (f : Path → StmtOf Nat) : Stmt := oneOf (.base <| f ·) (ways p)
def writes (y : Nat) (p : IPath) (f : Path → StmtOf Nat) : Stmt := match ways p with
  | [q] => .base (f q)
  | ps => block [forgetAll y ps, oneOf (.base <| f ·) ps, forgetAll y ps]
/-- `if y.p == nil {a} else {b}`. At a run-time index nothing is learnt from it, and either way may be taken. -/
def ifNilAt (y : Nat) (p : IPath) (a b : Stmt) : Stmt := match ways p with
  | [q] => .ifNil y q a b
  | ps => .seq (oneOf (.ifNil y · .skip .skip) ps) (.ite a b)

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
    !accepted [main (nils ++ [.base (.nil 5 .lin), writes 0 ati s])] && good (nils ++ [.base (.nil 5 .lin), reads ati s]) [true] := by decide
/-- `if table[i] == nil { table[i] = nil }`: the index may have changed. -/
example : bad (nils ++ [.base (.lin 9), writes 0 (at0 0) (.put 0 · 9),
  ifNilAt 0 ati (block [.base (.nil 5 .lin), writes 0 ati (.store 0 · 5)]) .skip]) [false, true, true, true] := by decide

end Arrays
end Vestra.Stores.Joined
