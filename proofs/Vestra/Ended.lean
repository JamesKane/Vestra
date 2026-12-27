import Vestra.JoinedExamples
/-
Step 12. Storage that ends while something may still view it: a temporary at the end of its statement, and what raw code
handed out, when its owner is reset or gone (§5.4, "at the call" and "disjoint results").

**A temporary `MutSpan`** that was lent to a call is no source of the result, unless the result may view what holds a view. (Here also not if it may hold
a function value, which the text does not ask.) `lapse x t` ends the temporary `t`, and wants of the type of the result `x` just that (`Ty.flat`). `lapse_ok` is why that is enough.

**Raw storage** is never taken back by the machine. But a view of it is written out as a pair: a `Span` of the owner, as the call
was given it, and the view. Whoever uses the view reads the owner first, through that `Span`. The machine stops being able to
as soon as the owner is changed, moved or gone (`touch_ends`). So by `Joined.sound` no accepted program uses an allocation after a `reset`.
-/
namespace Vestra.Stores.Joined
open Vestra (Mode conflict)

/-- What conflicts with a view and is not made through it ends it for good: the ids of views are new. -/
theorem touch_ends {L : List Tag} {l : Loc} {thr : List Nat} {k : Mode} {t : Tag} (h : near t.loc l = true) (hk : conflict k t.mode = true)
    (ht : t.id ∉ thr) : t ∉ touch L l thr k := by
  simp [touch, h, hk, ht]

namespace Ended
def b (q : StmtOf Nat) : Stmt := .base q
def ok (l : List Fn) (sigs : List Sig := []) : Bool := accepted_ l sigs && runs_ l sigs
where
  accepted_ (l : List Fn) (sigs : List Sig) : Bool := l.all (Fn.ok (prog l sigs))
  runs_ (l : List Fn) (sigs : List Sig) : Bool := match run (prog l sigs) 9 [] (l.length - 1) with | .ok _ => true | _ => false
def wrong (l : List Fn) (sigs : List Sig := []) : Bool :=
  !l.all (Fn.ok (prog l sigs)) && match run (prog l sigs) 9 [] (l.length - 1) with | .stuck => true | _ => false

/-! ## Temporaries -/

/-- `func first(_ w: read MutSpan[Int]) -> Span[Int] { Span.of(w[0]) }` -/
def first : Fn := {
  params := [⟨.view .r (.view .w .int), true, false⟩], ret := .view .r .int, by_ := [0], result := 1,
  body := b (.borrow 1 .r 0 [.star, .star]) }
/-- `var p = f(MutSpan.of(&x))`, and what `p` leads to is read. -/
def temp (e : Stmt) (use : Path) : List Stmt := [b (.int 0), b (.borrow 1 .w 0 []), b (.borrow 2 .r 1 []), .call 3 0 [2], e, b (.use .r 3 use)]
/-- A58: it views `x`, and may be kept. -/
example : ok [first, main (temp (.lapse 3 1) [.star])] := by decide
/-- Without the exemption it could not: the place of the temporary would be a source. -/
example : !accepted [first, main (temp (b (.drop 1)) [.star])] && runs [first, main (temp (b (.drop 1)) [.star])] := by decide
/-- A58, M8: `peek(MutSpan.of(&x))` views the temporary. -/
example : wrong [peek, main (temp (.lapse 3 1) [.star, .star])] := by decide
/-- `x` is a source all the same. -/
example : wrong [first, main (temp (block [.lapse 3 1, b (.use .w 0 [])]) [.star])] := by decide

/-! ## The captures of a closure -/

/-- A60, M18: a closure that captured the parameter, and is returned. Its captures are variable 3 of `reader`.
`func reader(_ w: read MutSpan[Int]) -> nonescaping () -> Int { { w[0] } }` -/
def body : Fn := {
  params := [⟨.view .w (.pair (.code 0) (.view .r (.view .w .int))), false, false⟩], ret := .int, result := 9,
  body := block [b (.use .r 0 [.star, .snd, .star, .star]), b (.int 9)] }
def reader : Fn := {
  params := [⟨.view .r (.view .w .int), true, false⟩], ret := .obj false 0, by_ := [0], result := 5,
  body := block [b (.code 1 0), b (.borrow 2 .r 0 [.star]), b (.pair 3 1 2), b (.borrow 4 .w 3 []), .hide 0 5 4] }
def kept_ (e : List Stmt) : List Fn :=
  [body, reader, main ([b (.int 0), b (.borrow 1 .w 0 []), b (.borrow 2 .r 1 []), .call 3 1 [2]] ++ e)]
example : body.core (prog (kept_ []) [{}]) && !reader.core (prog (kept_ []) [{}]) := by decide
/-- The caller has every place that is captured, and gets stuck. -/
example : wrong (kept_ [.callv false 0 4 3 []]) [{}] := by decide

/-! ## `defer` (M19). Its block is written at each exit, after the drops of what is declared below it, and before those of what is above. -/

/-- `var p = Span.of(x); defer { use(p) }; var y; e`, where `e` may use `y` (variable 2), and `p` is variable 1. -/
def deferred (e : List Stmt) : Fn := main ([b (.int 0), b (.borrow 1 .r 0 []), b (.int 2)] ++ e ++ [b (.drop 2), b (.use .r 1 [.star])])
example : ok [deferred []] := by decide
/-- `p = Span.of(y)`: the block would use it when `y` is gone. The old rules refuse that, once the order is known. -/
example : wrong [deferred [b (.borrow 3 .r 2 []), b (.store 1 [] 3)]] := by decide
/-- With the block first and the drop of `y` after it, the same program is fine. So the order has to be said. -/
example : ok [main [b (.int 0), b (.borrow 1 .r 0 []), b (.int 2), b (.borrow 3 .r 2 []), b (.store 1 [] 3), b (.use .r 1 [.star]), b (.drop 2)]] := by decide
/-- `func f(_ a: inout Int) -> Span[Int] { defer { a = 9 }; return Span.of(a) }`: the value is live while the block runs. -/
def late (e : List Stmt) : Fn := {
  params := [⟨.view .w .int, true, false⟩], ret := .view .r .int, by_ := [0], result := 1, body := block ([b (.borrow 1 .r 0 [.star])] ++ e) }
def later (e : List Stmt) : List Fn := [late e, main [b (.int 0), b (.borrow 1 .w 0 []), .call 2 0 [1], b (.use .r 2 [.star])]]
example : ok (later [b (.use .r 0 [.star])]) := by decide
example : wrong (later [b (.use .w 0 [.star])]) := by decide
/-- `let g = lock(); defer { release(g) }`, with an early exit: `g` is given back once, on both ways. Not if the body gave it back. -/
def guarded (e : Stmt) : List Fn := [main [b (.lin 0), .scope (block [.ite (.exit 0) .skip, e]), b (.consume 0)]]
example : ok (guarded .skip) := by decide
example : !accepted (guarded (b (.consume 0))) := by decide

/-! ## Raw storage. An arena is an integer here: to change it is a `reset`. -/

/-- A `MutSpan[Int]` from an arena, given as `o`. -/
abbrev Alloc (o : Ty := .int) : Ty := .pair (.view .r o) (.view .w .int)
/-- `x[0] = 1`. -/
def use_ (x : Nat) (o : Path := []) : Stmt := .seq (b (.use .r x (.fst :: .star :: o))) (b (.use .w x [.snd, .star]))
def lend (x y : Nat) : Stmt := b (.borrow x .r y [])
def reset (x : Nat) : Stmt := b (.use .w x [])

/-- `@disjoint func alloc(self: read Arena) -> MutSpan[Int]` -/
def take_ : Fn := {
  params := [⟨.view .r .int, true, false⟩], ret := Alloc, by_ := [0], disjoint := true, result := 3,
  body := block [.raw 1 .w, b (.copy 2 0 []), b (.pair 3 2 1)] }
def two : List Stmt := [b (.int 0), lend 1 0, .call 2 0 [1], lend 3 0, .call 4 0 [3], use_ 2, use_ 4, use_ 2]
example : ok [take_, main (two ++ [reset 0])] := by decide
/-- After a `reset`. The former `alloc` of `Vestra/JoinedExamples.lean` was refused here too, but ran. -/
example : wrong [take_, main (two ++ [reset 0, use_ 2])] := by decide
example : let p := [alloc, main (twice ++ [reset 0, b (.use .w 2 [.star])])]; !accepted p && runs p := by decide
/-- §5.4: a `@disjoint` function lists something. Without that its caller is accepted, and gets stuck. -/
def loose : Fn := { take_ with by_ := [] }
example : (main (two ++ [reset 0, use_ 2])).ok (prog [loose]) && wrong [loose, main (two ++ [reset 0, use_ 2])] := by decide
/-- And that is refused in the body, not only by `disjointOk`. -/
example : !loose.core (prog [loose]) := by decide
/-- An unattached view needs a source: an allocation from the function's own arena is not returned. -/
def own : Fn := { take_ with body := block [b (.int 4), .raw 1 .w, b (.borrow 2 .r 4 []), b (.pair 3 2 1)] }
example : !own.core (prog [own]) && wrong [own, main (two.take 3 ++ [use_ 2])] := by decide
/-- A56, H9: the arena is behind a `MutSpan`, which is lent `read`. While the allocation lives it is not even read.
Its `Span` is of the `MutSpan`, so that to use it is to come by that. -/
def far : Fn := { take_ with params := [⟨.view .r (.view .w .int), true, false⟩], ret := Alloc (.view .w .int) }
def through (e : Stmt) : List Fn := [far, main [b (.int 0), b (.borrow 1 .w 0 []), lend 2 1, .call 3 0 [2], use_ 3 [.star], e, use_ 3 [.star]]]
example : ok (through .skip) := by decide
example : wrong (through (b (.use .r 0 []))) := by decide
/-- The same, with a `Span` of the arena itself, reached by the `MutSpan`. That is changed through the `MutSpan`. -/
def deep : Fn := { far with ret := Alloc, body := block [.raw 1 .w, b (.borrow 2 .r 0 [.star, .star]), b (.pair 3 2 1)] }
def through_ (e : Stmt) : List Fn := [deep, main [b (.int 0), b (.borrow 1 .w 0 []), lend 2 1, .call 3 0 [2], use_ 3, e, use_ 3]]
example : ok (through_ .skip) := by decide
example : wrong (through_ (b (.use .w 1 [.star]))) := by decide
/-- Reading *through* the `MutSpan` while the allocation lives is refused by SPEC.md §5.4, and accepted here. With new storage that is harmless. -/
example : ok (through_ (b (.use .r 1 [.star]))) := by decide
/-- But the text also allows a result that lies in the storage under the `MutSpan`. A view made through it stands for one here: with the
same read in between, its next use gets stuck. So the text needs the rule, and the models do not see why. -/
def under (e : Stmt) : List Fn := [main [b (.int 0), b (.borrow 1 .w 0 []), b (.borrow 2 .w 1 [.star]), b (.use .w 2 [.star]), e, b (.use .w 2 [.star])]]
example : ok (under .skip) := by decide
example : wrong (under (b (.use .r 1 [.star]))) := by decide
/-- An allocation is not put where the caller sees it. §5.4, "storing a view". -/
def leak : Fn := {
  params := [⟨.view .w (.opt Alloc), true, false⟩, ⟨.view .r .int, true, false⟩], ret := .int, result := 9,
  body := block [.raw 2 .w, b (.copy 3 1 []), b (.pair 4 3 2), b (.put 0 [.star] 4), b (.int 9)] }
example : !leak.core (prog [leak]) := by decide
example : wrong [leak, main [b (.int 0), b (.nil 1 Alloc), b (.borrow 2 .w 1 []), lend 3 0, .call 4 0 [2, 3], reset 0, b (.take 5 1 []), b (.unwrap 6 5), use_ 6]] := by decide

end Ended
end Vestra.Stores.Joined
