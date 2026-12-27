import Vestra.JoinedProof
/- Both sides of the line for `Vestra/Joined.lean`. Each refused program is run all the same. -/
namespace Vestra.Stores.Joined
open Vestra (Mode)

def prog (l : List Fn) (sigs : List Sig := []) : Prog := { fn := fun i => l[i]?, sig := fun k => sigs[k]? }
def accepted (l : List Fn) : Bool := l.all (Fn.ok (prog l))
/-- Runs the last function, with these choices. -/
def ran (l : List Fn) (picks : List Bool) : Res St := run (prog l) 9 picks (l.length - 1)
def runs (l : List Fn) (picks : List Bool := []) : Bool := match ran l picks with | .ok _ => true | _ => false
def gets_stuck (l : List Fn) (picks : List Bool := []) : Bool := match ran l picks with | .stuck => true | _ => false

def main (body : List Stmt) : Fn := { params := [], ret := .int, body := block (body ++ [.base (.int 99)]), result := 99 }

/-- A struct of a `Span`, and a `MutSpan` of a slot that the `Span` would fit. -/
abbrev Route : Ty := .pair (.view .r .int) (.view .w (.view .r .int))

/-- H8: `p.m[0] = copy p.r`, for a parameter `p` that holds both. -/
def plant : Fn := {
  params := [⟨Route, false, false⟩], ret := .int, result := 2,
  body := block [.base (.copy 1 0 [.fst]), .base (.store 0 [.snd, .star] 1), .base (.int 2)] }
/-- The caller then changes what the slot has come to view, and uses the slot. -/
def planted : List Stmt := [.base (.int 0), .base (.int 1), .base (.borrow 2 .r 1 []), .base (.borrow 3 .r 0 []),
  .base (.borrow 4 .w 2 []), .base (.pair 5 3 4), .call 6 0 [5], .base (.use .w 0 []), .base (.use .r 2 [.star])]
example : !accepted [plant, main planted] && gets_stuck [plant, main planted] := by decide
/-- The caller is not at fault: by itself it is accepted. -/
example : (main planted).ok (prog [plant, main planted]) := by decide

/-- The other way round is legal: `p.r` takes what is behind `p.m`, and is returned. -/
def advance : Fn := {
  params := [⟨Route, false, false⟩], ret := .view .r .int, by_ := [0], result := 2,
  body := block [.base (.move 3 0), .base (.copy 1 3 [.snd, .star]), .base (.store 3 [.fst] 1), .base (.copy 2 3 [.fst])] }
def advanced : List Stmt := planted.take 6 ++ [.call 6 0 [5], .base (.use .r 6 [.star])]
example : accepted [advance, main advanced] && runs [advance, main advanced] := by decide
/-- Without the `move` it assigns a `sink` parameter: harmless here, but §5.7 refuses it. -/
example : let f := { advance with body := block [.base (.copy 1 0 [.snd, .star]), .base (.store 0 [.fst] 1), .base (.copy 2 0 [.fst])] }
    !f.declared && f.core (prog []) && runs [f, main advanced] := by decide
/-- `@disjoint` on a result that holds no view, and with nothing listed. -/
example : !{ main [] with disjoint := true }.disjointOk && !{ advance with disjoint := true, by_ := [] }.disjointOk := by decide

/-- H9: a `@disjoint` result that reaches a `MutSpan`. The caller reads what the `MutSpan` views. -/
def peek : Fn := {
  params := [⟨.view .r (.view .w .int), true, false⟩], ret := .view .r (.view .w .int), by_ := [0],
  disjoint := true, result := 0, body := block [] }
def peeked (between : List Stmt) : List Stmt := [.base (.int 0), .base (.borrow 1 .w 0 []), .base (.borrow 2 .r 1 []),
  .call 3 0 [2]] ++ between ++ [.base (.use .r 3 [.star, .star])]
example : accepted [peek, main (peeked [])] && runs [peek, main (peeked [])] := by decide
example : let p := [peek, main (peeked [.base (.use .r 0 [])])]; !accepted p && gets_stuck p := by decide

/-- A view of a field, through an `inout` parameter: the result names what the caller lent. -/
def field : Fn := {
  params := [⟨.view .w (.pair .int .int), true, false⟩], ret := .view .w .int, by_ := [0], result := 1,
  body := block [.base (.borrow 1 .w 0 [.star, .fst])] }
def fielded (between : List Stmt) : List Stmt := [.base (.int 0), .base (.int 1), .base (.pair 2 0 1),
  .base (.borrow 3 .w 2 []), .call 4 0 [3]] ++ between ++ [.base (.use .w 4 [.star]), .base (.use .r 2 [.fst])]
example : accepted [field, main (fielded [])] && runs [field, main (fielded [])] := by decide
example : let p := [field, main (fielded [.base (.use .r 2 [.fst])])]; !accepted p && gets_stuck p := by decide

/-- A callee fills a slot through a view, and the caller takes the linear value out. -/
def fill : Fn := {
  params := [⟨.view .w (.opt .lin), true, false⟩, ⟨.lin, false, false⟩], ret := .int, result := 2,
  body := block [.base (.put 0 [.star] 1), .base (.int 2)] }
def filled : List Stmt := [.base (.nil 0 .lin), .base (.lin 1), .base (.borrow 2 .w 0 []), .call 3 0 [2, 1],
  .base (.take 4 0 []), .base (.unwrap 5 4), .base (.consume 5)]
example : accepted [fill, main filled] && runs [fill, main filled] := by decide
/-- The caller may not then forget the slot: a call that may write ends what was known to be nil. -/
example : let p := [fill, main (filled.take 4)]; !accepted p && gets_stuck p := by decide

/-- An allocator, and H1: a source beside a view made from it. Two allocations live together. -/
def alloc : Fn := {
  params := [⟨.view .r .int, true, false⟩], ret := .view .w .int, by_ := [0], disjoint := true,
  body := .raw 1 .w, result := 1 }
def twice : List Stmt := [.base (.int 0), .base (.borrow 1 .r 0 []), .call 2 0 [1], .base (.borrow 3 .r 0 []), .call 4 0 [3],
  .base (.use .w 2 [.star]), .base (.use .w 4 [.star]), .base (.use .w 2 [.star])]
example : accepted [alloc, main twice] && runs [alloc, main twice] := by decide

/-! ## Branches and loops -/

/-- A view holds `x` or `y`, by the way taken. Changing either ends it. -/
def either (z : Nat) : List Stmt := [.base (.int 0), .base (.int 1),
  .ite (block [.base (.borrow 2 .r 0 [])]) (block [.base (.borrow 2 .r 1 [])]), .base (.use .w z []), .base (.use .r 2 [.star])]
example : !accepted [main (either 0)] && gets_stuck [main (either 0)] [true] && runs [main (either 0)] [false] := by decide
example : !accepted [main (either 1)] && gets_stuck [main (either 1)] [false] && runs [main (either 1)] [true] := by decide

/-- A linear value that one way uses up, the other must too. -/
def oneway (other : List Stmt) : List Stmt := [.base (.lin 0), .ite (.base (.consume 0)) (block other)]
example : accepted [main (oneway [.base (.consume 0)])] := by decide
example : !accepted [main (oneway [])] && gets_stuck [main (oneway [])] [false] := by decide

/-- What is nil needs no more care, and the other way takes the value out. -/
def asked (none_ : List Stmt) : List Stmt := [.base (.nil 0 .lin), .base (.lin 1), .ite (.base (.put 0 [] 1)) (.base (.consume 1)),
  .ifNil 0 [] (block none_) (block [.base (.unwrap 2 0), .base (.consume 2)])]
example : accepted [main (asked [.base (.drop 0)])] && runs [main (asked [.base (.drop 0)])] [true]
    && runs [main (asked [.base (.drop 0)])] [false] := by decide

/-- A loop: the view that a round leaves behind is one the next round must allow for. -/
def round (z : Nat) : List Stmt := [.base (.int 0), .base (.int 1), .base (.borrow 2 .r 0 []),
  .loop (block [.base (.use .w z []), .base (.use .r 2 [.star]), .base (.borrow 3 .r 1 []), .base (.store 2 [] 3)])]
/-- The first round is right, and the second is not. -/
example : !accepted [main (round 1)] && runs [main (round 1)] [true] && gets_stuck [main (round 1)] [true, true] := by decide
/-- Moved out in a loop. -/
def again (rest : List Stmt) : List Stmt := [.base (.lin 0), .loop (block (.base (.consume 0) :: rest)), .base (.consume 0)]
example : !accepted [main (again [])] && gets_stuck [main (again [])] [true] := by decide
example : let p := [main (again [.base (.lin 1), .base (.store 0 [] 1)])]; accepted p && runs p [true, true, true] := by decide

/-- A function that calls itself in a loop, and stores through its parameter. -/
def deep : Fn := {
  params := [⟨.view .w .int, true, false⟩], ret := .int, result := 1,
  body := block [.loop (block [.base (.borrow 2 .w 0 [.star]), .call 3 0 [2], .base (.drop 3)]), .base (.use .w 0 [.star]), .base (.int 1)] }
def deeply : List Stmt := [.base (.int 0), .base (.borrow 1 .w 0 []), .call 2 0 [1], .base (.use .r 0 [])]
example : accepted [deep, main deeply] && runs [deep, main deeply] [true, true, false, true] := by decide

/-! ## Leaving early -/

/-- `if x != nil { return }`: after it, `x` is known to be nil, and needs no more care. -/
def early (out : List Stmt) : Fn := {
  params := [⟨.opt .lin, false, false⟩], ret := .int, result := 3,
  body := .scope (block [.ifNil 0 [] .skip (block ([.base (.unwrap 1 0), .base (.consume 1), .base (.int 3)] ++ out)),
    .base (.drop 0), .base (.int 3)]) }
def tries (v : List Stmt) : List Stmt := v ++ [.call 2 0 [0]]
example : let p := [early [.exit 0], main (tries [.base (.nil 0 .lin)])]; accepted p && runs p := by decide
/-- Without the `return`, both ways go on, and `x` may still hold something. -/
example : (early []).ok (prog []) = false := by decide

/-- `break` with a view that the next round would have ended. -/
def breaks (k : Nat) : List Stmt := [.base (.int 0), .base (.int 1), .base (.borrow 2 .r 0 []),
  while_ (block [.base (.use .w 1 []), .base (.use .r 2 [.star]), .base (.borrow 3 .r 1 []), .base (.store 2 [] 3), .exit k]),
  .base (.use .r 2 [.star])]
example : accepted [main (breaks 1)] && runs [main (breaks 1)] [true, true] := by decide
/-- With `continue` there is a next round. -/
example : !accepted [main (breaks 0)] && gets_stuck [main (breaks 0)] [true, true] := by decide
/-- What `break` leaves behind counts after the loop. -/
def left (z : Nat) : List Stmt := breaks 1 ++ [.base (.use .w z []), .base (.use .r 2 [.star])]
example : !accepted [main (left 1)] && gets_stuck [main (left 1)] [true] && runs [main (left 1)] := by decide
example : !accepted [main (left 0)] && runs [main (left 0)] [true] && gets_stuck [main (left 0)] := by decide

/-- A `return` may not leave a linear value behind. -/
def leaves (more : List Stmt) : Fn := {
  params := [⟨.lin, false, false⟩], ret := .int, result := 1,
  body := .scope (block [.ite (block (more ++ [.base (.int 1), .exit 0])) .skip, .base (.consume 0), .base (.int 1)]) }
example : (leaves [.base (.consume 0)]).ok (prog []) && !(leaves []).ok (prog []) := by decide
/-- An exit that nothing catches. -/
example : !accepted [main [.exit 0]] && gets_stuck [main [.exit 0]] := by decide

/-! ## Closures -/

/-- `() -> Int`; the same, `@shareable`; the same, `linear`; and one that takes the first. -/
def sigs : List Sig := [{}, { how := some .r }, { how := none }, { params := [⟨.view .w (.obj false 0), false, false⟩] },
  { params := [⟨.view .r .int, false, false⟩], ret := .view .r .int, by_ := [0] }]
def fine (l : List Fn) (picks : List Bool := []) : Bool :=
  l.all (Fn.ok (prog l sigs)) && match run (prog l sigs) 12 picks (l.length - 1) with | .ok _ => true | _ => false
/-- Some function is refused, and the last one, when it is run all the same, goes wrong. -/
def wrong (l : List Fn) (picks : List Bool := []) : Bool :=
  !l.all (Fn.ok (prog l sigs)) && match run (prog l sigs) 12 picks (l.length - 1) with | .stuck => true | _ => false
abbrev F0 : Ty := .view .w (.obj false 0)

/-- The body, function `g`, of a closure that captures views of type `t`: they are at `0.*.1`. -/
def body (g : Nat) (t : Ty) (b : List Stmt) (m : Mode := .w) : Fn := {
  params := [⟨.view m (.pair (.code g) t), true, false⟩], ret := .int, result := 9, body := block (b ++ [.base (.int 9)]) }
/-- `var x = { ... }` with body `g`, of signature `k`, where `c` holds what is captured. -/
def close (k g x c : Nat) (m : Mode := .w) : List Stmt :=
  [.base (.code (x + 1) g), .base (.pair (x + 2) (x + 1) c), .base (.borrow (x + 3) m (x + 2) []), .hide k x (x + 3)]
/-- `f()`, where `f` is still there after. -/
def ask (k x f : Nat) (m : Mode := .w) : List Stmt := [.base (.borrow (x + 1) m f [.star]), .callv false k x (x + 1) []]

/-- `func twice(_ f: () -> Unit) { f(); f() }` -/
def twice_ : Fn := { params := [⟨F0, false, false⟩], ret := .int, result := 9, body := block (ask 0 1 0 ++ ask 0 3 0 ++ [.base (.int 9)]) }
/-- `n = 1` -/
def change : List Stmt := [.base (.use .w 0 [.star, .snd, .star])]
/-- `var n = 0; twice({ n = 1 }); use(n)` -/
example : fine [twice_, body 1 (.view .w .int) change,
    main ([.base (.int 0), .base (.borrow 1 .w 0 [])] ++ close 0 1 2 1 ++ [.call 6 0 [2], .base (.use .r 0 [])])] := by decide
/-- `n` is changed between two calls of the closure that holds it. -/
example : wrong [twice_, body 1 (.view .w .int) change,
    main ([.base (.int 0), .base (.borrow 1 .w 0 [])] ++ close 0 1 2 1 ++ ask 0 6 2 ++ [.base (.use .w 0 [])] ++ ask 0 8 2)] := by decide
/-- One that hands `f` on, in a closure of its own: `twice({ f() })`. -/
example : fine [twice_, body 1 (.view .w .int) change, body 2 (.view .w F0) [.base (.borrow 1 .w 0 [.star, .snd, .star, .star]), .callv false 0 2 1 []],
    { params := [⟨F0, false, false⟩], ret := .int, result := 9, body := block ([.base (.borrow 1 .w 0 [])] ++ close 0 2 2 1 ++ [.call 6 0 [2]] ++ ask 0 7 0 ++ [.base (.int 9)]) },
    main ([.base (.int 0), .base (.borrow 1 .w 0 [])] ++ close 0 1 2 1 ++ [.call 6 3 [2], .base (.use .r 0 [])])] := by decide

/-- H5: `let g = copy f`, and then `f` and `g` by turns. -/
def copies : Fn := {
  params := [⟨F0, false, false⟩], ret := .int, result := 9,
  body := block
    ([.base (.copy 1 0 []), .base (.borrow 2 .w 0 [.star]), .base (.borrow 3 .w 1 [.star]), .callv false 0 4 3 [], .callv false 0 5 2 [], .base (.int 9)]) }
example : wrong [copies, body 1 (.view .w .int) change,
    main ([.base (.int 0), .base (.borrow 1 .w 0 [])] ++ close 0 1 2 1 ++ [.call 6 0 [2]])] := by decide

/-- H6: a function value in a struct, called where the struct may only be read; and where it may be changed. -/
def job (m : Mode) : Fn := {
  params := [⟨.view m (.pair .int F0), true, false⟩], ret := .int, result := 9,
  body := block
    ([.base (.borrow 1 .w 0 [.star, .snd, .star]), .callv false 0 2 1 [], .base (.int 9)]) }
def jobs (m : Mode) : List Fn := [job m, body 1 (.view .w .int) change,
    main ([.base (.int 0), .base (.borrow 1 .w 0 [])] ++ close 0 1 2 1 ++
      [.base (.int 6), .base (.pair 7 6 2), .base (.borrow 8 m 7 []), .call 9 0 [8], .base (.use .r 0 [])])]
example : wrong (jobs .r) && fine (jobs .w) := by decide

/-- H7: `var s: Loan? = nil; twice({ s = nil; s.put(makeLoan()) })`. The first run is right. -/
def refill (first : List Stmt) : List Stmt := first ++ [.base (.lin 3), .base (.put 0 [.star, .snd, .star] 3)]
def slot (first : List Stmt) (last : List Stmt) : List Fn := [twice_, body 1 (.view .w (.opt .lin)) (refill first),
    main ([.base (.nil 0 .lin), .base (.borrow 1 .w 0 [])] ++ close 0 1 2 1 ++ [.call 6 0 [2]] ++ last)]
def empties : List Stmt := [.base (.unwrap 7 0), .base (.consume 7)]
example : wrong (slot [.base (.nil 1 .lin), .base (.store 0 [.star, .snd, .star] 1)] empties) := by decide

/-- A `@shareable` closure may be copied, and used while a copy is. -/
example : fine [body 0 (.view .r .int) [.base (.use .r 0 [.star, .snd, .star])] .r,
    main ([.base (.int 0), .base (.borrow 1 .r 0 [])] ++ close 1 0 2 1 .r ++ [.base (.copy 6 2 []), .base (.borrow 7 .r 6 [.star])] ++
      ask 1 8 2 .r ++ [.callv false 1 10 7 []])] := by decide

/-- A `linear` closure owns what it moves in, and is called once. -/
def once_ (rest : List Stmt) : List Fn := [
    { params := [⟨.pair (.code 0) .lin, false, false⟩], ret := .int, result := 9,
      body := block [.base (.unpack 0 1 2), .base (.consume 2), .base (.int 9)] },
    main ([.base (.lin 0), .base (.code 1 0), .base (.pair 2 1 0), .hide 2 3 2] ++ rest)]
example : fine (once_ [.callv true 2 4 3 []]) := by decide
example : wrong (once_ []) && wrong (once_ [.callv true 2 4 3 [], .callv true 2 5 3 []]) := by decide

/-- A closure may give back what it was handed, and not a view of a capture. -/
def back (b : StmtOf Nat) : Fn := {
  params := [⟨.view .w (.pair (.code 0) (.view .r .int)), true, false⟩, ⟨.view .r .int, false, false⟩],
  ret := .view .r .int, by_ := [1], result := 2, body := .base b }
/-- `let r = f(b)`, where `f` captured `a`; then `a = 1`; then `r` is used. -/
def backs (b : StmtOf Nat) : List Fn := [back b, main ([.base (.int 0), .base (.int 10), .base (.borrow 1 .r 0 [])] ++ close 4 0 2 1 ++
  [.base (.borrow 6 .r 10 []), .base (.borrow 7 .w 2 [.star]), .callv false 4 8 7 [6], .base (.use .w 0 []), .base (.use .r 8 [.star])])]
example : fine (backs (.copy 2 1 [])) := by decide
example : wrong (backs (.borrow 2 .r 0 [.star, .snd, .star])) := by decide

/-! ## Errors -/

abbrev RI : Ty := result .int .int
/-- `func may() throws(Int) { if maybe() { throw 1 } }` -/
def may : Fn := { params := [], ret := RI, result := 0, body := .scope (block
  [.ite (block [.base (.int 4), err_ .int .int 0 4, .exit 0]) .skip, .base (.int 4), ok_ .int .int 0 4]) }
/-- `var v = try may()`, in a function that throws `Int`; `rest` is dropped on the error path. -/
def tryMay (x : Nat) (rest : List Stmt) (k : Nat := 0) : Stmt :=
  block [.call x 0 [], try_ x (x + 1) (x + 3) (x + 4) (block ([err_ .int .int 0 (x + 4)] ++ rest ++ [.exit k])), .base (.drop (x + 3))]
def thrower (b : List Stmt) : Fn := {
  params := [], ret := RI, result := 0,
  body := .scope (block (b ++ [.base (.int 90), ok_ .int .int 0 90])) }
def top : Fn := main [.call 0 1 [], match_ 0 1 3 4 (.base (.drop 3)) (.base (.drop 4))]
def T : List Bool := [true]

/-- `try may()`, twice. -/
example : fine [may, thrower [tryMay 10 [], tryMay 20 []], top] T && fine [may, thrower [tryMay 10 [], tryMay 20 []], top] := by decide
/-- `let l = Loan(); try may(); l.end()`: lost on the error path, and right if that ends it. -/
def loan (rest : List Stmt) : List Fn := [may, thrower [.base (.lin 5), tryMay 10 rest, .base (.consume 5)], top]
example : wrong (loan [.base (.drop 5)]) T := by decide
example : fine (loan [.base (.consume 5)]) T := by decide

/-- `func owed() throws(Loan) { throw Loan() }` -/
def owed : Fn := { params := [], ret := result .int .lin, result := 0, body := block [.base (.lin 4), err_ .int .lin 0 4] }
/-- `do { try owed() } catch let e { ... }`: the error must be consumed. -/
def owing (b : Stmt) : List Fn := [owed, main [do_ (block [.call 1 0 [], try_ 1 2 4 5 (block [.base (.move 0 5), .exit 0]), .base (.drop 4)]) b]]
example : fine (owing (.base (.consume 0))) && wrong (owing (.base (.drop 0))) := by decide

/-- `func lend(n: read S) throws(Span) { throw Span.of(n) }`; the caller changes `n` while it has the error. -/
def lend : Fn := {
  params := [⟨.view .r .int, true, false⟩], ret := result .int (.view .r .int), by_ := [0], result := 1,
  body := block [.base (.borrow 5 .r 0 [.star]), err_ .int (.view .r .int) 1 5] }
def lent (between : List Stmt) : List Fn := [lend, main [.base (.int 0), .base (.borrow 1 .r 0 []), .call 2 0 [1],
  match_ 2 3 5 6 (.base (.drop 5)) (block (between ++ [.base (.use .r 6 [.star]), .base (.drop 6)]))]]
example : fine (lent []) && wrong (lent [.base (.use .w 0 [])]) := by decide
/-- A view of a local is thrown. -/
def bad_ : Fn := {
  params := [], ret := result .int (.view .r .int), result := 1,
  body := block [.base (.int 0), .base (.borrow 5 .r 0 []), err_ .int (.view .r .int) 1 5] }
example : wrong [bad_, main [.call 2 0 [], match_ 2 3 5 6 (.base (.drop 5)) (block [.base (.use .r 6 [.star]), .base (.drop 6)])]] := by decide

/-! ## Functions that rearrange the views behind a parameter -/

abbrev Two : Ty := .pair (.view .r .int) (.view .r .int)
def moving (t : Ty) (b : List Stmt) : Fn :=
  { params := [⟨t, false, true⟩], ret := .int, result := 9, body := block (b ++ [.base (.int 9)]) }

/-- `let t = copy p[0]; let u = copy p[1]; p[0] = u; p[1] = t`, as in a sort. -/
def swap : Fn := moving (.view .w Two) [.base (.copy 1 0 [.star, .fst]), .base (.copy 2 0 [.star, .snd]),
  .base (.store 0 [.star, .fst] 2), .base (.store 0 [.star, .snd] 1)]
/-- The caller's slots `4` view `0` and `1`, and then `1` and `0`. -/
def swapped (last : List Stmt) (f : Nat := 0) : List Stmt := [.base (.int 0), .base (.int 1), .base (.borrow 2 .r 0 []),
  .base (.borrow 3 .r 1 []), .base (.pair 4 2 3), .base (.borrow 5 .w 4 []), .call 6 f [5]] ++ last ++ [.base (.use .r 4 [.snd, .star])]
example : accepted [swap, main (swapped [])] && runs [swap, main (swapped [])] := by decide
/-- The second slot viewed `1`, and now it views `0`: the caller knows. -/
example : let p := [swap, main (swapped [.base (.use .w 0 [])])]; !accepted p && gets_stuck p := by decide
/-- Without `moves` the function is refused. -/
example : !({ swap with params := [⟨.view .w Two, false, false⟩] } : Fn).ok (prog []) := by decide

/-- A cursor moves on, to a view made through the old one. -/
def cursor : Fn := moving (.view .w (.view .r .int)) [.base (.copy 1 0 [.star]), .base (.borrow 2 .r 1 [.star]), .base (.store 0 [.star] 2)]
def moved_on : List Stmt := [.base (.int 0), .base (.borrow 1 .r 0 []), .base (.borrow 2 .w 1 []), .call 3 0 [2], .base (.use .r 1 [.star])]
example : accepted [cursor, main moved_on] && runs [cursor, main moved_on] := by decide

/-- A function may lend its slots to another that rearranges them. -/
def passes_on : Fn := moving (.view .w Two) [.base (.borrow 1 .w 0 [.star]), .call 2 0 [1], .base (.copy 3 0 [.star, .fst]),
  .base (.store 0 [.star, .snd] 3)]
example : accepted [swap, passes_on, main (swapped [] 1)] && runs [swap, passes_on, main (swapped [] 1)] := by decide

/-- `p[1] = Span.of(p[0])`: a view of the slots themselves is refused. -/
def itself : Fn := moving (.view .w (.pair .int (.view .r .int))) [.base (.borrow 1 .r 0 [.star, .fst]), .base (.store 0 [.star, .snd] 1)]
def viewed : List Stmt := [.base (.int 0), .base (.int 1), .base (.borrow 2 .r 1 []), .base (.pair 3 0 2), .base (.borrow 4 .w 3 []),
  .call 5 0 [4], .base (.use .w 3 [.fst]), .base (.use .r 3 [.snd, .star])]
example : let p := [itself, main viewed]; !itself.ok (prog p) && gets_stuck p := by decide

/-- One of two slots, and the caller does not know which. Both may then hold what either held, so `1` may not
change while `2` is used. SPEC.md allows that, and rightly: the function was given one slot and put back what it had. -/
def one_of_two : List Stmt := [.base (.int 0), .base (.int 1), .base (.borrow 2 .r 0 []), .base (.borrow 3 .r 1 []), .base (.borrow 4 .w 2 []),
  .ite (block [.base (.borrow 5 .w 3 []), .base (.drop 4), .base (.move 4 5)]) .skip, .call 6 0 [4]]
example : accepted [cursor, main one_of_two] := by decide
example : let p := [cursor, main (one_of_two ++ [.base (.use .w 1 []), .base (.use .r 2 [.star])])]; !accepted p && runs p := by decide

/-- It gives back what it was given: the result may be made from what either slot held. -/
def swap_give : Fn :=
  { params := [⟨.view .w Two, false, true⟩], ret := .view .w Two, by_ := [0], result := 0,
    body := block [.base (.copy 1 0 [.star, .fst]), .base (.copy 2 0 [.star, .snd]), .base (.store 0 [.star, .fst] 2), .base (.store 0 [.star, .snd] 1)] }
def given_back (last : List Stmt) : List Stmt := [.base (.int 0), .base (.int 1), .base (.borrow 2 .r 0 []), .base (.borrow 3 .r 1 []),
  .base (.pair 4 2 3), .base (.borrow 5 .w 4 []), .call 6 0 [5]] ++ last ++ [.base (.use .r 6 [.star, .fst, .star])]
example : accepted [swap_give, main (given_back [])] && runs [swap_give, main (given_back [])] := by decide
example : let p := [swap_give, main (given_back [.base (.use .w 1 [])])]; !accepted p && gets_stuck p := by decide

/-- What one parameter's slot holds is not stored behind another parameter (H8). -/
def across : Fn :=
  { params := [⟨.view .w (.view .r .int), false, true⟩, ⟨.view .w (.view .r .int), false, true⟩], ret := .int, result := 9,
    body := block [.base (.copy 2 0 [.star]), .base (.store 1 [.star] 2), .base (.int 9)] }
def two_slots : List Stmt := [.base (.int 0), .base (.int 1), .base (.borrow 2 .r 0 []), .base (.borrow 3 .r 1 []), .base (.borrow 4 .w 2 []),
  .base (.borrow 5 .w 3 []), .call 6 0 [4, 5], .base (.use .w 0 []), .base (.use .r 3 [.star])]
example : let p := [across, main two_slots]; !across.ok (prog p) && gets_stuck p := by decide

/-- A slot whose view is spoiled is not passed: the function may read through it. -/
def swap_read : Fn := moving (.view .w Two) [.base (.copy 1 0 [.star, .fst]), .base (.copy 2 0 [.star, .snd]),
  .base (.store 0 [.star, .fst] 2), .base (.store 0 [.star, .snd] 1), .base (.use .r 0 [.star, .snd, .star])]
def spoiled_slot (q : List Stmt) : List Stmt := [.base (.int 0), .base (.int 1), .base (.borrow 2 .r 0 []), .base (.borrow 3 .r 1 []),
  .base (.pair 4 2 3)] ++ q ++ [.base (.borrow 5 .w 4 []), .call 6 0 [5]]
example : accepted [swap_read, main (spoiled_slot [])] && runs [swap_read, main (spoiled_slot [])] := by decide
example : let p := [swap_read, main (spoiled_slot [.base (.use .w 0 [])])]; !accepted p && gets_stuck p := by decide

end Vestra.Stores.Joined
