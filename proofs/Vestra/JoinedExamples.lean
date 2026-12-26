import Vestra.JoinedProof
/- Both sides of the line for `Vestra/Joined.lean`. Each refused program is run all the same. -/
namespace Vestra.Stores.Joined
open Vestra (Mode)

def prog (l : List Fn) : Prog := fun i => l[i]?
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
  params := [⟨Route, false⟩], ret := .int, result := 2,
  body := block [.base (.copy 1 0 [.fst]), .base (.store 0 [.snd, .star] 1), .base (.int 2)] }
/-- The caller then changes what the slot has come to view, and uses the slot. -/
def planted : List Stmt := [.base (.int 0), .base (.int 1), .base (.borrow 2 .r 1 []), .base (.borrow 3 .r 0 []),
  .base (.borrow 4 .w 2 []), .base (.pair 5 3 4), .call 6 0 [5], .base (.use .w 0 []), .base (.use .r 2 [.star])]
example : !accepted [plant, main planted] && gets_stuck [plant, main planted] := by decide
/-- The caller is not at fault: by itself it is accepted. -/
example : (main planted).ok (prog [plant, main planted]) := by decide

/-- The other way round is legal: `p.r` takes what is behind `p.m`, and is returned. -/
def advance : Fn := {
  params := [⟨Route, false⟩], ret := .view .r .int, by_ := [0], result := 2,
  body := block [.base (.copy 1 0 [.snd, .star]), .base (.store 0 [.fst] 1), .base (.copy 2 0 [.fst])] }
def advanced : List Stmt := planted.take 6 ++ [.call 6 0 [5], .base (.use .r 6 [.star])]
example : accepted [advance, main advanced] && runs [advance, main advanced] := by decide

/-- H9: a `@disjoint` result that reaches a `MutSpan`. The caller reads what the `MutSpan` views. -/
def peek : Fn := {
  params := [⟨.view .r (.view .w .int), true⟩], ret := .view .r (.view .w .int), by_ := [0],
  disjoint := true, result := 0, body := block [] }
def peeked (between : List Stmt) : List Stmt := [.base (.int 0), .base (.borrow 1 .w 0 []), .base (.borrow 2 .r 1 []),
  .call 3 0 [2]] ++ between ++ [.base (.use .r 3 [.star, .star])]
example : accepted [peek, main (peeked [])] && runs [peek, main (peeked [])] := by decide
example : let p := [peek, main (peeked [.base (.use .r 0 [])])]; !accepted p && gets_stuck p := by decide

/-- A view of a field, through an `inout` parameter: the result names what the caller lent. -/
def field : Fn := {
  params := [⟨.view .w (.pair .int .int), true⟩], ret := .view .w .int, by_ := [0], result := 1,
  body := block [.base (.borrow 1 .w 0 [.star, .fst])] }
def fielded (between : List Stmt) : List Stmt := [.base (.int 0), .base (.int 1), .base (.pair 2 0 1),
  .base (.borrow 3 .w 2 []), .call 4 0 [3]] ++ between ++ [.base (.use .w 4 [.star]), .base (.use .r 2 [.fst])]
example : accepted [field, main (fielded [])] && runs [field, main (fielded [])] := by decide
example : let p := [field, main (fielded [.base (.use .r 2 [.fst])])]; !accepted p && gets_stuck p := by decide

/-- A callee fills a slot through a view, and the caller takes the linear value out. -/
def fill : Fn := {
  params := [⟨.view .w (.opt .lin), true⟩, ⟨.lin, false⟩], ret := .int, result := 2,
  body := block [.base (.put 0 [.star] 1), .base (.int 2)] }
def filled : List Stmt := [.base (.nil 0 .lin), .base (.lin 1), .base (.borrow 2 .w 0 []), .call 3 0 [2, 1],
  .base (.take 4 0 []), .base (.unwrap 5 4), .base (.consume 5)]
example : accepted [fill, main filled] && runs [fill, main filled] := by decide
/-- The caller may not then forget the slot: a call that may write ends what was known to be nil. -/
example : let p := [fill, main (filled.take 4)]; !accepted p && gets_stuck p := by decide

/-- An allocator, and H1: a source beside a view made from it. Two allocations live together. -/
def alloc : Fn := {
  params := [⟨.view .r .int, true⟩], ret := .view .w .int, by_ := [0], disjoint := true,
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
  params := [⟨.view .w .int, true⟩], ret := .int, result := 1,
  body := block [.loop (block [.base (.borrow 2 .w 0 [.star]), .call 3 0 [2], .base (.drop 3)]), .base (.use .w 0 [.star]), .base (.int 1)] }
def deeply : List Stmt := [.base (.int 0), .base (.borrow 1 .w 0 []), .call 2 0 [1], .base (.use .r 0 [])]
example : accepted [deep, main deeply] && runs [deep, main deeply] [true, true, false, true] := by decide

/-! ## Leaving early -/

/-- `if x != nil { return }`: after it, `x` is known to be nil, and needs no more care. -/
def early (out : List Stmt) : Fn := {
  params := [⟨.opt .lin, false⟩], ret := .int, result := 3,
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
  params := [⟨.lin, false⟩], ret := .int, result := 1,
  body := .scope (block [.ite (block (more ++ [.base (.int 1), .exit 0])) .skip, .base (.consume 0), .base (.int 1)]) }
example : (leaves [.base (.consume 0)]).ok (prog []) && !(leaves []).ok (prog []) := by decide
/-- An exit that nothing catches. -/
example : !accepted [main [.exit 0]] && gets_stuck [main [.exit 0]] := by decide

end Vestra.Stores.Joined
