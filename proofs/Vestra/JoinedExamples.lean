import Vestra.JoinedProof
/- Both sides of the line for `Vestra/Joined.lean`. Each refused program is run all the same. -/
namespace Vestra.Stores.Joined
open Vestra (Mode)

def prog (l : List Fn) : Prog := fun i => l[i]?
def accepted (l : List Fn) : Bool := l.all (Fn.ok (prog l))
/-- Runs the last function. -/
def ran (l : List Fn) : Res St := run (prog l) 9 (l.length - 1)
def runs (l : List Fn) : Bool := match ran l with | .ok _ => true | _ => false
def gets_stuck (l : List Fn) : Bool := match ran l with | .stuck => true | _ => false

def main (body : List Stmt) : Fn := { params := [], ret := .int, body := body ++ [.base (.int 99)], result := 99 }

/-- A struct of a `Span`, and a `MutSpan` of a slot that the `Span` would fit. -/
abbrev Route : Ty := .pair (.view .r .int) (.view .w (.view .r .int))

/-- H8: `p.m[0] = copy p.r`, for a parameter `p` that holds both. -/
def plant : Fn := {
  params := [⟨Route, false⟩], ret := .int, result := 2,
  body := [.base (.copy 1 0 [.fst]), .base (.store 0 [.snd, .star] 1), .base (.int 2)] }
/-- The caller then changes what the slot has come to view, and uses the slot. -/
def planted : List Stmt := [.base (.int 0), .base (.int 1), .base (.borrow 2 .r 1 []), .base (.borrow 3 .r 0 []),
  .base (.borrow 4 .w 2 []), .base (.pair 5 3 4), .call 6 0 [5], .base (.use .w 0 []), .base (.use .r 2 [.star])]
example : !accepted [plant, main planted] && gets_stuck [plant, main planted] := by decide
/-- The caller is not at fault: by itself it is accepted. -/
example : (main planted).ok (prog [plant, main planted]) := by decide

/-- The other way round is legal: `p.r` takes what is behind `p.m`, and is returned. -/
def advance : Fn := {
  params := [⟨Route, false⟩], ret := .view .r .int, by_ := [0], result := 2,
  body := [.base (.copy 1 0 [.snd, .star]), .base (.store 0 [.fst] 1), .base (.copy 2 0 [.fst])] }
def advanced : List Stmt := planted.take 6 ++ [.call 6 0 [5], .base (.use .r 6 [.star])]
example : accepted [advance, main advanced] && runs [advance, main advanced] := by decide

/-- H9: a `@disjoint` result that reaches a `MutSpan`. The caller reads what the `MutSpan` views. -/
def peek : Fn := {
  params := [⟨.view .r (.view .w .int), true⟩], ret := .view .r (.view .w .int), by_ := [0],
  disjoint := true, result := 0, body := [] }
def peeked (between : List Stmt) : List Stmt := [.base (.int 0), .base (.borrow 1 .w 0 []), .base (.borrow 2 .r 1 []),
  .call 3 0 [2]] ++ between ++ [.base (.use .r 3 [.star, .star])]
example : accepted [peek, main (peeked [])] && runs [peek, main (peeked [])] := by decide
example : let p := [peek, main (peeked [.base (.use .r 0 [])])]; !accepted p && gets_stuck p := by decide

/-- A view of a field, through an `inout` parameter: the result names what the caller lent. -/
def field : Fn := {
  params := [⟨.view .w (.pair .int .int), true⟩], ret := .view .w .int, by_ := [0], result := 1,
  body := [.base (.borrow 1 .w 0 [.star, .fst])] }
def fielded (between : List Stmt) : List Stmt := [.base (.int 0), .base (.int 1), .base (.pair 2 0 1),
  .base (.borrow 3 .w 2 []), .call 4 0 [3]] ++ between ++ [.base (.use .w 4 [.star]), .base (.use .r 2 [.fst])]
example : accepted [field, main (fielded [])] && runs [field, main (fielded [])] := by decide
example : let p := [field, main (fielded [.base (.use .r 2 [.fst])])]; !accepted p && gets_stuck p := by decide

/-- A callee fills a slot through a view, and the caller takes the linear value out. -/
def fill : Fn := {
  params := [⟨.view .w (.opt .lin), true⟩, ⟨.lin, false⟩], ret := .int, result := 2,
  body := [.base (.put 0 [.star] 1), .base (.int 2)] }
def filled : List Stmt := [.base (.nil 0 .lin), .base (.lin 1), .base (.borrow 2 .w 0 []), .call 3 0 [2, 1],
  .base (.take 4 0 []), .base (.unwrap 5 4), .base (.consume 5)]
example : accepted [fill, main filled] && runs [fill, main filled] := by decide
/-- The caller may not then forget the slot: a call that may write ends what was known to be nil. -/
example : let p := [fill, main (filled.take 4)]; !accepted p && gets_stuck p := by decide

/-- An allocator, and H1: a source beside a view made from it. Two allocations live together. -/
def alloc : Fn := {
  params := [⟨.view .r .int, true⟩], ret := .view .w .int, by_ := [0], disjoint := true,
  body := [.raw 1 .w], result := 1 }
def twice : List Stmt := [.base (.int 0), .base (.borrow 1 .r 0 []), .call 2 0 [1], .base (.borrow 3 .r 0 []), .call 4 0 [3],
  .base (.use .w 2 [.star]), .base (.use .w 4 [.star]), .base (.use .w 2 [.star])]
example : accepted [alloc, main twice] && runs [alloc, main twice] := by decide

end Vestra.Stores.Joined
