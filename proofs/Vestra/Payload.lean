import Vestra.Ended
/-
Step 13. Views of what is in an optional place: `if let v = p`, `if inout v = p`, `match inout` (§5.6).

`bind x k y p` makes `x` a view of the value in `y.p`, and stops the program if there is none; after a test that does not happen. To the
checker it is a borrow of `y.p` itself. So whatever could take the value away, or put another there, conflicts with it: nothing is said
of tags, and nothing has to be. An enum with more cases is a struct of optionals here, as `Result` is.
-/
namespace Vestra.Stores.Joined.Payload
open Vestra (Mode)
open Ended (b wrong)
def ok (l : List Fn) : Bool := Ended.ok l

/-- `if let` and `if inout`: `if y.p == nil {} else { bind; body }`. -/
def ifLet (x : Nat) (k : Mode) (y : Nat) (p : Path) (body : List Stmt) : Stmt := .ifNil y p .skip (block (b (.bind x k y p) :: body ++ [b (.drop x)]))
/-- `var s: Int? = 1`, in variable 0. -/
def some1 : List Stmt := [b (.nil 0 .int), b (.int 1), b (.put 0 [] 1)]
def set (x : Nat) : Stmt := b (.use .w x [.star])
def get (x : Nat) : Stmt := b (.use .r x [.star])
def nil_ (y : Nat) (p : Path) : Stmt := block [b (.nil 90 .int), b (.store y p 90)]

example : ok [main (some1 ++ [ifLet 5 .w 0 [] [set 5, set 5], nil_ 0 []])] := by decide
/-- `s = nil`, `s.take()` and `s.put(1)`, while a binding lives. -/
example : wrong [main (some1 ++ [ifLet 5 .w 0 [] [nil_ 0 [], set 5]])] := by decide
example : wrong [main (some1 ++ [ifLet 5 .w 0 [] [b (.take 6 0 []), set 5]])] := by decide
example : wrong [main (some1 ++ [ifLet 5 .r 0 [] [b (.take 6 0 []), get 5]])] := by decide
/-- Two bindings to read, and one to read beside one to write. -/
example : ok [main (some1 ++ [ifLet 5 .r 0 [] [ifLet 6 .r 0 [] [get 5, get 6, get 5]]])] := by decide
example : wrong [main (some1 ++ [ifLet 5 .r 0 [] [ifLet 6 .w 0 [] [set 6, get 5]]])] := by decide
/-- Through a `MutSpan` of the slot: the other way to it is closed too, until the binding is no longer used. -/
example : ok [main (some1 ++ [b (.borrow 2 .w 0 []), ifLet 5 .w 2 [.star] [set 5], nil_ 2 [.star], ifLet 6 .r 0 [] [get 6]])] := by decide
example : wrong [main (some1 ++ [b (.borrow 2 .w 0 []), ifLet 5 .w 2 [.star] [nil_ 0 [], set 5]])] := by decide
example : wrong [main (some1 ++ [b (.borrow 2 .w 0 []), ifLet 5 .w 2 [.star] [nil_ 2 [.star], set 5]])] := by decide

/-- `match inout r { .ok(v): ..., .err(e): ... }`: the cases are places of their own, so a binding does not stop the other from being set. -/
def res : List Stmt := [b (.int 1), ok_ .int .int 10 1]
example : ok [main (res ++ [ifLet 5 .w 10 [.fst] [set 5]])] := by decide
example : wrong [main (res ++ [ifLet 5 .w 10 [.fst] [b (.int 6), err_ .int .int 20 6, b (.store 10 [] 20), set 5]])] := by decide

/-- What is in the slot is linear: it is seen, and stays. -/
def slot : List Stmt := [b (.nil 0 .lin), b (.lin 1), b (.put 0 [] 1)]
example : ok [main (slot ++ [ifLet 5 .w 0 [] [], b (.take 6 0 []), b (.unwrap 7 6), b (.consume 7)])] := by decide
example : wrong [main (slot ++ [ifLet 5 .w 0 [] []])] := by decide
/-- A view in the slot: the binding holds what that views. -/
def viewed : List Stmt := [b (.int 1), b (.nil 0 (.view .r .int)), b (.borrow 2 .r 1 []), b (.put 0 [] 2)]
example : ok [main (viewed ++ [ifLet 5 .r 0 [] [b (.use .r 5 [.star, .star])]])] := by decide
example : wrong [main (viewed ++ [ifLet 5 .r 0 [] [b (.use .w 1 []), b (.use .r 5 [.star, .star])]])] := by decide

/-- `func inside(_ s: inout Int?) -> MutSpan[Int]`: the binding is returned, and holds the slot of the caller. -/
def inside_ : Fn := {
  params := [⟨.view .w (.opt .int), true, false⟩], ret := .view .w .int, by_ := [0], result := 1, body := b (.bind 1 .w 0 [.star]) }
def asked (e : Stmt) : List Fn := [inside_, main (some1 ++ [b (.borrow 2 .w 0 []), .call 3 0 [2], set 3, e, set 3, nil_ 0 []])]
example : ok (asked .skip) := by decide
example : wrong (asked (nil_ 0 [])) := by decide
/-- Without a test, an empty slot stops the program: a trap, as `s!` is. -/
example : let p := [main [b (.nil 0 .int), b (.bind 1 .w 0 []), set 1]]; accepted p && !runs p && !gets_stuck p := by decide

end Vestra.Stores.Joined.Payload
