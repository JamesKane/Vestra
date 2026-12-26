import Vestra.StoresSound
/- Both sides of the line for `Vestra/Stores.lean`. H2 to H4 are the holes of
docs/05-core-calculus.md §4, made here with plain borrows since this language has no raw
code. Each is refused, and gets stuck if it is run all the same. -/
namespace Vestra.Stores
open Vestra (Mode)

def accepted (p : List Stmt) : Bool := (checkAll .empty p).isSome
def runs (p : List Stmt) : Bool := match run .empty p with | .ok _ => true | _ => false
def traps (p : List Stmt) : Bool := match run .empty p with | .trap => true | _ => false
def gets_stuck (p : List Stmt) : Bool := match run .empty p with | .stuck => true | _ => false

/-- H2: `b` is made from `a`, and both go into one value to be used in turn. -/
def gathered : List Stmt := [.int 0, .borrow 1 .w 0 [], .borrow 2 .w 1 [.star], .pair 3 1 2,
  .use .w 3 [.fst, .star], .use .w 3 [.snd, .star]]
example : !accepted gathered && gets_stuck gathered := by decide

/-- Views of two fields may be gathered. -/
def fields : List Stmt := [.int 0, .int 1, .pair 2 0 1, .borrow 3 .w 2 [.fst], .borrow 4 .w 2 [.snd], .pair 5 3 4,
  .use .w 5 [.fst, .star], .use .w 5 [.snd, .star], .use .w 5 [.fst, .star]]
example : accepted fields && runs fields := by decide

/-- H3: known nil through `a`, filled through `c`, then overwritten through `a`. -/
def refilled : List Stmt := [.nil 0 .lin, .borrow 1 .w 0 [], .borrow 2 .w 1 [.star], .take 3 1 [.star], .drop 3,
  .lin 4, .put 2 [.star] 4, .nil 5 .lin, .store 1 [.star] 5]
example : !accepted refilled && gets_stuck refilled := by decide

/-- What was just taken may be stored over, through a view too. -/
def taken : List Stmt := [.nil 0 .lin, .borrow 1 .w 0 [], .lin 2, .put 1 [.star] 2, .take 3 1 [.star], .store 1 [.star] 3,
  .take 4 0 [], .unwrap 5 4, .consume 5, .drop 0]
example : accepted taken && runs taken := by decide

/-- H4: `slot` holds a view of `x`; `b` is a newer one, and the old one is used through `v`. -/
def older : List Stmt := [.int 0, .borrow 1 .w 0 [], .borrow 2 .w 1 [], .borrow 3 .w 0 [], .use .w 2 [.star, .star],
  .use .w 3 [.star]]
example : !accepted older && gets_stuck older := by decide

/-- A store through a view reaches the variable behind it: `slot` now depends on `x`. -/
def behind : List Stmt := [.int 0, .int 1, .borrow 2 .w 0 [], .borrow 3 .w 2 [], .borrow 4 .w 1 [], .store 3 [.star] 4,
  .use .w 2 [.star]]
example : accepted behind && runs behind := by decide
/-- So writing `x` ends the use of `slot`. -/
def behindEnd : List Stmt := behind ++ [.use .w 1 [], .use .w 2 [.star]]
example : !accepted behindEnd && gets_stuck behindEnd := by decide

/-- A place may not come to hold a view of itself. The machine is not troubled at once. -/
def itself : List Stmt := [.nil 0 (.view .r .int), .int 1, .pair 2 0 1, .borrow 3 .r 2 [.snd], .put 2 [.fst] 3]
example : !accepted itself := by decide

/-- A linear value may not be stored over, or dropped. -/
def over : List Stmt := [.lin 0, .lin 1, .store 0 [] 1]
example : !accepted over && gets_stuck over := by decide

/-- `!` on nil, and `put` into a full slot, are defined stops. -/
example : accepted [.nil 0 .int, .unwrap 1 0] && traps [.nil 0 .int, .unwrap 1 0] := by decide

/-- A `MutSpan` behind a `Span` may only be read through. -/
def behindSpan : List Stmt := [.int 0, .borrow 1 .w 0 [], .borrow 2 .r 1 [], .use .r 2 [.star, .star]]
example : accepted behindSpan && runs behindSpan := by decide
example : !accepted (behindSpan ++ [.use .w 2 [.star, .star]]) && gets_stuck (behindSpan ++ [.use .w 2 [.star, .star]]) := by
  decide

end Vestra.Stores
