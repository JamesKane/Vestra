import Vestra.CallsProof
/- Both sides of the line for `Vestra/Calls.lean`, and what each half of the signature
rule does. -/
namespace Vestra.Calls
open Vestra (Mode Ty)

def prog (l : List Fn) : Prog := fun f => l[f]?
def accepted (l : List Fn) : Bool := l.all (·.ok (prog l))
def runs (l : List Fn) (f : Nat) : Bool := match run (prog l) 20 f with | .ok _ => true | _ => false
def gets_stuck (l : List Fn) (f : Nat) : Bool := match run (prog l) 20 f with | .stuck => true | _ => false

def Span : Ty := .view .r
def MutSpan : Ty := .view .w
def main_ (p : List Stmt) (r : Var) : Fn := ⟨[], .int, [], false, .code p r⟩

/-- `@disjoint func alloc(_ a: Arena) -> MutSpan[Int]` -/
def alloc : Fn := ⟨[⟨Span, true⟩], MutSpan, [0], true, .fresh .w⟩
/-- `func whole(_ a: Arena) -> MutSpan[Int]`, minted from a `read` parameter. -/
def whole : Fn := ⟨[⟨Span, true⟩], MutSpan, [0], false, .mint 0 .w⟩
/-- `func whole(_ a: inout Arena) -> MutSpan[Int]` -/
def wholeInout : Fn := ⟨[⟨MutSpan, true⟩], MutSpan, [0], false, .mint 0 .w⟩
/-- `func both(_ a: sink MutSpan[Int], _ b: sink MutSpan[Int])` uses them in turn. -/
def both : Fn := ⟨[⟨MutSpan, false⟩, ⟨MutSpan, false⟩], .int, [], false,
  .code [.useVia .w 0, .useVia .w 1, .useVia .w 0, .useVia .w 1, .int 2] 2⟩

/-- Two allocations used together, through a function that cannot know of the arena. -/
def twoAllocs : List Fn := [alloc, both, main_
  [.int 0, .borrow 1 .r 0, .call 2 0 [1], .borrow 3 .r 0, .call 4 0 [3], .call 5 1 [2, 4]] 5]
example : accepted twoAllocs && runs twoAllocs 2 := by decide

/-- A `MutSpan` may be passed on and handed back. -/
def back : List Fn := [wholeInout, main_
  [.int 0, .borrow 1 .w 0, .call 2 0 [1], .useVia .w 2, .use .w 0, .int 3] 3]
example : accepted back && runs back 1 := by decide

/-- **H1.** `whole` twice, and both views passed to one function, which gets stuck. The
caller breaks no rule: only the signature of `whole` gives it away. -/
def h1 : List Fn := [whole, both, main_
  [.int 0, .borrow 1 .r 0, .call 2 0 [1], .borrow 3 .r 0, .call 4 0 [3], .call 5 1 [2, 4]] 5]
example : gets_stuck h1 2 := by decide
example : (h1.map (·.ok (prog h1))) = [false, true, true] := by decide
example : whole.writable = false := by decide

/-- Calling `whole` a `@disjoint` function passes the signature rule, but it is a false
promise: the author's obligation refuses it, and the signature cannot. -/
def lie : Fn := { whole with disjoint := true }
def h1' : List Fn := [lie, both, h1[2]]
example : lie.writable && lie.disjointOk && !lie.ok (prog h1') && gets_stuck h1' 2 := by decide

/-- `@disjoint` on a function whose source can write would give away an exclusive hold. -/
def loose : Fn := { wholeInout with disjoint := true }
def h1'' : List Fn := [loose, main_
  [.int 0, .borrow 1 .w 0, .call 2 0 [1], .use .r 0, .useVia .w 2, .int 3] 3]
example : loose.writable && !loose.disjointOk && gets_stuck h1'' 1 := by decide

/-- A result may not come from a parameter the signature leaves out. -/
def hidden : List Fn := [⟨[⟨Span, true⟩, ⟨Span, true⟩], Span, [0], false, .code [.reborrow 2 .r 1] 2⟩, main_
  [.int 0, .int 1, .borrow 2 .r 0, .borrow 3 .r 1, .call 4 0 [2, 3], .use .w 1, .useVia .r 4, .int 5] 5]
example : !accepted hidden && gets_stuck hidden 1 := by decide

/-- Nor from a local. -/
def dangling : List Fn := [⟨[], Span, [], false, .code [.int 0, .borrow 1 .r 0] 1⟩, main_
  [.call 0 0 [], .useVia .r 0, .int 1] 1]
example : !accepted dangling && gets_stuck dangling 1 := by decide

/-- A function that calls itself is accepted, and runs out of depth: it is not stuck. -/
def forever : List Fn := [main_ [.call 0 0 []] 0]
example : accepted forever && !runs forever 0 && !gets_stuck forever 0 := by decide

end Vestra.Calls
