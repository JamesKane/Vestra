import Vestra.Payload
import Vestra.Arrays
/-
Step 14. `@bounded(through: p)`, and what is written out in terms of the rest: loops over arrays, `replace`, and an ordinary closure
where a `linear` one is asked for.

**`through`** (§5.4). A parameter that `moves` has two sources, the slots that it leads to and what they hold (step 10). A result
listed by `through` is made from the second alone (`Fn.gives`), so for the caller it has as sources what the slots held before the call
(`yields`), and not the slots: those may be changed, lent again or dropped while the result lives.

**A loop over an array** is a view of the array, held while the loop runs, and in each round a view of one element through it. Which
element is chosen anew, so this allows more orders than a loop has. `for x in sink a` takes the array apart.
-/
namespace Vestra.Stores.Joined.Through
open Vestra (Mode)
open Ended (b)
def ok (l : List Fn) (sigs : List Sig := []) (picks : List Bool := []) : Bool :=
  l.all (Fn.ok (prog l sigs)) && match run (prog l sigs) 9 picks (l.length - 1) with | .ok _ => true | _ => false
def wrong (l : List Fn) (sigs : List Sig := []) (picks : List Bool := []) : Bool :=
  !l.all (Fn.ok (prog l sigs)) && match run (prog l sigs) 9 picks (l.length - 1) with | .stuck => true | _ => false

/-! ## `through` -/

/-- `struct Cursor { var rest: Span[Int]; var n: Int }` -/
abbrev Cursor : Ty := .pair (.view .r .int) .int
/-- `@bounded(through: self) inout func next() -> Span[Int] { let h = copy rest; rest = copy h; h }` -/
def next_ : Fn := {
  params := [⟨.view .w Cursor, true, true⟩], ret := .view .r .int, thru := [0], result := 1,
  body := block [b (.copy 1 0 [.star, .fst]), b (.copy 2 1 []), b (.store 0 [.star, .fst] 2)] }
def step_ (x t : Nat) : List Stmt := [b (.borrow t .w 3 []), .call x 0 [t]]
def cursor : List Stmt := [b (.int 0), b (.borrow 1 .r 0 []), b (.int 2), b (.pair 3 1 2)] ++ step_ 5 4
def get (x : Nat) : Stmt := b (.use .r x [.star])
/-- X4: both results are used while the cursor goes on, and after it is gone. -/
example : ok [next_, main (cursor ++ step_ 7 6 ++ [get 5, get 7, b (.drop 3), get 5])] := by decide
/-- With `by: self` the first ends at the second call. -/
def byself : Fn := { next_ with thru := [], by_ := [0] }
example : let p := [byself, main (cursor ++ step_ 7 6 ++ [get 5])]; byself.ok (prog p) && !accepted p := by decide
/-- What the cursor views is a source all the same. -/
example : wrong [next_, main (cursor ++ [b (.use .w 0 []), get 5])] := by decide
/-- A view of the cursor's own storage is not what it holds. -/
def inline_ : Fn := { next_ with body := b (.borrow 1 .r 0 [.star, .snd]) }
example : !inline_.core (prog [inline_]) && wrong [inline_, main (cursor ++ [b (.use .w 3 [.snd]), get 5])] := by decide
example : wrong [inline_, main (cursor ++ [b (.drop 3), get 5])] := by decide

/-! ## Loops over an array of three, in variable 0 -/

/-- `for x in a` and `for inout x in a`: `x` is variable 11, and `10` holds the array. -/
def for_ (k : Mode) (body : List Stmt) : Stmt := block [b (.borrow 10 k 0 []),
  while_ (block (oneOf (fun p => b (.borrow 11 k 10 (.star :: p))) ((List.range 3).map (elem 3)) :: body ++ [b (.drop 11)])), b (.drop 10)]
open Arrays (ints nils)
def set (x : Nat) : Stmt := b (.use .w x [.star])
example : ok [main (ints ++ [for_ .r [get 11, get 11], b (.use .w 0 [.fst])])] [] [true, true, true, false, true] := by decide
example : ok [main (ints ++ [for_ .w [set 11], b (.use .w 0 [.fst])])] [] [true, true, true, true] := by decide
/-- M16, §7.5: the array is held until the loop ends. -/
example : wrong [main (ints ++ [for_ .r [b (.use .w 0 [.fst])]])] [] [true, true, true, true] := by decide
example : wrong [main (ints ++ [for_ .w [b (.use .r 0 [.fst]), set 11]])] [] [true, true, true, true] := by decide
/-- A view of an element that is kept past its round: to read, it may be. To write, it may not. -/
def kept_ (k : Mode) : Fn := main (ints ++ [b (.nil 20 (.view k .int)), for_ k [b (.move 21 11), b (.take 22 20 []), b (.drop 22), b (.put 20 [] 21),
  b (.int 11)], b (.take 23 20 []), b (.unwrap 24 23), get 24])
example : ok [kept_ .r] [] [true, true, true, true] := by decide
example : !accepted [kept_ .w] := by decide

/-- `for x in sink a`, over an array of linear values. -/
def lins : List Stmt := [b (.lin 1), b (.lin 2), b (.lin 3), b (.pair 4 2 3), b (.pair 0 1 4)]
def sink_ (body : Nat → Stmt) : Stmt := .scope (block [b (.unpack 0 5 6), body 5, b (.unpack 6 7 8), body 7, body 8])
example : ok [main (lins ++ [sink_ fun x => b (.consume x)])] := by decide
/-- N15: such a loop is not left early. -/
example : wrong [main (lins ++ [sink_ fun x => .seq (b (.consume x)) (.ite (.exit 0) .skip)])] [] [true] := by decide
/-- N18: and each element is consumed. -/
example : wrong [main (lins ++ [sink_ fun _ => .skip])] := by decide

/-! ## `replace` -/

/-- `var x = y.p.replace(z)` -/
def replace (x y : Nat) (p : Path) (z : Nat) : Stmt := .seq (b (.take x y p)) (b (.put y p z))
/-- A slot that may be full gets another linear value, and the former is not lost. -/
def full : List Stmt := [b (.nil 0 .lin), b (.lin 1), b (.put 0 [] 1), b (.lin 2), replace 3 0 [] 2, b (.unwrap 4 3), b (.consume 4)]
example : ok [main (full ++ [b (.take 5 0 []), b (.unwrap 6 5), b (.consume 6)])] := by decide
example : wrong [main full] := by decide

/-! ## M6: an ordinary closure for a `linear` parameter

It is captured by a `linear` one, which calls it once. That one is accepted by the rules there are, so §7.4 adds nothing that is unsafe. -/

def sigs : List Sig := [{}, { how := none }]
/-- `{ n = 1 }`, which captured `n` to write. -/
def body0 : Fn := { params := [⟨.view .w (.pair (.code 0) (.view .w .int)), false, false⟩], ret := .int, result := 9,
                    body := block [b (.use .w 0 [.star, .snd, .star]), b (.int 9)] }
/-- The adapter: it owns the other. -/
def body1 : Fn := { params := [⟨.pair (.code 1) (.view .w (.obj false 0)), false, false⟩], ret := .int, result := 9,
                    body := block [b (.unpack 0 1 2), .callv false 0 9 2 []] }
/-- `func job(_ f: sink linear nonescaping () -> Int) -> Int { f() }` -/
def job : Fn := { params := [⟨.obj true 1, false, false⟩], ret := .int, result := 9, body := .callv true 1 9 0 [] }
def given (e : List Stmt) : List Fn := [body0, body1, job, main ([b (.int 0),
  b (.code 1 0), b (.borrow 2 .w 0 []), b (.pair 3 1 2), b (.borrow 4 .w 3 []), .hide 0 5 4,     -- the ordinary closure
  b (.code 6 1), b (.pair 7 6 5), .hide 1 8 7, .call 9 2 [8]] ++ e)]
example : ok (given [b (.use .r 0 [])]) sigs := by decide

end Vestra.Stores.Joined.Through
