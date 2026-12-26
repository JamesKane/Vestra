import Vestra.StoresSound
/-
The joining of steps 2 and 3: functions, calls and signatures, over structs, optionals,
and stores through views. The theorem is in `Vestra/JoinedProof.lean`.

Nothing new is said of statements: they are those of `Vestra/Stores.lean`, checked by the
same rules and run by the same machine. A frame is part of a variable's name.

- **When a function is checked**, its own variables are `(1, x)`, and `(0, i)` stands for
  whatever parameter `i` came with (`own(i)` in docs/05-core-calculus.md). No variable
  `(0, i)` exists: it is only a source.
- **When it runs** in frame `d`, its variables are `(d, x)`, and `(0, n)` is storage that raw
  code hands out.

A call moves the arguments into the new frame, runs the body, moves the result out, and drops
what is left. A `read` or `inout` parameter is a view that the caller made just before.
-/
namespace Vestra.Stores.Joined
open Vestra (Mode conflict)

/-! ## The language -/

inductive Stmt
  | base (q : StmtOf Nat)
  | raw (x : Nat) (k : Mode)                          -- var x = a view of new storage, from raw code
  | call (x : Nat) (f : Nat) (ys : List Nat)          -- var x = f(ys...), each moved
  deriving Repr

structure Param where
  ty : Ty
  lent : Bool := false                                -- `read` or `inout`: the place is the caller's
  deriving Repr

structure Fn where
  params : List Param
  ret : Ty
  by_ : List Nat := []                                -- `@bounded(by: ...)`
  disjoint : Bool := false
  body : List Stmt
  result : Nat                                        -- the variable returned
  deriving Repr

abbrev Prog := Nat → Option Fn

def inFrame (d : Nat) : StmtOf Nat → Stores.Stmt
  | .int x => .int (d, x)
  | .lin x => .lin (d, x)
  | .nil x t => .nil (d, x) t
  | .borrow x k y p => .borrow (d, x) k (d, y) p
  | .copy x y p => .copy (d, x) (d, y) p
  | .move x y => .move (d, x) (d, y)
  | .pair x y z => .pair (d, x) (d, y) (d, z)
  | .unpack x y z => .unpack (d, x) (d, y) (d, z)
  | .take x y p => .take (d, x) (d, y) p
  | .unwrap x y => .unwrap (d, x) (d, y)
  | .store y p z => .store (d, y) p (d, z)
  | .put y p z => .put (d, y) p (d, z)
  | .use k y p => .use k (d, y) p
  | .drop x => .drop (d, x)
  | .consume x => .consume (d, x)

/-- The variables a statement can set. -/
def sets : Stmt → List Nat
  | .base (.unpack _ y z) => [y, z]
  | .base (.int x) | .base (.lin x) | .base (.nil x _) | .base (.borrow x ..) | .base (.copy x ..)
  | .base (.move x _) | .base (.pair x ..) | .base (.take x ..) | .base (.unwrap x _) => [x]
  | .base (.store x ..) | .base (.put x ..) => [x]
  | .base _ => []
  | .raw x _ | .call x .. => [x]

def Fn.names (F : Fn) : List Nat := List.range F.params.length ++ F.body.flatMap sets

/-! ## The checker -/

/-- §5.4: nothing that has a source is stored where the caller sees it. This is stricter than
the specification, which lets a parameter that holds one view rearrange what is behind it. -/
def keeps (c : Env) : StmtOf Nat → Bool
  | .store y p z | .put y p z =>
    !p.contains .star || match c (1, y), c (1, z) with
      | some e, some f => (inner f.ty f.bound).isEmpty || e.bound.all (·.1.1.1 != 0)
      | _, _ => true
  | _ => true

/-- Move the arguments out, left to right. A later one may not disturb an earlier one. -/
def args (c : Env) : List Nat → Option (Env × List Ent)
  | [] => some (c, [])
  | y :: ys => do
    let (c, e) ← moveOut c (1, y)
    let (c, es) ← args c ys
    if ys.any (fun z => hit e (1, z) [] .w) then none else some (c, e :: es)

/-- The bound of a result, from the signature and the arguments alone. -/
def gather (F : Fn) (es : List Ent) : List (Src × Mode) :=
  F.by_.flatMap fun i => match es[i]? with
    | some e => e.bound
    | none => []

def check (P : Prog) (c : Env) : Stmt → Option Env
  | .base q => if keeps c q then Stores.check c (inFrame 1 q) else none
  | .raw x k => fresh c (1, x) { ty := .view k .int, bound := [] }
  | .call x f ys => do
    let F ← P f
    let (c, es) ← args c ys
    if es.map (·.ty) = F.params.map (·.ty) then
      fresh c (1, x) { ty := F.ret, bound := inner F.ret (gather F es) } else none

def checkAll (P : Prog) (c : Env) : List Stmt → Option Env
  | [] => some c
  | q :: p => (check P c q).bind (checkAll P · p)

/-- What a function knows when it starts. -/
def Fn.start (F : Fn) : Env := fun z =>
  if z.1 = 1 then (F.params[z.2]?).map fun p => { ty := p.ty, bound := inner p.ty [(((0, z.2), []), .w)] } else none

/-- Holds a `MutSpan`, not behind another view. -/
def canWrite : Ty → Bool
  | .view m _ => m == .w
  | .pair a b => canWrite a || canWrite b
  | .opt t => canWrite t
  | _ => false

/-- §5.4: a result that can write needs a source that can write, or `@disjoint`. -/
def Fn.writable (F : Fn) : Bool :=
  !canWrite F.ret || F.disjoint || F.by_.any fun i => (F.params[i]?).any (canWrite ·.ty)

/-- A source that a returned view may have: what a listed parameter came with, or the place
it lends. -/
def Fn.gives (F : Fn) (s : Src) : Bool :=
  match s.1.1 with
  | 0 => F.by_.contains s.1.2
  | 1 => F.by_.contains s.1.2 && (F.params[s.1.2]?).any (·.lent) && s.2.contains .star
  | _ => false

/-- All but the rule for results that can write. -/
def Fn.core (P : Prog) (F : Fn) : Bool :=
  match checkAll P F.start F.body with
  | some c =>
    (match c (1, F.result) with
      | some e => decide (e.ty = F.ret) && !e.spoiled && (inner e.ty e.bound).all (F.gives ·.1)
      | none => false) &&
    F.names.all fun y => y == F.result || (c (1, y)).all fun e => consumed e.nils [] e.ty
  | none => false

def Fn.ok (P : Prog) (F : Fn) : Bool := F.writable && F.core P

/-! ## The machine -/

/-- Runs function `f` in frame `d`, where its arguments are, and puts the result in `x`. -/
abbrev Callee := Nat → St → Nat → Var → Res St

/-- Move the arguments of frame `d` into the next, from variable `i` on. -/
def enter (d : Nat) (s : St) (i : Nat) : List Nat → Res St
  | [] => .ok s
  | y :: ys => (step s (.move (d + 1, i) (d, y))).bind (enter d · (i + 1) ys)

def exec (callee : Callee) (d : Nat) (s : St) : Stmt → Res St
  | .base q => step s (inFrame d q)
  | .raw x k => (step s (.int (0, s.next))).bind fun s' => step s' (.borrow (d, x) k (0, s.next) [])
  | .call x f ys => (enter d s 0 ys).bind fun s => callee (d + 1) s f (d, x)

def execAll (callee : Callee) (d : Nat) (s : St) : List Stmt → Res St
  | [] => .ok s
  | q :: p => (exec callee d s q).bind (execAll callee d · p)

/-- Drop what is left of a frame. A linear value among it is lost, and the machine is stuck. -/
def leave (d : Nat) (s : St) : List Nat → Res St
  | [] => .ok s
  | y :: ys => if (s.store (d, y)).isNone then leave d s ys else (step s (.drop (d, y))).bind (leave d · ys)

/-- With at most `n` calls nested. Running out of depth is a stop, and no error of the checker. -/
def callFn (P : Prog) : Nat → Callee
  | 0, _, _, _, _ => .trap
  | n + 1, d, s, f, x =>
    match P f with
    | none => .stuck
    | some F => (execAll (callFn P n) d s F.body).bind fun s =>
      (step s (.move x (d, F.result))).bind (leave d · F.names)

/-- Run function `f`, which takes no arguments. Its frame is 2, and its result goes to `(1, 0)`. -/
def run (P : Prog) (n : Nat) (f : Nat) : Res St := exec (callFn P n) 1 .empty (.call 0 f [])

end Vestra.Stores.Joined
