import Vestra.StoresSound
/-
Steps 4 and 5. The joining of steps 2 and 3: functions, calls and signatures, over structs,
optionals, and stores through views; and branches and loops. The theorem is in `Vestra/JoinedProof.lean`.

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
  | skip
  | seq (a b : Stmt)
  | ite (a b : Stmt)                                  -- if ? {a} else {b}
  | ifNil (y : Nat) (p : Path) (a b : Stmt)           -- if y.p == nil {a} else {b}
  | loop (a : Stmt)                                   -- while ? {a}
  deriving Repr

/-- Drops are written out. Both ways through an `if` must end with the same variables, and a
loop must end each round with those it began with: what one way alone has, it drops. -/
def block (p : List Stmt) : Stmt := p.foldr .seq .skip

structure Param where
  ty : Ty
  lent : Bool := false                                -- `read` or `inout`: the place is the caller's
  deriving Repr

structure Fn where
  params : List Param
  ret : Ty
  by_ : List Nat := []                                -- `@bounded(by: ...)`
  disjoint : Bool := false
  body : Stmt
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
  | .skip => []
  | .seq a b | .ite a b | .ifNil _ _ a b => sets a ++ sets b
  | .loop a => sets a

def Fn.names (F : Fn) : List Nat := List.range F.params.length ++ sets F.body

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

/-- Where two ways meet: what may be a source on either, what is spoiled on either, and what is
known to be nil on both. -/
def _root_.Vestra.Stores.Ent.join (e f : Ent) : Ent :=
  { ty := e.ty, bound := e.bound ++ f.bound.filter (!e.bound.contains ·), spoiled := e.spoiled || f.spoiled,
    nils := e.nils.filter (f.nils.contains ·) }

def look (l : List (Nat × Option Ent)) : Env := fun z =>
  if z.1 = 1 then (l.find? (·.1 == z.2)).bind (·.2) else none

/-- `ns` are all the variables of the function. Both ways must have the same ones. -/
def join (ns : List Nat) (c d : Env) : Option Env :=
  if ns.all fun y => (c (1, y)).map (·.ty) == (d (1, y)).map (·.ty) then
    some (look (ns.map fun y => (y, (c (1, y)).bind fun e => (d (1, y)).map e.join))) else none

/-- `d` knows at least what `c` does. -/
def _root_.Vestra.Stores.Ent.le (d c : Ent) : Bool :=
  d.ty == c.ty && c.nils.all (d.nils.contains ·) && (c.spoiled || !d.spoiled) && d.bound.all (c.bound.contains ·)

def le (ns : List Nat) (d c : Env) : Bool := ns.all fun y => match d (1, y), c (1, y) with
  | some d, some c => d.le c
  | none, none => true
  | _, _ => false

/-- Go round a loop until nothing is learnt. -/
def settle (ns : List Nat) (f : Env → Option Env) : Nat → Env → Option Env
  | 0, _ => none
  | k + 1, c => do
    let d ← f c
    if le ns d c then some c else
      let c ← join ns c d
      settle ns f k c

def check (P : Prog) (ns : List Nat) : Env → Stmt → Option Env
  | c, .skip => some c
  | c, .seq a b => (check P ns c a).bind (check P ns · b)
  | c, .ite a b => do
    let d ← check P ns c a
    let e ← check P ns c b
    join ns d e
  | c, .ifNil y p a b => do
    let (_, t) ← place c (1, y) p .r
    match t with
    | .opt _ =>
      let c := access c (1, y) p .r
      let d ← check P ns (addNils c (1, y) [p]) a
      let e ← check P ns c b
      join ns d e
    | _ => none
  | c, .loop a => settle ns (check P ns · a) 20 c
  | c, .base q => if keeps c q then Stores.check c (inFrame 1 q) else none
  | c, .raw x k => fresh c (1, x) { ty := .view k .int, bound := [] }
  | c, .call x f ys => do
    let F ← P f
    let (c, es) ← args c ys
    if es.map (·.ty) = F.params.map (·.ty) then
      fresh c (1, x) { ty := F.ret, bound := inner F.ret (gather F es) } else none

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
  match check P F.names F.start F.body with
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

/-- The next choice. When none are left it is `false`. -/
def pick (s : St) : Bool × St := (s.picks.head?.getD false, { s with picks := s.picks.tail })

/-- At most `n` rounds. -/
def rounds (f : St → Res St) : Nat → St → Res St
  | 0, _ => .trap
  | n + 1, s => if (pick s).1 then (f (pick s).2).bind (rounds f n) else .ok (pick s).2

def exec (callee : Callee) (n d : Nat) : St → Stmt → Res St
  | s, .skip => .ok s
  | s, .seq a b => (exec callee n d s a).bind (exec callee n d · b)
  | s, .ite a b => if (pick s).1 then exec callee n d (pick s).2 a else exec callee n d (pick s).2 b
  | s, .ifNil y p a b => (at_ s (d, y) p .r).bind fun r => match r.2.2.2 with
    | .nil => exec callee n d r.1 a
    | .some_ _ => exec callee n d r.1 b
    | _ => .stuck
  | s, .loop a => rounds (exec callee n d · a) n s
  | s, .base q => step s (inFrame d q)
  | s, .raw x k => (step s (.int (0, s.next))).bind fun s' => step s' (.borrow (d, x) k (0, s.next) [])
  | s, .call x f ys => (enter d s 0 ys).bind fun s => callee (d + 1) s f (d, x)

/-- Drop what is left of a frame. A linear value among it is lost, and the machine is stuck. -/
def leave (d : Nat) (s : St) : List Nat → Res St
  | [] => .ok s
  | y :: ys => if (s.store (d, y)).isNone then leave d s ys else (step s (.drop (d, y))).bind (leave d · ys)

/-- With at most `n` calls nested, and `n` rounds of a loop. Running out is a stop, and no error of the
checker. -/
def callFn (P : Prog) : Nat → Callee
  | 0, _, _, _, _ => .trap
  | n + 1, d, s, f, x =>
    match P f with
    | none => .stuck
    | some F => (exec (callFn P n) n d s F.body).bind fun s =>
      (step s (.move x (d, F.result))).bind (leave d · F.names)

/-- Run function `f`, which takes no arguments, with these choices. Its frame is 2, and its result goes
to `(1, 0)`. -/
def run (P : Prog) (n : Nat) (picks : List Bool) (f : Nat) : Res St :=
  exec (callFn P n) n 1 { St.empty with picks } (.call 0 f [])

end Vestra.Stores.Joined
