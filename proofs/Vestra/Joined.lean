import Vestra.StoresLapse
/-
Steps 4 and 5. The joining of steps 2 and 3: functions, calls and signatures, over structs,
optionals, and stores through views; branches and loops, and leaving them early. The theorem is in `Vestra/JoinedProof.lean`.

Nothing new is said of statements: they are those of `Vestra/Stores.lean`, checked by the
same rules and run by the same machine. A frame is part of a variable's name.

- **When a function is checked**, its own variables are `(1, x)`, and `(0, i)` stands for
  whatever parameter `i` came with (`own(i)` in docs/05-core-calculus.md). No variable
  `(0, i)` exists: it is only a source.
- **A parameter that `moves`** may have the views behind it rearranged. What it came with is then two
  sources: the slots that it leads to (`slots i`), and what they held (`inside i`).
- **When it runs** in frame `d`, its variables are `(d, x)`, and `(0, n)` is storage that raw
  code hands out.

**A closure** is written out as its two words. The captures are a struct in the frame that wrote the
closure: the code of its body, and views of the places that it uses. The function value is a
`MutSpan` of them. `hide` forgets the type of the captures, and all that is left is a signature.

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
  | scope (a : Stmt)                                  -- {a}, which `exit 0` in it leaves
  | exit (k : Nat)                                    -- leave the k-th scope around it, from 0
  | panic                                             -- stop the program
  | forget (y : Nat) (p : Path)                       -- nothing, but what is known to be nil at y.p no longer is
  | claim (k : Mode) (y : Nat) (p : Path)             -- nothing, but it is checked as an access to y.p
  | lapse (x t : Nat)                                 -- drop the view t, through which x was made
  | hide (k x y : Nat)                                -- var x = y, as a closure of signature k
  | callv (once : Bool) (k x y : Nat) (ys : List Nat) -- var x = y(ys...), a closure of signature k
  deriving Repr

/-- Drops are written out. Both ways through an `if` must end with the same variables, and a
loop must end each round with those it began with: what one way alone has, it drops. -/
def block (p : List Stmt) : Stmt := p.foldr .seq .skip

/-- `while ? {a}` where `a` may use `exit 0` as `continue` and `exit 1` as `break`. A `return` puts the
result in its variable, drops the rest, and leaves a scope around the whole body. -/
def while_ (a : Stmt) : Stmt := .scope (.loop (.scope a))

/-! **Errors** need no statement of their own. `throws(E)` is sugar for a `Result` (§9), which is written here
as a struct of two optionals, one of them `nil`. -/

def result (t e : Ty) : Ty := .pair (.opt t) (.opt e)
/-- `var x = .ok(v)` and `var x = .err(v)`. They use `x + 1` and `x + 2`. -/
def ok_ (t e : Ty) (x v : Nat) : Stmt :=
  block [.base (.nil (x + 1) t), .base (.put (x + 1) [] v), .base (.nil (x + 2) e), .base (.pair x (x + 1) (x + 2))]
def err_ (t e : Ty) (x v : Nat) : Stmt :=
  block [.base (.nil (x + 1) t), .base (.nil (x + 2) e), .base (.put (x + 2) [] v), .base (.pair x (x + 1) (x + 2))]
/-- `match sink x { .ok(v): a, .err(e): b }`. It uses `y` and `y + 1`. That neither or both are there does
not happen, and the checker need not know it: it is a `panic`. -/
def match_ (x y v e : Nat) (a b : Stmt) : Stmt := block [.base (.unpack x y (y + 1)),
  .ifNil y [] (block [.base (.unwrap e (y + 1)), .base (.drop y), b])
    (.ifNil (y + 1) [] (block [.base (.unwrap v y), .base (.drop (y + 1)), a]) .panic)]
/-- `var v = try x`. On the error path `out` has the error in `e`: it wraps it, drops the rest, and leaves. -/
def try_ (x y v e : Nat) (out : Stmt) : Stmt := match_ x y v e .skip out
/-- `do {a} catch let e {b}`. In `a`, the error path of a `try` ends with `exit 0`. -/
def do_ (a b : Stmt) : Stmt := .scope (block [.scope (block [a, .exit 1]), b])

structure Param where
  ty : Ty
  lent : Bool := false                                -- `read` or `inout`: the place is the caller's
  moves : Bool := false                               -- the function may rearrange the views behind it
  deriving Repr, DecidableEq

structure Fn where
  params : List Param
  ret : Ty
  by_ : List Nat := []                                -- `@bounded(by: ...)`
  thru : List Nat := []                               -- `@bounded(through: ...)`, of parameters that move
  disjoint : Bool := false
  body : Stmt
  result : Nat                                        -- the variable returned
  deriving Repr

/-- The type of a closure. `how` is how its captures are reached: `.w`, by a `MutSpan` of them; `.r`,
by a `Span`, if it is `@shareable`; and `none`, if it is `linear` and owns them. -/
structure Sig where
  how : Option Mode := some .w
  params : List Param := []
  ret : Ty := .int
  by_ : List Nat := []
  deriving Repr

structure Prog where
  fn : Nat → Option Fn
  sig : Nat → Option Sig := fun _ => none
instance : CoeFun Prog fun _ => Nat → Option Fn := ⟨Prog.fn⟩

/-- How a function value holds captures of type `t`. -/
def held : Option Mode → Ty → Ty
  | some m, t => .view m t
  | none, t => t

/-- What the value holds is the captures of this type. -/
def capsOf : Option Mode → Ty → Option Ty
  | some m, .view j t => if m = j then some t else none
  | some _, _ => none
  | none, t => some t

/-- `t` is the captures of a closure of signature `k`: the code `g`, and what is captured. The body `g` is a
function that takes the captures first, and then what the signature says. Its result may not come from
the captures, and it rearranges nothing. Only a `linear` closure holds anything linear. -/
def Prog.closes (P : Prog) (once : Bool) (k : Nat) (t : Ty) : Bool :=
  match P.sig k, t with
  | some S, .pair (.code g) _ => S.how.isNone == once && (once || !t.linear) &&
    match P.fn g with
    | some F => match F.params with
      | q :: ps => F.thru.isEmpty && !q.moves && ps.all (!·.moves) && q.ty == held S.how t && ps == S.params && F.ret == S.ret && F.by_ == S.by_.map (· + 1)
      | [] => false
    | none => false
  | _, _ => false

/-- Names no closure type. -/
def plain : Ty → Bool
  | .view _ t | .opt t => plain t
  | .pair a b => plain a && plain b
  | .obj .. => false
  | _ => true

def inFrame (d : Nat) : StmtOf Nat → Stores.Stmt
  | .int x => .int (d, x)
  | .lin x => .lin (d, x)
  | .code x g => .code (d, x) g
  | .nil x t => .nil (d, x) t
  | .borrow x k y p => .borrow (d, x) k (d, y) p
  | .bind x k y p => .bind (d, x) k (d, y) p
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
  | .base (.int x) | .base (.lin x) | .base (.code x _) | .base (.nil x _) | .base (.borrow x ..) | .base (.bind x ..) | .base (.copy x ..)
  | .base (.move x _) | .base (.pair x ..) | .base (.take x ..) | .base (.unwrap x _) => [x]
  | .base (.store x ..) | .base (.put x ..) => [x]
  | .base _ => []
  | .raw x _ | .call x .. | .hide _ x _ | .callv _ _ x .. => [x]
  | .skip | .exit _ | .panic | .forget .. | .claim .. | .lapse .. => []
  | .seq a b | .ite a b | .ifNil _ _ a b => sets a ++ sets b
  | .loop a | .scope a => sets a

def Fn.names (F : Fn) : List Nat := List.range F.params.length ++ sets F.body

/-! ## The checker -/

def slots (i : Nat) : Src × Mode := (((0, i), [.fst]), .w)
def inside (i : Nat) : Src × Mode := (((0, i), [.star]), .r)
def isSlots (b : Src × Mode) : Bool := b == slots b.1.1.2

/-- The source of a copy: of what came from the slots of a parameter, it is what they hold. -/
def mark (b : Src × Mode) : Src × Mode := if isSlots b then inside b.1.1.2 else b

/-- The way can only lead to slots of a parameter, if to any: what else `e` may write holds no `Span`. -/
def leads (c : Env) (e : Ent) : Bool := e.bound.all fun b =>
  b.2 == .r || if b.1.1.1 = 0 then isSlots b else (c b.1.1).all (!·.ty.spans)

/-- As in step 3, but for a copy out of the slots behind a parameter. -/
def basic (c : Env) : StmtOf Nat → Option Env
  | .copy x y p => match place c (1, y) p .w with
    | some (e, t) => if p.contains .star && t.still && leads c e then
        fresh (access c (1, y) p .r) (1, x) ⟨t, inner t (e.bound.map mark), false,
          e.nils.filterMap fun n => if p.isPrefixOf n then some (n.drop p.length) else none⟩
      else Stores.check c (inFrame 1 (.copy x y p))
    | none => Stores.check c (inFrame 1 (.copy x y p))
  | q => Stores.check c (inFrame 1 q)

/-- A value with bound `b` may be stored behind `e`: it is what the slots of a parameter held, and `e` leads to
the slots of that parameter, or to variables of the function itself. -/
def returns (b : List (Src × Mode)) (e : Ent) : Bool :=
  b.all (fun a => a == inside a.1.1.2) && e.bound.all fun a =>
    a.2 == .r || a.1.1.1 != 0 || isSlots a && b.all (·.1.1.2 == a.1.1.2)

/-- §5.4: nothing that has a source is stored where the caller sees it, but what the slots of a parameter held
may go back there. And a closure is not assigned to a place that has one, nor put into an optional place. -/
def keeps (c : Env) : StmtOf Nat → Bool
  | .nil _ t => plain t
  | .store y p z | .put y p z => (c (1, z)).all (plain ·.ty) &&
    (!p.contains .star || match c (1, y), c (1, z) with
      | some e, some f => (inner f.ty f.bound).isEmpty || e.bound.all (·.1.1.1 != 0) || returns (inner f.ty f.bound) e
      | _, _ => true)
  | _ => true

/-- Move the arguments out, left to right. A later one may not disturb an earlier one. -/
def args (c : Env) : List Nat → Option (Env × List Ent)
  | [] => some (c, [])
  | y :: ys => do
    let (c, e) ← moveOut c (1, y)
    let (c, es) ← args c ys
    if ys.any (fun z => hit e (1, z) [] .w) then none else some (c, e :: es)

/-- What the arguments that move lead to, to write. -/
def aims (ps : List Param) (es : List Ent) : List (Src × Mode) :=
  (es.zip ps).flatMap fun q => if q.2.moves then q.1.bound.filter (·.2 == .w) else []

/-- What is held there. -/
def heldAt (c : Env) (w : List (Src × Mode)) : List (Src × Mode) :=
  w.flatMap fun b => if b.1.1.1 = 0 then [inside b.1.1.2] else match c b.1.1 with
    | some f => if f.ty.spans then f.bound.map down else []
    | none => []

/-- The caller's side of a parameter that moves. The function may put what one slot holds into another. So each
variable that the arguments may lead to is taken to hold what all of these slots hold, and so is a result made from
such an argument. A slot may not hold a view of a variable that the arguments lead to, if that has views itself;
and the slots are all variables of the caller, or all those of one parameter that moves in turn. -/
def mix (ps : List Param) (c : Env) (es : List Ent) : Option (Env × List Ent) :=
  if ps.all (!·.moves) then some (c, es) else
  let w := aims ps es
  let k := heldAt c w
  if w.all fun b =>
      (b.1.1.1 != 0 || isSlots b && k.all (· == inside b.1.1.2)) &&
      (c b.1.1).all (fun f => !f.ty.spans || !f.spoiled) &&
      k.all fun a => a.1.1 != b.1.1 || !(c b.1.1).any (·.ty.views)
  then some (fun z => (c z).map fun f => if w.any (·.1.1 == z) && f.ty.views then { f with bound := f.bound ++ k } else f,
    (es.zip ps).map fun q => if q.2.moves then { q.1 with bound := q.1.bound ++ k } else q.1)
  else none

/-- The bound of a result, from the signature and the arguments alone. -/
def gather (by_ : List Nat) (es : List Ent) : List (Src × Mode) :=
  by_.flatMap fun i => match es[i]? with
    | some e => e.bound
    | none => []

/-- The same, where a parameter may be listed by what it holds alone (`through`). Its place is then no source: `c` and `es` are what
was known before the call, and what all the slots held stands for each. -/
def yields (F : Fn) (c : Env) (es es' : List Ent) : List (Src × Mode) :=
  gather F.by_ es' ++ if F.thru.isEmpty then [] else heldAt c (aims F.params es)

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

/-- What is known at each way out of a statement: first its end, then `exit 0`, `exit 1` and so
on. `none` is a way that is not taken. -/
abbrev Outs := List (Option Env)

def join? (ns : List Nat) : Option Env → Option Env → Option (Option Env)
  | none, d => some d
  | c, none => some c
  | some c, some d => (join ns c d).map some

def joins (ns : List Nat) : Outs → Outs → Option Outs
  | [], m => some m
  | l, [] => some l
  | c :: l, d :: m => do
    let e ← join? ns c d
    let r ← joins ns l m
    some (e :: r)

/-- Go round a loop until nothing is learnt. It ends where it began, or by an exit. -/
def settle (ns : List Nat) (f : Env → Option Outs) : Nat → Env → Option Outs
  | 0, _ => none
  | k + 1, c => do
    let r ← f c
    match r with
    | some d :: r => if le ns d c then some (some c :: r) else
      let c ← join ns c d
      settle ns f k c
    | _ => some (some c :: r.tail)

/-- Nothing that overlaps `y.p` is known to be nil any more. -/
def forgetNils (c : Env) (y : Var) (p : Path) : Env := fun z =>
  (c z).map fun e => if z = y then { e with nils := e.nils.filter (fun n => !overlap n p) } else e

/-- Holds a `MutSpan`, not behind another view. -/
def canWrite : Ty → Bool
  | .view m _ => m == .w
  | .pair a b => canWrite a || canWrite b
  | .opt t => canWrite t
  | _ => false

/-- Code that cannot be reached is not looked at. -/
def check (P : Prog) (ns : List Nat) : Env → Stmt → Option Outs
  | c, .skip => some [some c]
  | c, .exit k => some (List.replicate (k + 1) none ++ [some c])
  | _, .panic => some []
  | c, .forget y p => some [some (forgetNils c (1, y) p)]
  | c, .claim k y p => some [some (access c (1, y) p k)]
  | c, .lapse x t => do
    let e ← c (1, x)
    let f ← c (1, t)
    let (c, _) ← moveOut c (1, t)
    if x ≠ t ∧ e.spoiled = false ∧ e.ty.flat ∧ canWrite f.ty ∧ (f.ty.at_ [.star]).isSome then
      some [some (set c (1, x) (some (e.cut (1, t))))] else none
  | c, .scope a => do
    match ← check P ns c a with
    | d :: e :: r => return (← join? ns d e) :: r
    | r => return r
  | c, .seq a b => do
    let r ← check P ns c a
    match r with
    | some d :: r => joins ns (none :: r) (← check P ns d b)
    | r => some r
  | c, .ite a b => do
    let d ← check P ns c a
    let e ← check P ns c b
    joins ns d e
  | c, .ifNil y p a b => do
    let (_, t) ← place c (1, y) p .r
    match t with
    | .opt _ =>
      let c := access c (1, y) p .r
      let d ← check P ns (addNils c (1, y) [p]) a
      let e ← check P ns c b
      joins ns d e
    | _ => none
  | c, .loop a => settle ns (check P ns · a) 20 c
  | c, .base q => if keeps c q then (basic c q).map ([some ·]) else none
  | c, .raw x k => (fresh c (1, x) { ty := .view k .int, bound := [] }).map ([some ·])
  | c, .call x f ys => do
    let F ← P f
    let (c, es) ← args c ys
    if es.map (·.ty) = F.params.map (·.ty) then do
      let (d, fs) ← mix F.params c es
      (fresh d (1, x) { ty := F.ret, bound := inner F.ret (yields F c es fs) }).map ([some ·])
    else none
  | c, .hide k x y => do
    let S ← P.sig k
    let (c, e) ← moveOut c (1, y)
    let t ← capsOf S.how e.ty
    if P.closes S.how.isNone k t && x != y then
      (fresh c (1, x) { e with ty := held S.how (.obj S.how.isNone k) }).map ([some ·]) else none
  | c, .callv once k x y ys => do
    let S ← P.sig k
    let (c, es) ← args c (y :: ys)
    if S.how.isNone = once ∧ es.map (·.ty) = held S.how (.obj once k) :: S.params.map (·.ty) then
      (fresh c (1, x) { ty := S.ret, bound := inner S.ret (gather (S.by_.map (· + 1)) es) }).map ([some ·]) else none

/-- What parameter `i` came with. If nothing can be written through it, its sources are only read. -/
def Param.came (p : Param) (i : Nat) : List (Src × Mode) :=
  if p.moves then [slots i, inside i] else [(((0, i), []), if p.ty.still then .r else .w)]

/-- What a function knows when it starts. -/
def Fn.start (F : Fn) : Env := fun z =>
  if z.1 = 1 then (F.params[z.2]?).map fun p => { ty := p.ty, bound := inner p.ty (p.came z.2) } else none

/-- §5.4: a result that can write needs a source that can write, or `@disjoint`. -/
def Fn.writable (F : Fn) : Bool :=
  !canWrite F.ret || F.disjoint || F.by_.any fun i => (F.params[i]?).any (canWrite ·.ty)

/-- A source that a returned view may have: what a listed parameter came with, or the place
it lends. -/
def Fn.gives (F : Fn) (s : Src) : Bool :=
  match s.1.1 with
  | 0 => F.by_.contains s.1.2 || F.thru.contains s.1.2 && s.2 == [.star]
  | 1 => F.by_.contains s.1.2 && (F.params[s.1.2]?).any (·.lent) && s.2.contains .star
  | _ => false

/-- All but the rule for results that can write. -/
def Fn.core (P : Prog) (F : Fn) : Bool :=
  match check P F.names F.start F.body with
  | some [some c] =>
    (match c (1, F.result) with
      | some e => decide (e.ty = F.ret) && !e.spoiled && (inner e.ty e.bound).all (F.gives ·.1)
      | none => false) &&
    F.names.all fun y => y == F.result || (c (1, y)).all fun e => consumed e.nils [] e.ty
  | _ => false

/-- §5.4: what `@disjoint` lists is lent `read`, there is something in the list, and the result can hold a view. -/
def Fn.disjointOk (F : Fn) : Bool :=
  !F.disjoint || F.ret.views && !F.by_.isEmpty && F.by_.all fun i => (F.params[i]?).any fun p =>
    p.lent && match p.ty with | .view .r _ => true | _ => false

/-- A function value that is called by a writable view of its captures. -/
def isFun : Option (Ty × Mode) → Bool
  | some (.view _ (.obj ..), _) => true
  | _ => false

/-- §5.7: a `sink` parameter may be moved from, but never assigned. Its storage is not lent to write either.
What it views is another matter, and so is a function value: a closure that calls one captures it by a
writable borrow, and assigns nothing. `own` has the types of the `sink` parameters. -/
def assigns (own : Nat → Option Ty) : Stmt → Bool
  | .base (.store y p _) | .base (.put y p _) | .base (.use .w y p) => (own y).isSome && !p.contains .star
  | .base (.take x y p) => (own x).isSome || (own y).isSome && !p.contains .star
  | .base (.borrow x .w y p) => (own x).isSome || (own y).any fun t => !p.contains .star && !isFun (t.at_ p)
  | .base (.bind x .w y p) => (own x).isSome || (own y).isSome && !p.contains .star
  | .seq a b | .ite a b | .ifNil _ _ a b => assigns own a || assigns own b
  | .loop a | .scope a => assigns own a
  | q => (sets q).any fun x => (own x).isSome

def Fn.sinks (F : Fn) (y : Nat) : Option Ty := (F.params[y]?).bind fun p => if p.lent then none else some p.ty

/-- The rules that the theorem does not need. -/
def Fn.declared (F : Fn) : Bool := F.writable && F.disjointOk && !assigns F.sinks F.body

def Fn.ok (P : Prog) (F : Fn) : Bool := F.declared && F.core P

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
def rounds (f : St → Res (Nat × St)) : Nat → St → Res (Nat × St)
  | 0, _ => .trap
  | n + 1, s => if (pick s).1 then (f (pick s).2).bind fun r => if r.1 = 0 then rounds f n r.2 else .ok r
    else .ok (0, (pick s).2)

/-- With the state comes how the statement ended: 0 is at its end, and k + 1 is by `exit k`. -/
def exec (callee : Callee) (n d : Nat) : St → Stmt → Res (Nat × St)
  | s, .skip => .ok (0, s)
  | s, .exit k => .ok (k + 1, s)
  | _, .panic => .trap
  | s, .forget .. | s, .claim .. => .ok (0, s)
  | s, .lapse _ t => (step s (.drop (d, t))).bind fun s => .ok (0, s)
  | s, .scope a => (exec callee n d s a).bind fun r => .ok (r.1 - 1, r.2)
  | s, .seq a b => (exec callee n d s a).bind fun r => if r.1 = 0 then exec callee n d r.2 b else .ok r
  | s, .ite a b => if (pick s).1 then exec callee n d (pick s).2 a else exec callee n d (pick s).2 b
  | s, .ifNil y p a b => (at_ s (d, y) p .r).bind fun r => match r.2.2.2 with
    | .nil => exec callee n d r.1 a
    | .some_ _ => exec callee n d r.1 b
    | _ => .stuck
  | s, .loop a => rounds (exec callee n d · a) n s
  | s, .base q => (step s (inFrame d q)).bind fun s => .ok (0, s)
  | s, .raw x k => ((step s (.int (0, s.next))).bind fun s' => step s' (.borrow (d, x) k (0, s.next) [])).bind fun s => .ok (0, s)
  | s, .call x f ys => ((enter d s 0 ys).bind fun s => callee (d + 1) s f (d, x)).bind fun s => .ok (0, s)
  | s, .hide _ x y => (step s (.move (d, x) (d, y))).bind fun s => .ok (0, s)
  -- the code is read out of the captures
  | s, .callv once _ x y ys => ((enter d s 0 (y :: ys)).bind fun s =>
      (at_ s (d + 1, 0) (if once then [.fst] else [.star, .fst]) .r).bind fun r => match r.2.2.2 with
        | .code g => callee (d + 1) r.1 g (d, x)
        | _ => .stuck).bind fun s => .ok (0, s)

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
    | some F => (exec (callFn P n) n d s F.body).bind fun r => if r.1 ≠ 0 then .stuck else
      (step r.2 (.move x (d, F.result))).bind (leave d · F.names)

/-- Run function `f`, which takes no arguments, with these choices. Its frame is 2, and its result goes
to `(1, 0)`. -/
def run (P : Prog) (n : Nat) (picks : List Bool) (f : Nat) : Res St :=
  (exec (callFn P n) n 1 { St.empty with picks } (.call 0 f [])).bind fun r => .ok r.2

end Vestra.Stores.Joined
