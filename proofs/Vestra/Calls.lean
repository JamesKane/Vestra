import Vestra.Straight
/-
Step 2 of the proof of docs/05-core-calculus.md: calls and signatures.

Each function is checked alone, and a caller sees only its signature. A `read` or
`inout` parameter is a view that the caller made of the place it lends; a `sink`
parameter is a value. Functions may call each other, and themselves.

Two kinds of function are not checked but trusted, as `RawMemory` code is: `mint`
makes a view of what one of its parameters views, and `fresh` hands out storage that
nothing else reaches. What they owe is in `Fn.ok`.

The theorem is `sound`: if every function is accepted, no call ever gets stuck.
-/
namespace Vestra.Calls
open Vestra (Mode Ty Var conflict)

/-! ## The language -/

inductive Stmt
  | int (x : Var) | lin (x : Var)
  | borrow (x : Var) (k : Mode) (y : Var)
  | reborrow (x : Var) (k : Mode) (y : Var)
  | use (k : Mode) (y : Var)
  | useVia (k : Mode) (y : Var)
  | move (x y : Var)
  | copy (x y : Var)
  | drop (x : Var)
  | consume (x : Var)
  | call (x : Var) (f : Nat) (ys : List Var)      -- var x = f(ys...), each moved
  deriving Repr

def Stmt.names : Stmt → List Var
  | .int x | .lin x | .use _ x | .useVia _ x | .drop x | .consume x => [x]
  | .borrow x _ y | .reborrow x _ y | .move x y | .copy x y => [x, y]
  | .call x _ ys => x :: ys

inductive Body
  | code (p : List Stmt) (ret : Var)
  | mint (i : Nat) (k : Mode)          -- raw: a view of what parameter `i` views
  | fresh (k : Mode)                   -- raw: a view of new storage
  deriving Repr

structure Param where
  ty : Ty
  lent : Bool := false                 -- `read` or `inout`: the place is the caller's
  deriving Repr

structure Fn where
  params : List Param
  ret : Ty
  by_ : List Nat                       -- `@bounded(by: ...)`
  disjoint : Bool := false
  body : Body
  deriving Repr

abbrev Prog := Nat → Option Fn

/-- Every variable a function can set. -/
def Fn.names (F : Fn) : List Var :=
  List.range F.params.length ++ match F.body with
    | .code p r => r :: p.flatMap Stmt.names
    | _ => []

/-! ## The checker -/

/-- A source: the variable `x`, what `x` views, or what parameter `i` came with. -/
inductive Src | var (x : Var) | thru (x : Var) | own (i : Nat)
  deriving DecidableEq, Repr

def Src.root : Src → Option Var
  | .var x | .thru x => some x
  | .own _ => none

structure Ent where
  ty : Ty
  bound : List (Src × Mode)
  spoiled : Bool
  deriving Repr

abbrev Env := Var → Option Ent

def hit (e : Ent) (x : Var) (k : Mode) : Bool :=
  e.bound.any fun s => s.1.root == some x && conflict k s.2

/-- An access to each of `xs`. -/
def access (c : Env) (xs : List Var) (k : Mode) : Env := fun y =>
  (c y).map fun e => { e with spoiled := e.spoiled || xs.any (hit e · k) }

def again (m : Mode) (y : Var) (k : Mode) (b : List (Src × Mode)) : List (Src × Mode) :=
  if m = .r then b else (.thru y, k) :: b

def lower (dis : Bool) (b : List (Src × Mode)) : List (Src × Mode) :=
  if dis then b.map fun s => (s.1, .r) else b

/-- The bound of a result, from the signature and the arguments alone. -/
def gather (c : Env) (F : Fn) (ys : List Var) : List (Src × Mode) :=
  F.by_.flatMap fun i => match ys[i]? with
    | some y => match c y with
      | some e => lower F.disjoint e.bound
      | none => []
    | none => []

/-- Argument `y` may be given for `p`, together with the others. -/
def argOk (c : Env) (ys : List Var) (y : Var) (p : Param) : Bool :=
  match c y with
  | some e => decide (e.ty = p.ty) && !e.spoiled && !ys.any (hit e · .w)
  | none => false

def check (P : Prog) (c : Env) : Stmt → Option Env
  | .int x => if (c x).isNone then some (set c x (some ⟨.int, [], false⟩)) else none
  | .lin x => if (c x).isNone then some (set c x (some ⟨.lin, [], false⟩)) else none
  | .borrow x k y =>
    match c x, c y with
    | none, some e =>
      if e.spoiled then none
      else some (set (access c [y] k) x (some ⟨.view k, (.var y, k) :: e.bound, false⟩))
    | _, _ => none
  | .reborrow x k y =>
    match c x, c y with
    | none, some ⟨.view m, b, false⟩ =>
      if k = .w ∧ m = .r then none
      else some (set (access c [y] k) x (some ⟨.view k, again m y k b, false⟩))
    | _, _ => none
  | .use k y =>
    match c y with
    | some e => if e.spoiled then none else some (access c [y] k)
    | none => none
  | .useVia k y =>
    match c y with
    | some ⟨.view m, _, false⟩ => if k = .w ∧ m = .r then none else some (access c [y] k)
    | _ => none
  | .move x y =>
    match c x, c y with
    | none, some e =>
      if e.spoiled then none else some (set (set (access c [y] .w) y none) x (some e))
    | _, _ => none
  | .copy x y =>
    match c x, c y with
    | none, some ⟨.view .r, b, false⟩ => some (set (access c [y] .r) x (some ⟨.view .r, b, false⟩))
    | _, _ => none
  | .drop x =>
    match c x with
    | some e => if e.ty = .lin then none else some (set (access c [x] .w) x none)
    | none => none
  | .consume x =>
    match c x with
    | some e => if e.ty = .lin then some (set (access c [x] .w) x none) else none
    | none => none
  | .call x f ys =>
    match c x, P f with
    | none, some F =>
      if ys.Nodup ∧ ys.length = F.params.length ∧ (ys.zip F.params).all (fun a => argOk c ys a.1 a.2) then
        some (set (fun z => if z ∈ ys then none else access c ys .w z) x
          (some ⟨F.ret, gather c F ys, false⟩))
      else none
    | _, _ => none

def checkAll (P : Prog) (c : Env) : List Stmt → Option Env
  | [] => some c
  | q :: p => (check P c q).bind (checkAll P · p)

/-- What a function knows when it starts. -/
def Fn.start (F : Fn) : Env := fun i => (F.params[i]?).map fun p =>
  ⟨p.ty, match p.ty with | .view m => [(.own i, m)] | _ => [], false⟩

def canWrite : Ty → Bool
  | .view .w => true
  | _ => false

def Fn.writes (F : Fn) (i : Nat) : Bool := (F.params[i]?).any (canWrite ·.ty)

/-- §5.4, from the signature alone: a result that can write needs a source that can
write, or `@disjoint`. -/
def Fn.writable (F : Fn) : Bool := !canWrite F.ret || F.disjoint || F.by_.any F.writes

/-- §5.4: the sources of a `@disjoint` function cannot write. -/
def Fn.disjointOk (F : Fn) : Bool := !F.disjoint || F.by_.all (!F.writes ·)

/-- A source a returned view may have. -/
def Fn.gives (F : Fn) : Src → Bool
  | .own i => F.by_.contains i
  | .thru x => F.by_.contains x && (F.params[x]?).any (·.lent)
  | .var _ => false

/-- All but the rule for results that can write. -/
def Fn.core (P : Prog) (F : Fn) : Bool :=
  F.disjointOk && match F.body with
  | .code p r =>
    match checkAll P F.start p with
    | some c =>
      (match c r with
        | some e => decide (e.ty = F.ret) && !e.spoiled && e.bound.all (F.gives ·.1)
        | none => false) &&
      F.names.all fun y => y == r || !(c y).any (·.ty == .lin)
    | none => false
  /- The two obligations of a raw author. A `mint` that can write must be made from a
  parameter that can write: it may not rely on the caller. -/
  | .mint i k => F.ret == .view k && F.by_.contains i && F.params.all (·.ty != .lin) &&
      (F.params[i]?).any fun p => match p.ty with | .view m => !(k == .w && m == .r) | _ => false
  | .fresh k => F.ret == .view k && F.params.all (·.ty != .lin)

def Fn.ok (P : Prog) (F : Fn) : Bool := F.writable && F.core P

/-! ## The machine -/

/-- A frame and a variable of it. Frame 0 is the storage that `fresh` hands out. -/
abbrev Loc := Nat × Nat

structure Tag where
  id : Nat
  loc : Loc
  mode : Mode
  deriving DecidableEq, Repr

inductive Val | int | lin | view (t : Tag) (from_ : List Nat)
  deriving DecidableEq, Repr

structure St where
  store : Loc → Option Val
  live : List Tag
  next : Nat

def put (f : Loc → Option Val) (l : Loc) (v : Option Val) : Loc → Option Val :=
  fun m => if m = l then v else f m

def touch (live : List Tag) (l : Loc) (through : List Nat) (k : Mode) : List Tag :=
  live.filter fun u => !(u.loc == l && conflict k u.mode && !through.contains u.id)

def via (d : Nat) (s : St) (k : Mode) (y : Var) : Option (Tag × List Nat × List Tag) :=
  match s.store (d, y) with
  | some (.view t a) =>
    let L := touch s.live (d, y) [] .r
    if t ∈ L ∧ (s.store t.loc).isSome ∧ ¬(k = .w ∧ t.mode = .r) then some (t, a, touch L t.loc a k)
    else none
  | _ => none

/-- `out` is running out of depth, which is no error of the program. -/
inductive Res (α : Type) | ok (a : α) | stuck | out

def Res.of {α} : Option α → Res α
  | some a => .ok a
  | none => .stuck

/-- One statement of frame `d`, other than a call. -/
def step (d : Nat) (s : St) : Stmt → Option St
  | .int x => if (s.store (d, x)).isNone then some { s with store := put s.store (d, x) (some .int) } else none
  | .lin x => if (s.store (d, x)).isNone then some { s with store := put s.store (d, x) (some .lin) } else none
  | .borrow x k y =>
    if (s.store (d, x)).isNone ∧ (s.store (d, y)).isSome then
      let t : Tag := ⟨s.next, (d, y), k⟩
      some ⟨put s.store (d, x) (some (.view t [t.id])), t :: touch s.live (d, y) [] k, s.next + 1⟩
    else none
  | .reborrow x k y =>
    if (s.store (d, x)).isNone then
      match via d s k y with
      | some (t, a, L) =>
        let t' : Tag := ⟨s.next, t.loc, k⟩
        some ⟨put s.store (d, x) (some (.view t' (t'.id :: a))), t' :: L, s.next + 1⟩
      | none => none
    else none
  | .use k y =>
    if (s.store (d, y)).isSome then some { s with live := touch s.live (d, y) [] k } else none
  | .useVia k y =>
    match via d s k y with
    | some (_, _, L) => some { s with live := L }
    | none => none
  | .move x y =>
    match s.store (d, x), s.store (d, y) with
    | none, some v =>
      some ⟨put (put s.store (d, y) none) (d, x) (some v), touch s.live (d, y) [] .w, s.next⟩
    | _, _ => none
  | .copy x y =>
    match s.store (d, x), s.store (d, y) with
    | none, some (.view t a) =>
      if t.mode = .r then
        some ⟨put s.store (d, x) (some (.view t a)), touch s.live (d, y) [] .r, s.next⟩
      else none
    | _, _ => none
  | .drop x =>
    match s.store (d, x) with
    | some .lin => none
    | some _ => some ⟨put s.store (d, x) none, touch s.live (d, x) [] .w, s.next⟩
    | none => none
  | .consume x =>
    match s.store (d, x) with
    | some .lin => some ⟨put s.store (d, x) none, touch s.live (d, x) [] .w, s.next⟩
    | _ => none
  | .call .. => none

/-- Move the arguments into the callee's new frame. Moving ends every borrow of them. -/
def enter (d : Nat) (s : St) (ys : List Var) : St where
  store l := if l.1 = d + 1 then ys[l.2]?.bind fun y => s.store (d, y)
    else if l.1 = d ∧ l.2 ∈ ys then none else s.store l
  live := s.live.filter fun u => !(u.loc.1 == d && ys.contains u.loc.2)
  next := s.next

/-- The end of a frame: its storage is gone, with every borrow of it. -/
def leave (d : Nat) (s : St) : St where
  store l := if l.1 = d then none else s.store l
  live := s.live.filter fun u => u.loc.1 != d
  next := s.next

abbrev Callee := Nat → St → Nat → Res (St × Val)

def exec (callee : Callee) (d : Nat) (s : St) (q : Stmt) : Res St :=
  match q with
  | .call x f ys =>
    if (s.store (d, x)).isNone ∧ ys.Nodup ∧ ∀ y ∈ ys, (s.store (d, y)).isSome then
      match callee (d + 1) (enter d s ys) f with
      | .ok (s', v) => .ok { s' with store := put s'.store (d, x) (some v) }
      | .stuck => .stuck
      | .out => .out
    else .stuck
  | q => .of (step d s q)

def execAll (callee : Callee) (d : Nat) (s : St) : List Stmt → Res St
  | [] => .ok s
  | q :: p => match exec callee d s q with
    | .ok s' => execAll callee d s' p
    | .stuck => .stuck
    | .out => .out

/-- Leave frame `d` with result `v`, unless a linear value would be lost. -/
def finish (F : Fn) (d : Nat) (s : St) (r : Option Var) (v : Val) : Res (St × Val) :=
  if F.names.any fun y => some y != r && s.store (d, y) == some .lin then .stuck
  else .ok (leave d s, v)

/-- Call function `f`, whose arguments are already in frame `d`. -/
def callFn (P : Prog) : Nat → Callee
  | 0, _, _, _ => .out
  | n + 1, d, s, f =>
    match P f with
    | none => .stuck
    | some F => match F.body with
      | .code p r =>
        match execAll (callFn P n) d s p with
        | .ok s' => match s'.store (d, r) with
          | some v => finish F d s' (some r) v
          | none => .stuck
        | .stuck => .stuck
        | .out => .out
      | .mint i k =>                                  -- raw code: nobody checks the mode
        match s.store (d, i) with
        | some (.view t a) =>
          if t ∈ s.live ∧ (s.store t.loc).isSome then
            let t' : Tag := ⟨s.next, t.loc, k⟩
            finish F d ⟨s.store, t' :: touch s.live t.loc a k, s.next + 1⟩ none (.view t' (t'.id :: a))
          else .stuck
        | _ => .stuck
      | .fresh k =>
        let t : Tag := ⟨s.next, (0, s.next), k⟩
        finish F d ⟨put s.store t.loc (some .int), t :: s.live, s.next + 1⟩ none (.view t [t.id])

def St.empty : St := ⟨fun _ => none, [], 0⟩

/-- Run function `f`, which takes no arguments, with at most `n` calls nested. -/
def run (P : Prog) (n : Nat) (f : Nat) : Res (St × Val) := callFn P n 1 .empty f

end Vestra.Calls
