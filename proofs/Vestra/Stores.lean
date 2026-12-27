import Vestra.Straight
/-
Step 3 of the proof of docs/05-core-calculus.md: values inside values. Pairs, optionals,
known `nil`, and stores through views, in one frame. Calls are step 2, and the two are
not joined yet.

A pair stands for any struct: a struct with more fields is a pair of pairs. A place is a
variable and a path; the step `star` goes through a view.
-/
namespace Vestra.Stores
open Vestra (Mode conflict)

/-- A frame, and a variable of it. The examples here have one frame, 0, and write `n` for
`(0, n)`; `Vestra/Joined.lean` uses the others. -/
abbrev Var := Nat × Nat
instance (n : Nat) : OfNat Var n := ⟨(0, n)⟩

def set {α} (f : Var → Option α) (x : Var) (v : Option α) : Var → Option α :=
  fun y => if y = x then v else f y
@[simp] theorem set_self {α} (f : Var → Option α) (x v) : set f x v x = v := by simp [set]
theorem set_ne {α} (f : Var → Option α) {x y : Var} (v) (h : y ≠ x) : set f x v y = f y := by simp [set, h]

/-- The last two are for closures, in `Vestra/Joined.lean`: the code of function `g`, and the captures of
some closure of signature `k`, of which nothing else is known. No value here has the type `obj`. -/
inductive Ty | int | lin | view (m : Mode) (t : Ty) | pair (a b : Ty) | opt (t : Ty)
  | code (g : Nat) | obj (once : Bool) (k : Nat)
  deriving DecidableEq, Repr

inductive Step | fst | snd | star
  deriving DecidableEq, Repr
abbrev Path := List Step

/-- Over any names `V`, so that a function's own code need not name its frame. -/
inductive StmtOf (V : Type)
  | int (x : V) | lin (x : V) | nil (x : V) (t : Ty) | code (x : V) (g : Nat)
  | borrow (x : V) (k : Mode) (y : V) (p : Path)
  | bind (x : V) (k : Mode) (y : V) (p : Path)   -- a view of what is in the optional place y.p
  | copy (x : V) (y : V) (p : Path)
  | move (x y : V)
  | pair (x y z : V)                       -- var x = P(y, z), both moved
  | unpack (x y z : V)                     -- var (y, z) = x
  | take (x : V) (y : V) (p : Path)      -- var x = y.p.take()
  | unwrap (x y : V)                       -- var x = y!
  | store (y : V) (p : Path) (z : V)     -- y.p = z, moved
  | put (y : V) (p : Path) (z : V)       -- y.p.put(z)
  | use (k : Mode) (y : V) (p : Path)      -- read or change an integer
  | drop (x : V) | consume (x : V)
  deriving Repr
abbrev Stmt := StmtOf Var

/-! ## Types -/

def Ty.linear : Ty → Bool
  | .lin => true
  | .pair a b => a.linear || b.linear
  | .opt t => t.linear
  | .obj once _ => once
  | _ => false

/-- Holds a view: may not outlive what it views. -/
def Ty.views : Ty → Bool
  | .view .. => true
  | .pair a b => a.views || b.views
  | .opt t => t.views
  | .obj .. => true
  | _ => false

def Ty.copyable : Ty → Bool
  | .int => true
  | .view m _ => m == .r
  | .pair a b => a.copyable && b.copyable
  | .opt t => t.copyable
  | .lin | .code _ | .obj .. => false

/-- Reaches no `MutSpan` and no closure. -/
def Ty.calm : Ty → Bool
  | .view m t => m == .r && t.calm
  | .pair a b => a.calm && b.calm
  | .opt t => t.calm
  | .obj .. => false
  | _ => true

/-- May be copied, and nothing can be written through it. -/
def Ty.still (t : Ty) : Bool := t.copyable && t.calm

/-- Holds a `Span`, not behind another view. Of a closure nothing is known. -/
def Ty.spans : Ty → Bool
  | .view m _ => m == .r
  | .pair a b => a.spans || b.spans
  | .opt t => t.spans
  | .obj .. => true
  | _ => false

def Mode.min : Mode → Mode → Mode
  | .w, m => m
  | .r, _ => .r

/-- The type of a place, and whether it may be written: not through a `Span`. -/
def Ty.at_ : Ty → Path → Option (Ty × Mode)
  | t, [] => some (t, .w)
  | .pair a _, .fst :: p => a.at_ p
  | .pair _ b, .snd :: p => b.at_ p
  | .view m t, .star :: p => (t.at_ p).map fun r => (r.1, Mode.min m r.2)
  | _, _ => none

/-! ## The checker -/

abbrev Src := Var × Path

structure Ent where
  ty : Ty
  bound : List (Src × Mode)
  spoiled : Bool := false
  nils : List Path := []                     -- the places in it known to be nil
  deriving Repr

abbrev Env := Var → Option Ent

/-- The same source, for reading only. -/
def down (b : Src × Mode) : Src × Mode := (b.1, .r)

def overlap (p q : Path) : Bool := p.isPrefixOf q || q.isPrefixOf p

def hit (e : Ent) (x : Var) (p : Path) (k : Mode) : Bool :=
  e.bound.any fun s => s.1.1 == x && overlap s.1.2 p && conflict k s.2

/-- An access spoils every view that holds an overlapping place, and a write ends what
was known of the place itself. -/
def access (c : Env) (x : Var) (p : Path) (k : Mode) : Env := fun y =>
  (c y).map fun e => { e with
    spoiled := e.spoiled || hit e x p k
    nils := if y = x ∧ k = .w then e.nils.filter (fun n => !overlap n p) else e.nils }

/-- The first view on the way is a `Span`, which is copied and not borrowed. -/
def Ty.throughSpan : Ty → Path → Bool
  | .pair a _, .fst :: p => a.throughSpan p
  | .pair _ b, .snd :: p => b.throughSpan p
  | .view m _, .star :: _ => m == .r
  | _, _ => false

def inner (t : Ty) (b : List (Src × Mode)) : List (Src × Mode) := if t.views then b else []

/-- Everything linear in it is known to be nil. -/
def consumed (nils : List Path) (p : Path) : Ty → Bool
  | .lin => false
  | .opt t => !t.linear || nils.contains p
  | .pair a b => consumed nils (p ++ [.fst]) a && consumed nils (p ++ [.snd]) b
  | .obj once _ => !once
  | _ => true

/-- Move a whole variable out. -/
def moveOut (c : Env) (y : Var) : Option (Env × Ent) :=
  match c y with
  | some e => if e.spoiled then none
    else some (set (access c y [] .w) y none, { e with bound := inner e.ty e.bound })
  | none => none

def fresh (c : Env) (x : Var) (e : Ent) : Option Env :=
  if (c x).isNone then some (set c x (some e)) else none

/-- An unspoiled variable, and a place in it that is used as `k`. -/
def place (c : Env) (y : Var) (p : Path) (k : Mode) : Option (Ent × Ty) :=
  match c y with
  | some e => match e.ty.at_ p with
    | some (t, m) => if e.spoiled || (k == .w && m == .r) then none else some (e, t)
    | none => none
  | none => none

/-- §5.4: a store through a view is a store into the view and into each of its sources. -/
def isDest (e : Ent) (y : Var) (p : Path) (d : Var) : Bool :=
  d == y || p.contains .star && e.bound.any (·.1.1 == d)

/-- Store a value with bound `b` at `y.p`, whose holder is `e`. No place may come to hold a
view of itself. -/
def spread (c : Env) (e : Ent) (y : Var) (p : Path) (b : List (Src × Mode)) : Option Env :=
  let into d := isDest e y p d && (c d).any (·.ty.views)
  if b.any fun s => into s.1.1 then none
  else some fun d => (c d).map fun f => if into d then { f with bound := f.bound ++ b } else f

def addNils (c : Env) (y : Var) (ns : List Path) : Env := fun d =>
  (c d).map fun f => if d = y then { f with nils := f.nils ++ ns } else f

def check (c : Env) : Stmt → Option Env
  | .int x => fresh c x { ty := .int, bound := [] }
  | .lin x => fresh c x { ty := .lin, bound := [] }
  | .code x g => fresh c x { ty := .code g, bound := [] }
  | .nil x t => fresh c x { ty := .opt t, bound := [], nils := [[]] }
  | .borrow x k y p => do
    let (e, t) ← place c y p k
    fresh (access c y p k) x { ty := .view k t, bound :=
      (if e.ty.throughSpan p then [] else [((y, p), k)]) ++
      (if p.contains .star || t.views then e.bound else []) }
  | .bind x k y p => do
    let (e, t) ← place c y p k
    match t with
    | .opt t => fresh (access c y p k) x { ty := .view k t, bound :=
      (if e.ty.throughSpan p then [] else [((y, p), k)]) ++
      (if p.contains .star || t.views then e.bound else []) }
    | _ => none
  | .copy x y p => do
    let (e, t) ← place c y p .r
    let nils := e.nils.filterMap fun n => if p.isPrefixOf n then some (n.drop p.length) else none
    if t.copyable then fresh (access c y p .r) x ⟨t, inner t e.bound, false, nils⟩
    else none
  | .move x y => do
    let (c, e) ← moveOut c y
    if x = y then none else fresh c x e
  | .pair x y z => do
    let (c, e) ← moveOut c y
    let (d, f) ← moveOut c z
    if hit e z [] .w || x = y || x = z then none
    else fresh d x ⟨.pair e.ty f.ty, e.bound ++ f.bound, false,
      e.nils.map (.fst :: ·) ++ f.nils.map (.snd :: ·)⟩
  | .unpack x y z => do
    let (c, e) ← moveOut c x
    match e.ty with
    | .pair a b =>
      if y = x || z = x then none else
      let c ← fresh c y { ty := a, bound := inner a e.bound }
      fresh c z { ty := b, bound := inner b e.bound }
    | _ => none
  | .take x y p => do
    let (e, t) ← place c y p .w
    match t with
    | .opt _ => fresh (addNils (access c y p .w) y [p]) x { ty := t, bound := inner t e.bound }
    | _ => none
  | .unwrap x y => do
    let (c, e) ← moveOut c y
    match e.ty with
    | .opt t => if x = y then none else fresh c x { ty := t, bound := e.bound }
    | _ => none
  | .store y p z => do
    let (c, f) ← moveOut c z
    if p = [] then                                       -- the whole variable: all is replaced
      match c y with
      | none => if y = z then none else some (set c y (some f))      -- it was moved out before
      | some e =>
        if e.ty ≠ f.ty || !consumed e.nils [] e.ty || hit f y [] .w then none
        else some (set (access c y [] .w) y (some f))
    else
      let (e, t) ← place c y p .w
      if t ≠ f.ty || !consumed e.nils p t || hit f y p .w then none
      else
        let c ← if t.views then spread (access c y p .w) e y p f.bound else some (access c y p .w)
        some (addNils c y (f.nils.map (p ++ ·)))
  | .put y p z => do
    let (c, f) ← moveOut c z
    let (e, t) ← place c y p .w
    if t ≠ .opt f.ty || hit f y p .w then none
    else if t.views then spread (access c y p .w) e y p f.bound else some (access c y p .w)
  | .use k y p => do
    let (_, t) ← place c y p k
    if t = .int then some (access c y p k) else none
  | .drop x => match c x with
    | some e => if consumed e.nils [] e.ty then some (set (access c x [] .w) x none) else none
    | none => none
  | .consume x => do
    let (c, e) ← moveOut c x
    if e.ty = .lin then some c else none

/-! ## The machine -/

/-- A variable and a way into its value: 0 and 1 into a pair, 2 into an optional. -/
abbrev Loc := Var × List Nat

structure Tag where
  id : Nat
  loc : Loc
  mode : Mode
  deriving DecidableEq, Repr

inductive Val | int | lin | code (g : Nat) | nil | some_ (v : Val) | pair (a b : Val) | view (t : Tag) (from_ : List Nat)
  deriving DecidableEq, Repr

def Val.get : Val → List Nat → Option Val
  | v, [] => some v
  | .pair a _, 0 :: p => a.get p
  | .pair _ b, 1 :: p => b.get p
  | .some_ v, 2 :: p => v.get p
  | _, _ => none

def Val.put : Val → List Nat → Val → Val
  | _, [], w => w
  | .pair a b, 0 :: p, w => .pair (a.put p w) b
  | .pair a b, 1 :: p, w => .pair a (b.put p w)
  | .some_ v, 2 :: p, w => .some_ (v.put p w)
  | v, _, _ => v

/-- Holds a linear value, which would be lost with it. -/
def Val.leaks : Val → Bool
  | .lin => true
  | .some_ v => v.leaks
  | .pair a b => a.leaks || b.leaks
  | _ => false

structure St where
  store : Var → Option Val
  live : List Tag
  next : Nat
  /-- The choices still to come, where the checker knows nothing of a condition. Used by `Vestra/Joined.lean`. -/
  picks : List Bool := []

def St.get (s : St) (l : Loc) : Option Val := (s.store l.1).bind (·.get l.2)
def St.put (s : St) (l : Loc) (w : Val) : St :=
  { s with store := fun x => if x = l.1 then (s.store x).map (·.put l.2 w) else s.store x }

def near (l m : Loc) : Bool := l.1 == m.1 && (l.2.isPrefixOf m.2 || m.2.isPrefixOf l.2)

/-- An access ends every borrow of overlapping storage that it excludes, except those it
is made through. -/
def touch (live : List Tag) (l : Loc) (through : List Nat) (k : Mode) : List Tag :=
  live.filter fun u => !(near u.loc l && conflict k u.mode && !through.contains u.id)

/-- `trap` is a defined stop, not an error of the checker. -/
inductive Res (α : Type) | ok (a : α) | stuck | trap

def Res.bind {α β} : Res α → (α → Res β) → Res β
  | .ok a, f => f a
  | .stuck, _ => .stuck
  | .trap, _ => .trap
instance : Monad Res := { pure := .ok, bind := Res.bind }
def Res.of {α} : Option α → Res α
  | some a => .ok a
  | none => .stuck

/-- Follow a path, reading each view on the way. The place, what it is reached through,
and whether every view on the way may write. -/
def walk (s : St) (l : Loc) (thr : List Nat) (m : Mode) : Path → List Tag → Option (Loc × List Nat × Mode × List Tag)
  | [], L => some (l, thr, m, L)
  | .fst :: p, L => walk s (l.1, l.2 ++ [0]) thr m p L
  | .snd :: p, L => walk s (l.1, l.2 ++ [1]) thr m p L
  | .star :: p, L =>
    match s.get l with
    | some (.view t a) =>
      let L := touch L l thr .r
      if t ∈ L then walk s t.loc a (Mode.min m t.mode) p L else none
    | _ => none

/-- Access `y.p` as `k`. -/
def at_ (s : St) (y : Var) (p : Path) (k : Mode) : Res (St × Loc × List Nat × Val) :=
  match walk s (y, []) [] .w p s.live with
  | some (l, thr, m, L) =>
    match s.get l with
    | some v => if k = .w ∧ m = .r then .stuck else .ok ({ s with live := touch L l thr k }, l, thr, v)
    | none => .stuck
  | none => .stuck

/-- Move a whole variable out. -/
def takeOut (s : St) (y : Var) : Res (St × Val) := do
  let (s, _, _, v) ← at_ s y [] .w
  return ({ s with store := set s.store y none }, v)

def bind_ (s : St) (x : Var) (v : Val) : Res St :=
  if (s.store x).isNone then .ok { s with store := set s.store x (some v) } else .stuck

def step (s : St) : Stmt → Res St
  | .int x => bind_ s x .int
  | .lin x => bind_ s x .lin
  | .code x g => bind_ s x (.code g)
  | .nil x _ => bind_ s x .nil
  | .borrow x k y p => do
    let (s, l, thr, _) ← at_ s y p k
    let t : Tag := ⟨s.next, l, k⟩
    bind_ { s with live := t :: s.live, next := s.next + 1 } x (.view t (t.id :: thr))
  | .bind x k y p => do
    let (s, l, thr, v) ← at_ s y p k
    match v with
    | .some_ _ =>
      let t : Tag := ⟨s.next, (l.1, l.2 ++ [2]), k⟩
      bind_ { s with live := t :: s.live, next := s.next + 1 } x (.view t (t.id :: thr))
    | .nil => .trap
    | _ => .stuck
  | .copy x y p => do
    let (s, _, _, v) ← at_ s y p .r
    bind_ s x v
  | .move x y => do
    let (s, v) ← takeOut s y
    bind_ s x v
  | .pair x y z => do
    let (s, v) ← takeOut s y
    let (s, w) ← takeOut s z
    bind_ s x (.pair v w)
  | .unpack x y z => do
    let (s, v) ← takeOut s x
    match v with
    | .pair a b => do let s ← bind_ s y a; bind_ s z b
    | _ => .stuck
  | .take x y p => do
    let (s, l, _, v) ← at_ s y p .w
    match v with
    | .nil | .some_ _ => bind_ (s.put l .nil) x v
    | _ => .stuck
  | .unwrap x y => do
    let (s, v) ← takeOut s y
    match v with
    | .some_ v => bind_ s x v
    | .nil => .trap
    | _ => .stuck
  | .store y p z => do
    let (s, w) ← takeOut s z
    if p = [] ∧ (s.store y).isNone then bind_ s y w else
    let (s, l, _, v) ← at_ s y p .w
    if v.leaks then .stuck else .ok (s.put l w)
  | .put y p z => do
    let (s, w) ← takeOut s z
    let (s, l, _, v) ← at_ s y p .w
    match v with
    | .nil => .ok (s.put l (.some_ w))
    | .some_ _ => .trap
    | _ => .stuck
  | .use k y p => do
    let (s, _, _, v) ← at_ s y p k
    if v = .int then .ok s else .stuck
  | .drop x => do
    let (s, v) ← takeOut s x
    if v.leaks then .stuck else .ok s
  | .consume x => do
    let (s, v) ← takeOut s x
    if v = .lin then .ok s else .stuck

/-! ## Whole programs -/

def checkAll (c : Env) : List Stmt → Option Env
  | [] => some c
  | q :: p => (check c q).bind (checkAll · p)

def run (s : St) : List Stmt → Res St
  | [] => .ok s
  | q :: p => (step s q).bind (run · p)

def Env.empty : Env := fun _ => none
def St.empty : St := { store := fun _ => none, live := [], next := 0 }

end Vestra.Stores
