/-
Step 1 of the proof of docs/05-core-calculus.md: straight-line code.

Variables hold an integer, a `linear` value or a view. A view may be of any
variable, itself a view or not, and may be borrowed again. There are no calls,
branches, loops, structs, stores through a view of a view, or closures yet.

`check` is the rule in the specification; `step` is the machine, which knows
nothing of bounds. The theorem is `sound`: an accepted program never gets stuck
and loses no linear value.
-/
namespace Vestra

inductive Mode | r | w
  deriving DecidableEq, Repr

/-- Two accesses exclude each other when either one writes. -/
def conflict : Mode → Mode → Bool
  | .r, .r => false
  | _, _ => true

abbrev Var := Nat

inductive Stmt
  | int (x : Var)                      -- var x = 1
  | lin (x : Var)                      -- var x = L(...)
  | borrow (x : Var) (k : Mode) (y : Var)      -- var x = Span.of(y), MutSpan.of(&y)
  | reborrow (x : Var) (k : Mode) (y : Var)    -- var x = Span.of(y[0]), MutSpan.of(&y[0])
  | use (k : Mode) (y : Var)           -- read or change y
  | useVia (k : Mode) (y : Var)        -- read or change y[0]
  | move (x y : Var)                   -- var x = y
  | copy (x y : Var)                   -- var x = copy y, for a Span
  | drop (x : Var)                     -- end the life of a value that is not linear
  | consume (x : Var)                  -- consume a linear value
  deriving Repr

/-! ## The checker -/

inductive Ty | int | lin | view (m : Mode)
  deriving DecidableEq, Repr

/-- What is known of a variable. With places `x` and `x[0]` only, two places overlap
exactly when they have the same root, so a source is written as its root. -/
structure Ent where
  ty : Ty
  bound : List (Var × Mode)
  spoiled : Bool
  deriving Repr

abbrev Env := Var → Option Ent

def set {α} (f : Var → Option α) (x : Var) (v : Option α) : Var → Option α :=
  fun y => if y = x then v else f y

def hit (e : Ent) (x : Var) (k : Mode) : Bool :=
  e.bound.any fun s => s.1 == x && conflict k s.2

/-- The one central judgement: an access spoils every view that holds the place. -/
def access (c : Env) (x : Var) (k : Mode) : Env := fun y =>
  (c y).map fun e => { e with spoiled := e.spoiled || hit e x k }

/-- The bound of a view made through the view `y`. A `Span` is copied, not borrowed, so
what is made through one does not hold `y` itself. -/
def again (m : Mode) (y : Var) (k : Mode) (b : List (Var × Mode)) : List (Var × Mode) :=
  if m = .r then b else (y, k) :: b

theorem mem_again {m y k b s} (h : s ∈ b) : s ∈ again m y k b := by
  unfold again; split
  · exact h
  · exact List.mem_cons_of_mem _ h

def check (c : Env) : Stmt → Option Env
  | .int x => if (c x).isNone then some (set c x (some ⟨.int, [], false⟩)) else none
  | .lin x => if (c x).isNone then some (set c x (some ⟨.lin, [], false⟩)) else none
  | .borrow x k y =>
    match c x, c y with
    | none, some e =>
      if e.spoiled then none
      else some (set (access c y k) x (some ⟨.view k, (y, k) :: e.bound, false⟩))
    | _, _ => none
  | .reborrow x k y =>
    match c x, c y with
    | none, some ⟨.view m, b, false⟩ =>
      if k = .w ∧ m = .r then none
      else some (set (access c y k) x (some ⟨.view k, again m y k b, false⟩))
    | _, _ => none
  | .use k y =>
    match c y with
    | some e => if e.spoiled then none else some (access c y k)
    | none => none
  | .useVia k y =>
    match c y with
    | some ⟨.view m, _, false⟩ => if k = .w ∧ m = .r then none else some (access c y k)
    | _ => none
  | .move x y =>
    match c x, c y with
    | none, some e =>
      if e.spoiled then none else some (set (set (access c y .w) y none) x (some e))
    | _, _ => none
  | .copy x y =>
    match c x, c y with
    | none, some ⟨.view .r, b, false⟩ => some (set (access c y .r) x (some ⟨.view .r, b, false⟩))
    | _, _ => none
  | .drop x =>
    match c x with
    | some e => if e.ty = .lin then none else some (set (access c x .w) x none)
    | none => none
  | .consume x =>
    match c x with
    | some e => if e.ty = .lin then some (set (access c x .w) x none) else none
    | none => none

/-! ## The machine -/

/-- One borrow: which storage, and whether it may write. -/
structure Tag where
  id : Nat
  loc : Var
  mode : Mode
  deriving DecidableEq, Repr

/-- A view carries its tag, and the ids of that tag and of all it was made from. -/
inductive Val | int | lin | view (t : Tag) (from_ : List Nat)
  deriving DecidableEq, Repr

structure St where
  store : Var → Option Val
  live : List Tag
  next : Nat

/-- An access to storage `l` ends every borrow of it that it excludes, except those the
access is made through. -/
def touch (live : List Tag) (l : Var) (through : List Nat) (k : Mode) : List Tag :=
  live.filter fun u => !(u.loc == l && conflict k u.mode && !through.contains u.id)

/-- `none` means stuck. -/
def via (s : St) (k : Mode) (y : Var) : Option (Tag × List Nat × List Tag) :=
  match s.store y with
  | some (.view t a) =>
    let L := touch s.live y [] .r
    if t ∈ L ∧ (s.store t.loc).isSome ∧ ¬(k = .w ∧ t.mode = .r) then some (t, a, touch L t.loc a k)
    else none
  | _ => none

def step (s : St) : Stmt → Option St
  | .int x => if (s.store x).isNone then some { s with store := set s.store x (some .int) } else none
  | .lin x => if (s.store x).isNone then some { s with store := set s.store x (some .lin) } else none
  | .borrow x k y =>
    if (s.store x).isNone ∧ (s.store y).isSome then
      let t : Tag := ⟨s.next, y, k⟩
      some ⟨set s.store x (some (.view t [t.id])), t :: touch s.live y [] k, s.next + 1⟩
    else none
  | .reborrow x k y =>
    if (s.store x).isNone then
      match via s k y with
      | some (t, a, L) =>
        let t' : Tag := ⟨s.next, t.loc, k⟩
        some ⟨set s.store x (some (.view t' (t'.id :: a))), t' :: L, s.next + 1⟩
      | none => none
    else none
  | .use k y => if (s.store y).isSome then some { s with live := touch s.live y [] k } else none
  | .useVia k y =>
    match via s k y with
    | some (_, _, L) => some { s with live := L }
    | none => none
  | .move x y =>
    match s.store x, s.store y with
    | none, some v => some ⟨set (set s.store y none) x (some v), touch s.live y [] .w, s.next⟩
    | _, _ => none
  | .copy x y =>
    match s.store x, s.store y with
    | none, some (.view t a) =>
      if t.mode = .r then some ⟨set s.store x (some (.view t a)), touch s.live y [] .r, s.next⟩ else none
    | _, _ => none
  | .drop x =>
    match s.store x with
    | some .lin => none                              -- a linear value would be lost
    | some _ => some ⟨set s.store x none, touch s.live x [] .w, s.next⟩
    | none => none
  | .consume x =>
    match s.store x with
    | some .lin => some ⟨set s.store x none, touch s.live x [] .w, s.next⟩
    | _ => none

/-! ## The invariant -/

def Matches : Option Ent → Option Val → Prop
  | none, none => True
  | some e, some .int => e.ty = .int
  | some e, some .lin => e.ty = .lin
  | some e, some (.view t _) => e.ty = .view t.mode
  | _, _ => False

/-- `x` is an unspoiled view, known as `e`, with tag `t` made through `a`. -/
def Good (c : Env) (s : St) (x : Var) (e : Ent) (t : Tag) (a : List Nat) : Prop :=
  c x = some e ∧ e.spoiled = false ∧ s.store x = some (.view t a)

/-- The bound `e` holds place `x` at least as strongly as `m`. -/
def Holds (e : Ent) (x : Var) (m : Mode) : Prop :=
  ∃ k, (x, k) ∈ e.bound ∧ (m = .w → k = .w)

structure Inv (c : Env) (s : St) : Prop where
  dom : ∀ x, Matches (c x) (s.store x)
  /-- An unspoiled view has a live borrow of storage its bound names. -/
  one : ∀ x e t a, Good c s x e t a →
    t ∈ s.live ∧ t.id ∈ a ∧ t.loc ≠ x ∧ (s.store t.loc).isSome ∧ Holds e t.loc t.mode
  /-- Two unspoiled views that exclude each other: one was made from the other, and
  its bound says so. -/
  two : ∀ x y e f t u a b, x ≠ y → Good c s x e t a → Good c s y f u b →
    t.loc = u.loc → conflict t.mode u.mode = true →
    (Holds f x u.mode ∧ t.id ∈ b) ∨ (Holds e y t.mode ∧ u.id ∈ a)

/-! ## Lemmas -/

@[simp] theorem set_self {α} (f : Var → Option α) (x v) : set f x v x = v := by simp [set]
theorem set_ne {α} (f : Var → Option α) {x y : Var} (v) (h : y ≠ x) : set f x v y = f y := by
  simp [set, h]

theorem conflict_w (m : Mode) : conflict .w m = true := by cases m <;> rfl
theorem conflict_comm (a b : Mode) : conflict a b = conflict b a := by cases a <;> cases b <;> rfl

theorem mem_touch {L : List Tag} {l a k u} :
    u ∈ touch L l a k ↔ u ∈ L ∧ (u.loc = l → conflict k u.mode = true → u.id ∈ a) := by
  simp only [touch, List.mem_filter]
  by_cases h1 : u.loc = l <;> by_cases h2 : conflict k u.mode = true <;>
    by_cases h3 : u.id ∈ a <;> simp_all

/-- After an access, an entry that is still unspoiled is unchanged and was not hit. -/
theorem access_inv {c : Env} {x k y e} (h : access c x k y = some e) (hs : e.spoiled = false) :
    c y = some e ∧ hit e x k = false := by
  unfold access at h
  cases hc : c y with
  | none => simp [hc] at h
  | some f =>
    simp [hc] at h
    subst h
    simp at hs
    obtain ⟨h1, h2⟩ := hs
    have : hit f x k = false := h2
    obtain ⟨ty, b, sp⟩ := f
    simp only at h1 this
    subst h1
    simp [this]

theorem not_hit {e : Ent} {x k m} (h : hit e x k = false) (hh : Holds e x m) :
    conflict k m = false := by
  obtain ⟨j, hj, hm⟩ := hh
  have h2 : conflict k j = false := by
    simp only [hit, List.any_eq_false] at h
    simpa using h _ hj
  cases k <;> cases m <;> cases j <;> simp_all [conflict]

theorem matches_access {c : Env} {x k y v} (h : Matches (c y) v) : Matches (access c x k y) v := by
  unfold access
  cases hc : c y <;> cases v with
  | none => simp_all [Matches]
  | some v => cases v <;> simp_all [Matches]

theorem good_access {c : Env} {s : St} {L z k x e t a}
    (h : Good (access c z k) { s with live := L } x e t a) : Good c s x e t a ∧ hit e z k = false := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h4, h5⟩ := access_inv h1 h2
  exact ⟨⟨h4, h2, h3⟩, h5⟩

/-- An access keeps the invariant if every view the checker leaves unspoiled keeps its borrow. -/
theorem inv_access {c : Env} {s : St} {L z k} (I : Inv c s)
    (keep : ∀ x e t a, Good c s x e t a → hit e z k = false → t ∈ L) :
    Inv (access c z k) { s with live := L } where
  dom x := matches_access (I.dom x)
  one x e t a h := by
    obtain ⟨g, nh⟩ := good_access h
    exact ⟨keep x e t a g nh, (I.one x e t a g).2⟩
  two x y e f t u a b ne h1 h2 := I.two x y e f t u a b ne (good_access h1).1 (good_access h2).1

/-- An access to a variable itself. -/
theorem keep_root {c : Env} {s : St} {z k j} (I : Inv c s) (hj : ∀ m, conflict j m = true → conflict k m = true)
    {x e t a} (g : Good c s x e t a) (nh : hit e z k = false) : t ∈ touch s.live z [] j := by
  obtain ⟨h1, _, _, _, h5⟩ := I.one x e t a g
  refine mem_touch.2 ⟨h1, fun hl hc => ?_⟩
  subst hl
  have := not_hit nh h5
  simp [hj _ hc] at this

/-- An access through the view `z`. -/
theorem keep_via {c : Env} {s : St} {z k ez tz az} (I : Inv c s) (gz : Good c s z ez tz az)
    (hk : ¬(k = .w ∧ tz.mode = .r))
    {x e t a} (g : Good c s x e t a) (nh : hit e z k = false) :
    t ∈ touch (touch s.live z [] .r) tz.loc az k := by
  refine mem_touch.2 ⟨keep_root I (by intro m; cases k <;> cases m <;> simp [conflict]) g nh, fun hl hc => ?_⟩
  by_cases hxz : x = z
  · subst hxz
    obtain ⟨g1, _, g3⟩ := g
    obtain ⟨_, _, z3⟩ := gz
    rw [g3] at z3
    simp at z3
    obtain ⟨rfl, rfl⟩ := z3
    exact (I.one _ _ _ _ ⟨g1, by assumption, g3⟩).2.1
  · have hcz : conflict tz.mode t.mode = true := by
      revert hc hk; cases k <;> cases tz.mode <;> cases t.mode <;> simp [conflict]
    rcases I.two z x ez e tz t az a (Ne.symm hxz) gz g hl.symm hcz with ⟨hh, _⟩ | ⟨_, h⟩
    · have := not_hit nh hh
      simp [hc] at this
    · exact h

/-- What `via` does when the checker allows it. -/
theorem via_ok {c : Env} {s : St} {z k m b} (I : Inv c s) (hz : c z = some ⟨.view m, b, false⟩)
    (hk : ¬(k = .w ∧ m = .r)) :
    ∃ t a, Good c s z ⟨.view m, b, false⟩ t a ∧ t.mode = m ∧
      via s k z = some (t, a, touch (touch s.live z [] .r) t.loc a k) := by
  have hd := I.dom z
  rw [hz] at hd
  cases hv : s.store z with
  | none => simp [hv, Matches] at hd
  | some v =>
    cases v with
    | int => simp [hv, Matches] at hd
    | lin => simp [hv, Matches] at hd
    | view t a =>
      simp [hv, Matches] at hd
      subst hd
      have g : Good c s z ⟨.view t.mode, b, false⟩ t a := ⟨hz, rfl, hv⟩
      obtain ⟨h1, _, h3, h4, _⟩ := I.one _ _ _ _ g
      refine ⟨t, a, g, rfl, ?_⟩
      have hm : t ∈ touch s.live z [] .r := mem_touch.2 ⟨h1, fun h => absurd h h3⟩
      simp only [via, hv]
      rw [ite_eq_left ⟨hm, h4, hk⟩]

/-- Filling an empty variable. A new view must be right by itself, and with every other. -/
theorem inv_set {c : Env} {s : St} {x : Var} {e : Ent} {v : Val} {L n} (I : Inv c s)
    (hx : c x = none) (hm : Matches (some e) (some v)) (hL : ∀ t ∈ s.live, t ∈ L)
    (one : ∀ t a, v = .view t a → e.spoiled = false →
      t ∈ L ∧ t.id ∈ a ∧ (s.store t.loc).isSome ∧ Holds e t.loc t.mode)
    (two : ∀ y f t u a b, v = .view t a → e.spoiled = false → Good c s y f u b → t.loc = u.loc →
      conflict t.mode u.mode = true →
      (Holds f x u.mode ∧ t.id ∈ b) ∨ (Holds e y t.mode ∧ u.id ∈ a)) :
    Inv (set c x (some e)) ⟨set s.store x (some v), L, n⟩ := by
  have hsx : s.store x = none := by
    have := I.dom x
    rw [hx] at this
    cases h : s.store x <;> simp_all [Matches]
  have back : ∀ {y f u b}, y ≠ x →
      Good (set c x (some e)) ⟨set s.store x (some v), L, n⟩ y f u b → Good c s y f u b := by
    intro y f u b hy ⟨h1, h2, h3⟩
    exact ⟨by rwa [set_ne _ _ hy] at h1, h2, by simpa [set_ne _ _ hy] using h3⟩
  have front : ∀ {f u b},
      Good (set c x (some e)) ⟨set s.store x (some v), L, n⟩ x f u b →
      f = e ∧ v = .view u b ∧ e.spoiled = false := by
    intro f u b ⟨h1, h2, h3⟩
    simp at h1 h3
    subst h1
    exact ⟨rfl, h3, h2⟩
  have old : ∀ l, (s.store l).isSome → l ≠ x := by
    intro l hl h; subst h; simp [hsx] at hl
  refine ⟨fun y => ?_, fun y f u b g => ?_, fun y z f h t u a b ne g1 g2 hl hc => ?_⟩
  · by_cases hy : y = x
    · subst hy; simpa using hm
    · simpa [set_ne _ _ hy] using I.dom y
  · by_cases hy : y = x
    · subst hy
      obtain ⟨rfl, hv, hs⟩ := front g
      obtain ⟨h1, h2, h3, h4⟩ := one u b hv hs
      exact ⟨h1, h2, old _ h3, by simpa [set_ne _ _ (old _ h3)] using h3, h4⟩
    · obtain ⟨h1, h2, h3, h4, h5⟩ := I.one _ _ _ _ (back hy g)
      exact ⟨hL _ h1, h2, h3, by simpa [set_ne _ _ (old _ h4)] using h4, h5⟩
  · by_cases hy : y = x
    · subst hy
      obtain ⟨rfl, hv, hs⟩ := front g1
      exact two z h t u a b hv hs (back (Ne.symm ne) g2) hl hc
    · by_cases hz : z = x
      · subst hz
        obtain ⟨rfl, hv, hs⟩ := front g2
        rw [conflict_comm] at hc
        exact (two y f u t b a hv hs (back hy g1) hl.symm hc).symm
      · exact I.two y z f h t u a b ne (back hy g1) (back hz g2) hl hc

/-- Emptying a variable, after an access that spoiled every view of it. -/
theorem inv_clear {c : Env} {s : St} {x : Var} (I : Inv c s)
    (hx : ∀ y e t a, Good c s y e t a → t.loc ≠ x) :
    Inv (set c x none) { s with store := set s.store x none } := by
  have back : ∀ {y f u b}, Good (set c x none) { s with store := set s.store x none } y f u b →
      y ≠ x ∧ Good c s y f u b := by
    intro y f u b ⟨h1, h2, h3⟩
    have hy : y ≠ x := by intro h; subst h; simp at h1
    exact ⟨hy, by rwa [set_ne _ _ hy] at h1, h2, by simpa [set_ne _ _ hy] using h3⟩
  refine ⟨fun y => ?_, fun y f u b g => ?_, fun y z f h t u a b ne g1 g2 =>
    I.two y z f h t u a b ne (back g1).2 (back g2).2⟩
  · by_cases hy : y = x
    · subst hy; simp [Matches]
    · simpa [set_ne _ _ hy] using I.dom y
  · obtain ⟨_, g'⟩ := back g
    obtain ⟨h1, h2, h3, h4, h5⟩ := I.one _ _ _ _ g'
    exact ⟨h1, h2, h3, by simpa [set_ne _ _ (hx _ _ _ _ g')] using h4, h5⟩

/-! ## One statement -/

theorem store_none {c : Env} {s : St} {x} (I : Inv c s) (h : c x = none) : s.store x = none := by
  have := I.dom x
  rw [h] at this
  cases hs : s.store x <;> simp_all [Matches]

theorem store_some {c : Env} {s : St} {x e} (I : Inv c s) (h : c x = some e) :
    ∃ v, s.store x = some v ∧ Matches (some e) (some v) := by
  have := I.dom x
  rw [h] at this
  cases hs : s.store x with
  | none => simp [hs, Matches] at this
  | some v => exact ⟨v, rfl, by rwa [hs] at this⟩

theorem access_none {c : Env} {x z k} (h : c x = none) : access c z k x = none := by
  simp [access, h]

theorem inv_root {c : Env} {s : St} (I : Inv c s) (z : Var) (k : Mode) :
    Inv (access c z k) { s with live := touch s.live z [] k } :=
  inv_access I fun _ _ _ _ g nh => keep_root I (fun _ h => h) g nh

/-- After a write to `x`, no unspoiled view is of `x`. -/
theorem no_view_of {c : Env} {s : St} {L x} (I : Inv c s) :
    ∀ y e t a, Good (access c x .w) { s with live := L } y e t a → t.loc ≠ x := by
  intro y e t a g h
  obtain ⟨g, nh⟩ := good_access g
  obtain ⟨_, _, _, _, h5⟩ := I.one _ _ _ _ g
  rw [h] at h5
  have := not_hit nh h5
  simp [conflict_w] at this

theorem head_holds {ty x k l b} : Holds ⟨ty, (x, k) :: l, b⟩ x k :=
  ⟨k, List.mem_cons_self, fun h => h⟩

theorem step_sound {c c' : Env} {s : St} (q : Stmt) (I : Inv c s) (h : check c q = some c') :
    ∃ s', step s q = some s' ∧ Inv c' s' := by
  cases q with
  | int x =>
    simp only [check] at h
    split at h <;> simp at h
    subst h
    rename_i hx
    simp at hx
    refine ⟨_, by simp [step, store_none I hx]; rfl, ?_⟩
    exact inv_set I hx rfl (fun _ h => h) (by intro _ _ h; cases h) (by intro _ _ _ _ _ _ h; cases h)
  | lin x =>
    simp only [check] at h
    split at h <;> simp at h
    subst h
    rename_i hx
    simp at hx
    refine ⟨_, by simp [step, store_none I hx]; rfl, ?_⟩
    exact inv_set I hx rfl (fun _ h => h) (by intro _ _ h; cases h) (by intro _ _ _ _ _ _ h; cases h)
  | borrow x k y =>
    simp only [check] at h
    split at h <;> try simp at h
    rename_i e hx hy
    obtain ⟨hs, rfl⟩ := h
    obtain ⟨v, hv, _⟩ := store_some I hy
    refine ⟨_, by simp [step, store_none I hx, hv]; rfl, ?_⟩
    refine inv_set (s := { s with live := touch s.live y [] k }) (inv_root I y k) (access_none hx) rfl (fun _ h => List.mem_cons_of_mem _ h) ?_ ?_
    · intro t a h _
      cases h
      exact ⟨List.mem_cons_self, by simp, by simp [hv], head_holds⟩
    · intro z f t u a b h _ g hl hc
      cases h
      obtain ⟨g, nh⟩ := good_access g
      obtain ⟨_, _, _, _, h5⟩ := I.one _ _ _ _ g
      rw [← hl] at h5
      have := not_hit nh h5
      simp_all
  | reborrow x k y =>
    simp only [check] at h
    split at h <;> try simp at h
    rename_i m l hx hy
    obtain ⟨hk, rfl⟩ := h
    have hk : ¬(k = .w ∧ m = .r) := by simpa using hk
    obtain ⟨tz, az, gz, rfl, hvia⟩ := via_ok I hy hk
    refine ⟨_, by simp only [step, store_none I hx, hvia]; rfl, ?_⟩
    have I' := inv_access (z := y) (k := k) I (fun _ _ _ _ g nh => keep_via I gz hk g nh)
    refine inv_set (s := { s with live := touch (touch s.live y [] .r) tz.loc az k }) I' (access_none hx) rfl (fun _ h => List.mem_cons_of_mem _ h) ?_ ?_
    · intro t a h _
      cases h
      obtain ⟨_, _, _, h4, h5⟩ := I.one _ _ _ _ gz
      refine ⟨List.mem_cons_self, by simp, h4, ?_⟩
      obtain ⟨j, hj, hm⟩ := h5
      exact ⟨j, mem_again hj, fun hw => hm (by
        cases hz : tz.mode with
        | w => rfl
        | r => exact absurd ⟨hw, hz⟩ hk)⟩
    · intro z f t u a b h _ g hl hc
      cases h
      obtain ⟨g, nh⟩ := good_access g
      right
      by_cases hzy : z = y
      · subst hzy
        obtain ⟨_, _, g3⟩ := g
        obtain ⟨_, h2, _⟩ := I.one _ _ _ _ gz
        obtain ⟨_, _, z3⟩ := gz
        rw [g3] at z3
        simp at z3
        obtain ⟨rfl, rfl⟩ := z3
        have hw : u.mode = .w := by
          revert hc hk; cases k <;> cases u.mode <;> simp [conflict]
        exact ⟨⟨k, by simp [again, hw], fun h => h⟩, List.mem_cons_of_mem _ h2⟩
      · have hcz : conflict tz.mode u.mode = true := by
          revert hc hk; cases k <;> cases tz.mode <;> cases u.mode <;> simp [conflict]
        rcases I.two _ _ _ _ _ _ _ _ (Ne.symm hzy) gz g hl hcz with ⟨hh, _⟩ | ⟨⟨j, hj, hm⟩, hi⟩
        · have := not_hit nh hh
          simp_all
        · exact ⟨⟨j, mem_again hj, fun hw => hm (by
            cases hz : tz.mode with
            | w => rfl
            | r => exact absurd ⟨hw, hz⟩ hk)⟩, List.mem_cons_of_mem _ hi⟩
  | use k y =>
    simp only [check] at h
    split at h <;> try simp at h
    rename_i e hy
    obtain ⟨hs, rfl⟩ := h
    obtain ⟨v, hv, _⟩ := store_some I hy
    exact ⟨_, by simp [step, hv], inv_root I y k⟩
  | useVia k y =>
    simp only [check] at h
    split at h <;> try simp at h
    rename_i m l hy
    obtain ⟨hk, rfl⟩ := h
    have hk : ¬(k = .w ∧ m = .r) := by simpa using hk
    obtain ⟨tz, az, gz, rfl, hvia⟩ := via_ok I hy hk
    exact ⟨_, by simp only [step, hvia],
      inv_access I (fun _ _ _ _ g nh => keep_via I gz hk g nh)⟩
  | move x y =>
    simp only [check] at h
    split at h <;> try simp at h
    rename_i e hx hy
    obtain ⟨hs, rfl⟩ := h
    obtain ⟨v, hv, hm⟩ := store_some I hy
    have hxy : x ≠ y := by intro h; subst h; simp [hx] at hy
    refine ⟨_, by simp only [step, store_none I hx, hv]; rfl, ?_⟩
    have I' := inv_clear (inv_root I y .w) (no_view_of I)
    refine inv_set I' (by rw [set_ne _ _ hxy]; exact access_none hx) hm (fun _ h => h) ?_ ?_
    · intro t a h hu
      subst h
      obtain ⟨h1, h2, h3, h4, h5⟩ := I.one _ _ _ _ ⟨hy, hu, hv⟩
      exact ⟨mem_touch.2 ⟨h1, fun h => absurd h h3⟩, h2, by simpa [set_ne _ _ h3] using h4, h5⟩
    · intro z f t u a b h hu g hl hc
      subst h
      obtain ⟨g1, g2, g3⟩ := g
      have hzy : z ≠ y := by intro h; subst h; simp at g1
      rw [set_ne _ _ hzy] at g1
      simp only [set_ne _ _ hzy] at g3
      obtain ⟨g, nh⟩ := good_access (L := s.live) (s := s) ⟨g1, g2, g3⟩
      rcases I.two _ _ _ _ _ _ _ _ (Ne.symm hzy) ⟨hy, hu, hv⟩ g hl hc with ⟨hh, _⟩ | h
      · have := not_hit nh hh
        simp [conflict_w] at this
      · exact Or.inr h
  | copy x y =>
    simp only [check] at h
    split at h <;> try simp at h
    rename_i l hx hy
    subst h
    obtain ⟨v, hv, hm⟩ := store_some I hy
    cases v with
    | int => simp [Matches] at hm
    | lin => simp [Matches] at hm
    | view t a =>
      simp [Matches] at hm
      have gy : Good c s y _ t a := ⟨hy, rfl, hv⟩
      refine ⟨_, by simp only [step, store_none I hx, hv]; rw [ite_eq_left hm.symm], ?_⟩
      refine inv_set (s := { s with live := touch s.live y [] .r }) (inv_root I y .r) (access_none hx) (by simpa [Matches] using hm) (fun _ h => h) ?_ ?_
      · intro t' a' h _
        cases h
        obtain ⟨h1, h2, h3, h4, h5⟩ := I.one _ _ _ _ gy
        exact ⟨mem_touch.2 ⟨h1, fun h => absurd h h3⟩, h2, h4, h5⟩
      · intro z f t' u a' b h _ g hl hc
        cases h
        obtain ⟨g, nh⟩ := good_access g
        by_cases hzy : z = y
        · subst hzy
          obtain ⟨_, _, g3⟩ := g
          rw [hv] at g3
          cases g3
          rw [← hm] at hc
          simp [conflict] at hc
        · rcases I.two _ _ _ _ _ _ _ _ (Ne.symm hzy) gy g hl hc with ⟨hh, _⟩ | h
          · have := not_hit nh hh
            rw [← hm] at hc
            simp_all
          · exact Or.inr h
  | drop x =>
    simp only [check] at h
    split at h <;> try simp at h
    rename_i e hx
    obtain ⟨hs, rfl⟩ := h
    obtain ⟨v, hv, hm⟩ := store_some I hx
    have hl : v ≠ .lin := by intro h; subst h; exact hs hm
    refine ⟨⟨set s.store x none, touch s.live x [] .w, s.next⟩, ?_,
      inv_clear (inv_root I x .w) (no_view_of I)⟩
    cases v <;> simp_all [step]
  | consume x =>
    simp only [check] at h
    split at h <;> try simp at h
    rename_i e hx
    obtain ⟨hs, rfl⟩ := h
    obtain ⟨v, hv, hm⟩ := store_some I hx
    refine ⟨⟨set s.store x none, touch s.live x [] .w, s.next⟩, ?_,
      inv_clear (inv_root I x .w) (no_view_of I)⟩
    cases v <;> simp_all [step, Matches]

/-! ## Whole programs -/

def checkAll (c : Env) : List Stmt → Option Env
  | [] => some c
  | q :: p => (check c q).bind (checkAll · p)

def run (s : St) : List Stmt → Option St
  | [] => some s
  | q :: p => (step s q).bind (run · p)

def Env.empty : Env := fun _ => none
def St.empty : St := ⟨fun _ => none, [], 0⟩

/-- Every statement checks, and no linear value is left at the end. -/
def Accepted (p : List Stmt) : Prop :=
  ∃ c, checkAll .empty p = some c ∧ ∀ x e, c x = some e → e.ty ≠ .lin

theorem inv_empty : Inv .empty .empty where
  dom _ := trivial
  one _ _ _ _ g := by have := g.1; simp [Env.empty] at this
  two _ _ _ _ _ _ _ _ _ g := by have := g.1; simp [Env.empty] at this

theorem run_sound (p : List Stmt) : ∀ {c c' : Env} {s : St}, Inv c s → checkAll c p = some c' →
    ∃ s', run s p = some s' ∧ Inv c' s' := by
  induction p with
  | nil => intro c c' s I h; simp [checkAll] at h; subst h; exact ⟨s, rfl, I⟩
  | cons q p ih =>
    intro c c' s I h
    simp only [checkAll, Option.bind_eq_some_iff] at h
    obtain ⟨d, h1, h2⟩ := h
    obtain ⟨t, h3, J⟩ := step_sound q I h1
    obtain ⟨u, h4, K⟩ := ih J h2
    exact ⟨u, by simp [run, h3, h4], K⟩

/-- **Soundness.** An accepted program runs to its end without getting stuck, and no
linear value is left. -/
theorem sound (p : List Stmt) (h : Accepted p) :
    ∃ s, run .empty p = some s ∧ ∀ x, s.store x ≠ some .lin := by
  obtain ⟨c, h1, h2⟩ := h
  obtain ⟨s, h3, I⟩ := run_sound p inv_empty h1
  refine ⟨s, h3, fun x hx => ?_⟩
  have := I.dom x
  rw [hx] at this
  cases hc : c x with
  | none => simp [hc, Matches] at this
  | some e => exact h2 x e hc (by simpa [hc, Matches] using this)

/-! ## The model says something: both sides of the line -/

def ok (p : List Stmt) : Bool := (checkAll .empty p).isSome
def runs (p : List Stmt) : Bool := (run .empty p).isSome

/-- Two `Span`s of one place, used in turn. -/
example : ok [.int 0, .borrow 1 .r 0, .borrow 2 .r 0, .useVia .r 1, .useVia .r 2, .useVia .r 1] := by decide
/-- Borrow a `MutSpan` again, and go back to the first when the second is done. -/
example : ok [.int 0, .borrow 1 .w 0, .reborrow 2 .w 1, .useVia .w 2, .useVia .w 1, .use .w 0] := by decide
/-- What is made through a `Span` outlives the `Span`, but not what the `Span` views. -/
example : ok [.int 0, .borrow 1 .r 0, .reborrow 2 .r 1, .move 3 1, .useVia .r 2] := by decide
/-- A view of a view. -/
example : ok [.int 0, .borrow 1 .w 0, .borrow 2 .r 1, .useVia .r 2, .useVia .w 1] := by decide

/-- Each of these is refused, and would get stuck. -/
def stuck (p : List Stmt) : Bool := !ok p && !runs p

example : stuck [.int 0, .borrow 1 .w 0, .use .w 0, .useVia .w 1] := by decide
example : stuck [.int 0, .borrow 1 .w 0, .borrow 2 .w 0, .useVia .w 1] := by decide
example : stuck [.int 0, .borrow 1 .w 0, .reborrow 2 .w 1, .useVia .w 1, .useVia .w 2] := by decide
example : stuck [.int 0, .borrow 1 .r 0, .move 2 0, .useVia .r 1] := by decide
example : stuck [.int 0, .borrow 1 .r 0, .useVia .w 1] := by decide
example : stuck [.int 0, .borrow 1 .r 0, .reborrow 2 .r 1, .use .w 0, .useVia .r 2] := by decide
example : stuck [.lin 0, .consume 0, .consume 0] := by decide
example : stuck [.lin 0, .drop 0] := by decide

end Vestra

#print axioms Vestra.sound
