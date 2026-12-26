import Vestra.Calls
/- The proof for `Vestra/Calls.lean`. The theorem is `sound`, at the end. -/
namespace Vestra.Calls
open Vestra (Mode Ty Var conflict set conflict_w conflict_comm set_self set_ne)

/-! ## The invariant of one frame -/

/-- A frame: its number, the views its parameters came with, and where new storage began. -/
structure Ctx where
  d : Nat
  par : Nat → Option (Tag × List Nat)
  n0 : Nat

structure Ctx.ok (X : Ctx) : Prop where
  pos : 1 ≤ X.d
  out : ∀ i p pa, X.par i = some (p, pa) → p.loc.1 < X.d

def Fits : Ty → Val → Prop
  | .int, .int => True
  | .lin, .lin => True
  | .view m, .view t _ => m = t.mode
  | _, _ => False

def Matches : Option Ent → Option Val → Prop
  | none, none => True
  | some e, some v => Fits e.ty v
  | _, _ => False

def Good (d : Nat) (c : Env) (s : St) (x : Var) (e : Ent) (t : Tag) (a : List Nat) : Prop :=
  c x = some e ∧ e.spoiled = false ∧ s.store (d, x) = some (.view t a)

def Holds (e : Ent) (x : Var) (m : Mode) : Prop :=
  ∃ q k, (q, k) ∈ e.bound ∧ q.root = some x ∧ (m = .w → k = .w)

/-- What the view reaches came through a parameter that the bound names. -/
def From (X : Ctx) (e : Ent) (t : Tag) (a : List Nat) : Prop :=
  ∃ i k p pa, (Src.own i, k) ∈ e.bound ∧ X.par i = some (p, pa) ∧ t.loc = p.loc ∧
    (t.mode = .w → p.mode = .w) ∧ ∀ n ∈ pa, n ∈ a

/-- Where the storage of a view is: in this frame, behind a parameter, or new. -/
def Place (X : Ctx) (e : Ent) (t : Tag) (a : List Nat) : Prop :=
  (t.loc.1 = X.d ∧ ∃ k, (Src.var t.loc.2, k) ∈ e.bound ∧ (t.mode = .w → k = .w)) ∨
  From X e t a ∨ (t.loc.1 = 0 ∧ X.n0 ≤ t.loc.2)

structure Inv (X : Ctx) (c : Env) (s : St) : Prop where
  dom : ∀ x, Matches (c x) (s.store (X.d, x))
  one : ∀ x e t a, Good X.d c s x e t a →
    t ∈ s.live ∧ t.id ∈ a ∧ (s.store t.loc).isSome ∧ t.loc ≠ (X.d, x) ∧ Place X e t a
  two : ∀ x y e f t u a b, x ≠ y → Good X.d c s x e t a → Good X.d c s y f u b →
    t.loc = u.loc → conflict t.mode u.mode = true →
    (Holds f x u.mode ∧ t.id ∈ b) ∨ (Holds e y t.mode ∧ u.id ∈ a)
  heap : ∀ u ∈ s.live, u.loc.1 = 0 → u.loc.2 < s.next
  base : X.n0 ≤ s.next

/-- What a frame leaves alone: the variables of the frames below it, and every borrow
that its parameters do not exclude. -/
structure Keeps (X : Ctx) (s s' : St) : Prop where
  next : s.next ≤ s'.next
  same : ∀ l, 0 < l.1 → l.1 < X.d → s'.store l = s.store l
  some_ : ∀ l, l.1 = 0 → (s.store l).isSome → (s'.store l).isSome
  live : ∀ u ∈ s.live, u.loc.1 < X.d → (u.loc.1 = 0 → u.loc.2 < X.n0) →
    (∀ i p pa, X.par i = some (p, pa) → p.loc = u.loc → conflict p.mode u.mode = true → u.id ∈ pa) →
    u ∈ s'.live

theorem Keeps.refl (X s) : Keeps X s s := ⟨Nat.le_refl _, fun _ _ _ => rfl, fun _ _ h => h, fun _ h _ _ _ => h⟩

theorem Keeps.trans {X s t u} (h : Keeps X s t) (k : Keeps X t u) : Keeps X s u where
  next := Nat.le_trans h.next k.next
  same l a b := (k.same l a b).trans (h.same l a b)
  some_ l a b := k.some_ l a (h.some_ l a b)
  live v a b c d := k.live v (h.live v a b c d) b c d

/-! ## Lemmas -/

theorem mode_le {a b m : Mode} (h : a = .w → b = .w) (hc : conflict a m = true) : conflict b m = true := by
  cases a <;> cases b <;> cases m <;> simp_all [conflict]

@[simp] theorem put_self (f l v) : put f l v l = v := by simp [put]
theorem put_ne (f v) {l m : Loc} (h : m ≠ l) : put f l v m = f m := by simp [put, h]

theorem mem_touch {L : List Tag} {l a k u} :
    u ∈ touch L l a k ↔ u ∈ L ∧ (u.loc = l → conflict k u.mode = true → u.id ∈ a) := by
  simp only [touch, List.mem_filter]
  by_cases h1 : u.loc = l <;> by_cases h2 : conflict k u.mode = true <;>
    by_cases h3 : u.id ∈ a <;> simp_all

theorem access_inv {c : Env} {xs k y e} (h : access c xs k y = some e) (hs : e.spoiled = false) :
    c y = some e ∧ ∀ x ∈ xs, hit e x k = false := by
  unfold access at h
  cases hc : c y with
  | none => simp [hc] at h
  | some f =>
    simp only [hc, Option.map_some, Option.some.injEq] at h
    subst h
    simp only [Bool.or_eq_false_iff] at hs
    obtain ⟨h1, h2⟩ := hs
    obtain ⟨ty, b, sp⟩ := f
    simp only at h1 h2
    subst h1
    simp only [h2, Bool.or_false]
    refine ⟨trivial, ?_⟩
    simpa using h2

theorem not_hit {e : Ent} {x k m} (h : hit e x k = false) (hh : Holds e x m) : conflict k m = false := by
  obtain ⟨q, j, hj, hq, hm⟩ := hh
  have h2 : conflict k j = false := by
    simp only [hit, List.any_eq_false] at h
    simpa [hq] using h _ hj
  cases k <;> cases m <;> cases j <;> simp_all [conflict]

theorem not_hit_w {e : Ent} {x m} (h : hit e x .w = false) : ¬ Holds e x m := fun hh => by
  have := not_hit h hh
  simp [conflict_w] at this

theorem matches_access {c : Env} {xs k y v} (h : Matches (c y) v) : Matches (access c xs k y) v := by
  unfold access
  cases hc : c y <;> cases v <;> simp_all [Matches]

theorem good_access {c : Env} {s : St} {d L xs k x e t a}
    (h : Good d (access c xs k) { s with live := L } x e t a) :
    Good d c s x e t a ∧ ∀ z ∈ xs, hit e z k = false := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h4, h5⟩ := access_inv h1 h2
  exact ⟨⟨h4, h2, h3⟩, h5⟩

theorem access_none {c : Env} {x xs k} (h : c x = none) : access c xs k x = none := by simp [access, h]

variable {X : Ctx} {c : Env} {s : St}

theorem store_none {x} (I : Inv X c s) (h : c x = none) : s.store (X.d, x) = none := by
  have := I.dom x
  rw [h] at this
  cases hs : s.store (X.d, x) <;> simp_all [Matches]

theorem store_some {x e} (I : Inv X c s) (h : c x = some e) :
    ∃ v, s.store (X.d, x) = some v ∧ Fits e.ty v := by
  have := I.dom x
  rw [h] at this
  cases hs : s.store (X.d, x) with
  | none => simp [hs, Matches] at this
  | some v => exact ⟨v, rfl, by simpa [hs, Matches] using this⟩

theorem fits_view {m v} (h : Fits (.view m) v) : ∃ t a, v = .view t a ∧ m = t.mode := by
  cases v <;> simp_all [Fits]

theorem place_le (ok : X.ok) {e t a} (h : Place X e t a) : t.loc.1 ≤ X.d := by
  rcases h with h | ⟨i, _, p, pa, _, hp, hl, _⟩ | h
  · omega
  · have := ok.out i p pa hp
    rw [hl]; omega
  · omega

theorem place_here (ok : X.ok) {e t a} (h : Place X e t a) (hd : t.loc.1 = X.d) :
    Holds e t.loc.2 t.mode := by
  have := ok.pos
  rcases h with ⟨_, k, hk, hm⟩ | ⟨i, _, p, pa, _, hp, hl, _⟩ | h
  · exact ⟨_, k, hk, rfl, hm⟩
  · have := ok.out i p pa hp
    rw [hl] at hd; omega
  · omega

/-- A borrow from below the frame survives an access through a view of the frame. -/
theorem survive (_ : X.ok) {e t a k} {u : Tag} (h : Place X e t a) (hk : k = .w → t.mode = .w)
    (h1 : u.loc.1 < X.d) (h2 : u.loc.1 = 0 → u.loc.2 < X.n0)
    (h3 : ∀ i p pa, X.par i = some (p, pa) → p.loc = u.loc → conflict p.mode u.mode = true → u.id ∈ pa)
    (hl : u.loc = t.loc) (hc : conflict k u.mode = true) : u.id ∈ a := by
  rcases h with h | ⟨i, _, p, pa, _, hp, hpl, hm, hs⟩ | h
  · rw [hl] at h1; omega
  · exact hs _ (h3 i p pa hp (by rw [hl, hpl]) (mode_le (fun h => hm (hk h)) hc))
  · rw [hl] at h2; have := h2 h.1; omega

theorem inv_access {L xs k} (I : Inv X c s) (sub : ∀ u ∈ L, u ∈ s.live)
    (keep : ∀ x e t a, Good X.d c s x e t a → (∀ z ∈ xs, hit e z k = false) → t ∈ L) :
    Inv X (access c xs k) { s with live := L } where
  dom x := matches_access (I.dom x)
  one x e t a h := by
    obtain ⟨g, nh⟩ := good_access h
    exact ⟨keep x e t a g nh, (I.one x e t a g).2⟩
  two x y e f t u a b ne h1 h2 := I.two x y e f t u a b ne (good_access h1).1 (good_access h2).1
  heap u h := I.heap u (sub u h)
  base := I.base

theorem keep_root (ok : X.ok) {z k j} (I : Inv X c s) (hj : ∀ m, conflict j m = true → conflict k m = true)
    {x e t a} (g : Good X.d c s x e t a) (nh : hit e z k = false) :
    t ∈ touch s.live (X.d, z) [] j := by
  obtain ⟨h1, _, _, _, h5⟩ := I.one x e t a g
  refine mem_touch.2 ⟨h1, fun hl hc => ?_⟩
  have h := place_here ok h5 (by rw [hl])
  rw [hl] at h
  have := not_hit nh h
  simp [hj _ hc] at this

theorem keep_via (ok : X.ok) {z k ez tz az} (I : Inv X c s) (gz : Good X.d c s z ez tz az)
    (hk : ¬(k = .w ∧ tz.mode = .r)) {x e t a} (g : Good X.d c s x e t a) (nh : hit e z k = false) :
    t ∈ touch (touch s.live (X.d, z) [] .r) tz.loc az k := by
  refine mem_touch.2 ⟨keep_root ok I (by intro m; cases k <;> cases m <;> simp [conflict]) g nh, fun hl hc => ?_⟩
  by_cases hxz : x = z
  · subst hxz
    have g3 := g.2.2
    rw [gz.2.2] at g3
    simp at g3
    obtain ⟨rfl, rfl⟩ := g3
    exact (I.one _ _ _ _ g).2.1
  · have hcz : conflict tz.mode t.mode = true := by
      revert hc hk; cases k <;> cases tz.mode <;> cases t.mode <;> simp [conflict]
    rcases I.two z x ez e tz t az a (Ne.symm hxz) gz g hl.symm hcz with ⟨hh, _⟩ | ⟨_, h⟩
    · have := not_hit nh hh
      simp [hc] at this
    · exact h

theorem via_ok (ok : X.ok) {z k m b} (I : Inv X c s) (hz : c z = some ⟨.view m, b, false⟩)
    (hk : ¬(k = .w ∧ m = .r)) :
    ∃ t a, Good X.d c s z ⟨.view m, b, false⟩ t a ∧ t.mode = m ∧
      via X.d s k z = some (t, a, touch (touch s.live (X.d, z) [] .r) t.loc a k) := by
  obtain ⟨v, hv, hf⟩ := store_some I hz
  obtain ⟨t, a, rfl, rfl⟩ := fits_view hf
  have g : Good X.d c s z ⟨.view t.mode, b, false⟩ t a := ⟨hz, rfl, hv⟩
  obtain ⟨h1, _, h3, h4, _⟩ := I.one _ _ _ _ g
  refine ⟨t, a, g, rfl, ?_⟩
  have hm : t ∈ touch s.live (X.d, z) [] .r := mem_touch.2 ⟨h1, fun h => absurd h h4⟩
  simp only [via, hv]
  rw [ite_eq_left ⟨hm, h3, hk⟩]

theorem keeps_live {L} (h : ∀ u ∈ s.live, u.loc.1 < X.d → (u.loc.1 = 0 → u.loc.2 < X.n0) →
    (∀ i p pa, X.par i = some (p, pa) → p.loc = u.loc → conflict p.mode u.mode = true → u.id ∈ pa) →
    u ∈ L) : Keeps X s { s with live := L } :=
  ⟨Nat.le_refl _, fun _ _ _ => rfl, fun _ _ h => h, h⟩

theorem root_live {y k} : ∀ u ∈ s.live, u.loc.1 < X.d → u ∈ touch s.live (X.d, y) [] k := by
  intro u h1 h2
  refine mem_touch.2 ⟨h1, fun h => ?_⟩
  rw [h] at h2; simp at h2

theorem keeps_root {y k} : Keeps X s { s with live := touch s.live (X.d, y) [] k } :=
  keeps_live fun u h1 h2 _ _ => root_live u h1 h2

theorem keeps_via (ok : X.ok) (I : Inv X c s) {z k ez tz az} (gz : Good X.d c s z ez tz az)
    (hk : ¬(k = .w ∧ tz.mode = .r)) :
    Keeps X s { s with live := touch (touch s.live (X.d, z) [] .r) tz.loc az k } :=
  keeps_live fun u h1 h2 h3 h4 => mem_touch.2 ⟨root_live u h1 h2, fun hl hc =>
    survive ok (I.one _ _ _ _ gz).2.2.2.2 (by
      intro h; cases hm : tz.mode with
      | w => rfl
      | r => exact absurd ⟨h, hm⟩ hk) h2 h3 h4 hl hc⟩

/-- Setting a variable of the frame, and adding borrows, disturbs nothing below. -/
theorem keeps_put (ok : X.ok) {x v L n} (hL : ∀ t ∈ s.live, t ∈ L) (hn : s.next ≤ n) :
    Keeps X s ⟨put s.store (X.d, x) v, L, n⟩ where
  next := hn
  same l _ h := put_ne _ _ (by intro e; subst e; simp at h)
  some_ l h h2 := by
    have := ok.pos
    simpa [put_ne _ _ (show l ≠ (X.d, x) by intro e; subst e; simp at h; omega)] using h2
  live u h _ _ _ := hL u h

theorem inv_set {x e v L n} (I : Inv X c s) (hx : c x = none) (hm : Fits e.ty v)
    (hL : ∀ t ∈ s.live, t ∈ L) (hn : s.next ≤ n) (hh : ∀ u ∈ L, u.loc.1 = 0 → u.loc.2 < n)
    (one : ∀ t a, v = .view t a → e.spoiled = false →
      t ∈ L ∧ t.id ∈ a ∧ (s.store t.loc).isSome ∧ Place X e t a)
    (two : ∀ y f t u a b, v = .view t a → e.spoiled = false → Good X.d c s y f u b → t.loc = u.loc →
      conflict t.mode u.mode = true →
      (Holds f x u.mode ∧ t.id ∈ b) ∨ (Holds e y t.mode ∧ u.id ∈ a)) :
    Inv X (set c x (some e)) ⟨put s.store (X.d, x) (some v), L, n⟩ := by
  have hsx := store_none I hx
  have pne : ∀ {y}, y ≠ x → (X.d, y) ≠ ((X.d, x) : Loc) := by intro y h e; simp at e; exact h e
  have back : ∀ {y f u b}, y ≠ x →
      Good X.d (set c x (some e)) ⟨put s.store (X.d, x) (some v), L, n⟩ y f u b → Good X.d c s y f u b := by
    intro y f u b hy ⟨h1, h2, h3⟩
    exact ⟨by rwa [set_ne _ _ hy] at h1, h2, by simpa [put_ne _ _ (pne hy)] using h3⟩
  have front : ∀ {f u b},
      Good X.d (set c x (some e)) ⟨put s.store (X.d, x) (some v), L, n⟩ x f u b →
      f = e ∧ v = .view u b ∧ e.spoiled = false := by
    intro f u b ⟨h1, h2, h3⟩
    simp at h1 h3
    subst h1
    exact ⟨rfl, h3, h2⟩
  have old : ∀ l, (s.store l).isSome → l ≠ (X.d, x) := by
    intro l hl h; subst h; simp [hsx] at hl
  refine ⟨fun y => ?_, fun y f u b g => ?_, fun y z f h t u a b ne g1 g2 hl hc => ?_, hh,
    Nat.le_trans I.base hn⟩
  · by_cases hy : y = x
    · subst hy; simpa [Matches] using hm
    · simpa [set_ne _ _ hy, put_ne _ _ (pne hy)] using I.dom y
  · by_cases hy : y = x
    · subst hy
      obtain ⟨rfl, hv, hs⟩ := front g
      obtain ⟨h1, h2, h3, h4⟩ := one u b hv hs
      exact ⟨h1, h2, by simpa [put_ne _ _ (old _ h3)] using h3, old _ h3, h4⟩
    · obtain ⟨h1, h2, h3, h4, h5⟩ := I.one _ _ _ _ (back hy g)
      exact ⟨hL _ h1, h2, by simpa [put_ne _ _ (old _ h3)] using h3, h4, h5⟩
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

theorem inv_clear {x} (I : Inv X c s) (hx : ∀ y e t a, Good X.d c s y e t a → t.loc ≠ (X.d, x)) :
    Inv X (set c x none) { s with store := put s.store (X.d, x) none } := by
  have pne : ∀ {y}, y ≠ x → (X.d, y) ≠ ((X.d, x) : Loc) := by intro y h e; simp at e; exact h e
  have back : ∀ {y f u b}, Good X.d (set c x none) { s with store := put s.store (X.d, x) none } y f u b →
      Good X.d c s y f u b := by
    intro y f u b ⟨h1, h2, h3⟩
    have hy : y ≠ x := by intro h; subst h; simp at h1
    exact ⟨by rwa [set_ne _ _ hy] at h1, h2, by simpa [put_ne _ _ (pne hy)] using h3⟩
  refine ⟨fun y => ?_, fun y f u b g => ?_, fun y z f h t u a b ne g1 g2 =>
    I.two y z f h t u a b ne (back g1) (back g2), I.heap, I.base⟩
  · by_cases hy : y = x
    · subst hy; simp [Matches]
    · simpa [set_ne _ _ hy, put_ne _ _ (pne hy)] using I.dom y
  · obtain ⟨h1, h2, h3, h4, h5⟩ := I.one _ _ _ _ (back g)
    exact ⟨h1, h2, by simpa [put_ne _ _ (hx _ _ _ _ (back g))] using h3, h4, h5⟩

theorem inv_root (ok : X.ok) (I : Inv X c s) (z : Var) (k : Mode) :
    Inv X (access c [z] k) { s with live := touch s.live (X.d, z) [] k } :=
  inv_access I (fun _ h => (mem_touch.1 h).1)
    fun _ _ _ _ g nh => keep_root ok I (fun _ h => h) g (nh z (by simp))

theorem no_view_of (ok : X.ok) {L x} (I : Inv X c s) :
    ∀ y e t a, Good X.d (access c [x] .w) { s with live := L } y e t a → t.loc ≠ (X.d, x) := by
  intro y e t a g h
  obtain ⟨g, nh⟩ := good_access g
  have h5 := place_here ok (I.one _ _ _ _ g).2.2.2.2 (by rw [h])
  rw [h] at h5
  exact not_hit_w (nh x (by simp)) h5

/-- `Place` depends on the bound only through what it holds. -/
theorem Place.mono {e f : Ent} {t u : Tag} {a b : List Nat} (h : Place X e t a) (hl : u.loc = t.loc)
    (hm : u.mode = .w → t.mode = .w) (hb : ∀ q ∈ e.bound, q ∈ f.bound) (ha : ∀ n ∈ a, n ∈ b) :
    Place X f u b := by
  rcases h with ⟨h1, k, hk, hw⟩ | ⟨i, k, p, pa, h1, h2, h3, h4, h5⟩ | h
  · exact .inl ⟨by rw [hl, h1], k, by rw [hl]; exact hb _ hk, fun h => hw (hm h)⟩
  · exact .inr (.inl ⟨i, k, p, pa, hb _ h1, h2, by rw [hl, h3], fun h => h4 (hm h), fun n h => ha n (h5 n h)⟩)
  · exact .inr (.inr (by rw [hl]; exact h))

theorem mem_again {m y k b q} (h : q ∈ b) : q ∈ again m y k b := by
  unfold again; split
  · exact h
  · exact List.mem_cons_of_mem _ h

/-! ## One statement other than a call -/

theorem step_sound {P : Prog} {c' : Env} (ok : X.ok) (q : Stmt) (I : Inv X c s)
    (hq : ∀ x f ys, q ≠ .call x f ys) (h : check P c q = some c') :
    ∃ s', step X.d s q = some s' ∧ Inv X c' s' ∧ Keeps X s s' := by
  have hp := ok.pos
  cases q with
  | call x f ys => exact absurd rfl (hq x f ys)
  | int x =>
    simp only [check] at h
    split at h <;> simp at h
    subst h
    rename_i hx
    simp at hx
    refine ⟨_, by simp [step, store_none I hx]; rfl, ?_, keeps_put ok (fun _ h => h) (Nat.le_refl _)⟩
    exact inv_set I hx trivial (fun _ h => h) (Nat.le_refl _) I.heap (by intro _ _ h; cases h)
      (by intro _ _ _ _ _ _ h; cases h)
  | lin x =>
    simp only [check] at h
    split at h <;> simp at h
    subst h
    rename_i hx
    simp at hx
    refine ⟨_, by simp [step, store_none I hx]; rfl, ?_, keeps_put ok (fun _ h => h) (Nat.le_refl _)⟩
    exact inv_set I hx trivial (fun _ h => h) (Nat.le_refl _) I.heap (by intro _ _ h; cases h)
      (by intro _ _ _ _ _ _ h; cases h)
  | borrow x k y =>
    simp only [check] at h
    split at h <;> try simp at h
    rename_i e hx hy
    obtain ⟨hs, rfl⟩ := h
    obtain ⟨v, hv, _⟩ := store_some I hy
    have J := inv_root ok I y k
    refine ⟨⟨put s.store (X.d, x) (some (.view ⟨s.next, (X.d, y), k⟩ [s.next])),
      ⟨s.next, (X.d, y), k⟩ :: touch s.live (X.d, y) [] k, s.next + 1⟩,
      by simp [step, store_none I hx, hv], ?_,
      (keeps_root (y := y) (k := k)).trans (keeps_put ok (fun _ h => List.mem_cons_of_mem _ h) (Nat.le_succ _))⟩
    refine inv_set (s := { s with live := touch s.live (X.d, y) [] k }) J (access_none hx) (by simp [Fits]) (fun _ h => List.mem_cons_of_mem _ h)
      (Nat.le_succ _) ?_ ?_ ?_
    · intro u hu h0
      rcases List.mem_cons.1 hu with rfl | hu
      · simp at h0; omega
      · exact Nat.lt_succ_of_lt (J.heap u hu h0)
    · intro t a h _
      cases h
      exact ⟨List.mem_cons_self, by simp, by simp [hv], .inl ⟨rfl, k, by simp, fun h => h⟩⟩
    · intro z f t u a b h _ g hl hc
      cases h
      obtain ⟨g, nh⟩ := good_access g
      have h5 := place_here ok (I.one _ _ _ _ g).2.2.2.2 (by rw [← hl])
      rw [← hl] at h5
      have := not_hit (nh y (by simp)) h5
      simp_all
  | reborrow x k y =>
    simp only [check] at h
    split at h <;> try simp at h
    rename_i m l hx hy
    obtain ⟨hk, rfl⟩ := h
    have hk : ¬(k = .w ∧ m = .r) := by simpa using hk
    obtain ⟨tz, az, gz, rfl, hvia⟩ := via_ok ok I hy hk
    have hkw : k = .w → tz.mode = .w := by
      intro h; cases hz : tz.mode with
      | w => rfl
      | r => exact absurd ⟨h, hz⟩ hk
    obtain ⟨z1, z2, z3, _, z5⟩ := I.one _ _ _ _ gz
    have J := inv_access (xs := [y]) (k := k) I
      (fun _ h => (mem_touch.1 (mem_touch.1 h).1).1)
      (fun _ _ _ _ g nh => keep_via ok I gz hk g (nh y (by simp)))
    refine ⟨_, by simp only [step, store_none I hx, hvia]; rfl, ?_,
      (keeps_via ok I gz hk).trans (keeps_put ok (fun _ h => List.mem_cons_of_mem _ h) (Nat.le_succ _))⟩
    refine inv_set J (access_none hx) (by simp [Fits]) (fun _ h => List.mem_cons_of_mem _ h)
      (Nat.le_succ _) ?_ ?_ ?_
    · intro u hu h0
      rcases List.mem_cons.1 hu with rfl | hu
      · exact Nat.lt_succ_of_lt (I.heap tz z1 h0)
      · exact Nat.lt_succ_of_lt (J.heap u hu h0)
    · intro t a h _
      cases h
      exact ⟨List.mem_cons_self, by simp, z3,
        z5.mono rfl hkw (fun _ h => mem_again h) (fun _ h => List.mem_cons_of_mem _ h)⟩
    · intro z f t u a b h _ g hl hc
      cases h
      obtain ⟨g, nh⟩ := good_access g
      right
      by_cases hzy : z = y
      · subst hzy
        have g3 := g.2.2
        rw [gz.2.2] at g3
        simp at g3
        obtain ⟨rfl, rfl⟩ := g3
        have hw : tz.mode = .w := by
          revert hc hk; cases k <;> cases tz.mode <;> simp [conflict]
        exact ⟨⟨.thru z, k, by simp [again, hw], rfl, fun h => h⟩, List.mem_cons_of_mem _ z2⟩
      · rcases I.two _ _ _ _ _ _ _ _ (Ne.symm hzy) gz g hl (mode_le hkw hc) with ⟨hh, _⟩ | ⟨⟨q, j, hj, hr, hm⟩, hi⟩
        · have := not_hit (nh y (by simp)) hh
          simp_all
        · exact ⟨⟨q, j, mem_again hj, hr, fun h => hm (hkw h)⟩, List.mem_cons_of_mem _ hi⟩
  | use k y =>
    simp only [check] at h
    split at h <;> try simp at h
    rename_i e hy
    obtain ⟨hs, rfl⟩ := h
    obtain ⟨v, hv, _⟩ := store_some I hy
    exact ⟨_, by simp [step, hv], inv_root ok I y k, keeps_root⟩
  | useVia k y =>
    simp only [check] at h
    split at h <;> try simp at h
    rename_i m l hy
    obtain ⟨hk, rfl⟩ := h
    have hk : ¬(k = .w ∧ m = .r) := by simpa using hk
    obtain ⟨tz, az, gz, rfl, hvia⟩ := via_ok ok I hy hk
    exact ⟨_, by simp only [step, hvia],
      inv_access I (fun _ h => (mem_touch.1 (mem_touch.1 h).1).1)
        (fun _ _ _ _ g nh => keep_via ok I gz hk g (nh y (by simp))), keeps_via ok I gz hk⟩
  | move x y =>
    simp only [check] at h
    split at h <;> try simp at h
    rename_i e hx hy
    obtain ⟨hs, rfl⟩ := h
    obtain ⟨v, hv, hm⟩ := store_some I hy
    have hxy : x ≠ y := by intro h; subst h; simp [hx] at hy
    have J := inv_clear (inv_root ok I y .w) (no_view_of ok I)
    refine ⟨_, by simp only [step, store_none I hx, hv]; rfl, ?_,
      (keeps_root (y := y) (k := .w)).trans ((keeps_put ok (x := y) (v := none) (fun _ h => h) (Nat.le_refl _)).trans
        (keeps_put ok (fun _ h => h) (Nat.le_refl _)))⟩
    refine inv_set J (by rw [set_ne _ _ hxy]; exact access_none hx) hm (fun _ h => h)
      (Nat.le_refl _) J.heap ?_ ?_
    · intro t a h hu
      subst h
      obtain ⟨h1, h2, h3, h4, h5⟩ := I.one _ _ _ _ ⟨hy, hu, hv⟩
      exact ⟨mem_touch.2 ⟨h1, fun h => absurd h h4⟩, h2, by simpa [put_ne _ _ h4] using h3, h5⟩
    · intro z f t u a b h hu g hl hc
      subst h
      obtain ⟨g1, g2, g3⟩ := g
      have hzy : z ≠ y := by intro h; subst h; simp at g1
      rw [set_ne _ _ hzy] at g1
      simp only [put_ne _ _ (show ((X.d, z) : Loc) ≠ (X.d, y) by intro e; simp at e; exact hzy e)] at g3
      obtain ⟨g, nh⟩ := good_access (L := s.live) (s := s) ⟨g1, g2, g3⟩
      rcases I.two _ _ _ _ _ _ _ _ (Ne.symm hzy) ⟨hy, hu, hv⟩ g hl hc with ⟨hh, _⟩ | h
      · exact absurd hh (not_hit_w (nh y (by simp)))
      · exact Or.inr h
  | copy x y =>
    simp only [check] at h
    split at h <;> try simp at h
    rename_i l hx hy
    subst h
    obtain ⟨v, hv, hm⟩ := store_some I hy
    obtain ⟨t, a, rfl, hm⟩ := fits_view hm
    have gy : Good X.d c s y _ t a := ⟨hy, rfl, hv⟩
    have J := inv_root ok I y .r
    refine ⟨_, by simp only [step, store_none I hx, hv]; rw [ite_eq_left hm.symm], ?_,
      (keeps_root (y := y) (k := .r)).trans (keeps_put ok (fun _ h => h) (Nat.le_refl _))⟩
    refine inv_set J (access_none hx) (by simpa [Fits] using hm) (fun _ h => h) (Nat.le_refl _) J.heap ?_ ?_
    · intro t' a' h _
      cases h
      obtain ⟨h1, h2, h3, h4, h5⟩ := I.one _ _ _ _ gy
      exact ⟨mem_touch.2 ⟨h1, fun h => absurd h h4⟩, h2, h3, h5⟩
    · intro z f t' u a' b h _ g hl hc
      cases h
      obtain ⟨g, nh⟩ := good_access g
      by_cases hzy : z = y
      · subst hzy
        have g3 := g.2.2
        rw [hv] at g3
        cases g3
        rw [← hm] at hc
        simp [conflict] at hc
      · rcases I.two _ _ _ _ _ _ _ _ (Ne.symm hzy) gy g hl hc with ⟨hh, _⟩ | h
        · have := not_hit (nh y (by simp)) hh
          rw [← hm] at hc
          simp_all
        · exact Or.inr h
  | drop x =>
    simp only [check] at h
    split at h <;> try simp at h
    rename_i e hx
    obtain ⟨hs, rfl⟩ := h
    obtain ⟨v, hv, hm⟩ := store_some I hx
    refine ⟨⟨put s.store (X.d, x) none, touch s.live (X.d, x) [] .w, s.next⟩, ?_,
      inv_clear (inv_root ok I x .w) (no_view_of ok I),
      (keeps_root (y := x) (k := .w)).trans (keeps_put ok (fun _ h => h) (Nat.le_refl _))⟩
    cases v <;> cases ht : e.ty <;> simp_all [step, Fits]
  | consume x =>
    simp only [check] at h
    split at h <;> try simp at h
    rename_i e hx
    obtain ⟨hs, rfl⟩ := h
    obtain ⟨v, hv, hm⟩ := store_some I hx
    refine ⟨⟨put s.store (X.d, x) none, touch s.live (X.d, x) [] .w, s.next⟩, ?_,
      inv_clear (inv_root ok I x .w) (no_view_of ok I),
      (keeps_root (y := x) (k := .w)).trans (keeps_put ok (fun _ h => h) (Nat.le_refl _))⟩
    cases v <;> simp_all [step, Fits]

/-! ## Entering a call -/

/-- The callee's frame: its parameters came with the views that were passed. -/
def callee (X : Ctx) (s : St) (ys : List Var) : Ctx where
  d := X.d + 1
  par i := match ys[i]?.bind (fun y => s.store (X.d, y)) with
    | some (.view t a) => some (t, a)
    | _ => none
  n0 := s.next

/-- What the checker knows of the arguments. -/
def Args (c : Env) (F : Fn) (ys : List Var) : Prop :=
  ∀ (i : Nat) (y : Var), ys[i]? = some y → ∃ (p : Param) (e : Ent), F.params[i]? = some p ∧ c y = some e ∧ e.ty = p.ty ∧
    e.spoiled = false ∧ ∀ z ∈ ys, hit e z .w = false

theorem args_of {F : Fn} {ys} (hl : ys.length = F.params.length)
    (h : (ys.zip F.params).all (fun a => argOk c ys a.1 a.2) = true) : Args c F ys := by
  intro i y hy
  obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.1 hy
  have hp : F.params[i]? = some F.params[i] := List.getElem?_eq_getElem (hl ▸ hi)
  have hz : (y, F.params[i]) ∈ ys.zip F.params :=
    List.mem_of_getElem? (i := i) (by simp [List.getElem?_zip_eq_some, hy, hp])
  have := List.all_eq_true.1 h _ hz
  simp only [argOk] at this
  split at this
  · rename_i e he
    simp at this
    exact ⟨_, e, hp, he, this.1.1, this.1.2, this.2⟩
  · simp at this

theorem par_inv {F : Fn} {ys i p pa} (A : Args c F ys)
    (h : (callee X s ys).par i = some (p, pa)) :
    ∃ y e, ys[i]? = some y ∧ Good X.d c s y e p pa ∧ ∀ z ∈ ys, hit e z .w = false := by
  simp only [callee] at h
  cases hy : ys[i]? with
  | none => simp [hy] at h
  | some y =>
    simp only [hy, Option.bind_some] at h
    split at h <;> simp at h
    rename_i t a hv
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨_, e, _, h1, _, h2, h3⟩ := A i y hy
    exact ⟨y, e, rfl, ⟨h1, h2, hv⟩, h3⟩

variable {F : Fn} {ys : List Var}

theorem not_arg (ok : X.ok) (I : Inv X c s) {z e t a} (g : Good X.d c s z e t a)
    (nh : ∀ y ∈ ys, hit e y .w = false) : ¬(t.loc.1 = X.d ∧ t.loc.2 ∈ ys) := fun ⟨h1, h2⟩ =>
  not_hit_w (nh _ h2) (place_here ok (I.one _ _ _ _ g).2.2.2.2 h1)

theorem enter_live (ok : X.ok) (I : Inv X c s) {z e t a} (g : Good X.d c s z e t a)
    (nh : ∀ y ∈ ys, hit e y .w = false) : t ∈ (enter X.d s ys).live := by
  have := not_arg ok I g nh
  simp only [enter, List.mem_filter]
  refine ⟨(I.one _ _ _ _ g).1, ?_⟩
  by_cases h : t.loc.1 = X.d <;> simp_all

theorem enter_store {l : Loc} (h1 : l.1 ≤ X.d) (h2 : ¬(l.1 = X.d ∧ l.2 ∈ ys)) :
    (enter X.d s ys).store l = s.store l := by
  simp only [enter]
  rw [ite_eq_right (by omega), ite_eq_right h2]

theorem callee_ok (ok : X.ok) (I : Inv X c s) (A : Args c F ys) : (callee X s ys).ok where
  pos := Nat.le_succ_of_le ok.pos
  out i p pa h := by
    obtain ⟨y, e, _, g, _⟩ := par_inv A h
    exact Nat.lt_succ_of_le (place_le ok (I.one _ _ _ _ g).2.2.2.2)

theorem start_some {i e} (h : F.start i = some e) : ∃ p, F.params[i]? = some p ∧
    e = ⟨p.ty, match p.ty with | .view m => [(.own i, m)] | _ => [], false⟩ := by
  simp only [Fn.start, Option.map_eq_some_iff] at h
  obtain ⟨p, h1, h2⟩ := h
  exact ⟨p, h1, h2.symm⟩

theorem enter_param (I : Inv X c s) (A : Args c F ys) {i e t a}
    (g : Good (X.d + 1) F.start (enter X.d s ys) i e t a) :
    (callee X s ys).par i = some (t, a) ∧ (Src.own i, t.mode) ∈ e.bound := by
  obtain ⟨h1, _, h3⟩ := g
  simp only [enter, ite_true] at h3
  refine ⟨by simp [callee, h3], ?_⟩
  cases hy : ys[i]? with
  | none => simp [hy] at h3
  | some y =>
    simp only [hy, Option.bind_some] at h3
    obtain ⟨p, e', hp, he, hty, _, _⟩ := A i y hy
    obtain ⟨p', hp', rfl⟩ := start_some h1
    rw [hp] at hp'
    cases hp'
    obtain ⟨v, hv, hf⟩ := store_some I he
    rw [h3] at hv
    cases hv
    rw [hty] at hf
    cases hq : p.ty <;> simp_all [Fits]

theorem nodup_inj (hn : ys.Nodup) {i j : Nat} {y} (h1 : ys[i]? = some y) (h2 : ys[j]? = some y) : i = j := by
  obtain ⟨hi, e1⟩ := List.getElem?_eq_some_iff.1 h1
  obtain ⟨hj, e2⟩ := List.getElem?_eq_some_iff.1 h2
  have h := List.pairwise_iff_getElem.1 hn
  rcases Nat.lt_trichotomy i j with hij | hij | hij
  · exact absurd (e1.trans e2.symm) (h i j hi hj hij)
  · exact hij
  · exact absurd (e2.trans e1.symm) (h j i hj hi hij)

/-- The callee starts with its invariant, whatever the caller is. -/
theorem enter_inv (ok : X.ok) (I : Inv X c s) (hn : ys.Nodup) (hl : ys.length = F.params.length)
    (A : Args c F ys) : Inv (callee X s ys) F.start (enter X.d s ys) where
  dom i := by
    simp only [callee, enter, ite_true]
    cases hy : ys[i]? with
    | none =>
      have : F.params[i]? = none := by
        rw [List.getElem?_eq_none_iff] at hy ⊢; omega
      simp [Fn.start, this, Matches]
    | some y =>
      obtain ⟨p, e, hp, he, hty, _, _⟩ := A i y hy
      obtain ⟨v, hv, hf⟩ := store_some I he
      rw [hty] at hf
      simpa [Fn.start, hp, hv, Matches] using hf
  one i e t a g := by
    obtain ⟨hp, hb⟩ := enter_param I A g
    obtain ⟨y, e', hy, g', nh⟩ := par_inv A hp
    obtain ⟨_, h2, h3, _, h5⟩ := I.one _ _ _ _ g'
    have hle := place_le ok h5
    refine ⟨enter_live ok I g' nh, h2, by rwa [enter_store hle (not_arg ok I g' nh)], ?_,
      .inr (.inl ⟨i, _, t, a, hb, hp, rfl, fun h => h, fun _ h => h⟩)⟩
    intro h; rw [h] at hle; simp [callee] at hle; omega
  two i j e f t u a b ne g1 g2 hl hc := by
    obtain ⟨y, e1, hy, g1, n1⟩ := par_inv A (enter_param I A g1).1
    obtain ⟨z, e2, hz, g2, n2⟩ := par_inv A (enter_param I A g2).1
    have hyz : y ≠ z := by intro h; subst h; exact ne (nodup_inj hn hy hz)
    rcases I.two _ _ _ _ _ _ _ _ hyz g1 g2 hl hc with ⟨h, _⟩ | ⟨h, _⟩
    · exact absurd h (not_hit_w (n2 y (List.mem_of_getElem? hy)))
    · exact absurd h (not_hit_w (n1 z (List.mem_of_getElem? hz)))
  heap u h := I.heap u (List.mem_filter.1 h).1
  base := Nat.le_refl _

/-! ## Coming back -/

/-- What a function owes its caller. The result reaches only what a listed parameter
came with, or storage made since the call. -/
structure Exit (X : Ctx) (F : Fn) (s s' : St) (v : Val) : Prop where
  keeps : Keeps X s s'
  fits : Fits F.ret v
  heap : ∀ u ∈ s'.live, u.loc.1 = 0 → u.loc.2 < s'.next
  view : ∀ t a, v = .view t a → t ∈ s'.live ∧ t.id ∈ a ∧ (s'.store t.loc).isSome ∧
    ((∃ i p pa, i ∈ F.by_ ∧ X.par i = some (p, pa) ∧ t.loc = p.loc ∧
        (t.mode = .w → p.mode = .w) ∧ ∀ n ∈ pa, n ∈ a) ∨
      (t.loc.1 = 0 ∧ X.n0 ≤ t.loc.2))

/-- Every function keeps its promise, started in any frame. -/
def CalleeOk (P : Prog) (cf : Callee) : Prop := ∀ (X : Ctx) (F : Fn) (f : Nat) (s : St),
  X.ok → P f = some F → Inv X F.start s → X.n0 = s.next →
  cf X.d s f = .out ∨ ∃ s' v, cf X.d s f = .ok (s', v) ∧ Exit X F s s' v

/-- A borrow of the caller that no argument disturbs survives the call. -/
theorem outlive (ok : X.ok) (I : Inv X c s) (A : Args c F ys) {s' z e t a}
    (K : Keeps (callee X s ys) (enter X.d s ys) s') (g : Good X.d c s z e t a)
    (hz : z ∉ ys) (nh : ∀ y ∈ ys, hit e y .w = false) :
    t ∈ s'.live ∧ (s'.store t.loc).isSome := by
  obtain ⟨h1, h2, h3, _, h5⟩ := I.one _ _ _ _ g
  have hle := place_le ok h5
  have hs : ((enter X.d s ys).store t.loc).isSome := by rwa [enter_store hle (not_arg ok I g nh)]
  refine ⟨K.live t (enter_live ok I g nh) (Nat.lt_succ_of_le hle) (fun h => I.heap t h1 h) ?_, ?_⟩
  · intro i p pa hp hl hc
    obtain ⟨y, e', hy, g', n'⟩ := par_inv A hp
    have hy' := List.mem_of_getElem? hy
    have hyz : y ≠ z := by intro h; subst h; exact hz hy'
    rcases I.two _ _ _ _ _ _ _ _ hyz g' g hl hc with ⟨h, _⟩ | ⟨_, h⟩
    · exact absurd h (not_hit_w (nh y hy'))
    · exact h
  · by_cases h0 : t.loc.1 = 0
    · exact K.some_ _ h0 hs
    · rwa [K.same _ (by omega) (Nat.lt_succ_of_le hle)]

theorem back_inv (ok : X.ok) (I : Inv X c s) (A : Args c F ys) {s'}
    (K : Keeps (callee X s ys) (enter X.d s ys) s') (hh : ∀ u ∈ s'.live, u.loc.1 = 0 → u.loc.2 < s'.next) :
    Inv X (fun z => if z ∈ ys then none else access c ys .w z) s' := by
  have hp := ok.pos
  have same : ∀ z, s'.store (X.d, z) = if z ∈ ys then none else s.store (X.d, z) := by
    intro z
    rw [K.same (X.d, z) hp (Nat.lt_succ_self _)]
    simp [enter]
  have back : ∀ {z e t a}, Good X.d (fun z => if z ∈ ys then none else access c ys .w z) s' z e t a →
      z ∉ ys ∧ Good X.d c s z e t a ∧ ∀ y ∈ ys, hit e y .w = false := by
    intro z e t a ⟨h1, h2, h3⟩
    by_cases hz : z ∈ ys
    · simp [hz] at h1
    · simp only [hz, ite_false] at h1
      rw [same, ite_eq_right hz] at h3
      obtain ⟨h4, h5⟩ := access_inv h1 h2
      exact ⟨hz, ⟨h4, h2, h3⟩, h5⟩
  refine ⟨fun z => ?_, fun z e t a g => ?_, fun y z e f t u a b ne g1 g2 =>
    I.two y z e f t u a b ne (back g1).2.1 (back g2).2.1, hh,
    Nat.le_trans I.base K.next⟩
  · rw [same]
    by_cases hz : z ∈ ys
    · simp [hz, Matches]
    · simp only [hz, ite_false]
      exact matches_access (I.dom z)
  · obtain ⟨hz, g, nh⟩ := back g
    obtain ⟨_, h2, _, h4, h5⟩ := I.one _ _ _ _ g
    obtain ⟨h6, h7⟩ := outlive ok I A K g hz nh
    exact ⟨h6, h2, h7, h4, h5⟩

/-- Below the caller, a call does no more than the caller itself may. -/
theorem back_keeps (ok : X.ok) (I : Inv X c s) (A : Args c F ys) {s'}
    (K : Keeps (callee X s ys) (enter X.d s ys) s') : Keeps X s s' where
  next := K.next
  same l h0 h := by
    rw [K.same l h0 (Nat.lt_succ_of_lt h), enter_store (Nat.le_of_lt h) (by omega)]
  some_ l h0 h := by
    have := ok.pos
    exact K.some_ l h0 (by rwa [enter_store (by omega) (by omega)])
  live u h h1 h2 h3 := by
    have hin : u ∈ (enter X.d s ys).live := by
      simp only [enter, List.mem_filter]
      refine ⟨h, ?_⟩
      have : u.loc.1 ≠ X.d := by omega
      simp [this]
    refine K.live u hin (Nat.lt_succ_of_lt h1) (fun h => Nat.lt_of_lt_of_le (h2 h) I.base) ?_
    intro i p pa hp hl hc
    obtain ⟨y, e, _, g, _⟩ := par_inv A hp
    exact survive ok (I.one _ _ _ _ g).2.2.2.2 (fun h => h) h1 h2 h3 hl.symm hc

theorem mem_gather {i y e q k} (hi : i ∈ F.by_) (hy : ys[i]? = some y) (he : c y = some e)
    (h : (q, k) ∈ e.bound) : (q, if F.disjoint then .r else k) ∈ gather c F ys := by
  simp only [gather, List.mem_flatMap]
  refine ⟨i, hi, ?_⟩
  simp only [hy, he, lower]
  split
  · exact List.mem_map.2 ⟨_, h, rfl⟩
  · exact h

theorem call_sound {P : Prog} {cf : Callee} {c' x f ys} (ok : X.ok)
    (sig : ∀ f F, P f = some F → F.disjointOk = true) (H : CalleeOk P cf) (I : Inv X c s)
    (h : check P c (.call x f ys) = some c') :
    exec cf X.d s (.call x f ys) = .out ∨
      ∃ s', exec cf X.d s (.call x f ys) = .ok s' ∧ Inv X c' s' ∧ Keeps X s s' := by
  simp only [check] at h
  split at h <;> try simp at h
  rename_i F hx hF
  obtain ⟨⟨hn, hl, ha⟩, rfl⟩ := h
  have A : Args c F ys := args_of hl (List.all_eq_true.2 (by simpa using ha))
  have argSome : ∀ y ∈ ys, ∃ e, c y = some e := by
    intro y hy
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hy
    obtain ⟨_, e, _, he, _⟩ := A i y hi
    exact ⟨e, he⟩
  have hxy : x ∉ ys := by
    intro h; obtain ⟨e, he⟩ := argSome x h; simp [hx] at he
  have hcond : (s.store (X.d, x)).isNone ∧ ys.Nodup ∧ ∀ y ∈ ys, (s.store (X.d, y)).isSome := by
    refine ⟨by simp [store_none I hx], hn, fun y hy => ?_⟩
    obtain ⟨e, he⟩ := argSome y hy
    obtain ⟨v, hv, _⟩ := store_some I he
    simp [hv]
  simp only [exec]
  rw [ite_eq_left hcond]
  rcases H (callee X s ys) F f (enter X.d s ys) (callee_ok ok I A) hF (enter_inv ok I hn hl A) rfl with
    h | ⟨s', v, h, E⟩
  · left
    simp only [callee] at h
    simp [h]
  · right
    simp only [callee] at h
    simp only [h]
    have J := back_inv ok I A E.keeps E.heap
    have hsig := sig f F hF
    -- a `@disjoint` function has no parameter among its sources that can write
    have dis : ∀ i y e p pa, i ∈ F.by_ → ys[i]? = some y → Good X.d c s y e p pa → p.mode = .w →
        F.disjoint = false := by
      intro i y e p pa hi hy g hw
      obtain ⟨q, e', hq, he, hty, _, _⟩ := A i y hy
      rw [g.1] at he
      cases he
      obtain ⟨v, hv, hf⟩ := store_some I g.1
      rw [g.2.2] at hv
      cases hv
      cases hd : F.disjoint with
      | false => rfl
      | true =>
        simp only [Fn.disjointOk, hd] at hsig
        have := hsig
        simp at this
        have := this i hi
        rw [hty] at hf
        cases hq' : q.ty <;> simp_all [Fn.writes, Fits, canWrite]
    refine ⟨_, rfl, inv_set J (by simp [hxy, access_none hx]) E.fits (fun _ h => h) (Nat.le_refl _) E.heap ?_ ?_,
      (back_keeps ok I A E.keeps).trans (keeps_put ok (fun _ h => h) (Nat.le_refl _))⟩
    · intro t a hv _
      obtain ⟨h1, h2, h3, h4⟩ := E.view t a hv
      refine ⟨h1, h2, h3, ?_⟩
      rcases h4 with ⟨i, p, pa, hi, hp, hloc, hm, hs⟩ | ⟨h5, h6⟩
      · obtain ⟨y, e, hy, g, nh⟩ := par_inv A hp
        rcases (I.one _ _ _ _ g).2.2.2.2 with ⟨h5, k, hk, hw⟩ | ⟨j, k, q, qa, h5, h6, h7, h8, h9⟩ | h5
        · refine .inl ⟨by rw [hloc, h5], _, by rw [hloc]; exact mem_gather hi hy g.1 hk, fun h => ?_⟩
          simp [dis i y e p pa hi hy g (hm h), hw (hm h)]
        · exact .inr (.inl ⟨j, _, q, qa, mem_gather hi hy g.1 h5, h6, by rw [hloc, h7],
            fun h => h8 (hm h), fun n h => hs n (h9 n h)⟩)
        · exact .inr (.inr (by rw [hloc]; exact h5))
      · exact .inr (.inr ⟨h5, Nat.le_trans I.base h6⟩)
    · intro z f' t u a b hv _ g hloc hc
      obtain ⟨g1, g2, g3⟩ := g
      by_cases hz : z ∈ ys
      · simp [hz] at g1
      · simp only [hz, ite_false] at g1
        obtain ⟨g4, nh⟩ := access_inv g1 g2
        have g3' : s.store (X.d, z) = some (.view u b) := by
          rw [← g3, E.keeps.same (X.d, z) ok.pos (Nat.lt_succ_self _)]
          simp [enter, hz]
        have g : Good X.d c s z f' u b := ⟨g4, g2, g3'⟩
        obtain ⟨_, _, _, h4⟩ := E.view t a hv
        rcases h4 with ⟨i, p, pa, hi, hp, hl', hm, hs⟩ | ⟨h5, h6⟩
        · obtain ⟨y, e, hy, gy, ny⟩ := par_inv A hp
          have hy' := List.mem_of_getElem? hy
          have hyz : y ≠ z := by intro h; subst h; exact hz hy'
          rcases I.two _ _ _ _ _ _ _ _ hyz gy g (by rw [← hl', hloc]) (mode_le hm hc) with
            ⟨h, _⟩ | ⟨⟨q, k, hk, hr, hw⟩, hid⟩
          · exact absurd h (not_hit_w (nh y hy'))
          · refine .inr ⟨⟨q, _, mem_gather hi hy gy.1 hk, hr, fun h => ?_⟩, hs _ hid⟩
            simp [dis i y e p pa hi hy gy (hm h), hw (hm h)]
        · have h7 := I.heap u (I.one _ _ _ _ g).1 (by rw [← hloc]; exact h5)
          have h8 : s.next ≤ t.loc.2 := h6
          rw [hloc] at h8; omega

/-! ## Bodies -/

theorem stmt_sound {P : Prog} {cf : Callee} {c' q} (ok : X.ok)
    (sig : ∀ f F, P f = some F → F.disjointOk = true) (H : CalleeOk P cf) (I : Inv X c s)
    (h : check P c q = some c') :
    exec cf X.d s q = .out ∨ ∃ s', exec cf X.d s q = .ok s' ∧ Inv X c' s' ∧ Keeps X s s' := by
  by_cases hq : ∃ x f ys, q = .call x f ys
  · obtain ⟨x, f, ys, rfl⟩ := hq
    exact call_sound ok sig H I h
  · obtain ⟨s', h1, h2⟩ := step_sound ok q I (fun x f ys e => hq ⟨x, f, ys, e⟩) h
    refine .inr ⟨s', ?_, h2⟩
    cases q <;> first | exact absurd ⟨_, _, _, rfl⟩ hq | simp [exec, h1, Res.of]

theorem body_sound {P : Prog} {cf : Callee} (ok : X.ok)
    (sig : ∀ f F, P f = some F → F.disjointOk = true) (H : CalleeOk P cf) (p : List Stmt) :
    ∀ {c c' : Env} {s : St}, Inv X c s → checkAll P c p = some c' →
      execAll cf X.d s p = .out ∨ ∃ s', execAll cf X.d s p = .ok s' ∧ Inv X c' s' ∧ Keeps X s s' := by
  induction p with
  | nil =>
    intro c c' s I h
    simp [checkAll] at h; subst h
    exact .inr ⟨s, rfl, I, .refl X s⟩
  | cons q p ih =>
    intro c c' s I h
    simp only [checkAll, Option.bind_eq_some_iff] at h
    obtain ⟨d, h1, h2⟩ := h
    rcases stmt_sound ok sig H I h1 with h3 | ⟨t, h3, J, K⟩
    · exact .inl (by simp [execAll, h3])
    · rcases ih J h2 with h4 | ⟨u, h4, J', K'⟩
      · exact .inl (by simp [execAll, h3, h4])
      · exact .inr ⟨u, by simp [execAll, h3, h4], J', K.trans K'⟩

theorem finish_ok {F : Fn} {d r v} (h : ∀ y ∈ F.names, some y ≠ r → s.store (d, y) ≠ some .lin) :
    finish F d s r v = .ok (leave d s, v) := by
  simp only [finish]
  rw [ite_eq_right]
  simp only [List.any_eq_true, not_exists, not_and]
  intro y hy hh
  simp at hh
  exact h y hy (by simpa using hh.1) hh.2

/-- The end of a frame disturbs nothing its result reaches. -/
theorem leave_exit {F : Fn} {s' v} (ok : X.ok) (K : Keeps X s s') (hf : Fits F.ret v)
    (hh : ∀ u ∈ s'.live, u.loc.1 = 0 → u.loc.2 < s'.next)
    (hv : ∀ t a, v = .view t a → t ∈ s'.live ∧ t.id ∈ a ∧ (s'.store t.loc).isSome ∧
      ((∃ i p pa, i ∈ F.by_ ∧ X.par i = some (p, pa) ∧ t.loc = p.loc ∧
          (t.mode = .w → p.mode = .w) ∧ ∀ n ∈ pa, n ∈ a) ∨
        (t.loc.1 = 0 ∧ X.n0 ≤ t.loc.2))) :
    Exit X F s (leave X.d s') v := by
  have hp := ok.pos
  have st : ∀ l : Loc, l.1 ≠ X.d → (leave X.d s').store l = s'.store l := by
    intro l h; simp [leave, h]
  refine ⟨⟨K.next, ?_, ?_, ?_⟩, hf, ?_, ?_⟩
  · intro l h0 h
    rw [st l (by omega), K.same l h0 h]
  · intro l h0 h
    rw [st l (by omega)]; exact K.some_ l h0 h
  · intro u h h1 h2 h3
    have := K.live u h h1 h2 h3
    have hne : u.loc.1 ≠ X.d := by omega
    simp [leave, this, hne]
  · intro u h
    exact hh u (List.mem_filter.1 h).1
  · intro t a h
    obtain ⟨h1, h2, h3, h4⟩ := hv t a h
    have hne : t.loc.1 ≠ X.d := by
      rcases h4 with ⟨i, p, pa, _, hp', hl, _⟩ | ⟨h5, _⟩
      · have := ok.out i p pa hp'; rw [hl]; omega
      · omega
    exact ⟨by simp [leave, h1, hne], h2, by rwa [st _ hne], h4⟩

/-- No parameter is linear, so raw code loses nothing. -/
theorem no_lin {F : Fn} (I : Inv X F.start s) (h : F.params.all (·.ty != .lin) = true) :
    ∀ y, s.store (X.d, y) ≠ some .lin := by
  intro y hy
  have := I.dom y
  rw [hy] at this
  cases hs : F.start y with
  | none => simp [hs, Matches] at this
  | some e =>
    obtain ⟨p, hp, rfl⟩ := start_some hs
    have hn := List.all_eq_true.1 h p (List.mem_of_getElem? hp)
    simp only [hs, Matches] at this
    cases ht : p.ty <;> simp_all [Fits]

/-! ## Every function keeps its promise -/

theorem callFn_ok {P : Prog} (H : ∀ f F, P f = some F → F.core P = true) :
    ∀ n, CalleeOk P (callFn P n) := by
  have sig : ∀ f F, P f = some F → F.disjointOk = true := fun f F h => by
    have := H f F h
    simp only [Fn.core, Bool.and_eq_true] at this
    exact this.1
  intro n
  induction n with
  | zero => intro X F f s _ _ _ _; exact .inl rfl
  | succ n ih =>
    intro X F f s ok hF I hn0
    have hb := H f F hF
    simp only [Fn.core, Bool.and_eq_true] at hb
    replace hb := hb.2
    simp only [callFn, hF]
    split at hb
    · -- checked code
      rename_i p r hbody
      split at hb
      · rename_i c' hc
        simp only [Bool.and_eq_true] at hb
        obtain ⟨hr, hleak⟩ := hb
        rcases body_sound ok sig ih p I hc with h | ⟨s', h, J, K⟩
        · exact .inl (by simp [h])
        · right
          simp only [h]
          split at hr
          · rename_i e he
            simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hr
            obtain ⟨⟨hty, hsp⟩, hbd⟩ := hr
            obtain ⟨v, hv, hf⟩ := store_some J he
            simp only [hv]
            rw [finish_ok (fun y hy hyr hl => ?_)]
            · refine ⟨_, _, rfl, leave_exit ok K (hty ▸ hf) J.heap ?_⟩
              intro t a h
              subst h
              obtain ⟨h1, h2, h3, _, h5⟩ := J.one _ _ _ _ ⟨he, hsp, hv⟩
              refine ⟨h1, h2, h3, ?_⟩
              have give : ∀ q k, (q, k) ∈ e.bound → F.gives q = true := fun q k h =>
                List.all_eq_true.1 hbd _ h
              rcases h5 with ⟨_, k, hk, _⟩ | ⟨i, k, p, pa, hk, h6, h7, h8, h9⟩ | h5
              · have := give _ _ hk; simp [Fn.gives] at this
              · have := give _ _ hk
                simp [Fn.gives] at this
                exact .inl ⟨i, p, pa, this, h6, h7, h8, h9⟩
              · exact .inr h5
            · have := List.all_eq_true.1 hleak y hy
              have hyr' : y ≠ r := by intro h; subst h; exact hyr rfl
              have hd := J.dom y
              rw [hl] at hd
              cases hcy : c' y with
              | none => simp [hcy, Matches] at hd
              | some e' =>
                simp only [hcy, Matches] at hd
                cases hq : e'.ty <;> simp_all [Fits]
          · simp at hr
      · simp at hb
    · -- raw: a view of what a parameter views
      rename_i i k hbody
      simp only [Bool.and_eq_true] at hb
      obtain ⟨⟨⟨hret, hby⟩, hlin⟩, hpar⟩ := hb
      have hret : F.ret = .view k := by simpa using hret
      have hby : i ∈ F.by_ := by simpa using hby
      cases hq : F.params[i]? with
      | none => simp [hq] at hpar
      | some q =>
        simp only [hq, Option.any_some] at hpar
        split at hpar
        · rename_i m hm
          have hst : F.start i = some ⟨.view m, [(.own i, m)], false⟩ := by simp [Fn.start, hq, hm]
          obtain ⟨v, hv, hf⟩ := store_some I hst
          obtain ⟨t, a, rfl, hmt⟩ := fits_view hf
          have hkt : k = .w → t.mode = .w := by
            intro h; subst h; rw [← hmt]; cases m <;> simp_all
          have g : Good X.d F.start s i _ t a := ⟨hst, rfl, hv⟩
          obtain ⟨h1, h2, h3, _, h5⟩ := I.one _ _ _ _ g
          right
          simp only [hv]
          rw [ite_eq_left ⟨h1, h3⟩]
          rw [finish_ok (s := ⟨s.store, ⟨s.next, t.loc, k⟩ :: touch s.live t.loc a k, s.next + 1⟩)
            (fun y _ _ => no_lin I hlin y)]
          refine ⟨_, _, rfl, leave_exit ok ⟨Nat.le_succ _, fun _ _ _ => rfl, fun _ _ h => h, ?_⟩
            (by simp [hret, Fits]) ?_ ?_⟩
          · intro u h6 h7 h8 h9
            exact List.mem_cons_of_mem _ (mem_touch.2 ⟨h6, fun hl hc => survive ok h5 hkt h7 h8 h9 hl hc⟩)
          · intro u hu h0
            rcases List.mem_cons.1 hu with rfl | hu
            · exact Nat.lt_succ_of_lt (I.heap t h1 h0)
            · exact Nat.lt_succ_of_lt (I.heap u (mem_touch.1 hu).1 h0)
          · intro t' a' h
            cases h
            refine ⟨List.mem_cons_self, by simp, h3, ?_⟩
            rcases h5 with ⟨_, k', hk', _⟩ | ⟨j, k', p, pa, hk', h6, h7, h8, h9⟩ | h5
            · simp at hk'
            · simp at hk'
              obtain ⟨rfl, _⟩ := hk'
              exact .inl ⟨j, p, pa, hby, h6, h7, fun h => h8 (hkt h), fun n h => List.mem_cons_of_mem _ (h9 n h)⟩
            · exact .inr h5
        · simp at hpar
    · -- raw: new storage
      rename_i k hbody
      simp only [Bool.and_eq_true] at hb
      obtain ⟨hret, hlin⟩ := hb
      have hret : F.ret = .view k := by simpa using hret
      have hp := ok.pos
      right
      rw [finish_ok (fun y _ _ => ?_)]
      · refine ⟨_, _, rfl, leave_exit ok ⟨Nat.le_succ _, ?_, ?_, fun u h _ _ _ => List.mem_cons_of_mem _ h⟩
          (by simp [hret, Fits]) ?_ ?_⟩
        · intro l h0 _
          exact put_ne _ _ (by intro e; subst e; simp at h0)
        · intro l _ h
          simp only [put]; split
          · rfl
          · exact h
        · intro u hu h0
          rcases List.mem_cons.1 hu with rfl | hu
          · exact Nat.lt_succ_self _
          · exact Nat.lt_succ_of_lt (I.heap u hu h0)
        · intro t a h
          cases h
          exact ⟨List.mem_cons_self, by simp, by simp, .inr ⟨rfl, by simp [hn0]⟩⟩
      · show put s.store (0, s.next) (some .int) (X.d, y) ≠ some .lin
        have hne : ((X.d, y) : Loc) ≠ (0, s.next) := by
          intro e; have := congrArg Prod.fst e; simp at this; omega
        rw [put_ne _ _ hne]
        exact no_lin I hlin y

/-! ## Whole programs -/

/-- Every function is accepted, each by itself. -/
def Accepted (P : Prog) : Prop := ∀ f F, P f = some F → F.ok P = true

theorem core_sound (P : Prog) (H : ∀ f F, P f = some F → F.core P = true)
    {f F} (hF : P f = some F) (hp : F.params = []) (n : Nat) : run P n f ≠ .stuck := by
  have hs : F.start = fun _ => none := by funext i; simp [Fn.start, hp]
  have I : Inv ⟨1, fun _ => none, 0⟩ F.start .empty := by
    rw [hs]
    refine ⟨fun _ => trivial, ?_, ?_, ?_, Nat.le_refl _⟩
    · intro _ _ _ _ g; have := g.1; simp at this
    · intro _ _ _ _ _ _ _ _ _ g; have := g.1; simp at this
    · intro u h; simp [St.empty] at h
  have h := callFn_ok H n ⟨1, fun _ => none, 0⟩ F f .empty ⟨Nat.le_refl _, fun _ _ _ h => by simp at h⟩ hF I rfl
  rcases h with h | ⟨s', v, h, _⟩ <;> simp only [run] <;> rw [h] <;> simp

/-- **Soundness.** If every function is accepted, a function that takes no arguments
never gets stuck, however deep its calls go. Losing a linear value counts as stuck. -/
theorem sound (P : Prog) (H : Accepted P) {f F} (hF : P f = some F) (hp : F.params = []) (n : Nat) :
    run P n f ≠ .stuck :=
  core_sound P (fun f F h => by have := H f F h; simp only [Fn.ok, Bool.and_eq_true] at this; exact this.2) hF hp n

end Vestra.Calls

#print axioms Vestra.Calls.sound
