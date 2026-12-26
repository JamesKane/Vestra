import Vestra.StoresMove
/-
Step 3, third part: the statements that do not write through a place. Making, moving,
copying, borrowing, pairing and taking apart.
-/
namespace Vestra.Stores
open Vestra (Mode conflict conflict_comm conflict_w)
variable {c : Env} {s : St}

/-- The two halves of the invariant for a step: a trap is a defined stop. -/
def Good (c : Env) : Res St → Prop
  | .ok s => Inv c s
  | .trap => True
  | .stuck => False

theorem hp_live {L n v p} : hp { s with live := L, next := n } v p = hp s v p := by
  have := pt_live (s := { s with store := fun _ => some v }) (L := L) (n := n) (x := 0) (p := p)
  have fl : ∀ (p : List Nat) P, follow { s with live := L, next := n } P p = follow s P p := by
    intro p
    induction p with
    | nil => intro P; rfl
    | cons a p ih =>
      intro P
      have : next { s with live := L, next := n } P a = next s P a := by
        match a with
        | 0 | 1 | 2 | 3 => rfl
        | a + 4 => rfl
      simp only [follow, this]
      cases next s P a <;> simp [ih]
  exact fl p _

theorem fresh_inv {x f c'} (h : fresh c x f = some c') : c x = none ∧ c' = set c x (some f) := by
  simp only [fresh] at h
  split at h <;> simp at h
  rename_i hx
  exact ⟨by simpa using hx, h.symm⟩

/-- A held value may be given to a variable when the checker says so. -/
theorem give {x v f c'} (I : Inv c s) (H : Held c s v f) (h : fresh c x f = some c') :
    ∃ s', bind_ s x v = .ok s' ∧ Inv c' s' := by
  obtain ⟨h1, rfl⟩ := fresh_inv h
  have hs : s.store x = none := by have := I.dom x; rw [h1] at this; simpa using this.symm
  exact ⟨s.add x v, by simp [bind_, hs, St.add], inv_new I H h1⟩

/-! ## Values that hold no view -/

theorem views_reach {p : List Nat} : ∀ {t u : Ty}, t.views = false → t.reach p = some u → 3 ∉ p ∧ u.views = false := by
  induction p with
  | nil => intro t u h1 h2; cases t <;> simp_all [Ty.reach]
  | cons n p ih =>
    intro t u h1 h2
    match t, n with
    | .pair a b, 0 => simp [Ty.views] at h1; simp [Ty.reach] at h2; simpa using ih h1.1 h2
    | .pair a b, 1 => simp [Ty.views] at h1; simp [Ty.reach] at h2; simpa using ih h1.2 h2
    | .opt a, 2 => simp [Ty.views] at h1; simp [Ty.reach] at h2; simpa using ih h1 h2
    | .view .., _ => simp [Ty.views] at h1
    | .int, _ | .lin, _ | .code _, _ | .obj .., _ => simp [Ty.reach] at h2
    | .pair .., n + 2 => simp [Ty.reach] at h2
    | .opt _, 0 | .opt _, 1 | .opt _, n + 3 => simp [Ty.reach] at h2

theorem fits_view {T t a} (h : Fits T (.view t a)) : T.views = true := by
  cases T <;> simp_all [Fits, Ty.views]

/-- Only the bound of a type that holds views matters. -/
theorem Held.trim {v f} (H : Held c s v f) : Held c s v { f with bound := inner f.ty f.bound } := by
  by_cases hv : f.ty.views = true
  · have : inner f.ty f.bound = f.bound := by simp [inner, hv]
    rw [this]; exact H
  · have hv : f.ty.views = false := by simpa using hv
    have no3 : ∀ {p P}, hp s v p = some P → 3 ∉ p := by
      intro p P h; obtain ⟨t, h1, _⟩ := H.typed p P h; exact (views_reach hv h1).1
    have nov : ∀ {p P t a}, hp s v p = some P → P.v ≠ .view t a := by
      intro p P t a h h2; obtain ⟨T, h1, h3⟩ := H.typed p P h
      rw [h2] at h3; have := fits_view h3; rw [(views_reach hv h1).2] at this; cases this
    exact ⟨H.typed, H.live, fun p P z e r Q h3 h => absurd h3 (no3 h),
      H.apart, H.noloop, fun p P t a z e r Q h h2 => absurd h2 (nov h), H.into, H.self, H.nils,
      H.home, by simp [inner, hv, Names], by simp [inner, hv]⟩

/-- A value with no view in it, whatever else there is. -/
theorem held_plain {v f} (hv : f.ty.views = false) (hb : f.bound = [])
    (ty : ∀ p P, hp s v p = some P → ∃ t, f.ty.reach p = some t ∧ Fits t P.v)
    (ni : ∀ n P, n ∈ f.nils → hp s v (emb n) = some P → P.v = .nil) : Held c s v f := by
  have no3 : ∀ {p P}, hp s v p = some P → 3 ∉ p := by
    intro p P h; obtain ⟨t, h1, _⟩ := ty p P h; exact (views_reach hv h1).1
  have nov : ∀ {p P t a}, hp s v p = some P → P.v ≠ .view t a := by
    intro p P t a h h2; obtain ⟨T, h1, h3⟩ := ty p P h
    rw [h2] at h3; have := fits_view h3; rw [(views_reach hv h1).2] at this; cases this
  exact ⟨ty, fun p P t a h h2 => absurd h2 (nov h), fun p P z e r Q h3 h => absurd h3 (no3 h),
    fun p q P Q h3 _ h => absurd h3 (no3 h), fun p q P Q h3 h => absurd h3 (no3 h),
    fun p P t a z e r Q h h2 => absurd h2 (nov h), fun p P z e r Q t a h3 h => absurd h3 (no3 h),
    fun p P q Q t a h3 h => absurd h3 (no3 h), ni,
    fun p P h3 h => absurd h3 (no3 h), by simp [hb, Names], by simp [hb]⟩

/-- A value with nothing in it. -/
theorem leaf_pt {v p P} (h : hp s v p = some P) (hv : v = .int ∨ v = .lin ∨ v = .nil ∨ ∃ g, v = .code g) : p = [] ∧ P.v = v := by
  cases p with
  | nil => simp [hp, follow, root] at h; subst h; simp
  | cons n p =>
    exfalso
    simp only [hp, follow, Option.bind_eq_some_iff] at h
    obtain ⟨R, h1, _⟩ := h
    match n with
    | 0 | 1 | 2 | 3 => rcases hv with rfl | rfl | rfl | ⟨_, rfl⟩ <;> simp [next, root] at h1
    | n + 4 => simp [next] at h1

theorem held_int : Held c s .int ⟨.int, [], false, []⟩ :=
  held_plain rfl rfl (fun p P h => by obtain ⟨rfl, hr⟩ := leaf_pt h (by simp); exact ⟨.int, rfl, by rw [hr]; trivial⟩) (by simp)
theorem held_lin : Held c s .lin ⟨.lin, [], false, []⟩ :=
  held_plain rfl rfl (fun p P h => by obtain ⟨rfl, hr⟩ := leaf_pt h (by simp); exact ⟨.lin, rfl, by rw [hr]; trivial⟩) (by simp)
theorem held_code {g} : Held c s (.code g) ⟨.code g, [], false, []⟩ :=
  held_plain rfl rfl (fun p P h => by obtain ⟨rfl, hr⟩ := leaf_pt h (by simp); exact ⟨.code g, rfl, by rw [hr]; rfl⟩) (by simp)
theorem held_nil {t ns} : Held c s .nil ⟨.opt t, [], false, ns⟩ := by
  have e : ∀ {p P}, hp s .nil p = some P → p = [] ∧ P.v = .nil := fun h => leaf_pt h (by simp)
  constructor
  · intro p P h; obtain ⟨rfl, hr⟩ := e h; exact ⟨.opt t, rfl, by rw [hr]; trivial⟩
  · intro p P t a h h2; rw [(e h).2] at h2; cases h2
  · intro p P z e' r Q h3 h; rw [(e h).1] at h3; simp at h3
  · intro p q P Q h3 _ h; rw [(e h).1] at h3; simp at h3
  · intro p q P Q h3 h; rw [(e h).1] at h3; simp at h3
  · intro p P t a z e' r Q h h2; rw [(e h).2] at h2; cases h2
  · intro p P z e' r Q t a h3 h; rw [(e h).1] at h3; simp at h3
  · intro p P q Q t a h3 h; rw [(e h).1] at h3; simp at h3
  · intro n P _ h; exact (e h).2
  · intro p P h3 h; rw [(e h).1] at h3; simp at h3
  · simp [Names]
  · simp

/-! ## Taking out of a variable -/

def St.gone (s : St) (y : Var) : St := { s with live := touch s.live (y, []) [] .w, store := set s.store y none }

/-- The checker's state after `y` is moved out, but with `y` still there. -/
def stay (c : Env) (y : Var) (e : Ent) : Env := set (access c y [] .w) y (some e)

theorem moveOut_inv {y c' e} (h : moveOut c y = some (c', e)) :
    ∃ e0, c y = some e0 ∧ e0.spoiled = false ∧ e = { e0 with bound := inner e0.ty e0.bound } ∧
      c' = set (access c y [] .w) y none := by
  simp only [moveOut] at h
  split at h <;> try simp at h
  rename_i e0 h0
  exact ⟨e0, h0, h.1, h.2.2.symm, h.2.1.symm⟩

theorem set_set {α} (f : Var → Option α) (x a b) : set (set f x a) x b = set f x b := by
  funext z; simp only [set]; split <;> rfl
theorem set_same {α} {f : Var → Option α} {x a} (h : f x = a) : set f x a = f := by
  funext z; simp only [set]; split <;> simp_all

theorem stay_ok (I : Inv c s) {y e} (hy : c y = some e) (hs : e.spoiled = false) :
    ∃ v, s.store y = some v ∧ takeOut s y = .ok (s.gone y, v) ∧
      Inv (stay c y e) { s with live := touch s.live (y, []) [] .w } ∧ Quiet (stay c y e) y := by
  have hpl : place c y [] .w = some (e, e.ty) := by simp [place, hy, Ty.at_, hs]
  obtain ⟨P, L, h1, _, _, h4, _, _, h7, _⟩ := access_ok I hpl
  have hd := I.dom y
  rw [hy] at hd
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hd.symm
  have hg : s.get (y, []) = some v := by simp [St.get, hv, Val.get]
  have ha : at_ s y [] .w = .ok ({ s with live := touch s.live (y, []) [] .w }, (y, []), [], v) := by
    simp [at_, walk, hg]
  have hL : L = touch s.live (y, []) [] .w := by
    rw [ha] at h1; injection h1 with h1; injection h1 with h1 _; injection h1 with _ h1 _; exact h1.symm
  subst hL
  refine ⟨v, hv, by simp [takeOut, ha, bind, Res.bind, pure, St.gone], inv_acc (n := s.next) I ?_ ?_ h7, ?_⟩
  · intro x
    by_cases hx : x = y
    · subst hx; simp [stay, hy]
    · simp [stay, set, hx, access]
  · intro x f h
    by_cases hx : x = y
    · subst hx; simp [stay] at h; subst h; exact ⟨e, hy, rfl, rfl, fun h => ⟨h, .inl rfl⟩, fun _ h => h⟩
    · simp only [stay, set, hx, ite_false] at h
      obtain ⟨e', a, b, c', d, e''⟩ := access_inv h
      exact ⟨e', a, b, c', fun h => ⟨(d h).1, .inr (d h).2⟩, e''⟩
  · intro z f hz h hf
    simp only [stay, set, hz, ite_false] at h
    obtain ⟨e', _, _, b, d, _⟩ := access_inv h
    have := (d hf).2
    simpa [hit, b] using this

theorem quiet_none {y e} (q : Quiet (set c y e) y) : Quiet (set c y none) y := by
  intro z f hz h hs
  exact q z f hz (by simpa [set, hz] using h) hs

/-- **Moving a variable out** does not get stuck, and leaves a held value. -/
theorem take_ok (I : Inv c s) {y c' e} (h : moveOut c y = some (c', e)) :
    ∃ v, takeOut s y = .ok (s.gone y, v) ∧ Inv c' (s.gone y) ∧ Held c' (s.gone y) v e ∧
      c' y = none ∧ Quiet c' y ∧ e.spoiled = false := by
  obtain ⟨e0, hy, hs, rfl, rfl⟩ := moveOut_inv h
  obtain ⟨v, hv, h1, h2, h3⟩ := stay_ok I hy hs
  obtain ⟨h4, h5⟩ := take_pure h2 h3 (e := e0) (by simp [stay]) hs hv
  rw [stay, set_set] at h4 h5
  exact ⟨v, h1, h4, h5.trim, by simp, quiet_none h3, hs⟩

/-! ## Two held values -/

/-- Two held values that have nothing to do with each other. -/
structure Cross (s : St) (v w : Val) : Prop where
  rel : ∀ p q P Q, 3 ∈ p → 3 ∈ q → hp s v p = some P → hp s w q = some Q → Near P.loc Q.loc →
    conflict P.m Q.m = true → False
  vw : ∀ p q P Q t a, 3 ∈ p → hp s v p = some P → hp s w q = some Q → Q.v = .view t a → t.mode = .w →
    Near P.loc t.loc → t.id ∈ P.thr
  wv : ∀ p q P Q t a, 3 ∈ q → hp s v p = some P → hp s w q = some Q → P.v = .view t a → t.mode = .w →
    Near Q.loc t.loc → t.id ∈ Q.thr

/-- A held value and a variable that it does not view, which is then taken out too. -/
theorem held_drop {w f y e v} (H : Held c s w f) (q : Quiet c y) (hy : c y = some e)
    (hs : e.spoiled = false) (hv : s.store y = some v) (hn : hit f y [] .w = false) :
    Held (set c y none) (s.drop y) w f ∧ Cross (s.drop y) v w := by
  have old : ∀ {z g}, set c y none z = some g → z ≠ y ∧ c z = some g := by
    intro z g h
    by_cases hz : z = y
    · subst hz; simp at h
    · exact ⟨hz, by simpa [set, hz] using h⟩
  have no : ∀ {p k up}, ¬ Names f y p k up := by
    intro p k up h
    have := not_hit hn h.weak
    rw [conflict_w] at this; cases this
  have dn : ∀ {u p P}, hp (s.drop y) u p = some P → hp s u p = some P :=
    fun h => follow_mono (fun _ _ => drop_le) h
  have hP0 : pt s y [] = some ⟨(y, []), [], none, .w, v⟩ := by simp [pt, hv, follow]
  have away : ∀ {p P}, 3 ∈ p → hp s w p = some P → P.loc.1 ≠ y := fun h3 h hl =>
    no (H.rel _ _ y e [] _ h3 h hy (.inl hs) hP0 ⟨hl, .inr (by simp)⟩ (by rw [conflict_comm]; exact conflict_w _)).1
  refine ⟨⟨fun p P h => H.typed p P (dn h), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro p P t a h h2
    obtain ⟨a1, a2, a3⟩ := H.live p P t a (dn h) h2
    refine ⟨a1, a2, ?_⟩
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 a3
    have : hp s w (p ++ [3]) = some ⟨t.loc, a, some t.id, Mode.min P.m t.mode, u⟩ := by
      have h := dn h
      simp only [hp] at h ⊢
      rw [follow_append, h]; simp [follow, next, h2, hu]
    rw [drop_get (away (by simp) this)]; exact a3
  · intro p P z g r Q h3 h hz hg hQ hl hc
    obtain ⟨a, b, d⟩ := H.rel p P z g r Q h3 (dn h) (old hz).2 hg (drop_pt hQ).2 hl hc
    exact ⟨a, b, fun h => ⟨(d h).1.back (fun _ _ => drop_le) hQ, (d h).2⟩⟩
  · intro p r P Q h3 h4 h h'
    exact H.apart p r P Q h3 h4 (dn h) (dn h')
  · intro p r P Q h3 h h'
    exact H.noloop p r P Q h3 (dn h) (dn h')
  · intro p P t a z g r Q h h2 h3 hz hg hQ
    exact H.out p P t a z g r Q (dn h) h2 h3 (old hz).2 hg (drop_pt hQ).2
  · intro p P z g r Q t a h3 h hz hg hQ
    exact H.into p P z g r Q t a h3 (dn h) (old hz).2 hg (drop_pt hQ).2
  · intro p P r Q t a h3 h h'
    exact H.self p P r Q t a h3 (dn h) (dn h')
  · intro n P h h'
    exact H.nils n P h (dn h')
  · intro p P h3 h
    obtain ⟨g, a, b⟩ := H.home p P h3 (dn h)
    exact ⟨g, by rw [set_ne _ _ (away h3 (dn h))]; exact a, b⟩
  · exact fun x g n h => H.nilw x g n (old h).2
  · intro b hb
    rw [set_ne _ _ (no_src hn hb)]; exact H.src b hb
  · intro p r P Q h3 h4 h h' hl hc
    obtain ⟨P', h1, _, h2⟩ := pt_of_hp hv (dn h)
    obtain rfl := h2 h3
    exact no (H.rel r Q y e p _ h4 (dn h') hy (.inl hs) h1 hl.symm (by rw [conflict_comm]; exact hc)).1
  · intro p r P Q t a h3 h h' hv' hw hl
    obtain ⟨P', h1, _, h2⟩ := pt_of_hp hv (dn h)
    obtain rfl := h2 h3
    exact (H.out r Q t a y e p _ (dn h') hv' hw hy (.inl hs) h1 hl).resolve_right no
  · intro p r P Q t a h3 h h' hv' hw hl
    obtain ⟨P', h1, h2, _⟩ := pt_of_hp hv (dn h)
    exact H.into r Q y e p P' t a h3 (dn h') hy hs h1 (h2.trans hv') hw hl

/-- **Moving a second variable out** while a value is held. `y` is where that value was. -/
theorem take_two (I : Inv c s) {y v e z d f} (H : Held c s v e) (hy : c y = none) (q : Quiet c y)
    (he : e.spoiled = false) (h : moveOut c z = some (d, f)) (hn : hit e z [] .w = false) :
    ∃ w, takeOut s z = .ok (s.gone z, w) ∧ Inv d (s.gone z) ∧ Held d (s.gone z) v e ∧
      Held d (s.gone z) w f ∧ Cross (s.gone z) v w := by
  obtain ⟨w, h1, h2, _⟩ := take_ok I h
  obtain ⟨f0, hz, hf, rfl, rfl⟩ := moveOut_inv h
  have zy : z ≠ y := by intro h; subst h; rw [hy] at hz; cases hz
  have sy : s.store y = none := by have := I.dom y; rw [hy] at this; simpa using this.symm
  -- put the held value back, and take the other out of that
  have I1 := inv_new I H hy
  have hz1 : set c y (some e) z = some f0 := by simp [set, zy, hz]
  have hm : moveOut (set c y (some e)) z =
      some (set (access (set c y (some e)) z [] .w) z none, { f0 with bound := inner f0.ty f0.bound }) := by
    simp [moveOut, hz1, hf]
  obtain ⟨w', k1, k2, k3, _⟩ := take_ok I1 hm
  have hw : w' = w := by
    have hg : (s.add y v).get (z, []) = s.get (z, []) := by simp [St.get, St.add, set, zy]
    simp only [takeOut, at_, walk, bind, Res.bind] at h1 k1
    rw [hg] at k1
    cases hgz : s.get (z, []) with
    | none => rw [hgz] at h1; simp at h1
    | some u =>
      rw [hgz] at h1 k1
      simp [pure] at h1 k1
      rw [← h1.2, ← k1.2]
  subst hw
  let c2 := set (access (set c y (some e)) z [] .w) z none
  have hy2 : c2 y = some e := by
    simp only [c2, set, Ne.symm zy, ite_false, access, ite_true, Option.map_some, hn, he, Bool.or_self]
    cases e; simp_all
  have q2 : Quiet c2 y := by
    intro x g hx hg hgs
    by_cases hxz : x = z
    · subst hxz; simp [c2] at hg
    · simp only [c2, set, hxz, ite_false] at hg
      obtain ⟨g', a, _, b, d, _⟩ := access_inv hg
      simp only [set, hx, ite_false] at a
      have := q x g' hx a (d hgs).1
      simpa [hit, b] using this
  have fn : hit { f0 with bound := inner f0.ty f0.bound } y [] .w = false := by
    have := q z f0 zy hz hf
    simp only [inner]
    split
    · simpa [hit] using this
    · simp [hit]
  have ec : set c2 y none = set (access c z [] .w) z none := by
    funext x
    by_cases h1 : x = y
    · subst h1; simp [set, access, hy]
    · by_cases h2 : x = z <;> simp [c2, set, access, h1, h2]
  have es : ((s.add y v).gone z).drop y = s.gone z := by
    simp only [St.gone, St.drop, St.add]
    congr 1
    funext x
    by_cases h1 : x = y
    · subst h1; simp [set, sy]
    · simp [set, h1]
  have hv2 : ((s.add y v).gone z).store y = some v := by simp [St.gone, St.add, set, Ne.symm zy]
  have a1 := (take_pure k2 q2 hy2 he hv2).2
  have a2 := held_drop k3 q2 hy2 he hv2 fn
  change Held (set c2 y none) _ _ _ at a1
  rw [ec, es] at a1
  have a3 := a2.1
  have a4 := a2.2
  change Held (set c2 y none) _ _ _ at a3
  rw [ec, es] at a3
  rw [es] at a4
  exact ⟨w', h1, h2, a1, a3, a4⟩

/-- A held value stays one when an unrelated value is given to a new variable. -/
theorem held_add {v w e f y} (I : Inv c s) (V : Held c s v e) (H : Held c s w f) (X : Cross s v w)
    (hy : c y = none) : Held (set c y (some e)) (s.add y v) w f := by
  have hsx : s.store y = none := by have := I.dom y; rw [hy] at this; simpa using this.symm
  have none_ : ∀ {l : Loc} {w}, s.get l = some w → l.1 ≠ y := by
    intro l w h hl; simp [St.get, hl, hsx] at h
  have le : ∀ l w, s.get l = some w → (s.add y v).get l = some w := by
    intro l w h; simpa [St.get, St.add, set, none_ h] using h
  have old : ∀ {z g}, z ≠ y → set c y (some e) z = some g → c z = some g := by
    intro z e h; simp [set, h]
  have bk : ∀ {p P}, hp (s.add y v) w p = some P → hp s w p = some P :=
    fun h => follow_back le (fun q R t a _ hR hv => (H.live q R t a hR hv).2.2) h
  have bv : ∀ {p P}, pt (s.add y v) y p = some P → 3 ∈ p → hp s v p = some P := by
    intro p P h h3
    obtain ⟨P', h1, _, h2⟩ := hp_of_pt (v := v) (by simp [St.add]) h
    obtain rfl := h2 h3
    exact follow_back le (fun q R t a _ hR hv => (V.live q R t a hR hv).2.2) h1
  have bv' : ∀ {p P}, pt (s.add y v) y p = some P → ∃ P', hp s v p = some P' ∧ P'.v = P.v := by
    intro p P h
    obtain ⟨P', h1, h2, _⟩ := hp_of_pt (v := v) (by simp [St.add]) h
    exact ⟨P', follow_back le (fun q R t a _ hR hv => (V.live q R t a hR hv).2.2) h1, h2⟩
  have same : ∀ {z e p P}, z ≠ y → c z = some e → Seen e p → pt (s.add y v) z p = some P → pt s z p = some P := by
    intro z e p P hz he hs h
    have hst : (s.add y v).store z = s.store z := by simp [St.add, set, hz]
    simp only [pt, hst, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨u, h1, h2⟩ := h
    refine ⟨u, h1, follow_back le (fun q R t a hq hR hv => ?_) h2⟩
    have h3 : 3 ∈ p := by obtain ⟨w, rfl⟩ := hq; simp
    exact (I.live z e q R t a he (hs.resolve_right (fun h => h h3)) (by simp [pt, h1, hR]) hv).2.2
  have tg : ∀ {t : Tag}, (s.get t.loc).isSome → t.loc.1 ≠ y := by
    intro t h; obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 h; exact none_ hu
  constructor
  · exact fun p P h => H.typed p P (bk h)
  · intro p P t a h h2
    obtain ⟨a1, a2, a3⟩ := H.live p P t a (bk h) h2
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 a3
    exact ⟨a1, a2, by simp [le _ _ hu]⟩
  · intro p P z g r Q h3 h hz hg hQ hl hc
    by_cases h1 : z = y
    · subst h1
      exfalso
      by_cases h4 : 3 ∈ r
      · exact X.rel r p Q P h4 h3 (bv hQ h4) (bk h) hl.symm (by rw [conflict_comm]; exact hc)
      · exact none_ (star_get (bk h) h3) (hl.1.trans (by rw [(pt_flat hQ h4).1]))
    · obtain ⟨a, b, d⟩ := H.rel p P z g r Q h3 (bk h) (old h1 hz) hg (same h1 (old h1 hz) hg hQ) hl hc
      exact ⟨a, b, fun h => ⟨(d h).1.mono le, (d h).2⟩⟩
  · exact fun p r P Q h3 h4 h h' => H.apart p r P Q h3 h4 (bk h) (bk h')
  · exact fun p r P Q h3 h h' => H.noloop p r P Q h3 (bk h) (bk h')
  · intro p P t a z g r Q h h2 h3 hz hg hQ hl
    by_cases h1 : z = y
    · subst h1
      by_cases h4 : 3 ∈ r
      · exact .inl (X.vw r p Q P t a h4 (bv hQ h4) (bk h) h2 h3 hl)
      · exact absurd (hl.1.symm.trans (by rw [(pt_flat hQ h4).1])) (tg (H.live p P t a (bk h) h2).2.2)
    · exact H.out p P t a z g r Q (bk h) h2 h3 (old h1 hz) hg (same h1 (old h1 hz) hg hQ) hl
  · intro p P z g r Q t a h3 h hz hg hQ hv hw hl
    by_cases h1 : z = y
    · subst h1
      obtain ⟨Q', b1, b2⟩ := bv' hQ
      exact X.wv r p Q' P t a h3 b1 (bk h) (b2.trans hv) hw hl
    · exact H.into p P z g r Q t a h3 (bk h) (old h1 hz) hg (same h1 (old h1 hz) (.inl hg) hQ) hv hw hl
  · exact fun p P r Q t a h3 h h' => H.self p P r Q t a h3 (bk h) (bk h')
  · exact fun n P h h' => H.nils n P h (bk h')
  · intro p P h3 h
    obtain ⟨g, a, b⟩ := H.home p P h3 (bk h)
    exact ⟨g, by rw [set_ne _ _ (none_ (star_get (bk h) h3))]; exact a, b⟩
  · intro x g n h hn hN
    by_cases h1 : x = y
    · subst h1
      obtain ⟨q, j, hb, _⟩ := hN
      have := H.src _ hb
      simp [hy] at this
    · exact H.nilw x g n (old h1 h) hn hN
  · intro b hb
    have := H.src b hb
    have hne : b.1.1 ≠ y := by intro h'; rw [h', hy] at this; cases this
    rw [set_ne _ _ hne]; exact this

/-! ## Putting together and taking apart -/

theorem pair_pt {v w p P} (h : hp s (.pair v w) p = some P) :
    (p = [] ∧ P.v = .pair v w) ∨
    (∃ q P', p = 0 :: q ∧ hp s v q = some P' ∧ P'.v = P.v ∧ (3 ∈ q → P' = P)) ∨
    (∃ q P', p = 1 :: q ∧ hp s w q = some P' ∧ P'.v = P.v ∧ (3 ∈ q → P' = P)) := by
  match p with
  | [] => simp [hp, follow, root] at h; subst h; simp
  | 0 :: q =>
    simp only [hp, follow, next, root, Option.bind_some] at h
    obtain ⟨P', h1, h2, h3⟩ := sim_eq (P' := root v) (by rfl) (by rfl) h
    exact .inr (.inl ⟨q, P', rfl, h1, h2, h3⟩)
  | 1 :: q =>
    simp only [hp, follow, next, root, Option.bind_some] at h
    obtain ⟨P', h1, h2, h3⟩ := sim_eq (P' := root w) (by rfl) (by rfl) h
    exact .inr (.inr ⟨q, P', rfl, h1, h2, h3⟩)
  | 2 :: q | 3 :: q => simp [hp, follow, next, root] at h
  | (n + 4) :: q => simp [hp, follow, next] at h

theorem Names.left {e f x p k up} (h : Names e x p k up) {ty b ns} : Names ⟨ty, e.bound ++ f, b, ns⟩ x p k up := by
  obtain ⟨q, j, h1, h2⟩ := h; exact ⟨q, j, by simp [h1], h2⟩
theorem Names.right {e f x p k up} (h : Names e x p k up) {ty b ns} : Names ⟨ty, f ++ e.bound, b, ns⟩ x p k up := by
  obtain ⟨q, j, h1, h2⟩ := h; exact ⟨q, j, by simp [h1], h2⟩

theorem along_cons {n : Nat} {p q} : Along (n :: p) (n :: q) ↔ Along p q := by simp [Along, List.cons_prefix_cons]

theorem held_pair {v w e f} (V : Held c s v e) (W : Held c s w f) (X : Cross s v w) :
    Held c s (.pair v w) ⟨.pair e.ty f.ty, e.bound ++ f.bound, false,
      e.nils.map (.fst :: ·) ++ f.nils.map (.snd :: ·)⟩ := by
  constructor
  · intro p P h
    rcases pair_pt h with ⟨rfl, hr⟩ | ⟨q, P', rfl, h1, h2, _⟩ | ⟨q, P', rfl, h1, h2, _⟩
    · exact ⟨_, rfl, by rw [hr]; trivial⟩
    · rw [← h2]; simpa [Ty.reach] using V.typed q P' h1
    · rw [← h2]; simpa [Ty.reach] using W.typed q P' h1
  · intro p P t a h hv
    rcases pair_pt h with ⟨rfl, hr⟩ | ⟨q, P', rfl, h1, h2, _⟩ | ⟨q, P', rfl, h1, h2, _⟩
    · rw [hr] at hv; cases hv
    · exact V.live q P' t a h1 (h2.trans hv)
    · exact W.live q P' t a h1 (h2.trans hv)
  · intro p P z g r Q h3 h hz hg hQ hl hc
    rcases pair_pt h with ⟨rfl, hr⟩ | ⟨q, P', rfl, h1, _, h2⟩ | ⟨q, P', rfl, h1, _, h2⟩
    · simp at h3
    all_goals
      have h3 : 3 ∈ q := by simpa using h3
      obtain rfl := h2 h3
    · obtain ⟨a, b⟩ := V.rel q _ z g r Q h3 h1 hz hg hQ hl hc; exact ⟨a.left, b⟩
    · obtain ⟨a, b⟩ := W.rel q _ z g r Q h3 h1 hz hg hQ hl hc; exact ⟨a.right, b⟩
  · intro p r P Q h3 h4 h h' hl hc
    rcases pair_pt h with ⟨rfl, _⟩ | ⟨q, P', rfl, h1, _, h2⟩ | ⟨q, P', rfl, h1, _, h2⟩
    · simp at h3
    all_goals
      have h3 : 3 ∈ q := by simpa using h3
      obtain rfl := h2 h3
      rcases pair_pt h' with ⟨rfl, _⟩ | ⟨q', Q', rfl, h1', _, h2'⟩ | ⟨q', Q', rfl, h1', _, h2'⟩
      · simp at h4
      all_goals
        have h4 : 3 ∈ q' := by simpa using h4
        obtain rfl := h2' h4
    · exact along_cons.2 (V.apart q q' _ _ h3 h4 h1 h1' hl hc)
    · exact (X.rel q q' _ _ h3 h4 h1 h1' hl hc).elim
    · exact (X.rel q' q _ _ h4 h3 h1' h1 hl.symm (by rw [conflict_comm]; exact hc)).elim
    · exact along_cons.2 (W.apart q q' _ _ h3 h4 h1 h1' hl hc)
  · intro p r P Q h3 h h' hl
    rcases pair_pt h with ⟨rfl, _⟩ | ⟨q, P', rfl, h1, _, h2⟩ | ⟨q, P', rfl, h1, _, h2⟩
    · simp at h3
    all_goals
      have h3 : 3 ∈ q := by simpa using h3
      obtain rfl := h2 h3
      rcases pair_pt h' with ⟨hx, _⟩ | ⟨q', Q', hx, h1', _, h2'⟩ | ⟨q', Q', hx, h1', _, h2'⟩ <;> simp at hx
      subst hx
      obtain rfl := h2' (by simp [h3])
    · exact V.noloop q r _ _ h3 h1 h1' hl
    · exact W.noloop q r _ _ h3 h1 h1' hl
  · intro p P t a z g r Q h hv hw hz hg hQ hl
    rcases pair_pt h with ⟨rfl, hr⟩ | ⟨q, P', rfl, h1, h2, _⟩ | ⟨q, P', rfl, h1, h2, _⟩
    · rw [hr] at hv; cases hv
    · exact (V.out q P' t a z g r Q h1 (h2.trans hv) hw hz hg hQ hl).imp id (·.left)
    · exact (W.out q P' t a z g r Q h1 (h2.trans hv) hw hz hg hQ hl).imp id (·.right)
  · intro p P z g r Q t a h3 h hz hg hQ hv hw hl
    rcases pair_pt h with ⟨rfl, hr⟩ | ⟨q, P', rfl, h1, _, h2⟩ | ⟨q, P', rfl, h1, _, h2⟩
    · simp at h3
    all_goals
      have h3 : 3 ∈ q := by simpa using h3
      obtain rfl := h2 h3
    · exact V.into q _ z g r Q t a h3 h1 hz hg hQ hv hw hl
    · exact W.into q _ z g r Q t a h3 h1 hz hg hQ hv hw hl
  · intro p P r Q t a h3 h h' hv hw hl
    rcases pair_pt h with ⟨rfl, _⟩ | ⟨q, P', rfl, h1, _, h2⟩ | ⟨q, P', rfl, h1, _, h2⟩
    · simp at h3
    all_goals
      have h3 : 3 ∈ q := by simpa using h3
      obtain rfl := h2 h3
      rcases pair_pt h' with ⟨rfl, hr⟩ | ⟨q', Q', rfl, h1', h2', _⟩ | ⟨q', Q', rfl, h1', h2', _⟩
      · rw [hr] at hv; cases hv
    · exact V.self q _ q' Q' t a h3 h1 h1' (h2'.trans hv) hw hl
    · exact X.vw q q' _ Q' t a h3 h1 h1' (h2'.trans hv) hw hl
    · exact X.wv q' q Q' _ t a h3 h1' h1 (h2'.trans hv) hw hl
    · exact W.self q _ q' Q' t a h3 h1 h1' (h2'.trans hv) hw hl
  · intro n P hn h
    simp only [List.mem_append, List.mem_map] at hn
    rcases hn with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩ <;>
      rcases pair_pt h with ⟨hx, _⟩ | ⟨q, P', hx, h1, h2, _⟩ | ⟨q, P', hx, h1, h2, _⟩ <;>
      simp [emb, Step.num] at hx
    · subst hx; rw [← h2]; exact V.nils m P' hm h1
    · subst hx; rw [← h2]; exact W.nils m P' hm h1
  · intro p P h3 h
    rcases pair_pt h with ⟨rfl, _⟩ | ⟨q, P', rfl, h1, _, h2⟩ | ⟨q, P', rfl, h1, _, h2⟩
    · simp at h3
    all_goals
      have h3 : 3 ∈ q := by simpa using h3
      obtain rfl := h2 h3
    · simpa [Ty.reach] using V.home q _ h3 h1
    · simpa [Ty.reach] using W.home q _ h3 h1
  · rintro x g n h hn ⟨q, j, hb, h1⟩
    rcases List.mem_append.1 hb with hb | hb
    · exact V.nilw x g n h hn ⟨q, j, hb, h1⟩
    · exact W.nilw x g n h hn ⟨q, j, hb, h1⟩
  · intro b hb
    exact (List.mem_append.1 hb).elim (V.src b) (W.src b)

/-- What is directly inside a held value is one. -/
theorem held_part {u v e n t} (H : Held c s u e) (ht : ∀ p, e.ty.reach (n :: p) = t.reach p) (hn : n ≠ 3)
    (sub : ∀ p P, hp s v p = some P → ∃ P', hp s u (n :: p) = some P' ∧ P'.v = P.v ∧ (3 ∈ p → P' = P)) :
    Held c s v ⟨t, e.bound, false, []⟩ := by
  constructor
  · intro p P h
    obtain ⟨P', h1, h2, _⟩ := sub p P h
    rw [← h2]; have := H.typed _ P' h1; rwa [ht] at this
  · intro p P t a h hv
    obtain ⟨P', h1, h2, _⟩ := sub p P h
    exact H.live _ P' t a h1 (h2.trans hv)
  · intro p P z g r Q h3 h
    obtain ⟨P', h1, _, h2⟩ := sub p P h
    obtain rfl := h2 h3
    exact H.rel _ _ z g r Q (by simp [h3]) h1
  · intro p r P Q h3 h4 h h' hl hc
    obtain ⟨P', h1, _, h2⟩ := sub p P h
    obtain ⟨Q', h1', _, h2'⟩ := sub r Q h'
    obtain rfl := h2 h3
    obtain rfl := h2' h4
    exact along_cons.1 (H.apart _ _ _ _ (by simp [h3]) (by simp [h4]) h1 h1' hl hc)
  · intro p r P Q h3 h h'
    obtain ⟨P', h1, _, h2⟩ := sub p P h
    obtain ⟨Q', h1', _, h2'⟩ := sub _ Q h'
    obtain rfl := h2 h3
    obtain rfl := h2' (by simp [h3])
    exact H.noloop (n :: p) r _ _ (by simp [h3]) h1 h1'
  · intro p P t a z g r Q h hv
    obtain ⟨P', h1, h2, _⟩ := sub p P h
    exact H.out _ P' t a z g r Q h1 (h2.trans hv)
  · intro p P z g r Q t a h3 h
    obtain ⟨P', h1, _, h2⟩ := sub p P h
    obtain rfl := h2 h3
    exact H.into _ _ z g r Q t a (by simp [h3]) h1
  · intro p P r Q t a h3 h h' hv
    obtain ⟨P', h1, _, h2⟩ := sub p P h
    obtain ⟨Q', h1', h2', _⟩ := sub r Q h'
    obtain rfl := h2 h3
    exact H.self _ _ _ Q' t a (by simp [h3]) h1 h1' (h2'.trans hv)
  · simp
  · intro p P h3 h
    obtain ⟨P', h1, _, h2⟩ := sub p P h
    obtain rfl := h2 h3
    have := H.home _ _ (by simp [h3]) h1
    rwa [ht] at this
  · exact H.nilw
  · exact H.src

theorem in_pair0 {v w p P} (h : hp s v p = some P) :
    ∃ P', hp s (.pair v w) (0 :: p) = some P' ∧ P'.v = P.v ∧ (3 ∈ p → P' = P) := by
  simp only [hp, follow, next, root, Option.bind_some]; exact sim_eq (by rfl) (by rfl) h
theorem in_pair1 {v w p P} (h : hp s w p = some P) :
    ∃ P', hp s (.pair v w) (1 :: p) = some P' ∧ P'.v = P.v ∧ (3 ∈ p → P' = P) := by
  simp only [hp, follow, next, root, Option.bind_some]; exact sim_eq (by rfl) (by rfl) h
theorem in_some {v p P} (h : hp s v p = some P) :
    ∃ P', hp s (.some_ v) (2 :: p) = some P' ∧ P'.v = P.v ∧ (3 ∈ p → P' = P) := by
  simp only [hp, follow, next, root, Option.bind_some]; exact sim_eq (by rfl) (by rfl) h

theorem cross_pair {v w e} (H : Held c s (.pair v w) e) : Cross s v w := by
  constructor
  · intro p q P Q h3 h4 h h' hl hc
    obtain ⟨P', h1, _, h2⟩ := in_pair0 (w := w) h
    obtain ⟨Q', h1', _, h2'⟩ := in_pair1 (v := v) h'
    obtain rfl := h2 h3
    obtain rfl := h2' h4
    have := H.apart _ _ _ _ (by simp [h3]) (by simp [h4]) h1 h1' hl hc
    simp [Along, List.cons_prefix_cons] at this
  · intro p q P Q t a h3 h h' hv
    obtain ⟨P', h1, _, h2⟩ := in_pair0 (w := w) h
    obtain ⟨Q', h1', h2', _⟩ := in_pair1 (v := v) h'
    obtain rfl := h2 h3
    exact H.self _ _ _ Q' t a (by simp [h3]) h1 h1' (h2'.trans hv)
  · intro p q P Q t a h3 h h' hv
    obtain ⟨P', h1, h2, _⟩ := in_pair0 (w := w) h
    obtain ⟨Q', h1', _, h2'⟩ := in_pair1 (v := v) h'
    obtain rfl := h2' h3
    exact H.self _ _ _ P' t a (by simp [h3]) h1' h1 (h2.trans hv)

theorem hp_nil {v} : hp s v [] = some (root v) := rfl

/-! ## The statements -/

theorem int_sound (I : Inv c s) {x c'} (h : check c (.int x) = some c') : Good c' (step s (.int x)) := by
  obtain ⟨s', h1, h2⟩ := give I held_int h
  simpa only [Good, step, h1] using h2

theorem lin_sound (I : Inv c s) {x c'} (h : check c (.lin x) = some c') : Good c' (step s (.lin x)) := by
  obtain ⟨s', h1, h2⟩ := give I held_lin h
  simpa only [Good, step, h1] using h2

theorem code_sound (I : Inv c s) {x g c'} (h : check c (.code x g) = some c') : Good c' (step s (.code x g)) := by
  obtain ⟨s', h1, h2⟩ := give I held_code h
  simpa only [Good, step, h1] using h2

theorem nil_sound (I : Inv c s) {x t c'} (h : check c (.nil x t) = some c') : Good c' (step s (.nil x t)) := by
  obtain ⟨s', h1, h2⟩ := give I held_nil h
  simpa only [Good, step, h1] using h2

theorem move_sound (I : Inv c s) {x y c'} (h : check c (.move x y) = some c') : Good c' (step s (.move x y)) := by
  simp only [check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨d, e⟩, h1, h2⟩ := h
  simp only at h2
  split at h2 <;> try simp at h2
  obtain ⟨v, k1, k2, k3, _⟩ := take_ok I h1
  obtain ⟨s', m1, m2⟩ := give k2 k3 h2
  simpa only [Good, step, k1, bind, Res.bind, m1] using m2

theorem consume_sound (I : Inv c s) {x c'} (h : check c (.consume x) = some c') : Good c' (step s (.consume x)) := by
  simp only [check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨d, e⟩, h1, h2⟩ := h
  simp only at h2
  split at h2 <;> simp at h2
  subst h2
  rename_i ht
  obtain ⟨v, k1, k2, k3, _⟩ := take_ok I h1
  obtain ⟨t, a, b⟩ := k3.typed [] _ hp_nil
  simp [ht, Ty.reach] at a
  subst a
  have hv : v = .lin := by cases v <;> simp_all [Fits, root]
  simpa [Good, step, k1, bind, Res.bind, hv] using k2

theorem pair_sound (I : Inv c s) {x y z c'} (h : check c (.pair x y z) = some c') :
    Good c' (step s (.pair x y z)) := by
  simp only [check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨d, e⟩, h1, ⟨d', f⟩, h2, h3⟩ := h
  simp only at h2 h3
  split at h3 <;> try simp at h3
  rename_i hn
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true] at hn
  obtain ⟨v, k1, k2, k3, k4, k5, k6⟩ := take_ok I h1
  obtain ⟨w, m1, m2, m3, m4, m5⟩ := take_two k2 k3 k4 k5 k6 h2 hn.1.1
  obtain ⟨s', n1, n2⟩ := give m2 (held_pair m3 m4 m5) h3
  simpa only [Good, step, k1, bind, Res.bind, m1, n1] using n2

theorem unpack_sound (I : Inv c s) {x y z c'} (h : check c (.unpack x y z) = some c') :
    Good c' (step s (.unpack x y z)) := by
  simp only [check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨d, e⟩, h1, h2⟩ := h
  simp only at h2
  split at h2 <;> try simp at h2
  rename_i a b ht
  obtain ⟨_, h2⟩ := h2
  change (fresh d y _).bind _ = some c' at h2
  obtain ⟨d1, h3, h4⟩ := Option.bind_eq_some_iff.1 h2
  obtain ⟨v, k1, k2, k3, _⟩ := take_ok I h1
  obtain ⟨t, r1, r2⟩ := k3.typed [] _ hp_nil
  simp [ht, Ty.reach] at r1
  subst r1
  cases v <;> simp [Fits, root] at r2
  rename_i v w
  have V := (held_part (t := a) k3 (by intro p; simp [ht, Ty.reach]) (by simp) (fun p P h => in_pair0 h)).trim
  have W := (held_part (t := b) k3 (by intro p; simp [ht, Ty.reach]) (by simp) (fun p P h => in_pair1 h)).trim
  obtain ⟨m1, rfl⟩ := fresh_inv h3
  obtain ⟨s1, m2, m3⟩ := give k2 V h3
  have hsy : (s.gone x).store y = none := by have := k2.dom y; rw [m1] at this; simpa using this.symm
  have hs1 : s1 = (s.gone x).add y v := by simp [bind_, hsy] at m2; exact m2.symm
  subst hs1
  obtain ⟨s2, n1, n2⟩ := give m3 (held_add k2 V W (cross_pair k3) m1) h4
  simpa only [Good, step, k1, bind, Res.bind, m2, n1] using n2

theorem unwrap_sound (I : Inv c s) {x y c'} (h : check c (.unwrap x y) = some c') : Good c' (step s (.unwrap x y)) := by
  simp only [check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨d, e⟩, h1, h2⟩ := h
  simp only at h2
  split at h2 <;> try simp at h2
  rename_i a ht
  obtain ⟨_, h3⟩ := h2
  obtain ⟨v, k1, k2, k3, _⟩ := take_ok I h1
  obtain ⟨t, r1, r2⟩ := k3.typed [] _ hp_nil
  simp [ht, Ty.reach] at r1
  subst r1
  cases v <;> simp [Fits, root] at r2
  · simp [step, k1, bind, Res.bind, Good]
  · have V := held_part (t := a) k3 (by intro p; simp [ht, Ty.reach]) (by simp) (fun p P h => in_some h)
    obtain ⟨s1, m2, m3⟩ := give k2 V h3
    simpa only [Good, step, k1, bind, Res.bind, m2] using m3

end Vestra.Stores
