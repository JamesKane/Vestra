import Vestra.StoresProof
/-
Step 3, second part: values on the move. A value that has been taken out of a variable and
not yet put anywhere is `Held`. This file proves that taking out gives a `Held` value, and
that a `Held` value may be given to a new variable.
-/
namespace Vestra.Stores
open Vestra (Mode Var conflict set set_self set_ne conflict_comm conflict_w)

/-! ## Following a path from two starts -/

theorem flat {s : St} {p} : ∀ {P Q}, follow s P p = some Q → 3 ∉ p →
    Q.loc = (P.loc.1, P.loc.2 ++ p) ∧ Q.thr = P.thr ∧ Q.last = P.last ∧ Q.m = P.m := by
  induction p with
  | nil => intro P Q h _; simp [follow] at h; subst h; simp
  | cons n p ih =>
    intro P Q h h3
    simp only [follow, Option.bind_eq_some_iff] at h
    obtain ⟨R, h1, h2⟩ := h
    simp at h3
    obtain ⟨a, b, c, d⟩ := ih h2 h3.2
    match n with
    | 0 | 1 | 2 =>
      simp only [next] at h1
      split at h1 <;> simp at h1
      subst h1
      exact ⟨by rw [a]; simp, b, c, d⟩
    | 3 => exact absurd rfl h3.1
    | n + 4 => simp [next] at h1

theorem last_some {s : St} {p} : ∀ {P Q}, follow s P p = some Q → (3 ∈ p ∨ P.last.isSome) → Q.last.isSome := by
  induction p with
  | nil => intro P Q h h3; simp [follow] at h; subst h; simpa using h3
  | cons n p ih =>
    intro P Q h h3
    simp only [follow, Option.bind_eq_some_iff] at h
    obtain ⟨R, h1, h2⟩ := h
    refine ih h2 ?_
    match n with
    | 0 | 1 | 2 =>
      simp only [next] at h1
      split at h1 <;> simp at h1
      subst h1
      simpa using h3
    | 3 =>
      simp only [next] at h1
      split at h1 <;> simp at h1
      obtain ⟨w, _, rfl⟩ := h1
      simp
    | n + 4 => simp [next] at h1

theorem star_get {s : St} {p} : ∀ {P Q}, follow s P p = some Q → 3 ∈ p → s.get Q.loc = some Q.v := by
  induction p with
  | nil => intro P Q _ h; simp at h
  | cons n p ih =>
    intro P Q h h3
    simp only [follow, Option.bind_eq_some_iff] at h
    obtain ⟨R, h1, h2⟩ := h
    by_cases hp : 3 ∈ p
    · exact ih h2 hp
    · have : n = 3 := by simp [hp] at h3; exact h3.symm
      subst this
      simp only [next] at h1
      split at h1 <;> simp at h1
      obtain ⟨w, hw, rfl⟩ := h1
      exact follow_get h2 hw

/-- Two starts with the same value lead to the same places, once through a view. -/
theorem sim {s : St} {p} : ∀ {P P' Q}, P.v = P'.v → follow s P p = some Q →
    ∃ Q' g, follow s P' p = some Q' ∧ Q'.v = Q.v ∧ Q.m = Mode.min P.m g ∧ Q'.m = Mode.min P'.m g ∧
      (3 ∈ p → Q'.loc = Q.loc ∧ Q'.thr = Q.thr ∧ Q'.last = Q.last) := by
  induction p with
  | nil =>
    intro P P' Q hv h
    simp [follow] at h
    subst h
    exact ⟨P', .w, rfl, hv.symm, (min_w _).symm, (min_w _).symm, by simp⟩
  | cons n p ih =>
    intro P P' Q hv h
    simp only [follow, Option.bind_eq_some_iff] at h
    obtain ⟨R, h1, h2⟩ := h
    match n with
    | 0 =>
      simp only [next] at h1
      split at h1 <;> simp at h1
      rename_i hv'
      subst h1
      obtain ⟨Q', g, a, b, c, d, e⟩ := ih (P' := { P' with loc := (P'.loc.1, P'.loc.2 ++ [0]), v := _ }) (by rfl) h2
      exact ⟨Q', g, by simp only [follow, next, ← hv, hv']; exact a, b, c, d, by simpa using e⟩
    | 1 =>
      simp only [next] at h1
      split at h1 <;> simp at h1
      rename_i hv'
      subst h1
      obtain ⟨Q', g, a, b, c, d, e⟩ := ih (P' := { P' with loc := (P'.loc.1, P'.loc.2 ++ [1]), v := _ }) (by rfl) h2
      exact ⟨Q', g, by simp only [follow, next, ← hv, hv']; exact a, b, c, d, by simpa using e⟩
    | 2 =>
      simp only [next] at h1
      split at h1 <;> simp at h1
      rename_i hv'
      subst h1
      obtain ⟨Q', g, a, b, c, d, e⟩ := ih (P' := { P' with loc := (P'.loc.1, P'.loc.2 ++ [2]), v := _ }) (by rfl) h2
      exact ⟨Q', g, by simp only [follow, next, ← hv, hv']; exact a, b, c, d, by simpa using e⟩
    | 3 =>
      simp only [next] at h1
      split at h1 <;> simp at h1
      rename_i t a hv'
      obtain ⟨w, hw, rfl⟩ := h1
      obtain ⟨Q', g, q1, q2, q3, q4, _⟩ := ih (P' := ⟨t.loc, a, some t.id, Mode.min P'.m t.mode, w⟩) (by rfl) h2
      refine ⟨Q', Mode.min t.mode g, by simp only [follow, next, ← hv, hv', hw]; exact q1, q2,
        by rw [q3, min_assoc], by rw [q4, min_assoc], fun _ => ?_⟩
      by_cases h3 : 3 ∈ p
      · obtain ⟨Q2, _, r1, _, _, _, r⟩ := ih (P' := ⟨t.loc, a, some t.id, Mode.min P'.m t.mode, w⟩) (by rfl) h2
        rw [q1] at r1; cases r1; exact r h3
      · obtain ⟨a1, a2, a3, _⟩ := flat h2 h3
        obtain ⟨b1, b2, b3, _⟩ := flat q1 h3
        exact ⟨by rw [a1, b1], by rw [a2, b2], by rw [a3, b3]⟩
    | n + 4 => simp [next] at h1

theorem sim_eq {s : St} {p P P' Q} (hv : P.v = P'.v) (hm : P.m = P'.m) (h : follow s P p = some Q) :
    ∃ Q', follow s P' p = some Q' ∧ Q'.v = Q.v ∧ (3 ∈ p → Q' = Q) := by
  obtain ⟨Q', g, a, b, c, d, e⟩ := sim (P' := P') hv h
  refine ⟨Q', a, b, fun h3 => ?_⟩
  obtain ⟨e1, e2, e3⟩ := e h3
  rw [← hm, ← c] at d
  cases Q; cases Q'; simp_all

/-! ## Storage that grows or shrinks -/

theorem follow_mono {s s' : St} (le : ∀ l w, s.get l = some w → s'.get l = some w) {p} :
    ∀ {P Q}, follow s P p = some Q → follow s' P p = some Q := by
  induction p with
  | nil => intro P Q h; exact h
  | cons n p ih =>
    intro P Q h
    simp only [follow, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨R, h1, h2⟩ := h
    refine ⟨R, ?_, ih h2⟩
    match n with
    | 0 | 1 | 2 => exact h1
    | 3 =>
      simp only [next] at h1 ⊢
      split at h1 <;> simp at h1
      obtain ⟨w, hw, rfl⟩ := h1
      simp [le _ _ hw]
    | n + 4 => simp [next] at h1

/-- Nothing new is reached when every view on the way already led somewhere. -/
theorem follow_back {s s' : St} (le : ∀ l w, s.get l = some w → s'.get l = some w) {p} :
    ∀ {P Q}, (∀ q R t a, q ++ [3] <+: p → follow s P q = some R → R.v = .view t a → (s.get t.loc).isSome) →
      follow s' P p = some Q → follow s P p = some Q := by
  induction p with
  | nil => intro P Q _ h; exact h
  | cons n p ih =>
    intro P Q hs h
    simp only [follow, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨R, h1, h2⟩ := h
    have hn : next s P n = some R := by
      match n with
      | 0 | 1 | 2 => exact h1
      | 3 =>
        simp only [next] at h1 ⊢
        split at h1 <;> simp at h1
        rename_i t a hv
        obtain ⟨w, hw, rfl⟩ := h1
        obtain ⟨w', hw'⟩ := Option.isSome_iff_exists.1 (hs [] P t a (by simp) rfl hv)
        have := le _ _ hw'
        rw [hw] at this; cases this
        simp [hw']
      | n + 4 => simp [next] at h1
    refine ⟨R, hn, ih (fun q R' t a hq hR hv => hs (n :: q) R' t a (by simpa using hq) ?_ hv) h2⟩
    simp [follow, hn, hR]

/-! ## Held values -/

def root (v : Val) : Pt := ⟨(0, []), [], none, .w, v⟩
def hp (s : St) (v : Val) (p : List Nat) : Option Pt := follow s (root v) p

theorem hp_of_pt {s : St} {x v p Q} (hx : s.store x = some v) (h : pt s x p = some Q) :
    ∃ Q', hp s v p = some Q' ∧ Q'.v = Q.v ∧ (3 ∈ p → Q' = Q) := by
  simp only [pt, hx, Option.bind_some] at h
  exact sim_eq (P' := root v) (by rfl) (by rfl) h

theorem pt_of_hp {s : St} {x v p Q} (hx : s.store x = some v) (h : hp s v p = some Q) :
    ∃ Q', pt s x p = some Q' ∧ Q'.v = Q.v ∧ (3 ∈ p → Q' = Q) := by
  simp only [pt, hx, Option.bind_some]
  exact sim_eq (P := root v) (by rfl) (by rfl) h

theorem pt_flat {s : St} {x p Q} (h : pt s x p = some Q) (h3 : 3 ∉ p) :
    Q.loc = (x, p) ∧ Q.thr = [] ∧ Q.last = none ∧ Q.m = .w := by
  simp only [pt, Option.bind_eq_some_iff] at h
  obtain ⟨v, _, h⟩ := h
  simpa using flat h h3

theorem pt_last {s : St} {x p Q} (h : pt s x p = some Q) (h3 : 3 ∈ p) : ∃ i, Q.last = some i := by
  simp only [pt, Option.bind_eq_some_iff] at h
  obtain ⟨v, _, h⟩ := h
  exact Option.isSome_iff_exists.1 (last_some h (.inl h3))

/-- A value outside every variable, described by `f`: what the invariant would say of a
variable that held it. -/
structure Held (c : Env) (s : St) (v : Val) (f : Ent) : Prop where
  typed : ∀ p P, hp s v p = some P → ∃ t, f.ty.reach p = some t ∧ Fits t P.v
  live : ∀ p P t a, hp s v p = some P → P.v = .view t a → t ∈ s.live ∧ t.id ∈ a ∧ (s.get t.loc).isSome
  rel : ∀ p P z e r Q, 3 ∈ p → hp s v p = some P → c z = some e → Seen e r → pt s z r = some Q →
    Near P.loc Q.loc → conflict P.m Q.m = true → Made s f P z r Q
  apart : ∀ p q P Q, 3 ∈ p → 3 ∈ q → hp s v p = some P → hp s v q = some Q → Near P.loc Q.loc →
    conflict P.m Q.m = true → Along p q
  noloop : ∀ p q P Q, 3 ∈ p → hp s v p = some P → hp s v (p ++ q) = some Q → Near P.loc Q.loc → 3 ∉ q
  /-- Another reads what a view in the value may write. -/
  out : ∀ p P t a z e r Q, hp s v p = some P → P.v = .view t a → t.mode = .w → c z = some e → Seen e r →
    pt s z r = some Q → Near Q.loc t.loc → t.id ∈ Q.thr ∨ Names f z r .w (t.loc.2 <+: Q.loc.2)
  /-- The value reads what a view of another may write. -/
  into : ∀ p P z e r Q t a, 3 ∈ p → hp s v p = some P → c z = some e → e.spoiled = false →
    pt s z r = some Q → Q.v = .view t a → t.mode = .w → Near P.loc t.loc → t.id ∈ P.thr
  self : ∀ p P q Q t a, 3 ∈ p → hp s v p = some P → hp s v q = some Q → Q.v = .view t a → t.mode = .w →
    Near P.loc t.loc → t.id ∈ P.thr
  nils : ∀ n P, n ∈ f.nils → hp s v (emb n) = some P → P.v = .nil
  home : ∀ p P, 3 ∈ p → hp s v p = some P → ∃ h, c P.loc.1 = some h ∧ h.ty.reach P.loc.2 = f.ty.reach p
  nilw : ∀ x e n, c x = some e → n ∈ e.nils → ¬ Names f x (emb n) .w False
  src : ∀ b, b ∈ f.bound → (c b.1.1).isSome

def St.drop (s : St) (y : Var) : St := { s with store := set s.store y none }
def St.add (s : St) (x : Var) (v : Val) : St := { s with store := set s.store x (some v) }

theorem drop_le {s : St} {y l w} (h : (s.drop y).get l = some w) : s.get l = some w := by
  by_cases hl : l.1 = y <;> simp_all [St.get, St.drop, set]

theorem drop_get {s : St} {y l} (h : l.1 ≠ y) : (s.drop y).get l = s.get l := by
  simp [St.get, St.drop, set, h]

theorem drop_pt {s : St} {y x p Q} (h : pt (s.drop y) x p = some Q) : x ≠ y ∧ pt s x p = some Q := by
  simp only [pt, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨v, h1, h2⟩ := h
  have hx : x ≠ y := by intro h; subst h; simp [St.drop] at h1
  refine ⟨hx, v, ?_, follow_mono (fun _ _ => drop_le) h2⟩
  simpa [St.drop, set, hx] using h1

theorem Names.weak {e x p k up} (h : Names e x p k up) : Names e x (emb []) k False := by
  obtain ⟨q, j, h1, _, h3, _⟩ := h
  exact ⟨q, j, h1, .inr (by simp [emb]), h3, False.elim⟩

/-- No variable that may still be used holds a view of `y`. -/
def Quiet (c : Env) (y : Var) : Prop :=
  ∀ z f, z ≠ y → c z = some f → f.spoiled = false → hit f y [] .w = false

variable {c : Env} {s : St}

theorem Quiet.no {y z f p k up} (q : Quiet c y) (h : z ≠ y) (hz : c z = some f) (hs : f.spoiled = false)
    (hn : Names f y p k up) : False := by
  have := not_hit (q z f h hz hs) hn.weak
  rw [conflict_w] at this; cases this

theorem away1 {y e z f r Q} (I : Inv c s) (q : f.spoiled = false → hit f y [] .w = false) (hy : c y = some e) (h : z ≠ y)
    (hz : c z = some f) (hs : Seen f r) (hQ : pt s z r = some Q) : Q.loc.1 ≠ y := by
  intro hl
  have h3 : 3 ∈ r := Classical.byContradiction fun h3 => by rw [(pt_flat hQ h3).1] at hl; exact h hl
  have hs := hs.resolve_right (fun h => h h3)
  have hd := I.dom y
  rw [hy] at hd
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hd.symm
  have hP : pt s y [] = some ⟨(y, []), [], none, .w, v⟩ := by simp [pt, hv, follow]
  rcases I.rel y z e f [] r _ Q (Ne.symm h) hy hz (.inr (by simp)) (.inl hs) hP hQ ⟨hl.symm, .inl (by simp)⟩
    (conflict_w _) with ⟨h1, _⟩ | ⟨_, h2⟩
  · have := not_hit (q hs) h1.weak
    rw [conflict_w] at this; cases this
  · obtain ⟨i, hi⟩ := pt_last hQ h3
    simpa using h2.1 i hi

/-- Then none of them reaches its storage. -/
theorem Quiet.away {y e z f r Q} (I : Inv c s) (q : Quiet c y) (hy : c y = some e) (h : z ≠ y)
    (hz : c z = some f) (hs : Seen f r) (hQ : pt s z r = some Q) : Q.loc.1 ≠ y :=
  away1 I (q z f h hz) hy h hz hs hQ

theorem target {x p P t a w} (h : pt s x p = some P) (hv : P.v = .view t a) (hw : s.get t.loc = some w) :
    pt s x (p ++ [3]) = some ⟨t.loc, a, some t.id, Mode.min P.m t.mode, w⟩ := by
  rw [pt_append, h]; simp [follow, next, hv, hw]

theorem pt_mono {s s' : St} (le : ∀ l w, s.get l = some w → s'.get l = some w) {x p P}
    (h : pt s x p = some P) : pt s' x p = some P := by
  simp only [pt, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨v, h1, h2⟩ := h
  refine ⟨v, ?_, follow_mono le h2⟩
  have := le (x, []) v (by simp [St.get, h1, Val.get])
  simp only [St.get, Option.bind_eq_some_iff] at this
  obtain ⟨u, a, b⟩ := this
  simp [Val.get] at b
  rw [a, b]

theorem At.mono {s s' : St} (le : ∀ l w, s.get l = some w → s'.get l = some w) {x p l}
    (h : At s x p l) : At s' x p l := by
  obtain ⟨p', P', h1, h2, h3⟩ := h; exact ⟨p', P', h1, pt_mono le h2, h3⟩

theorem At.back {s s' : St} (le : ∀ l w, s'.get l = some w → s.get l = some w) {x p l P}
    (hp : pt s' x p = some P) (h : At s x p l) : At s' x p l := by
  obtain ⟨p', P', ⟨r, rfl⟩, h2, h3⟩ := h
  rw [pt_append, Option.bind_eq_some_iff] at hp
  obtain ⟨R, k1, _⟩ := hp
  have := pt_mono le k1
  rw [h2] at this; cases this
  exact ⟨p', P', ⟨r, rfl⟩, k1, h3⟩

theorem no_src {f : Ent} {y} (h : hit f y [] .w = false) {b} (hb : b ∈ f.bound) : b.1.1 ≠ y := by
  intro hy
  simp only [hit, List.any_eq_false] at h
  have := h b hb
  simp [hy, overlap, conflict_w] at this

/-- Taking a variable away that nobody views, spoiled or not. -/
theorem drop_inv {y e} (I : Inv c s) (q : Quiet c y) (hy : c y = some e) :
    Inv (set c y none) (s.drop y) := by
  have old : ∀ {z f}, set c y none z = some f → z ≠ y ∧ c z = some f := by
    intro z f h
    by_cases hz : z = y
    · subst hz; simp at h
    · exact ⟨hz, by simpa [set, hz] using h⟩
  have some_ : ∀ {t : Tag}, (s.get t.loc).isSome → t.loc.1 ≠ y → ((s.drop y).get t.loc).isSome :=
    fun h1 h2 => by rw [drop_get h2]; exact h1
  constructor
  · intro x
    by_cases hx : x = y
    · subst hx; simp [St.drop]
    · simpa [set, hx, St.drop] using I.dom x
  · intro x f p P h h1 h2
    exact I.typed x f p P (old h).2 h1 (drop_pt h2).2
  · intro x f p P t a h h1 h2 h3
    obtain ⟨a1, a2, a3⟩ := I.live x f p P t a (old h).2 h1 (drop_pt h2).2 h3
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 a3
    exact ⟨a1, a2, some_ a3 (q.away I hy (old h).1 (old h).2 (.inl h1) (target (drop_pt h2).2 h3 hw))⟩
  · intro x z f g p r P Q ne h1 h2 s1 s2 p1 p2 hl hc
    exact (I.rel x z f g p r P Q ne (old h1).2 (old h2).2 s1 s2 (drop_pt p1).2 (drop_pt p2).2 hl hc).imp
      (fun ⟨a, b, d⟩ => ⟨a, b, fun h => ⟨(d h).1.back (fun _ _ => drop_le) p1, (d h).2⟩⟩)
      (fun ⟨a, b, d⟩ => ⟨a, b, fun h => ⟨(d h).1.back (fun _ _ => drop_le) p2, (d h).2⟩⟩)
  · intro x f p r P Q h h1 p1 p2
    exact I.apart x f p r P Q (old h).2 h1 (drop_pt p1).2 (drop_pt p2).2
  · intro x f p r P Q h h1 p1 p2
    exact I.noloop x f p r P Q (old h).2 h1 (drop_pt p1).2 (drop_pt p2).2
  · intro x z f g p r P Q t a h1 h2 s1 s2 p1 p2
    exact I.reads x z f g p r P Q t a (old h1).2 (old h2).2 s1 s2 (drop_pt p1).2 (drop_pt p2).2
  · intro x f n P h h1 h2 h3
    exact I.nils x f n P (old h).2 h1 h2 (drop_pt h3).2
  · intro x f p P h h1 h2
    obtain ⟨g, a, b⟩ := I.home x f p P (old h).2 h1 (drop_pt h2).2
    exact ⟨g, by rw [set_ne _ _ (q.away I hy (old h).1 (old h).2 h1 (drop_pt h2).2)]; exact a, b⟩
  · intro x z f g n ne h1 h2 hs' hn
    exact I.nilw x z f g n ne (old h1).2 (old h2).2 hs' hn
  · intro x f b h h1 hb
    obtain ⟨a1, a2⟩ := I.src x f b (old h).2 h1 hb
    exact ⟨a1, by rw [set_ne _ _ (no_src (q x f (old h).1 (old h).2 h1) hb)]; exact a2⟩

/-- **Taking a value out** of a variable that nobody views. -/
theorem take_pure {y e v} (I : Inv c s) (q : Quiet c y) (hy : c y = some e) (hs : e.spoiled = false)
    (hv : s.store y = some v) :
    Inv (set c y none) (s.drop y) ∧ Held (set c y none) (s.drop y) v e := by
  have old : ∀ {z f}, set c y none z = some f → z ≠ y ∧ c z = some f := by
    intro z f h
    by_cases hz : z = y
    · subst hz; simp at h
    · exact ⟨hz, by simpa [set, hz] using h⟩
  have hP0 : pt s y [] = some ⟨(y, []), [], none, .w, v⟩ := by simp [pt, hv, follow]
  have own : ∀ {p P}, 3 ∈ p → pt s y p = some P → P.loc.1 ≠ y := fun h3 hP hl =>
    I.noloop y e [] _ _ _ hy hs hP0 (by simpa using hP) ⟨hl.symm, .inl (by simp)⟩ h3
  have up : ∀ {p P}, hp (s.drop y) v p = some P → ∃ P', pt s y p = some P' ∧ P'.v = P.v ∧ (3 ∈ p → P' = P) :=
    fun h => pt_of_hp hv (follow_mono (fun _ _ => drop_le) h)
  have some_ : ∀ {t : Tag}, (s.get t.loc).isSome → t.loc.1 ≠ y → ((s.drop y).get t.loc).isSome :=
    fun h1 h2 => by rw [drop_get h2]; exact h1
  refine ⟨drop_inv I q hy, ?_⟩
  constructor
  · intro p P h
    obtain ⟨P', h1, h2, _⟩ := up h
    rw [← h2]; exact I.typed y e p P' hy (.inl hs) h1
  · intro p P t a h hv'
    obtain ⟨P', h1, h2, _⟩ := up h
    rw [← h2] at hv'
    obtain ⟨a1, a2, a3⟩ := I.live y e p P' t a hy hs h1 hv'
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 a3
    exact ⟨a1, a2, some_ a3 (own (by simp) (target h1 hv' hw))⟩
  · intro p P z f r Q h3 h hz hf hQ hl hc
    obtain ⟨P', h1, _, h2⟩ := up h
    obtain rfl := h2 h3
    rcases I.rel y z e f p r P' Q (Ne.symm (old hz).1) hy (old hz).2 (.inl hs) hf h1 (drop_pt hQ).2 hl hc with
      ⟨b1, b2, _⟩ | ⟨a, b, d⟩
    · exfalso
      rcases hf with hf | hf
      · exact q.no (old hz).1 (old hz).2 hf b1
      · obtain ⟨i, hi⟩ := pt_last h1 h3
        have := b2 i hi
        rw [(pt_flat (drop_pt hQ).2 hf).2.1] at this
        simp at this
    · exact ⟨a, b, fun h => ⟨(d h).1.back (fun _ _ => drop_le) hQ, (d h).2⟩⟩
  · intro p r P Q h3 h3' h h' hl hc
    obtain ⟨P', h1, _, h2⟩ := up h
    obtain ⟨Q', h1', _, h2'⟩ := up h'
    obtain rfl := h2 h3
    obtain rfl := h2' h3'
    exact I.apart y e p r _ _ hy hs h1 h1' hl hc
  · intro p r P Q h3 h h' hl
    obtain ⟨P', h1, _, h2⟩ := up h
    obtain ⟨Q', h1', _, h2'⟩ := up h'
    obtain rfl := h2 h3
    obtain rfl := h2' (by simp [h3])
    exact I.noloop y e p r _ _ hy hs h1 h1' hl
  · intro p P t a z f r Q h hv' hw hz hf hQ hl
    obtain ⟨P', h1, h2, _⟩ := up h
    rw [← h2] at hv'
    exact (I.reads z y f e r p Q P' t a (old hz).2 hy hf hs (drop_pt hQ).2 h1 hv' hw hl).imp id (·.2)
  · intro p P z f r Q t a h3 h hz hf hQ hv' hw hl
    obtain ⟨P', h1, _, h2⟩ := up h
    obtain rfl := h2 h3
    rcases I.reads y z e f p r _ Q t a hy (old hz).2 (.inl hs) hf h1 (drop_pt hQ).2 hv' hw hl with b | ⟨_, b⟩
    · exact b
    · exact (q.no (old hz).1 (old hz).2 hf b).elim
  · intro p P r Q t a h3 h h' hv' hw hl
    obtain ⟨P', h1, _, h2⟩ := up h
    obtain ⟨Q', h1', h2', _⟩ := up h'
    obtain rfl := h2 h3
    rw [← h2'] at hv'
    rcases I.reads y y e e p r _ Q' t a hy hy (.inl hs) hs h1 h1' hv' hw hl with b | ⟨b, _⟩
    · exact b
    · exact absurd rfl b
  · intro n P h h'
    obtain ⟨P', h1, h2, _⟩ := up h'
    rw [← h2]; exact I.nils y e n P' hy h (.inl hs) h1
  · intro p P h3 h
    obtain ⟨P', h1, _, h2⟩ := up h
    obtain rfl := h2 h3
    obtain ⟨g, a, b⟩ := I.home y e p _ hy (.inl hs) h1
    exact ⟨g, by rw [set_ne _ _ (own h3 h1)]; exact a, b⟩
  · intro x f n h hn
    exact I.nilw x y f e n (old h).1 (old h).2 hy hs hn
  · intro b hb
    obtain ⟨a1, a2⟩ := I.src y e b hy hs hb
    rw [set_ne _ _ a1]; exact a2

/-- **Giving a held value to a new variable.** -/
theorem inv_new {x v f} (I : Inv c s) (H : Held c s v f) (hx : c x = none) :
    Inv (set c x (some f)) (s.add x v) := by
  have hsx : s.store x = none := by have := I.dom x; rw [hx] at this; simpa using this.symm
  have none_ : ∀ {l : Loc} {w}, s.get l = some w → l.1 ≠ x := by
    intro l w h hl; simp [St.get, hl, hsx] at h
  have le : ∀ l w, s.get l = some w → (s.add x v).get l = some w := by
    intro l w h; simpa [St.get, St.add, set, none_ h] using h
  have old : ∀ {z e}, z ≠ x → set c x (some f) z = some e → c z = some e := by
    intro z e h; simp [set, h]
  -- what a point of the new variable was before
  have new : ∀ {p P}, pt (s.add x v) x p = some P → ∃ P', hp s v p = some P' ∧ P'.v = P.v ∧ (3 ∈ p → P' = P) := by
    intro p P h
    obtain ⟨P', h1, h2, h3⟩ := hp_of_pt (v := v) (by simp [St.add]) h
    exact ⟨P', follow_back le (fun q R t a _ hR hv => (H.live q R t a hR hv).2.2) h1, h2, h3⟩
  have same : ∀ {z e p P}, z ≠ x → c z = some e → Seen e p → pt (s.add x v) z p = some P → pt s z p = some P := by
    intro z e p P hz he hs h
    have hst : (s.add x v).store z = s.store z := by simp [St.add, set, hz]
    simp only [pt, hst, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨u, h1, h2⟩ := h
    refine ⟨u, h1, follow_back le (fun q R t a hq hR hv => ?_) h2⟩
    have h3 : 3 ∈ p := by obtain ⟨w, rfl⟩ := hq; simp
    exact (I.live z e q R t a he (hs.resolve_right (fun h => h h3)) (by simp [pt, h1, hR]) hv).2.2
  have awayN : ∀ {p P}, 3 ∈ p → hp s v p = some P → P.loc.1 ≠ x := fun h3 h => none_ (star_get h h3)
  have awayO : ∀ {z p P}, pt s z p = some P → P.loc.1 ≠ x := fun h => none_ (pt_get h)
  have nf : ∀ {e}, set c x (some f) x = some e → e = f := by intro e h; simpa using h.symm
  constructor
  · intro z
    by_cases hz : z = x
    · subst hz; simp [St.add]
    · simpa [set, hz, St.add] using I.dom z
  · intro z e p P h hs hp
    by_cases hz : z = x
    · subst hz; cases nf h
      obtain ⟨P', h1, h2, _⟩ := new hp
      rw [← h2]; exact H.typed p P' h1
    · exact I.typed z e p P (old hz h) hs (same hz (old hz h) hs hp)
  · intro z e p P t a h hs hp hv
    have fin : ∀ {t : Tag}, (s.get t.loc).isSome → ((s.add x v).get t.loc).isSome := by
      intro t h; obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 h; simp [le _ _ hw]
    by_cases hz : z = x
    · subst hz; cases nf h
      obtain ⟨P', h1, h2, _⟩ := new hp
      obtain ⟨a1, a2, a3⟩ := H.live p P' t a h1 (h2.trans hv)
      exact ⟨a1, a2, fin a3⟩
    · obtain ⟨a1, a2, a3⟩ := I.live z e p P t a (old hz h) hs (same hz (old hz h) (.inl hs) hp) hv
      exact ⟨a1, a2, fin a3⟩
  · have one : ∀ z e p r P Q, z ≠ x → c z = some e → Seen e r → pt (s.add x v) x p = some P →
        pt (s.add x v) z r = some Q → Near P.loc Q.loc → conflict P.m Q.m = true → Made (s.add x v) f P z r Q := by
      intro z e p r P Q hz he hs hP hQ hl hc
      have hQ := same hz he hs hQ
      by_cases h3 : 3 ∈ p
      · obtain ⟨P', h1, _, h2⟩ := new hP
        obtain rfl := h2 h3
        obtain ⟨a, b, d⟩ := H.rel p _ z e r Q h3 h1 he hs hQ hl hc
        exact ⟨a, b, fun h => ⟨(d h).1.mono le, (d h).2⟩⟩
      · exact absurd (hl.1.symm.trans (by rw [(pt_flat hP h3).1])) (awayO hQ)
    intro z u e g p r P Q ne h1 h2 s1 s2 p1 p2 hl hc
    by_cases hz : z = x
    · subst hz; cases nf h1
      exact .inr (one u g p r P Q (Ne.symm ne) (old (Ne.symm ne) h2) s2 p1 p2 hl hc)
    · by_cases hu : u = x
      · subst hu; cases nf h2
        exact .inl (one z e r p Q P hz (old hz h1) s1 p2 p1 hl.symm (by rw [conflict_comm]; exact hc))
      · exact (I.rel z u e g p r P Q ne (old hz h1) (old hu h2) s1 s2 (same hz (old hz h1) s1 p1)
          (same hu (old hu h2) s2 p2) hl hc).imp (fun ⟨a, b, d⟩ => ⟨a, b, fun h => ⟨(d h).1.mono le, (d h).2⟩⟩)
          (fun ⟨a, b, d⟩ => ⟨a, b, fun h => ⟨(d h).1.mono le, (d h).2⟩⟩)
  · intro z e p r P Q h hs p1 p2 hl hc
    by_cases hz : z = x
    · subst hz; cases nf h
      obtain ⟨P', a1, _, a2⟩ := new p1
      obtain ⟨Q', b1, _, b2⟩ := new p2
      by_cases h3 : 3 ∈ p <;> by_cases h4 : 3 ∈ r
      · obtain rfl := a2 h3
        obtain rfl := b2 h4
        exact H.apart p r _ _ h3 h4 a1 b1 hl hc
      · obtain rfl := a2 h3
        exact absurd (hl.1.trans (by rw [(pt_flat p2 h4).1])) (awayN h3 a1)
      · obtain rfl := b2 h4
        exact absurd (hl.1.symm.trans (by rw [(pt_flat p1 h3).1])) (awayN h4 b1)
      · have := hl.2
        rwa [(pt_flat p1 h3).1, (pt_flat p2 h4).1] at this
    · exact I.apart z e p r P Q (old hz h) hs (same hz (old hz h) (.inl hs) p1) (same hz (old hz h) (.inl hs) p2) hl hc
  · intro z e p r P Q h hs p1 p2 hl
    by_cases hz : z = x
    · subst hz; cases nf h
      obtain ⟨P', a1, _, a2⟩ := new p1
      obtain ⟨Q', b1, _, b2⟩ := new p2
      by_cases h3 : 3 ∈ p
      · obtain rfl := a2 h3
        obtain rfl := b2 (by simp [h3])
        exact H.noloop p r _ _ h3 a1 b1 hl
      · intro h4
        obtain rfl := b2 (by simp [h4])
        exact absurd (hl.1.symm.trans (by rw [(pt_flat p1 h3).1])) (awayN (by simp [h4]) b1)
    · exact I.noloop z e p r P Q (old hz h) hs (same hz (old hz h) (.inl hs) p1) (same hz (old hz h) (.inl hs) p2) hl
  · intro z u e g p r P Q t a h1 h2 s1 s2 p1 p2 hv hw hl
    by_cases hz : z = x
    · subst hz; cases nf h1
      obtain ⟨P', a1, _, a2⟩ := new p1
      by_cases hu : u = z
      · subst hu; cases nf h2
        obtain ⟨Q', b1, b2, _⟩ := new p2
        rw [← b2] at hv
        by_cases h3 : 3 ∈ p
        · obtain rfl := a2 h3
          exact .inl (H.self p _ r Q' t a h3 a1 b1 hv hw hl)
        · obtain ⟨w, hw'⟩ := Option.isSome_iff_exists.1 (H.live r Q' t a b1 hv).2.2
          exact absurd (hl.1.symm.trans (by rw [(pt_flat p1 h3).1])) (none_ hw')
      · have p2 := same hu (old hu h2) (.inl s2) p2
        by_cases h3 : 3 ∈ p
        · obtain rfl := a2 h3
          exact .inl (H.into p _ u g r Q t a h3 a1 (old hu h2) s2 p2 hv hw hl)
        · obtain ⟨w, hw'⟩ := Option.isSome_iff_exists.1 (I.live u g r Q t a (old hu h2) s2 p2 hv).2.2
          exact absurd (hl.1.symm.trans (by rw [(pt_flat p1 h3).1])) (none_ hw')
    · have p1' := same hz (old hz h1) s1 p1
      by_cases hu : u = x
      · subst hu; cases nf h2
        obtain ⟨Q', b1, b2, _⟩ := new p2
        rw [← b2] at hv
        exact (H.out r Q' t a z e p P b1 hv hw (old hz h1) s1 p1' hl).imp id (⟨hz, ·⟩)
      · exact I.reads z u e g p r P Q t a (old hz h1) (old hu h2) s1 s2 p1' (same hu (old hu h2) (.inl s2) p2) hv hw hl
  · intro z e n P h hn hs hp
    by_cases hz : z = x
    · subst hz; cases nf h
      obtain ⟨P', h1, h2, _⟩ := new hp
      rw [← h2]; exact H.nils n P' hn h1
    · exact I.nils z e n P (old hz h) hn hs (same hz (old hz h) hs hp)
  · intro z e p P h hs hp
    by_cases hz : z = x
    · subst hz; cases nf h
      obtain ⟨P', h1, _, h2⟩ := new hp
      by_cases h3 : 3 ∈ p
      · obtain rfl := h2 h3
        obtain ⟨g, a, b⟩ := H.home p _ h3 h1
        exact ⟨g, by rw [set_ne _ _ (awayN h3 h1)]; exact a, b⟩
      · rw [(pt_flat hp h3).1]; exact ⟨_, h, rfl⟩
    · have hp := same hz (old hz h) hs hp
      obtain ⟨g, a, b⟩ := I.home z e p P (old hz h) hs hp
      exact ⟨g, by rw [set_ne _ _ (awayO hp)]; exact a, b⟩
  · intro z u e g n ne h1 h2 hs hn hN
    by_cases hu : u = x
    · subst hu; cases nf h2
      exact H.nilw z e n (old ne h1) hn hN
    · by_cases hz : z = x
      · subst hz
        obtain ⟨q, j, hb, _⟩ := hN
        have := (I.src u g _ (old hu h2) hs hb).2
        simp [hx] at this
      · exact I.nilw z u e g n ne (old hz h1) (old hu h2) hs hn hN
  · intro z e b h hs hb
    have keep : (c b.1.1).isSome → b.1.1 ≠ x ∧ (set c x (some f) b.1.1).isSome := by
      intro h
      have : b.1.1 ≠ x := by intro h'; rw [h', hx] at h; cases h
      exact ⟨this, by rw [set_ne _ _ this]; exact h⟩
    by_cases hz : z = x
    · subst hz; cases nf h
      exact keep (H.src b hb)
    · obtain ⟨a1, a2⟩ := I.src z e b (old hz h) hs hb
      exact ⟨a1, (keep a2).2⟩

end Vestra.Stores
