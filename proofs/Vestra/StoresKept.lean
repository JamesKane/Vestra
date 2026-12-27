import Vestra.StoresFine
import Vestra.Joined
/-
For step 10: what a slot holds, as opposed to the slot. If all that is held may only be read, it is
enough to hold its sources for reading (`held_down`), and who holds more than it needs, or less
strongly, is still right (`rebound`).
-/
namespace Vestra.Stores
open Vestra (Mode conflict conflict_comm conflict_w)
open Fine (own_pt follow_inline get_inline)
variable {c : Env} {s : St}

theorem calm_reach {p : List Nat} : ∀ {t u : Ty}, t.calm = true → t.reach p = some u → u.calm = true := by
  induction p with
  | nil => intro t u h1 h2; cases t <;> simp [Ty.reach] at h2 <;> subst h2 <;> exact h1
  | cons n p ih =>
    intro t u h1 h2
    match t, n with
    | .pair a b, 0 => simp [Ty.calm] at h1; simp [Ty.reach] at h2; exact ih h1.1 h2
    | .pair a b, 1 => simp [Ty.calm] at h1; simp [Ty.reach] at h2; exact ih h1.2 h2
    | .opt a, 2 => simp [Ty.calm] at h1; simp [Ty.reach] at h2; exact ih h1 h2
    | .view m a, 3 => simp [Ty.calm] at h1; simp [Ty.reach] at h2; exact ih h1.2 h2
    | .pair .., n + 2 | .opt _, 0 | .opt _, 1 | .opt _, n + 3 => simp [Ty.reach] at h2
    | .int, _ | .lin, _ | .code _, _ | .obj .., _ => simp [Ty.reach] at h2
    | .view .., 0 | .view .., 1 | .view .., 2 | .view .., n + 4 => simp [Ty.reach] at h2

/-- A calm value holds no view that may write, at any depth. -/
theorem calm_view {t u : Ty} {p v k a} (h : t.calm = true) (hr : t.reach p = some u) (hf : Fits u v)
    (hv : v = .view k a) : k.mode = .r := by
  have := calm_reach h hr
  subst hv
  cases u <;> simp [Fits] at hf
  simp [Ty.calm] at this
  rw [← hf]; exact this.1

theorem still_spans {p : List Nat} : ∀ {u t : Ty}, u.reach p = some t → 3 ∉ p → t.still = true → t.views = true → u.spans = true := by
  have base : ∀ t : Ty, t.copyable = true → t.views = true → t.spans = true := by
    intro t
    induction t with
    | int | lin | code | obj => intro h1 h2; simp_all [Ty.views, Ty.copyable]
    | view m t _ => intro h _; exact h
    | pair a b ia ib =>
      intro h1 h2
      simp only [Ty.copyable, Bool.and_eq_true] at h1
      simp only [Ty.views, Ty.spans, Bool.or_eq_true] at h2 ⊢
      exact h2.imp (ia h1.1) (ib h1.2)
    | opt t ih => exact ih
  induction p with
  | nil =>
    intro u t h _ h1 h2
    simp only [Ty.still, Bool.and_eq_true] at h1
    cases u <;> simp [Ty.reach] at h <;> subst h <;> exact base _ h1.1 h2
  | cons n p ih =>
    intro u t h h3 h1 h2
    simp at h3
    match u, n with
    | .pair a b, 0 | .pair a b, 1 | .opt a, 2 => simp [Ty.reach] at h; simp [Ty.spans, ih h h3.2 h1 h2]
    | .view .., 3 => exact absurd rfl h3.1
    | .pair .., n + 2 | .opt _, 0 | .opt _, 1 | .opt _, n + 3 => simp [Ty.reach] at h
    | .int, _ | .lin, _ | .code _, _ | .obj .., _ => simp [Ty.reach] at h
    | .view .., 0 | .view .., 1 | .view .., 2 | .view .., n + 4 => simp [Ty.reach] at h

/-- On a way that may write, the variable reached is one that the view names for writing. -/
theorem landedW (I : Inv c s) {y e p P T} (hy : c y = some e) (hs : e.spoiled = false) (hP : pt s y p = some P)
    (h3 : 3 ∈ p) (hm : P.m = .w) (hT : e.ty.reach p = some T) :
    ∃ b ∈ e.bound, b.1.1 = P.loc.1 ∧ b.2 = .w ∧ ∃ g, c P.loc.1 = some g ∧ g.ty.reach P.loc.2 = some T := by
  obtain ⟨k3, hO⟩ := own_pt (pt_get hP)
  have near : Near P.loc (⟨P.loc, [], none, .w, P.v⟩ : Pt).loc := ⟨rfl, .inl List.prefix_rfl⟩
  have hc : conflict P.m Mode.w = true := by rw [hm]; rfl
  have ne : P.loc.1 ≠ y := by
    intro h
    rw [h] at hO
    rcases I.apart y e _ _ P _ hy hs hP hO near hc with ⟨u, hu⟩ | ⟨u, hu⟩
    · exact k3 (hu ▸ List.mem_append_left _ h3)
    · have hP' := hP
      rw [← hu] at hP' h3
      exact I.noloop y e _ u _ P hy hs hO hP' near.symm ((List.mem_append.1 h3).resolve_left k3)
  obtain ⟨g, hg, hgT⟩ := I.home y e p P hy (.inl hs) hP
  rcases I.rel y _ e g p _ P _ (Ne.symm ne) hy hg (.inl hs) (.inr k3) hP hO near hc with ⟨_, h, _⟩ | ⟨⟨q, j, h, _, hj, _⟩, _⟩
  · obtain ⟨i, hi⟩ := pt_last hP h3
    have := h i hi; simp at this
  · exact ⟨_, h, rfl, hj hm, g, hg, hgT.trans hT⟩

/-- What is copied out of a variable, reached through `y`, holds the sources of that variable, for reading. -/
theorem held_down (I : Inv c s) {y : Var} {p : Path} {e T P L f} (hpl : place c y p .r = some (e, T)) (ct : T.still = true)
    (hy : c y = some e) (hs : e.spoiled = false) (hP : pt s y (emb p) = some P)
    (keep : ∀ t, Needed c s y p .r t → t ∈ L) (hf : c P.loc.1 = some f) (fs : f.spoiled = false) :
    Held (access c y p .r) { s with live := L } P.v ⟨T, f.bound.map down, false, nilsAt e.nils p⟩ := by
  simp only [Ty.still, Bool.and_eq_true] at ct
  obtain ⟨ct, cc⟩ := ct
  have H := held_copy I hpl ct hy hs hP keep
  have h1 := Fine.held_fine (B := f.bound) I hpl ct hy hs hP keep rfl hf fs (fun _ h => h) (fun b h => ⟨_, f, hf, fs, h⟩)
  have wide : ∀ {x r up}, Names ⟨T, f.bound, false, nilsAt e.nils p⟩ x r .r up →
      Names ⟨T, f.bound.map down, false, nilsAt e.nils p⟩ x r .r up :=
    fun ⟨q, j, a, b, _, d⟩ => ⟨q, .r, List.mem_map.2 ⟨_, a, rfl⟩, b, by simp, d⟩
  constructor
  · exact H.typed
  · exact H.live
  · intro q Q z g r R h3 hq hz hg hR hl hc
    obtain ⟨b1, b2⟩ := h1.rel q Q z g r R h3 hq hz hg hR hl hc
    have hm : Q.m = .r := copy_reads ct H.typed hq h3
    rw [hm] at b1
    exact ⟨by rw [hm]; exact wide b1, b2⟩
  · exact H.apart
  · exact H.noloop
  · intro q Q t a z g r R hq hv hw
    obtain ⟨u, k1, k2⟩ := H.typed q Q hq
    rw [calm_view cc k1 k2 hv] at hw; cases hw
  · exact H.into
  · exact H.self
  · exact H.nils
  · exact H.home
  · intro x g n _ _ ⟨q, j, hb, _, hj, _⟩
    obtain ⟨b, _, hb⟩ := List.mem_map.1 hb
    have := hj rfl
    simp only [down, Prod.mk.injEq] at hb
    rw [← hb.2] at this; cases this
  · intro b hb
    obtain ⟨b, hb', rfl⟩ := List.mem_map.1 hb
    exact h1.src b hb'

/-- `f'` is `f` with other sources: more, for reading, or fewer rights to them where only reading is needed. -/
structure Rebound (c : Env) (z : Var) (f f' : Ent) : Prop where
  ty : f'.ty = f.ty
  spoiled : f'.spoiled = f.spoiled
  nils : f'.nils = f.nils
  kept : ∀ b ∈ f.bound, b ∈ f'.bound ∨ f.ty.still = true ∧ down b ∈ f'.bound
  new : ∀ b ∈ f'.bound, b ∈ f.bound ∨ b.2 = .r ∧ b.1.1 ≠ z ∧ (c b.1.1).isSome

theorem rebound (I : Inv c s) {c' : Env} (dom : ∀ z, (c' z).isSome = (c z).isSome)
    (ent : ∀ z f', c' z = some f' → ∃ f, c z = some f ∧ Rebound c z f f') : Inv c' s := by
  have nr : ∀ {z f f' x q m up}, Rebound c z f f' → (m = .w → f.ty.still = true → False) → Names f x q m up → Names f' x q m up := by
    intro z f f' x q m up R hm ⟨r, j, a, b, d, u⟩
    rcases R.kept _ a with h | ⟨h1, h⟩
    · exact ⟨r, j, h, b, d, u⟩
    · exact ⟨r, .r, h, b, fun k => (hm k h1).elim, u⟩
  have seen : ∀ {z f f' q}, Rebound c z f f' → Seen f' q → Seen f q := fun R h => h.imp (fun h => R.spoiled ▸ h) id
  have made : ∀ {x z e f f' p r P Q}, x ≠ z → c x = some e → c z = some f → Rebound c z f f' → Seen f r → pt s x p = some P →
      pt s z r = some Q → Near P.loc Q.loc → Made s f Q x p P → Made s f' Q x p P := by
    intro x z e f f' p r P Q ne hx hz R sz hP hQ hn ⟨a, b, d⟩
    refine ⟨nr R (fun hm hst => ?_) a, b, d⟩
    simp only [Ty.still, Bool.and_eq_true] at hst
    by_cases h3 : 3 ∈ r
    · have hQ' := hQ
      simp only [pt, Option.bind_eq_some_iff] at hQ'
      obtain ⟨v, hv, hQ'⟩ := hQ'
      have := copy_reads (T := f.ty) hst.1 (fun r' R' h => I.typed z f r' R' hz
        (sz.imp id fun k => absurd h3 k) (by simp [pt, hv, h])) hQ' h3
      rw [this] at hm; cases hm
    · by_cases h3' : 3 ∈ p
      · obtain ⟨i, hi⟩ := pt_last hP h3'
        have := b i hi; rw [(pt_flat hQ h3).2.1] at this; simp at this
      · have := hn.1; rw [(pt_flat hP h3').1, (pt_flat hQ h3).1] at this; exact ne this
  constructor
  · intro x; rw [dom]; exact I.dom x
  · intro x f' p P h h1 h2
    obtain ⟨f, a, R⟩ := ent x f' h
    rw [R.ty]; exact I.typed x f p P a (seen R h1) h2
  · intro x f' p P t a h h1
    obtain ⟨f, b, R⟩ := ent x f' h
    exact I.live x f p P t a b (R.spoiled ▸ h1)
  · intro x z e' f' p r P Q ne h1 h2 s1 s2 p1 p2 hl hc
    obtain ⟨e, a1, R1⟩ := ent x e' h1
    obtain ⟨f, a2, R2⟩ := ent z f' h2
    exact (I.rel x z e f p r P Q ne a1 a2 (seen R1 s1) (seen R2 s2) p1 p2 hl hc).imp
      (made ne a1 a2 R2 (seen R2 s2) p1 p2 hl) (made ne.symm a2 a1 R1 (seen R1 s1) p2 p1 hl.symm)
  · intro x f' p r P Q h h1
    obtain ⟨f, b, R⟩ := ent x f' h
    exact I.apart x f p r P Q b (R.spoiled ▸ h1)
  · intro x f' p r P Q h h1
    obtain ⟨f, b, R⟩ := ent x f' h
    exact I.noloop x f p r P Q b (R.spoiled ▸ h1)
  · intro x z e' f' p r P Q t a h1 h2 s1 s2 p1 p2 hv ht hl
    obtain ⟨e, a1, R1⟩ := ent x e' h1
    obtain ⟨f, a2, R2⟩ := ent z f' h2
    have s2 : f.spoiled = false := R2.spoiled ▸ s2
    refine (I.reads x z e f p r P Q t a a1 a2 (seen R1 s1) s2 p1 p2 hv ht hl).imp id fun ⟨ne, h⟩ =>
      ⟨ne, nr R2 (fun _ hst => ?_) h⟩
    simp only [Ty.still, Bool.and_eq_true] at hst
    obtain ⟨u, k1, k2⟩ := I.typed z f r Q a2 (.inl s2) p2
    rw [calm_view hst.2 k1 k2 hv] at ht; cases ht
  · intro x f' n P h h1 h2 h3
    obtain ⟨f, b, R⟩ := ent x f' h
    exact I.nils x f n P b (R.nils ▸ h1) (seen R h2) h3
  · intro x f' p P h h1 h2
    obtain ⟨f, b, R⟩ := ent x f' h
    obtain ⟨g, k1, k2⟩ := I.home x f p P b (seen R h1) h2
    have := dom P.loc.1
    rw [k1] at this
    obtain ⟨g', hg'⟩ := Option.isSome_iff_exists.1 this
    obtain ⟨g0, k3, R3⟩ := ent _ _ hg'
    rw [k1] at k3; cases k3
    exact ⟨g', hg', by rw [R3.ty, R.ty]; exact k2⟩
  · intro x z e' f' n ne h1 h2 h3 h4 ⟨q, j, hb, hr⟩
    obtain ⟨e, a1, R1⟩ := ent x e' h1
    obtain ⟨f, a2, R2⟩ := ent z f' h2
    rcases R2.new _ hb with h | ⟨h, _⟩
    · exact I.nilw x z e f n ne a1 a2 (R2.spoiled ▸ h3) (R1.nils ▸ h4) ⟨q, j, h, hr⟩
    · cases (hr.2.1 rfl).symm.trans h
  · intro x f' b h h1 hb
    obtain ⟨f, a, R⟩ := ent x f' h
    rw [dom]
    rcases R.new _ hb with h | ⟨_, h⟩
    · exact I.src x f b a (R.spoiled ▸ h1) h
    · exact h

end Vestra.Stores
