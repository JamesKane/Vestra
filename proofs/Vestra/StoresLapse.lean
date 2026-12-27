import Vestra.StoresSound
/-
A temporary that ends (§5.4, "at the call"). The result of a call may have been made through a temporary view `t`, and yet not view `t`
itself: `first(MutSpan.of(&x))` gives a view of `x`. If no type that the result reaches holds a view behind a view, it can be used
after `t` is gone.
-/
namespace Vestra.Stores
open Vestra (Mode conflict conflict_comm conflict_w)
variable {c : Env} {s : St}

/-- Views nothing that holds a view, as far as is known. Of a closure it is not. -/
def Ty.flat : Ty → Bool
  | .view _ t => !t.views
  | .pair a b => a.flat && b.flat
  | .opt t => t.flat
  | .obj .. => false
  | _ => true

theorem flat_reach {p : List Nat} : ∀ {t u : Ty}, t.flat = true → t.reach p = some u → 3 ∈ p → u.views = false := by
  induction p with
  | nil => intro t u _ _ h; cases h
  | cons n p ih =>
    intro t u h1 h2 h3
    match t, n with
    | .pair a b, 0 => simp only [Ty.flat, Bool.and_eq_true] at h1; exact ih h1.1 h2 (by simpa using h3)
    | .pair a b, 1 => simp only [Ty.flat, Bool.and_eq_true] at h1; exact ih h1.2 h2 (by simpa using h3)
    | .opt a, 2 => exact ih (t := a) h1 h2 (by simpa using h3)
    | .view _ a, 3 => simp only [Ty.flat, Bool.not_eq_true'] at h1; exact (views_reach h1 h2).2
    | .int, _ | .lin, _ | .code _, _ | .obj .., _ => simp [Ty.reach] at h2
    | .view .., 0 | .view .., 1 | .view .., 2 | .view .., n + 4 => simp [Ty.reach] at h2
    | .pair .., n + 2 => simp [Ty.reach] at h2
    | .opt _, 0 | .opt _, 1 | .opt _, n + 3 => simp [Ty.reach] at h2

/-- `e`, but not as a view of `t`. -/
def Ent.cut (e : Ent) (t : Var) : Ent := { e with bound := e.bound.filter (·.1.1 != t) }

theorem Names.cut {e : Ent} {t y p k up} (h : Names e y p k up) (ht : y ≠ t) : Names (e.cut t) y p k up := by
  obtain ⟨q, j, a, b⟩ := h
  exact ⟨q, j, List.mem_filter.2 ⟨a, by simpa using ht⟩, b⟩
theorem Names.uncut {e : Ent} {t y p k up} (h : Names (e.cut t) y p k up) : Names e y p k up := by
  obtain ⟨q, j, a, b⟩ := h
  exact ⟨q, j, (List.mem_filter.1 a).1, b⟩

theorem lapse_ok (I : Inv c s) {x t c1 e f f' m A} (hx : c x = some e) (hs : e.spoiled = false) (he : e.ty.flat = true)
    (ht : c t = some f) (hf : f.ty = .view m A) (hxt : x ≠ t) (h : moveOut c t = some (c1, f')) :
    ∃ s', step s (.drop t) = .ok s' ∧ s'.next = s.next ∧ Inv (set c1 x (some (e.cut t))) s' := by
  obtain ⟨v, h1, I1, _, h2, _⟩ := take_ok I h
  obtain ⟨f0, ht', hfs, _, rfl⟩ := moveOut_inv h
  rw [ht] at ht'; cases ht'
  obtain ⟨sv, tv⟩ : s.store t = some v ∧ ∃ u a, v = .view u a := by
    obtain ⟨w, w1, w2, _⟩ := stay_ok I ht hfs
    rw [w2] at h1; injection h1 with h1; injection h1 with _ h1; subst h1
    obtain ⟨_, hr, hv⟩ := I.typed t f [] ⟨(t, []), [], none, .w, w⟩ ht (.inl hfs) (by simp [pt, follow, w1])
    simp only [Ty.reach, Option.some.injEq] at hr; subst hr
    rw [hf] at hv; cases w <;> simp_all [Fits]
  obtain ⟨tu, ta, rfl⟩ := tv
  -- points of the state after it were there before
  have back : ∀ {z p P}, pt (s.gone t) z p = some P → z ≠ t ∧ pt s z p = some P := by
    intro z p P hp
    have : pt { (s.drop t) with live := touch s.live (t, []) [] .w, next := s.next } z p = some P := hp
    rw [pt_live] at this; exact drop_pt this
  have le : ∀ l w, (s.gone t).get l = some w → s.get l = some w := fun l w h => drop_le (y := t) h
  -- nothing that `x` views is `t`
  have away : ∀ {p P}, 3 ∈ p → pt s x p = some P → P.loc.1 ≠ t := by
    intro p P h3 hp hl
    obtain ⟨g, a, b⟩ := I.home x e p P hx (.inl hs) hp
    rw [hl, ht] at a; cases a
    obtain ⟨u, hu, _⟩ := I.typed x e p P hx (.inl hs) hp
    rw [hu, hf] at b
    have hg := pt_get hp
    cases hq : P.loc.2 with
    | nil => rw [hq] at b; simp only [Ty.reach, Option.some.injEq] at b; subst b; have := flat_reach he hu h3; simp [Ty.views] at this
    | cons n q => simp only [St.get, hl, sv, hq, Option.bind_some] at hg; simp [Val.get] at hg
  -- the others are as they are without `t`
  have old : ∀ {z g}, z ≠ x → set (set (access c t [] .w) t none) x (some (e.cut t)) z = some g →
      set (access c t [] .w) t none z = some g ∧ z ≠ t ∧ ∃ g0, c z = some g0 ∧ g.ty = g0.ty ∧ g.bound = g0.bound ∧
        (g.spoiled = false → g0.spoiled = false) ∧ ∀ n ∈ g.nils, n ∈ g0.nils := by
    intro z g hz hg
    rw [set_ne _ _ hz] at hg
    have zt : z ≠ t := by intro h; subst h; simp at hg
    refine ⟨hg, zt, ?_⟩
    rw [set_ne _ _ zt] at hg
    obtain ⟨g0, a, b, c', d, n⟩ := access_inv hg
    exact ⟨g0, a, b, c', fun h => (d h).1, n⟩
  have me : ∀ {g}, set (set (access c t [] .w) t none) x (some (e.cut t)) x = some g → g = e.cut t := by
    intro g h; simpa using h.symm
  have seen : ∀ {g g0 : Ent} {p}, (g.spoiled = false → g0.spoiled = false) → Seen g p → Seen g0 p := fun h => Or.imp h id
  refine ⟨s.gone t, by simp [step, h1, bind, Res.bind, Val.leaks], rfl, ?_⟩
  -- two variables, of which one is `x`
  have rel1 : ∀ {y g g0 p q P Q}, y ≠ x → c y = some g0 → g.bound = g0.bound → y ≠ t → Seen g0 q → pt (s.gone t) x p = some P →
      pt (s.gone t) y q = some Q → Near P.loc Q.loc → conflict P.m Q.m = true →
      Made (s.gone t) g Q x p P ∨ Made (s.gone t) (e.cut t) P y q Q := by
    intro y g g0 p q P Q hy h0 hb yt hq hP hQ hl hc
    rcases I.rel x y e g0 p q P Q (Ne.symm hy) hx h0 (.inl hs) hq (back hP).2 (back hQ).2 hl hc with ⟨a, b, d⟩ | ⟨a, b, d⟩
    · exact .inl ⟨by simpa [Names, hb] using a, b, fun h => ⟨(d h).1.back le hP, (d h).2⟩⟩
    · exact .inr ⟨a.cut yt, b, fun h => ⟨(d h).1.back le hQ, (d h).2⟩⟩
  constructor
  · intro z
    by_cases hz : z = x
    · subst hz; have := I1.dom z; rw [set_ne _ _ hxt] at this; rw [← this]; simp [access, hx]
    · rw [set_ne _ _ hz]; exact I1.dom z
  · intro z g p P hg hp hP
    by_cases hz : z = x
    · subst hz; cases me hg; exact I.typed z e p P hx (.inl hs) (back hP).2
    · exact I1.typed z g p P (old hz hg).1 hp hP
  · intro z g p P u a hg hgs hP hv
    by_cases hz : z = x
    · subst hz
      obtain ⟨b1, b2, b3⟩ := I.live z e p P u a hx hs (back hP).2 hv
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 b3
      have aw : u.loc.1 ≠ t := away (by simp) (target (back hP).2 hv hw)
      refine ⟨?_, b2, ?_⟩
      · simp only [St.gone, touch, List.mem_filter]
        exact ⟨b1, by simp [near, aw]⟩
      · have : (s.gone t).get u.loc = s.get u.loc := drop_get (s := s) aw
        rw [this]; exact b3
    · exact I1.live z g p P u a (old hz hg).1 hgs hP hv
  · intro z y g k p q P Q hzy hg hk hp hq hP hQ hl hc
    by_cases hz : z = x
    · subst hz; cases me hg
      obtain ⟨_, yt, g0, a, _, b, d, _⟩ := old (Ne.symm hzy) hk
      exact rel1 (Ne.symm hzy) a b yt (seen d hq) hP hQ hl hc
    · by_cases hy : y = x
      · subst hy; cases me hk
        obtain ⟨_, zt, g0, a, _, b, d, _⟩ := old hz hg
        exact (rel1 hz a b zt (seen d hp) hQ hP ⟨hl.1.symm, hl.2.symm⟩ (by rw [conflict_comm]; exact hc)).symm
      · exact I1.rel z y g k p q P Q hzy (old hz hg).1 (old hy hk).1 hp hq hP hQ hl hc
  · intro z g p q P Q hg hgs hP hQ
    by_cases hz : z = x
    · subst hz; exact I.apart z e p q P Q hx hs (back hP).2 (back hQ).2
    · exact I1.apart z g p q P Q (old hz hg).1 hgs hP hQ
  · intro z g p q P Q hg hgs hP hQ
    by_cases hz : z = x
    · subst hz; exact I.noloop z e p q P Q hx hs (back hP).2 (back hQ).2
    · exact I1.noloop z g p q P Q (old hz hg).1 hgs hP hQ
  · intro z y g k p q P Q u a hg hk hp hks hP hQ hv hw hl
    by_cases hz : z = x
    · subst hz; cases me hg
      by_cases hy : y = z
      · subst hy; cases me hk
        exact (I.reads y y e e p q P Q u a hx hx (.inl hs) hs (back hP).2 (back hQ).2 hv hw hl).imp id fun h => absurd rfl h.1
      · obtain ⟨_, _, k0, b1, _, b2, b3, _⟩ := old hy hk
        exact (I.reads z y e k0 p q P Q u a hx b1 (.inl hs) (b3 hks) (back hP).2 (back hQ).2 hv hw hl).imp id
          fun h => ⟨h.1, by simpa [Names, b2] using h.2⟩
    · obtain ⟨o1, zt, g0, a1, _, _, a3, _⟩ := old hz hg
      by_cases hy : y = x
      · subst hy; cases me hk
        exact (I.reads z y g0 e p q P Q u a a1 hx (seen a3 hp) hs (back hP).2 (back hQ).2 hv hw hl).imp id
          fun h => ⟨h.1, h.2.cut zt⟩
      · exact I1.reads z y g k p q P Q u a o1 (old hy hk).1 hp hks hP hQ hv hw hl
  · intro z g n P hg hn hsn hP
    by_cases hz : z = x
    · subst hz; cases me hg; exact I.nils z e n P hx hn (.inl hs) (back hP).2
    · exact I1.nils z g n P (old hz hg).1 hn hsn hP
  · intro z g p P hg hp hP
    by_cases hz : z = x
    · subst hz; cases me hg
      obtain ⟨h, a, b⟩ := I.home z e p P hx (.inl hs) (back hP).2
      by_cases hl : P.loc.1 = z
      · rw [hl, hx] at a; cases a; exact ⟨e.cut t, by rw [hl]; simp, b⟩
      · have lt : P.loc.1 ≠ t := by
          by_cases h3 : 3 ∈ p
          · exact away h3 (back hP).2
          · exact absurd (by rw [(pt_flat (back hP).2 h3).1]) hl
        exact ⟨{ h with spoiled := h.spoiled || hit h t [] .w, nils := h.nils }, by
          rw [set_ne _ _ hl, set_ne _ _ lt]; simp [access, a, lt], b⟩
    · obtain ⟨h, a, b⟩ := I1.home z g p P (old hz hg).1 hp hP
      by_cases hl : P.loc.1 = x
      · rw [hl, set_ne _ _ hxt] at a
        obtain ⟨g0, a1, a2, _⟩ := access_inv a
        rw [hx] at a1; cases a1
        exact ⟨e.cut t, by rw [hl]; simp, by rw [← b, a2]; rfl⟩
      · exact ⟨h, by rw [set_ne _ _ hl]; exact a, b⟩
  · intro z y g k n hzy hg hk hks hn hnm
    by_cases hz : z = x
    · subst hz; cases me hg
      obtain ⟨_, _, k0, b1, _, b2, b3, _⟩ := old (Ne.symm hzy) hk
      exact I.nilw z y e k0 n hzy hx b1 (b3 hks) hn (by simpa [Names, b2] using hnm)
    · obtain ⟨o1, _, g0, a1, _, _, _, a4⟩ := old hz hg
      by_cases hy : y = x
      · subst hy; cases me hk; exact I.nilw z y g0 e n hzy a1 hx hs (a4 n hn) hnm.uncut
      · exact I1.nilw z y g k n hzy o1 (old hy hk).1 hks hn hnm
  · intro z g b hg hgs hb
    have lift : ∀ {w}, (set (access c t [] .w) t none w).isSome → (set (set (access c t [] .w) t none) x (some (e.cut t)) w).isSome := by
      intro w hw
      by_cases h : w = x
      · subst h; simp
      · rw [set_ne _ _ h]; exact hw
    by_cases hz : z = x
    · subst hz; cases me hg
      obtain ⟨b1, b2⟩ := List.mem_filter.1 hb
      have b2 : b.1.1 ≠ t := by simpa using b2
      obtain ⟨a1, a2⟩ := I.src z e b hx hs b1
      exact ⟨a1, lift (by rw [set_ne _ _ b2]; simpa [access] using a2)⟩
    · obtain ⟨a1, a2⟩ := I1.src z g b (old hz hg).1 hgs hb
      exact ⟨a1, lift a2⟩

end Vestra.Stores
