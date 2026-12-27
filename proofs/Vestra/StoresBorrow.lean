import Vestra.StoresCopy
/-
Step 3, fifth part: dropping and borrowing.
-/
namespace Vestra.Stores
open Vestra (Mode conflict conflict_comm conflict_w)
variable {c : Env} {s : St}

/-- What a variable holds can be lost when the checker says so. -/
theorem leak_free (I : Inv c s) {x e v} (hx : c x = some e) (hv : s.store x = some v)
    (hc : consumed e.nils [] e.ty = true) : v.leaks = false := by
  refine no_leak (s := s) hc ?_ ?_
  · intro q R h3 hq
    obtain ⟨R', k1, k2, _⟩ := pt_of_hp hv hq
    rw [← k2]; exact I.typed x e q R' hx (.inr h3) k1
  · intro q R h3 hq hR
    obtain ⟨R', k1, k2, _⟩ := pt_of_hp hv hR
    rw [← k2]; exact I.nils x e q R' hx (by simpa using hq) (.inr h3) k1

/-- Any variable may be taken away, spoiled or not. -/
theorem gone_inv (I : Inv c s) {x e} (hx : c x = some e) : Inv (set (access c x [] .w) x none) (s.gone x) := by
  by_cases hs : e.spoiled = false
  · obtain ⟨_, _, _, h2, h3⟩ := stay_ok I hx hs
    have := drop_inv h2 h3 (e := e) (by simp [stay])
    rwa [stay, set_set] at this
  · have keep : ∀ t, Needed c s x [] .w t → t ∈ touch s.live (x, []) [] .w := by
      rintro t ⟨z, f, q, Q, a, hz, hf, hh, hQ, hQv⟩
      obtain ⟨a1, _, a3⟩ := I.live z f q Q t a hz hf hQ hQv
      have hzx : z ≠ x := by rintro rfl; rw [hx] at hz; cases hz; exact hs hf
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 a3
      exact mem_touch.2 ⟨a1, fun hl _ => absurd hl.1
        (away1 I (fun _ => hh.resolve_left hzx) hx hzx hz (.inl hf) (target hQ hQv hw))⟩
    obtain ⟨e', h1, _⟩ := access_some (y := x) (p := []) (k := .w) hx
    refine drop_inv (inv_access I keep) ?_ h1
    intro z f _ h hs
    obtain ⟨g, _, _, b, d, _⟩ := access_inv h
    simpa [hit, b] using (d hs).2

theorem drop_sound (I : Inv c s) {x c'} (h : check c (.drop x) = some c') : Good c' (step s (.drop x)) := by
  simp only [check] at h
  split at h <;> try simp at h
  rename_i e hx
  obtain ⟨hc, rfl⟩ := h
  obtain ⟨v, hv⟩ := root_get I hx
  have hg : s.get (x, []) = some v := by simp [St.get, hv, Val.get]
  have ht : takeOut s x = .ok (s.gone x, v) := by
    simp [takeOut, at_, walk, hg, bind, Res.bind, pure, St.gone]
  simp [Good, step, ht, bind, Res.bind, leak_free I hx hv hc, gone_inv I hx]

/-! ## Borrow -/

/-- A way whose first view is a `Span` only reads. -/
theorem span_reads {p : Path} : ∀ {T : Ty} {P Q : Pt}, T.throughSpan p = true →
    (∀ r R, follow s P r = some R → ∃ t, T.reach r = some t ∧ Fits t R.v) →
    follow s P (emb p) = some Q → Q.m = .r := by
  induction p with
  | nil => intro T P Q h; cases T <;> simp [Ty.throughSpan] at h
  | cons n p ih =>
    intro T P Q hT ty h
    simp only [emb, List.map_cons, follow, Option.bind_eq_some_iff] at h
    obtain ⟨R, h1, h2⟩ := h
    obtain ⟨T0, a, b⟩ := ty [] P rfl
    simp [Ty.reach] at a
    subst a
    have nx : ∀ {U : Ty}, (∀ r, T.reach (n.num :: r) = U.reach r) → ∀ r R', follow s R r = some R' →
        ∃ t, U.reach r = some t ∧ Fits t R'.v := by
      intro U hU r R' hr
      rw [← hU]; exact ty (n.num :: r) R' (by simp [follow, h1, hr])
    cases n with
    | fst =>
      cases T <;> simp [Ty.throughSpan] at hT
      exact ih hT (nx (by intro r; simp [Ty.reach, Step.num])) h2
    | snd =>
      cases T <;> simp [Ty.throughSpan] at hT
      exact ih hT (nx (by intro r; simp [Ty.reach, Step.num])) h2
    | star =>
      cases T <;> simp [Ty.throughSpan] at hT
      subst hT
      simp only [Step.num, next] at h1; split at h1 <;> simp at h1
      rename_i t a hv
      obtain ⟨w, hw, rfl⟩ := h1
      rw [hv] at b; simp [Fits] at b
      obtain ⟨_, g, _, _, k, _⟩ := sim (by rfl : _ = Pt.v _) h2
      rw [k, ← b]
      cases P.m <;> rfl

def lent (e : Ent) (T : Ty) (y : Var) (p : Path) (k : Mode) : List (Src × Mode) :=
  (if e.ty.throughSpan p then [] else [((y, p), k)]) ++ (if p.contains .star || T.views then e.bound else [])

theorem emb_star {p : Path} : 3 ∈ emb p → p.contains .star = true := by
  intro h
  simp only [emb, List.mem_map] at h
  obtain ⟨a, h1, h2⟩ := h
  cases a <;> simp [Step.num] at h2
  simpa using h1

/-- The place `y.p`, or what is in it if it is optional: `ρ` is the way there. The checker names `y.p` as the source of both. -/
theorem held_borrow (I : Inv c s) {y p k e T P L nx ρ} (pre : emb p <+: ρ) (st3 : 3 ∈ ρ → p.contains .star = true)
    (hT : e.ty.reach ρ = some T) (hsr : e.ty.throughSpan p = true → P.m = .r)
    (hy : c y = some e) (hs : e.spoiled = false) (hP : pt s y ρ = some P) (hk : k = .w → P.m = .w)
    (keep : ∀ t, Needed c s y p k t → t ∈ L) :
    Held (access c y p k) { s with live := ⟨s.next, P.loc, k⟩ :: L, next := nx }
      (.view ⟨s.next, P.loc, k⟩ (s.next :: P.thr)) ⟨.view k T, lent e T y p k, false, []⟩ := by
  obtain ⟨π, hπ⟩ := id pre
  generalize ht : (⟨s.next, P.loc, k⟩ : Tag) = t
  have t1 : t.id = s.next := by rw [← ht]
  have t2 : t.loc = P.loc := by rw [← ht]
  have t3 : t.mode = k := by rw [← ht]
  rw [← t1]
  have ty : ∀ r R, follow s P r = some R → ∃ u, T.reach r = some u ∧ Fits u R.v := by
    intro r R h
    have := I.typed y e _ R hy (.inl hs) (pt_join hP h)
    rwa [reach_append, hT] at this
  have inc : p.contains .star = true ∨ T.views = true → ∀ b ∈ e.bound, b ∈ lent e T y p k := by
    intro h b hb
    have : (p.contains .star || T.views) = true := by simpa using h
    simp only [lent, this, ite_true]
    exact List.mem_append_right _ hb
  have wide : ∀ {x q m up}, (p.contains .star = true ∨ T.views = true) → Names e x q m up →
      Names ⟨.view k T, lent e T y p k, false, []⟩ x q m up :=
    fun h ⟨q, j, hb, h1⟩ => ⟨q, j, inc h _ hb, h1⟩
  have star : ∀ {r Q}, pt s y (ρ ++ r) = some Q → 3 ∈ ρ ++ r → p.contains .star = true ∨ T.views = true := by
    intro r Q hQ h3
    rcases List.mem_append.1 h3 with h3 | h3
    · exact .inl (st3 h3)
    · obtain ⟨u, a, _⟩ := ty r Q (pt_split hP hQ)
      cases hv : T.views with
      | true => exact .inr rfl
      | false => exact absurd h3 (views_reach hv a).1
  -- what the new view reaches is what the place reached
  have org : ∀ {q Q}, hp { s with live := t :: L, next := nx } (.view t (t.id :: P.thr)) q = some Q →
      (q = [] ∧ Q.v = .view t (t.id :: P.thr)) ∨
      ∃ r Q', q = 3 :: r ∧ pt s y (ρ ++ r) = some Q' ∧ Q'.v = Q.v ∧ Q'.loc = Q.loc ∧
        (Q.m = .w → k = .w ∧ Q'.m = .w) ∧ (∀ i ∈ Q'.thr, i ∈ Q.thr) ∧ (3 ∉ r → t.id ∈ Q.thr) := by
    intro q Q h
    rw [hp_live] at h
    match q with
    | [] => simp [hp, follow, root] at h; subst h; exact .inl ⟨rfl, rfl⟩
    | 3 :: r =>
      right
      simp only [hp, follow, next, root, t2, pt_get hP, Option.map_some, Option.bind_some] at h
      obtain ⟨Q', g, h1, h2, h3, h4, h5⟩ := sim (P' := P) (by rfl) h
      refine ⟨r, Q', rfl, pt_join hP h1, h2, ?_, ?_, ?_, ?_⟩
      · by_cases h3' : 3 ∈ r
        · exact (h5 h3').1
        · rw [(flat h1 h3').1, (flat h h3').1]
      · intro hm
        rw [h3] at hm
        have hk' : k = .w := by rw [← t3]; exact mode_le hm
        refine ⟨hk', ?_⟩
        rw [h4, hk hk']
        have hm : Mode.min t.mode g = .w := hm
        rw [t3, hk'] at hm; exact hm
      · intro i hi
        by_cases h3' : 3 ∈ r
        · rw [← (h5 h3').2.1]; exact hi
        · rw [(flat h1 h3').2.1] at hi
          rw [(flat h h3').2.1]; exact List.mem_cons_of_mem _ hi
      · intro h3'
        rw [(flat h h3').2.1]; exact List.mem_cons_self
    | 0 :: r | 1 :: r | 2 :: r => simp [hp, follow, next, root] at h
    | (n + 4) :: r => simp [hp, follow, next] at h
  have old : ∀ {z g r}, access c y p k z = some g → Seen g r →
      ∃ g', c z = some g' ∧ g.bound = g'.bound ∧ Seen g' r ∧
        (g.spoiled = false → g'.spoiled = false ∧ hit g' y p k = false) := by
    intro z g r h hg
    obtain ⟨g', a, _, d, h4, _⟩ := access_inv h
    exact ⟨g', a, d, hg.imp (fun h => (h4 h).1) id, h4⟩
  have rel : ∀ q Q z g r R, 3 ∈ q → hp { s with live := t :: L, next := nx } (.view t (t.id :: P.thr)) q = some Q →
      access c y p k z = some g → Seen g r → pt s z r = some R → Near Q.loc R.loc → conflict Q.m R.m = true →
      Made s ⟨.view k T, lent e T y p k, false, []⟩ Q z r R := by
    intro q Q z g r R h3 h hz hg hR hl hc
    rcases org h with ⟨rfl, _⟩ | ⟨r0, Q', rfl, h1, _, h2, h4, h5, _⟩
    · simp at h3
    obtain ⟨g', a1, _, a4, a5⟩ := old hz hg
    have hc' : conflict Q'.m R.m = true := by
      cases hq : Q.m with
      | w => rw [(h4 hq).2]; exact conflict_w _
      | r =>
        have : R.m = .w := by rw [hq] at hc; cases h : R.m <;> simp_all [conflict]
        rw [this, conflict_comm]; exact conflict_w _
    rw [← h2] at hl
    by_cases hzy : z = y
    · subst hzy
      rw [hy] at a1; cases a1
      -- one way leads on from the other without a view
      have near : (∃ u, 3 ∉ u ∧ ρ ++ r0 ++ u = r) ∨ (∃ u, 3 ∉ u ∧ r ++ u = ρ ++ r0) := by
        rcases I.apart z e _ _ _ R hy hs h1 hR hl hc' with ⟨u, hu⟩ | ⟨u, hu⟩
        · exact .inl ⟨u, I.noloop z e _ u _ R hy hs h1 (hu ▸ hR) hl, hu⟩
        · exact .inr ⟨u, I.noloop z e _ u R _ hy hs hR (hu ▸ h1) hl.symm, hu⟩
      have same : R.last = Q'.last ∧ R.thr = Q'.thr ∧ R.m = Q'.m := by
        rcases near with ⟨u, h3, rfl⟩ | ⟨u, h3, hu⟩
        · obtain ⟨_, a, b, d⟩ := flat (pt_split h1 hR) h3; exact ⟨b, a, d⟩
        · rw [← hu] at h1
          obtain ⟨_, a, b, d⟩ := flat (pt_split hR h1) h3; exact ⟨b.symm, a.symm, d.symm⟩
      have nospan : e.ty.throughSpan p = false := by
        cases hsp : e.ty.throughSpan p with
        | false => rfl
        | true =>
          exfalso
          have hr : P.m = .r := hsr hsp
          obtain ⟨_, g0, _, _, k1, _⟩ := sim (by rfl : _ = Pt.v P) (pt_split hP h1)
          rw [hr, min_r] at k1
          cases hq : Q.m with
          | w => rw [k1] at h4; exact absurd (h4 hq).2 (by simp)
          | r => rw [hq, same.2.2, k1] at hc; cases hc
      have up : Q'.loc.2 <+: R.loc.2 → ρ ++ r0 <+: r := by
        intro hle
        rcases near with ⟨u, _, hu⟩ | ⟨u, h3, hu⟩
        · exact ⟨u, hu⟩
        · rw [← hu] at h1
          have := (flat (pt_split hR h1) h3).1
          rw [this] at hle
          have hu' : u = [] := by
            have := hle.length_le
            simp at this
            exact List.eq_nil_of_length_eq_zero (by omega)
          rw [← hu, hu']; simp
      refine ⟨⟨p, k, by simp [lent, nospan], ?_, fun hm => (h4 hm).1, ?_⟩, ?_, ?_⟩
      · rcases near with ⟨u, _, rfl⟩ | ⟨u, _, hu⟩
        · exact .inl (pre.trans ⟨r0 ++ u, by simp⟩)
        · exact List.prefix_or_prefix_of_prefix (pre.trans ⟨r0, rfl⟩) ⟨u, hu⟩
      · intro hle
        rw [← h2] at hle
        exact pre.trans ((List.prefix_append _ _).trans (up hle))
      · intro i hi
        exact h5 i (same.2.1 ▸ last_mem I hy hs hR hi)
      · intro hle
        rw [← h2] at hle ⊢
        exact ⟨⟨_, _, up hle, h1, rfl⟩, fun hm => same.2.2.trans (h4 hm).2⟩
    · have st : 3 ∈ ρ ++ r0 ∨ (Q'.loc.1 = y ∧ Q'.thr = [] ∧ Q'.last = none) := by
        by_cases h3 : 3 ∈ ρ ++ r0
        · exact .inl h3
        · obtain ⟨a, b, d, _⟩ := pt_flat h1 h3; exact .inr ⟨by rw [a], b, d⟩
      have away : 3 ∉ r → Q'.loc.1 = z := fun h3 => hl.1.trans (by rw [(pt_flat hR h3).1])
      rcases I.rel y z e g' _ r _ R (Ne.symm hzy) hy a1 (.inl hs) a4 h1 hR hl hc' with ⟨b1, b2, _⟩ | ⟨b1, b2, b3⟩
      · exfalso
        rcases hg with hg | hg
        · have hc2 := not_made (a5 hg).2 (by rw [← hπ, List.append_assoc] at b1; exact b1)
          cases k with
          | w => rw [conflict_w] at hc2; cases hc2
          | r =>
            have hRm : R.m = .r := by cases h : R.m <;> simp_all [conflict]
            cases hq : Q.m with
            | w => cases (h4 hq).1
            | r => rw [hq, hRm] at hc; cases hc
        · rcases st with h3 | ⟨h3, _⟩
          · obtain ⟨i, hi⟩ := pt_last h1 h3
            have := b2 i hi
            rw [(pt_flat hR hg).2.1] at this; simp at this
          · exact hzy ((away hg).symm.trans h3)
      · have hst : p.contains .star = true ∨ T.views = true := by
          rcases st with h3 | ⟨h3, h3', _⟩
          · exact star h1 h3
          · exfalso
            by_cases hr : 3 ∈ r
            · obtain ⟨i, hi⟩ := pt_last hR hr
              have := b2 i hi
              rw [h3'] at this; simp at this
            · exact hzy ((away hr).symm.trans h3)
        obtain ⟨q, j, hb, d1, d2, d3⟩ := b1
        refine ⟨wide hst ⟨q, j, hb, d1, fun hm => d2 (h4 hm).2, fun hle => d3 (h2 ▸ hle)⟩,
          fun i hi => h5 i (b2 i hi), fun hle => ?_⟩
        rw [← h2] at hle ⊢
        exact ⟨(b3 hle).1, fun hm => (b3 hle).2 (h4 hm).2⟩
  have conf : ∀ {a b a' b' : Mode}, (a = .w → a' = .w) → (b = .w → b' = .w) → conflict a b = true →
      conflict a' b' = true := by
    intro a b a' b' h1 h2 h
    cases a <;> cases b <;> cases a' <;> cases b' <;> simp_all [conflict]
  constructor
  · intro q Q h
    rcases org h with ⟨rfl, hr⟩ | ⟨r, Q', rfl, h1, h2, _⟩
    · exact ⟨.view k T, by simp [Ty.reach], by rw [hr]; exact t3.symm⟩
    · obtain ⟨u, a, b⟩ := ty r Q' (pt_split hP h1)
      exact ⟨u, by simpa [Ty.reach] using a, h2 ▸ b⟩
  · intro q Q u a h hv
    rcases org h with ⟨rfl, hr⟩ | ⟨r, Q', rfl, h1, h2, _⟩
    · rw [hr] at hv; cases hv
      refine ⟨List.mem_cons_self, List.mem_cons_self, ?_⟩
      change (s.get t.loc).isSome = true
      rw [t2, pt_get hP]; rfl
    · exact ⟨List.mem_cons_of_mem _ (keep u ⟨y, e, _, Q', a, hy, hs, .inl rfl, h1, h2.trans hv⟩),
        (I.live y e _ Q' u a hy hs h1 (h2.trans hv)).2⟩
  · intro q Q z g r R h3 h hz hg hR hl hc
    rw [pt_live] at hR
    obtain ⟨a, b, d⟩ := rel q Q z g r R h3 h hz hg hR hl hc
    exact ⟨a, b, fun h => ⟨At_live.2 (d h).1, (d h).2⟩⟩
  · intro q r Q R h3 h4 h h' hl hc
    rcases org h with ⟨rfl, _⟩ | ⟨r1, Q', rfl, h1, _, h2, m1, _⟩
    · simp at h3
    rcases org h' with ⟨rfl, _⟩ | ⟨r2, R', rfl, h1', _, h2', m2, _⟩
    · simp at h4
    rw [← h2, ← h2'] at hl
    exact along_cons.2 (along_shift.1 (I.apart y e _ _ _ _ hy hs h1 h1' hl
      (conf (fun h => (m1 h).2) (fun h => (m2 h).2) hc)))
  · intro q r Q R h3 h h' hl
    rcases org h with ⟨rfl, _⟩ | ⟨r1, Q', rfl, h1, _, h2, _⟩
    · simp at h3
    rcases org h' with ⟨hx, _⟩ | ⟨r2, R', hx, h1', _, h2', _⟩
    · simp at hx
    simp at hx
    subst hx
    rw [← h2, ← h2'] at hl
    exact I.noloop y e (ρ ++ r1) r _ _ hy hs h1 (by simpa using h1') hl
  · intro q Q u a z g r R h hv hw hz hg hR hl
    rw [pt_live] at hR
    rcases org h with ⟨rfl, hr⟩ | ⟨r1, Q', rfl, h1, h2, _⟩
    · -- the new view itself: `rel` at the place it leads to
      rw [hr] at hv; cases hv
      right
      have h3 : hp { s with live := t :: L, next := nx } (.view t (t.id :: P.thr)) [3] =
          some ⟨t.loc, t.id :: P.thr, some t.id, Mode.min .w t.mode, P.v⟩ := by
        rw [hp_live]; simp [hp, follow, next, root, t2, pt_get hP]
      have := (rel [3] _ z g r R (by simp) h3 hz hg hR hl.symm (by rw [hw]; exact conflict_w _)).1
      rwa [hw] at this
    · obtain ⟨g', a1, _, a4, _⟩ := old hz hg
      have hv' := h2.trans hv
      refine (I.reads z y g' e r _ R Q' u a a1 hy a4 hs hR h1 hv' hw hl).imp id (fun h => wide ?_ h.2)
      by_cases h3 : 3 ∈ ρ ++ r1
      · exact star h1 h3
      · right
        obtain ⟨U, b1, b2⟩ := ty r1 Q' (pt_split hP h1)
        rw [hv'] at b2
        cases hT' : T.views with
        | true => rfl
        | false => have := fits_view b2; rw [(views_reach hT' b1).2] at this; cases this
  · intro q Q z g r R u a h3 h hz hg hR hv hw hl
    rw [pt_live] at hR
    rcases org h with ⟨rfl, _⟩ | ⟨r1, Q', rfl, h1, _, h2, _, h5, _⟩
    · simp at h3
    obtain ⟨g', a1, _, _, a5⟩ := old hz (.inl hg : Seen g r)
    rw [← h2] at hl
    rcases I.reads y z e g' _ r _ R u a hy a1 (.inl hs) (a5 hg).1 h1 hR hv hw hl with b | ⟨_, b⟩
    · exact h5 _ b
    · have := not_made (a5 hg).2 (by rw [← hπ, List.append_assoc] at b; exact b)
      rw [conflict_comm, conflict_w] at this; cases this
  · intro q Q r R u a h3 h h' hv hw hl
    rcases org h with ⟨rfl, _⟩ | ⟨r1, Q', rfl, h1, _, h2, _, h5, h6⟩
    · simp at h3
    rw [← h2] at hl
    rcases org h' with ⟨rfl, hr⟩ | ⟨r2, R', rfl, h1', h2', _⟩
    · rw [hr] at hv; cases hv
      exact h6 (I.noloop y e _ r1 P _ hy hs hP h1 (t2 ▸ hl.symm))
    · rcases I.reads y y e e _ _ _ R' u a hy hy (.inl hs) hs h1 h1' (h2'.trans hv) hw hl with b | ⟨b, _⟩
      · exact h5 _ b
      · exact absurd rfl b
  · intro n Q hn; simp at hn
  · intro q Q h3 h
    rcases org h with ⟨rfl, _⟩ | ⟨r1, Q', rfl, h1, _, h2, _⟩
    · simp at h3
    obtain ⟨g, a, b⟩ := I.home y e _ _ hy (.inl hs) h1
    rw [reach_append, hT] at b
    obtain ⟨g', a', a''⟩ := access_some (y := y) (p := p) (k := k) a
    rw [← h2]
    exact ⟨g', a', by rw [a'', b]; simp [Ty.reach]⟩
  · rintro x g n hx hn ⟨q, j, hb, ho, hj, _⟩
    obtain ⟨g', a1, _, _, _, a6⟩ := access_inv hx
    rcases List.mem_append.1 hb with hb | hb
    · split at hb <;> simp at hb
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hb
      have hk := hj rfl
      subst hk
      simp only [access, Option.map_eq_some_iff] at hx
      obtain ⟨_, _, rfl⟩ := hx
      simp only [and_self, ite_true, List.mem_filter, Bool.not_eq_true'] at hn
      rw [overlap_iff.2 ho.symm] at hn
      cases hn.2
    · split at hb <;> try simp at hb
      have hxy : x ≠ y := by intro h; exact (I.src y e ((x, q), j) hy hs hb).1 h
      exact I.nilw x y g' e n hxy a1 hy hs (a6 n hn) ⟨q, j, hb, ho, hj, False.elim⟩
  · intro b hb
    rcases List.mem_append.1 hb with hb | hb
    · split at hb <;> simp at hb
      subst hb; simp [access, hy]
    · split at hb <;> try simp at hb
      simpa [access] using (I.src y e b hy hs hb).2

theorem span_m (I : Inv c s) {y p e P} (hy : c y = some e) (hs : e.spoiled = false) (hP : pt s y (emb p) = some P) :
    e.ty.throughSpan p = true → P.m = .r := by
  intro hsp
  obtain ⟨v, hv⟩ := root_get I hy
  have hP' := hP
  simp only [pt, hv, Option.bind_some] at hP'
  exact span_reads hsp (fun r R h => I.typed y e r R hy (.inl hs) (by simp [pt, hv, h])) hP'

theorem borrow_sound (I : Inv c s) {x k y p c'} (h : check c (.borrow x k y p) = some c') :
    Good c' (step s (.borrow x k y p)) := by
  simp only [check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨e, T⟩, h1, h2⟩ := h
  obtain ⟨P, L, q1, hy, hs, hP, hk, _, q7, _⟩ := access_ok I h1
  have H := held_borrow (nx := s.next + 1) I List.prefix_rfl emb_star (place_reach h1) (span_m I hy hs hP) hy hs hP hk q7
  have I' : Inv (access c y p k) { s with live := ⟨s.next, P.loc, k⟩ :: L, next := s.next + 1 } := by
    refine inv_acc I (by intro x; simp [access]) ?_ (fun t ht => List.mem_cons_of_mem _ (q7 t ht))
    intro x f h
    obtain ⟨e, h1, h2, h3, h4, h5⟩ := access_inv h
    exact ⟨e, h1, h2, h3, fun h => ⟨(h4 h).1, .inr (h4 h).2⟩, h5⟩
  obtain ⟨s', m1, m2⟩ := give I' H h2
  simpa only [Good, step, q1, bind, Res.bind, m1] using m2

/-- §5.6: a view of what is in an optional place. If nothing is, the program stops. -/
theorem bind_sound (I : Inv c s) {x k y p c'} (h : check c (.bind x k y p) = some c') :
    Good c' (step s (.bind x k y p)) := by
  simp only [check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨e, U⟩, h1, h2⟩ := h
  cases U <;> simp only [reduceCtorEq] at h2
  rename_i T
  obtain ⟨P, L, q1, hy, hs, hP, hk, hf, q7, _⟩ := access_ok I h1
  cases hv : P.v <;> rw [hv] at hf <;> simp only [Fits] at hf
  · simp [step, q1, hv, bind, Res.bind, Good]
  rename_i w
  have hP2 : pt s y (emb p ++ [2]) = some { P with loc := (P.loc.1, P.loc.2 ++ [2]), v := w } := by
    rw [pt_append, hP]; simp [follow, next, hv]
  have H := held_borrow (nx := s.next + 1) I (ρ := emb p ++ [2]) (T := T) (P := { P with loc := (P.loc.1, P.loc.2 ++ [2]), v := w }) ⟨[2], rfl⟩ (fun h => emb_star (by simpa using h))
    (by rw [reach_append, place_reach h1]; simp [Ty.reach]) (fun h => (span_m I hy hs hP h : P.m = .r)) hy hs hP2 hk q7
  have I' : Inv (access c y p k) { s with live := ⟨s.next, (P.loc.1, P.loc.2 ++ [2]), k⟩ :: L, next := s.next + 1 } := by
    refine inv_acc I (by intro x; simp [access]) ?_ (fun t ht => List.mem_cons_of_mem _ (q7 t ht))
    intro x f h
    obtain ⟨e, h1, h2, h3, h4, h5⟩ := access_inv h
    exact ⟨e, h1, h2, h3, fun h => ⟨(h4 h).1, .inr (h4 h).2⟩, h5⟩
  obtain ⟨s', m1, m2⟩ := give I' H h2
  simpa only [Good, step, q1, hv, bind, Res.bind, m1] using m2

end Vestra.Stores
