import Vestra.StoresSteps
/-
Step 3, fourth part: copying, borrowing and dropping.
-/
namespace Vestra.Stores
open Vestra (Mode Var conflict set set_self set_ne conflict_comm conflict_w)
variable {c : Env} {s : St}

theorem mode_le {a g : Mode} (h : Mode.min a g = .w) : a = .w := by cases a <;> simp_all [Mode.min]
theorem min_r (g : Mode) : Mode.min .r g = .r := rfl

/-- What is reached through a view that may be copied is only read. -/
theorem copy_reads {q : List Nat} : ∀ {T : Ty} {P Q : Pt}, T.copyable = true →
    (∀ r R, follow s P r = some R → ∃ t, T.reach r = some t ∧ Fits t R.v) →
    follow s P q = some Q → 3 ∈ q → Q.m = .r := by
  induction q with
  | nil => intro T P Q _ _ _ h; simp at h
  | cons n q ih =>
    intro T P Q ct ty h h3
    have h0 := h
    simp only [follow, Option.bind_eq_some_iff] at h
    obtain ⟨R, h1, h2⟩ := h
    obtain ⟨T0, a, b⟩ := ty [] P rfl
    simp [Ty.reach] at a
    subst a
    have nx : ∀ {U : Ty}, (∀ r, T.reach (n :: r) = U.reach r) → ∀ r R', follow s R r = some R' →
        ∃ t, U.reach r = some t ∧ Fits t R'.v := by
      intro U hU r R' hr
      rw [← hU]; exact ty (n :: r) R' (by simp [follow, h1, hr])
    match n with
    | 0 =>
      simp only [next] at h1; split at h1 <;> simp at h1
      rename_i hv; rw [hv] at b; cases T <;> simp [Fits] at b
      simp [Ty.copyable] at ct
      exact ih ct.1 (nx (by intro r; simp [Ty.reach])) h2 (by simpa using h3)
    | 1 =>
      simp only [next] at h1; split at h1 <;> simp at h1
      rename_i hv; rw [hv] at b; cases T <;> simp [Fits] at b
      simp [Ty.copyable] at ct
      exact ih ct.2 (nx (by intro r; simp [Ty.reach])) h2 (by simpa using h3)
    | 2 =>
      simp only [next] at h1; split at h1 <;> simp at h1
      rename_i hv; rw [hv] at b; cases T <;> simp [Fits] at b
      simp [Ty.copyable] at ct
      exact ih ct (nx (by intro r; simp [Ty.reach])) h2 (by simpa using h3)
    | 3 =>
      simp only [next] at h1; split at h1 <;> simp at h1
      rename_i t a hv
      obtain ⟨w, hw, rfl⟩ := h1
      rw [hv] at b; cases T <;> simp [Fits] at b
      simp [Ty.copyable] at ct
      obtain ⟨_, g, _, _, k, _⟩ := sim (by rfl : _ = Pt.v _) h2
      rw [k, ← b, ct]
      cases P.m <;> rfl
    | n + 4 => simp [next] at h1

/-! ## What the checker and the invariant say of a place -/

theorem reach_at {p : Path} : ∀ {T U : Ty} {m}, T.at_ p = some (U, m) → T.reach (emb p) = some U := by
  induction p with
  | nil => intro T U m h; cases T <;> simp_all [Ty.at_, emb, Ty.reach]
  | cons a p ih =>
    intro T U m h
    cases a <;> cases T <;> simp [Ty.at_] at h
    · simpa [emb, Ty.reach, Step.num] using ih h
    · simpa [emb, Ty.reach, Step.num] using ih h
    · obtain ⟨m', b, h, rfl, rfl⟩ := h
      simpa [emb, Ty.reach, Step.num] using ih h

theorem place_reach {y p k e T} (h : place c y p k = some (e, T)) : e.ty.reach (emb p) = some T := by
  simp only [place] at h
  split at h <;> try simp at h
  split at h <;> try simp at h
  rename_i hT
  obtain ⟨_, rfl, rfl⟩ := h
  exact reach_at hT

/-- The way out of a reached point is the rest of the way. -/
theorem pt_split {y p q P Q} (hP : pt s y p = some P) (h : pt s y (p ++ q) = some Q) : follow s P q = some Q := by
  rwa [pt_append, hP] at h
theorem pt_join {y p q P Q} (hP : pt s y p = some P) (h : follow s P q = some Q) : pt s y (p ++ q) = some Q := by
  rw [pt_append, hP]; exact h

theorem along_shift {p a b : List Nat} : Along (p ++ a) (p ++ b) ↔ Along a b := by
  simp [Along, List.prefix_append_right_inj]

theorem along_left {p a b : List Nat} (h : Along a (p ++ b)) : Along a p := by
  rcases h with h | h
  · exact List.prefix_or_prefix_of_prefix h (List.prefix_append p b)
  · exact .inr ((List.prefix_append p b).trans h)

/-- An access to `y.p` that leaves `z` unspoiled: `z` was not made from there. -/
theorem not_made {f y p q m k up} (h : hit f y p k = false) (hn : Names f y (emb p ++ q) m up) :
    conflict k m = false := by
  obtain ⟨r, j, h1, h2, h3, _⟩ := hn
  exact not_hit (up := False) h ⟨r, j, h1, along_left h2, h3, False.elim⟩

theorem last_mem (I : Inv c s) {y e q Q i} (hy : c y = some e) (hs : e.spoiled = false)
    (hQ : pt s y q = some Q) (hi : Q.last = some i) : i ∈ Q.thr := by
  have go : ∀ (q r : List Nat) (P : Pt), pt s y r = some P → (∀ i, P.last = some i → i ∈ P.thr) →
      follow s P q = some Q → ∀ i, Q.last = some i → i ∈ Q.thr := by
    intro q
    induction q with
    | nil => intro r P _ hg h; simp [follow] at h; subst h; exact hg
    | cons n q ih =>
      intro r P hP hg h
      simp only [follow, Option.bind_eq_some_iff] at h
      obtain ⟨R, h1, h2⟩ := h
      refine ih (r ++ [n]) R (by rw [pt_append, hP]; simp [follow, h1]) ?_ h2
      match n with
      | 0 | 1 | 2 =>
        simp only [next] at h1; split at h1 <;> simp at h1
        subst h1; exact hg
      | 3 =>
        simp only [next] at h1; split at h1 <;> simp at h1
        rename_i t a hv
        obtain ⟨w, _, rfl⟩ := h1
        intro i hi; simp at hi; subst hi
        exact (I.live y e r P t a hy hs hP hv).2.1
      | n + 4 => simp [next] at h1
  have hQ' := hQ
  simp only [pt, Option.bind_eq_some_iff] at hQ'
  obtain ⟨v, hv, h⟩ := hQ'
  exact go q [] _ (by simp [pt, hv]; rfl) (by simp) h i hi

theorem root_get {y e} (I : Inv c s) (hy : c y = some e) : ∃ v, s.store y = some v := by
  have hd := I.dom y
  rw [hy] at hd
  exact Option.isSome_iff_exists.1 hd.symm

theorem access_some {x g y p k} (h : c x = some g) : ∃ g', access c y p k x = some g' ∧ g'.ty = g.ty := by
  simp [access, h]

theorem At_live {L n x p l} : At { s with live := L, next := n } x p l ↔ At s x p l := by
  simp only [At, pt_live]

/-! ## Copy -/

def nilsAt (ns : List Path) (p : Path) : List Path :=
  ns.filterMap fun n => if p.isPrefixOf n then some (n.drop p.length) else none

theorem mem_nilsAt {ns p n} (h : n ∈ nilsAt ns p) : p ++ n ∈ ns := by
  simp only [nilsAt, List.mem_filterMap] at h
  obtain ⟨m, h1, h2⟩ := h
  split at h2 <;> simp at h2
  rename_i hp
  rw [List.isPrefixOf_iff_prefix] at hp
  obtain ⟨r, rfl⟩ := hp
  simp at h2
  subst h2
  exact h1

theorem held_copy (I : Inv c s) {y p e T P L} (hpl : place c y p .r = some (e, T)) (ct : T.copyable = true)
    (hy : c y = some e) (hs : e.spoiled = false) (hP : pt s y (emb p) = some P)
    (keep : ∀ t, Needed c s y p .r t → t ∈ L) :
    Held (access c y p .r) { s with live := L } P.v ⟨T, e.bound, false, nilsAt e.nils p⟩ := by
  have hT := place_reach hpl
  have ty : ∀ r R, follow s P r = some R → ∃ t, T.reach r = some t ∧ Fits t R.v := by
    intro r R h
    have := I.typed y e _ R hy (.inl hs) (pt_join hP h)
    rwa [reach_append, hT] at this
  -- a point of the copy is a point of the original
  have org : ∀ {q Q}, hp { s with live := L } P.v q = some Q →
      ∃ Q', pt s y (emb p ++ q) = some Q' ∧ Q'.v = Q.v ∧ (3 ∈ q → Q' = Q ∧ Q.m = .r) := by
    intro q Q h
    rw [hp_live (n := s.next)] at h
    obtain ⟨Q', g, h1, h2, h3, h4, h5⟩ := sim (P' := P) (by rfl) h
    refine ⟨Q', pt_join hP h1, h2, fun h3' => ?_⟩
    have m1 := copy_reads ct ty h1 h3'
    have m2 : Q.m = .r := by
      refine copy_reads (T := T) ct ?_ h h3'
      intro r R hr
      obtain ⟨R', _, k1, k2, _⟩ := sim (P' := P) (by rfl) hr
      rw [← k2]; exact ty r R' k1
    obtain ⟨a, b, d⟩ := h5 h3'
    refine ⟨?_, m2⟩
    cases Q; cases Q'; simp_all
  have old : ∀ {z g r}, access c y p .r z = some g → Seen g r →
      ∃ g', c z = some g' ∧ g.ty = g'.ty ∧ g.bound = g'.bound ∧ Seen g' r ∧
        (g.spoiled = false → g'.spoiled = false ∧ hit g' y p .r = false) ∧ ∀ n ∈ g.nils, n ∈ g'.nils := by
    intro z g r h hg
    obtain ⟨g', a, b, d, h4, h5⟩ := access_inv h
    exact ⟨g', a, b, d, hg.imp (fun h => (h4 h).1) id, h4, h5⟩
  constructor
  · intro q Q h
    obtain ⟨Q', h1, h2, _⟩ := org h
    rw [← h2]; exact ty q Q' (pt_split hP h1)
  · intro q Q t a h hv
    obtain ⟨Q', h1, h2, _⟩ := org h
    exact ⟨keep t ⟨y, e, _, Q', a, hy, hs, .inl rfl, h1, h2.trans hv⟩, (I.live y e _ Q' t a hy hs h1 (h2.trans hv)).2⟩
  · intro q Q z g r R h3 h hz hg hR hl hc
    obtain ⟨Q', h1, _, h2⟩ := org h
    obtain ⟨rfl, hm⟩ := h2 h3
    obtain ⟨g', a1, _, _, a4, a5, _⟩ := old hz hg
    rw [pt_live] at hR
    have hRm : R.m = .w := by rw [hm] at hc; cases h : R.m <;> simp_all [conflict]
    by_cases hzy : z = y
    · -- within `y`, one way would lead on from the other, and both would read or both write
      exfalso
      subst hzy
      rw [hy] at a1; cases a1
      have hs' : e.spoiled = false := hs
      have eq : ∀ {A B : Pt} {a b}, pt s z a = some A → pt s z (a ++ b) = some B → 3 ∉ b → A.m = B.m := by
        intro A B a b hA hB h3
        exact (flat (pt_split hA hB) h3).2.2.2.symm
      rcases I.apart z e _ _ _ R hy hs' h1 hR hl hc with ⟨u, hu⟩ | ⟨u, hu⟩
      · subst hu
        have := eq h1 hR (I.noloop z e _ u _ R hy hs' h1 hR hl)
        rw [hm, hRm] at this; cases this
      · rw [← hu] at h1
        have := eq hR h1 (I.noloop z e _ u R _ hy hs' hR h1 hl.symm)
        rw [hm, hRm] at this; cases this
    · rcases I.rel y z e g' _ r _ R (Ne.symm hzy) hy a1 (.inl hs) a4 h1 hR hl hc with ⟨b1, b2, _⟩ | ⟨b1, b2, b3⟩
      · exfalso
        rcases hg with hg | hg
        · have := not_made (a5 hg).2 b1
          rw [hRm] at this; cases this
        · obtain ⟨i, hi⟩ := pt_last h1 (by simp [h3])
          have := b2 i hi
          rw [(pt_flat hR hg).2.1] at this; simp at this
      · exact ⟨b1, b2, fun h => ⟨At_live.2 (b3 h).1, (b3 h).2⟩⟩
  · intro q r Q R h3 h4 h h' hl hc
    obtain ⟨Q', h1, _, h2⟩ := org h
    obtain ⟨R', h1', _, h2'⟩ := org h'
    obtain ⟨rfl, _⟩ := h2 h3
    obtain ⟨rfl, _⟩ := h2' h4
    exact along_shift.1 (I.apart y e _ _ _ _ hy hs h1 h1' hl hc)
  · intro q r Q R h3 h h' hl
    obtain ⟨Q', h1, _, h2⟩ := org h
    obtain ⟨R', h1', _, h2'⟩ := org h'
    obtain ⟨rfl, _⟩ := h2 h3
    obtain ⟨rfl, _⟩ := h2' (by simp [h3])
    exact I.noloop y e (emb p ++ q) r _ _ hy hs h1 (by simpa using h1') hl
  · intro q Q t a z g r R h hv hw hz hg hR hl
    obtain ⟨Q', h1, h2, _⟩ := org h
    obtain ⟨g', a1, _, _, a4, _⟩ := old hz hg
    rw [pt_live] at hR
    exact (I.reads z y g' e r _ R Q' t a a1 hy a4 hs hR h1 (h2.trans hv) hw hl).imp id (·.2)
  · intro q Q z g r R t a h3 h hz hg hR hv hw hl
    obtain ⟨Q', h1, _, h2⟩ := org h
    obtain ⟨rfl, _⟩ := h2 h3
    obtain ⟨g', a1, _, _, _, a5, _⟩ := old hz (.inl hg : Seen g r)
    rw [pt_live] at hR
    rcases I.reads y z e g' _ r _ R t a hy a1 (.inl hs) (a5 hg).1 h1 hR hv hw hl with b | ⟨_, b⟩
    · exact b
    · have := not_made (a5 hg).2 b
      cases this
  · intro q Q r R t a h3 h h' hv hw hl
    obtain ⟨Q', h1, _, h2⟩ := org h
    obtain ⟨R', h1', h2', _⟩ := org h'
    obtain ⟨rfl, _⟩ := h2 h3
    rcases I.reads y y e e _ _ _ R' t a hy hy (.inl hs) hs h1 h1' (h2'.trans hv) hw hl with b | ⟨b, _⟩
    · exact b
    · exact absurd rfl b
  · intro n Q hn h
    obtain ⟨Q', h1, h2, _⟩ := org h
    rw [← h2]
    exact I.nils y e _ Q' hy (mem_nilsAt hn) (.inl hs) (emb_append p n ▸ h1)
  · intro q Q h3 h
    obtain ⟨Q', h1, _, h2⟩ := org h
    obtain ⟨rfl, _⟩ := h2 h3
    obtain ⟨g, a, b⟩ := I.home y e _ _ hy (.inl hs) h1
    rw [reach_append, hT] at b
    obtain ⟨g', a', a''⟩ := access_some (y := y) (p := p) (k := .r) a
    exact ⟨g', a', by rw [a'']; exact b⟩
  · intro x g n hx hn hN
    obtain ⟨g', a1, _, _, _, a6⟩ := access_inv hx
    have hN' : Names e x (emb n) .w False := hN
    have hxy : x ≠ y := by
      rintro rfl
      obtain ⟨q, j, hb, _⟩ := hN'
      exact (I.src x e _ hy hs hb).1 rfl
    exact I.nilw x y g' e n hxy a1 hy hs (a6 n hn) hN'
  · intro b hb
    simpa [access] using (I.src y e b hy hs hb).2

theorem copy_sound (I : Inv c s) {x y p c'} (h : check c (.copy x y p) = some c') :
    Good c' (step s (.copy x y p)) := by
  simp only [check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨e, T⟩, h1, h2⟩ := h
  simp only at h2
  split at h2
  case isFalse => cases h2
  rename_i ct
  obtain ⟨P, L, q1, hy, hs, hP, _, _, q7, _⟩ := access_ok I h1
  have H := (held_copy I h1 ct hy hs hP q7).trim
  obtain ⟨s', m1, m2⟩ := give (inv_access I q7) H h2
  simpa only [Good, step, q1, bind, Res.bind, m1] using m2

/-! ## Drop -/

theorem no_leak_plain : ∀ {v : Val} {T : Ty}, T.linear = false →
    (∀ q R, 3 ∉ q → hp s v q = some R → ∃ t, T.reach q = some t ∧ Fits t R.v) → v.leaks = false := by
  intro v
  induction v with
  | int | nil | view => intros; rfl
  | lin =>
    intro T hT h
    obtain ⟨t, a, b⟩ := h [] _ (by simp) rfl
    simp [Ty.reach] at a; subst a
    cases T <;> simp_all [Fits, root, Ty.linear]
  | some_ v ih =>
    intro T hT h
    obtain ⟨t, a, b⟩ := h [] _ (by simp) rfl
    simp [Ty.reach] at a; subst a
    cases T <;> simp [Fits, root] at b
    simp [Ty.linear] at hT
    exact ih hT (fun q R h3 hq => by
      obtain ⟨R', k1, k2, _⟩ := in_some hq
      have := h _ R' (by simpa using h3) k1; rw [k2] at this; simpa [Ty.reach] using this)
  | pair v w ih1 ih2 =>
    intro T hT h
    obtain ⟨t, a, b⟩ := h [] _ (by simp) rfl
    simp [Ty.reach] at a; subst a
    cases T <;> simp [Fits, root] at b
    simp [Ty.linear] at hT
    simp only [Val.leaks, Bool.or_eq_false_iff]
    exact ⟨ih1 hT.1 (fun q R h3 hq => by
        obtain ⟨R', k1, k2, _⟩ := in_pair0 (w := w) hq
        have := h _ R' (by simpa using h3) k1; rw [k2] at this; simpa [Ty.reach] using this),
      ih2 hT.2 (fun q R h3 hq => by
        obtain ⟨R', k1, k2, _⟩ := in_pair1 (v := v) hq
        have := h _ R' (by simpa using h3) k1; rw [k2] at this; simpa [Ty.reach] using this)⟩

/-- **Nothing linear is lost** where the checker says that it is all known to be nil. -/
theorem no_leak {ns : List Path} : ∀ {v : Val} {T : Ty} {p : Path}, consumed ns p T = true →
    (∀ q R, 3 ∉ q → hp s v q = some R → ∃ t, T.reach q = some t ∧ Fits t R.v) →
    (∀ q R, 3 ∉ emb q → p ++ q ∈ ns → hp s v (emb q) = some R → R.v = .nil) → v.leaks = false := by
  intro v
  induction v with
  | int | nil | view => intros; rfl
  | lin =>
    intro T p hc h _
    obtain ⟨t, a, b⟩ := h [] _ (by simp) rfl
    simp [Ty.reach] at a; subst a
    cases T <;> simp_all [Fits, root, consumed]
  | some_ v _ =>
    intro T p hc h hn
    obtain ⟨t, a, b⟩ := h [] _ (by simp) rfl
    simp [Ty.reach] at a; subst a
    cases T <;> simp [Fits, root] at b
    rename_i A
    simp only [consumed, Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hc
    rcases hc with hc | hc
    · exact no_leak_plain (T := .opt A) (by simpa [Ty.linear] using hc) h
    · have := hn [] _ (by simp [emb]) (by simpa using hc) (by simp [emb]; rfl)
      simp [root] at this
  | pair v w ih1 ih2 =>
    intro T p hc h hn
    obtain ⟨t, a, b⟩ := h [] _ (by simp) rfl
    simp [Ty.reach] at a; subst a
    cases T <;> simp [Fits, root] at b
    simp only [consumed, Bool.and_eq_true] at hc
    simp only [Val.leaks, Bool.or_eq_false_iff]
    constructor
    · refine ih1 hc.1 (fun q R h3 hq => ?_) (fun q R h3 hq hR => ?_)
      · obtain ⟨R', k1, k2, _⟩ := in_pair0 (w := w) hq
        have := h _ R' (by simpa using h3) k1; rw [k2] at this; simpa [Ty.reach] using this
      · obtain ⟨R', k1, k2, _⟩ := in_pair0 (w := w) hR
        rw [← k2]; exact hn (.fst :: q) R' (by simpa [emb, Step.num] using h3) (by simpa using hq) (by simpa [emb, Step.num] using k1)
    · refine ih2 hc.2 (fun q R h3 hq => ?_) (fun q R h3 hq hR => ?_)
      · obtain ⟨R', k1, k2, _⟩ := in_pair1 (v := v) hq
        have := h _ R' (by simpa using h3) k1; rw [k2] at this; simpa [Ty.reach] using this
      · obtain ⟨R', k1, k2, _⟩ := in_pair1 (v := v) hR
        rw [← k2]; exact hn (.snd :: q) R' (by simpa [emb, Step.num] using h3) (by simpa using hq) (by simpa [emb, Step.num] using k1)

end Vestra.Stores
