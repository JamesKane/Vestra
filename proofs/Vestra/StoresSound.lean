import Vestra.StoresPut
/-
Step 3, last part: `take`, `put` and `store`, and the theorem.
-/
namespace Vestra.Stores
open Vestra (Mode conflict conflict_comm conflict_w)
variable {c : Env} {s : St}

/-! ## An access while a value is held -/

theorem walk_mono {s s' : St} (le : ∀ l w, s.get l = some w → s'.get l = some w) {p : Path} :
    ∀ {l thr m L r}, walk s l thr m p L = some r → walk s' l thr m p L = some r := by
  induction p with
  | nil => intro l thr m L r h; exact h
  | cons a p ih =>
    intro l thr m L r h
    cases a with
    | fst => exact ih h
    | snd => exact ih h
    | star =>
      simp only [walk] at h ⊢
      cases hg : s.get l with
      | none => rw [hg] at h; simp at h
      | some u =>
        rw [hg] at h
        rw [le _ _ hg]
        cases u <;> simp at h ⊢
        exact ⟨h.1, ih h.2⟩

theorem at_mono {s s' : St} (le : ∀ l w, s.get l = some w → s'.get l = some w) (hl : s'.live = s.live)
    {y p k L l thr v} (h : at_ s y p k = .ok ({ s with live := L }, l, thr, v)) :
    at_ s' y p k = .ok ({ s' with live := L }, l, thr, v) := by
  simp only [at_] at h ⊢
  rw [hl]
  cases hw : walk s (y, []) [] .w p s.live with
  | none => rw [hw] at h; simp at h
  | some r =>
    obtain ⟨l', thr', m', L'⟩ := r
    rw [walk_mono le hw]
    rw [hw] at h
    simp only at h ⊢
    cases hg : s.get l' with
    | none => rw [hg] at h; simp at h
    | some u =>
      rw [hg] at h
      rw [le _ _ hg]
      simp only at h ⊢
      split at h
      · cases h
      · rename_i hn
        rw [ite_eq_right hn]
        injection h with h
        simp only [Prod.mk.injEq, St.mk.injEq] at h
        obtain ⟨⟨_, h1, _⟩, h2, h3, h4⟩ := h
        rw [h1, h2, h3, h4]

theorem add_le {z v} (hz : s.store z = none) : ∀ l w, s.get l = some w → (s.add z v).get l = some w := by
  intro l w h
  have : l.1 ≠ z := by intro hl; simp [St.get, hl, hz] at h
  simpa [St.get, St.add, set, this] using h

theorem store_none (I : Inv c s) {z} (hz : c z = none) : s.store z = none := by
  have := I.dom z; rw [hz] at this; simpa using this.symm

/-- A held value is not touched by an access that it has nothing to do with. `z` is where it was. -/
theorem held_access (I : Inv c s) {w f z y p e T L l thr v} (H : Held c s w f) (hz : c z = none) (q : Quiet c z)
    (hf : f.spoiled = false) (hpl : place c y p .w = some (e, T)) (hh : hit f y p .w = false)
    (ha : at_ s y p .w = .ok ({ s with live := L }, l, thr, v)) :
    Held (access c y p .w) { s with live := L } w f := by
  have hy : c y = some e := (access_ok I hpl).choose_spec.choose_spec.2.1
  have yz : y ≠ z := by rintro rfl; rw [hz] at hy; cases hy
  have sz := store_none I hz
  have I1 := inv_new I H hz
  have hpl1 : place (set c z (some f)) y p .w = some (e, T) := by
    simpa only [place, set_ne _ _ yz] using hpl
  obtain ⟨P, L', q1, _, _, _, _, _, q7, _⟩ := access_ok I1 hpl1
  have ha' := at_mono (s' := s.add z w) (add_le sz) rfl ha
  rw [ha'] at q1
  injection q1 with q1
  simp only [Prod.mk.injEq, St.mk.injEq] at q1
  obtain ⟨⟨_, rfl, _⟩, _⟩ := q1
  let c1 := set (access c y p .w) z (some f)
  have I2 : Inv c1 { s.add z w with live := L } := by
    refine inv_acc (n := s.next) I1 ?_ ?_ q7
    · intro x
      by_cases hx : x = z
      · subst hx; simp [c1]
      · simp [c1, set, hx, access]
    · intro x f' h
      by_cases hx : x = z
      · subst hx; simp [c1] at h; subst h
        exact ⟨f, by simp, rfl, rfl, fun h => ⟨h, .inr hh⟩, fun _ h => h⟩
      · simp only [c1, set, hx, ite_false] at h
        obtain ⟨e', a, b, d, k, n⟩ := access_inv h
        exact ⟨e', by simp [set, hx, a], b, d, fun h => ⟨(k h).1, .inr (k h).2⟩, n⟩
  have q2 : Quiet c1 z := by
    intro x g hx h hs
    simp only [c1, set, hx, ite_false] at h
    obtain ⟨e', a, _, d, k, _⟩ := access_inv h
    have := q x e' hx a (k hs).1
    simpa [hit, d] using this
  have := (take_pure (v := w) I2 q2 (e := f) (by simp [c1]) hf (by simp [St.add])).2
  have e1 : set c1 z none = access c y p .w := by
    simp only [c1, set_set]; exact set_same (by simp [access, hz])
  have e2 : St.drop { s.add z w with live := L } z = { s with live := L } := by
    simp only [St.drop, St.add, set_set, set_same sz]
  rwa [e1, e2] at this

/-! ## The checker's state after a store -/

/-- As `spread`, but only where the store may arrive. -/
def spreadW (c : Env) (e : Ent) (y : Var) (p : Path) (b : List (Src × Mode)) : Env := fun d =>
  (c d).map fun f => if isDestW e y p d && f.ty.views then { f with bound := f.bound ++ b } else f

/-- The ways to say what is known after a value with bound `b` is stored. The checker of step 3 uses the first two. -/
def Spreads (c1 : Env) (e : Ent) (y : Var) (p : Path) (T : Ty) (b : List (Src × Mode)) (c2 : Env) : Prop :=
  (T.views = true ∧ spread c1 e y p b = some c2) ∨ (T.views = false ∧ c2 = c1) ∨
    (c2 = spreadW c1 e y p b ∧ ∀ a ∈ b, ∀ f, c1 a.1.1 = some f → f.ty.views = true → isDestW e y p a.1.1 = false)

/-- `c1` is the state after the access, `c'` what the checker makes of it. -/
theorem mk_put {c1 c2 : Env} {s1 : St} {y p e e1 P T w g} (I : Inv c1 s1) (hy : c1 y = some e1) (hs : e1.spoiled = false)
    (he : e1.bound = e.bound) (hP : pt s1 y (emb p) = some P) (hm : P.m = .w) (hT : e1.ty.reach (emb p) = some T)
    (quiet : ∀ z f, z ≠ y → c1 z = some f → f.spoiled = false → hit f y p .w = false)
    (W : Held c1 s1 w g) (gT : g.ty = T) (gq : hit g y p .w = false)
    (nl : ∀ n ∈ e1.nils, ¬ Along (emb n) (emb p))
    (sp : Spreads c1 e y p T g.bound c2) :
    Put c1 s1 (addNils c2 y (g.nils.map (p ++ ·))) y p e1 P T w g := by
  have dq : ∀ z, isDestW e1 y p z = isDestW e y p z := by intro z; simp [isDestW, he]
  -- what became of each entry
  have key : ∀ z, (c2 z).isSome = (c1 z).isSome ∧ ∀ f2, c2 z = some f2 → ∃ f, c1 z = some f ∧ f2.ty = f.ty ∧
      f2.spoiled = f.spoiled ∧ f2.nils = f.nils ∧ (∀ b ∈ f.bound, b ∈ f2.bound) ∧
      (∀ b ∈ f2.bound, b ∈ f.bound ∨ b ∈ g.bound ∧ b.1.1 ≠ z) ∧
      (T.views = true → f.ty.views = true → isDestW e1 y p z = true → ∀ b ∈ g.bound, b ∈ f2.bound ∧ b.1.1 ≠ z) := by
    intro z
    rcases sp with ⟨hv, h⟩ | ⟨hv, rfl⟩ | ⟨rfl, hn⟩
    · simp only [spread] at h
      split at h
      · cases h
      · rename_i hn
        injection h with h
        subst h
        refine ⟨by simp, fun f2 h2 => ?_⟩
        simp only [Option.map_eq_some_iff] at h2
        obtain ⟨f, hf, h2⟩ := h2
        have ne : isDest e y p z = true → f.ty.views = true → ∀ b ∈ g.bound, b.1.1 ≠ z := by
          intro h1 h3 b hb h4
          apply hn
          simp only [List.any_eq_true]
          exact ⟨b, hb, by simp [h4, h1, hf, h3]⟩
        split at h2
        · rename_i hd
          simp [hf] at hd
          subst h2
          refine ⟨f, hf, rfl, rfl, rfl, fun b hb => List.mem_append_left _ hb, fun b hb => ?_, fun _ _ _ b hb =>
            ⟨List.mem_append_right _ hb, ne hd.1 hd.2 b hb⟩⟩
          exact (List.mem_append.1 hb).imp id (fun hb => ⟨hb, ne hd.1 hd.2 b hb⟩)
        · rename_i hd
          subst h2
          refine ⟨f, hf, rfl, rfl, rfl, fun _ h => h, fun _ h => .inl h, fun _ h1 h2 => absurd ?_ hd⟩
          simp [hf, h1, isDestW.dest (e := e) (by rw [← dq]; exact h2)]
    · exact ⟨rfl, fun f2 h2 => ⟨f2, h2, rfl, rfl, rfl, fun _ h => h, fun _ h => .inl h,
        fun h => by rw [hv] at h; cases h⟩⟩
    · refine ⟨by simp [spreadW], fun f2 h2 => ?_⟩
      simp only [spreadW, Option.map_eq_some_iff] at h2
      obtain ⟨f, hf, h2⟩ := h2
      have ne : isDestW e y p z = true → f.ty.views = true → ∀ b ∈ g.bound, b.1.1 ≠ z := by
        intro h1 h3 b hb h4
        have := hn b hb f (h4 ▸ hf) h3
        rw [h4, h1] at this; cases this
      split at h2
      · rename_i hd
        simp only [Bool.and_eq_true] at hd
        subst h2
        exact ⟨f, hf, rfl, rfl, rfl, fun b hb => List.mem_append_left _ hb, fun b hb =>
          (List.mem_append.1 hb).imp id (fun hb => ⟨hb, ne hd.1 hd.2 b hb⟩), fun _ _ _ b hb =>
          ⟨List.mem_append_right _ hb, ne hd.1 hd.2 b hb⟩⟩
      · rename_i hd
        subst h2
        refine ⟨f, hf, rfl, rfl, rfl, fun _ h => h, fun _ h => .inl h, fun _ h1 h2 => absurd ?_ hd⟩
        simp [h1, ← dq, h2]
  refine ⟨I, hy, hs, hP, hm, hT, quiet, W, gT, gq, ?_, ?_⟩
  · intro x; rw [← (key x).1]; simp [addNils]
  · intro z f' h
    simp only [addNils, Option.map_eq_some_iff] at h
    obtain ⟨f2, h2, h⟩ := h
    obtain ⟨f, a, b, d, n, k⟩ := (key z).2 f2 h2
    split at h
    · rename_i hz
      subst h
      subst hz
      rw [hy] at a; cases a
      refine ⟨e1, hy, b, d, k.1, k.2.1, k.2.2, fun m hm => ?_⟩
      rcases List.mem_append.1 hm with hm | hm
      · rw [n] at hm; exact .inl ⟨hm, fun _ => nl m hm⟩
      · obtain ⟨n', h1, rfl⟩ := List.mem_map.1 hm
        exact .inr ⟨rfl, n', rfl, h1⟩
    · rename_i hz
      subst h
      exact ⟨f, a, b, d, k.1, k.2.1, k.2.2, fun m hm => .inl ⟨n ▸ hm, fun h => absurd h hz⟩⟩

/-- What the checker knows of `y` after it has written to `y.p`. -/
theorem after (I : Inv c s) {y e p} (hy : c y = some e) (hs : e.spoiled = false) :
    ∃ e1, access c y p .w y = some e1 ∧ e1.spoiled = false ∧ e1.bound = e.bound ∧ e1.ty = e.ty ∧
      ∀ n ∈ e1.nils, ¬ Along (emb n) (emb p) := by
  have : hit e y p .w = false := by
    simp only [hit, List.any_eq_false]
    intro b hb h
    simp at h
    exact (I.src y e b hy hs hb).1 h.1.1
  refine ⟨⟨e.ty, e.bound, e.spoiled || hit e y p .w, e.nils.filter (fun n => !overlap n p)⟩, by simp [access, hy],
    by simp [hs, this], rfl, rfl, ?_⟩
  intro n hn ha
  simp only [List.mem_filter, Bool.not_eq_true'] at hn
  rw [overlap_iff.2 ha] at hn
  cases hn.2

theorem after_quiet {y p} : ∀ z f, z ≠ y → access c y p .w z = some f → f.spoiled = false → hit f y p .w = false := by
  intro z f _ h hs
  obtain ⟨g, _, _, b, d, _⟩ := access_inv h
  simpa [hit, b] using (d hs).2

theorem addNils_nil {y} : addNils c y [] = c := by
  funext d
  simp only [addNils]
  cases c d with
  | none => rfl
  | some f => cases f; simp

theorem spread_nil {e y p} : spread c e y p [] = some c := by
  simp only [spread, List.any_nil, Bool.false_eq_true, ite_false, Option.some.injEq]
  funext d
  have : ∀ (b : Bool) (o : Option Ent), (o.map fun f => if b = true then { f with bound := f.bound ++ [] } else f) = o := by
    intro b o
    cases o with
    | none => rfl
    | some f => cases f; cases b <;> simp
  exact this _ _

/-! ## Take -/

/-- What was in a place that is now nil is held, and has nothing to do with the rest. -/
theorem Put.held_out {c' y p e P T g} (H : Put c s c' y p e P T .nil g) :
    Held c' (s.put P.loc .nil) P.v ⟨T, e.bound, false, []⟩ := by
  have tl : ∀ {q R t a}, follow s P q = some R → R.v = .view t a → (s.put P.loc .nil).get t.loc = s.get t.loc := by
    intro q R t a hR hv
    have h1 := pt_join H.hP hR
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (H.I.live y e _ R t a H.hy H.hs h1 hv).2.2
    have h2 := target h1 hv hu
    rw [List.append_assoc] at h2
    exact get_off (fun hl => H.I.noloop y e _ _ P _ H.hy H.hs H.hP h2 hl (by simp))
  have org : ∀ {q Q}, hp (s.put P.loc .nil) P.v q = some Q →
      ∃ Q', pt s y (emb p ++ q) = some Q' ∧ Q'.v = Q.v ∧ (3 ∈ q → Q' = Q) := by
    intro q Q h
    obtain ⟨Q', h1, h2, h3⟩ := sim_eq (P' := P) (by rfl) (by rw [H.hm]; rfl) h
    rw [follow_eq (fun q R t a _ hR hv => tl hR hv)] at h1
    exact ⟨Q', pt_join H.hP h1, h2, h3⟩
  have off : ∀ {q Q}, 3 ∈ q → pt s y (emb p ++ q) = some Q → ¬ Near P.loc Q.loc := fun h3 hQ hl =>
    H.I.noloop y e _ _ P _ H.hy H.hs H.hP hQ hl h3
  have ent : ∀ {z f'}, c' z = some f' → ∃ f, c z = some f ∧ f'.ty = f.ty ∧ (∀ q, Seen f' q → Seen f q) ∧
      f'.spoiled = f.spoiled := by
    intro z f' h
    obtain ⟨f, a, b, d, _⟩ := H.ent z f' h
    exact ⟨f, a, b, fun q h => h.imp (fun h => d ▸ h) id, d⟩
  constructor
  · intro q Q h
    obtain ⟨Q', h1, h2, _⟩ := org h
    have := H.I.typed y e _ Q' H.hy (.inl H.hs) h1
    rw [reach_append, H.hT] at this
    rw [← h2]; exact this
  · intro q Q t a h hv
    obtain ⟨Q', h1, h2, _⟩ := org h
    have hv' := h2.trans hv
    obtain ⟨a1, a2, a3⟩ := H.I.live y e _ Q' t a H.hy H.hs h1 hv'
    exact ⟨a1, a2, by rw [tl (pt_split H.hP h1) hv']; exact a3⟩
  · intro q Q z f' r R' h3 h hz hf hR' hl hc
    obtain ⟨Q', h1, _, h2⟩ := org h
    obtain rfl := h2 h3
    obtain ⟨f, a, _, d, _⟩ := ent hz
    have hR2 := hR'
    cases H.now a r R' (d r hf) hR' with
    | new σ r' S W hq hS hl' hS' hW hv hm own far =>
      exfalso
      obtain ⟨rfl, _⟩ := leaf_pt hW (by simp)
      rw [(own (by simp)).1] at hl
      exact off h3 h1 (by simpa using hl.symm)
    | old R nu hR x1 x2 x3 x4 _ =>
      rw [x1] at hl
      rw [x4] at hc
      by_cases hzy : z = y
      · exfalso
        subst hzy
        rw [H.hy] at a; cases a
        rcases H.I.apart z e _ r _ R H.hy H.hs h1 hR hl hc with h | ⟨x, hx⟩
        · exact nu ⟨_, P, (List.prefix_append _ _).trans h, H.hP, rfl⟩
        · rcases prefix_total ⟨x, hx⟩ (List.prefix_append (emb p) q) with h | h
          · obtain ⟨x', hx'⟩ := h
            have : x = x' ++ q := by
              rw [← hx', List.append_assoc] at hx; exact List.append_cancel_left hx
            subst this
            exact H.I.noloop z e r (x' ++ q) R _ H.hy H.hs hR (by rw [hx]; exact h1) hl.symm (by simp [h3])
          · exact nu ⟨_, P, h, H.hP, rfl⟩
      · rcases H.I.rel y z e f _ r _ R (Ne.symm hzy) H.hy a (.inl H.hs) (d r hf) h1 hR hl hc with ⟨b1, b2, _⟩ | ⟨b1, b2, b3⟩
        · exfalso
          rcases d r hf with hf | hf
          · have := not_made (H.quiet z f hzy a hf) b1
            rw [conflict_w] at this; cases this
          · obtain ⟨i, hi⟩ := pt_last h1 (by simp [h3])
            have := b2 i hi
            rw [(pt_flat hR hf).2.1] at this; simp at this
        · refine ⟨by rw [x1]; exact b1, by rw [x3]; exact b2, fun h => ?_⟩
          rw [x1] at h
          rw [x4]
          exact ⟨H.at_old a (d r hf) hR2 nu (b3 h).1, (b3 h).2⟩
  · intro q r Q R h3 h4 h h' hl hc
    obtain ⟨Q', h1, _, h2⟩ := org h
    obtain ⟨R', h1', _, h2'⟩ := org h'
    obtain rfl := h2 h3
    obtain rfl := h2' h4
    exact along_shift.1 (H.I.apart y e _ _ _ _ H.hy H.hs h1 h1' hl hc)
  · intro q r Q R h3 h h' hl
    obtain ⟨Q', h1, _, h2⟩ := org h
    obtain ⟨R', h1', _, h2'⟩ := org h'
    obtain rfl := h2 h3
    obtain rfl := h2' (by simp [h3])
    exact H.I.noloop y e (emb p ++ q) r _ _ H.hy H.hs h1 (by simpa using h1') hl
  · intro q Q t k z f' r R' h hv hw hz hf hR' hl
    obtain ⟨Q', h1, h2, _⟩ := org h
    have hv' := h2.trans hv
    obtain ⟨f, a, _, d, _⟩ := ent hz
    cases H.now a r R' (d r hf) hR' with
    | new σ r' S W hq hS hl' hS' hW _ hm own far =>
      exfalso
      obtain ⟨rfl, _⟩ := leaf_pt hW (by simp)
      rw [(own (by simp)).1] at hl
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (H.I.live y e _ Q' t k H.hy H.hs h1 hv').2.2
      have h2 := target h1 hv' hu
      rw [List.append_assoc] at h2
      exact off (by simp) h2 (by simpa using hl)
    | old R nu hR x1 x2 x3 x4 _ =>
      rw [x1] at hl
      rw [x1, x2]
      exact (H.I.reads z y f e r _ R Q' t k a H.hy (d r hf) H.hs hR h1 hv' hw hl).imp id (·.2)
  · intro q Q z f' r R' t k h3 h hz hf hR' hv hw hl
    obtain ⟨Q', h1, _, h2⟩ := org h
    obtain rfl := h2 h3
    obtain ⟨f, a, _, d, d'⟩ := ent hz
    have hf' : f.spoiled = false := d' ▸ hf
    cases H.now a r R' (.inl hf') hR' with
    | new σ r' S W hq hS hl' hS' hW hv' hm own far =>
      obtain ⟨_, hW'⟩ := leaf_pt hW (by simp)
      rw [hv', hW'] at hv; cases hv
    | old R nu hR x1 x2 x3 x4 like =>
      rcases H.I.reads y z e f _ r _ R t k H.hy a (.inl H.hs) hf' h1 hR (like.view hv) hw hl with b | ⟨ne, b⟩
      · exact b
      · have := not_made (H.quiet z f (Ne.symm ne) a hf') b
        rw [conflict_w] at this; cases this
  · intro q Q r R t k h3 h h' hv hw hl
    obtain ⟨Q', h1, _, h2⟩ := org h
    obtain ⟨R', h1', h2', _⟩ := org h'
    obtain rfl := h2 h3
    rcases H.I.reads y y e e _ _ _ R' t k H.hy H.hy (.inl H.hs) H.hs h1 h1' (h2'.trans hv) hw hl with b | ⟨b, _⟩
    · exact b
    · exact absurd rfl b
  · intro n Q hn; simp at hn
  · intro q Q h3 h
    obtain ⟨Q', h1, _, h2⟩ := org h
    obtain rfl := h2 h3
    obtain ⟨g', a, b⟩ := H.I.home y e _ _ H.hy (.inl H.hs) h1
    rw [reach_append, H.hT] at b
    have := H.dom Q'.loc.1
    rw [a] at this
    obtain ⟨g2, hg2⟩ := Option.isSome_iff_exists.1 this
    obtain ⟨f, a', b', _⟩ := ent hg2
    rw [a] at a'; cases a'
    exact ⟨g2, hg2, by rw [b']; exact b⟩
  · intro x f' n hx hn hN
    obtain ⟨f, a, _, _, _, _, _, nl⟩ := H.ent x f' hx
    have hN' : Names e x (emb n) .w False := hN
    have hxy : x ≠ y := by
      obtain ⟨q, j, hb, _⟩ := hN'
      exact fun h => (H.I.src y e ((x, q), j) H.hy H.hs hb).1 h
    rcases nl n hn with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact H.I.nilw x y f e n hxy a H.hy H.hs h1 hN'
    · exact hxy h1
  · intro b hb
    rw [H.dom]; exact (H.I.src y e b H.hy H.hs hb).2

theorem take_sound (I : Inv c s) {x y p c'} (h : check c (.take x y p) = some c') :
    Good c' (step s (.take x y p)) := by
  simp only [check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨e, T⟩, h1, h2⟩ := h
  simp only at h2
  split at h2
  case h_2 => cases h2
  rename_i A
  obtain ⟨P, L, q1, hy, hs, hP, hm, hf, q7, _⟩ := access_ok I h1
  have I1 := inv_access I q7
  obtain ⟨e1, k1, k2, k3, k4, k5⟩ := after (p := p) I hy hs
  have H : Put (access c y p .w) { s with live := L } (addNils (access c y p .w) y [p]) y p e1 P (.opt A) .nil
      ⟨.opt A, [], false, [[]]⟩ := by
    have := mk_put (e := e) (c2 := access c y p .w) (T := .opt A) (g := ⟨.opt A, [], false, [[]]⟩) (w := .nil) I1 k1 k2 k3
      (by rw [pt_live (n := s.next)]; exact hP) (hm rfl) (by rw [k4]; exact place_reach h1) after_quiet held_nil rfl rfl k5
      (by
        cases hv : (Ty.opt A).views with
        | true => exact .inl ⟨hv, spread_nil⟩
        | false => exact .inr (.inl ⟨hv, rfl⟩))
    simpa using this
  have V := H.held_out.trim
  simp only [k3] at V
  obtain ⟨s', m1, m2⟩ := give H.inv V h2
  have hv : P.v = .nil ∨ ∃ u, P.v = .some_ u := by cases h : P.v <;> simp_all [Fits]
  rcases hv with hv | ⟨u, hv⟩ <;>
    · rw [hv] at m1 q1
      simpa only [Good, step, q1, bind, Res.bind, m1] using m2

/-! ## Put -/

theorem some_pt {v p P} (h : hp s (.some_ v) p = some P) :
    (p = [] ∧ P.v = .some_ v) ∨ ∃ q P', p = 2 :: q ∧ hp s v q = some P' ∧ P'.v = P.v ∧ (3 ∈ q → P' = P) := by
  match p with
  | [] => simp [hp, follow, root] at h; subst h; simp
  | 2 :: q =>
    simp only [hp, follow, next, root, Option.bind_some] at h
    obtain ⟨P', h1, h2, h3⟩ := sim_eq (P' := root v) (by rfl) (by rfl) h
    exact .inr ⟨q, P', rfl, h1, h2, h3⟩
  | 0 :: q | 1 :: q | 3 :: q => simp [hp, follow, next, root] at h
  | (n + 4) :: q => simp [hp, follow, next] at h

theorem held_some {v e} (V : Held c s v e) : Held c s (.some_ v) ⟨.opt e.ty, e.bound, false, []⟩ := by
  have star : ∀ {p P}, 3 ∈ p → hp s (.some_ v) p = some P → ∃ q, p = 2 :: q ∧ 3 ∈ q ∧ hp s v q = some P := by
    intro p P h3 h
    rcases some_pt h with ⟨rfl, _⟩ | ⟨q, P', rfl, h1, _, h2⟩
    · simp at h3
    · have h3 : 3 ∈ q := by simpa using h3
      obtain rfl := h2 h3
      exact ⟨q, rfl, h3, h1⟩
  have view : ∀ {p P t a}, hp s (.some_ v) p = some P → P.v = .view t a →
      ∃ q P', p = 2 :: q ∧ hp s v q = some P' ∧ P'.v = .view t a := by
    intro p P t a h hv
    rcases some_pt h with ⟨rfl, hr⟩ | ⟨q, P', rfl, h1, h2, _⟩
    · rw [hr] at hv; cases hv
    · exact ⟨q, P', rfl, h1, h2.trans hv⟩
  constructor
  · intro p P h
    rcases some_pt h with ⟨rfl, hr⟩ | ⟨q, P', rfl, h1, h2, _⟩
    · exact ⟨_, rfl, by rw [hr]; trivial⟩
    · rw [← h2]; simpa [Ty.reach] using V.typed q P' h1
  · intro p P t a h hv
    obtain ⟨q, P', rfl, h1, h2⟩ := view h hv
    exact V.live q P' t a h1 h2
  · intro p P z g r Q h3 h hz hg hQ hl hc
    obtain ⟨q, rfl, h3, h1⟩ := star h3 h
    exact V.rel q P z g r Q h3 h1 hz hg hQ hl hc
  · intro p r P Q h3 h4 h h' hl hc
    obtain ⟨q, rfl, h3, h1⟩ := star h3 h
    obtain ⟨q', rfl, h4, h1'⟩ := star h4 h'
    exact along_cons.2 (V.apart q q' P Q h3 h4 h1 h1' hl hc)
  · intro p r P Q h3 h h' hl
    obtain ⟨q, rfl, h3, h1⟩ := star h3 h
    obtain ⟨q', hx, _, h1'⟩ := star (by simp [h3]) h'
    simp at hx
    subst hx
    exact V.noloop q r P Q h3 h1 h1' hl
  · intro p P t a z g r Q h hv hw hz hg hQ hl
    obtain ⟨q, P', rfl, h1, h2⟩ := view h hv
    exact V.out q P' t a z g r Q h1 h2 hw hz hg hQ hl
  · intro p P z g r Q t a h3 h hz hg hQ hv hw hl
    obtain ⟨q, rfl, h3, h1⟩ := star h3 h
    exact V.into q P z g r Q t a h3 h1 hz hg hQ hv hw hl
  · intro p P r Q t a h3 h h' hv hw hl
    obtain ⟨q, rfl, h3, h1⟩ := star h3 h
    obtain ⟨q', Q', rfl, h1', h2'⟩ := view h' hv
    exact V.self q P q' Q' t a h3 h1 h1' h2' hw hl
  · simp
  · intro p P h3 h
    obtain ⟨q, rfl, h3, h1⟩ := star h3 h
    simpa [Ty.reach] using V.home q P h3 h1
  · exact V.nilw
  · exact V.src

/-- A `put`, whatever the way to say where the value may be afterwards. -/
theorem put_at (I : Inv c s) {y p z c' c0 f e T} (h0 : moveOut c z = some (c0, f)) (h1 : place c0 y p .w = some (e, T))
    (hn : T = .opt f.ty) (hh : hit f y p .w = false) (sp : Spreads (access c0 y p .w) e y p T f.bound c') :
    Good c' (step s (.put y p z)) := by
  subst hn
  obtain ⟨w, k1, I0, W0, cz, qz, fs⟩ := take_ok I h0
  obtain ⟨P, L, q1, hy, hs, hP, hm, hf, q7, _⟩ := access_ok I0 h1
  have W1 := held_some (held_access I0 W0 cz qz fs h1 hh q1)
  obtain ⟨e1, r1, r2, r3, r4, r5⟩ := after (p := p) I0 hy hs
  have H := mk_put (e := e) (c2 := c') (inv_access I0 q7) r1 r2 r3
    (by rw [pt_live (n := (s.gone z).next)]; exact hP) (hm rfl) (by rw [r4]; exact place_reach h1) after_quiet W1 rfl hh r5 sp
  have := H.inv
  simp only [List.map_nil, addNils_nil] at this
  have hv : P.v = .nil ∨ ∃ u, P.v = .some_ u := by cases h : P.v <;> simp_all [Fits]
  rcases hv with hv | ⟨u, hv⟩
  · rw [hv] at q1
    simpa only [Good, step, k1, bind, Res.bind, q1] using this
  · rw [hv] at q1
    simp only [Good, step, k1, bind, Res.bind, q1]

theorem put_sound (I : Inv c s) {y p z c'} (h : check c (.put y p z) = some c') : Good c' (step s (.put y p z)) := by
  simp only [check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨c0, f⟩, h0, ⟨e, T⟩, h1, h2⟩ := h
  simp only at h1 h2
  split at h2
  case isTrue => cases h2
  rename_i hn
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true, ne_eq, Decidable.not_not] at hn
  refine put_at I h0 h1 hn.1 hn.2 ?_
  split at h2
  · rename_i hv; exact .inl ⟨hv, h2⟩
  · rename_i hv; exact .inr (.inl ⟨by simpa using hv, by simpa using h2.symm⟩)

/-! ## Store -/

/-- A store into a place of a variable, whatever the way to say where the value may be afterwards. -/
theorem store_at (I : Inv c s) {y p z c0 f e c2} (h0 : moveOut c z = some (c0, f)) (hp : ¬ p = [])
    (h1 : place c0 y p .w = some (e, f.ty)) (hc : consumed e.nils p f.ty = true) (hh : hit f y p .w = false)
    (sp : Spreads (access c0 y p .w) e y p f.ty f.bound c2) :
    Good (addNils c2 y (f.nils.map (p ++ ·))) (step s (.store y p z)) := by
  obtain ⟨w, k1, I0, W0, cz, qz, fs⟩ := take_ok I h0
  obtain ⟨P, L, q1, hy, hs, hP, hm, hf, q7, _⟩ := access_ok I0 h1
  have hT := place_reach h1
  have hl : P.v.leaks = false := by
    refine no_leak (s := s.gone z) hc ?_ ?_
    · intro q R h3 hq
      obtain ⟨R', _, a, b, _⟩ := sim (P' := P) (by rfl) hq
      have := I0.typed y e _ R' hy (.inl hs) (pt_join hP a)
      rw [reach_append, hT, b] at this
      exact this
    · intro q R h3 hq hR
      obtain ⟨R', _, a, b, _⟩ := sim (P' := P) (by rfl) hR
      rw [← b]
      exact I0.nils y e _ R' hy hq (.inl hs) (emb_append p q ▸ pt_join hP a)
  have W1 := held_access I0 W0 cz qz fs h1 hh q1
  obtain ⟨e1, r1, r2, r3, r4, r5⟩ := after (p := p) I0 hy hs
  have H := mk_put (e := e) (c2 := c2) (inv_access I0 q7) r1 r2 r3
    (by rw [pt_live (n := (s.gone z).next)]; exact hP) (hm rfl) (by rw [r4]; exact hT) after_quiet W1 rfl hh r5 sp
  have := H.inv
  simpa [Good, step, k1, bind, Res.bind, hp, q1, hl] using this

theorem store_sound (I : Inv c s) {y p z c'} (h : check c (.store y p z) = some c') : Good c' (step s (.store y p z)) := by
  simp only [check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨c0, f⟩, h0, h2⟩ := h
  simp only at h2
  obtain ⟨w, k1, I0, W0, cz, qz, fs⟩ := take_ok I h0
  split at h2
  · rename_i hp
    subst hp
    split at h2
    · -- the variable was moved out before
      rename_i hy
      split at h2
      · cases h2
      · injection h2 with h2
        subst h2
        have sy := store_none I0 hy
        have := inv_new I0 W0 hy
        simpa [Good, step, k1, bind, Res.bind, sy, bind_, St.add] using this
    · rename_i e hy
      split at h2
      · cases h2
      · rename_i hn
        injection h2 with h2
        subst h2
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true, ne_eq, Decidable.not_not,
          Bool.not_eq_true', Bool.not_eq_false] at hn
        obtain ⟨⟨_, hc⟩, hh⟩ := hn
        obtain ⟨v, hv⟩ := root_get I0 hy
        have hl := leak_free I0 hy hv hc
        -- take the old value away with the new one put back where it was, then take that
        have yz : y ≠ z := by rintro rfl; rw [cz] at hy; cases hy
        have sz := store_none I0 cz
        have I1 := gone_inv (inv_new I0 W0 cz) (x := y) (e := e) (by rw [set_ne _ _ yz]; exact hy)
        have hz2 : set (access (set c0 z (some f)) y [] .w) y none z = some f := by
          simp only [set, Ne.symm yz, ite_false, access, ite_true, Option.map_some, fs, hh, Bool.or_self]
          cases f; simp_all
        have q2 : Quiet (set (access (set c0 z (some f)) y [] .w) y none) z := by
          intro x g hx h hs
          by_cases hxy : x = y
          · subst hxy; simp at h
          · simp only [set, hxy, ite_false] at h
            obtain ⟨e', a, _, d, k, _⟩ := access_inv h
            simp only [set, hx, ite_false] at a
            have := qz x e' hx a (k hs).1
            simpa [hit, d] using this
        obtain ⟨I2, W2⟩ := take_pure (v := w) I1 q2 hz2 fs (by simp [St.gone, St.add, set, Ne.symm yz])
        have := inv_new I2 W2 (x := y) (by simp [set, yz])
        have e1 : set (set (set (access (set c0 z (some f)) y [] .w) y none) z none) y (some f) =
            set (access c0 y [] .w) y (some f) := by
          funext x
          by_cases h1 : x = y
          · subst h1; simp
          · by_cases h2 : x = z
            · subst h2; simp [set, h1, access, cz]
            · simp [set, h1, h2, access]
        rw [e1] at this
        have hg : (s.gone z).get (y, []) = some v := by simp [St.get, hv, Val.get]
        have ha : at_ (s.gone z) y [] .w =
            .ok ({ s.gone z with live := touch (s.gone z).live (y, []) [] .w }, (y, []), [], v) := by
          simp [at_, walk, hg]
        have e2 : ((((s.gone z).add z w).gone y).drop z).add y w =
            St.put { s.gone z with live := touch (s.gone z).live (y, []) [] .w } (y, []) w := by
          simp only [St.gone, St.add, St.drop, St.put]
          congr 1
          funext x
          by_cases h1 : x = y
          · subst h1
            simp only [St.gone] at hv
            simp only [set_self, ite_true, hv, Option.map_some]
            cases v <;> simp [Val.put]
          · by_cases h2 : x = z <;> simp [set, h1, h2, Ne.symm yz]
        rw [e2] at this
        simpa [Good, step, k1, bind, Res.bind, hv, ha, hl] using this
  · rename_i hp
    simp only [Option.bind_eq_some_iff] at h2
    obtain ⟨⟨e, T⟩, h1, h2⟩ := h2
    simp only at h2
    split at h2
    case isTrue => cases h2
    rename_i hn
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true, ne_eq, Decidable.not_not,
      Bool.not_eq_true', Bool.not_eq_false] at hn
    obtain ⟨⟨rfl, hc⟩, hh⟩ := hn
    have sp : ∃ c2, Spreads (access c0 y p .w) e y p f.ty f.bound c2 ∧ addNils c2 y (f.nils.map (p ++ ·)) = c' := by
      split at h2
      · rename_i hv
        obtain ⟨c2, h2, h3⟩ := Option.bind_eq_some_iff.1 h2
        exact ⟨c2, .inl ⟨hv, h2⟩, Option.some.inj h3⟩
      · rename_i hv
        exact ⟨_, .inr (.inl ⟨by simpa using hv, rfl⟩), Option.some.inj h2⟩
    obtain ⟨c2, sp, h3⟩ := sp
    exact h3 ▸ store_at I h0 hp h1 hc hh sp

/-! ## The theorem -/

/-- **A statement that the checker accepts does not get stuck**, and keeps the invariant. -/
theorem step_sound (I : Inv c s) {q c'} (h : check c q = some c') : Good c' (step s q) := by
  cases q with
  | int => exact int_sound I h
  | lin => exact lin_sound I h
  | code => exact code_sound I h
  | nil => exact nil_sound I h
  | borrow => exact borrow_sound I h
  | bind => exact bind_sound I h
  | copy => exact copy_sound I h
  | move => exact move_sound I h
  | pair => exact pair_sound I h
  | unpack => exact unpack_sound I h
  | take => exact take_sound I h
  | unwrap => exact unwrap_sound I h
  | store => exact store_sound I h
  | put => exact put_sound I h
  | use =>
    obtain ⟨s', h1, h2⟩ := use_sound I h
    rw [h1]; exact h2
  | drop => exact drop_sound I h
  | consume => exact consume_sound I h

theorem run_sound {p : List Stmt} : ∀ {c s c'}, Inv c s → checkAll c p = some c' → Good c' (run s p) := by
  induction p with
  | nil => intro c s c' I h; simp [checkAll] at h; subst h; exact I
  | cons q p ih =>
    intro c s c' I h
    simp only [checkAll, Option.bind_eq_some_iff] at h
    obtain ⟨c1, h1, h2⟩ := h
    have := step_sound I h1
    simp only [run]
    cases hs : step s q with
    | ok s1 => rw [hs] at this; exact ih this h2
    | trap => trivial
    | stuck => rw [hs] at this; exact this.elim

/-- **Soundness with values inside values**: a program that the checker accepts never gets
stuck. It never uses a view that has ended, never writes through a `Span`, never finds a
value of another type, and never loses a linear value by a store or a drop. -/
theorem sound {p : List Stmt} {c} (h : checkAll .empty p = some c) : run .empty p ≠ .stuck := by
  have := run_sound inv_empty h
  intro hs
  rw [hs] at this; exact this

/-- **Nothing linear is left behind** in a variable that the checker lets go of at the end. -/
theorem nothing_left {p : List Stmt} {c s} (h : checkAll .empty p = some c) (hr : run .empty p = .ok s) {x e v}
    (hx : c x = some e) (hc : consumed e.nils [] e.ty = true) (hv : s.store x = some v) : v.leaks = false := by
  have := run_sound inv_empty h
  rw [hr] at this; exact leak_free this hx hv hc

end Vestra.Stores

#print axioms Vestra.Stores.sound
