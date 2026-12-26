import Vestra.JoinedSim
/-
The proof for `Vestra/Joined.lean`, second part: the end of a frame. A result may have been
borrowed through a parameter, and then names it. The parameter goes, and what was behind it
stays: the result forgets that name, and keeps what the parameter itself came with
(`unname_inv`, `release_inv`).
-/
namespace Vestra.Stores.Joined
open Vestra (Mode conflict conflict_comm conflict_w)
variable {c : Env} {s : St}

/-- What lies inside a variable can be reached from it without a view. -/
theorem inline {l : List Nat} : ∀ {P : Pt} {w}, P.v.get l = some w →
    3 ∉ l ∧ follow s P l = some ⟨(P.loc.1, P.loc.2 ++ l), P.thr, P.last, P.m, w⟩ := by
  induction l with
  | nil => intro P w h; simp [Val.get] at h; subst h; simp [follow]
  | cons n l ih =>
    intro P w h
    have go : ∀ v, next s P n = some ⟨(P.loc.1, P.loc.2 ++ [n]), P.thr, P.last, P.m, v⟩ → v.get l = some w → n ≠ 3 →
        3 ∉ n :: l ∧ follow s P (n :: l) = some ⟨(P.loc.1, P.loc.2 ++ n :: l), P.thr, P.last, P.m, w⟩ := by
      intro v h1 h2 h3
      obtain ⟨a, b⟩ := ih (P := ⟨(P.loc.1, P.loc.2 ++ [n]), P.thr, P.last, P.m, v⟩) h2
      exact ⟨by simp [a, Ne.symm h3], by simp only [follow, h1, Option.bind_some, b, List.append_assoc]; rfl⟩
    match hv : P.v, n with
    | .pair a _, 0 => rw [hv] at h; exact go a (by simp [next, hv]) h (by simp)
    | .pair _ b, 1 => rw [hv] at h; exact go b (by simp [next, hv]) h (by simp)
    | .some_ a, 2 => rw [hv] at h; exact go a (by simp [next, hv]) h (by simp)
    | .int, _ | .lin, _ | .code _, _ | .nil, _ | .view .., _ => rw [hv] at h; simp [Val.get] at h
    | .pair .., n + 2 => rw [hv] at h; simp [Val.get] at h
    | .some_ _, 0 | .some_ _, 1 | .some_ _, n + 3 => rw [hv] at h; simp [Val.get] at h

theorem inline_pt {y l w} (h : s.get (y, l) = some w) : 3 ∉ l ∧ pt s y l = some ⟨(y, l), [], none, .w, w⟩ := by
  simp only [St.get, Option.bind_eq_some_iff] at h
  obtain ⟨v, h1, h2⟩ := h
  obtain ⟨a, b⟩ := inline (s := s) (P := ⟨(y, []), [], none, .w, v⟩) h2
  exact ⟨a, by simp [pt, h1, b]⟩

/-- A source that is reached by going through `y`. -/
def via (y : Var) (b : Src × Mode) : Bool := b.1.1 == y && b.1.2.contains .star

/-- Forget the sources that are reached by going through `y`, which will not be used again. -/
def unname (c : Env) (y : Var) : Env := fun z =>
  (c z).map fun f => if z = y then { f with spoiled := true } else { f with bound := f.bound.filter (!via y ·) }

theorem unname_some {y z f'} (h : unname c y z = some f') : ∃ f, c z = some f ∧ f'.ty = f.ty ∧ f'.nils = f.nils ∧
    (f'.spoiled = false → z ≠ y ∧ f.spoiled = false) ∧ (∀ b ∈ f'.bound, b ∈ f.bound) ∧
    (∀ b ∈ f.bound, via y b = false → b ∈ f'.bound) ∧ (z = y → f'.bound = f.bound) := by
  simp only [unname, Option.map_eq_some_iff] at h
  obtain ⟨f, h1, rfl⟩ := h
  refine ⟨f, h1, ?_⟩
  split
  · simp_all
  · rename_i hz
    simp only [List.mem_filter, true_and, Bool.not_eq_true']
    exact ⟨fun h => ⟨hz, h⟩, fun b h => h.1, fun b h1 h2 => ⟨h1, h2⟩, fun h => absurd h hz⟩

theorem star_emb {q : Path} : q.contains .star = true → 3 ∈ emb q := by
  intro h
  simp only [List.contains_iff_mem] at h
  exact List.mem_map.2 ⟨_, h, rfl⟩

theorem unname_inv (I : Inv c s) {y e} (hy : c y = some e) : Inv (unname c y) s := by
  have seen : ∀ {z f' f p}, unname c y z = some f' → c z = some f →
      (f'.spoiled = false → z ≠ y ∧ f.spoiled = false) → Seen f' p → Seen f p :=
    fun _ _ h => Or.imp (fun k => (h k).2) id
  -- the names of other variables stay
  have other : ∀ {f f' : Ent} {x p k up}, x ≠ y → (∀ b ∈ f.bound, via y b = false → b ∈ f'.bound) →
      Names f x p k up → Names f' x p k up := by
    intro f f' x p k up hx h ⟨q, j, a, b⟩
    exact ⟨q, j, h _ a (by simp [via, hx]), b⟩
  -- and so does a name of `y` itself, for what lies inside `y`
  have own : ∀ {f f' : Ent} {l p k up}, (∀ b ∈ f.bound, via y b = false → b ∈ f'.bound) → 3 ∉ l → Along l p →
      (up → l <+: p) → Names f y l k True → Names f' y p k up := by
    intro f f' l p k up h h3 ha hu ⟨q, j, a, _, d, u⟩
    have u := u trivial
    have hs : q.contains .star = false := by
      cases hq : q.contains .star with
      | false => rfl
      | true => exact absurd (u.subset (star_emb hq)) h3
    refine ⟨q, j, h _ a (by simp only [via, beq_self_eq_true, Bool.true_and]; exact hs), ?_, d, fun k => u.trans (hu k)⟩
    rcases ha with ha | ha
    · exact .inl (u.trans ha)
    · exact List.prefix_or_prefix_of_prefix u ha
  have made : ∀ {x z f f' e1 p r P Q}, x ≠ z → c x = some e1 → c z = some f → (∀ b ∈ f.bound, via y b = false → b ∈ f'.bound) →
      (z = y → f'.bound = f.bound) → (x = y → 3 ∉ p) → Seen f r → pt s x p = some P → pt s z r = some Q →
      Near P.loc Q.loc → Made s f Q x p P → Made s f' Q x p P := by
    intro x z f f' e1 p r P Q ne hx hz h h' h3 sz hP hQ hn ⟨a, b, d⟩
    refine ⟨?_, b, d⟩
    by_cases hxy : x = y
    · subst hxy
      have hp := pt_flat hP (h3 rfl)
      have hl : Q.loc = (x, Q.loc.2) := by rw [hp.1] at hn; exact Prod.ext hn.1.symm rfl
      have hg := pt_get hQ
      rw [hl] at hg
      obtain ⟨k1, k2⟩ := inline_pt hg
      rcases I.rel x z e1 f _ r _ Q ne hx hz (.inr k1) sz k2 hQ ⟨by rw [hl], .inl List.prefix_rfl⟩ (conflict_w _)
        with ⟨m, _⟩ | ⟨_, m, _⟩
      · refine own h k1 ?_ ?_ (m.imp fun q ⟨j, a, b, c, d⟩ => ⟨j, a, b, c, fun _ => d List.prefix_rfl⟩)
        · have := hn.2.symm; rw [hp.1] at this; exact this
        · rw [hp.1]; exact id
      · by_cases hr : 3 ∈ r
        · obtain ⟨i, hi⟩ := pt_last hQ hr
          simpa using m i hi
        · rw [(pt_flat hQ hr).1] at hl
          exact absurd (congrArg Prod.fst hl) (Ne.symm ne)
    · exact other hxy h a
  constructor
  · intro x; simp only [unname, Option.isSome_map]; exact I.dom x
  · intro x e' p P h h1 h2
    obtain ⟨f, a, b, _, d, _⟩ := unname_some h
    rw [b]; exact I.typed x f p P a (seen h a d h1) h2
  · intro x e' p P t a h h1
    obtain ⟨f, a1, _, _, d, _⟩ := unname_some h
    exact I.live x f p P t a a1 (d h1).2
  · intro x z e' f' p r P Q ne h1 h2 s1 s2 p1 p2 hl hc
    obtain ⟨e1, a1, _, _, d1, _, i1, j1⟩ := unname_some h1
    obtain ⟨f1, a2, _, _, d2, _, i2, j2⟩ := unname_some h2
    have flat1 : x = y → 3 ∉ p := fun h => s1.resolve_left fun k => (d1 k).1 h
    have flat2 : z = y → 3 ∉ r := fun h => s2.resolve_left fun k => (d2 k).1 h
    have t1 := seen h1 a1 d1 s1
    have t2 := seen h2 a2 d2 s2
    exact (I.rel x z e1 f1 p r P Q ne a1 a2 t1 t2 p1 p2 hl hc).imp
      (made ne a1 a2 i2 j2 flat1 t2 p1 p2 hl) (made ne.symm a2 a1 i1 j1 flat2 t1 p2 p1 hl.symm)
  · intro x e' p r P Q h h1
    obtain ⟨f, a, _, _, d, _⟩ := unname_some h
    exact I.apart x f p r P Q a (d h1).2
  · intro x e' p r P Q h h1
    obtain ⟨f, a, _, _, d, _⟩ := unname_some h
    exact I.noloop x f p r P Q a (d h1).2
  · intro x z e' f' p r P Q t a h1 h2 s1 s2 p1 p2 hv ht hl
    obtain ⟨e1, a1, _, _, d1, _⟩ := unname_some h1
    obtain ⟨f1, a2, _, _, d2, _, i2, _⟩ := unname_some h2
    rcases I.reads x z e1 f1 p r P Q t a a1 a2 (seen h1 a1 d1 s1) (d2 s2).2 p1 p2 hv ht hl with h | ⟨ne, h⟩
    · exact .inl h
    · refine .inr ⟨ne, ?_⟩
      by_cases hxy : x = y
      · subst hxy
        have h3 : 3 ∉ p := s1.resolve_left fun k => (d1 k).1 rfl
        have hp := pt_flat p1 h3
        have hl' : t.loc = (x, t.loc.2) := by rw [hp.1] at hl; exact Prod.ext hl.1.symm rfl
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (I.live z f1 r Q t a a2 (d2 s2).2 p2 hv).2.2
        rw [hl'] at hw
        obtain ⟨k1, k2⟩ := inline_pt hw
        rcases I.reads x z e1 f1 _ r _ Q t a a1 a2 (.inr k1) (d2 s2).2 k2 p2 hv ht ⟨by rw [hl'], .inl List.prefix_rfl⟩
          with m | ⟨_, m⟩
        · simp at m
        · refine own i2 k1 ?_ ?_ (m.imp fun q ⟨j, a, b, c, d⟩ => ⟨j, a, b, c, fun _ => d List.prefix_rfl⟩)
          · have := hl.2.symm; rw [hp.1] at this; exact this
          · rw [hp.1]; exact id
      · exact other hxy i2 h
  · intro x e' n P h h1 h2 h3
    obtain ⟨f, a, _, b, d, _⟩ := unname_some h
    rw [b] at h1; exact I.nils x f n P a h1 (seen h a d h2) h3
  · intro x e' p P h h1 h2
    obtain ⟨f, a, b, _, d, _⟩ := unname_some h
    obtain ⟨g, k1, k2⟩ := I.home x f p P a (seen h a d h1) h2
    refine ⟨_, by simp only [unname, k1]; rfl, ?_⟩
    rw [b, ← k2]; split <;> rfl
  · intro x z e' f' n ne h1 h2 h3 h4 h5
    obtain ⟨e1, a1, _, b1, _⟩ := unname_some h1
    obtain ⟨f1, a2, _, _, d2, i2, _⟩ := unname_some h2
    rw [b1] at h4
    exact I.nilw x z e1 f1 n ne a1 a2 (d2 h3).2 h4 (h5.imp fun q ⟨j, a, b⟩ => ⟨j, i2 _ a, b⟩)
  · intro x e' b h h1 hb
    obtain ⟨f, a, _, _, d, i, _⟩ := unname_some h
    obtain ⟨k1, k2⟩ := I.src x f b a (d h1).2 (i _ hb)
    exact ⟨k1, by simp only [unname, Option.isSome_map]; exact k2⟩

/-- `y` is gone. What was borrowed from its own storage cannot be used, and what was borrowed
through it can. -/
def strip (c : Env) (y : Var) : Env := set (access (unname c y) y [] .w) y none

theorem release_inv (I : Inv c s) {y e} (hy : c y = some e) : Inv (strip c y) (s.gone y) :=
  gone_inv (unname_inv I hy) (e := { e with spoiled := true }) (by simp [unname, hy])

theorem release_step (I : Inv c s) {y e} (hy : c y = some e) (hc : consumed e.nils [] e.ty = true) :
    step s (.drop y) = .ok (s.gone y) := by
  obtain ⟨v, hv⟩ := root_get I hy
  have hg : s.get (y, []) = some v := by simp [St.get, hv, Val.get]
  have ht : takeOut s y = .ok (s.gone y, v) := by
    simp [takeOut, at_, walk, hg, bind, Res.bind, pure, St.gone]
  simp [step, ht, bind, Res.bind, leak_free I hy hv hc]

end Vestra.Stores.Joined
