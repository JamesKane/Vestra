import Vestra.StoresBorrow
/-
Step 3, sixth part: writing a held value into a place, which other variables may reach too.
-/
namespace Vestra.Stores
open Vestra (Mode conflict conflict_comm conflict_w)
variable {c : Env} {s : St}

/-! ## Storage after a write -/

theorem put_get_in {v w : Val} {p : List Nat} : ∀ {u q}, v.get p = some u → (v.put p w).get (p ++ q) = w.get q := by
  induction p generalizing v with
  | nil => intro u q _; cases v <;> simp [Val.put]
  | cons n p ih =>
    intro u q h
    match v, n with
    | .pair a _, 0 | .pair _ a, 1 | .some_ a, 2 =>
      simp only [Val.get] at h; simpa [Val.put, Val.get] using ih h
    | .int, _ | .lin, _ | .code _, _ | .nil, _ | .view .., _ => simp [Val.get] at h
    | .pair .., n + 2 => simp [Val.get] at h
    | .some_ _, 0 | .some_ _, 1 | .some_ _, n + 3 => simp [Val.get] at h

theorem put_get_up {v w : Val} {p : List Nat} : ∀ {u r}, v.get p = some u → (v.put (p ++ r) w).get p = some (u.put r w) := by
  induction p generalizing v with
  | nil => intro u r h; cases v <;> simp_all [Val.get]
  | cons n p ih =>
    intro u r h
    match v, n with
    | .pair a _, 0 | .pair _ a, 1 | .some_ a, 2 =>
      simp only [Val.get] at h; simpa [Val.put, Val.get] using ih h
    | .int, _ | .lin, _ | .code _, _ | .nil, _ | .view .., _ => simp [Val.get] at h
    | .pair .., n + 2 => simp [Val.get] at h
    | .some_ _, 0 | .some_ _, 1 | .some_ _, n + 3 => simp [Val.get] at h

theorem put_get_off {v w : Val} {p : List Nat} : ∀ {q}, ¬ Along p q → (v.put p w).get q = v.get q := by
  induction p generalizing v with
  | nil => intro q h; exact absurd (.inl List.nil_prefix) h
  | cons n p ih =>
    intro q h
    cases q with
    | nil => exact absurd (.inr List.nil_prefix) h
    | cons m q =>
      have go : n = m → ¬ Along p q := by rintro rfl h'; exact h (along_cons.2 h')
      match v, n with
      | .pair a b, 0 =>
        match m with
        | 0 => simpa [Val.put, Val.get] using ih (go rfl)
        | 1 => simp [Val.put, Val.get]
        | m + 2 => simp [Val.put, Val.get]
      | .pair a b, 1 =>
        match m with
        | 0 => simp [Val.put, Val.get]
        | 1 => simpa [Val.put, Val.get] using ih (go rfl)
        | m + 2 => simp [Val.put, Val.get]
      | .some_ a, 2 =>
        match m with
        | 0 | 1 => simp [Val.put, Val.get]
        | 2 => simpa [Val.put, Val.get] using ih (go rfl)
        | m + 3 => simp [Val.put, Val.get]
      | .int, _ | .lin, _ | .code _, _ | .nil, _ | .view .., _ => simp [Val.put]
      | .pair .., n + 2 => simp [Val.put]
      | .some_ _, 0 | .some_ _, 1 | .some_ _, n + 3 => simp [Val.put]

theorem get_in {l : Loc} {w v : Val} (h : s.get l = some v) (q) : (s.put l w).get (l.1, l.2 ++ q) = w.get q := by
  simp only [St.get, Option.bind_eq_some_iff] at h
  obtain ⟨u, h1, h2⟩ := h
  simp [St.get, St.put, h1, put_get_in h2]

theorem get_up {m : Loc} {r w u} (h : s.get m = some u) : (s.put (m.1, m.2 ++ r) w).get m = some (u.put r w) := by
  simp only [St.get, Option.bind_eq_some_iff] at h
  obtain ⟨v, h1, h2⟩ := h
  simp [St.get, St.put, h1, put_get_up h2]

theorem get_off {l m : Loc} {w} (h : ¬ Near l m) : (s.put l w).get m = s.get m := by
  simp only [St.get, St.put]
  by_cases h1 : m.1 = l.1
  · have : ¬ Along l.2 m.2 := fun h' => h ⟨h1.symm, h'⟩
    simp only [h1, ite_true]
    cases s.store l.1 <;> simp [put_get_off this]
  · simp [h1]

/-- Two values of the same shape on the outside. -/
def Like : Val → Val → Prop
  | .code g, .code h => g = h
  | .int, .int | .lin, .lin | .nil, .nil | .pair .., .pair .. | .some_ _, .some_ _ => True
  | .view t a, .view u b => t = u ∧ a = b
  | _, _ => False

theorem Like.rfl' {v : Val} : Like v v := by cases v <;> simp [Like]
theorem put_like {u w : Val} {r} (h : r ≠ []) : Like (u.put r w) u := by
  match u, r with
  | _, [] => exact absurd rfl h
  | .pair .., 0 :: _ | .pair .., 1 :: _ | .some_ _, 2 :: _ => simp [Val.put, Like]
  | .int, _ :: _ | .lin, _ :: _ | .code _, _ :: _ | .nil, _ :: _ | .view .., _ :: _ => simp [Val.put, Like]
  | .pair .., (n + 2) :: _ => simp [Val.put, Like]
  | .some_ _, 0 :: _ | .some_ _, 1 :: _ | .some_ _, (n + 3) :: _ => simp [Val.put, Like]
theorem Like.fits {T u v} (h : Like u v) (hf : Fits T v) : Fits T u := by
  cases u <;> cases v <;> cases T <;> simp_all [Like, Fits]
theorem Like.view {u v t a} (h : Like u v) (hv : u = .view t a) : v = .view t a := by
  subst hv; cases v <;> simp_all [Like]
theorem Like.nil {u v} (h : Like u v) (hv : v = .nil) : u = .nil := by
  subst hv; cases u <;> simp_all [Like]

/-- Storage that is not at or inside the written place keeps its shape. -/
theorem get_like {l m : Loc} {w u v} (h : ¬ (l.1 = m.1 ∧ l.2 <+: m.2)) (h1 : s.get m = some v)
    (h2 : (s.put l w).get m = some u) : Like u v := by
  by_cases hn : Near l m
  · obtain ⟨ha, hb | hb⟩ := hn
    · exact absurd ⟨ha, hb⟩ h
    · obtain ⟨r, hr⟩ := hb
      have hr' : r ≠ [] := by rintro rfl; simp at hr; exact h ⟨ha, hr ▸ List.prefix_rfl⟩
      have hl : l = (m.1, m.2 ++ r) := by rw [hr, ← ha]
      rw [hl, get_up h1] at h2
      cases h2; exact put_like hr'
  · rw [get_off hn, h1] at h2; cases h2; exact Like.rfl'

theorem next_loc {P Q : Pt} {n} (h : next s P n = some Q) (hn : n ≠ 3) :
    Q.loc = (P.loc.1, P.loc.2 ++ [n]) ∧ Q.thr = P.thr ∧ Q.last = P.last ∧ Q.m = P.m := by
  have := flat (s := s) (P := P) (Q := Q) (p := [n]) (by simp [follow, h]) (by simpa using Ne.symm hn)
  simpa using this

theorem follow_eq {s' : St} {p} : ∀ {P : Pt},
    (∀ q R t a, q ++ [3] <+: p → follow s P q = some R → R.v = .view t a → s'.get t.loc = s.get t.loc) →
      follow s' P p = follow s P p := by
  induction p with
  | nil => intro P _; rfl
  | cons n p ih =>
    intro P hs
    have hn : next s' P n = next s P n := by
      match n with
      | 0 | 1 | 2 => rfl
      | 3 =>
        simp only [next]
        split
        · rename_i t a hv; rw [hs [] P t a (by simp) rfl hv]
        · rfl
      | n + 4 => rfl
    simp only [follow, hn]
    cases hx : next s P n with
    | none => rfl
    | some R =>
      simp only [Option.bind_some]
      exact ih (fun q R' t a hq hR hv => hs (n :: q) R' t a (by simpa using hq) (by simp [follow, hx, hR]) hv)

theorem follow_last {p} : ∀ {P Q : Pt}, (∀ i, P.last = some i → i ∈ P.thr) →
    (∀ q R t a, follow s P q = some R → R.v = .view t a → t.id ∈ a) → follow s P p = some Q →
    ∀ i, Q.last = some i → i ∈ Q.thr := by
  induction p with
  | nil => intro P Q hg _ h; simp [follow] at h; subst h; exact hg
  | cons n p ih =>
    intro P Q hg hs h
    simp only [follow, Option.bind_eq_some_iff] at h
    obtain ⟨R, h1, h2⟩ := h
    refine ih ?_ (fun q R' t a hR hv => hs (n :: q) R' t a (by simp [follow, h1, hR]) hv) h2
    by_cases hn : n = 3
    · subst hn
      simp only [next] at h1; split at h1 <;> simp at h1
      rename_i t a hv
      obtain ⟨w, _, rfl⟩ := h1
      intro i hi; simp at hi; subst hi
      exact hs [] P t a rfl hv
    · obtain ⟨_, a, b, _⟩ := next_loc h1 hn
      rw [a, b]; exact hg

theorem snoc_ind {motive : List Nat → Prop} (nil : motive []) (snoc : ∀ q n, motive q → motive (q ++ [n])) :
    ∀ q, motive q := by
  have : ∀ k (q : List Nat), q.length = k → motive q := by
    intro k
    induction k with
    | zero => intro q h; rw [List.eq_nil_of_length_eq_zero h]; exact nil
    | succ k ih =>
      intro q h
      rcases List.eq_nil_or_concat q with rfl | ⟨q', n, rfl⟩
      · exact nil
      · simp at h ⊢; exact snoc q' n (ih q' h)
  exact fun q => this _ q rfl

theorem prefix_snoc {a q : List Nat} {n} (h : a <+: q ++ [n]) : a = q ++ [n] ∨ a <+: q := List.prefix_concat_iff.1 h
theorem prefix_total {a b q : List Nat} (h1 : a <+: q) (h2 : b <+: q) : Along a b := List.prefix_or_prefix_of_prefix h1 h2

theorem self_append {a u : List Nat} (h : a ++ u <+: a) : u = [] := by
  have := h.length_le
  simp at this
  exact List.eq_nil_of_length_eq_zero (by omega)

/-! ## The write -/

/-- Where a store may arrive: `y`, and what `y` names that it may write. `isDest` is wider. -/
def isDestW (e : Ent) (y : Var) (p : Path) (d : Var) : Bool :=
  d == y || p.contains .star && e.bound.any fun b => b.1.1 == d && b.2 == .w

theorem isDestW.dest {e y p d} (h : isDestW e y p d = true) : isDest e y p d = true := by
  simp only [isDestW, isDest, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true] at h ⊢
  exact h.imp id fun ⟨a, b, c, d⟩ => ⟨a, b, c, d.1⟩

/-- What the checker makes sure of before `w`, held as `g`, is written to the place `y.p`,
and what it then knows as `c'`. -/
structure Put (c : Env) (s : St) (c' : Env) (y : Var) (p : Path) (e : Ent) (P : Pt) (T : Ty) (w : Val) (g : Ent) : Prop where
  I : Inv c s
  hy : c y = some e
  hs : e.spoiled = false
  hP : pt s y (emb p) = some P
  hm : P.m = .w
  hT : e.ty.reach (emb p) = some T
  quiet : ∀ z f, z ≠ y → c z = some f → f.spoiled = false → hit f y p .w = false
  W : Held c s w g
  gT : g.ty = T
  gq : hit g y p .w = false
  dom : ∀ x, (c' x).isSome = (c x).isSome
  ent : ∀ z f', c' z = some f' → ∃ f, c z = some f ∧ f'.ty = f.ty ∧ f'.spoiled = f.spoiled ∧
    (∀ b ∈ f.bound, b ∈ f'.bound) ∧ (∀ b ∈ f'.bound, b ∈ f.bound ∨ b ∈ g.bound ∧ b.1.1 ≠ z) ∧
    (T.views = true → f.ty.views = true → isDestW e y p z = true → ∀ b ∈ g.bound, b ∈ f'.bound ∧ b.1.1 ≠ z) ∧
    (∀ n ∈ f'.nils, (n ∈ f.nils ∧ (z = y → ¬ Along (emb n) (emb p))) ∨ (z = y ∧ ∃ n', n = p ++ n' ∧ n' ∈ g.nils))

variable {c' : Env} {y : Var} {p : Path} {e g : Ent} {P : Pt} {T : Ty} {w : Val}

namespace Put

theorem no (H : Put c s c' y p e P T w g) {q m up} : ¬ Names g y (emb p ++ q) m up := by
  intro h
  have := not_made H.gq h
  rw [conflict_w] at this; cases this

/-- What another variable reaches near the written place, `y` was made from. -/
theorem maker (H : Put c s c' y p e P T w g) {z f q Q} (hz : z ≠ y) (h : c z = some f) (hf : Seen f q)
    (hQ : pt s z q = some Q) (hl : Near P.loc Q.loc) : Made s e P z q Q ∧ 3 ∈ emb p := by
  have h3 : ¬ (3 ∉ emb p ∧ 3 ∉ q) := by
    rintro ⟨h1, h2⟩
    have := hl.1
    rw [(pt_flat H.hP h1).1, (pt_flat hQ h2).1] at this
    exact hz this.symm
  rcases H.I.rel y z e f _ q P Q (Ne.symm hz) H.hy h (.inl H.hs) hf H.hP hQ hl (by rw [H.hm]; exact conflict_w _) with
    ⟨b1, b2, _⟩ | b
  · exfalso
    by_cases hq : 3 ∈ q
    · have := not_made (q := []) (H.quiet z f hz h (hf.resolve_right (fun h => h hq))) (by simpa using b1)
      rw [conflict_w] at this; cases this
    · have hp : 3 ∈ emb p := Classical.byContradiction fun hp => h3 ⟨hp, hq⟩
      obtain ⟨i, hi⟩ := pt_last H.hP hp
      have := b2 i hi
      rw [(pt_flat hQ hq).2.1] at this; simp at this
  · refine ⟨b, Classical.byContradiction fun hp => ?_⟩
    have hq : 3 ∈ q := Classical.byContradiction fun hq => h3 ⟨hp, hq⟩
    obtain ⟨i, hi⟩ := pt_last hQ hq
    have := b.2.1 i hi
    rw [(pt_flat H.hP hp).2.1] at this; simp at this

theorem dest (H : Put c s c' y p e P T w g) {z f q Q} (h : c z = some f) (hf : Seen f q)
    (hQ : pt s z q = some Q) (hl : Near P.loc Q.loc) : isDestW e y p z = true := by
  by_cases hz : z = y
  · simp [isDestW, hz]
  · obtain ⟨⟨⟨r, j, hb, _, hj, _⟩, _⟩, h3⟩ := H.maker hz h hf hQ hl
    have hs := emb_star h3
    simp only [isDestW, hs, Bool.true_and, Bool.or_eq_true, List.any_eq_true]
    exact .inr ⟨_, hb, by simp [hj H.hm]⟩

/-- The way `q` from `z` goes through the written place. -/
def Under (s : St) (P : Pt) (z : Var) (q : List Nat) : Prop :=
  ∃ σ S, σ <+: q ∧ pt s z σ = some S ∧ S.loc = P.loc

theorem above (H : Put c s c' y p e P T w g) {z f q Q} (h : c z = some f) (hf : Seen f q)
    (hQ : pt s z q = some Q) (hl : P.loc.1 = Q.loc.1 ∧ P.loc.2 <+: Q.loc.2) : Under s P z q := by
  have near : Near P.loc Q.loc := ⟨hl.1, .inl hl.2⟩
  by_cases hz : z = y
  · subst hz
    rw [H.hy] at h; cases h
    rcases H.I.apart z e _ q P Q H.hy H.hs H.hP hQ near (by rw [H.hm]; exact conflict_w _) with hq | ⟨u, hu⟩
    · exact ⟨_, P, hq, H.hP, rfl⟩
    · have hP := H.hP
      rw [← hu] at hP
      have := (flat (pt_split hQ hP) (H.I.noloop z e q u Q P H.hy H.hs hQ hP near.symm)).1
      have hl2 := hl.2
      rw [this] at hl2
      have := self_append hl2
      subst this
      exact ⟨q, P, List.prefix_rfl, by simpa using hP, rfl⟩
  · obtain ⟨σ, S, a, b, d⟩ := ((H.maker hz h hf hQ near).1.2.2 hl.2).1
    exact ⟨σ, S, a, b, d⟩

theorem seen_pre {f : Ent} {a b : List Nat} (h : Seen f b) (ha : a <+: b) : Seen f a :=
  h.imp id (fun h h' => h (ha.subset h'))

/-- Two places on one way with the same storage are the same place. -/
theorem same_way (H : Put c s c' y p e P T w g) {z f q σ σ' S S'} (h : c z = some f) (hf : Seen f q)
    (h1 : σ <+: q) (h2 : σ' <+: q) (hS : pt s z σ = some S) (hS' : pt s z σ' = some S') (hl : S.loc = P.loc)
    (hl' : S'.loc = P.loc) : σ = σ' := by
  have go : ∀ {a b A B}, a <+: b → b <+: q → pt s z a = some A → pt s z b = some B → A.loc = P.loc →
      B.loc = P.loc → a = b := by
    rintro a _ A B ⟨u, rfl⟩ hq hA hB h1 h2
    have h3 : 3 ∉ u := by
      rcases hf with hf | hf
      · exact H.I.noloop z f a u A B h hf hA hB (by rw [h1, h2]; exact ⟨rfl, .inl List.prefix_rfl⟩)
      · intro h; exact hf (hq.subset (by simp [h]))
    have := (flat (pt_split hA hB) h3).1
    rw [h1, h2] at this
    have : u = [] := by
      have := congrArg (fun l : Loc => l.2.length) this
      simp at this; exact this
    simp [this]
  rcases prefix_total h1 h2 with a | a
  · exact go a h2 hS hS' hl hl'
  · exact (go a h1 hS' hS hl' hl).symm

/-- What the written value reaches is not near the written place. -/
theorem far (H : Put c s c' y p e P T w g) {r W} (h3 : 3 ∈ r) (h : hp s w r = some W) : ¬ Near P.loc W.loc := by
  intro hl
  have := (H.W.rel r W y e _ P h3 h H.hy (.inl H.hs) H.hP hl.symm (by rw [H.hm, conflict_comm]; exact conflict_w _)).1
  exact H.no (q := []) (by simpa using this)

theorem wfollow (H : Put c s c' y p e P T w g) {r Q} {A : Pt} (hv : A.v = w) :
    follow (s.put P.loc w) A r = some Q ↔ follow s A r = some Q := by
  rw [follow_eq]
  intro q R t a _ hR hv'
  obtain ⟨R', _, h1, h2, _⟩ := sim (P' := root w) hv hR
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (H.W.live q R' t a h1 (h2.trans hv')).2.2
  have : hp s w (q ++ [3]) = some ⟨t.loc, a, some t.id, Mode.min R'.m t.mode, u⟩ := by
    simp only [hp]
    rw [follow_append, h1]; simp [follow, next, h2.trans hv', hu]
  exact get_off (H.far (by simp) this)

/-- A point after the write: one that was there before and is not under the written place,
or one inside the written value. -/
inductive Now (s : St) (P : Pt) (w : Val) (z : Var) (q : List Nat) (Q' : Pt) : Prop
  | old (Q : Pt) (no : ¬ Under s P z q) (h : pt s z q = some Q) (hl : Q'.loc = Q.loc) (ht : Q'.thr = Q.thr)
      (ha : Q'.last = Q.last) (hm : Q'.m = Q.m) (like : Like Q'.v Q.v)
  | new (σ r : List Nat) (S W : Pt) (hq : q = σ ++ r) (hS : pt s z σ = some S) (hl : S.loc = P.loc)
      (hS' : pt (s.put P.loc w) z σ = some { S with v := w }) (hW : hp s w r = some W) (hv : Q'.v = W.v)
      (hm : Q'.m = Mode.min S.m W.m)
      (own : 3 ∉ r → Q'.loc = (P.loc.1, P.loc.2 ++ r) ∧ Q'.thr = S.thr ∧ Q'.last = S.last ∧ Q'.m = S.m)
      (far : 3 ∈ r → Q'.loc = W.loc ∧ Q'.thr = W.thr ∧ Q'.last = W.last)

theorem now_new (H : Put c s c' y p e P T w g) {z σ r S Q'} (hS : pt s z σ = some S) (hl : S.loc = P.loc)
    (hS' : pt (s.put P.loc w) z σ = some { S with v := w }) (h : pt (s.put P.loc w) z (σ ++ r) = some Q') :
    Now s P w z (σ ++ r) Q' := by
  have h1 := (H.wfollow (by rfl)).1 (pt_split hS' h)
  obtain ⟨W, k, a, b, d, d', f⟩ := sim (P' := root w) (by rfl) h1
  have : W.m = k := by rw [d']; rfl
  refine .new σ r S W rfl hS hl hS' a b.symm (by rw [d, this]) ?_ (fun h3 => ?_)
  · intro h3
    obtain ⟨a, b, d, e⟩ := flat h1 h3
    exact ⟨by rw [a, hl], b, d, e⟩
  · obtain ⟨a, b, d⟩ := f h3; exact ⟨a.symm, b.symm, d.symm⟩

theorem now (H : Put c s c' y p e P T w g) {z f} (hz : c z = some f) : ∀ q Q', Seen f q →
    pt (s.put P.loc w) z q = some Q' → Now s P w z q Q' := by
  have hgP := pt_get H.hP
  have here : (s.put P.loc w).get P.loc = some w := by simpa [Val.get] using get_in (w := w) hgP []
  have base : ∀ {q Q Q'}, Seen f q → pt s z q = some Q → pt (s.put P.loc w) z q = some Q' → Q'.loc = Q.loc →
      Q'.thr = Q.thr → Q'.last = Q.last → Q'.m = Q.m → (∀ σ S, σ <+: q → σ ≠ q → pt s z σ = some S → S.loc ≠ P.loc) →
      Now s P w z q Q' := by
    intro q Q Q' hf hQ hQ' h1 h2 h3 h4 hu
    by_cases hl : Q.loc = P.loc
    · have hv : Q'.v = w := by
        have := pt_get hQ'; rw [h1, hl, here] at this; exact (Option.some.inj this).symm
      have hS' : pt (s.put P.loc w) z q = some { Q with v := w } := by
        rw [hQ']; cases Q; cases Q'; simp_all
      have := H.now_new (r := []) hQ hl hS' (by simpa using hQ')
      simpa using this
    · have nu : ¬ Under s P z q := by
        rintro ⟨σ, S, a, b, d⟩
        by_cases hσ : σ = q
        · subst hσ; rw [hQ] at b; cases b; exact hl d
        · exact hu σ S a hσ b d
      refine .old Q nu hQ h1 h2 h3 h4 ?_
      exact get_like (fun h => nu (H.above hz hf hQ h)) (pt_get hQ) (h1 ▸ pt_get hQ')
  refine snoc_ind ?_ ?_
  · intro Q' hf h
    obtain ⟨v, hv⟩ := root_get H.I hz
    have hQ : pt s z [] = some ⟨(z, []), [], none, .w, v⟩ := by simp [pt, hv, follow]
    obtain ⟨a, b, d, e⟩ := pt_flat h (by simp)
    exact base hf hQ h a b d e (fun σ S h1 h2 => absurd (List.prefix_nil.1 h1) h2)
  · intro q n ih Q' hf h
    have hsplit := h
    rw [pt_append, Option.bind_eq_some_iff] at hsplit
    obtain ⟨R', hR', hn⟩ := hsplit
    simp only [follow, Option.bind_eq_some_iff, Option.some.injEq, exists_eq_right] at hn
    cases ih R' (seen_pre hf (List.prefix_append _ _)) hR' with
    | new σ r S W hq hS hl hS' _ _ _ _ _ =>
      subst hq
      have := H.now_new (r := r ++ [n]) hS hl hS' (by simpa using h)
      simpa using this
    | old R nu hR h1 h2 h3 h4 like =>
      have nu' : ∀ σ S, σ <+: q ++ [n] → σ ≠ q ++ [n] → pt s z σ = some S → S.loc ≠ P.loc := by
        intro σ S a b d hl
        exact nu ⟨σ, S, (prefix_snoc a).resolve_left b, d, hl⟩
      have fin : ∀ Q, next s R n = some Q → Q'.loc = Q.loc → Q'.thr = Q.thr → Q'.last = Q.last → Q'.m = Q.m →
          Now s P w z (q ++ [n]) Q' :=
        fun Q hQ a b d e => base hf (pt_join hR (by simp [follow, hQ])) h a b d e nu'
      by_cases h3n : n = 3
      · subst h3n
        simp only [next] at hn
        split at hn <;> simp at hn
        rename_i t a hv
        obtain ⟨u, _, rfl⟩ := hn
        have hv' := like.view hv
        have hs' : f.spoiled = false := hf.resolve_right (fun h => h (by simp))
        obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.1 (H.I.live z f q R t a hz hs' hR hv').2.2
        exact fin ⟨t.loc, a, some t.id, Mode.min R.m t.mode, u'⟩ (by simp [next, hv', hu']) rfl rfl rfl (by simp [h4])
      · obtain ⟨a, b, d, e⟩ := next_loc hn h3n
        have : ∃ Q, next s R n = some Q := by
          match n with
          | 0 | 1 | 2 =>
            simp only [next] at hn ⊢
            split at hn <;> simp at hn
            rename_i hv
            rw [hv] at like
            cases hv' : R.v <;> simp_all [Like]
          | 3 => exact absurd rfl h3n
          | n + 4 => simp [next] at hn
        obtain ⟨Q, hQ⟩ := this
        obtain ⟨a', b', d', e'⟩ := next_loc hQ h3n
        exact fin Q hQ (by rw [a, a', h1]) (by rw [b, b', h2]) (by rw [d, d', h3]) (by rw [e, e', h4])

/-! ### The invariant after the write -/

theorem ty_views (H : Put c s c' y p e P T w g) {r W} (h : hp s w r = some W) (h3 : 3 ∈ r ∨ ∃ t a, W.v = .view t a) :
    T.views = true := by
  obtain ⟨u, a, b⟩ := H.W.typed r W h
  rw [H.gT] at a
  cases hT : T.views with
  | true => rfl
  | false =>
    obtain ⟨h1, h2⟩ := views_reach hT a
    rcases h3 with h3 | ⟨t, k, hv⟩
    · exact absurd h3 h1
    · rw [hv] at b; have := fits_view b; rw [h2] at this; cases this

/-- The type of the written place, from wherever it is reached. -/
theorem ty_here (H : Put c s c' y p e P T w g) {z f σ S} (h : c z = some f) (hf : Seen f σ) (hS : pt s z σ = some S)
    (hl : S.loc = P.loc) : f.ty.reach σ = some T := by
  obtain ⟨a, a1, a2⟩ := H.I.home z f σ S h hf hS
  obtain ⟨b, b1, b2⟩ := H.I.home y e _ P H.hy (.inl H.hs) H.hP
  rw [hl, b1] at a1; cases a1
  rw [← a2, hl, b2, H.hT]

/-- Who reaches the written place now holds what the value holds. -/
theorem gives (H : Put c s c' y p e P T w g) {z f f' σ S r W} (hz : c z = some f) (hz' : c' z = some f')
    (hf : Seen f σ) (hS : pt s z σ = some S) (hl : S.loc = P.loc) (hW : hp s w r = some W)
    (h3 : 3 ∈ r ∨ ∃ t a, W.v = .view t a) : ∀ b ∈ g.bound, b ∈ f'.bound ∧ b.1.1 ≠ z := by
  have hT := H.ty_views hW h3
  obtain ⟨f0, a, _, _, _, _, d, _⟩ := H.ent z f' hz'
  rw [hz] at a; cases a
  refine d hT ?_ (H.dest hz hf hS (by rw [hl]; exact ⟨rfl, .inl List.prefix_rfl⟩))
  cases hv : f.ty.views with
  | true => rfl
  | false =>
    have := (views_reach hv (H.ty_here hz hf hS hl)).2
    rw [hT] at this; cases this

theorem conf {a b a' b' : Mode} (h1 : a = .w → a' = .w) (h2 : b = .w → b' = .w) (h : conflict a b = true) :
    conflict a' b' = true := by
  cases a <;> cases b <;> cases a' <;> cases b' <;> simp_all [conflict]

theorem conf_symm {a b : Mode} (h : conflict a b = true) : conflict b a = true := by rw [conflict_comm]; exact h

theorem Names_mono {f f' : Ent} {x q m up} (h : ∀ b ∈ f.bound, b ∈ f'.bound) (hn : Names f x q m up) :
    Names f' x q m up := by obtain ⟨r, j, hb, h1⟩ := hn; exact ⟨r, j, h _ hb, h1⟩

theorem min_r' (g : Mode) : Mode.min g .r = .r := by cases g <;> rfl

theorem near_up {l m : Loc} {r} (h : Near m (l.1, l.2 ++ r)) : Near m l := ⟨h.1, along_left h.2⟩

/-- A way that is still there leads where it did, down to the written place. -/
theorem still (H : Put c s c' y p e P T w g) {z f q Q' σ R} (hz : c z = some f) (hf : Seen f q)
    (hQ' : pt (s.put P.loc w) z q = some Q') (hσ : σ <+: q) (hR : pt s z σ = some R)
    (hu : ∀ τ S, τ <+: σ → pt s z τ = some S → S.loc = P.loc → τ = σ) :
    ∃ R', pt (s.put P.loc w) z σ = some R' ∧ R'.loc = R.loc := by
  obtain ⟨u, rfl⟩ := hσ
  rw [pt_append, Option.bind_eq_some_iff] at hQ'
  obtain ⟨R', hR', _⟩ := hQ'
  refine ⟨R', hR', ?_⟩
  cases H.now hz σ R' (seen_pre hf (List.prefix_append _ _)) hR' with
  | old Q _ h a => rw [hR] at h; cases h; exact a
  | new τ r S W hq hS hl hS' _ _ _ _ _ =>
    have := hu τ S ⟨r, hq.symm⟩ hS hl
    subst this
    rw [hR] at hS; cases hS
    rw [hR'] at hS'; cases hS'
    rfl

theorem at_old (H : Put c s c' y p e P T w g) {z f q Q' l} (hz : c z = some f) (hf : Seen f q)
    (hQ' : pt (s.put P.loc w) z q = some Q') (nu : ¬ Under s P z q) (h : At s z q l) :
    At (s.put P.loc w) z q l := by
  obtain ⟨σ, R, h1, h2, h3⟩ := h
  obtain ⟨R', a, b⟩ := H.still hz hf hQ' h1 h2 (fun τ S h4 h5 h6 => absurd ⟨τ, S, h4.trans h1, h5, h6⟩ nu)
  exact ⟨σ, R', h1, a, b.trans h3⟩

theorem at_new (H : Put c s c' y p e P T w g) {z f σ r S Q' l} (hz : c z = some f) (hf : Seen f (σ ++ r))
    (hQ' : pt (s.put P.loc w) z (σ ++ r) = some Q') (hS : pt s z σ = some S) (hl : S.loc = P.loc) (h : At s z σ l) :
    At (s.put P.loc w) z (σ ++ r) l := by
  obtain ⟨τ, R, h1, h2, h3⟩ := h
  have h1' := h1.trans (List.prefix_append σ r)
  obtain ⟨R', a, b⟩ := H.still hz hf hQ' h1' h2 (fun ρ S' h4 h5 h6 => by
    have := H.same_way hz hf (h4.trans h1') (List.prefix_append σ r) h5 hS h6 hl
    subst this
    exact List.IsPrefix.eq_of_length h4 (Nat.le_antisymm h4.length_le h1.length_le))
  exact ⟨τ, R', h1', a, b.trans h3⟩

/-- `Q` is not under the written place, `Q'` is in it, and they are near: `Q` is above. -/
theorem over (H : Put c s c' y p e P T w g) {z f q Q r} (h : c z = some f) (hf : Seen f q)
    (hQ : pt s z q = some Q) (nu : ¬ Under s P z q) (hl : Near Q.loc (P.loc.1, P.loc.2 ++ r)) :
    Near Q.loc P.loc ∧ Q.loc.2 <+: P.loc.2 := by
  have n := near_up hl
  refine ⟨n, n.2.resolve_right fun h' => nu (H.above h hf hQ ⟨n.1.symm, h'⟩)⟩

/-- Two variables, neither under the written place or one of them. -/
theorem rel_one (H : Put c s c' y p e P T w g) {z u f fu f' fu' q r σ Q Q' R' S W} (ne : z ≠ u)
    (hz : c z = some f) (hu : c u = some fu) (hz' : c' z = some f') (hu' : c' u = some fu')
    (hf : Seen f q) (hfu : Seen fu (σ ++ r))
    (hQ' : pt (s.put P.loc w) z q = some Q') (hR' : pt (s.put P.loc w) u (σ ++ r) = some R')
    (nu : ¬ Under s P z q) (hQ : pt s z q = some Q) (a1 : Q'.loc = Q.loc) (a2 : Q'.thr = Q.thr)
    (a3 : Q'.last = Q.last) (a4 : Q'.m = Q.m)
    (hS : pt s u σ = some S) (hl : S.loc = P.loc) (hW : hp s w r = some W) (hm : R'.m = Mode.min S.m W.m)
    (own : 3 ∉ r → R'.loc = (P.loc.1, P.loc.2 ++ r) ∧ R'.thr = S.thr ∧ R'.last = S.last ∧ R'.m = S.m)
    (far : 3 ∈ r → R'.loc = W.loc ∧ R'.thr = W.thr ∧ R'.last = W.last)
    (near : Near Q'.loc R'.loc) (hc : conflict Q'.m R'.m = true) :
    Made (s.put P.loc w) fu' R' z q Q' ∨ Made (s.put P.loc w) f' Q' u (σ ++ r) R' := by
  obtain ⟨f0, k1, _, _, k2, _⟩ := H.ent z f' hz'
  rw [hz] at k1; cases k1
  obtain ⟨fu0, k1, _, _, k3, _⟩ := H.ent u fu' hu'
  rw [hu] at k1; cases k1
  have hfσ := seen_pre hfu (List.prefix_append σ r)
  by_cases h3 : 3 ∈ r
  · left
    obtain ⟨b1, b2, b3⟩ := far h3
    have hw : R'.m = .w → W.m = .w := by
      intro h; rw [hm] at h; cases hx : W.m with
      | w => rfl
      | r => rw [hx, min_r'] at h; cases h
    rw [a1, b1] at near
    rw [a4] at hc
    obtain ⟨d1, d2, d3⟩ := H.W.rel r W z f q Q h3 hW hz hf hQ near.symm (conf_symm (conf id hw hc))
    have hg := H.gives hu hu' hfσ hS hl hW (.inl h3)
    refine ⟨?_, fun i hi => by rw [b2]; exact d2 i (a3 ▸ hi), fun hle => ?_⟩
    · obtain ⟨ρ, j, hb, x1, x2, x3⟩ := d1
      exact ⟨ρ, j, (hg _ hb).1, x1, fun h => x2 (hw h), fun hle => x3 (by rwa [b1, a1] at hle)⟩
    · rw [b1, a1] at hle
      obtain ⟨x1, x2⟩ := d3 hle
      exact ⟨by rw [b1]; exact H.at_old hz hf hQ' nu x1, fun h => a4.trans (x2 (hw h))⟩
  · obtain ⟨b1, b2, b3, b4⟩ := own h3
    rw [a1, b1] at near
    obtain ⟨n1, n2⟩ := H.over hz hf hQ nu near
    have no : ¬ P.loc.2 <+: Q.loc.2 := fun h => nu (H.above hz hf hQ ⟨n1.1.symm, h⟩)
    rw [a4, b4] at hc
    rcases H.I.rel z u f fu q σ Q S ne hz hu hf hfσ hQ hS (by rw [hl]; exact n1) hc with ⟨d1, d2, _⟩ | ⟨d1, d2, d3⟩
    · left
      refine ⟨?_, fun i hi => by rw [b2]; exact d2 i (a3 ▸ hi), fun hle => ?_⟩
      · obtain ⟨ρ, j, hb, x1, x2, x3⟩ := d1
        refine ⟨ρ, j, k3 _ hb, x1, fun h => x2 (b4 ▸ h), fun hle => absurd ?_ no⟩
        rw [b1, a1] at hle; exact (List.prefix_append _ _).trans hle
      · rw [b1, a1] at hle; exact absurd ((List.prefix_append _ _).trans hle) no
    · right
      have hle : Q.loc.2 <+: S.loc.2 := by rw [hl]; exact n2
      obtain ⟨x4, x5⟩ := d3 hle
      refine ⟨?_, fun i hi => by rw [a2]; exact d2 i (b3 ▸ hi), fun _ => ⟨?_, fun h => ?_⟩⟩
      · obtain ⟨ρ, j, hb, _, x2, x3⟩ := d1
        have := (x3 hle).trans (List.prefix_append σ r)
        exact ⟨ρ, j, k2 _ hb, .inl this, fun h => x2 (a4 ▸ h), fun _ => this⟩
      · rw [a1]; exact H.at_new hu hfu hR' hS hl x4
      · rw [b4]; exact x5 (a4 ▸ h)

/-- Two variables that both reach into the written value, the second made from the first. -/
theorem rel_two (H : Put c s c' y p e P T w g) {z u f fu fu' σ1 r1 r2 S1 S2 W1 W2 Q' R'}
    (hz : c z = some f) (hu : c u = some fu) (hu' : c' u = some fu') (hf : Seen f (σ1 ++ r1))
    (hQ' : pt (s.put P.loc w) z (σ1 ++ r1) = some Q')
    (hS1 : pt s z σ1 = some S1) (hl1 : S1.loc = P.loc) (hl2 : S2.loc = P.loc)
    (hS1' : pt (s.put P.loc w) z σ1 = some { S1 with v := w })
    (hW1 : hp s w r1 = some W1) (hW2 : hp s w r2 = some W2)
    (hm1 : Q'.m = Mode.min S1.m W1.m) (hm2 : R'.m = Mode.min S2.m W2.m)
    (own1 : 3 ∉ r1 → Q'.loc = (P.loc.1, P.loc.2 ++ r1) ∧ Q'.thr = S1.thr ∧ Q'.last = S1.last ∧ Q'.m = S1.m)
    (far1 : 3 ∈ r1 → Q'.loc = W1.loc ∧ Q'.thr = W1.thr ∧ Q'.last = W1.last)
    (own2 : 3 ∉ r2 → R'.loc = (P.loc.1, P.loc.2 ++ r2) ∧ R'.thr = S2.thr ∧ R'.last = S2.last ∧ R'.m = S2.m)
    (far2 : 3 ∈ r2 → R'.loc = W2.loc ∧ R'.thr = W2.thr ∧ R'.last = W2.last)
    (near : Near Q'.loc R'.loc) (hc : conflict Q'.m R'.m = true)
    (M : Made s fu S2 z σ1 S1) : Made (s.put P.loc w) fu' R' z (σ1 ++ r1) Q' := by
  obtain ⟨fu0, k1, _, _, k3, _⟩ := H.ent u fu' hu'
  rw [hu] at k1; cases k1
  obtain ⟨⟨ρ, j, hb, _, x2, x3⟩, M2, M3⟩ := M
  have eq : S2.loc.2 <+: S1.loc.2 := by rw [hl1, hl2]; exact List.prefix_rfl
  have hρ := (x3 eq).trans (List.prefix_append σ1 r1)
  have w2 : R'.m = .w → S2.m = .w := by rw [hm2]; exact mode_le
  have nm : Names fu' z (σ1 ++ r1) R'.m (R'.loc.2 <+: Q'.loc.2) :=
    ⟨ρ, j, k3 _ hb, .inl hρ, fun h => x2 (w2 h), fun _ => hρ⟩
  -- the place that `r2` leads to is on the way when `r2` begins `r1`
  have pass : r2 <+: r1 → At (s.put P.loc w) z (σ1 ++ r1) R'.loc := by
    rintro ⟨x, rfl⟩
    have hp1 := hQ'
    rw [← List.append_assoc, pt_append, Option.bind_eq_some_iff] at hp1
    obtain ⟨A, hA, _⟩ := hp1
    refine ⟨σ1 ++ r2, A, ⟨x, by simp⟩, hA, ?_⟩
    cases H.now_new hS1 hl1 hS1' hA with
    | old _ nu => exact absurd ⟨σ1, S1, List.prefix_append _ _, hS1, hl1⟩ nu
    | new σ r S W hq hS hl hS' hW _ _ own far =>
      have := H.same_way hz (seen_pre hf ⟨x, by simp⟩) (List.prefix_append σ1 r2) (hq ▸ List.prefix_append σ r) hS1 hS hl1 hl
      subst this
      have := List.append_cancel_left hq
      subst this
      rw [hW2] at hW; cases hW
      by_cases h3 : 3 ∈ r2
      · rw [(far h3).1, (far2 h3).1]
      · rw [(own h3).1, (own2 h3).1]
  by_cases h3 : 3 ∈ r1 <;> by_cases h4 : 3 ∈ r2
  · obtain ⟨b1, b2, b3⟩ := far1 h3
    obtain ⟨d1, d2, d3⟩ := far2 h4
    rw [b1, d1] at near
    have cw : conflict W1.m W2.m = true := by
      refine conf ?_ ?_ hc
      · rw [hm1]; intro h; cases hx : W1.m with
        | w => rfl
        | r => rw [hx, min_r'] at h; cases h
      · rw [hm2]; intro h; cases hx : W2.m with
        | w => rfl
        | r => rw [hx, min_r'] at h; cases h
    -- one leads on from the other inside the value, without a view
    have same : W1.thr = W2.thr ∧ W1.last = W2.last ∧ W1.m = W2.m ∧ (W2.loc.2 <+: W1.loc.2 → r2 <+: r1) := by
      rcases H.W.apart r1 r2 W1 W2 h3 h4 hW1 hW2 near cw with ⟨x, rfl⟩ | ⟨x, rfl⟩
      · have hx := H.W.noloop r1 x W1 W2 h3 hW1 hW2 near
        have := hW2
        rw [hp, follow_append, show follow s (root w) r1 = some W1 from hW1] at this
        obtain ⟨a, b, d, e⟩ := flat this hx
        refine ⟨b.symm, d.symm, e.symm, fun hle => ?_⟩
        rw [a] at hle; have := self_append hle; subst this; simp
      · have hx := H.W.noloop r2 x W2 W1 h4 hW2 hW1 near.symm
        have := hW1
        rw [hp, follow_append, show follow s (root w) r2 = some W2 from hW2] at this
        obtain ⟨a, b, d, e⟩ := flat this hx
        exact ⟨b, d, e, fun _ => List.prefix_append _ _⟩
    refine ⟨nm, fun i hi => ?_, fun hle => ⟨pass (same.2.2.2 (by rwa [b1, d1] at hle)), fun h => ?_⟩⟩
    · rw [d2, ← same.1]
      exact follow_last (by simp [root]) (fun q R t a hR hv => (H.W.live q R t a hR hv).2.1) hW1 i (b3 ▸ hi)
    · have h1 := w2 h
      rw [hm1, (M3 eq).2 h1, same.2.2.1]
      rw [hm2, h1] at h; exact h
  · exact absurd (near_up ((far1 h3).1 ▸ (own2 h4).1 ▸ near)).symm (H.far h3 hW1)
  · exact absurd (near_up ((far2 h4).1 ▸ (own1 h3).1 ▸ near.symm)).symm (H.far h4 hW2)
  · obtain ⟨b1, b2, b3, b4⟩ := own1 h3
    obtain ⟨d1, d2, d3, d4⟩ := own2 h4
    refine ⟨nm, fun i hi => by rw [d2]; exact M2 i (b3 ▸ hi), fun hle => ⟨pass ?_, fun h => ?_⟩⟩
    · rw [b1, d1] at hle; exact (List.prefix_append_right_inj _).1 hle
    · rw [b4]; exact (M3 eq).2 (d4 ▸ h)

/-- A view that is not under the written place leads to it or past it, but not into it. -/
theorem leads (H : Put c s c' y p e P T w g) {z f q Q t a} (hz : c z = some f) (hf : f.spoiled = false)
    (nu : ¬ Under s P z q) (hQ : pt s z q = some Q) (hv : Q.v = .view t a) (hl : P.loc.1 = t.loc.1 ∧ P.loc.2 <+: t.loc.2) :
    t.loc = P.loc := by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (H.I.live z f q Q t a hz hf hQ hv).2.2
  have ht := target hQ hv hu
  obtain ⟨σ, S, h1, h2, h3⟩ := H.above hz (.inl hf) ht hl
  rcases prefix_snoc h1 with rfl | h1
  · rw [ht] at h2; cases h2; exact h3
  · exact absurd ⟨σ, S, h1, h2, h3⟩ nu

theorem still_some (H : Put c s c' y p e P T w g) {m : Loc} (h : (s.get m).isSome)
    (hl : P.loc.1 = m.1 ∧ P.loc.2 <+: m.2 → m = P.loc) : ((s.put P.loc w).get m).isSome := by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 h
  by_cases hn : Near P.loc m
  · obtain ⟨h1, h2 | ⟨r, hr⟩⟩ := hn
    · rw [hl ⟨h1, h2⟩]
      have := get_in (w := w) (pt_get H.hP) []
      simp [Val.get] at this
      rw [this]; rfl
    · have : P.loc = (m.1, m.2 ++ r) := by rw [hr, ← h1]
      rw [this, get_up hu]; rfl
  · rw [get_off hn, hu]; rfl

theorem wview (H : Put c s c' y p e P T w g) {r W t a} (hW : hp s w r = some W) (hv : W.v = .view t a) :
    ¬ Near P.loc t.loc := by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (H.W.live r W t a hW hv).2.2
  have : hp s w (r ++ [3]) = some ⟨t.loc, a, some t.id, Mode.min W.m t.mode, u⟩ := by
    simp only [hp] at hW ⊢
    rw [follow_append, hW]; simp [follow, next, hv, hu]
  exact H.far (by simp) this

/-- The written place is reached in one way only by whoever may write it. -/
theorem one_way (H : Put c s c' y p e P T w g) {z f σ1 σ2 S1 S2} (hz : c z = some f) (hf : f.spoiled = false)
    (h1 : pt s z σ1 = some S1) (h2 : pt s z σ2 = some S2) (l1 : S1.loc = P.loc) (l2 : S2.loc = P.loc)
    (hc : conflict S1.m S2.m = true) : σ1 = σ2 := by
  rcases H.I.apart z f σ1 σ2 S1 S2 hz hf h1 h2 (by rw [l1, l2]; exact ⟨rfl, .inl List.prefix_rfl⟩) hc with a | a
  · exact H.same_way hz (.inl hf) a List.prefix_rfl h1 h2 l1 l2
  · exact H.same_way hz (.inl hf) List.prefix_rfl a h1 h2 l1 l2

/-- Whoever passes the written place may write it. -/
theorem writes (H : Put c s c' y p e P T w g) {z f σ S} (hz : c z = some f) (hf : Seen f σ)
    (hS : pt s z σ = some S) (hl : S.loc = P.loc) : S.m = .w := by
  have near : Near P.loc S.loc := by rw [hl]; exact ⟨rfl, .inl List.prefix_rfl⟩
  by_cases hzy : z = y
  · subst hzy
    rw [H.hy] at hz; cases hz
    have := H.one_way H.hy H.hs H.hP hS rfl hl (by rw [H.hm]; exact conflict_w _)
    subst this
    rw [H.hP] at hS; cases hS; exact H.hm
  · exact ((H.maker hzy hz hf hS near).1.2.2 (by rw [hl]; exact List.prefix_rfl)).2 H.hm

/-- **Writing a held value into a place keeps the invariant.** -/
theorem inv (H : Put c s c' y p e P T w g) : Inv c' (s.put P.loc w) := by
  have ent : ∀ {z f'}, c' z = some f' → ∃ f, c z = some f ∧ f'.ty = f.ty ∧ (∀ q, Seen f' q → Seen f q) ∧
      f'.spoiled = f.spoiled ∧ (∀ b ∈ f.bound, b ∈ f'.bound) := by
    intro z f' h
    obtain ⟨f, a, b, d, k, _⟩ := H.ent z f' h
    exact ⟨f, a, b, fun q h => by simpa [Seen, d] using h, d, k⟩
  have tyof : ∀ {x h}, c x = some h → ∃ h', c' x = some h' ∧ h'.ty = h.ty := by
    intro x h hx
    have := H.dom x
    rw [hx] at this
    obtain ⟨h', hh'⟩ := Option.isSome_iff_exists.1 this
    obtain ⟨f, a, b, _⟩ := ent hh'
    rw [hx] at a; cases a
    exact ⟨h', hh', b⟩
  have wmode : ∀ {a b : Mode}, Mode.min a b = .w → b = .w := by
    intro a b h; cases b with
    | w => rfl
    | r => rw [min_r'] at h; cases h
  constructor
  · intro x
    rw [H.dom, H.I.dom]
    simp only [St.put]
    split <;> simp
  · intro z f' q Q' h hs h'
    obtain ⟨f, a, b, d, _⟩ := ent h
    rw [b]
    cases H.now a q Q' (d q hs) h' with
    | old Q _ hQ _ _ _ _ like =>
      obtain ⟨t, h1, h2⟩ := H.I.typed z f q Q a (d q hs) hQ
      exact ⟨t, h1, like.fits h2⟩
    | new σ r S W hq hS hl _ hW hv _ _ _ =>
      subst hq
      rw [reach_append, H.ty_here a (seen_pre (d _ hs) (List.prefix_append _ _)) hS hl, hv]
      have := H.W.typed r W hW
      rwa [H.gT] at this
  · intro z f' q Q' t k h hs h' hv
    obtain ⟨f, a, b, d, d', _⟩ := ent h
    cases H.now a q Q' (d q (.inl hs)) h' with
    | old Q nu hQ _ _ _ _ like =>
      have hv' := like.view hv
      obtain ⟨h1, h2, h3⟩ := H.I.live z f q Q t k a (d' ▸ hs) hQ hv'
      exact ⟨h1, h2, H.still_some h3 (H.leads a (d' ▸ hs) nu hQ hv')⟩
    | new σ r S W hq hS hl _ hW hv' _ _ _ =>
      obtain ⟨h1, h2, h3⟩ := H.W.live r W t k hW (hv' ▸ hv)
      refine ⟨h1, h2, ?_⟩
      rw [get_off (H.wview hW (hv' ▸ hv))]; exact h3
  · intro z u f' fu' q r Q' R' ne h1 h2 s1 s2 p1 p2 near hc
    obtain ⟨f, a, _, d, _, k⟩ := ent h1
    obtain ⟨fu, a', _, d', _, k'⟩ := ent h2
    have n1 := H.now a q Q' (d q s1) p1
    have n2 := H.now a' r R' (d' r s2) p2
    cases n1 with
    | old Q nu hQ x1 x2 x3 x4 _ =>
      cases n2 with
      | old R nu' hR y1 y2 y3 y4 _ =>
        rw [x1, y1] at near
        rw [x4, y4] at hc
        rcases H.I.rel z u f fu q r Q R ne a a' (d q s1) (d' r s2) hQ hR near hc with ⟨m1, m2, m3⟩ | ⟨m1, m2, m3⟩
        · refine .inl ⟨by rw [y4, y1, x1]; exact Names_mono k' m1, by rw [x3, y2]; exact m2, ?_⟩
          rw [y1, x1, y4, x4]
          exact fun h => ⟨H.at_old a (d q s1) p1 nu (m3 h).1, (m3 h).2⟩
        · refine .inr ⟨by rw [y1, x1, x4]; exact Names_mono k m1, by rw [y3, x2]; exact m2, ?_⟩
          rw [y1, x1, y4, x4]
          exact fun h => ⟨H.at_old a' (d' r s2) p2 nu' (m3 h).1, (m3 h).2⟩
      | new σ r' S W hq hS hl _ hW _ hm own far =>
        subst hq
        exact H.rel_one ne a a' h1 h2 (d q s1) (d' _ s2) p1 p2 nu hQ x1 x2 x3 x4 hS hl hW hm own far near hc
    | new σ q' S W hq hS hl hS' hW _ hm own far =>
      subst hq
      cases n2 with
      | old R nu' hR y1 y2 y3 y4 _ =>
        exact (H.rel_one (Ne.symm ne) a' a h2 h1 (d' r s2) (d _ s1) p2 p1 nu' hR y1 y2 y3 y4 hS hl hW hm own far
          near.symm (conf_symm hc)).symm
      | new σ2 r' S2 W2 hq hS2 hl2 hS2' hW2 _ hm2 own2 far2 =>
        subst hq
        have f1 := seen_pre (d _ s1) (List.prefix_append σ q')
        have f2 := seen_pre (d' _ s2) (List.prefix_append σ2 r')
        have hw := H.writes a f1 hS hl
        rcases H.I.rel z u f fu σ σ2 S S2 ne a a' f1 f2 hS hS2 (by rw [hl, hl2]; exact ⟨rfl, .inl List.prefix_rfl⟩)
          (by rw [hw]; exact conflict_w _) with M | M
        · exact .inl (H.rel_two a a' h2 (d _ s1) p1 hS hl hl2 hS' hW hW2 hm hm2 own far own2 far2 near hc M)
        · exact .inr (H.rel_two a' a h1 (d' _ s2) p2 hS2 hl2 hl hS2' hW2 hW hm2 hm own2 far2 own far near.symm
            (conf_symm hc) M)
  · intro z f' q r Q' R' h hs p1 p2 near hc
    obtain ⟨f, a, _, d, d', k⟩ := ent h
    have hs' : f.spoiled = false := d' ▸ hs
    have mix : ∀ {q σ r : List Nat} {Q' R' Q S W : Pt}, pt (s.put P.loc w) z q = some Q' → ¬ Under s P z q → pt s z q = some Q →
        Q'.loc = Q.loc → Q'.m = Q.m → pt s z σ = some S → S.loc = P.loc → hp s w r = some W →
        R'.m = Mode.min S.m W.m →
        (3 ∉ r → R'.loc = (P.loc.1, P.loc.2 ++ r) ∧ R'.thr = S.thr ∧ R'.last = S.last ∧ R'.m = S.m) →
        (3 ∈ r → R'.loc = W.loc ∧ R'.thr = W.thr ∧ R'.last = W.last) →
        Near Q'.loc R'.loc → conflict Q'.m R'.m = true → Along q (σ ++ r) := by
      intro q σ r Q' R' Q S W _ nu hQ x1 x4 hS hl hW hm own far near hc
      by_cases h3 : 3 ∈ r
      · exfalso
        rw [x1, (far h3).1] at near
        rw [x4] at hc
        obtain ⟨⟨ρ, j, hb, _⟩, _⟩ := H.W.rel r W z f q Q h3 hW a (.inl hs') hQ near.symm
          (conf_symm (conf id (fun h => wmode (hm ▸ h)) hc))
        exact (H.gives a h (.inl hs') hS hl hW (.inl h3) _ hb).2 rfl
      · rw [x1, (own h3).1] at near
        rw [x4, (own h3).2.2.2] at hc
        rcases H.I.apart z f q σ Q S a hs' hQ hS (by rw [hl]; exact near_up near) hc with h | h
        · exact .inl (h.trans (List.prefix_append _ _))
        · exact absurd ⟨σ, S, h, hS, hl⟩ nu
    have n1 := H.now a q Q' (.inl hs') p1
    have n2 := H.now a r R' (.inl hs') p2
    cases n1 with
    | old Q nu hQ x1 x2 x3 x4 _ =>
      cases n2 with
      | old R nu' hR y1 y2 y3 y4 _ =>
        rw [x1, y1] at near
        rw [x4, y4] at hc
        exact H.I.apart z f q r Q R a hs' hQ hR near hc
      | new σ r' S W hq hS hl _ hW _ hm own far =>
        subst hq
        exact mix p1 nu hQ x1 x4 hS hl hW hm own far near hc
    | new σ q' S W hq hS hl hS' hW _ hm own far =>
      subst hq
      cases n2 with
      | old R nu' hR y1 y2 y3 y4 _ =>
        exact (mix p2 nu' hR y1 y4 hS hl hW hm own far near.symm (conf_symm hc)).symm
      | new σ2 r' S2 W2 hq hS2 hl2 hS2' hW2 _ hm2 own2 far2 =>
        subst hq
        have hw := H.writes a (.inl hs') hS hl
        have := H.one_way a hs' hS hS2 hl hl2 (by rw [hw]; exact conflict_w _)
        subst this
        refine along_shift.2 ?_
        by_cases h3 : 3 ∈ q' <;> by_cases h4 : 3 ∈ r'
        · rw [(far h3).1, (far2 h4).1] at near
          exact H.W.apart q' r' W W2 h3 h4 hW hW2 near
            (conf (fun h => wmode (hm ▸ h)) (fun h => wmode (hm2 ▸ h)) hc)
        · exact absurd (near_up ((far h3).1 ▸ (own2 h4).1 ▸ near)).symm (H.far h3 hW)
        · exact absurd (near_up ((far2 h4).1 ▸ (own h3).1 ▸ near.symm)).symm (H.far h4 hW2)
        · have := near.2
          rw [(own h3).1, (own2 h4).1] at this
          exact along_shift.1 this
  · intro z f' q r Q' R' h hs p1 p2 near
    obtain ⟨f, a, _, d, d', k⟩ := ent h
    have hs' : f.spoiled = false := d' ▸ hs
    have n1 := H.now a q Q' (.inl hs') p1
    have n2 := H.now a _ R' (.inl hs') p2
    cases n1 with
    | old Q nu hQ x1 x2 x3 x4 _ =>
      cases n2 with
      | old R nu' hR y1 y2 y3 y4 _ =>
        rw [x1, y1] at near
        exact H.I.noloop z f q r Q R a hs' hQ hR near
      | new σ r' S W hq hS hl _ hW _ hm own far =>
        -- the way goes on to the written place, so that all of it may write
        have hx : ∃ x, σ = q ++ x := by
          rcases prefix_total (List.prefix_append q r) (hq ▸ List.prefix_append σ r') with ⟨x, hx⟩ | hx
          · exact ⟨x, hx.symm⟩
          · exact absurd ⟨σ, S, hx, hS, hl⟩ nu
        obtain ⟨x, rfl⟩ := hx
        have hr : r = x ++ r' := by simpa using hq
        subst hr
        by_cases h3 : 3 ∈ r'
        · exfalso
          rw [x1, (far h3).1] at near
          have hQm : Q.m = .w := by
            obtain ⟨_, g0, _, _, k1, _⟩ := sim (by rfl : _ = Pt.v Q) (pt_split hQ hS)
            rw [H.writes a (.inl hs') hS hl] at k1
            exact mode_le k1.symm
          obtain ⟨⟨ρ, j, hb, _⟩, _⟩ := H.W.rel r' W z f q Q h3 hW a (.inl hs') hQ near.symm
            (by rw [hQm, conflict_comm]; exact conflict_w _)
          exact (H.gives a h (.inl hs') hS hl hW (.inl h3) _ hb).2 rfl
        · rw [x1, (own h3).1] at near
          have := H.I.noloop z f q x Q S a hs' hQ hS (by rw [hl]; exact near_up near)
          simp [this, h3]
    | new σ q' S W hq hS hl hS' hW _ hm own far =>
      subst hq
      cases n2 with
      | old R nu' => exact absurd ⟨σ, S, ⟨q' ++ r, by simp⟩, hS, hl⟩ nu'
      | new σ2 r' S2 W2 hq hS2 hl2 hS2' hW2 _ hm2 own2 far2 =>
        have := H.same_way a (.inl hs') (q := σ ++ q' ++ r) ⟨q' ++ r, by simp⟩ (hq ▸ List.prefix_append σ2 r') hS hS2 hl hl2
        subst this
        have hr : q' ++ r = r' := by simpa using hq
        subst hr
        by_cases h3 : 3 ∈ q'
        · rw [(far h3).1, (far2 (by simp [h3])).1] at near
          exact H.W.noloop q' r W W2 h3 hW hW2 near
        · intro h4
          have h5 : 3 ∈ q' ++ r := by simp [h4]
          exact H.far h5 hW2 (near_up ((far2 h5).1 ▸ (own h3).1 ▸ near.symm)).symm
  · intro z u f' fu' q r Q' R' t k h1 h2 s1 s2 p1 p2 hv hw near
    obtain ⟨f, a, _, d, _, kz⟩ := ent h1
    obtain ⟨fu, a', _, d', d'', ku⟩ := ent h2
    have s2' : fu.spoiled = false := d'' ▸ s2
    have n1 := H.now a q Q' (d q s1) p1
    have n2 := H.now a' r R' (.inl s2') p2
    cases n1 with
    | old Q nu hQ x1 x2 x3 x4 _ =>
      rw [x1] at near
      cases n2 with
      | old R nu' hR y1 y2 y3 y4 like =>
        rw [x1, x2]
        exact (H.I.reads z u f fu q r Q R t k a a' (d q s1) s2' hQ hR (like.view hv) hw near).imp id
          (fun ⟨ne, m⟩ => ⟨ne, Names_mono ku m⟩)
      | new σ r' S W hq hS hl _ hW hv' hm own far =>
        rw [x1, x2]
        have hv2 := hv'.symm.trans hv
        refine (H.W.out r' W t k z f q Q hW hv2 hw a (d q s1) hQ near).imp id ?_
        rintro ⟨ρ, j, hb, m⟩
        obtain ⟨m1, m2⟩ := H.gives a' h2 (.inl s2') hS hl hW (.inr ⟨t, k, hv2⟩) _ hb
        exact ⟨m2, ρ, j, m1, m⟩
    | new σ q' S W hq hS hl hS' hW _ hm own far =>
      subst hq
      have f1 := seen_pre (d _ s1) (List.prefix_append σ q')
      by_cases h3 : 3 ∈ q'
      · left
        obtain ⟨b1, b2, _⟩ := far h3
        rw [b1] at near
        rw [b2]
        cases n2 with
        | old R nu' hR y1 y2 y3 y4 like => exact H.W.into q' W u fu r R t k h3 hW a' s2' hR (like.view hv) hw near
        | new σ2 r' S2 W2 hq hS2 hl2 hS2' hW2 hv' => exact H.W.self q' W r' W2 t k h3 hW hW2 (hv'.symm.trans hv) hw near
      · obtain ⟨b1, b2, _⟩ := own h3
        rw [b1] at near
        have near' := (near_up near.symm).symm
        cases n2 with
        | new σ2 r' S2 W2 hq hS2 hl2 hS2' hW2 hv' => exact absurd near' (H.wview hW2 (hv'.symm.trans hv))
        | old R nu' hR y1 y2 y3 y4 like =>
          have hv2 := like.view hv
          have hle : t.loc.2 <+: P.loc.2 := by
            rcases near'.2 with h | h
            · rw [H.leads a' s2' nu' hR hv2 ⟨near'.1, h⟩]; exact List.prefix_rfl
            · exact h
          rw [b2]
          refine (H.I.reads z u f fu σ r S R t k a a' f1 s2' hS hR hv2 hw (by rw [hl]; exact near')).imp id ?_
          rintro ⟨ne, ρ, j, hb, _, m2, m3⟩
          have := (m3 (by rw [hl]; exact hle)).trans (List.prefix_append σ q')
          exact ⟨ne, ρ, j, ku _ hb, .inl this, m2, fun _ => this⟩
  · intro z f' n Q' h hn hs h'
    obtain ⟨f, a, _, k, _, _, _, nl⟩ := H.ent z f' h
    have hs' : Seen f (emb n) := hs.imp (fun h => k ▸ h) id
    cases H.now a _ Q' hs' h' with
    | old Q nu hQ _ _ _ _ like =>
      rcases nl n hn with ⟨h1, _⟩ | ⟨rfl, n', rfl, _⟩
      · exact like.nil (H.I.nils z f n Q a h1 hs' hQ)
      · exact absurd ⟨emb p, P, by rw [emb_append]; exact List.prefix_append _ _, H.hP, rfl⟩ nu
    | new σ r S W hq hS hl hS' hW hv _ _ _ =>
      have f1 : Seen f σ := seen_pre hs' (hq ▸ List.prefix_append σ r)
      have uniq : z = y → σ = emb p := by
        rintro rfl
        have := a
        rw [H.hy] at this; cases this
        exact H.one_way H.hy H.hs hS H.hP hl rfl (by rw [H.hm, conflict_comm]; exact conflict_w _)
      rcases nl n hn with ⟨h1, h2⟩ | ⟨rfl, n', rfl, h1⟩
      · exfalso
        by_cases hzy : z = y
        · have := uniq hzy
          subst this
          exact h2 hzy (.inr (hq ▸ List.prefix_append _ _))
        · obtain ⟨⟨ρ, j, hb, _, m2, m3⟩, _⟩ := (H.maker hzy a f1 hS (by rw [hl]; exact ⟨rfl, .inl List.prefix_rfl⟩)).1
          have := (m3 (by rw [hl]; exact List.prefix_rfl)).trans (hq ▸ List.prefix_append σ r)
          exact H.I.nilw z y f e n hzy a H.hy H.hs h1 ⟨ρ, j, hb, .inl this, fun _ => m2 H.hm, False.elim⟩
      · have := uniq rfl
        subst this
        rw [emb_append] at hq
        have := List.append_cancel_left hq
        subst this
        rw [hv]; exact H.W.nils n' W h1 hW
  · intro z f' q Q' h hs h'
    obtain ⟨f, a, b, d, _⟩ := ent h
    rw [b]
    cases H.now a q Q' (d q hs) h' with
    | old Q _ hQ x1 _ _ _ _ =>
      obtain ⟨h0, h1, h2⟩ := H.I.home z f q Q a (d q hs) hQ
      obtain ⟨h0', h1', h2'⟩ := tyof h1
      rw [x1]; exact ⟨h0', h1', by rw [h2', h2]⟩
    | new σ r S W hq hS hl _ hW hv _ own far =>
      subst hq
      have f1 := seen_pre (d _ hs) (List.prefix_append σ r)
      by_cases h3 : 3 ∈ r
      · obtain ⟨h0, h1, h2⟩ := H.W.home r W h3 hW
        obtain ⟨h0', h1', h2'⟩ := tyof h1
        rw [(far h3).1]
        refine ⟨h0', h1', ?_⟩
        rw [h2', h2, H.gT, reach_append, H.ty_here a f1 hS hl]; rfl
      · obtain ⟨h0, h1, h2⟩ := H.I.home z f σ S a f1 hS
        obtain ⟨h0', h1', h2'⟩ := tyof h1
        rw [(own h3).1]
        rw [hl] at h1' h2
        exact ⟨h0', h1', by rw [h2', reach_append, reach_append, h2]⟩
  · intro x z fx fz n ne h1 h2 hs hn hN
    obtain ⟨f, a, _, _, _, _, _, nl⟩ := H.ent x fx h1
    obtain ⟨f2, a2, _, k2, _, b2, _⟩ := H.ent z fz h2
    have hs2 : f2.spoiled = false := k2 ▸ hs
    obtain ⟨ρ, j, hb, m⟩ := hN
    rcases nl n hn with ⟨h3, _⟩ | ⟨rfl, n', rfl, _⟩
    · rcases b2 _ hb with hb | ⟨hb, _⟩
      · exact H.I.nilw x z f f2 n ne a a2 hs2 h3 ⟨ρ, j, hb, m⟩
      · exact H.W.nilw x f n a h3 ⟨ρ, j, hb, m⟩
    · rw [emb_append] at m
      rcases b2 _ hb with hb | ⟨hb, _⟩
      · have := not_made (H.quiet z f2 (Ne.symm ne) a2 hs2) ⟨ρ, j, hb, m⟩
        rw [conflict_w] at this; cases this
      · exact H.no ⟨ρ, j, hb, m⟩
  · intro x fx b h1 hs hb
    obtain ⟨f, a, _, k, _, b2, _⟩ := H.ent x fx h1
    rw [H.dom]
    rcases b2 b hb with hb | ⟨hb, hne⟩
    · exact H.I.src x f b a (k ▸ hs) hb
    · exact ⟨hne, H.W.src b hb⟩

end Put
end Vestra.Stores
