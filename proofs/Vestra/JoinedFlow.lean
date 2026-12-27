import Vestra.JoinedLeave
/-
The proof for `Vestra/Joined.lean`, branches and loops. The environment `G` that describes a
run is that of the way really taken. Where ways meet, the function's checker only forgets, so
what it knows is still right (`Sim.forget`). The one fact of step 3 that is new is that a
place found to be nil may be noted as nil (`inv_nil`).
-/
namespace Vestra.Stores
open Vestra (Mode conflict)

theorem pt_picks {q x p} {s : St} : pt { s with picks := q } x p = pt s x p := by
  have : ∀ (p : List Nat) P, follow { s with picks := q } P p = follow s P p := by
    intro p
    induction p with
    | nil => intro P; rfl
    | cons a p ih =>
      intro P
      have : next { s with picks := q } P a = next s P a := by
        match a with
        | 0 | 1 | 2 | 3 => rfl
        | a + 4 => rfl
      simp only [follow, this]
      cases next s P a <;> simp [ih]
  simp only [pt]
  cases s.store x <;> simp [this]

/-- The choices to come are no part of what is known. -/
theorem inv_picks {c : Env} {s : St} (I : Inv c s) (q) : Inv c { s with picks := q } := by
  constructor
  · exact I.dom
  · simpa only [pt_picks] using I.typed
  · simp only [pt_picks]; exact I.live
  · simpa only [pt_picks, Made, At] using I.rel
  · simpa only [pt_picks] using I.apart
  · simpa only [pt_picks] using I.noloop
  · simpa only [pt_picks] using I.reads
  · simpa only [pt_picks] using I.nils
  · simpa only [pt_picks] using I.home
  · exact I.nilw
  · exact I.src

theorem addNils_inv {c : Env} {y p x f} (h : addNils c y [p] x = some f) :
    ∃ e, c x = some e ∧ f.ty = e.ty ∧ f.bound = e.bound ∧ f.spoiled = e.spoiled ∧
      ∀ n ∈ f.nils, n ∈ e.nils ∨ (x = y ∧ n = p) := by
  simp only [addNils, Option.map_eq_some_iff] at h
  obtain ⟨e, h1, h2⟩ := h
  refine ⟨e, h1, ?_⟩
  split at h2 <;> subst h2
  · rename_i hx
    refine ⟨rfl, rfl, rfl, fun n hn => ?_⟩
    simp only [List.mem_append, List.mem_singleton] at hn
    exact hn.imp id fun h => ⟨hx, h⟩
  · exact ⟨rfl, rfl, rfl, fun n hn => .inl hn⟩

/-- A place that holds nil, and that no other variable may write, can be noted as nil. -/
theorem inv_nil {c : Env} {s : St} (I : Inv c s) {y p P} (hP : pt s y (emb p) = some P) (hv : P.v = .nil)
    (hw : ∀ z f, z ≠ y → c z = some f → f.spoiled = false → ¬ Names f y (emb p) .w False) : Inv (addNils c y [p]) s := by
  have dom : ∀ x, (addNils c y [p] x).isSome = (c x).isSome := by intro x; simp [addNils]
  constructor
  · intro x; rw [dom]; exact I.dom x
  · intro x f q Q h hs hp
    obtain ⟨e, h1, h2, h3, h4, _⟩ := addNils_inv h
    rw [h2]; exact I.typed x e q Q h1 (by simpa only [Seen, h4] using hs) hp
  · intro x f q Q t a h hs
    obtain ⟨e, h1, h2, h3, h4, _⟩ := addNils_inv h
    exact I.live x e q Q t a h1 (h4 ▸ hs)
  · intro x z f g q r Q R ne h k hs hs'
    obtain ⟨e, h1, h2, h3, h4, _⟩ := addNils_inv h
    obtain ⟨e', k1, k2, k3, k4, _⟩ := addNils_inv k
    simp only [Made, Names, h3, k3]
    exact I.rel x z e e' q r Q R ne h1 k1 (by simpa only [Seen, h4] using hs) (by simpa only [Seen, k4] using hs')
  · intro x f q r Q R h hs
    obtain ⟨e, h1, h2, h3, h4, _⟩ := addNils_inv h
    exact I.apart x e q r Q R h1 (h4 ▸ hs)
  · intro x f q r Q R h hs
    obtain ⟨e, h1, h2, h3, h4, _⟩ := addNils_inv h
    exact I.noloop x e q r Q R h1 (h4 ▸ hs)
  · intro x z f g q r Q R t a h k hs hs'
    obtain ⟨e, h1, h2, h3, h4, _⟩ := addNils_inv h
    obtain ⟨e', k1, k2, k3, k4, _⟩ := addNils_inv k
    have nm : ∀ {x q m up}, Names g x q m up = Names e' x q m up := by simp [Names, k3]
    rw [nm]
    exact I.reads x z e e' q r Q R t a h1 k1 (by simpa only [Seen, h4] using hs) (k4 ▸ hs')
  · intro x f n Q h hn hs hQ
    obtain ⟨e, h1, h2, h3, h4, h5⟩ := addNils_inv h
    rcases h5 n hn with h5 | ⟨rfl, rfl⟩
    · exact I.nils x e n Q h1 h5 (by simpa only [Seen, h4] using hs) hQ
    · rw [hP] at hQ; cases hQ; exact hv
  · intro x f q Q h hs hp
    obtain ⟨e, h1, h2, h3, h4, _⟩ := addNils_inv h
    obtain ⟨g, g1, g2⟩ := I.home x e q Q h1 (by simpa only [Seen, h4] using hs) hp
    have := dom Q.loc.1
    rw [g1] at this
    obtain ⟨g', hg'⟩ := Option.isSome_iff_exists.1 this
    obtain ⟨g0, k1, k2, _⟩ := addNils_inv hg'
    rw [g1] at k1; cases k1
    exact ⟨g', hg', by rw [k2, g2, h2]⟩
  · intro x z f g n ne h k hs hn
    obtain ⟨e, h1, h2, h3, h4, h5⟩ := addNils_inv h
    obtain ⟨e', k1, k2, k3, k4, _⟩ := addNils_inv k
    have nm : ∀ {x q m up}, Names g x q m up = Names e' x q m up := by simp [Names, k3]
    rw [nm]
    rcases h5 n hn with h5 | ⟨rfl, rfl⟩
    · exact I.nilw x z e e' n ne h1 k1 (k4 ▸ hs) h5
    · exact hw z e' (Ne.symm ne) k1 (k4 ▸ hs)
  · intro x f b h hs hb
    obtain ⟨e, h1, h2, h3, h4, _⟩ := addNils_inv h
    rw [dom]
    exact I.src x e b h1 (h4 ▸ hs) (h3 ▸ hb)

/-- `if y.p == nil`: the look at `y.p`, and what each way then knows. -/
theorem ask_ok {c : Env} {s : St} (I : Inv c s) {y p e A} (h : place c y p .r = some (e, .opt A)) :
    ∃ s1 l t v, at_ s y p .r = .ok (s1, l, t, v) ∧ s1.next = s.next ∧ Inv (access c y p .r) s1 ∧
      ((v = .nil ∧ Inv (addNils (access c y p .r) y [p]) s1) ∨ ∃ w, v = .some_ w) := by
  obtain ⟨P, L, q1, hy, hs, hP, _, hf, q7, _⟩ := access_ok I h
  have I1 := inv_access I q7
  refine ⟨_, _, _, _, q1, rfl, I1, ?_⟩
  have hv : P.v = .nil ∨ ∃ u, P.v = .some_ u := by cases h : P.v <;> simp_all [Fits]
  refine hv.imp (fun hv => ⟨hv, inv_nil I1 (by rw [pt_live (n := s.next)]; exact hP) hv ?_⟩) id
  intro z f _ hz hsf hN
  obtain ⟨g, _, _, b, d, _⟩ := access_inv hz
  have hh := (d hsf).2
  obtain ⟨q, j, h1, h2, h3, _⟩ := hN
  rw [b] at h1
  obtain rfl := h3 rfl
  rw [hit, List.any_eq_false] at hh
  exact hh _ h1 (by simp [overlap_iff.2 h2, conflict])

end Vestra.Stores

namespace Vestra.Stores.Joined

/-! ## Knowing less -/

/-- `f` claims no more than `e`. -/
def LeO : Option Ent → Option Ent → Prop
  | some e, some f => f.ty = e.ty ∧ (∀ n ∈ f.nils, n ∈ e.nils) ∧ (f.spoiled = false → e.spoiled = false) ∧
      ∀ b ∈ e.bound, b ∈ f.bound
  | none, none => True
  | _, _ => False

theorem LeO.refl : ∀ e, LeO e e
  | none => trivial
  | some _ => ⟨rfl, fun _ h => h, id, fun _ h => h⟩

theorem LeO.trans {a b c} (h : LeO a b) (k : LeO b c) : LeO a c := by
  cases a <;> cases b <;> cases c <;> try first | trivial | exact h.elim | exact k.elim
  exact ⟨k.1.trans h.1, fun n hn => h.2.1 n (k.2.1 n hn), fun hs => h.2.2.1 (k.2.2.1 hs), fun b hb => k.2.2.2 b (h.2.2.2 b hb)⟩

theorem Sim.forget [Known] {d σ G0 T N c c' G} (S : Sim d σ G0 T N c G) (h : ∀ y, LeO (c (1, y)) (c' (1, y))) :
    Sim d σ G0 T N c' G := by
  refine ⟨S.pos, S.below, S.slots, fun y => ?_, S.out, S.low, S.ghost, S.up⟩
  have a := S.loc y
  have b := h y
  cases h1 : c (1, y) <;> cases h2 : c' (1, y) <;> cases h3 : G (d, y) <;> rw [h1] at a b <;> rw [h2] at b <;> rw [h3] at a <;>
    try first | trivial | exact a.elim | exact b.elim
  exact ⟨by rw [b.1]; exact a.ty, fun n hn => a.nils n (b.2.1 n hn), fun hs => a.fine (b.2.2.1 hs), fun s hs => (a.img s hs).mono b.2.2.2⟩

/-- Only variables in `ns` exist. -/
def Within (ns : List Nat) (c : Env) : Prop := ∀ y, (c (1, y)).isSome → y ∈ ns

theorem look_eq {ns : List Nat} {g : Nat → Option Ent} {y} :
    look (ns.map fun y => (y, g y)) (1, y) = if y ∈ ns then g y else none := by
  simp only [look, ite_true]
  induction ns with
  | nil => simp
  | cons a ns ih =>
    by_cases h : a = y
    · subst h; simp
    · simp only [List.map_cons, List.find?_cons, beq_eq_false_iff_ne.2 h, ih, List.mem_cons, Ne.symm h, false_or]

theorem join_ok {ns c d j} (hc : Within ns c) (hd : Within ns d) (h : join ns c d = some j) :
    ∀ y, LeO (c (1, y)) (j (1, y)) ∧ LeO (d (1, y)) (j (1, y)) := by
  intro y
  simp only [join] at h
  split at h <;> simp at h
  rename_i ht
  rw [← h, look_eq]
  by_cases hy : y ∈ ns
  · have ht := List.all_eq_true.1 ht y hy
    simp only [hy, ite_true]
    cases h1 : c (1, y) <;> cases h2 : d (1, y) <;> simp [h1, h2] at ht ⊢
    · exact trivial
    · rename_i e f
      refine ⟨⟨rfl, ?_, ?_, ?_⟩, ⟨ht, ?_, ?_, ?_⟩⟩
      · intro n hn; exact (List.mem_filter.1 hn).1
      · intro hs; exact (Bool.or_eq_false_iff.1 hs).1
      · intro b hb; exact List.mem_append_left _ hb
      · intro n hn; simpa using (List.mem_filter.1 hn).2
      · intro hs; exact (Bool.or_eq_false_iff.1 hs).2
      · intro b hb
        by_cases hm : b ∈ e.bound
        · exact List.mem_append_left _ hm
        · exact List.mem_append_right _ (List.mem_filter.2 ⟨hb, by simpa using hm⟩)
  · have h1 : c (1, y) = none := by cases h : c (1, y) with | none => rfl | some => exact absurd (hc y (by simp [h])) hy
    have h2 : d (1, y) = none := by cases h : d (1, y) with | none => rfl | some => exact absurd (hd y (by simp [h])) hy
    simp only [hy, ite_false, h1, h2]; exact ⟨trivial, trivial⟩

theorem LeO.isSome {e f} (h : LeO e f) : f.isSome = e.isSome := by cases e <;> cases f <;> first | rfl | exact h.elim

theorem le_ok {ns c d} (hc : Within ns c) (hd : Within ns d) (h : le ns d c = true) : ∀ y, LeO (d (1, y)) (c (1, y)) := by
  intro y
  by_cases hy : y ∈ ns
  · have h := List.all_eq_true.1 h y hy
    cases h1 : c (1, y) <;> cases h2 : d (1, y) <;> simp only [h1, h2] at h ⊢ <;> try first | trivial | cases h
    simp only [Ent.le, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem, Bool.or_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨a, b⟩, e⟩, f⟩ := h
    exact ⟨a.symm, b, fun hs => e.resolve_left (by simp [hs]), f⟩
  · have h1 : c (1, y) = none := by cases h : c (1, y) with | none => rfl | some => exact absurd (hc y (by simp [h])) hy
    have h2 : d (1, y) = none := by cases h : d (1, y) with | none => rfl | some => exact absurd (hd y (by simp [h])) hy
    rw [h1, h2]; trivial

theorem join_within {ns c d j} (hc : Within ns c) (hd : Within ns d) (h : join ns c d = some j) : Within ns j :=
  fun y hy => hc y (by rw [← (join_ok hc hd h y).1.isSome]; exact hy)

/-! ## Ways out -/

/-- What is known at the way out `k`. -/
def At' (L : Outs) (k : Nat) (c : Env) : Prop := L[k]? = some (some c)

def WithinL (ns : List Nat) (L : Outs) : Prop := ∀ k c, At' L k c → Within ns c

/-- `M` allows for each way out in `L`. -/
def LeL (L M : Outs) : Prop := ∀ k c, At' L k c → ∃ c', At' M k c' ∧ ∀ y, LeO (c (1, y)) (c' (1, y))

theorem LeL.refl (L) : LeL L L := fun _ c h => ⟨c, h, fun _ => .refl _⟩

theorem At'.head {c d : Env} {l} (h : At' (some c :: l) 0 d) : c = d := by simpa [At'] using h
theorem at_succ {c L k d} : At' (c :: L) (k + 1) d ↔ At' L k d := by simp [At']
theorem at_nil {k d} : ¬ At' [] k d := by simp [At']
theorem at_none {L d} : ¬ At' (none :: L) 0 d := by simp [At']

theorem join?_ok {ns c d j} (hc : ∀ e, c = some e → Within ns e) (hd : ∀ e, d = some e → Within ns e) (h : join? ns c d = some j) :
    (∀ e, c = some e → ∃ i, j = some i ∧ ∀ y, LeO (e (1, y)) (i (1, y))) ∧
    (∀ e, d = some e → ∃ i, j = some i ∧ ∀ y, LeO (e (1, y)) (i (1, y))) := by
  cases c with
  | none => simp only [join?, Option.some.injEq] at h; subst h; exact ⟨by simp, fun e h => ⟨e, h, fun _ => .refl _⟩⟩
  | some c =>
    cases d with
    | none => simp only [join?, Option.some.injEq] at h; subst h; exact ⟨fun e h => ⟨e, h, fun _ => .refl _⟩, by simp⟩
    | some d =>
      simp only [join?, Option.map_eq_some_iff] at h
      obtain ⟨i, h, rfl⟩ := h
      have J := join_ok (hc c rfl) (hd d rfl) h
      exact ⟨by rintro _ ⟨⟩; exact ⟨i, rfl, fun y => (J y).1⟩, by rintro _ ⟨⟩; exact ⟨i, rfl, fun y => (J y).2⟩⟩

theorem joins_ok {ns} : ∀ {L M J : Outs}, WithinL ns L → WithinL ns M → joins ns L M = some J → LeL L J ∧ LeL M J := by
  intro L
  induction L with
  | nil => intro M J _ _ h; simp only [joins, Option.some.injEq] at h; subst h; exact ⟨fun _ _ h => (at_nil h).elim, .refl _⟩
  | cons c L ih =>
    intro M J hL hM h
    cases M with
    | nil => simp only [joins, Option.some.injEq] at h; subst h; exact ⟨.refl _, fun _ _ h => (at_nil h).elim⟩
    | cons d M =>
      simp only [joins, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨e, h1, r, h2, rfl⟩ := h
      obtain ⟨a, b⟩ := join?_ok (fun e h => hL 0 e (by simp [At', h])) (fun e h => hM 0 e (by simp [At', h])) h1
      obtain ⟨a', b'⟩ := ih (fun k e h => hL (k + 1) e (at_succ.2 h)) (fun k e h => hM (k + 1) e (at_succ.2 h)) h2
      have half : ∀ {x X}, (∀ c, x = some c → ∃ i, e = some i ∧ ∀ y, LeO (c (1, y)) (i (1, y))) → LeL X r → LeL (x :: X) (e :: r) := by
        intro x X h h' k u hu
        cases k with
        | zero =>
          obtain ⟨i, h, h'⟩ := h u (by simpa [At'] using hu)
          exact ⟨i, by simp [At', h], h'⟩
        | succ k =>
          obtain ⟨i, h, h'⟩ := h' k u (at_succ.1 hu)
          exact ⟨i, at_succ.2 h, h'⟩
      exact ⟨half a a', half b b'⟩

/-- What a loop ends with holds at its start and after every round, and its exits are those of a round. -/
theorem settle_ok {ns f} (hf : ∀ c L, Within ns c → f c = some L → WithinL ns L) : ∀ {k c L}, Within ns c → settle ns f k c = some L →
    ∃ c' r, Within ns c' ∧ (∀ y, LeO (c (1, y)) (c' (1, y))) ∧ f c' = some r ∧ L = some c' :: r.tail ∧
      ∀ d, At' r 0 d → ∀ y, LeO (d (1, y)) (c' (1, y)) := by
  intro k
  induction k with
  | zero => intro c L _ h; cases h
  | succ k ih =>
    intro c L hc h
    simp only [settle, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨r, h1, h2⟩ := h
    have hr := hf c r hc h1
    split at h2
    · rename_i d r
      have hd : Within ns d := hr 0 d rfl
      split at h2
      · rename_i hl
        simp only [Option.some.injEq] at h2; subst h2
        exact ⟨c, _, hc, fun y => .refl _, h1, rfl, fun e he => he.head ▸ le_ok hc hd hl⟩
      · obtain ⟨j, h3, h4⟩ := Option.bind_eq_some_iff.1 h2
        obtain ⟨c', r', a, b, e⟩ := ih (join_within hc hd h3) h4
        exact ⟨c', r', a, fun y => (join_ok hc hd h3 y).1.trans (b y), e⟩
    · rename_i hn
      simp only [Option.some.injEq] at h2; subst h2
      refine ⟨c, r, hc, fun y => .refl _, h1, rfl, fun e he => ?_⟩
      cases r with
      | nil => exact (at_nil he).elim
      | cons x r =>
        obtain rfl : x = some e := by simpa [At'] using he
        exact (hn e r rfl).elim

theorem at_tail {r : Outs} {k c} : At' r.tail k c ↔ At' r (k + 1) c := by cases r <;> simp [At']

/-- The way out of a scope: its end and `exit 0` meet, and the others go on. -/
theorem scope_ok {ns L M} (h : (match L with | d :: e :: r => (join? ns d e).map (· :: r) | r => some r) = some M)
    (hL : WithinL ns L) {k c} (hk : At' L k c) :
    ∃ c', At' M (k - 1) c' ∧ ∀ y, LeO (c (1, y)) (c' (1, y)) := by
  rcases L with _ | ⟨d, _ | ⟨e, r⟩⟩
  · exact (at_nil hk).elim
  · simp only [Option.some.injEq] at h; subst h
    cases k with
    | zero => exact ⟨c, hk, fun _ => .refl _⟩
    | succ k => exact (at_nil (at_succ.1 hk)).elim
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨j, h, rfl⟩ := h
    obtain ⟨a, b⟩ := join?_ok (fun e h => hL 0 e (by simp [At', h])) (fun e h => hL 1 e (by simp [At', h])) h
    match k with
    | 0 => obtain ⟨i, h, h'⟩ := a c (by simpa [At'] using hk); exact ⟨i, by simp [At', h], h'⟩
    | 1 => obtain ⟨i, h, h'⟩ := b c (by simpa [At'] using hk); exact ⟨i, by simp [At', h], h'⟩
    | k + 2 => exact ⟨c, by simpa [At'] using hk, fun _ => .refl _⟩

end Vestra.Stores.Joined
