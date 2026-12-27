import Vestra.JoinedFlow
/-
The proof for `Vestra/Joined.lean`, last part: entering a function, running it, leaving it,
and the theorem `sound`.
-/
namespace Vestra.Stores.Joined
open Vestra (Mode conflict conflict_comm conflict_w)

set_option linter.unusedSectionVars false
variable [Known]

/-! ## Results of the machine -/

def Safe {α} (Q : α → Prop) : Res α → Prop
  | .ok s => Q s
  | .trap => True
  | .stuck => False

theorem Safe.bind {α β} {Q : α → Prop} {Q' : β → Prop} {r : Res α} {f : α → Res β} (h : Safe Q r)
    (k : ∀ s, r = .ok s → Q s → Safe Q' (f s)) : Safe Q' (r.bind f) := by
  cases r with
  | ok s => exact k s rfl h
  | trap => trivial
  | stuck => exact h.elim

theorem Good.safe {c : Env} {r : Res St} (h : Good c r) : Safe (fun s => Inv c s) r := by
  cases r with
  | ok s => exact h
  | trap => trivial
  | stuck => exact h.elim

theorem Safe.imp {α} {Q Q' : α → Prop} {r : Res α} (h : Safe Q r) (k : ∀ s, Q s → Q' s) : Safe Q' r := by
  cases r with
  | ok s => exact k s h
  | trap => trivial
  | stuck => exact h.elim

theorem ok_bind {α β} {r : Res α} {f : α → Res β} {b} (h : r.bind f = .ok b) : ∃ a, r = .ok a ∧ f a = .ok b := by
  cases r with
  | ok a => exact ⟨a, rfl, h⟩
  | trap => cases h
  | stuck => cases h

theorem at_next {s : St} {y p k r} (h : at_ s y p k = .ok r) : r.1.next = s.next := by
  simp only [at_] at h
  split at h <;> try simp at h
  split at h <;> try simp at h
  split at h <;> simp at h
  rw [← h]

theorem take_next {s : St} {y r} (h : takeOut s y = .ok r) : r.1.next = s.next := by
  obtain ⟨a, h1, h2⟩ := ok_bind h
  simp only [pure, Res.ok.injEq] at h2
  rw [← h2]; exact at_next h1

theorem bind_next {s s' : St} {x v} (h : bind_ s x v = .ok s') : s'.next = s.next := by
  simp only [bind_] at h
  split at h <;> simp at h
  rw [← h]

/-- Tags are numbered upwards. -/
theorem step_next {s s' : St} {q} (h : step s q = .ok s') : s.next ≤ s'.next := by
  cases q with
  | int | lin | code | nil => exact Nat.le_of_eq (bind_next h).symm
  | borrow x k y p =>
    obtain ⟨a, h1, h2⟩ := ok_bind h
    have := at_next h1; have := bind_next h2; (try simp only at *); omega
  | bind x k y p =>
    obtain ⟨a, h1, h2⟩ := ok_bind h
    try simp only at h2
    split at h2 <;> try simp at h2
    have := at_next h1; have := bind_next h2; (try simp only at *); omega
  | copy x y p =>
    obtain ⟨a, h1, h2⟩ := ok_bind h
    have := at_next h1; have := bind_next h2; (try simp only at *); omega
  | move x y =>
    obtain ⟨a, h1, h2⟩ := ok_bind h
    have := take_next h1; have := bind_next h2; (try simp only at *); omega
  | pair x y z =>
    obtain ⟨a, h1, h2⟩ := ok_bind h
    obtain ⟨b, h3, h4⟩ := ok_bind h2
    have := take_next h1; have := take_next h3; have := bind_next h4; (try simp only at *); omega
  | unpack x y z =>
    obtain ⟨a, h1, h2⟩ := ok_bind h
    try simp only at h2
    split at h2 <;> try simp at h2
    obtain ⟨b, h3, h4⟩ := ok_bind h2
    have := take_next h1; have := bind_next h3; have := bind_next h4; (try simp only at *); omega
  | take x y p =>
    obtain ⟨a, h1, h2⟩ := ok_bind h
    try simp only at h2
    split at h2 <;> try simp at h2
    all_goals have := at_next h1; have := bind_next h2; (try simp only [St.put] at *); omega
  | unwrap x y =>
    obtain ⟨a, h1, h2⟩ := ok_bind h
    try simp only at h2
    split at h2 <;> try simp at h2
    have := take_next h1; have := bind_next h2; (try simp only at *); omega
  | store y p z =>
    obtain ⟨a, h1, h2⟩ := ok_bind h
    try simp only at h2
    have := take_next h1
    split at h2
    · have := bind_next h2; (try simp only at *); omega
    · obtain ⟨b, h3, h4⟩ := ok_bind h2
      split at h4 <;> simp at h4
      have := at_next h3; rw [← h4]; (try simp only [St.put] at *); omega
  | put y p z =>
    obtain ⟨a, h1, h2⟩ := ok_bind h
    obtain ⟨b, h3, h4⟩ := ok_bind h2
    try simp only at h4
    split at h4 <;> simp at h4
    have := take_next h1; have := at_next h3; rw [← h4]; (try simp only [St.put] at *); omega
  | use k y p =>
    obtain ⟨a, h1, h2⟩ := ok_bind h
    try simp only at h2
    split at h2 <;> simp at h2
    have := at_next h1; rw [← h2]; omega
  | drop x =>
    obtain ⟨a, h1, h2⟩ := ok_bind h
    try simp only at h2
    split at h2 <;> simp at h2
    have := take_next h1; rw [← h2]; omega
  | consume x =>
    obtain ⟨a, h1, h2⟩ := ok_bind h
    try simp only at h2
    split at h2 <;> simp at h2
    have := take_next h1; rw [← h2]; omega

theorem borrow_next {s s' : St} {x k y p} (h : step s (.borrow x k y p) = .ok s') : s'.next = s.next + 1 := by
  obtain ⟨a, h1, h2⟩ := ok_bind h
  have := at_next h1; have := bind_next h2; (try simp only at *); omega

/-! ## A statement of the running function -/

variable {d : Nat} {σ : Came} {G0 c G : Env} {T : Var → Prop} {N : Nat} {s : St}

/-- The state after a statement that the function's checker takes from `c` to `c'`. -/
def Post (d : Nat) (σ : Came) (G0 : Env) (T : Var → Prop) (n : Nat) (c' : Env) (s' : St) : Prop := ∃ G', Inv G' s' ∧ Sim d σ G0 T s'.next c' G' ∧ n ≤ s'.next

theorem Sim.weak {T' : Var → Prop} {N'} (S : Sim d σ G0 T N c G) (h : ∀ z, T' z → T z) (hn : N ≤ N') :
    Sim d σ G0 T' N' c G :=
  ⟨S.pos, S.below, S.slots, S.loc, S.out, S.low, fun n g h => ⟨(S.ghost n g h).1, Nat.lt_of_lt_of_le (S.ghost n g h).2.1 hn, (S.ghost n g h).2.2⟩,
    fun z hz ht => S.up z hz (h z ht)⟩

theorem base_ok (I : Inv G s) (S : Sim d σ G0 T s.next c G) {q c'} (k : keeps c q = true)
    (h : basic c q = some c') : Safe (Post d σ G0 T s.next c') (step s (inFrame d q)) := by
  obtain ⟨G', this, S'⟩ := basic_sim I S k h
  cases hr : step s (inFrame d q) with
  | ok s' => rw [hr] at this; exact ⟨G', this, S'.weak (fun _ h => h) (step_next hr), step_next hr⟩
  | trap => trivial
  | stuck => rw [hr] at this; exact this

/-- New storage from raw code, and a view of it that names nothing the checker knows. -/
theorem raw_ok (I : Inv G s) (S : Sim d σ G0 T s.next c G) {x k c'}
    (h : fresh c (1, x) { ty := .view k .int, bound := [] } = some c') :
    Safe (Post d σ G0 T s.next c')
      ((step s (.int (0, s.next))).bind fun s' => step s' (.borrow (d, x) k (0, s.next) [])) := by
  have p := S.pos
  have hn : G (0, s.next) = none := by
    cases hg : G (0, s.next) with
    | none => rfl
    | some g => have := (S.ghost _ g hg).2.1; omega
  have h1 : Stores.check G (.int (0, s.next)) = some (set G (0, s.next) (some { ty := .int, bound := [] })) := by
    simp [Stores.check, fresh, hn]
  have i1 := int_sound I h1
  -- nothing that may be used names the new storage
  have quiet : ∀ z g, G z = some g → g.spoiled = false → hit g (0, s.next) [] k = false := by
    intro z g hg hs
    refine not_hit_low fun b hb h => ?_
    have := (I.src z g b hg hs hb).2
    rw [h, hn] at this; cases this
  have same : ∀ z g, G z = some g → ∃ g', access (set G (0, s.next) (some { ty := .int, bound := [] })) (0, s.next) [] k z = some g' ∧
      g'.ty = g.ty ∧ g'.nils = g.nils ∧ g'.bound = g.bound ∧ (g.spoiled = false ↔ g'.spoiled = false) := by
    intro z g hg
    have hz : z ≠ (0, s.next) := by intro h; rw [h, hn] at hg; cases hg
    refine ⟨{ g with spoiled := g.spoiled || hit g (0, s.next) [] k }, ?_, rfl, rfl, rfl, ?_⟩
    · simp only [access, set_ne _ _ hz, hg, Option.map_some, hz, false_and, ite_false]
    · simp only [Bool.or_eq_false_iff]; exact ⟨fun hs => ⟨hs, quiet z g hg hs⟩, fun h => h.1⟩
  have back : ∀ z, z ≠ (0, s.next) → G z = none →
      access (set G (0, s.next) (some { ty := .int, bound := [] })) (0, s.next) [] k z = none := by
    intro z hz hg; simp [access, set_ne _ _ hz, hg]
  have S1 : Sim d σ G0 T (s.next + 1) c (access (set G (0, s.next) (some { ty := .int, bound := [] })) (0, s.next) [] k) := by
    refine ⟨S.pos, S.below, S.slots, ?_, ?_, ?_, ?_, ?_⟩
    · intro y
      have hl := S.loc y
      cases hg : G (d, y) with
      | none =>
        rw [back _ (by simp; omega) hg]; rw [hg] at hl; exact hl
      | some g =>
        obtain ⟨g', a, b1, b2, b3, b4⟩ := same _ g hg
        rw [hg] at hl
        obtain ⟨e, he, R⟩ := hl.right
        rw [a, he]
        exact ⟨by rw [b1]; exact R.ty, by rw [b2]; exact R.nils, fun h => b4.1 (R.fine h), by rw [b3]; exact R.img⟩
    · intro z hz
      have hl := S.out z hz
      cases hg : G z with
      | none =>
        rw [hg] at hl
        cases h0 : G0 z with
        | some e => rw [h0] at hl; exact hl.elim
        | none =>
          by_cases hzn : z = (0, s.next)
          · subst hzn; simp [access, Grown]
          · rw [back _ hzn hg]; trivial
      | some g =>
        obtain ⟨g', a, b1, b2, b3, b4⟩ := same _ g hg
        rw [hg] at hl; rw [a]
        cases h0 : G0 z with
        | none => rw [h0] at hl; exact hl
        | some e =>
          rw [h0] at hl
          exact ⟨b1.trans hl.1, by rw [b2]; exact hl.2.1, hl.2.2.1.trans b4, by rw [b3]; exact hl.2.2.2⟩
    · intro z g' hz hg' hs b hb
      obtain ⟨g, a, _, b3, b4, _⟩ := access_inv hg'
      by_cases hzn : z = (0, s.next)
      · subst hzn; simp at a; rw [b3, ← a] at hb; cases hb
      · rw [set_ne _ _ hzn] at a; rw [b3] at hb; exact S.low z g hz a (b4 hs).1 b hb
    · intro n g' hg'
      obtain ⟨g, a, b1, b1', _⟩ := access_inv hg'
      by_cases hzn : n = s.next
      · subst hzn; simp at a; rw [b1, b1', ← a]; exact ⟨rfl, Nat.lt_succ_self _, rfl⟩
      · rw [set_ne _ _ (by simpa using hzn)] at a; rw [b1, b1']; have := S.ghost n g a; exact ⟨this.1, by omega, this.2.2⟩
    · intro z hz ht
      exact back z (by intro h; rw [h] at hz; simp at hz) (S.up z hz ht)
  obtain ⟨G', k1, S2⟩ := S1.fresh h (g := { ty := .view k .int, bound := [(((0, s.next), []), k)] })
    (.new (fun _ h => h) (by intro b hb; simp at hb; subst hb; exact .inl rfl) (.view .int))
  have h2 : Stores.check (set G (0, s.next) (some { ty := .int, bound := [] })) (.borrow (d, x) k (0, s.next) []) = some G' := by
    simp only [Stores.check, place, set_self, Ty.at_, Option.bind_eq_bind]
    simpa [Ty.throughSpan, Ty.views] using k1
  have i1' : Safe (fun s1 => Inv _ s1) (step s (.int (0, s.next))) := Good.safe i1
  refine i1'.bind fun s1 r1 i1 => ?_
  have hs1 : s1.next = s.next := bind_next r1
  have := step_sound i1 h2
  cases hr : step s1 (.borrow (d, x) k (0, s.next) []) with
  | ok s' =>
    rw [hr] at this
    have hs' := borrow_next hr
    exact ⟨G', this, S2.weak (fun _ h => h) (by omega), by omega⟩
  | trap => trivial
  | stuck => rw [hr] at this; exact this

/-! ## Into a function -/

/-- Of the frame above `d`, only variables before `i` exist. -/
def Upto (d i : Nat) (z : Var) : Prop := z.1 = d + 1 → i ≤ z.2

theorem Sim.setUp {i} (S : Sim d σ G0 (Upto d i) N c G) (g) : Sim d σ G0 (Upto d (i + 1)) N c (Stores.set G (d + 1, i) g) := by
  have p := S.pos
  refine ⟨S.pos, S.below, S.slots, ?_, ?_, ?_, ?_, ?_⟩
  · intro y; rw [set_ne _ _ (by simp)]; exact S.loc y
  · intro z hz; rw [set_ne _ _ (by intro h; rw [h] at hz; simp at hz; omega)]; exact S.out z hz
  · intro z g hz; rw [set_ne _ _ (by intro h; rw [h] at hz; simp at hz; omega)]; exact S.low z g hz
  · intro n g; rw [set_ne _ _ (by simp)]; exact S.ghost n g
  · intro z hz ht
    have : z ≠ (d + 1, i) := by intro h; subst h; have := ht rfl; simp at this; omega
    rw [set_ne _ _ this]; exact S.up z hz fun h => Nat.le_of_succ_le (ht h)

/-- The arguments, in the new frame. -/
structure Entered (d : Nat) (σ : Came) (G0 c1 : Env) (es : List Ent) (n : Nat) (G1 : Env) (s1 : St) : Prop where
  inv : Inv G1 s1
  sim : Sim d σ G0 (Upto d n) s1.next c1 G1
  arg : ∀ k, RelO d σ es[k]? (G1 (d + 1, k))
  fine : ∀ e ∈ es, e.spoiled = false
  trim : ∀ k g, G1 (d + 1, k) = some g → g.ty.views = false → g.bound = []

/-- The arguments have the types that the function `F` asks for. -/
def Typed (F : Fn) (d : Nat) (G1 : Env) : Prop := ∀ k, match F.params[k]?, G1 (d + 1, k) with
  | some p, some g => Conc p.ty g.ty
  | none, none => True
  | _, _ => False

theorem enter_ok : ∀ (ys : List Nat) {c G s i c1 es}, Inv G s → Sim d σ G0 (Upto d i) s.next c G →
    args c ys = some (c1, es) →
    Safe (fun s' => ∃ G', Inv G' s' ∧ s.next ≤ s'.next ∧ Sim d σ G0 (Upto d (i + ys.length)) s'.next c1 G' ∧
      (∀ k, RelO d σ es[k]? (G' (d + 1, i + k)) ∧ ∀ g, G' (d + 1, i + k) = some g → g.ty.views = false → g.bound = []) ∧
      es.length = ys.length ∧ (∀ e ∈ es, e.spoiled = false) ∧
      ∀ j < i, ∀ g, G (d + 1, j) = some g → g.spoiled = false → (∀ y ∈ ys, hit g (d, y) [] .w = false) →
        G' (d + 1, j) = some g) (enter d s i ys) := by
  intro ys
  induction ys with
  | nil =>
    intro c G s i c1 es I S h
    simp only [args, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨G, I, Nat.le_refl _, S, ?_, rfl, by simp, fun j _ g h _ _ => h⟩
    intro k; rw [S.up (d + 1, i + k) (by simp) (fun _ => by simp)]; simp [RelO]
  | cons y ys ih =>
    intro c G s i c1 es I S h
    simp only [args, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨c2, e⟩, h1, ⟨c3, es'⟩, h2, h3⟩ := h
    simp only at h2 h3
    split at h3 <;> simp at h3
    rename_i hn
    obtain ⟨rfl, rfl⟩ := h3
    obtain ⟨G1, g, k1, R, S1, fs⟩ := S.moveOut h1
    have hu : G1 (d + 1, i) = none := S1.up _ (by simp) (fun _ => by simp)
    have hc : Stores.check G (.move (d + 1, i) (d, y)) = some (set G1 (d + 1, i) (some g)) := by
      simp [Stores.check, k1, fresh, hu]
    have hs := step_sound I hc
    have hs' : Safe (fun s1 => Inv _ s1) (step s (.move (d + 1, i) (d, y))) := Good.safe hs
    simp only [enter]
    refine hs'.bind fun s1 r1 I1 => ?_
    have n1 := step_next r1
    refine (ih I1 ((S1.setUp (some g)).weak (fun _ h => h) n1) h2).imp ?_
    rintro s' ⟨G', I', n2, S', a1, a2, a3, a4⟩
    obtain ⟨e0, h0, _, he, _⟩ := moveOut_inv h1
    have hlen : i + 1 + ys.length = i + (y :: ys).length := by simp; omega
    refine ⟨G', I', Nat.le_trans n1 n2, hlen ▸ S', ?_, by simp [a2], ?_, ?_⟩
    · intro k
      cases k with
      | zero =>
        show RelO d σ (some e) (G' (d + 1, i)) ∧ ∀ g, G' (d + 1, i) = some g → g.ty.views = false → g.bound = []
        rw [a4 i (Nat.lt_succ_self _) g (by simp) (R.fine fs) ?_]
        · refine ⟨R, fun g' hg' hv => ?_⟩
          simp only [Option.some.injEq] at hg'; subst hg'
          obtain ⟨g0, _, _, hg0, _⟩ := moveOut_inv k1
          rw [hg0] at hv ⊢; simp only at hv; simp [inner, hv]
        · intro z hz
          simp only [Bool.not_eq_true, List.any_eq_false] at hn
          exact S.hit R (by simpa using hn z hz)
      | succ k =>
        have := a1 k
        rw [show i + (k + 1) = i + 1 + k by omega]; exact this
    · intro e' he'
      rcases List.mem_cons.1 he' with rfl | h
      · exact fs
      · exact a3 e' h
    · intro j hj g' hg' hs hh
      refine a4 j (Nat.lt_succ_of_lt hj) g' ?_ hs fun z hz => hh z (List.mem_cons_of_mem _ hz)
      obtain ⟨g0, _, _, _, hG1⟩ := moveOut_inv k1
      rw [set_ne _ _ (by simp; omega), hG1, set_ne _ _ (by simp)]
      have := hh y (by simp)
      simp [access, hg', this]

/-! ### The caller's side of a parameter that moves -/

theorem Img.downs {b b' : List (Src × Mode)} {s} (h : ∀ a ∈ b, Stores.down a ∈ b') : Img d σ b s → Img d σ b' (Stores.down s)
  | .inl a => .inl a
  | .inr (.inl ⟨y, _, a, k, _⟩) => .inr (.inl ⟨y, .r, a, h _ k, fun h => h⟩)
  | .inr (.inr ⟨a, k, e, m, i, _⟩) => .inr (.inr ⟨_, h a k, e, m, i, by simp [Stores.down]⟩)

theorem Img.less {b : List (Src × Mode)} {s} : Img d σ b s → Img d σ b (Stores.down s)
  | .inl a => .inl a
  | .inr (.inl ⟨y, m, a, k, _⟩) => .inr (.inl ⟨y, m, a, k, by simp [Stores.down]⟩)
  | .inr (.inr ⟨a, k, e, m, i, _⟩) => .inr (.inr ⟨a, k, e, m, i, by simp [Stores.down]⟩)

theorem Sim.reach (S : Sim d σ G0 T N c G) {b : List (Src × Mode)} {s} : Img d σ b s → s.1.1.1 ≤ d := by
  have p := S.pos
  rintro (h | ⟨y, _, h, _⟩ | ⟨a, _, _, m, h, _⟩)
  · omega
  · rw [h]; exact Nat.le_refl _
  · have := S.below _ _ _ h; exact Nat.le_of_lt this

/-- What `mix` does: `w` is what the arguments that move lead to, and `k` is what is held there. -/
structure Mixed (ps : List Param) (c : Env) (es : List Ent) (c' : Env) (es' : List Ent) (w k : List (Src × Mode)) : Prop where
  lead : ∀ (i : Nat) (e : Ent) (p : Param), es[i]? = some e → ps[i]? = some p → p.moves = true → ∀ b ∈ e.bound, b.2 = .w → b ∈ w
  ghost : ∀ b ∈ w, b.1.1.1 = 0 → isSlots b = true ∧ inside b.1.1.2 ∈ k ∧ ∀ a ∈ k, a = inside b.1.1.2
  loc : ∀ b ∈ w, b.1.1.1 ≠ 0 → ∀ f, c b.1.1 = some f → f.ty.spans = true → f.spoiled = false ∧ ∀ a ∈ f.bound, down a ∈ k
  apart : ∀ b ∈ w, ∀ a ∈ k, a.1.1 = b.1.1 → ∀ f, c b.1.1 = some f → f.ty.views = false
  env : ∀ z, match c z, c' z with
    | some f, some f' => f'.ty = f.ty ∧ f'.nils = f.nils ∧ f'.spoiled = f.spoiled ∧ (∀ b ∈ f.bound, b ∈ f'.bound) ∧
        ((∃ b ∈ w, b.1.1 = z) → f.ty.views = true → ∀ a ∈ k, a ∈ f'.bound)
    | none, none => True
    | _, _ => False
  arg : ∀ i : Nat, match es[i]?, es'[i]? with
    | some e, some e' => e'.ty = e.ty ∧ e'.nils = e.nils ∧ e'.spoiled = e.spoiled ∧ (∀ b ∈ e.bound, b ∈ e'.bound) ∧
        ∀ p : Param, ps[i]? = some p → p.moves = true → ∀ a ∈ k, a ∈ e'.bound
    | none, none => True
    | _, _ => False

theorem mix_ok {ps : List Param} {c : Env} {es c' es'} (h : mix ps c es = some (c', es')) (hl : es.length = ps.length) :
    ∃ w k, Mixed ps c es c' es' w k ∧ ∀ b ∈ k, b ∈ heldAt c (aims ps es) := by
  simp only [mix] at h
  split at h
  · rename_i hn
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [List.all_eq_true, Bool.not_eq_true'] at hn
    refine ⟨[], [], ⟨?_, by simp, by simp, by simp, ?_, ?_⟩, by simp⟩
    · intro i e p _ h1 h2; rw [hn p (List.mem_of_getElem? h1)] at h2; cases h2
    · intro z; cases c z <;> simp
    · intro i; cases es[i]? <;> simp
  · split at h
    case isFalse => cases h
    rename_i hw
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [List.all_eq_true, Bool.and_eq_true] at hw
    generalize hW : aims ps es = w at hw ⊢
    generalize hK : heldAt c w = k at hw ⊢
    simp only [aims] at hW
    simp only [heldAt] at hK
    refine ⟨w, k, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun b hb => hb⟩
    · intro i e p h1 h2 h3 b hb hm
      rw [← hW]
      exact List.mem_flatMap.2 ⟨(e, p), List.mem_of_getElem? (i := i) (by simp [List.getElem?_zip_eq_some, h1, h2]), by simp [h3, hb, hm]⟩
    · intro b hb h0
      have := (hw b hb).1.1
      simp only [h0, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at this
      exact ⟨this.1, by rw [← hK]; exact List.mem_flatMap.2 ⟨b, hb, by simp [h0]⟩, this.2⟩
    · intro b hb h0 f hf hs
      have := (hw b hb).1.2
      simp only [hf, Option.all_some, hs, Bool.not_true, Bool.false_or, Bool.not_eq_true'] at this
      exact ⟨this, fun a ha => by
        rw [← hK]; exact List.mem_flatMap.2 ⟨b, hb, by simp only [h0, ite_false, hf, hs, ite_true]; exact List.mem_map_of_mem ha⟩⟩
    · intro b hb a ha h1 f hf
      have := (hw b hb).2
      have := this a ha
      simpa [h1, hf] using this
    · intro z
      cases c z with
      | none => simp
      | some f =>
        simp only [Option.map_some]
        split
        · exact ⟨rfl, rfl, rfl, fun b h => List.mem_append_left _ h, fun _ _ a h => List.mem_append_right _ h⟩
        · rename_i hn
          refine ⟨rfl, rfl, rfl, fun b h => h, fun ⟨b, h1, h2⟩ hv => absurd ?_ hn⟩
          simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq]
          exact ⟨⟨b, h1, h2⟩, hv⟩
    · intro i
      rw [List.getElem?_map]
      cases he : es[i]? with
      | none =>
        have : (es.zip ps)[i]? = none := by
          rw [List.getElem?_eq_none_iff] at he ⊢; rw [List.length_zip]; omega
        simp [this]
      | some e =>
        have hi := (List.getElem?_eq_some_iff.1 he).1
        have hp : ps[i]? = some ps[i] := List.getElem?_eq_getElem (hl ▸ hi)
        have : (es.zip ps)[i]? = some (e, ps[i]) := by simp [List.getElem?_zip_eq_some, he, hp]
        simp only [this, Option.map_some]
        split
        · exact ⟨rfl, rfl, rfl, fun b h => List.mem_append_left _ h, fun _ _ _ a h => List.mem_append_right _ h⟩
        · rename_i hn
          exact ⟨rfl, rfl, rfl, fun b h => h, fun p h1 h2 => by rw [hp] at h1; cases h1; exact absurd h2 hn⟩

theorem mix_none {ps : List Param} {c : Env} {es} (h : ps.all (!·.moves) = true) : mix ps c es = some (c, es) := by simp [mix, h]

def bnd (G : Env) (z : Var) : List (Src × Mode) := match G z with
  | some g => g.bound
  | none => []

/-- What each parameter came with, where `K` is what is held in the slots. -/
def came (ps : List Param) (G1 : Env) (K : List (Src × Mode)) (d : Nat) : Came := fun i p =>
  if (ps[i]?).any (·.moves) then if p = [.fst] then bnd G1 (d + 1, i) else if p = [.star] then K else []
  else if p = [] then bnd G1 (d + 1, i) else []

/-- What is known when the function starts, besides `Entered`. -/
structure Ready (d : Nat) (σ : Came) (ps : List Param) (es : List Ent) (G1 : Env) (K : List (Src × Mode)) (kk : List (Src × Mode)) : Prop where
  kept : ∀ b ∈ K, Img d σ kk b
  slots : Slots (came ps G1 K d) G1
  gives : ∀ (i : Nat) p, ∀ s ∈ came ps G1 K d i p, ∃ e, es[i]? = some e ∧ Img d σ e.bound s
  still : ∀ i g, G1 (d + 1, i) = some g → g.ty.still = true → ∀ b ∈ g.bound, b.2 = .r

theorem prep_ok {c1 es n G1 s1 c2 es2} {F : Fn} (E : Entered d σ G0 c1 es n G1 s1) (ht : Typed F d G1)
    (hm : mix F.params c1 es = some (c2, es2)) :
    ∃ G2 K, Entered d σ G0 c2 es2 n G2 s1 ∧ Typed F d G2 ∧ Ready d σ F.params es2 G2 K (heldAt c1 (aims F.params es)) := by
  have S := E.sim
  have pp := S.pos
  -- there are as many arguments as parameters
  have same : ∀ i : Nat, (es[i]?).isSome = (F.params[i]?).isSome := by
    intro i
    have a := E.arg i
    have b := ht i
    cases h1 : es[i]? <;> cases h2 : F.params[i]? <;> cases h3 : G1 (d + 1, i) <;> simp_all [RelO]
  have hl : es.length = F.params.length := by
    have a := same es.length
    have b := same F.params.length
    simp at a b; omega
  obtain ⟨w, k, M, Mk⟩ := mix_ok hm hl
  -- what the arguments really lead to, and what is held there
  let W : Src × Mode → Prop := fun b => ∃ i p g, F.params[i]? = some p ∧ p.moves = true ∧ G1 (d + 1, i) = some g ∧
    b ∈ g.bound ∧ b.2 = .w
  let wl := (List.range F.params.length).flatMap fun i =>
    if (F.params[i]?).any (·.moves) then (bnd G1 (d + 1, i)).filter (·.2 == .w) else []
  have wl_iff : ∀ b, b ∈ wl ↔ W b := by
    intro b
    simp only [wl, W, List.mem_flatMap, List.mem_range]
    constructor
    · rintro ⟨i, hi, h⟩
      split at h
      · rename_i hp
        simp only [List.mem_filter, bnd, beq_iff_eq] at h
        obtain ⟨p, h1, h2⟩ := (Option.any_eq_true _ _).1 hp
        cases hg : G1 (d + 1, i) with
        | none => rw [hg] at h; simp at h
        | some g => rw [hg] at h; exact ⟨i, p, g, h1, h2, hg, h.1, h.2⟩
      · cases h
    · rintro ⟨i, p, g, h1, h2, h3, h4, h5⟩
      refine ⟨i, (List.getElem?_eq_some_iff.1 h1).1, ?_⟩
      simp [h1, h2, bnd, h3, h4, h5]
  let K := wl.flatMap fun b => match G1 b.1.1 with
    | some f => if f.ty.spans then f.bound.map down else []
    | none => []
  have K_iff : ∀ a, a ∈ K ↔ ∃ b f, W b ∧ G1 b.1.1 = some f ∧ f.ty.spans = true ∧ ∃ a' ∈ f.bound, down a' = a := by
    intro a
    simp only [K, List.mem_flatMap, wl_iff]
    constructor
    · rintro ⟨b, h1, h⟩
      cases hf : G1 b.1.1 with
      | none => rw [hf] at h; cases h
      | some f =>
        rw [hf] at h; simp only at h
        split at h
        · rename_i hs; exact ⟨b, f, h1, hf, hs, List.mem_map.1 h⟩
        · cases h
    · rintro ⟨b, f, h1, h2, h3, h4⟩
      exact ⟨b, h1, by simp only [h2, h3, ite_true]; exact List.mem_map.2 h4⟩
  -- by the caller's account
  have led : ∀ b, W b → b.1.1.1 = 0 ∨ (∃ y a, a ∈ w ∧ a.1.1 = (1, y) ∧ b.1.1 = (d, y)) ∨
      ∃ i, slots i ∈ w ∧ (b.1, Mode.w) ∈ σ i [.fst] := by
    rintro b ⟨i, p, g, h1, h2, h3, h4, h5⟩
    have ha := E.arg i; rw [h3] at ha
    obtain ⟨e, he, R⟩ := ha.right
    rcases R.img b h4 with h | ⟨y, m, h, h', hm⟩ | ⟨a, h, h0, m, h', hm⟩
    · exact .inl h
    · exact .inr (.inl ⟨y, _, M.lead i e p he h1 h2 _ h' (hm h5), rfl, h⟩)
    · obtain ⟨rfl, ha⟩ := hm h5
      have hw := M.lead i e p he h1 h2 a h ha
      have := (M.ghost a hw h0).1
      simp only [isSlots, beq_iff_eq] at this
      exact .inr (.inr ⟨a.1.1.2, this ▸ hw, by rw [this] at h'; exact h'⟩)
  have noraw : ∀ {b f}, b.1 = 0 → G1 b = some f → f.ty = .int := fun {b f} h hf =>
    (S.ghost b.2 f (by rw [← hf, ← h])).1
  -- a caller's variable, as it was when the caller began
  have began : ∀ {i b f}, (b, Mode.w) ∈ σ i [.fst] → G1 b.1 = some f → f.ty ≠ .int → ∃ f0, G0 b.1 = some f0 ∧ f.ty = f0.ty ∧
      (f0.spoiled = false ↔ f.spoiled = false) ∧ ∀ a ∈ f.bound, a ∈ f0.bound ∨ a.1.1.1 = 0 := by
    intro i b f hb hf hn
    have ho := S.out b.1 (S.below _ _ _ hb)
    rw [hf] at ho
    cases h0 : G0 b.1 with
    | none => rw [h0] at ho; exact absurd (noraw ho hf) hn
    | some f0 => rw [h0] at ho; exact ⟨f0, rfl, ho.1, ho.2.2.1, ho.2.2.2⟩
  have nint : ∀ {t : Ty}, t.spans = true ∨ t.views = true → t ≠ .int := by rintro t h rfl; rcases h with h | h <;> cases h
  have whole : ∀ {b f}, W b → G1 b.1.1 = some f → f.ty.spans = true → f.spoiled = false := by
    intro b f hb hf hs
    rcases led b hb with h | ⟨y, a, h1, h2, h3⟩ | ⟨i, _, h⟩
    · exact absurd (noraw h hf) (nint (.inl hs))
    · have hl := S.loc y; rw [← h3, hf] at hl
      obtain ⟨e, he, R⟩ := hl.right
      exact R.fine (M.loc a h1 (by rw [h2]; simp) e (by rw [h2]; exact he) (R.ty.spans hs)).1
    · obtain ⟨f0, k0, k1, k2, _⟩ := began h hf (nint (.inl hs))
      exact k2.1 (S.slots.all _ _ h rfl f0 k0 (k1 ▸ hs)).1
  have Kimg : ∀ a ∈ K, Img d σ k a := by
    intro a ha
    obtain ⟨b, f, hb, hf, hs, a, ha', rfl⟩ := (K_iff a).1 ha
    rcases led b hb with h | ⟨y, a', h1, h2, h3⟩ | ⟨i, hw, h⟩
    · exact absurd (noraw h hf) (nint (.inl hs))
    · have hl := S.loc y; rw [← h3, hf] at hl
      obtain ⟨e, he, R⟩ := hl.right
      exact (R.img a ha').downs (M.loc a' h1 (by rw [h2]; simp) e (by rw [h2]; exact he) (R.ty.spans hs)).2
    · obtain ⟨f0, k0, k1, _, k3⟩ := began h hf (nint (.inl hs))
      rcases k3 a ha' with k3 | k3
      · exact .inr (.inr ⟨_, (M.ghost _ hw rfl).2.1, rfl, .r, (S.slots.all _ _ h rfl f0 k0 (k1 ▸ hs)).2 a k3, by simp [down]⟩)
      · exact .inl k3
  have Kr : ∀ a ∈ K, a.2 = .r := by
    intro a ha; obtain ⟨_, _, _, _, _, a, _, rfl⟩ := (K_iff a).1 ha; rfl
  have Kis : ∀ a ∈ K, (G1 a.1.1).isSome = true := by
    intro a ha
    obtain ⟨b, f, hb, hf, hs, a, ha', rfl⟩ := (K_iff a).1 ha
    exact (E.inv.src _ f a hf (whole hb hf hs) ha').2
  have Kne : ∀ b f, W b → G1 b.1.1 = some f → f.ty.views = true → ∀ a ∈ K, a.1.1 ≠ b.1.1 := by
    intro b f hb hf hv a ha he
    have hn := nint (.inr hv)
    have rawno : a.1.1.1 ≠ 0 := fun h => hn (noraw (he ▸ h) hf)
    rcases led b hb with h | ⟨y, b', h1, h2, h3⟩ | ⟨i, hw, h⟩
    · exact hn (noraw h hf)
    · rcases Kimg a ha with h' | ⟨y', m, h', h4, _⟩ | ⟨_, _, _, m, h', _⟩
      · exact rawno h'
      · have : y' = y := by rw [he, h3] at h'; simpa using h'.symm
        subst this
        have hl := S.loc y'; rw [← h3, hf] at hl
        obtain ⟨e, hc, R⟩ := hl.right
        have := M.apart b' h1 _ h4 h2.symm e (by rw [h2]; exact hc)
        rw [R.ty.views hv] at this; cases this
      · have := S.below _ _ _ h'; simp only [he, h3] at this; exact Nat.lt_irrefl _ this
    · obtain ⟨f0, k0, k1, _⟩ := began h hf hn
      have hg := (M.ghost _ hw rfl).2.2
      rcases Kimg a ha with h' | ⟨y', m, _, h4, _⟩ | ⟨a', h4, _, m, h', _⟩
      · exact rawno h'
      · have := hg _ h4; simp [inside] at this
      · rw [hg _ h4] at h'
        exact (S.slots.hold _ _ h rfl f0 k0 (k1 ▸ hv) _ h').2 he
  -- the caller's own variables gain nothing that was not there
  have Kold : ∀ i b f0, (b, Mode.w) ∈ σ i [.fst] → slots i ∈ w → G0 b.1 = some f0 → f0.ty.views = true → ∀ a ∈ K,
      a ∈ f0.bound ∨ a.1.1.1 = 0 := by
    intro i b f0 h hw h0 hv a ha
    have hg := (M.ghost _ hw rfl).2.2
    rcases Kimg a ha with h' | ⟨y', m, _, h4, _⟩ | ⟨a', h4, _, m, h', _⟩
    · exact .inr h'
    · have := hg _ h4; simp [inside] at this
    · rw [hg _ h4] at h'
      have hm : m = .r := S.slots.read _ _ h'
      have : a = (a.1, m) := Prod.ext rfl ((Kr a ha).trans hm.symm)
      rw [this]; exact .inl (S.slots.hold _ _ h rfl f0 h0 hv _ h').1
  let nb : Var → Ent → List (Src × Mode) := fun z f =>
    if z.1 = d + 1 then (if f.ty.still then f.bound.map down else f.bound)
    else if wl.any (·.1.1 == z) && f.ty.views then f.bound ++ K else f.bound
  let G2 : Env := fun z => (G1 z).map fun f => { f with bound := nb z f }
  have g2 : ∀ {z f'}, G2 z = some f' → ∃ f, G1 z = some f ∧ f' = { f with bound := nb z f } := by
    intro z f' h
    simp only [G2, Option.map_eq_some_iff] at h
    obtain ⟨f, a, b⟩ := h; exact ⟨f, a, b.symm⟩
  have grows : ∀ {z f b}, z.1 ≠ d + 1 → b ∈ nb z f → b ∈ f.bound ∨ b ∈ K ∧ f.ty.views = true ∧ ∃ b', W b' ∧ b'.1.1 = z := by
    intro z f b hz h
    simp only [nb, hz, ite_false] at h
    split at h
    · rename_i hw
      simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hw
      obtain ⟨⟨b', h1, h2⟩, hv⟩ := hw
      exact (List.mem_append.1 h).imp id fun h => ⟨h, hv, b', (wl_iff b').1 h1, h2⟩
    · exact .inl h
  have keeps_ : ∀ {z f b}, z.1 ≠ d + 1 → b ∈ f.bound → b ∈ nb z f := by
    intro z f b hz h
    simp only [nb, hz, ite_false]
    split
    · exact List.mem_append_left _ h
    · exact h
  have fineArg : ∀ {i g}, G1 (d + 1, i) = some g → g.spoiled = false := by
    intro i g hg
    have ha := E.arg i; rw [hg] at ha
    obtain ⟨e, he, R⟩ := ha.right
    exact R.fine (E.fine e (List.mem_of_getElem? he))
  have I2 : Inv G2 s1 := by
    refine rebound E.inv (by intro z; simp [G2]) fun z f' h => ?_
    obtain ⟨f, hf, rfl⟩ := g2 h
    refine ⟨f, hf, rfl, rfl, rfl, ?_, ?_⟩
    · intro b hb
      by_cases hz : z.1 = d + 1
      · simp only [nb, hz, ite_true]
        split
        · rename_i hs; exact .inr ⟨hs, List.mem_map_of_mem hb⟩
        · exact .inl hb
      · exact .inl (keeps_ hz hb)
    · intro b hb
      by_cases hz : z.1 = d + 1
      · simp only [nb, hz, ite_true] at hb
        split at hb
        · obtain ⟨b, hb', rfl⟩ := List.mem_map.1 hb
          have hz' : z = (d + 1, z.2) := Prod.ext hz rfl
          exact .inr ⟨rfl, E.inv.src z f b hf (fineArg (hz' ▸ hf)) hb'⟩
        · exact .inl hb
      · rcases grows hz hb with h | ⟨h, hv, b', h1, h2⟩
        · exact .inl h
        · exact .inr ⟨Kr b h, h2 ▸ Kne b' f h1 (h2 ▸ hf) hv b h, Kis b h⟩
  have none2 : ∀ z, G1 z = none → G2 z = none := by intro z h; simp [G2, h]
  have low : ∀ {z f b}, z.1 < d → G1 z = some f → b ∈ nb z f → b ∈ f.bound ∨ b ∈ K ∧
      ∀ f0, G0 z = some f0 → b ∈ f0.bound ∨ b.1.1.1 = 0 := by
    intro z f b hz hf hb
    refine (grows (by omega) hb).imp id fun ⟨h, hv, b', h1, h2⟩ => ⟨h, fun f0 h0 => ?_⟩
    subst h2
    rcases led b' h1 with h' | ⟨y, _, _, _, h'⟩ | ⟨i, hw, h'⟩
    · exact absurd (noraw h' hf) (nint (.inr hv))
    · rw [h'] at hz; simp at hz
    · obtain ⟨f1, k0, k1, _⟩ := began h' hf (nint (.inr hv))
      rw [h0] at k0; cases k0
      exact Kold i _ f0 h' hw h0 (k1 ▸ hv) b h
  have S2 : Sim d σ G0 (Upto d n) s1.next c2 G2 := by
    refine ⟨S.pos, S.below, S.slots, ?_, ?_, ?_, ?_, ?_⟩
    · intro y
      have hl := S.loc y
      have he := M.env (1, y)
      cases h1 : c1 (1, y) with
      | none =>
        rw [h1] at hl he
        cases h2 : c2 (1, y) with
        | none => rw [none2 _ hl.none_]; trivial
        | some => rw [h2] at he; exact he.elim
      | some e =>
        rw [h1] at hl he
        obtain ⟨g, hg, R⟩ := hl.left
        cases h2 : c2 (1, y) with
        | none => rw [h2] at he; exact he.elim
        | some e2 =>
          rw [h2] at he
          obtain ⟨a1, a2, a3, a4, a5⟩ := he
          simp only [G2, hg, Option.map_some]
          refine ⟨a1 ▸ R.ty, a2 ▸ R.nils, a3 ▸ R.fine, fun s hs => ?_⟩
          rcases grows (by simp) hs with h | ⟨h, hv, b', k1, k2⟩
          · exact (R.img s h).mono a4
          · refine (Kimg s h).mono (a5 ?_ (R.ty.views hv))
            rcases led b' k1 with h' | ⟨y', a, h1', h2', h3'⟩ | ⟨i, _, h'⟩
            · rw [k2] at h'; simp at h'; omega
            · rw [k2] at h3'; simp at h3'; subst h3'; exact ⟨a, h1', h2'⟩
            · have := S.below _ _ _ h'; simp only [k2] at this; exact absurd this (Nat.lt_irrefl _)
    · intro z hz
      have ho := S.out z hz
      cases hg : G1 z with
      | none => rw [none2 _ hg]; rw [hg] at ho; exact ho
      | some g =>
        rw [hg] at ho
        simp only [G2, hg, Option.map_some]
        cases h0 : G0 z with
        | none => rw [h0] at ho; exact ho
        | some e =>
          rw [h0] at ho
          exact ⟨ho.1, ho.2.1, ho.2.2.1, fun s hs => (low hz hg hs).elim (ho.2.2.2 s) fun h => h.2 e h0⟩
    · intro z g' hz hg' hs b hb
      obtain ⟨g, hg, rfl⟩ := g2 hg'
      rcases low hz hg hb with h | ⟨h, h'⟩
      · exact S.low z g hz hg hs b h
      · have ho := S.out z hz
        rw [hg] at ho
        cases h0 : G0 z with
        | none =>
          rw [h0] at ho
          rcases grows (by omega) hb with h1 | ⟨_, hv, _⟩
          · exact S.low z g hz hg hs b h1
          · exact absurd (noraw ho hg) (nint (.inr hv))
        | some e =>
          -- what the slots of a parameter hold is older than this frame
          rcases grows (by omega) hb with h1 | ⟨_, hv, b', k1, k2⟩
          · exact S.low z g hz hg hs b h1
          · rcases led b' k1 with h' | ⟨y', _, _, _, h3'⟩ | ⟨i, hw, h'⟩
            · exact absurd (noraw h' (k2 ▸ hg)) (nint (.inr hv))
            · rw [← k2, h3'] at hz; exact absurd hz (Nat.lt_irrefl _)
            · have hg' := (M.ghost _ hw rfl).2.2
              rcases Kimg b h with h4 | ⟨_, _, _, h4, _⟩ | ⟨a', h4, _, m, h5, _⟩
              · omega
              · have := hg' _ h4; simp [inside] at this
              · have := S.below _ _ _ h5; exact this
    · intro n' g' hg'
      obtain ⟨g, hg, rfl⟩ := g2 hg'
      have := S.ghost n' g hg
      refine ⟨this.1, this.2.1, List.eq_nil_iff_forall_not_mem.2 fun b hb => ?_⟩
      rcases grows (z := (0, n')) (by simp) hb with h | ⟨_, hv, _⟩
      · rw [this.2.2] at h; cases h
      · rw [this.1] at hv; cases hv
    · intro z hz h; exact none2 z (S.up z hz h)
  have A2 : ∀ i, RelO d σ es2[i]? (G2 (d + 1, i)) := by
    intro i
    have ha := E.arg i
    have hm := M.arg i
    cases h1 : es[i]? with
    | none =>
      rw [h1] at ha hm
      cases h2 : es2[i]? with
      | none => rw [none2 _ ha.none_]; trivial
      | some => rw [h2] at hm; exact hm.elim
    | some e =>
      rw [h1] at ha hm
      obtain ⟨g, hg, R⟩ := ha.left
      cases h2 : es2[i]? with
      | none => rw [h2] at hm; exact hm.elim
      | some e2 =>
        rw [h2] at hm
        obtain ⟨a1, a2, a3, a4, _⟩ := hm
        simp only [G2, hg, Option.map_some]
        refine ⟨a1 ▸ R.ty, a2 ▸ R.nils, a3 ▸ R.fine, fun s hs => ?_⟩
        simp only [nb, ite_true] at hs
        split at hs
        · obtain ⟨s, hs', rfl⟩ := List.mem_map.1 hs
          exact ((R.img s hs').mono a4).less
        · exact (R.img s hs).mono a4
  have E2 : Entered d σ G0 c2 es2 n G2 s1 := by
    refine ⟨I2, S2, A2, ?_, ?_⟩
    · intro e2 h
      obtain ⟨i, hi, h⟩ := List.getElem_of_mem h
      have hm := M.arg i
      rw [List.getElem?_eq_getElem hi, h] at hm
      cases h1 : es[i]? with
      | none => rw [h1] at hm; exact hm.elim
      | some e => rw [h1] at hm; rw [hm.2.2.1]; exact E.fine e (List.mem_of_getElem? h1)
    · intro i g' hg' hv
      obtain ⟨g, hg, rfl⟩ := g2 hg'
      have := E.trim i g hg hv
      simp only [nb, ite_true, this]; split <;> rfl
  have T2 : Typed F d G2 := by
    intro i
    have := ht i
    cases hg : G1 (d + 1, i) with
    | none => rw [none2 _ hg]; rw [hg] at this; exact this
    | some g =>
      rw [hg] at this; simp only [G2, hg, Option.map_some]
      cases hp : F.params[i]? with
      | none => rw [hp] at this; exact this
      | some p => rw [hp] at this; exact this
  -- a source that may be written is as it was
  have wback : ∀ {i b}, b ∈ bnd G2 (d + 1, i) → b.2 = .w → (F.params[i]?).any (·.moves) = true → W b := by
    intro i b hb hm hp
    obtain ⟨p, h1, h2⟩ := (Option.any_eq_true _ _).1 hp
    simp only [bnd] at hb
    split at hb
    · rename_i g' hg'
      obtain ⟨g, hg, rfl⟩ := g2 hg'
      simp only [nb, ite_true] at hb
      split at hb
      · obtain ⟨b, _, rfl⟩ := List.mem_map.1 hb; cases hm
      · exact ⟨i, p, g, h1, h2, hg, hb, hm⟩
    · cases hb
  have Wlow : ∀ {b}, W b → b.1.1.1 ≠ d + 1 := by
    intro b hb h
    rcases led b hb with h' | ⟨y, _, _, _, h'⟩ | ⟨i, _, h'⟩
    · omega
    · rw [h'] at h; simp at h
    · have := S.below _ _ _ h'; simp only [h] at this; omega
  refine ⟨G2, K, E2, T2, fun b hb => (Kimg b hb).mono Mk, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i b hb
    simp only [came] at hb
    split at hb
    · simp at hb; exact Kr b hb
    · simp at hb
  · intro i b hb hm f' hf' hv a ha
    simp only [came] at hb ha
    split at hb
    · rename_i hp
      simp only [hp, ite_true] at hb ha
      simp at ha
      have hW := wback hb hm hp
      obtain ⟨f, hf, rfl⟩ := g2 hf'
      refine ⟨?_, Kne b f hW hf hv a ha⟩
      simp only [nb, Wlow hW, ite_false]
      have : (wl.any (·.1.1 == b.1.1) && f.ty.views) = true := by
        simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq]
        exact ⟨⟨b, (wl_iff b).2 hW, rfl⟩, hv⟩
      simp only [this, ite_true]
      exact List.mem_append_right _ ha
    · simp at hb
  · intro i b hb hm f' hf' hs
    simp only [came] at hb ⊢
    split at hb
    · rename_i hp
      simp only [hp, ite_true] at hb ⊢
      have hW := wback hb hm hp
      obtain ⟨f, hf, rfl⟩ := g2 hf'
      refine ⟨whole (f := f) hW hf hs, fun a ha => ?_⟩
      simp
      rcases grows (Wlow hW) ha with h | ⟨h, _⟩
      · exact (K_iff _).2 ⟨b, f, hW, hf, hs, a, h, rfl⟩
      · have : down a = a := Prod.ext rfl (Kr a h).symm
        rw [this]; exact h
    · simp at hb
  · intro i p b hb
    have fromBnd : b ∈ bnd G2 (d + 1, i) → ∃ e, es2[i]? = some e ∧ Img d σ e.bound b := by
      intro hb
      simp only [bnd] at hb
      split at hb
      · rename_i g hg
        have ha := A2 i; rw [hg] at ha
        obtain ⟨e, he, R⟩ := ha.right
        exact ⟨e, he, R.img b hb⟩
      · cases hb
    simp only [came] at hb
    split at hb
    · rename_i hp
      split at hb
      · exact fromBnd hb
      · split at hb
        · obtain ⟨q, h1, h2⟩ := (Option.any_eq_true _ _).1 hp
          have hm := M.arg i
          have := same i
          rw [h1] at this
          obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 this
          rw [he] at hm
          cases he2 : es2[i]? with
          | none => rw [he2] at hm; exact hm.elim
          | some e2 => rw [he2] at hm; exact ⟨e2, rfl, (Kimg b hb).mono (hm.2.2.2.2 q h1 h2)⟩
        · cases hb
    · split at hb
      · exact fromBnd hb
      · cases hb
  · intro i g' hg' hs b hb
    obtain ⟨g, hg, rfl⟩ := g2 hg'
    simp only [nb, ite_true] at hb
    rw [ite_eq_left (by exact hs)] at hb
    obtain ⟨b, _, rfl⟩ := List.mem_map.1 hb; rfl

theorem start_ok {c1 es n G1 s1 K kk} {F : Fn} (E : Entered d σ G0 c1 es n G1 s1)
    (ht : Typed F d G1) (Y : Ready d σ F.params es G1 K kk) :
    Sim (d + 1) (came F.params G1 K d) G1 (fun _ => True) s1.next F.start G1 := by
  have S := E.sim
  have p := S.pos
  have reach : ∀ {b s}, Img d σ b s → s.1.1.1 < d + 1 := fun h => Nat.lt_succ_of_le (S.reach h)
  refine ⟨by omega, ?_, Y.slots, ?_, ?_, ?_, S.ghost, ?_⟩
  · intro k q b hb
    obtain ⟨e, _, h⟩ := Y.gives k q b hb
    exact reach h
  · intro k
    have ha := E.arg k
    have hk := ht k
    simp only [Fn.start, ite_true]
    cases hg : G1 (d + 1, k) with
    | none =>
      rw [hg] at hk
      cases hq : F.params[k]? with
      | none => trivial
      | some q => rw [hq] at hk; exact hk.elim
    | some g =>
      rw [hg] at hk ha
      obtain ⟨e, he, R⟩ := ha.right
      cases hq : F.params[k]? with
      | none => rw [hq] at hk; exact hk.elim
      | some q =>
        rw [hq] at hk
        refine ⟨hk, by simp, fun _ => R.fine (E.fine e (List.mem_of_getElem? he)), fun b hb => ?_⟩
        by_cases hv : g.ty.views = true
        · simp only [inner, hk.views hv, ite_true, Param.came]
          cases hm : q.moves with
          | true =>
            exact .inr (.inr ⟨slots k, by simp, rfl, b.2, by simp [came, slots, hq, hm, bnd, hg, hb], fun h => ⟨h, rfl⟩⟩)
          | false =>
            refine .inr (.inr ⟨(((0, k), []), if q.ty.still then .r else .w), by simp, rfl, b.2,
              by simp [came, hq, hm, bnd, hg, hb], fun h => ⟨h, ?_⟩⟩)
            cases hs : q.ty.still with
            | false => rfl
            | true => have := Y.still k g hg (hk.still hs) b hb; rw [h] at this; cases this
        · rw [E.trim k g hg (by simpa using hv)] at hb; cases hb
  · intro z _
    cases G1 z with
    | none => trivial
    | some g => exact ⟨rfl, fun _ h => h, Iff.rfl, fun _ h => .inl h⟩
  · intro z g hz hg hs b hb
    by_cases hzd : z.1 < d
    · exact Nat.lt_succ_of_lt (S.low z g hzd hg hs b hb)
    · have : z = (d, z.2) := Prod.ext (by simp; omega) rfl
      rw [this] at hg
      have := S.loc z.2; rw [hg] at this
      obtain ⟨e, _, R⟩ := this.right
      exact reach (R.img b hb)
  · intro z hz _
    exact S.up z (by omega) fun h => by omega

/-! ## Out of a function -/

theorem strip_some {c : Env} {y z : Var} {f'} (h : strip c y z = some f') : z ≠ y ∧ ∃ f, c z = some f ∧ f'.ty = f.ty ∧
    f'.nils = f.nils ∧ (f'.spoiled = false → f.spoiled = false) ∧ (∀ b ∈ f'.bound, b ∈ f.bound ∧ via y b = false) ∧
    (f.spoiled = false → (∀ b ∈ f.bound, b.1.1 = y → b.1.2.contains .star = true) → f'.spoiled = false) := by
  by_cases hz : z = y
  · subst hz; simp [strip] at h
  refine ⟨hz, ?_⟩
  rw [strip, set_ne _ _ hz] at h
  simp only [access, unname, hz, ite_false, false_and, Option.map_map, Option.map_eq_some_iff] at h
  obtain ⟨f, h1, rfl⟩ := h
  refine ⟨f, h1, rfl, rfl, fun h => (Bool.or_eq_false_iff.1 h).1, ?_, ?_⟩
  · intro b hb
    have := List.mem_filter.1 hb
    exact ⟨this.1, by simpa using this.2⟩
  · intro hs hb
    refine Bool.or_eq_false_iff.2 ⟨hs, not_hit_low fun b h k => ?_⟩
    have := List.mem_filter.1 h
    have := this.2
    simp only [via, k, beq_self_eq_true, hb b (List.mem_filter.1 h).1 k] at this
    simp at this

theorem strip_none {c : Env} {y z : Var} (hz : z ≠ y) (h : strip c y z = none) : c z = none := by
  rw [strip, set_ne _ _ hz] at h
  simpa [access, unname] using h

theorem strip_of_none {c : Env} {y z : Var} (h : c z = none) : strip c y z = none := by
  by_cases hz : z = y
  · subst hz; simp [strip]
  · rw [strip, set_ne _ _ hz]; simp [access, unname, h]

/-- While the frame `d + 1` is let go: `ys` are the variables of it that may be left. -/
structure Leaving (d : Nat) (x : Nat) (F : Fn) (σ1 : Came) (G1 : Env) (n : Nat) (ys : List Nat) (G : Env) (s : St) : Prop where
  inv : Inv G s
  next : n ≤ s.next
  old : ∀ i p, ∀ b ∈ σ1 i p, b.1.1.1 ≤ d
  out : ∀ z : Var, z.1 ≤ d → z ≠ (d, x) → Grown z (G1 z) (G z)
  low : ∀ (z : Var) g, z.1 ≤ d → z ≠ (d, x) → G z = some g → g.spoiled = false → ∀ b ∈ g.bound, b.1.1.1 ≤ d
  res : ∃ g, G (d, x) = some g ∧ Conc F.ret g.ty ∧ g.spoiled = false ∧ (F.ret.views = false → g.bound = []) ∧
    ∀ b ∈ g.bound, b.1.1.1 = 0 ∨ (∃ i p, (i ∈ F.by_ ∨ F.thru.isEmpty = false ∧ p = [.star]) ∧ ∃ m, (b.1, m) ∈ σ1 i p ∧ (b.2 = .w → m = .w)) ∨ (b.1.1.1 = d + 1 ∧ b.1.2.contains .star = true)
  here : ∀ y g, G (d + 1, y) = some g → y ∈ ys ∧ consumed g.nils [] g.ty = true
  up : ∀ z : Var, z.1 > d + 1 → G z = none
  ghost : ∀ m g, G (0, m) = some g → g.ty = .int ∧ m < s.next ∧ g.bound = []

theorem leave_ok {x F σ1 G1 n} : ∀ ys {G s}, Leaving d x F σ1 G1 n ys G s →
    Safe (fun s' => ∃ G', Leaving d x F σ1 G1 n [] G' s') (leave (d + 1) s ys) := by
  intro ys
  induction ys with
  | nil => intro G s L; exact ⟨G, L⟩
  | cons y ys ih =>
    intro G s L
    simp only [leave]
    have hdom := L.inv.dom (d + 1, y)
    cases hg : G (d + 1, y) with
    | none =>
      rw [hg] at hdom
      have hs : s.store (d + 1, y) = none := by simpa using hdom.symm
      simp only [hs, Option.isNone_none, ite_true]
      refine ih ⟨L.inv, L.next, L.old, L.out, L.low, L.res, ?_, L.up, L.ghost⟩
      intro z g h
      obtain ⟨a, b⟩ := L.here z g h
      rcases List.mem_cons.1 a with rfl | a
      · rw [hg] at h; cases h
      · exact ⟨a, b⟩
    | some g =>
      rw [hg] at hdom
      have hs : (s.store (d + 1, y)).isNone = false := by
        cases h : s.store (d + 1, y) with
        | none => rw [h] at hdom; simp at hdom
        | some => rfl
      simp only [hs, Bool.false_eq_true, ite_false, release_step L.inv hg (L.here y g hg).2, Res.bind]
      refine ih (G := strip G (d + 1, y)) ⟨release_inv L.inv hg, L.next, L.old, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro z hz hx
        have h := L.out z hz hx
        have ne : z ≠ (d + 1, y) := by intro h; rw [h] at hz; simp at hz; omega
        cases h1 : strip G (d + 1, y) z with
        | none => rw [strip_none ne h1] at h; exact h
        | some f' =>
          obtain ⟨_, f, a, b1, b2, b3, b4, b5⟩ := strip_some h1
          rw [a] at h
          cases h0 : G1 z with
          | none => rw [h0] at h; exact h
          | some e =>
            rw [h0] at h
            refine ⟨b1.trans h.1, by rw [b2]; exact h.2.1, ⟨fun hs => b5 (h.2.2.1.1 hs) fun b hb hy => ?_,
              fun hs => h.2.2.1.2 (b3 hs)⟩, fun b hb => h.2.2.2 b (b4 b hb).1⟩
            have := L.low z f hz hx a (h.2.2.1.1 hs) b hb
            rw [hy] at this; simp at this; omega
      · intro z g' hz hx h1 h2 b hb
        obtain ⟨_, f, a, _, _, b3, b4, _⟩ := strip_some h1
        exact L.low z f hz hx a (b3 h2) b (b4 b hb).1
      · obtain ⟨g0, a, b1, b2, b3, b4⟩ := L.res
        cases h1 : strip G (d + 1, y) (d, x) with
        | none => rw [strip_none (by simp) h1] at a; cases a
        | some f' =>
          obtain ⟨_, f, a', c1, c2, _, c4, c5⟩ := strip_some h1
          rw [a] at a'; cases a'
          refine ⟨f', rfl, (by rw [c1]; exact b1), c5 b2 fun b hb hy => ?_, fun hv => ?_, fun b hb => b4 b (c4 b hb).1⟩
          · rcases b4 b hb with h | ⟨i, _, _, _, h, _⟩ | ⟨_, h⟩
            · rw [hy] at h; simp at h
            · -- what a parameter came with is older than the frame
              have := L.old _ _ _ h
              rw [hy] at this; simp at this; omega
            · exact h
          · have := b3 hv
            cases hl : f'.bound with
            | nil => rfl
            | cons b l => have := (c4 b (by rw [hl]; simp)).1; rw [b3 hv] at this; cases this
      · intro z g' h1
        obtain ⟨ne, f, a, b1, b2, _⟩ := strip_some h1
        obtain ⟨k1, k2⟩ := L.here z f a
        refine ⟨(List.mem_cons.1 k1).resolve_left fun h => ne (by rw [h]), by rw [b1, b2]; exact k2⟩
      · intro z hz; exact strip_of_none (L.up z hz)
      · intro m g' h1
        obtain ⟨_, f, a, b1, _, _, b4, _⟩ := strip_some h1
        have := L.ghost m f a
        refine ⟨b1.trans this.1, this.2.1, List.eq_nil_iff_forall_not_mem.2 fun b hb => ?_⟩
        have hb := (b4 b hb).1
        rw [this.2.2] at hb; cases hb

/-! ## The names of a function -/

/-- Only the variables in `L` are new. -/
def Adds (c c' : Env) (L : List Nat) : Prop := ∀ y, (c' (1, y)).isSome → (c (1, y)).isSome ∨ y ∈ L

theorem Adds.trans {a b c : Env} {L M} (h : Adds a b L) (k : Adds b c M) : Adds a c (L ++ M) := by
  intro y hy
  rcases k y hy with h1 | h1
  · exact (h y h1).imp id fun h => List.mem_append_left _ h
  · exact .inr (List.mem_append_right _ h1)

theorem adds_access {c : Env} {x p k} : Adds c (access c x p k) [] := by
  intro y; simp only [access, Option.isSome_map]; exact .inl
theorem adds_out {c c' : Env} {x e} (h : moveOut c x = some (c', e)) : Adds c c' [] := by
  obtain ⟨_, _, _, _, rfl⟩ := moveOut_inv h
  intro y hy
  by_cases hx : ((1, y) : Var) = x
  · rw [hx] at hy; simp at hy
  · rw [set_ne _ _ hx] at hy; exact adds_access y hy
theorem adds_fresh {c c' : Env} {x e} (h : fresh c (1, x) e = some c') : Adds c c' [x] := by
  obtain ⟨_, rfl⟩ := fresh_inv h
  intro y hy
  by_cases hx : y = x
  · exact .inr (by simp [hx])
  · rw [set_ne _ _ (by simpa using hx)] at hy; exact .inl hy
theorem adds_nils {c : Env} {x ns} : Adds c (addNils c x ns) [] := by
  intro y; simp only [addNils, Option.isSome_map]; exact .inl
theorem adds_spread {c c' : Env} {e y p b} (h : spread c e y p b = some c') : Adds c c' [] := by
  simp only [spread] at h
  split at h <;> simp at h
  subst h
  intro y; simp only [Option.isSome_map]; exact .inl

theorem adds_step {c c' : Env} {q} (h : Stores.check c (inFrame 1 q) = some c') : Adds c c' (sets (.base q)) := by
  cases q with
  | int | lin | code | nil => exact adds_fresh h
  | borrow x k y p =>
    simp only [inFrame, Stores.check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, h⟩ := h
    exact adds_access.trans (adds_fresh h)
  | bind x k y p =>
    simp only [inFrame, Stores.check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨_, t⟩, _, h⟩ := h
    cases t <;> simp only [reduceCtorEq] at h
    exact adds_access.trans (adds_fresh h)
  | copy x y p =>
    simp only [inFrame, Stores.check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, h⟩ := h
    split at h <;> try simp at h
    exact adds_access.trans (adds_fresh h)
  | move x y =>
    simp only [inFrame, Stores.check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨_, _⟩, h1, h⟩ := h
    simp only at h
    split at h <;> try simp at h
    exact (adds_out h1).trans (adds_fresh h)
  | pair x y z =>
    simp only [inFrame, Stores.check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨_, _⟩, h1, ⟨_, _⟩, h2, h⟩ := h
    simp only at h
    split at h <;> try simp at h
    exact ((adds_out h1).trans (adds_out h2)).trans (adds_fresh h)
  | unpack x y z =>
    simp only [inFrame, Stores.check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨_, _⟩, h1, h⟩ := h
    simp only at h
    split at h <;> try simp at h
    obtain ⟨_, h⟩ := h
    obtain ⟨_, h2, h3⟩ := Option.bind_eq_some_iff.1 h
    exact ((adds_out h1).trans (adds_fresh h2)).trans (adds_fresh h3)
  | take x y p =>
    simp only [inFrame, Stores.check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, h⟩ := h
    split at h <;> try simp at h
    exact (adds_access.trans adds_nils).trans (adds_fresh h)
  | unwrap x y =>
    simp only [inFrame, Stores.check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨_, _⟩, h1, h⟩ := h
    simp only at h
    split at h <;> try simp at h
    exact (adds_out h1).trans (adds_fresh h.2)
  | store y p z =>
    simp only [inFrame, Stores.check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨c1, f⟩, h1, h⟩ := h
    have put : ∀ {a : Env} {e : Ent}, Adds a (set a (1, y) (some e)) [y] := by
      intro a e w hw
      by_cases hx : w = y
      · exact .inr (by simp [hx])
      · rw [set_ne _ _ (by simpa using hx)] at hw; exact .inl hw
    simp only at h
    split at h
    · split at h
      · split at h <;> simp at h
        subst h; exact (adds_out h1).trans put
      · split at h <;> simp at h
        subst h; exact ((adds_out h1).trans adds_access).trans put
    · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
      split at h <;> try simp at h
      have w : ∀ {a b : Env}, Adds a b [] → Adds a b [y] := fun h y hy => (h y hy).imp id (by simp)
      split at h
      · obtain ⟨_, h2, h⟩ := Option.bind_eq_some_iff.1 h
        simp only [Option.some.injEq] at h; subst h
        exact w ((((adds_out h1).trans adds_access).trans (adds_spread h2)).trans adds_nils)
      · simp only [Option.some.injEq] at h; subst h
        exact w (((adds_out h1).trans adds_access).trans adds_nils)
  | put y p z =>
    simp only [inFrame, Stores.check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨c1, f⟩, h1, _, _, h⟩ := h
    simp only at h
    split at h <;> try simp at h
    have w : ∀ {a b : Env}, Adds a b [] → Adds a b [y] := fun h y hy => (h y hy).imp id (by simp)
    split at h
    · exact w (((adds_out h1).trans adds_access).trans (adds_spread h))
    · simp only [Option.some.injEq] at h; subst h
      exact w ((adds_out h1).trans adds_access)
  | use k y p =>
    simp only [inFrame, Stores.check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, h⟩ := h
    split at h <;> simp at h
    subst h; exact adds_access
  | drop x =>
    simp only [inFrame, Stores.check] at h
    split at h <;> try simp at h
    obtain ⟨_, rfl⟩ := h
    intro y hy
    by_cases hx : y = x
    · subst hx; simp at hy
    · rw [set_ne _ _ (by simpa using hx)] at hy; exact adds_access y hy
  | consume x =>
    simp only [inFrame, Stores.check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨_, _⟩, h1, h⟩ := h
    simp only at h
    split at h <;> simp at h
    subst h; exact adds_out h1

theorem adds_basic {c c' : Env} {q} (h : basic c q = some c') : Adds c c' (sets (.base q)) := by
  cases q
  case copy x y p =>
    simp only [basic] at h
    split at h
    case h_2 => exact adds_step h
    split at h
    · exact adds_access.trans (adds_fresh h)
    · exact adds_step h
  all_goals exact adds_step h

theorem adds_mix {ps : List Param} {c c' : Env} {es es'} (h : mix ps c es = some (c', es')) : Adds c c' [] := by
  simp only [mix] at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [h.1]; exact fun y h => .inl h
  · split at h <;> simp at h
    rw [← h.1]; intro y hy; simp at hy; exact .inl hy

theorem adds_args : ∀ {ys c c' es}, args c ys = some (c', es) → Adds c c' [] := by
  intro ys
  induction ys with
  | nil => intro c c' es h; simp [args] at h; rw [h.1]; exact fun y h => .inl h
  | cons y ys ih =>
    intro c c' es h
    simp only [args, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨_, _⟩, h1, ⟨_, _⟩, h2, h3⟩ := h
    simp only at h3
    split at h3 <;> simp at h3
    obtain ⟨rfl, _⟩ := h3
    exact (adds_out h1).trans (ih h2)

theorem adds_join {ns c d j} (h : join ns c d = some j) : Adds c j [] := by
  intro y hy
  simp only [join] at h
  split at h <;> simp at h
  rw [← h, look_eq] at hy
  split at hy
  · cases h1 : c (1, y) with
    | none => simp [h1] at hy
    | some => exact .inl rfl
  · simp at hy

theorem Adds.weak {c c' : Env} {L M} (h : Adds c c' L) (k : ∀ y ∈ L, y ∈ M) : Adds c c' M :=
  fun y hy => (h y hy).imp id (k y)

theorem Adds.refl {c : Env} {L} : Adds c c L := fun _ hy => .inl hy

/-- Every way out of a statement has only what there was, and what the statement sets. -/
def AddsL (c : Env) (L : Outs) (S : List Nat) : Prop := ∀ k c', At' L k c' → Adds c c' S

theorem adds_one {c c' : Env} {S} (h : Adds c c' S) : AddsL c [some c'] S := by
  intro k d hd
  cases k with
  | zero => exact hd.head ▸ h
  | succ k => exact (at_nil (at_succ.1 hd)).elim

theorem adds_join? {ns c d j} (h : join? ns c d = some j) {i} (hi : j = some i) :
    (∃ e, c = some e ∧ Adds e i []) ∨ ∃ e, d = some e ∧ Adds e i [] := by
  subst hi
  cases c with
  | none => simp only [join?, Option.some.injEq] at h; exact .inr ⟨i, h, .refl⟩
  | some c =>
    cases d with
    | none => simp only [join?, Option.some.injEq] at h; exact .inl ⟨i, by rw [h], .refl⟩
    | some d =>
      simp only [join?, Option.map_eq_some_iff, Option.some.injEq] at h
      obtain ⟨_, h, rfl⟩ := h
      exact .inl ⟨c, rfl, adds_join h⟩

theorem adds_joins {ns c S} : ∀ {L M J}, joins ns L M = some J → AddsL c L S → AddsL c M S → AddsL c J S := by
  intro L
  induction L with
  | nil => intro M J h _ hM; simp only [joins, Option.some.injEq] at h; exact h ▸ hM
  | cons x L ih =>
    intro M J h hL hM
    cases M with
    | nil => simp only [joins, Option.some.injEq] at h; exact h ▸ hL
    | cons z M =>
      simp only [joins, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨e, h1, r, h2, rfl⟩ := h
      intro k d hd
      cases k with
      | zero =>
        rcases adds_join? h1 (i := d) (by simpa [At'] using hd) with ⟨u, hu, a⟩ | ⟨u, hu, a⟩
        · exact ((hL 0 u (by simp [At', hu])).trans a).weak (by simp)
        · exact ((hM 0 u (by simp [At', hu])).trans a).weak (by simp)
      | succ k => exact ih h2 (fun k e h => hL (k + 1) e (at_succ.2 h)) (fun k e h => hM (k + 1) e (at_succ.2 h)) k d (at_succ.1 hd)

theorem adds_scope {ns c S L M} (h : (match L with | d :: e :: r => (join? ns d e).map (· :: r) | r => some r) = some M)
    (hL : AddsL c L S) : AddsL c M S := by
  split at h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨j, h, rfl⟩ := h
    intro k d hd
    cases k with
    | zero =>
      rcases adds_join? h (i := d) (by simpa [At'] using hd) with ⟨u, hu, a⟩ | ⟨u, hu, a⟩
      · exact ((hL 0 u (by simp [At', hu])).trans a).weak (by simp)
      · exact ((hL 1 u (by simp [At', hu])).trans a).weak (by simp)
    | succ k => exact hL (k + 2) d (by simpa [At'] using hd)
  · simp only [Option.some.injEq] at h; exact h ▸ hL

theorem adds_settle {ns f S} (hf : ∀ c L, f c = some L → AddsL c L S) : ∀ {k c L}, settle ns f k c = some L → AddsL c L S := by
  have done : ∀ {c : Env} {r}, AddsL c r S → AddsL c (some c :: r.tail) S := by
    intro c r h k d hd
    cases k with
    | zero => exact hd.head ▸ .refl
    | succ k => exact h (k + 1) d (at_tail.1 (at_succ.1 hd))
  intro k
  induction k with
  | zero => intro c c' h; cases h
  | succ k ih =>
    intro c L h
    simp only [settle, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨r, h1, h2⟩ := h
    split at h2
    · split at h2
      · simp only [Option.some.injEq] at h2; subst h2; exact done (hf _ _ h1)
      · obtain ⟨j, h3, h4⟩ := Option.bind_eq_some_iff.1 h2
        exact fun k d hd => (adds_join h3).trans (ih h4 k d hd)
    · simp only [Option.some.injEq] at h2; subst h2; exact done (hf _ _ h1)

theorem check_scope {P : Prog} {ns c a M} (h : check P ns c (.scope a) = some M) : ∃ L, check P ns c a = some L ∧
    (match L with | d :: e :: r => (join? ns d e).map (· :: r) | r => some r) = some M := by
  simp only [check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨L, h1, h2⟩ := h
  refine ⟨L, h1, ?_⟩
  rcases L with _ | ⟨d, _ | ⟨e, r⟩⟩
  · exact h2
  · exact h2
  · simp only [Option.map_eq_bind]; exact h2

/-- Either `b` runs after `a`, or the end of `a` cannot be reached. -/
theorem check_seq {P : Prog} {ns c a b M} (h : check P ns c (.seq a b) = some M) : ∃ L, check P ns c a = some L ∧
    ((∃ d r N, L = some d :: r ∧ check P ns d b = some N ∧ joins ns (none :: r) N = some M) ∨ (L = M ∧ ∀ d, ¬ At' L 0 d)) := by
  simp only [check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨L, h1, h2⟩ := h
  refine ⟨L, h1, ?_⟩
  split at h2
  · obtain ⟨N, h3, h4⟩ := Option.bind_eq_some_iff.1 h2
    exact .inl ⟨_, _, N, rfl, h3, h4⟩
  · rename_i hn
    simp only [Option.some.injEq] at h2
    refine .inr ⟨h2, fun d hd => ?_⟩
    cases L with
    | nil => exact at_nil hd
    | cons x L =>
      obtain rfl : x = some d := by simpa [At'] using hd
      exact hn d L rfl

theorem adds_check {P : Prog} {ns q} : ∀ {c L}, check P ns c q = some L → AddsL c L (sets q) := by
  induction q with
  | skip => intro c L h; simp only [check, Option.some.injEq] at h; subst h; exact adds_one .refl
  | panic => intro c L h j d hd; simp only [check, Option.some.injEq] at h; subst h; simp [At'] at hd
  | forget y p =>
    intro c L h; simp only [check, Option.some.injEq] at h; subst h
    exact adds_one fun z hz => .inl (by simpa [forgetNils] using hz)
  | claim k y p =>
    intro c L h; simp only [check, Option.some.injEq] at h; subst h
    exact adds_one fun z hz => .inl (by simpa [access] using hz)
  | lapse x t =>
    intro c L h
    simp only [check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨e, he, f, _, ⟨c1, f'⟩, h1, h⟩ := h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst h
    refine adds_one fun z hz => .inl ?_
    obtain ⟨_, _, _, _, rfl⟩ := moveOut_inv h1
    by_cases hx : z = x
    · subst hx; simp [he]
    · rw [set_ne _ _ (by simpa using hx)] at hz
      by_cases ht : z = t
      · subst ht; simp at hz
      · rw [set_ne _ _ (by simpa using ht)] at hz; simpa [access] using hz
  | exit k =>
    intro c L h j d hd
    simp only [check, Option.some.injEq] at h; subst h
    simp only [At', List.getElem?_append, List.length_replicate, List.getElem?_replicate] at hd
    split at hd
    · simp at hd
    · cases hj : j - (k + 1) with
      | zero => simp [hj] at hd; exact hd ▸ .refl
      | succ => simp [hj] at hd
  | scope a iha => intro c L h; obtain ⟨M, h1, h2⟩ := check_scope h; exact adds_scope h2 (iha h1)
  | seq a b iha ihb =>
    intro c L h
    obtain ⟨M, h1, ⟨d, r, N, rfl, h2, h3⟩ | ⟨rfl, _⟩⟩ := check_seq h
    · have ha := iha h1
      refine adds_joins h3 (fun k e he => ?_) (fun k e he => (ha 0 d rfl).trans (ihb h2 k e he))
      cases k with
      | zero => exact (at_none he).elim
      | succ k => exact (ha (k + 1) e he).weak fun y hy => List.mem_append_left _ hy
    · exact fun k e he => (iha h1 k e he).weak fun y hy => List.mem_append_left _ hy
  | ite a b iha ihb =>
    intro c c' h
    simp only [check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨d, h1, e, h2, h3⟩ := h
    exact adds_joins h3 (fun k e he => (iha h1 k e he).weak fun y hy => List.mem_append_left _ hy)
      (fun k e he => (ihb h2 k e he).weak fun y hy => List.mem_append_right _ hy)
  | ifNil y p a b iha ihb =>
    intro c c' h
    simp only [check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨_, t⟩, _, h⟩ := h
    simp only at h
    split at h
    case h_2 => cases h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨d, h1, e, h2, h3⟩ := h
    exact adds_joins h3 (fun k e he => ((adds_access.trans adds_nils).trans (iha h1 k e he)).weak fun y hy => List.mem_append_left _ (by simpa using hy))
      (fun k e he => (adds_access.trans (ihb h2 k e he)).weak fun y hy => List.mem_append_right _ (by simpa using hy))
  | loop a iha => intro c c' h; simp only [check] at h; exact adds_settle (fun _ _ h => iha h) h
  | base q =>
    intro c c' h; simp only [check] at h; split at h <;> try simp at h
    obtain ⟨_, h, rfl⟩ := h; exact adds_one (adds_basic h)
  | raw x k =>
    intro c c' h; simp only [check, Option.map_eq_some_iff] at h
    obtain ⟨_, h, rfl⟩ := h; exact adds_one (adds_fresh h)
  | call x f ys =>
    intro c c' h
    simp only [check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨F, _, ⟨_, _⟩, h1, h2⟩ := h
    simp only at h2
    split at h2
    case isFalse => cases h2
    obtain ⟨⟨_, _⟩, hm, h2⟩ := Option.bind_eq_some_iff.1 h2
    simp only at h2 hm
    obtain ⟨_, h3, rfl⟩ := Option.map_eq_some_iff.1 h2; exact adds_one (((adds_args h1).trans (adds_mix hm)).trans (adds_fresh h3))
  | hide k x y =>
    intro c c' h
    simp only [check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨S, _, ⟨_, _⟩, h1, t, _, h2⟩ := h
    simp only at h2
    split at h2 <;> try simp at h2
    obtain ⟨_, h2, rfl⟩ := h2; exact adds_one ((adds_out h1).trans (adds_fresh h2))
  | callv o k x y ys =>
    intro c c' h
    simp only [check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨F, _, ⟨_, _⟩, h1, h2⟩ := h
    simp only at h2
    split at h2 <;> try simp at h2
    obtain ⟨_, h2, rfl⟩ := h2; exact adds_one ((adds_args h1).trans (adds_fresh h2))

theorem within_check {P : Prog} {ns c L q} (W : Within ns c) (hq : ∀ y ∈ sets q, y ∈ ns) (h : check P ns c q = some L) :
    WithinL ns L := fun k c' hk y hy => (adds_check h k c' hk y hy).elim (W y) (hq y)

theorem within_start {F : Fn} : Within F.names F.start := by
  intro y h
  simp only [Fn.start, ite_true, Option.isSome_map] at h
  refine List.mem_append_left _ (List.mem_range.2 ?_)
  exact (List.getElem?_eq_some_iff.1 (Option.isSome_iff_exists.1 h).choose_spec).1

theorem names_all {P : Prog} {F : Fn} {c'} (h : check P F.names F.start F.body = some [some c']) : Within F.names c' :=
  within_check within_start (fun _ => List.mem_append_right _) h 0 c' rfl

/-! ## Calls -/

theorem access_nils {c : Env} {x p k y f} (h : access c x p k y = some f) (hy : y ≠ x) :
    ∃ e, c y = some e ∧ f.nils = e.nils ∧ f.ty = e.ty := by
  simp only [access, Option.map_eq_some_iff] at h
  obtain ⟨e, h1, rfl⟩ := h
  exact ⟨e, h1, by simp [hy], rfl⟩

/-- The end of a function that its checker accepted. -/
theorem finish_ok {P : Prog} {F : Fn} {σ1 : Came} {c1 es n G1 s1 c2 G2 s2 x} (E : Entered d σ G0 c1 es n G1 s1)
    (hn : s1.next ≤ s2.next) (hF : F.core P = true) (h2 : check P F.names F.start F.body = some [some c2])
    (I2 : Inv G2 s2) (S2 : Sim (d + 1) σ1 G1 (fun _ => True) s2.next c2 G2) (hx : c1 (1, x) = none) :
    Safe (fun s' => ∃ G', Leaving d x F σ1 G1 s1.next [] G' s')
      ((step s2 (.move (d, x) (d + 1, F.result))).bind (leave (d + 1) · F.names)) := by
  have p := E.sim.pos
  simp only [Fn.core, h2, Bool.and_eq_true] at hF
  obtain ⟨hr, ha⟩ := hF
  split at hr <;> try simp at hr
  rename_i e he
  obtain ⟨⟨hty, hs⟩, hg⟩ := hr
  have hout : moveOut c2 (1, F.result) = some (set (access c2 (1, F.result) [] .w) (1, F.result) none,
      { e with bound := inner e.ty e.bound }) := by simp [moveOut, he, hs]
  obtain ⟨G3, g, k1, R, S3, _⟩ := S2.moveOut hout
  have hx1 : G1 (d, x) = none := by have := E.sim.loc x; rw [hx] at this; exact this.none_
  have hx3 : G3 (d, x) = none := by
    have := S3.out (d, x) (Nat.lt_succ_self _)
    rw [hx1] at this
    cases h : G3 (d, x) with
    | none => rfl
    | some => rw [h] at this; simp only [Grown] at this; omega
  have hc : Stores.check G2 (.move (d, x) (d + 1, F.result)) = some (set G3 (d, x) (some g)) := by
    simp [Stores.check, k1, fresh, hx3]
  have hm : Safe (fun s => Inv (set G3 (d, x) (some g)) s) (step s2 (.move (d, x) (d + 1, F.result))) := Good.safe (step_sound I2 hc)
  refine hm.bind fun s3 r3 I3 => ?_
  have n3 := step_next r3
  refine leave_ok F.names (G := set G3 (d, x) (some g)) ⟨I3, by omega, ?_, ?_, ?_, ⟨g, by simp, ?_⟩, ?_, ?_, ?_⟩
  · intro i p b hb; exact Nat.le_of_lt_succ (S3.below i p b hb)
  · intro z hz hzx; rw [set_ne _ _ hzx]; exact S3.out z (Nat.lt_succ_of_le hz)
  · intro z g' hz hzx h h1 b hb
    rw [set_ne _ _ hzx] at h
    exact Nat.le_of_lt_succ (S3.low z g' (Nat.lt_succ_of_le hz) h h1 b hb)
  · have hty : Conc F.ret g.ty := hty ▸ R.ty
    refine ⟨hty, R.fine hs, ?_, ?_⟩
    · intro hv
      obtain ⟨g0, _, _, hg0, _⟩ := moveOut_inv k1
      have : g.ty.views = false := by
        cases h : g.ty.views with
        | false => rfl
        | true => rw [hty.views h] at hv; cases hv
      rw [hg0] at this ⊢
      simp only at this
      simp [inner, this]
    · intro b hb
      rcases R.img b hb with h | ⟨y, _, h, h', _⟩ | ⟨a, h, h0, m, h', hm⟩
      · exact .inl h
      · refine .inr (.inr ⟨by rw [h], ?_⟩)
        have := hg _ _ _ _ h'
        simp only [Fn.gives, Bool.and_eq_true] at this
        exact this.2
      · refine .inr (.inl ⟨a.1.1.2, a.1.2, ?_, m, h', fun k => (hm k).1⟩)
        have := hg _ _ _ _ h
        simp only [Fn.gives, h0, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at this
        refine this.imp (by simp) fun h => ⟨?_, h.2⟩
        cases ht : F.thru with
        | nil => rw [ht] at h; simp at h
        | cons => rfl
  · intro y g' h
    rw [set_ne _ _ (by simp)] at h
    have hl := S3.loc y
    rw [h] at hl
    obtain ⟨e', he', R'⟩ := hl.right
    have hy : y ≠ F.result := by intro h; subst h; simp at he'
    rw [set_ne _ _ (by simpa using hy)] at he'
    obtain ⟨e0, k0, k2, k3⟩ := access_nils he' (by simpa using hy)
    have hmem := names_all h2 y (by simp [k0])
    refine ⟨hmem, ?_⟩
    have := List.all_eq_true.1 ha y hmem
    simp only [Bool.or_eq_true, beq_iff_eq, hy, false_or, k0, Option.all_some] at this
    rw [← k3] at this
    exact R'.ty.consumed (by rw [← k2]; exact R'.nils) this
  · intro z hz
    rw [set_ne _ _ (by intro h; rw [h] at hz; simp at hz; omega)]; exact S3.up z hz trivial
  · intro m g' h
    rw [set_ne _ _ (by simp; omega)] at h
    have := S3.ghost m g' h
    exact ⟨this.1, by omega, this.2.2⟩

/-- What the caller's checker says of a call is right once the function has returned. -/
theorem back_ok {F : Fn} {K kk c1 es n G1 s1 x G' s'} (E : Entered d σ G0 c1 es n G1 s1) (Y : Ready d σ F.params es G1 K kk)
    (L : Leaving d x F (came F.params G1 K d) G1 s1.next [] G' s') :
    Sim d σ G0 (fun _ => True) s'.next
      (set c1 (1, x) (some { ty := F.ret, bound := inner F.ret (gather F.by_ es ++ if F.thru.isEmpty then [] else kk) })) G' := by
  have S := E.sim
  have p := S.pos
  have gone : ∀ y, G' (d + 1, y) = none := by
    intro y
    cases h : G' (d + 1, y) with
    | none => rfl
    | some g => have := (L.here y g h).1; cases this
  refine ⟨S.pos, S.below, S.slots, ?_, ?_, ?_, L.ghost, ?_⟩
  · intro y
    by_cases hy : y = x
    · subst hy
      obtain ⟨g, a, b1, b2, b3, b4⟩ := L.res
      rw [set_self, a]
      refine ⟨b1, by simp, fun _ => b2, fun b hb => ?_⟩
      have hv : F.ret.views = true := by
        cases h : F.ret.views with
        | true => rfl
        | false => rw [b3 h] at hb; cases hb
      simp only [inner, hv, ite_true]
      rcases b4 b hb with h | ⟨i, p, hi | ⟨ht, rfl⟩, m, h, hm⟩ | ⟨h, _⟩
      · exact .inl h
      · obtain ⟨e, he, k⟩ := Y.gives i p _ h
        have k : Img d σ e.bound b := by
          rcases k with k | ⟨y, m', k1, k2, k3⟩ | ⟨a, k1, k2, m', k3, k4⟩
          · exact .inl k
          · exact .inr (.inl ⟨y, m', k1, k2, fun h => k3 (hm h)⟩)
          · exact .inr (.inr ⟨a, k1, k2, m', k3, fun h => k4 (hm h)⟩)
        refine k.mono fun a ha => List.mem_append_left _ (List.mem_flatMap.2 ⟨i, hi, ?_⟩)
        simp only [he]; exact ha
      · have hK : (b.1, m) ∈ K := by
          simp only [came] at h
          split at h
          · simpa using h
          · simp at h
        have k := Y.kept _ hK
        have k : Img d σ kk b := by
          rcases k with k | ⟨y, m', k1, k2, k3⟩ | ⟨a, k1, k2, m', k3, k4⟩
          · exact .inl k
          · exact .inr (.inl ⟨y, m', k1, k2, fun h => k3 (hm h)⟩)
          · exact .inr (.inr ⟨a, k1, k2, m', k3, fun h => k4 (hm h)⟩)
        refine k.mono fun a ha => List.mem_append_right _ ?_
        rw [ht]; exact ha
      · have := (L.inv.src _ g b a b2 hb).2
        rw [show b.1.1 = (d + 1, b.1.1.2) from Prod.ext h rfl, gone] at this
        cases this
    · rw [set_ne _ _ (by simpa using hy)]
      have h1 := S.loc y
      have h2 := L.out (d, y) (Nat.le_refl _) (by simpa using hy)
      cases hc : c1 (1, y) with
      | none =>
        rw [hc] at h1; rw [h1.none_] at h2
        cases h : G' (d, y) with
        | none => trivial
        | some g => rw [h] at h2; simp only [Grown] at h2; omega
      | some e =>
        rw [hc] at h1
        obtain ⟨g1, k1, R⟩ := h1.left
        rw [k1] at h2
        cases h : G' (d, y) with
        | none => rw [h] at h2; exact h2.elim
        | some g =>
          rw [h] at h2
          obtain ⟨a, b, f, i⟩ := h2
          exact ⟨by rw [a]; exact R.ty, fun n hn => b n (R.nils n hn), fun h => f.1 (R.fine h), fun b hb =>
            (i b hb).elim (R.img b) .inl⟩
  · intro z hz
    have h1 := S.out z hz
    have h2 := L.out z (Nat.le_of_lt hz) (by intro h; rw [h] at hz; simp at hz)
    cases h0 : G0 z with
    | none =>
      rw [h0] at h1
      cases hg : G1 z with
      | none => rw [hg] at h2; cases h : G' z with
        | none => trivial
        | some => rw [h] at h2; exact h2
      | some => rw [hg] at h1; cases h : G' z with
        | none => trivial
        | some => exact h1
    | some e =>
      rw [h0] at h1
      cases hg : G1 z with
      | none => rw [hg] at h1; exact h1.elim
      | some g1 =>
        rw [hg] at h1 h2
        cases h : G' z with
        | none => rw [h] at h2; exact h2.elim
        | some g =>
          rw [h] at h2
          obtain ⟨a1, b1, f1, i1⟩ := h1
          obtain ⟨a2, b2, f2, i2⟩ := h2
          exact ⟨a2.trans a1, fun n hn => b2 n (b1 n hn), f1.trans f2, fun b hb => (i2 b hb).elim (i1 b) .inr⟩
  · intro z g hz hg hs b hb
    have h2 := L.out z (Nat.le_of_lt hz) (by intro h; rw [h] at hz; simp at hz)
    -- its sources are those it had when the call began, and storage from raw code
    rw [hg] at h2
    cases h1 : G1 z with
    | none =>
      rw [h1] at h2; simp only [Grown] at h2
      have := (L.ghost z.2 g (by rw [← hg, ← h2])).2.2
      rw [this] at hb; cases hb
    | some g1 =>
      rw [h1] at h2
      rcases h2.2.2.2 b hb with h | h
      · exact S.low z g1 hz h1 (h2.2.2.1.2 hs) b h
      · omega
  · intro z hz _
    by_cases h : z.1 = d + 1
    · rw [show z = (d + 1, z.2) from Prod.ext h rfl]; exact gone _
    · exact L.up z (by omega)

/-- A callee runs any accepted function, and gives back what its signature says. -/
def CallOk (P : Prog) (cf : Callee) : Prop :=
  ∀ {d σ G0 c1 es n G1 s1 F f x}, P f = some F → Entered d σ G0 c1 es n G1 s1 →
    Typed F d G1 → ∀ {c2 es2}, mix F.params c1 es = some (c2, es2) → c2 (1, x) = none →
    Safe (Post d σ G0 (fun _ => True) s1.next
      (set c2 (1, x) (some { ty := F.ret, bound := inner F.ret (yields F c1 es es2) }))) (cf (d + 1) s1 f (d, x))

/-- A statement ended in one of the ways its checker foresaw. -/
def Posts (d : Nat) (σ : Came) (G0 : Env) (n : Nat) (L : Outs) (r : Nat × St) : Prop :=
  ∃ c', At' L r.1 c' ∧ Post d σ G0 (fun _ => True) n c' r.2

theorem Post.forget {n s'} {c c' : Env} (h : ∀ y, LeO (c (1, y)) (c' (1, y))) :
    Post d σ G0 T n c s' → Post d σ G0 T n c' s'
  | ⟨G', I', S', n'⟩ => ⟨G', I', S'.forget h, n'⟩

theorem Posts.le {n L M r} (h : LeL L M) : Posts d σ G0 n L r → Posts d σ G0 n M r
  | ⟨c, a, b⟩ => let ⟨c', a', l⟩ := h r.1 c a; ⟨c', a', b.forget l⟩

theorem Posts.later {n m L r} (h : n ≤ m) : Posts d σ G0 m L r → Posts d σ G0 n L r
  | ⟨c, a, G, I, S, l⟩ => ⟨c, a, G, I, S, Nat.le_trans h l⟩

/-- A simple statement ends at its end. -/
theorem Safe.simple {n c'} {r : Res St} (h : Safe (Post d σ G0 (fun _ => True) n c') r) :
    Safe (Posts d σ G0 n [some c']) (r.bind fun s => .ok (0, s)) :=
  h.bind fun _ _ h => ⟨c', rfl, h⟩

/-- A round keeps what is known, or leaves, so any number of rounds does. -/
theorem rounds_ok {c' : Env} {L : Outs} {f : St → Res (Nat × St)} (H : ∀ {G s}, Inv G s → Sim d σ G0 (fun _ => True) s.next c' G →
    Safe (Posts d σ G0 s.next L) (f s)) (hL : ∀ d, At' L 0 d → ∀ y, LeO (d (1, y)) (c' (1, y))) :
    ∀ {n G s}, Inv G s → Sim d σ G0 (fun _ => True) s.next c' G →
    Safe (Posts d σ G0 s.next (some c' :: L.tail)) (rounds f n s) := by
  intro n
  induction n with
  | zero => intros; exact True.intro
  | succ n ih =>
    intro G s I S
    have I1 : Inv G (pick s).2 := inv_picks I _
    simp only [rounds]
    split
    · refine (H I1 S).bind ?_
      rintro ⟨k, s1⟩ _ ⟨e, he, G1, I1, S1, n1⟩
      cases k with
      | zero => exact (ih I1 (S1.forget (hL e he))).imp fun _ => Posts.later n1
      | succ k => exact ⟨e, at_succ.2 (at_tail.2 he), G1, I1, S1, n1⟩
    · exact ⟨c', rfl, G, I1, S, Nat.le_refl _⟩

/-- What a program says of its closures is what the proof takes from it. -/
def Agree (P : Prog) : Prop := ∀ {o k t}, P.closes o k t = true ↔ Known.closes o k t

theorem hide_ok {P : Prog} (A : Agree P) {how : Option Mode} {k : Nat} {t u v : Ty} (h : capsOf how t = some u)
    (hc : P.closes how.isNone k u = true) (r : Conc t v) : Conc (held how (.obj how.isNone k)) v := by
  cases how with
  | none => simp only [capsOf, Option.some.injEq] at h; subst h; exact .hidden (A.1 hc) r
  | some m =>
    cases t <;> simp only [capsOf] at h <;> try cases h
    split at h <;> simp at h
    rename_i hm
    subst hm; subst h
    obtain ⟨w, rfl, tw⟩ := r.view_inv
    exact .view (.hidden (A.1 hc) tw)

theorem Conc.obj_inv {o k u} (h : Conc (.obj o k) u) : ∃ t, Known.closes o k t ∧ Conc t u := by
  cases h with | hidden a b => exact ⟨_, a, b⟩

/-- The captures that a function value holds, from its hidden type. -/
theorem held_inv {how : Option Mode} {o k v} (h : Conc (held how (.obj o k)) v) :
    ∃ t w, Known.closes o k t ∧ Conc t w ∧ v = held how w ∧ Conc (held how t) v := by
  cases how with
  | none => obtain ⟨t, a, b⟩ := h.obj_inv; exact ⟨t, v, a, b, rfl, b⟩
  | some m =>
    obtain ⟨w, rfl, h'⟩ := Conc.view_inv h
    obtain ⟨t, a, b⟩ := h'.obj_inv
    exact ⟨t, w, a, b, rfl, .view b⟩

theorem closes_inv {P : Prog} {o k t} (h : P.closes o k t = true) : ∃ Z g u F q, P.sig k = some Z ∧ t = .pair (.code g) u ∧
    P g = some F ∧ F.params = q :: Z.params ∧ q.ty = held Z.how t ∧ F.ret = Z.ret ∧ F.by_ = Z.by_.map (· + 1) ∧ F.params.all (!·.moves) = true ∧ F.thru.isEmpty = true := by
  simp only [Prog.closes] at h
  split at h
  · rename_i Z g u hZ
    simp only [Bool.and_eq_true] at h
    obtain ⟨_, h⟩ := h
    split at h
    · rename_i F hF
      split at h
      · rename_i q ps hp
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        refine ⟨Z, g, u, F, q, hZ, rfl, hF, by rw [hp, h.1.1.2], h.1.1.1.2, h.1.2, h.2, ?_, h.1.1.1.1.1.1⟩
        rw [hp, List.all_cons, h.1.1.1.1.2, h.1.1.1.1.1.2]; rfl
      · cases h
    · cases h
  · cases h

/-- Nothing known in the callers or among the arguments is made from an argument's own place. -/
theorem Entered.calm {c1 es n G1 s1} (E : Entered d σ G0 c1 es n G1 s1) (i p) : access G1 (d + 1, i) p .r = G1 := by
  have S := E.sim
  have reach : ∀ {b s}, Img d σ b s → s.1.1.1 < d + 1 := by
    intro b s h; exact Nat.lt_succ_of_le (S.reach h)
  funext z
  simp only [access]
  cases hg : G1 z with
  | none => rfl
  | some g =>
    have key : g.spoiled = false → hit g (d + 1, i) p .r = false := by
      intro hs
      refine not_hit_low fun s hs' h => ?_
      suffices s.1.1.1 < d + 1 by rw [h] at this; simp at this
      rcases Nat.lt_trichotomy z.1 d with hz | hz | hz
      · exact Nat.lt_succ_of_lt (S.low z g hz hg hs s hs')
      · have hz : z = (d, z.2) := Prod.ext hz rfl
        have := S.loc z.2; rw [← hz, hg] at this
        obtain ⟨_, _, R⟩ := this.right; exact reach (R.img s hs')
      · by_cases hz' : z.1 = d + 1
        · have hz : z = (d + 1, z.2) := Prod.ext hz' rfl
          have := E.arg z.2; rw [← hz, hg] at this
          obtain ⟨_, _, R⟩ := this.right; exact reach (R.img s hs')
        · rw [S.up z hz fun h => absurd h hz'] at hg; cases hg
    simp only [Option.map_some, reduceCtorEq, and_false, ite_false, Option.some.injEq]
    cases hs : g.spoiled with
    | true => cases g; simp_all
    | false => rw [key hs]; cases g; simp_all

/-- Reading the code of a closure out of its captures: it is a function that fits the signature. -/
theorem code_ok {P : Prog} (A : Agree P) {Z : Sig} {k o c1 es n G1 s1} (hZ : P.sig k = some Z) (E : Entered d σ G0 c1 es n G1 s1)
    (ho : Z.how.isNone = o) (ht : es.map (·.ty) = held Z.how (.obj o k) :: Z.params.map (·.ty)) :
    ∃ F g s2 l t, P g = some F ∧ at_ s1 (d + 1, 0) (if o then [.fst] else [.star, .fst]) .r = .ok (s2, l, t, .code g) ∧
      s2.next = s1.next ∧ Entered d σ G0 c1 es n G1 s2 ∧ Typed F d G1 ∧ F.ret = Z.ret ∧ F.by_ = Z.by_.map (· + 1) ∧ F.params.all (!·.moves) = true ∧ F.thru.isEmpty = true := by
  obtain ⟨e, es', rfl⟩ : ∃ e es', es = e :: es' := by cases es with | nil => cases ht | cons e es => exact ⟨e, es, rfl⟩
  simp only [List.map_cons, List.cons.injEq] at ht
  obtain ⟨he, ht⟩ := ht
  obtain ⟨g0, hg0, R⟩ := (E.arg 0).left
  have r := R.ty; rw [he] at r
  obtain ⟨t, w, hc, tw, hw, hq⟩ := held_inv r
  obtain ⟨Z', g, u, F, q, hZ', rfl, hF, hp, hq', hr, hb, hn⟩ := closes_inv (A.2 hc)
  rw [hZ] at hZ'; cases hZ'
  obtain ⟨a, u', rfl, ha, _⟩ := tw.pair_inv
  obtain rfl : a = .code g := ha.plain rfl
  have hpl : place G1 (d + 1, 0) (if o then [.fst] else [.star, .fst]) .r = some (g0, .code g) := by
    have hs := R.fine (E.fine e (by simp))
    subst ho
    cases hh : Z.how with
    | none => simp [place, hg0, hw, hh, held, Ty.at_, hs]
    | some m => simp [place, hg0, hw, hh, held, Ty.at_, hs]
  obtain ⟨Q, L, q1, _, _, _, _, hf, q7, _⟩ := access_ok E.inv hpl
  have hv : Q.v = .code g := by cases h : Q.v <;> simp_all [Fits]
  have I2 := inv_access E.inv q7
  rw [E.calm] at I2
  refine ⟨F, g, { s1 with live := L }, Q.loc, Q.thr, hF, by rw [q1, hv], rfl, ⟨I2, E.sim, E.arg, E.fine, E.trim⟩, ?_, hr, hb, hn⟩
  intro i
  rw [hp]
  cases i with
  | zero => rw [hg0]; simp only [List.getElem?_cons_zero]; rw [hq']; exact hq
  | succ i =>
    have ha := E.arg (i + 1)
    simp only [List.getElem?_cons_succ] at ha ⊢
    have hk : (es'[i]?).map (·.ty) = (Z.params[i]?).map (·.ty) := by rw [← List.getElem?_map, ht, List.getElem?_map]
    cases he : es'[i]? with
    | none =>
      rw [he] at ha hk
      have : Z.params[i]? = none := by cases h : Z.params[i]? <;> simp_all
      rw [ha.none_, this]; trivial
    | some e =>
      rw [he] at ha hk
      obtain ⟨g, hg, R⟩ := ha.left
      cases h : Z.params[i]? with
      | none => rw [h] at hk; simp at hk
      | some q => rw [h] at hk; simp at hk; rw [hg]; simp only; rw [← hk]; exact R.ty

/-- The types that the caller's checker saw are those that `F` asks for. -/
theorem typed_call {F : Fn} {d σ G0 c1 es n G1 s1} (E : Entered d σ G0 c1 es n G1 s1) (ht : es.map (·.ty) = F.params.map (·.ty)) :
    Typed F d G1 := by
  intro k
  have ha := E.arg k
  have hk : (es[k]?).map (·.ty) = (F.params[k]?).map (·.ty) := by rw [← List.getElem?_map, ht, List.getElem?_map]
  cases he : es[k]? with
  | none =>
    rw [he] at ha hk
    have : F.params[k]? = none := by cases h : F.params[k]? <;> simp_all
    rw [ha.none_, this]; trivial
  | some e =>
    rw [he] at ha hk
    obtain ⟨g, hg, R⟩ := ha.left
    cases h : F.params[k]? with
    | none => rw [h] at hk; simp at hk
    | some q => rw [h] at hk; simp at hk; rw [hg]; simp only; rw [← hk]; exact R.ty

theorem Conc.flat {t u} (h : Conc t u) : t.flat = true → u.flat = true := by
  induction h with
  | int | lin | code => intro _; rfl
  | view h _ =>
    simp only [Ty.flat, Bool.not_eq_true', ← Bool.not_eq_true]; exact fun a b => a (h.views b)
  | opt _ ih => exact ih
  | pair _ _ iha ihb => simp only [Ty.flat, Bool.and_eq_true]; exact fun h => ⟨iha h.1, ihb h.2⟩
  | hidden => intro h; cases h

theorem forgetNils_le {c : Env} (y : Nat) (p : Path) : ∀ z, LeO (c (1, z)) (forgetNils c (1, y) p (1, z)) := by
  intro z
  unfold forgetNils
  cases c (1, z) with
  | none => trivial
  | some e =>
    simp only [Option.map_some]
    split
    · exact ⟨rfl, fun n hn => (List.mem_filter.1 hn).1, id, fun _ => id⟩
    · exact .refl _

/-- After an access that did not happen, what is known is still true: there is only less of it. -/
theorem access_le (c : Env) (x : Var) (p : Path) (k : Mode) (z : Var) : LeO (c z) (access c x p k z) := by
  unfold access
  cases c z with
  | none => trivial
  | some e =>
    refine ⟨rfl, fun n hn => ?_, fun h => ?_, fun _ h => h⟩
    · dsimp only at hn; split at hn
      · exact (List.mem_filter.1 hn).1
      · exact hn
    · simp only [Bool.or_eq_false_iff] at h; exact h.1

theorem exec_ok {P : Prog} {cf : Callee} (A : Agree P) (H : CallOk P cf) {ns n q} : ∀ {c G s L}, (∀ y ∈ sets q, y ∈ ns) → Within ns c →
    Inv G s → Sim d σ G0 (fun _ => True) s.next c G → check P ns c q = some L →
    Safe (Posts d σ G0 s.next L) (exec cf n d s q) := by
  induction q with
  | skip => intro c G s c' _ _ I S h; simp only [check, Option.some.injEq] at h; subst h; exact ⟨c, rfl, G, I, S, Nat.le_refl _⟩
  | panic => intro c G s c' _ _ I S h; trivial
  | forget y p =>
    intro c G s c' _ _ I S h
    simp only [check, Option.some.injEq] at h; subst h
    exact ⟨_, rfl, G, I, S.forget (forgetNils_le y p), Nat.le_refl _⟩
  | claim k y p =>
    intro c G s c' _ _ I S h
    simp only [check, Option.some.injEq] at h; subst h
    exact ⟨_, rfl, G, I, S.forget (fun z => access_le c (1, y) p k (1, z)), Nat.le_refl _⟩
  | lapse x t =>
    intro c G s c' _ _ I S h
    simp only [check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨e, he, f, hf, ⟨c1, f'⟩, h1, h⟩ := h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    rename_i hh
    obtain ⟨hxt, hs, hfl, _, hv⟩ := hh
    subst h
    obtain ⟨G1, g1, m1, _, S1, _⟩ := S.moveOut h1
    have le := S.loc x; rw [he] at le
    obtain ⟨g, hg, R⟩ := le.left
    have lf := S.loc t; rw [hf] at lf
    obtain ⟨k, hk, R'⟩ := lf.left
    obtain ⟨m, A, hA⟩ : ∃ m A, f.ty = .view m A := by
      cases hh : f.ty <;> rw [hh] at hv <;> simp [Ty.at_] at hv
      exact ⟨_, _, rfl⟩
    have hc := R'.ty; rw [hA] at hc
    obtain ⟨A', hk', _⟩ := hc.view_inv
    obtain ⟨s', a1, a2, a3⟩ := lapse_ok I hg (R.fine hs) (R.ty.flat hfl) hk hk' (by simpa using hxt) m1
    simp only [exec, a1, Res.bind]
    refine ⟨_, rfl, _, a3, ?_, Nat.le_of_eq a2.symm⟩
    rw [a2]
    refine S1.set x ⟨R.ty, R.nils, fun _ => R.fine hs, fun b hb => ?_⟩
    obtain ⟨b1, b2⟩ := List.mem_filter.1 hb
    have b2 : b.1.1 ≠ (d, t) := by simpa using b2
    rcases R.img b b1 with h | ⟨y, m, c1, c2, c3⟩ | ⟨a, c1, c2, c3⟩
    · exact .inl h
    · refine .inr (.inl ⟨y, m, c1, List.mem_filter.2 ⟨c2, ?_⟩, c3⟩)
      simp only [bne_iff_ne, ne_eq, Prod.mk.injEq, true_and]; intro h; exact b2 (by rw [c1, h])
    · refine .inr (.inr ⟨a, List.mem_filter.2 ⟨c1, ?_⟩, c2, c3⟩)
      simp only [bne_iff_ne, ne_eq]; intro h; rw [h] at c2; simp at c2
  | exit k =>
    intro c G s c' _ _ I S h
    simp only [check, Option.some.injEq] at h; subst h
    exact ⟨c, by simp [At'], G, I, S, Nat.le_refl _⟩
  | scope a iha =>
    intro c G s M hq W I S h
    obtain ⟨L, h1, h2⟩ := check_scope h
    refine (iha hq W I S h1).bind ?_
    rintro ⟨k, s1⟩ _ ⟨e, he, p⟩
    obtain ⟨c', a, l⟩ := scope_ok h2 (within_check (q := a) W hq h1) he
    exact ⟨c', a, p.forget l⟩
  | seq a b iha ihb =>
    intro c G s M hq W I S h
    have ha : ∀ y ∈ sets a, y ∈ ns := fun y hy => hq y (List.mem_append_left _ hy)
    have hb : ∀ y ∈ sets b, y ∈ ns := fun y hy => hq y (List.mem_append_right _ hy)
    obtain ⟨L, h1, h2⟩ := check_seq h
    have WL := within_check W ha h1
    refine (iha ha W I S h1).bind ?_
    rintro ⟨k, s1⟩ _ ⟨e, he, p⟩
    rcases h2 with ⟨d, r, N, rfl, h2, h3⟩ | ⟨rfl, hn⟩
    · have Wd := WL 0 d rfl
      have J := joins_ok (L := none :: r) (fun k e h => by
        cases k with
        | zero => exact (at_none h).elim
        | succ k => exact WL (k + 1) e h) (within_check Wd hb h2) h3
      cases k with
      | zero =>
        obtain rfl := he.head
        obtain ⟨G1, I1, S1, n1⟩ := p
        exact (ihb hb Wd I1 S1 h2).imp fun _ h => (h.later n1).le J.2
      | succ k => exact Posts.le J.1 ⟨e, he, p⟩
    · cases k with
      | zero => exact (hn e he).elim
      | succ k => exact ⟨e, he, p⟩
  | ite a b iha ihb =>
    intro c G s c' hq W I S h
    simp only [check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨c1, h1, c2, h2, h3⟩ := h
    have ha : ∀ y ∈ sets a, y ∈ ns := fun y hy => hq y (List.mem_append_left _ hy)
    have hb : ∀ y ∈ sets b, y ∈ ns := fun y hy => hq y (List.mem_append_right _ hy)
    have J := joins_ok (within_check W ha h1) (within_check W hb h2) h3
    have I1 : Inv G (pick s).2 := inv_picks I _
    simp only [exec]
    split
    · exact (iha ha W I1 S h1).imp fun _ => Posts.le J.1
    · exact (ihb hb W I1 S h2).imp fun _ => Posts.le J.2
  | ifNil y p a b iha ihb =>
    intro c G s c' hq W I S h
    simp only [check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨e, t⟩, h0, h⟩ := h
    simp only at h
    split at h
    case h_2 => cases h
    rename_i A
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨c1, h1, c2, h2, h3⟩ := h
    have ha : ∀ y ∈ sets a, y ∈ ns := fun y hy => hq y (List.mem_append_left _ hy)
    have hb : ∀ y ∈ sets b, y ∈ ns := fun y hy => hq y (List.mem_append_right _ hy)
    have W1 : Within ns (access c (1, y) p .r) := fun z hz => (adds_access z hz).elim (W z) (by simp)
    have W2 : Within ns (addNils (access c (1, y) p .r) (1, y) [p]) := fun z hz => (adds_nils z hz).elim (W1 z) (by simp)
    have J := joins_ok (within_check W2 ha h1) (within_check W1 hb h2) h3
    obtain ⟨g, u, k0, tu, _⟩ := S.place h0
    obtain ⟨u, rfl, tu⟩ := tu.opt_inv
    obtain ⟨s1, l, t, v, r1, n1, I1, hv⟩ := ask_ok I k0
    have S1 := S.access y p .r
    simp only [exec, r1, Res.bind]
    rw [← n1] at S1 ⊢
    rcases hv with ⟨rfl, I2⟩ | ⟨w, rfl⟩
    · exact (iha ha W2 I2 (S1.addNils y [p] (fun _ h => h)) h1).imp fun _ => Posts.le J.1
    · exact (ihb hb W1 I1 S1 h2).imp fun _ => Posts.le J.2
  | loop a iha =>
    intro c G s L hq W I S h
    simp only [check] at h
    obtain ⟨c', r, W', b, h1, rfl, h2⟩ := settle_ok (fun _ _ W h => within_check (q := a) W hq h) W h
    exact rounds_ok (fun I S => iha hq W' I S h1) h2 I (S.forget b)
  | base q =>
    intro c G s c' _ _ I S h
    simp only [check] at h
    split at h <;> try simp at h
    rename_i k
    obtain ⟨_, h, rfl⟩ := h
    exact (base_ok I S k h).simple
  | raw x k =>
    intro c G s c' _ _ I S h
    simp only [check, Option.map_eq_some_iff] at h
    obtain ⟨_, h, rfl⟩ := h
    exact (raw_ok I S h).simple
  | call x f ys =>
    intro c G s c' _ _ I S h
    simp only [check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨F, hF, ⟨c1, es⟩, h1, h2⟩ := h
    simp only at h2
    split at h2
    case isFalse => cases h2
    rename_i ht
    obtain ⟨⟨c2, es2⟩, hm, h2⟩ := Option.bind_eq_some_iff.1 h2
    simp only at h2 hm
    obtain ⟨_, h3, rfl⟩ := Option.map_eq_some_iff.1 h2
    obtain ⟨hx, rfl⟩ := fresh_inv h3
    refine Safe.simple ?_
    refine (enter_ok ys (i := 0) I (S.weak (fun _ _ => trivial) (Nat.le_refl _)) h1).bind ?_
    rintro s1 _ ⟨G1, I1, n1, S1, a1, _, a3, _⟩
    have E : Entered d σ G0 c1 es ys.length G1 s1 := ⟨I1, by simpa using S1, fun k => by simpa using (a1 k).1, a3,
      fun k => by simpa using (a1 k).2⟩
    refine (H hF E (typed_call E ht) hm hx).imp ?_
    rintro s' ⟨G', I', S', n2⟩
    exact ⟨G', I', S', Nat.le_trans n1 n2⟩
  | hide k x y =>
    intro c G s c' _ _ I S h
    simp only [check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨F, hF, ⟨c1, e⟩, h1, t, ht, h2⟩ := h
    simp only at h2 ht
    split at h2 <;> try simp at h2
    rename_i hc
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
    obtain ⟨_, h2, rfl⟩ := h2
    obtain ⟨G1, g, k1, R, S1, _⟩ := S.moveOut h1
    have R' : Rel d σ { e with ty := held F.how (.obj F.how.isNone k) } g :=
      ⟨hide_ok A ht hc.1 R.ty, R.nils, R.fine, R.img⟩
    obtain ⟨G', k2, S2⟩ := S1.fresh h2 R'
    have hs : Stores.check G (.move (d, x) (d, y)) = some G' := by
      simp only [Stores.check, k1, Option.bind_eq_bind, Option.bind_some, Prod.mk.injEq, true_and, hc.2, ite_false]; exact k2
    refine Safe.simple ?_
    have m : Safe (fun s => Inv G' s) (step s (.move (d, x) (d, y))) := Good.safe (step_sound I hs)
    cases r1 : step s (.move (d, x) (d, y)) with
    | trap => trivial
    | stuck => rw [r1] at m; exact m
    | ok s1 =>
    rw [r1] at m
    have n1 := step_next r1
    exact ⟨G', m, S2.weak (fun _ h => h) n1, n1⟩
  | callv o k x y ys =>
    intro c G s c' _ _ I S h
    simp only [check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨Z, hZ, ⟨c1, es⟩, h1, h2⟩ := h
    simp only at h2
    split at h2 <;> try simp at h2
    rename_i ht
    obtain ⟨_, h2, rfl⟩ := h2
    obtain ⟨hx, rfl⟩ := fresh_inv h2
    refine Safe.simple ?_
    refine (enter_ok (y :: ys) (i := 0) I (S.weak (fun _ _ => trivial) (Nat.le_refl _)) h1).bind ?_
    rintro s1 _ ⟨G1, I1, n1, S1, a1, _, a3, _⟩
    have E : Entered d σ G0 c1 es (y :: ys).length G1 s1 := ⟨I1, by simpa using S1, fun k => by simpa using (a1 k).1, a3,
      fun k => by simpa using (a1 k).2⟩
    obtain ⟨F, g, s2, l, t, hF, r2, m2, E2, hT, hr, hb, hn⟩ := code_ok A hZ E ht.1 ht.2
    simp only [r2, Res.bind]
    rw [← hr, ← hb]
    have := H hF E2 hT (mix_none hn.1) hx
    simp only [yields, hn.2, ite_true, List.append_nil] at this
    refine this.imp ?_
    rintro s' ⟨G', I', S', n2⟩
    exact ⟨G', I', S', Nat.le_trans n1 (m2 ▸ n2)⟩

theorem callFn_ok {P : Prog} (A : Agree P) (H : ∀ f F, P f = some F → F.core P = true) : ∀ n, CallOk P (callFn P n) := by
  intro n
  induction n with
  | zero => intro d σ G0 c1 es m G1 s1 F f x _ _ _ _ _ _ _; exact True.intro
  | succ n ih =>
    intro d σ G0 c1 es m G1 s1 F f x hF E ht c2 es2 hm hx
    simp only [callFn, hF]
    obtain ⟨G1, K, E, ht, Y⟩ := prep_ok E ht hm
    have hc := H f F hF
    obtain ⟨c2, h2⟩ : ∃ c2, check P F.names F.start F.body = some [some c2] := by
      unfold Fn.core at hc
      split at hc
      · rename_i c2 h; exact ⟨c2, h⟩
      · cases hc
    refine (exec_ok A ih (fun _ => List.mem_append_right _) within_start E.inv (start_ok E ht Y) h2).bind ?_
    rintro ⟨k, s2⟩ _ ⟨c', hk, G2, I2, S2, n2⟩
    cases k with
    | succ k => exact (at_nil (at_succ.1 hk)).elim
    | zero =>
      obtain rfl := hk.head
      refine (finish_ok E n2 hc h2 I2 S2 hx).imp ?_
      rintro s' ⟨G', L⟩
      exact ⟨G', L.inv, back_ok E Y L, L.next⟩

omit [Known]

/-! ## The theorem -/

@[instance_reducible] def Prog.known (P : Prog) : Known where
  closes o k t := P.closes o k t = true
  once := by
    intro k t h
    simp only [Prog.closes] at h
    split at h
    · simp only [Bool.and_eq_true, Bool.false_or, Bool.not_eq_true'] at h; exact h.1.2
    · cases h

def Accepted (P : Prog) : Prop := ∀ f F, P f = some F → F.ok P = true

/-- The rule for results that can write is not needed for this: see `proofs/README.md`. -/
theorem core_sound (P : Prog) (H : ∀ f F, P f = some F → F.core P = true) {f F} (hF : P f = some F)
    (hp : F.params = []) (n : Nat) (picks : List Bool) : run P n picks f ≠ .stuck := by
  letI := P.known
  have A : Agree P := Iff.rfl
  have S : Sim 1 (fun _ _ => []) .empty (fun _ => True) St.empty.next .empty .empty :=
    ⟨Nat.le_refl _, by simp, ⟨by simp, by simp, by simp⟩, fun _ => trivial, fun _ _ => trivial, fun _ _ _ h => by simp [Env.empty] at h,
      fun _ _ h => by simp [Env.empty] at h, fun _ _ _ => rfl⟩
  have h : check P [0] .empty (.call 0 f []) = some [some (set Env.empty (1, 0) (some { ty := F.ret, bound := inner F.ret (yields F .empty [] []) }))] := by
    simp [check, hF, args, mix, hp, fresh, Env.empty]
  have := (exec_ok A (callFn_ok A H n) (n := n) (by simp [sets]) (by intro y h; simp [Env.empty] at h) (inv_picks inv_empty picks) S h).bind (Q' := fun _ => True) (f := fun r => .ok r.2) fun _ _ _ => trivial
  intro hs
  rw [run] at hs
  rw [hs] at this; exact this

/-- **If every function is accepted by itself, a function that takes no arguments never gets stuck**, with
structs, optionals, stores through views, branches and loops, early exits from them, and closures:
whichever ways it takes, however often it goes round, and however deep its calls go. -/
theorem sound (P : Prog) (H : Accepted P) {f F} (hF : P f = some F) (hp : F.params = []) (n : Nat)
    (picks : List Bool) : run P n picks f ≠ .stuck :=
  core_sound P (fun f F h => by have := H f F h; simp only [Fn.ok, Bool.and_eq_true] at this; exact this.2) hF hp n picks

#print axioms sound

end Vestra.Stores.Joined
