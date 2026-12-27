import Vestra.StoresKept
/-
The proof for `Vestra/Joined.lean`, first part. A function is checked alone, with its own
variables. When it runs, one environment `G` describes every frame at once, and satisfies the
invariant of step 3. Here: what the function's checker accepts, the checker of step 3 accepts
in `G` (`step_sim`), with bounds that name no more than the function's checker thinks.
-/
namespace Vestra.Stores.Joined
open Vestra (Mode conflict conflict_comm conflict_w)
open Fine (own_pt)

/-! ## Hidden types -/

/-- Which types are the captures of a closure of signature `k`. The program says it (`Prog.closes`). -/
class Known where
  closes : Bool → Nat → Ty → Prop
  once : ∀ {k t}, closes false k t → t.linear = false

/-- `u` is the real type of what a function's checker calls `t`: the same, but for the captures of
closures, which `t` does not tell. What is captured may be a closure in turn. A real type hides
nothing. -/
inductive Conc [Known] : Ty → Ty → Prop
  | int : Conc .int .int
  | lin : Conc .lin .lin
  | code {g} : Conc (.code g) (.code g)
  | view {m t u} : Conc t u → Conc (.view m t) (.view m u)
  | pair {a b a' b'} : Conc a a' → Conc b b' → Conc (.pair a b) (.pair a' b')
  | opt {t u} : Conc t u → Conc (.opt t) (.opt u)
  | hidden {o k t u} : Known.closes o k t → Conc t u → Conc (.obj o k) u

set_option linter.unusedSectionVars false
variable [Known]

theorem Conc.refl : ∀ t, plain t = true → Conc t t
  | .int, _ => .int
  | .lin, _ => .lin
  | .code _, _ => .code
  | .view _ t, h => .view (.refl t h)
  | .opt t, h => .opt (.refl t h)
  | .pair a b, h => by simp only [Joined.plain, Bool.and_eq_true] at h; exact .pair (.refl a h.1) (.refl b h.2)

theorem Conc.plain {t u} (h : Conc t u) : plain t = true → u = t := by
  induction h with
  | int | lin | code => intro _; rfl
  | view _ ih | opt _ ih => intro h; rw [ih h]
  | pair _ _ iha ihb => intro h; simp only [Joined.plain, Bool.and_eq_true] at h; rw [iha h.1, ihb h.2]
  | hidden => intro h; cases h

theorem Conc.views {t u} (h : Conc t u) : u.views = true → t.views = true := by
  induction h with
  | int | lin | code | view => exact id
  | opt _ ih => exact ih
  | pair _ _ iha ihb => simp only [Ty.views, Bool.or_eq_true]; exact Or.imp iha ihb
  | hidden => intro _; rfl

theorem Conc.linear {t u} (h : Conc t u) : u.linear = true → t.linear = true := by
  induction h with
  | int | lin | code | view => exact id
  | opt _ ih => exact ih
  | pair _ _ iha ihb => simp only [Ty.linear, Bool.or_eq_true]; exact Or.imp iha ihb
  | @hidden o k t u h _ ih =>
    intro hu
    cases o with
    | true => rfl
    | false => have := ih hu; rw [Known.once h] at this; cases this

theorem Conc.copyable {t u} (h : Conc t u) : t.copyable = true → u.copyable = true := by
  induction h with
  | int | lin | code | view => exact id
  | opt _ ih => exact ih
  | pair _ _ iha ihb => simp only [Ty.copyable, Bool.and_eq_true]; exact fun h => ⟨iha h.1, ihb h.2⟩
  | hidden => intro h; cases h

theorem Conc.still {t u} (h : Conc t u) (hs : t.still = true) : u.still = true := by
  simp only [Ty.still, Bool.and_eq_true] at hs ⊢
  refine ⟨h.copyable hs.1, ?_⟩
  have hc := hs.2
  clear hs
  induction h with
  | int | lin | code => rfl
  | view _ ih => simp only [Ty.calm, Bool.and_eq_true] at hc ⊢; exact ⟨hc.1, ih hc.2⟩
  | opt _ ih => exact ih hc
  | pair _ _ iha ihb => simp only [Ty.calm, Bool.and_eq_true] at hc ⊢; exact ⟨iha hc.1, ihb hc.2⟩
  | hidden => cases hc

theorem Conc.spans {t u} (h : Conc t u) : u.spans = true → t.spans = true := by
  induction h with
  | int | lin | code | view => exact id
  | opt _ ih => exact ih
  | pair _ _ iha ihb => simp only [Ty.spans, Bool.or_eq_true]; exact Or.imp iha ihb
  | hidden => intro _; rfl

theorem Conc.pair_inv {a b u} (h : Conc (.pair a b) u) : ∃ a' b', u = .pair a' b' ∧ Conc a a' ∧ Conc b b' := by
  cases h with | pair h1 h2 => exact ⟨_, _, rfl, h1, h2⟩
theorem Conc.opt_inv {t u} (h : Conc (.opt t) u) : ∃ t', u = .opt t' ∧ Conc t t' := by
  cases h with | opt h => exact ⟨_, rfl, h⟩
theorem Conc.view_inv {m t u} (h : Conc (.view m t) u) : ∃ t', u = .view m t' ∧ Conc t t' := by
  cases h with | view h => exact ⟨_, rfl, h⟩

/-- A place that the checker can name is there, and is reached the same way. -/
theorem Conc.at_ {t u} (h : Conc t u) : ∀ {p v m}, t.at_ p = some (v, m) →
    ∃ w, u.at_ p = some (w, m) ∧ Conc v w ∧ u.throughSpan p = t.throughSpan p := by
  have nil : ∀ {t u : Ty} {v m}, Conc t u → t.at_ [] = some (v, m) → ∃ w, u.at_ [] = some (w, m) ∧ Conc v w ∧ u.throughSpan [] = t.throughSpan [] := by
    intro t u v m h h'
    have e : ∀ t : Ty, t.at_ [] = some (t, .w) := by intro t; cases t <;> rfl
    have f : ∀ t : Ty, t.throughSpan [] = false := by intro t; cases t <;> rfl
    rw [e] at h'; simp only [Option.some.injEq, Prod.mk.injEq] at h'; obtain ⟨rfl, rfl⟩ := h'
    exact ⟨u, e u, h, by rw [f, f]⟩
  induction h with
  | int | lin | code => intro p v m h; exact ⟨v, h, by
      cases p with
      | nil => simp [Ty.at_] at h; rw [← h.1]; constructor
      | cons a p => cases a <;> simp [Ty.at_] at h, rfl⟩
  | view h ih =>
    intro p v m h'
    cases p with
    | nil => exact nil (.view h) h'
    | cons a p =>
      cases a <;> simp only [Ty.at_] at h' ⊢ <;> try cases h'
      all_goals
        simp only [Option.map_eq_some_iff] at h' ⊢
        obtain ⟨⟨v', m'⟩, h1, h2⟩ := h'
        obtain ⟨w, a, b, _⟩ := ih h1
        simp only [Prod.mk.injEq] at h2; obtain ⟨rfl, rfl⟩ := h2
        exact ⟨w, ⟨_, a, rfl⟩, b, rfl⟩
  | opt h _ =>
    intro p v m h'
    cases p with
    | nil => exact nil (.opt h) h'
    | cons a p => cases a <;> simp [Ty.at_] at h'
  | pair h1 h2 iha ihb =>
    intro p v m h'
    cases p with
    | nil => exact nil (.pair h1 h2) h'
    | cons a p =>
      cases a <;> simp only [Ty.at_] at h' ⊢ <;> try cases h'
      · exact iha h'
      · exact ihb h'
  | hidden h1 h2 _ =>
    intro p v m h'
    cases p with
    | nil => exact nil (.hidden h1 h2) h'
    | cons a p => cases a <;> simp [Ty.at_] at h'

/-! ## What is known of a run -/

/-- What each source `(0, i)` stands for: by parameter, and by which part of what it came with. -/
abbrev Came := Nat → Path → List (Src × Mode)

/-- `s` is allowed for by the bound `b` of a function whose frame is `d`: it is storage from raw
code, a variable that `b` names, or one of the sources that a parameter in `b` came with. What
is held for reading may be allowed for more. -/
def Img (d : Nat) (σ : Came) (b : List (Src × Mode)) (s : Src × Mode) : Prop :=
  s.1.1.1 = 0 ∨ (∃ y m, s.1.1 = (d, y) ∧ (((1, y), s.1.2), m) ∈ b ∧ (s.2 = .w → m = .w)) ∨
    ∃ a ∈ b, a.1.1.1 = 0 ∧ ∃ m, (s.1, m) ∈ σ a.1.1.2 a.1.2 ∧ (s.2 = .w → m = .w ∧ a.2 = .w)

structure Rel (d : Nat) (σ : Came) (e g : Ent) : Prop where
  ty : Conc e.ty g.ty
  nils : ∀ n ∈ e.nils, n ∈ g.nils
  fine : e.spoiled = false → g.spoiled = false
  img : ∀ s ∈ g.bound, Img d σ e.bound s

def RelO (d : Nat) (σ : Came) : Option Ent → Option Ent → Prop
  | some e, some g => Rel d σ e g
  | none, none => True
  | _, _ => False

/-- What a call may do to a variable of a caller: it gains storage from raw code as a source. -/
def Grown (z : Var) : Option Ent → Option Ent → Prop
  | some e, some g => g.ty = e.ty ∧ (∀ n ∈ e.nils, n ∈ g.nils) ∧ (e.spoiled = false ↔ g.spoiled = false) ∧
      ∀ s ∈ g.bound, s ∈ e.bound ∨ s.1.1.1 = 0
  | none, none => True
  | none, some _ => z.1 = 0
  | some _, none => False

/-- What is known of the slots that a parameter leads to, when the function starts: each holds what `inside` says,
for reading, and no slot is a source of that. -/
structure Slots (σ : Came) (G0 : Env) : Prop where
  read : ∀ i, ∀ b ∈ σ i [.star], b.2 = .r
  hold : ∀ i, ∀ s ∈ σ i [.fst], s.2 = .w → ∀ f, G0 s.1.1 = some f → f.ty.views = true →
    ∀ b ∈ σ i [.star], b ∈ f.bound ∧ b.1.1 ≠ s.1.1
  all : ∀ i, ∀ s ∈ σ i [.fst], s.2 = .w → ∀ f, G0 s.1.1 = some f → f.ty.spans = true →
    f.spoiled = false ∧ ∀ b ∈ f.bound, down b ∈ σ i [.star]

/-- `c` is what the function in frame `d` knows, and `G` describes every frame. `G0` is `G` as it
was when the function started, `N` bounds the storage handed out, and nothing in `T` exists. -/
structure Sim (d : Nat) (σ : Came) (G0 : Env) (T : Var → Prop) (N : Nat) (c G : Env) : Prop where
  pos : 1 ≤ d
  below : ∀ i p, ∀ s ∈ σ i p, s.1.1.1 < d
  slots : Slots σ G0
  loc : ∀ y, RelO d σ (c (1, y)) (G (d, y))
  out : ∀ z : Var, z.1 < d → Grown z (G0 z) (G z)
  low : ∀ (z : Var) g, z.1 < d → G z = some g → g.spoiled = false → ∀ s ∈ g.bound, s.1.1.1 < d
  ghost : ∀ n g, G (0, n) = some g → g.ty = .int ∧ n < N ∧ g.bound = []
  up : ∀ z : Var, z.1 > d → T z → G z = none

variable {d : Nat} {σ : Came} {G0 c G : Env} {T : Var → Prop} {N : Nat}

theorem Img.mono {b b' s} (h : ∀ a ∈ b, a ∈ b') : Img d σ b s → Img d σ b' s
  | .inl a => .inl a
  | .inr (.inl ⟨y, m, a, b, k⟩) => .inr (.inl ⟨y, m, a, h _ b, k⟩)
  | .inr (.inr ⟨a, b, e⟩) => .inr (.inr ⟨a, h _ b, e⟩)

theorem RelO.left {e g} (h : RelO d σ (some e) g) : ∃ g', g = some g' ∧ Rel d σ e g' := by
  cases g with
  | none => exact h.elim
  | some g => exact ⟨g, rfl, h⟩
theorem RelO.right {e g} (h : RelO d σ e (some g)) : ∃ e', e = some e' ∧ Rel d σ e' g := by
  cases e with
  | none => exact h.elim
  | some e => exact ⟨e, rfl, h⟩
theorem RelO.none_ {g} (h : RelO d σ none g) : g = none := by
  cases g with
  | none => rfl
  | some => exact h.elim

/-- A source in the function's own frame is one its checker knows. -/
theorem Sim.own (S : Sim d σ G0 T N c G) {b s y} (h : Img d σ b s) (hy : s.1.1 = (d, y)) :
    ∃ m, (((1, y), s.1.2), m) ∈ b ∧ (s.2 = .w → m = .w) := by
  have := S.pos
  rcases h with h | ⟨z, m, h1, h2, h3⟩ | ⟨a, _, _, m, h3, _⟩
  · rw [hy] at h; simp at h; omega
  · rw [hy] at h1; simp at h1; subst h1; exact ⟨m, h2, h3⟩
  · have := S.below _ _ _ h3; simp only [hy] at this; exact absurd this (Nat.lt_irrefl _)

theorem Sim.hit (S : Sim d σ G0 T N c G) {e g y p k} (R : Rel d σ e g) (h : hit e (1, y) p k = false) :
    hit g (d, y) p k = false := by
  simp only [Stores.hit, List.any_eq_false] at h ⊢
  intro s hs hh
  simp only [Bool.and_eq_true, beq_iff_eq] at hh
  obtain ⟨m, h1, h2⟩ := S.own (R.img s hs) hh.1.1
  have := h _ h1
  have hm : conflict k m = true := by
    have := hh.2
    cases k <;> cases hs : s.2 <;> cases m <;> simp_all [conflict]
  simp [hh.1.2, hm] at this

theorem not_hit_low {g : Ent} {x p k} (h : ∀ s ∈ g.bound, s.1.1 ≠ x) : hit g x p k = false := by
  simp only [Stores.hit, List.any_eq_false]
  intro s hs hh
  simp only [Bool.and_eq_true, beq_iff_eq] at hh
  exact h s hs hh.1.1

theorem Sim.access (S : Sim d σ G0 T N c G) (y p k) :
    Sim d σ G0 T N (access c (1, y) p k) (access G (d, y) p k) := by
  refine ⟨S.pos, S.below, S.slots, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    have h := S.loc z
    simp only [Stores.access]
    cases hc : c (1, z) with
    | none => rw [hc] at h; rw [h.none_]; trivial
    | some e =>
      rw [hc] at h
      obtain ⟨g, hg, R⟩ := h.left
      rw [hg]
      refine ⟨R.ty, ?_, ?_, R.img⟩
      · intro n hn
        by_cases hz : z = y ∧ k = .w
        · obtain ⟨rfl, rfl⟩ := hz
          simp only [and_self, ite_true, List.mem_filter] at hn ⊢
          exact ⟨R.nils n hn.1, hn.2⟩
        · simp only [Prod.mk.injEq, true_and, hz, ite_false] at hn ⊢
          exact R.nils n hn
      · intro h
        simp only [Bool.or_eq_false_iff] at h ⊢
        exact ⟨R.fine h.1, S.hit R h.2⟩
  · intro z hz
    have h := S.out z hz
    have ne : z ≠ (d, y) := by intro h; rw [h] at hz; simp at hz
    simp only [Stores.access]
    cases hg : G z with
    | none => rw [hg] at h; exact h
    | some g =>
      rw [hg] at h
      cases h0 : G0 z with
      | none => rw [h0] at h; exact h
      | some e =>
        rw [h0] at h
        obtain ⟨a, b, f, i⟩ := h
        refine ⟨a, by simpa [ne] using b, ?_, i⟩
        simp only [Bool.or_eq_false_iff]
        refine ⟨fun he => ⟨f.1 he, not_hit_low fun s hs h => ?_⟩, fun h => f.2 h.1⟩
        have := S.low z g hz hg (f.1 he) s hs
        rw [h] at this; simp at this
  · intro z g hz hg hs s hsb
    obtain ⟨g', a, _, b, e, _⟩ := access_inv hg
    rw [b] at hsb
    exact S.low z g' hz a (e hs).1 s hsb
  · intro n g hg
    obtain ⟨g', a, b, b', _⟩ := access_inv hg
    rw [b, b']; exact S.ghost n g' a
  · intro z hz ht
    simp [Stores.access, S.up z hz ht]

theorem Sim.set (S : Sim d σ G0 T N c G) {a b} (x) (h : RelO d σ a b) :
    Sim d σ G0 T N (set c (1, x) a) (set G (d, x) b) := by
  have p := S.pos
  refine ⟨S.pos, S.below, S.slots, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    by_cases hz : z = x
    · subst hz; simpa using h
    · rw [set_ne _ _ (by simpa using hz), set_ne _ _ (by simpa using hz)]; exact S.loc z
  · intro z hz
    rw [set_ne _ _ (by intro h; rw [h] at hz; simp at hz)]; exact S.out z hz
  · intro z g hz hg
    rw [set_ne _ _ (by intro h; rw [h] at hz; simp at hz)] at hg; exact S.low z g hz hg
  · intro n g hg
    rw [set_ne _ _ (by simp; omega)] at hg; exact S.ghost n g hg
  · intro z hz ht
    rw [set_ne _ _ (by intro h; rw [h] at hz; simp at hz)]; exact S.up z hz ht

theorem Sim.place (S : Sim d σ G0 T N c G) {y p k e t} (h : place c (1, y) p k = some (e, t)) :
    ∃ g u, place G (d, y) p k = some (g, u) ∧ Conc t u ∧ g.ty.throughSpan p = e.ty.throughSpan p ∧ Rel d σ e g ∧ c (1, y) = some e ∧ G (d, y) = some g := by
  simp only [Stores.place] at h
  split at h <;> try simp at h
  rename_i e' he
  split at h <;> try simp at h
  rename_i t' m ht
  obtain ⟨⟨hs, hk⟩, rfl, rfl⟩ := h
  have hl := S.loc y; rw [he] at hl
  obtain ⟨g, hg, R⟩ := hl.left
  obtain ⟨u, a, b, f⟩ := R.ty.at_ ht
  exact ⟨g, u, by simp [Stores.place, hg, a, R.fine hs]; exact hk, b, f, R, he, hg⟩

theorem inner_mem {t : Ty} {b : List (Src × Mode)} {s} (h : s ∈ inner t b) : t.views = true ∧ s ∈ b := by
  simp only [inner] at h; split at h <;> simp_all

theorem Rel.inner {e g : Ent} (R : Rel d σ e g) {t u : Ty} (h : Conc t u) : ∀ s ∈ inner u g.bound, Img d σ (inner t e.bound) s := by
  intro s hs
  obtain ⟨a, b⟩ := inner_mem hs
  simp only [Stores.inner, h.views a, ite_true]; exact R.img s b

theorem Sim.moveOut (S : Sim d σ G0 T N c G) {y c' e} (h : moveOut c (1, y) = some (c', e)) :
    ∃ G' g, moveOut G (d, y) = some (G', g) ∧ Rel d σ e g ∧ Sim d σ G0 T N c' G' ∧ e.spoiled = false := by
  obtain ⟨e0, h0, hs, rfl, rfl⟩ := moveOut_inv h
  have hl := S.loc y; rw [h0] at hl
  obtain ⟨g, hg, R⟩ := hl.left
  refine ⟨_, _, by simp only [Stores.moveOut, hg, R.fine hs]; rfl, ?_, (S.access y [] .w).set y (by trivial), hs⟩
  exact ⟨R.ty, R.nils, fun _ => rfl, R.inner R.ty⟩

theorem Sim.fresh (S : Sim d σ G0 T N c G) {x e g c'} (h : fresh c (1, x) e = some c') (R : Rel d σ e g) :
    ∃ G', fresh G (d, x) g = some G' ∧ Sim d σ G0 T N c' G' := by
  simp only [Stores.fresh] at h
  split at h <;> simp at h
  rename_i hx
  subst h
  have hl := S.loc x
  have hx' : c (1, x) = none := by simpa using hx
  rw [hx'] at hl
  exact ⟨_, by simp only [Stores.fresh, hl.none_]; rfl, S.set x (a := some e) (b := some g) R⟩

theorem consumed_mono {ns ms : List Path} (h : ∀ n ∈ ns, n ∈ ms) : ∀ {t : Ty} {p},
    consumed ns p t = true → consumed ms p t = true := by
  intro t
  induction t with
  | int | lin | view | code | obj => intro p h; exact h
  | opt t => intro p; simp only [consumed, Bool.or_eq_true, List.contains_iff_mem]; exact Or.imp id (h p)
  | pair a b iha ihb =>
    intro p; simp only [consumed, Bool.and_eq_true]; exact fun k => ⟨iha k.1, ihb k.2⟩

theorem consumed_plain {ns : List Path} : ∀ {t : Ty} {p}, t.linear = false → consumed ns p t = true := by
  intro t
  induction t with
  | int | view | code => intros; rfl
  | lin => intro p h; cases h
  | obj o k => intro p h; simp only [Ty.linear] at h; subst h; rfl
  | opt t => intro p h; simp only [Ty.linear] at h; simp [consumed, h]
  | pair a b iha ihb => intro p h; simp only [Ty.linear, Bool.or_eq_false_iff] at h; simp [consumed, iha h.1, ihb h.2]

/-- What the checker may let go, may be let go. -/
theorem Conc.consumed {t u} (h : Conc t u) : ∀ {ns ms : List Path} {p}, (∀ n ∈ ns, n ∈ ms) →
    consumed ns p t = true → consumed ms p u = true := by
  induction h with
  | int | lin | code | view => intro ns ms p _ h; exact h
  | @opt t u h _ =>
    intro ns ms p hn
    simp only [Stores.consumed, Bool.or_eq_true, List.contains_iff_mem, Bool.not_eq_true']
    refine Or.imp (fun ht => ?_) (hn p)
    cases hu : u.linear with
    | false => rfl
    | true => rw [h.linear hu] at ht; cases ht
  | pair _ _ iha ihb =>
    intro ns ms p hn; simp only [Stores.consumed, Bool.and_eq_true]; exact fun k => ⟨iha hn k.1, ihb hn k.2⟩
  | @hidden o k t u h1 h2 _ =>
    intro ns ms p _ h
    cases o with
    | true => cases h
    | false =>
      refine consumed_plain ?_
      cases hu : u.linear with
      | false => rfl
      | true => have := h2.linear hu; rw [Known.once h1] at this; cases this

theorem Sim.addNils (S : Sim d σ G0 T N c G) (y ns) {ms : List Path} (h : ∀ n ∈ ns, n ∈ ms) :
    Sim d σ G0 T N (Stores.addNils c (1, y) ns) (Stores.addNils G (d, y) ms) := by
  have same : ∀ z : Var, z ≠ (d, y) → Stores.addNils G (d, y) ms z = G z := by
    intro z hz; simp only [Stores.addNils, hz, ite_false]; cases G z <;> rfl
  have p := S.pos
  refine ⟨S.pos, S.below, S.slots, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    have hl := S.loc z
    simp only [Stores.addNils]
    cases hc : c (1, z) with
    | none => rw [hc] at hl; rw [hl.none_]; trivial
    | some e =>
      rw [hc] at hl
      obtain ⟨g, hg, R⟩ := hl.left
      rw [hg]
      by_cases hz : z = y
      · subst hz
        simp only [Option.map_some, ite_true]
        refine ⟨R.ty, ?_, R.fine, R.img⟩
        intro n hn
        simp only [List.mem_append] at hn ⊢
        exact hn.imp (R.nils n) (h n)
      · simp only [Option.map_some, Prod.mk.injEq, true_and, hz, ite_false]; exact R
  · intro z hz; rw [same z (by intro h; rw [h] at hz; simp at hz)]; exact S.out z hz
  · intro z g hz; rw [same z (by intro h; rw [h] at hz; simp at hz)]; exact S.low z g hz
  · intro n g; rw [same (0, n) (by simp; omega)]; exact S.ghost n g
  · intro z hz; rw [same z (by intro h; rw [h] at hz; simp at hz)]; exact S.up z hz

/-- What may be stored behind `e`, if it has the bound `b`. -/
def May (b : List (Src × Mode)) (e : Ent) : Prop := b = [] ∨ (∀ a ∈ e.bound, a.1.1.1 ≠ 0) ∨ returns b e = true

theorem Sim.noghost (S : Sim d σ G0 T N c G) {z : Var} (hz : z.1 = 0) : (G z).any (·.ty.views) = false := by
  cases hg : G z with
  | none => rfl
  | some g => simp [(S.ghost z.2 g (by rw [← hg, ← hz])).1, Ty.views]

/-- A caller's variable that a store may arrive at holds already what is stored, unless that is from raw code. -/
theorem Sim.far (S : Sim d σ G0 T N c G) {e g : Ent} {y : Nat} {p : Path} {b bg : List (Src × Mode)} (R : Rel d σ e g) (hb : ∀ s ∈ bg, Img d σ b s)
    (keep : p.contains .star = true → May b e) {z : Var} (hz : z.1 < d) (h1 : isDestW g (d, y) p z = true)
    (h2 : (G z).any (·.ty.views) = true) {s : Src × Mode} (hs : s ∈ bg) :
    s.1.1.1 = 0 ∨ ∃ f, G0 z = some f ∧ s ∈ f.bound ∧ s.1.1 ≠ z := by
  have pp := S.pos
  simp only [isDestW, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, List.any_eq_true] at h1
  rcases h1 with h1 | ⟨h1, a, h3, h4, hw⟩
  · rw [h1] at hz; simp at hz
  rcases R.img a h3 with h | ⟨w, _, h, _⟩ | ⟨a', h5, h6, m, h7, h8⟩
  · rw [S.noghost (z := z) (by rw [← h4]; exact h)] at h2; cases h2
  · rw [← h4, h] at hz; simp at hz
  obtain ⟨rfl, hw'⟩ := h8 hw
  rcases keep h1 with k | k | k
  · rw [k] at hb
    rcases hb s hs with h | ⟨_, _, _, h, _⟩ | ⟨_, h, _⟩
    · exact .inl h
    · cases h
    · cases h
  · exact absurd h6 (k a' h5)
  · simp only [returns, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne] at k
    obtain ⟨k1, k2⟩ := k
    rcases hb s hs with h | ⟨w, _, _, h, _⟩ | ⟨b', h, _, m, h9, h10⟩
    · exact .inl h
    · have := k1 _ h; simp [inside] at this
    · right
      rcases k2 a' h5 with (k | k) | ⟨k, h'⟩
      · rw [hw'] at k; cases k
      · exact absurd h6 k
      · have e1 := k1 b' h
        have e2 : a' = Joined.slots a'.1.1.2 := by simpa [isSlots] using k
        have e3 := h' b' h
        have p1 : b'.1.2 = [.star] := by rw [e1]; rfl
        have p2 : a'.1.2 = [.fst] := by rw [e2]; rfl
        have p3 : b'.2 = .r := by rw [e1]; rfl
        rw [p1, e3] at h9
        rw [p2] at h7
        have hs2 : s.2 = .r := by
          cases hs : s.2 with
          | r => rfl
          | w => have := (h10 hs).2; rw [p3] at this; cases this
        have hm : m = .r := S.slots.read _ _ h9
        have hsm : s ∈ σ a'.1.1.2 [.star] := by
          have : s = (s.1, m) := Prod.ext rfl (hs2.trans hm.symm)
          rw [this]; exact h9
        have ho := S.out z hz
        cases hg : G z with
        | none => rw [hg] at h2; cases h2
        | some g1 =>
          rw [hg] at h2 ho
          cases h0 : G0 z with
          | none =>
            rw [h0] at ho
            have := S.noghost (z := z) ho
            rw [hg, h2] at this; cases this
          | some f =>
            rw [h0] at ho
            have := S.slots.hold _ _ h7 rfl f (by rw [← h0, ← h4]) (by rw [← ho.1]; simpa using h2) s hsm
            exact ⟨f, rfl, this.1, by rw [← h4]; exact this.2⟩

/-- A store through a place. -/
theorem Sim.spread (S : Sim d σ G0 T N c G) {e g y p b bg c'} (R : Rel d σ e g)
    (hb : ∀ s ∈ bg, Img d σ b s) (keep : p.contains .star = true → May b e)
    (h : spread c e (1, y) p b = some c') : Sim d σ G0 T N c' (spreadW G g (d, y) p bg) ∧
      ∀ a ∈ bg, ∀ f, G a.1.1 = some f → f.ty.views = true → isDestW g (d, y) p a.1.1 = false := by
  have pp := S.pos
  simp only [Stores.spread] at h
  split at h <;> simp at h
  rename_i hn
  simp only [Bool.not_eq_true, List.any_eq_false] at hn
  subst h
  -- where the value goes, by both accounts
  have dest : ∀ z, isDestW g (d, y) p (d, z) = true → isDest e (1, y) p (1, z) = true := by
    intro z hz
    simp only [isDestW, isDest, Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq, true_and, Bool.and_eq_true, List.any_eq_true] at hz ⊢
    refine hz.imp id fun ⟨h1, s, h2, h3, _⟩ => ?_
    obtain ⟨m, h4, _⟩ := S.own (R.img s h2) h3
    exact ⟨h1, _, h4, rfl⟩
  have views : ∀ z, (G (d, z)).any (·.ty.views) = true → (c (1, z)).any (·.ty.views) = true := by
    intro z
    have hl := S.loc z
    cases hc : c (1, z) with
    | none => rw [hc] at hl; rw [hl.none_]; exact id
    | some e => rw [hc] at hl; obtain ⟨g, hg, R⟩ := hl.left; rw [hg]; simpa using R.ty.views
  refine ⟨⟨S.pos, S.below, S.slots, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro z
    have hl := S.loc z
    have hv := views z
    simp only [spreadW]
    cases hc : c (1, z) with
    | none => rw [hc] at hl; rw [hl.none_]; trivial
    | some e1 =>
      rw [hc] at hl
      obtain ⟨g1, hg, R1⟩ := hl.left
      rw [hg, hc] at hv
      simp only [hg, Option.map_some, Option.any_some]
      by_cases h1 : (isDestW g (d, y) p (d, z) && g1.ty.views) = true
      · have h1' := h1
        simp only [Bool.and_eq_true] at h1'
        have h2 : isDest e (1, y) p (1, z) = true ∧ e1.ty.views = true := ⟨dest z h1'.1, by simpa using hv (by simpa using h1'.2)⟩
        simp only [h1, h2.1, h2.2, and_self, ite_true]
        refine ⟨R1.ty, R1.nils, R1.fine, fun s hs => ?_⟩
        rcases List.mem_append.1 hs with hs | hs
        · exact (R1.img s hs).mono fun a h => List.mem_append_left _ h
        · exact (hb s hs).mono fun a h => List.mem_append_right _ h
      · simp only [h1, Bool.false_eq_true, ite_false]
        split
        · exact ⟨R1.ty, R1.nils, R1.fine, fun s hs => (R1.img s hs).mono fun a h => List.mem_append_left _ h⟩
        · exact R1
  · intro z hz
    have h := S.out z hz
    simp only [spreadW]
    cases hg : G z with
    | none => rw [hg] at h; exact h
    | some g1 =>
      rw [hg] at h
      simp only [Option.map_some]
      split
      · rename_i h1
        simp only [Bool.and_eq_true] at h1
        cases h0 : G0 z with
        | none => rw [h0] at h; exact h
        | some e1 =>
          rw [h0] at h
          obtain ⟨a, n, f, i⟩ := h
          refine ⟨a, n, f, fun s hs => ?_⟩
          rcases List.mem_append.1 hs with hs | hs
          · exact i s hs
          · rcases S.far R hb keep hz h1.1 (by simp [hg, h1.2]) hs with h | ⟨f, h, h', _⟩
            · exact .inr h
            · rw [h0] at h; cases h; exact .inl h'
      · exact h
  · intro z g1 hz h hs s hsb
    simp only [spreadW, Option.map_eq_some_iff] at h
    obtain ⟨g2, hg, h⟩ := h
    split at h
    · rename_i h1
      simp only [Bool.and_eq_true] at h1
      subst h
      rcases List.mem_append.1 hsb with k | k
      · exact S.low z g2 hz hg hs s k
      · rcases hb s k with h | ⟨w, _, h, hw, _⟩ | ⟨_, _, _, m, h, _⟩
        · omega
        · rcases S.far R hb keep hz h1.1 (by simp [hg, h1.2]) k with h' | ⟨f, h0, h', _⟩
          · omega
          · -- what the caller's variable held came from below
            have ho := S.out z hz
            rw [h0, hg] at ho
            exfalso
            rcases keep (by
              have := h1.1
              simp only [isDestW, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at this
              exact (this.resolve_left (by intro h; rw [h] at hz; simp at hz)).1) with k' | k' | k'
            · rw [k'] at hw; cases hw
            · have := h1.1
              simp only [isDestW, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, List.any_eq_true] at this
              rcases this with this | ⟨_, a, a1, a2, _⟩
              · rw [this] at hz; simp at hz
              · rcases R.img a a1 with a3 | ⟨_, _, a3, _⟩ | ⟨a', a3, a4, _⟩
                · have := S.noghost (z := z) (by rw [← a2]; exact a3)
                  rw [hg] at this; simp [h1.2] at this
                · rw [← a2, a3] at hz; simp at hz
                · exact k' a' a3 a4
            · simp only [returns, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at k'
              have := k'.1 _ hw
              simp [inside] at this
        · have := S.below _ _ _ h; exact this
    · subst h; exact S.low z g2 hz hg hs s hsb
  · intro n g1 h
    simp only [spreadW, Option.map_eq_some_iff] at h
    obtain ⟨g2, hg, h⟩ := h
    have := S.ghost n g2 hg
    split at h
    · rename_i h1
      simp only [Bool.and_eq_true, this.1, Ty.views, Bool.false_eq_true, and_false] at h1
    · subst h; exact this
  · intro z hz ht
    simp [spreadW, S.up z hz ht]
  · intro a ha f hf hv
    cases h1 : isDestW g (d, y) p a.1.1 with
    | false => rfl
    | true =>
      exfalso
      rcases hb a ha with h | ⟨w, m, h, h3, _⟩ | ⟨a', _, _, m, h5, _⟩
      · have := S.noghost h
        rw [hf] at this; simp [hv] at this
      · have := hn _ h3
        rw [h] at h1 hf
        have hw := views w (by simp [hf, hv])
        simp [dest w h1, hw] at this
      · rcases S.far R hb keep (S.below _ _ _ h5) h1 (by simp [hf, hv]) ha with h | ⟨_, _, _, h⟩
        · have := S.noghost h
          rw [hf] at this; simp [hv] at this
        · exact h rfl

/-! ## Every statement but calls and raw code -/

theorem keep_of {y z : Nat} {p : Path} {c1 e f} (h : moveOut c (1, z) = some (c1, f)) (hy : c1 (1, y) = some e)
    (k : (!p.contains .star || match c (1, y), c (1, z) with
      | some e, some f => (inner f.ty f.bound).isEmpty || e.bound.all (·.1.1.1 != 0) || returns (inner f.ty f.bound) e
      | _, _ => true) = true) (hp : p.contains .star = true) : May f.bound e := by
  obtain ⟨f0, h0, _, rfl, rfl⟩ := moveOut_inv h
  have hne : ((1, y) : Var) ≠ (1, z) := by intro h; rw [h] at hy; simp at hy
  rw [set_ne _ _ hne] at hy
  obtain ⟨e0, h1, _, hb, _⟩ := access_inv hy
  simp only [hp, h1, h0, Bool.not_true, Bool.false_or, Bool.or_eq_true, List.isEmpty_iff, List.all_eq_true, bne_iff_ne] at k
  simp only [May, returns, hb] at k ⊢
  exact or_assoc.1 k

theorem keep_plain {z : Nat} {c1 f} {q : Bool} (h : moveOut c (1, z) = some (c1, f)) (k : ((c (1, z)).all (plain ·.ty) && q) = true) :
    plain f.ty = true ∧ q = true := by
  obtain ⟨f0, h0, _, rfl, rfl⟩ := moveOut_inv h
  simpa [h0] using k

theorem Rel.new {t u : Ty} {b bg ns ms} (hn : ∀ n ∈ ns, n ∈ ms) (h : ∀ s ∈ bg, Img d σ b s) (ht : Conc t u) :
    Rel d σ ⟨t, b, false, ns⟩ ⟨u, bg, false, ms⟩ := ⟨ht, hn, fun _ => rfl, h⟩

theorem wrap {α} {o : Option α} {v} {f : α → Option Env} {Q : Env → Prop} (h : o = some v)
    (k : ∃ G', f v = some G' ∧ Q G') : ∃ G', (∃ a, o = some a ∧ f a = some G') ∧ Q G' :=
  k.imp fun _ k => ⟨⟨v, h, k.1⟩, k.2⟩

theorem ne_iff {a b : Nat} : ((1, a) : Var) = (1, b) ↔ ((d, a) : Var) = (d, b) := by simp

theorem step_sim {st : St} (I : Inv G st) (S : Sim d σ G0 T N c G) {q c'} (kp : keeps c q = true)
    (h : Stores.check c (inFrame 1 q) = some c') : ∃ G', Good G' (step st (inFrame d q)) ∧ Sim d σ G0 T N c' G' := by
  have old : (∃ G', Stores.check G (inFrame d q) = some G' ∧ Sim d σ G0 T N c' G') →
      ∃ G', Good G' (step st (inFrame d q)) ∧ Sim d σ G0 T N c' G' := fun ⟨G', a, b⟩ => ⟨G', step_sound I a, b⟩
  have nil_ : ∀ {b : List (Src × Mode)}, ∀ s ∈ ([] : List (Src × Mode)), Img d σ b s := fun s h => by cases h
  cases q with
  | int x => refine old ?_; exact S.fresh h (.new (fun _ h => h) nil_ .int)
  | lin x => refine old ?_; exact S.fresh h (.new (fun _ h => h) nil_ .lin)
  | code x g => refine old ?_; exact S.fresh h (.new (fun _ h => h) nil_ .code)
  | nil x t => refine old ?_; exact S.fresh h (.new (fun _ h => h) nil_ (.opt (.refl t kp)))
  | borrow x k y p =>
    refine old ?_
    simp only [inFrame, Stores.check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨⟨e, t⟩, h1, h2⟩ := h
    obtain ⟨g, u, k1, tu, span, R, _, _⟩ := S.place h1
    obtain ⟨G', k2, k3⟩ := (S.access y p k).fresh h2 (g := { ty := .view k u, bound :=
      (if g.ty.throughSpan p then [] else [(((d, y), p), k)]) ++ (if p.contains .star || u.views then g.bound else []) })
      (.new (fun _ h => h) (by
        intro s hs
        rcases List.mem_append.1 hs with hs | hs
        · rw [span] at hs
          split at hs <;> simp at hs
          rename_i ht
          subst hs
          exact .inr (.inl ⟨y, k, rfl, by simp [ht], id⟩)
        · split at hs
          · rename_i ht
            exact (R.img s hs).mono fun a h => List.mem_append_right _ (by
              rw [ite_eq_left (by simp only [Bool.or_eq_true] at ht ⊢; exact ht.imp id tu.views)]; exact h)
          · cases hs) (.view tu))
    exact ⟨G', ⟨_, k1, k2⟩, k3⟩
  | bind x k y p =>
    refine old ?_
    simp only [inFrame, Stores.check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨⟨e, t⟩, h1, h2⟩ := h
    cases t <;> simp only [reduceCtorEq] at h2
    obtain ⟨g, u', k1, tv, span, R, _, _⟩ := S.place h1
    obtain ⟨u, rfl, tu⟩ := tv.opt_inv
    obtain ⟨G', k2, k3⟩ := (S.access y p k).fresh h2 (g := { ty := .view k u, bound :=
      (if g.ty.throughSpan p then [] else [(((d, y), p), k)]) ++ (if p.contains .star || u.views then g.bound else []) })
      (.new (fun _ h => h) (by
        intro s hs
        rcases List.mem_append.1 hs with hs | hs
        · rw [span] at hs
          split at hs <;> simp at hs
          rename_i ht
          subst hs
          exact .inr (.inl ⟨y, k, rfl, by simp [ht], id⟩)
        · split at hs
          · rename_i ht
            exact (R.img s hs).mono fun a h => List.mem_append_right _ (by
              rw [ite_eq_left (by simp only [Bool.or_eq_true] at ht ⊢; exact ht.imp id tu.views)]; exact h)
          · cases hs) (.view tu))
    exact ⟨G', ⟨_, k1, k2⟩, k3⟩
  | copy x y p =>
    refine old ?_
    simp only [inFrame, Stores.check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨⟨e, t⟩, h1, h2⟩ := h
    obtain ⟨g, u, k1, tu, _, R, _, _⟩ := S.place h1
    simp only at h2
    split at h2 <;> try simp at h2
    rename_i ht
    obtain ⟨G', k2, k3⟩ := (S.access y p .r).fresh h2 (g := ⟨u, inner u g.bound, false,
        g.nils.filterMap fun n => if p.isPrefixOf n then some (n.drop p.length) else none⟩)
      (.new (by
        intro n hn
        obtain ⟨m, hm, hn⟩ := List.mem_filterMap.1 hn
        exact List.mem_filterMap.2 ⟨m, R.nils m hm, by simpa using hn⟩) (R.inner tu) tu)
    exact ⟨G', ⟨_, k1, by simpa only [tu.copyable ht, ite_true] using k2⟩, k3⟩
  | move x y =>
    refine old ?_
    simp only [inFrame, Stores.check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨⟨c1, e⟩, h1, h2⟩ := h
    obtain ⟨G1, g, k1, R, S1, _⟩ := S.moveOut h1
    simp only at h2
    split at h2 <;> try simp at h2
    rename_i hxy
    obtain ⟨G', k2, k3⟩ := S1.fresh h2 R
    exact ⟨G', ⟨_, k1, by simp only [← ne_iff (d := d), hxy, ite_false]; exact k2⟩, k3⟩
  | pair x y z =>
    refine old ?_
    simp only [inFrame, Stores.check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨⟨c1, e⟩, h1, ⟨c2, f⟩, h2, h3⟩ := h
    obtain ⟨G1, g, k1, R, S1, _⟩ := S.moveOut h1
    obtain ⟨G2, g', k2, R', S2, _⟩ := S1.moveOut h2
    simp only at h3
    split at h3 <;> try simp at h3
    rename_i hn
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true] at hn
    obtain ⟨G', k3, k4⟩ := S2.fresh h3 (g := ⟨.pair g.ty g'.ty, g.bound ++ g'.bound, false,
        g.nils.map (.fst :: ·) ++ g'.nils.map (.snd :: ·)⟩) (by
      refine .new ?_ ?_ (.pair R.ty R'.ty)
      · intro n hn
        simp only [List.mem_append, List.mem_map] at hn ⊢
        exact hn.imp (fun ⟨m, a, b⟩ => ⟨m, R.nils m a, b⟩) (fun ⟨m, a, b⟩ => ⟨m, R'.nils m a, b⟩)
      · intro s hs
        rcases List.mem_append.1 hs with hs | hs
        · exact (R.img s hs).mono fun a h => List.mem_append_left _ h
        · exact (R'.img s hs).mono fun a h => List.mem_append_right _ h)
    refine ⟨G', ⟨_, k1, _, k2, ?_⟩, k4⟩
    have a := hn.1.1; have b := hn.1.2; have e := hn.2
    simp only [Prod.mk.injEq, true_and] at b e
    simp only [S.hit R a, Prod.mk.injEq, true_and, b, e]
    exact k3
  | unpack x y z =>
    refine old ?_
    simp only [inFrame, Stores.check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨⟨c1, e⟩, h1, h2⟩ := h
    obtain ⟨G1, g, k1, R, S1, _⟩ := S.moveOut h1
    simp only at h2
    split at h2 <;> try simp at h2
    rename_i a b ht
    obtain ⟨hn, h2⟩ := h2
    obtain ⟨a', b', hg, ha, hb⟩ := (ht ▸ R.ty).pair_inv
    obtain ⟨c2, h3, h4⟩ := Option.bind_eq_some_iff.1 h2
    obtain ⟨G2, k2, S2⟩ := S1.fresh h3 (g := { ty := a', bound := inner a' g.bound }) (.new (fun _ h => h) (R.inner ha) ha)
    obtain ⟨G3, k3, S3⟩ := S2.fresh h4 (g := { ty := b', bound := inner b' g.bound }) (.new (fun _ h => h) (R.inner hb) hb)
    refine ⟨G3, ⟨_, k1, ?_⟩, S3⟩
    simp only [hg, Prod.mk.injEq, true_and]
    rw [ite_eq_right (by simpa using hn)]
    exact Option.bind_eq_some_iff.2 ⟨_, k2, k3⟩
  | take x y p =>
    refine old ?_
    simp only [inFrame, Stores.check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨⟨e, t⟩, h1, h2⟩ := h
    obtain ⟨g, u, k1, tu, _, R, _, _⟩ := S.place h1
    simp only at h2
    split at h2 <;> try simp at h2
    rename_i t
    obtain ⟨u, rfl, tu⟩ := tu.opt_inv
    obtain ⟨G', k2, k3⟩ := ((S.access y p .w).addNils y [p] (ms := [p]) (fun _ h => h)).fresh h2
      (g := { ty := .opt u, bound := inner (.opt u) g.bound }) (.new (fun _ h => h) (R.inner tu) tu)
    exact ⟨G', ⟨_, k1, k2⟩, k3⟩
  | unwrap x y =>
    refine old ?_
    simp only [inFrame, Stores.check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨⟨c1, e⟩, h1, h2⟩ := h
    obtain ⟨G1, g, k1, R, S1, _⟩ := S.moveOut h1
    simp only at h2
    split at h2 <;> try simp at h2
    rename_i t ht
    obtain ⟨hxy, h2⟩ := h2
    obtain ⟨u, hg, tu⟩ := (ht ▸ R.ty).opt_inv
    obtain ⟨G', k2, k3⟩ := S1.fresh h2 (g := { ty := u, bound := g.bound }) (.new (fun _ h => h) R.img tu)
    exact ⟨G', ⟨_, k1, by simp only [hg, Prod.mk.injEq, true_and, hxy, ite_false]; exact k2⟩, k3⟩
  | use k y p =>
    refine old ?_
    simp only [inFrame, Stores.check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨⟨e, t⟩, h1, h2⟩ := h
    obtain ⟨g, u, k1, tu, _, R, _, _⟩ := S.place h1
    simp only at h2
    split at h2 <;> simp at h2
    rename_i ht
    subst h2
    exact ⟨_, ⟨_, k1, by simp only [tu.plain (by rw [ht]; rfl), ht, ite_true]⟩, S.access y p k⟩
  | drop x =>
    refine old ?_
    simp only [inFrame, Stores.check] at h ⊢
    split at h <;> try simp at h
    rename_i e he
    obtain ⟨hc, rfl⟩ := h
    have hl := S.loc x; rw [he] at hl
    obtain ⟨g, hg, R⟩ := hl.left
    exact ⟨_, by simp only [hg, R.ty.consumed R.nils hc, ite_true]; rfl, (S.access x [] .w).set x (by trivial)⟩
  | consume x =>
    refine old ?_
    simp only [inFrame, Stores.check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨⟨c1, e⟩, h1, h2⟩ := h
    obtain ⟨G1, g, k1, R, S1, _⟩ := S.moveOut h1
    simp only at h2
    split at h2 <;> simp at h2
    rename_i ht
    subst h2
    exact ⟨_, ⟨_, k1, by simp only [R.ty.plain (by rw [ht]; rfl), ht, ite_true]⟩, S1⟩
  | store y p z =>
    by_cases hp : p = []
    · refine old ?_
      simp only [inFrame, Stores.check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨⟨c1, f⟩, h1, h2⟩ := h
      obtain ⟨G1, g, k1, R, S1, fs⟩ := S.moveOut h1
      obtain ⟨kt, kp⟩ := keep_plain h1 kp
      have gt : g.ty = f.ty := R.ty.plain kt
      simp only at h2
      refine wrap k1 ?_
      simp only
      simp only [hp, ite_true] at h2 ⊢
      have hl := S1.loc y
      cases hy : c1 (1, y) with
      | none =>
        rw [hy] at hl
        simp only [hy, hl.none_, Prod.mk.injEq, true_and] at h2 ⊢
        split at h2 <;> simp at h2
        rename_i hyz
        subst h2
        exact ⟨_, by simp only [hyz, ite_false], S1.set y (a := some f) (b := some g) R⟩
      | some e =>
        rw [hy] at hl
        obtain ⟨g1, hg, R1⟩ := hl.left
        simp only [hy, hg] at h2 ⊢
        split at h2 <;> simp at h2
        rename_i hn
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true, Bool.not_eq_true', Bool.not_eq_false,
          ne_eq, Classical.not_not] at hn
        subst h2
        refine ⟨_, ?_, (S1.access y [] .w).set y (a := some f) (b := some g) R⟩
        rw [ite_eq_right]
        simp only [R1.ty.plain (by rw [hn.1.1]; exact kt), gt, hn.1.1, S1.hit R hn.2, consumed_mono R1.nils (by simpa [hn.1.1] using hn.1.2)]
        simp
    · simp only [inFrame, Stores.check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨c1, f⟩, h1, h2⟩ := h
      obtain ⟨G1, g, k1, R, S1, fs⟩ := S.moveOut h1
      obtain ⟨kt, kp⟩ := keep_plain h1 kp
      have gt : g.ty = f.ty := R.ty.plain kt
      simp only [hp, ite_false, Option.bind_eq_some_iff] at h2
      obtain ⟨⟨e, t⟩, h3, h4⟩ := h2
      obtain ⟨g1, u, k3, tu, _, R1, hy, hg⟩ := S1.place h3
      simp only at h4
      split at h4 <;> try simp at h4
      rename_i hn
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true, Bool.not_eq_true', Bool.not_eq_false,
          ne_eq, Classical.not_not] at hn
      obtain rfl := tu.plain (by rw [hn.1.1]; exact kt)
      have nn : ∀ n ∈ f.nils.map (p ++ ·), n ∈ g.nils.map (p ++ ·) := by
        intro n h; simp only [List.mem_map] at h ⊢; exact h.imp fun m ⟨a, b⟩ => ⟨R.nils m a, b⟩
      have hu : u = g.ty := hn.1.1.trans gt.symm
      rw [hu] at k3
      have go := fun {c2} => store_at (c2 := c2) I k1 hp k3 (by rw [← hu]; exact consumed_mono R1.nils (by simpa using hn.1.2)) (S1.hit R hn.2)
      split at h4
      · rename_i ht
        obtain ⟨c2, h5, h6⟩ := Option.bind_eq_some_iff.1 h4
        simp only [Option.some.injEq] at h6
        subst h6
        obtain ⟨a, b⟩ := (S1.access y p .w).spread R1 R.img (keep_of h1 hy kp) h5
        exact ⟨_, go (.inr (.inr ⟨rfl, b⟩)), a.addNils y _ nn⟩
      · rename_i ht
        simp only [Option.some.injEq] at h4
        subst h4
        exact ⟨_, go (.inr (.inl ⟨by rw [← hu]; simpa using ht, rfl⟩)), (S1.access y p .w).addNils y _ nn⟩
  | put y p z =>
    simp only [inFrame, Stores.check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨c1, f⟩, h1, ⟨e, t⟩, h3, h4⟩ := h
    obtain ⟨G1, g, k1, R, S1, fs⟩ := S.moveOut h1
    obtain ⟨kt, kp⟩ := keep_plain h1 kp
    have gt : g.ty = f.ty := R.ty.plain kt
    obtain ⟨g1, u, k3, tu, _, R1, hy, hg⟩ := S1.place h3
    simp only at h4
    split at h4 <;> try simp at h4
    rename_i hn
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true, ne_eq, Classical.not_not] at hn
    obtain rfl := tu.plain (by rw [hn.1]; exact kt)
    have go := fun {c2} => put_at (c' := c2) I k1 k3 (by rw [gt, hn.1]) (S1.hit R hn.2)
    split at h4
    · obtain ⟨a, b⟩ := (S1.access y p .w).spread R1 R.img (keep_of h1 hy kp) h4
      exact ⟨_, go (.inr (.inr ⟨rfl, b⟩)), a⟩
    · rename_i ht
      simp only [Option.some.injEq] at h4
      subst h4
      exact ⟨_, go (.inr (.inl ⟨by simpa using ht, rfl⟩)), S1.access y p .w⟩

theorem place_read {e t} {y : Var} {p} (h : place c y p .w = some (e, t)) : place c y p .r = some (e, t) := by
  simp only [Stores.place] at h ⊢
  split at h <;> try cases h
  split at h <;> try cases h
  split at h <;> simp_all

/-- What is copied out of the slots of a parameter is what they held, by both accounts. -/
theorem basic_sim {st : St} (I : Inv G st) (S : Sim d σ G0 T N c G) {q c'} (kp : keeps c q = true)
    (h : basic c q = some c') : ∃ G', Good G' (step st (inFrame d q)) ∧ Sim d σ G0 T N c' G' := by
  cases q
  case copy x y p =>
    simp only [basic] at h
    split at h
    case h_2 => exact step_sim I S kp h
    rename_i e t hw
    split at h
    case isFalse => exact step_sim I S kp h
    rename_i hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨h3, ct⟩, hl⟩ := hc
    obtain ⟨g, u, k1, tu, _, R, _, hg⟩ := S.place hw
    have k2 := place_read k1
    have cu := tu.still ct
    obtain ⟨P, L, q1, hy, hs, hP, _, _, q7, _⟩ := access_ok I k2
    obtain ⟨P', _, _, _, _, hP', hm, _⟩ := access_ok I k1
    rw [hP] at hP'; cases hP'
    obtain ⟨b, hb, e1, e2, f, hf, hfT⟩ := landedW I hy hs hP (List.mem_map.2 ⟨.star, List.contains_iff_mem.1 h3, rfl⟩) (hm rfl) (place_reach k2)
    -- the source of the value, by both accounts
    have key : ∃ B, Held (Stores.access G (d, y) p .r) { st with live := L } P.v ⟨u, B, false, nilsAt g.nils p⟩ ∧
        (u.views = true → ∀ s ∈ B, Img d σ (e.bound.map mark) s) := by
      cases hv : u.views with
      | false => exact ⟨_, held_copy I k2 (by simp only [Ty.still, Bool.and_eq_true] at cu; exact cu.1) hy hs hP q7, by simp⟩
      | true =>
        have hsp : f.ty.spans = true := still_spans hfT (own_pt (pt_get hP)).1 cu hv
        have out : ∃ i, (P.loc.1, Mode.w) ∈ (σ i [.fst]).map (fun b => (b.1.1, b.2)) ∧ slots i ∈ e.bound := by
          simp only [leads, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hl
          rcases R.img b hb with h0 | ⟨w, m, h0, h1, h2⟩ | ⟨a, h1, h0, m, h2, h4⟩
          · rw [e1] at h0
            have := (S.ghost P.loc.1.2 f (by rw [← hf, ← h0])).1
            rw [this] at hsp; cases hsp
          · have := (hl _ h1).resolve_left (by simp [h2 e2])
            have hw := S.loc w
            rw [← h0, e1, hf] at hw
            obtain ⟨e', he', R'⟩ := hw.right
            simp [he', R'.ty.spans hsp] at this
          · obtain ⟨rfl, ha⟩ := h4 e2
            have := (hl _ h1).resolve_left (by simp [ha])
            simp only [h0, ite_true, isSlots, beq_iff_eq] at this
            refine ⟨a.1.1.2, List.mem_map.2 ⟨_, by rw [this] at h2; exact h2, by simp [e1]⟩, this ▸ h1⟩
        obtain ⟨i, hi, hie⟩ := out
        obtain ⟨b', hb', hbe⟩ := List.mem_map.1 hi
        simp only [Prod.mk.injEq] at hbe
        have hlow : P.loc.1.1 < d := by rw [← hbe.1]; exact S.below _ _ _ hb'
        have ho := S.out _ hlow
        rw [hf] at ho
        cases h0 : G0 P.loc.1 with
        | none =>
          rw [h0] at ho
          have := (S.ghost P.loc.1.2 f (by rw [← hf]; congr 1; exact Prod.ext ho.symm rfl)).1
          rw [this] at hsp; cases hsp
        | some f0 =>
          rw [h0] at ho
          obtain ⟨a1, _, a3, a4⟩ := ho
          obtain ⟨fs, fb⟩ := S.slots.all i b' hb' hbe.2 f0 (by rw [hbe.1]; exact h0) (by rw [← a1]; exact hsp)
          refine ⟨_, held_down I k2 cu hy hs hP q7 hf (a3.1 fs), fun _ s hs => ?_⟩
          obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hs
          rcases a4 a ha with h | h
          · refine .inr (.inr ⟨inside i, List.mem_map.2 ⟨_, hie, by simp [mark, isSlots, slots]⟩, rfl, .r, fb a h, by simp [down]⟩)
          · exact .inl h
    obtain ⟨B, H, hB⟩ := key
    obtain ⟨G', k3, k4⟩ := (S.access y p .r).fresh h (g := ⟨u, inner u B, false, nilsAt g.nils p⟩) (.new (by
        intro n hn
        obtain ⟨m, hm, hn⟩ := List.mem_filterMap.1 hn
        exact List.mem_filterMap.2 ⟨m, R.nils m hm, by simpa using hn⟩) (by
        intro s hs
        obtain ⟨hv, hs⟩ := inner_mem hs
        simp only [Stores.inner, tu.views hv, ite_true]
        exact hB hv s hs) tu)
    obtain ⟨s', m1, m2⟩ := give (inv_access I q7) H.trim k3
    exact ⟨G', by simpa only [Good, inFrame, step, q1, bind, Res.bind, m1] using m2, k4⟩
  all_goals exact step_sim I S kp h

end Vestra.Stores.Joined
