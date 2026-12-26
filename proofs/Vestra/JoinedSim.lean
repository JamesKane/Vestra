import Vestra.Joined
/-
The proof for `Vestra/Joined.lean`, first part. A function is checked alone, with its own
variables. When it runs, one environment `G` describes every frame at once, and satisfies the
invariant of step 3. Here: what the function's checker accepts, the checker of step 3 accepts
in `G` (`step_sim`), with bounds that name no more than the function's checker thinks.
-/
namespace Vestra.Stores.Joined
open Vestra (Mode conflict conflict_comm conflict_w)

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

/-- `s` is allowed for by the bound `b` of a function whose frame is `d`: it is storage from raw
code, a variable that `b` names, or one of the sources that a parameter in `b` came with. -/
def Img (d : Nat) (σ : Nat → List (Src × Mode)) (b : List (Src × Mode)) (s : Src × Mode) : Prop :=
  s.1.1.1 = 0 ∨ (∃ y, s.1.1 = (d, y) ∧ (((1, y), s.1.2), s.2) ∈ b) ∨
    ∃ a ∈ b, a.1.1.1 = 0 ∧ s ∈ σ a.1.1.2

structure Rel (d : Nat) (σ : Nat → List (Src × Mode)) (e g : Ent) : Prop where
  ty : Conc e.ty g.ty
  nils : ∀ n ∈ e.nils, n ∈ g.nils
  fine : e.spoiled = false → g.spoiled = false
  img : ∀ s ∈ g.bound, Img d σ e.bound s

def RelO (d : Nat) (σ : Nat → List (Src × Mode)) : Option Ent → Option Ent → Prop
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

/-- `c` is what the function in frame `d` knows, and `G` describes every frame. `G0` is `G` as it
was when the function started, `N` bounds the storage handed out, and nothing in `T` exists. -/
structure Sim (d : Nat) (σ : Nat → List (Src × Mode)) (G0 : Env) (T : Var → Prop) (N : Nat) (c G : Env) : Prop where
  pos : 1 ≤ d
  below : ∀ i, ∀ s ∈ σ i, s.1.1.1 < d
  loc : ∀ y, RelO d σ (c (1, y)) (G (d, y))
  out : ∀ z : Var, z.1 < d → Grown z (G0 z) (G z)
  low : ∀ (z : Var) g, z.1 < d → G z = some g → g.spoiled = false → ∀ s ∈ g.bound, s.1.1.1 < d
  ghost : ∀ n g, G (0, n) = some g → g.ty = .int ∧ n < N ∧ g.bound = []
  up : ∀ z : Var, z.1 > d → T z → G z = none

variable {d : Nat} {σ : Nat → List (Src × Mode)} {G0 c G : Env} {T : Var → Prop} {N : Nat}

theorem Img.mono {b b' s} (h : ∀ a ∈ b, a ∈ b') : Img d σ b s → Img d σ b' s
  | .inl a => .inl a
  | .inr (.inl ⟨y, a, b⟩) => .inr (.inl ⟨y, a, h _ b⟩)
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
theorem Sim.own (S : Sim d σ G0 T N c G) {b s y} (h : Img d σ b s) (hy : s.1.1 = (d, y)) : (((1, y), s.1.2), s.2) ∈ b := by
  have := S.pos
  rcases h with h | ⟨z, h1, h2⟩ | ⟨a, _, _, h3⟩
  · rw [hy] at h; simp at h; omega
  · rw [hy] at h1; simp at h1; subst h1; exact h2
  · have := S.below _ s h3; rw [hy] at this; simp at this

theorem Sim.hit (S : Sim d σ G0 T N c G) {e g y p k} (R : Rel d σ e g) (h : hit e (1, y) p k = false) :
    hit g (d, y) p k = false := by
  simp only [Stores.hit, List.any_eq_false] at h ⊢
  intro s hs hh
  simp only [Bool.and_eq_true, beq_iff_eq] at hh
  have := h _ (S.own (R.img s hs) hh.1.1)
  simp [hh.1.2, hh.2] at this

theorem not_hit_low {g : Ent} {x p k} (h : ∀ s ∈ g.bound, s.1.1 ≠ x) : hit g x p k = false := by
  simp only [Stores.hit, List.any_eq_false]
  intro s hs hh
  simp only [Bool.and_eq_true, beq_iff_eq] at hh
  exact h s hs hh.1.1

theorem Sim.access (S : Sim d σ G0 T N c G) (y p k) :
    Sim d σ G0 T N (access c (1, y) p k) (access G (d, y) p k) := by
  refine ⟨S.pos, S.below, ?_, ?_, ?_, ?_, ?_⟩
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
  refine ⟨S.pos, S.below, ?_, ?_, ?_, ?_, ?_⟩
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
  refine ⟨S.pos, S.below, ?_, ?_, ?_, ?_, ?_⟩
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

/-- A store through a place. Where the function may have reached a caller's variables, nothing with a
source is stored, so they gain nothing but storage from raw code. -/
theorem Sim.spread (S : Sim d σ G0 T N c G) {e g y p b bg c'} (R : Rel d σ e g)
    (hb : ∀ s ∈ bg, Img d σ b s) (keep : p.contains .star = true → b = [] ∨ ∀ a ∈ e.bound, a.1.1.1 ≠ 0)
    (h : spread c e (1, y) p b = some c') : ∃ G', spread G g (d, y) p bg = some G' ∧ Sim d σ G0 T N c' G' := by
  have pp := S.pos
  simp only [Stores.spread] at h
  split at h <;> simp at h
  rename_i hn
  simp only [Bool.not_eq_true, List.any_eq_false] at hn
  subst h
  -- where the value goes, by both accounts
  have dest : ∀ z, isDest g (d, y) p (d, z) = true → isDest e (1, y) p (1, z) = true := by
    intro z hz
    simp only [isDest, Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq, true_and, Bool.and_eq_true, List.any_eq_true] at hz ⊢
    refine hz.imp id fun ⟨h1, s, h2, h3⟩ => ⟨h1, _, S.own (R.img s h2) h3, rfl⟩
  have views : ∀ z, (G (d, z)).any (·.ty.views) = true → (c (1, z)).any (·.ty.views) = true := by
    intro z
    have hl := S.loc z
    cases hc : c (1, z) with
    | none => rw [hc] at hl; rw [hl.none_]; exact id
    | some e => rw [hc] at hl; obtain ⟨g, hg, R⟩ := hl.left; rw [hg]; simpa using R.ty.views
  have noghost : ∀ z : Var, z.1 = 0 → (G z).any (·.ty.views) = false := by
    intro z hz
    cases hg : G z with
    | none => rfl
    | some g => simp [(S.ghost z.2 g (by rw [← hg, ← hz])).1, Ty.views]
  -- a caller's variable that is reached
  have far : ∀ z : Var, z.1 < d → isDest g (d, y) p z = true → (G z).any (·.ty.views) = true → b = [] := by
    intro z hz h1 h2
    simp only [isDest, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, List.any_eq_true] at h1
    rcases h1 with h1 | ⟨h1, s, h3, h4⟩
    · rw [h1] at hz; simp at hz
    · rcases keep h1 with k | k
      · exact k
      · rcases R.img s h3 with h | ⟨w, h, _⟩ | ⟨a, h5, h6, _⟩
        · rw [noghost z (by rw [← h4]; exact h)] at h2; cases h2
        · rw [← h4, h] at hz; simp at hz
        · exact absurd h6 (k a h5)
  have ok : (bg.any fun s => isDest g (d, y) p s.1.1 && (G s.1.1).any (·.ty.views)) = false := by
    simp only [List.any_eq_false, Bool.and_eq_true, not_and]
    intro s hs h1 h2
    rcases hb s hs with h | ⟨w, h, h3⟩ | ⟨a, h3, h4, h5⟩
    · rw [noghost _ h] at h2; exact absurd h2 (by simp)
    · have := hn _ h3
      rw [h] at h1 h2
      simp [dest w h1, views w h2] at this
    · rw [far _ (S.below _ s h5) h1 h2] at h3; cases h3
  refine ⟨_, by simp only [Stores.spread, ok]; rfl, S.pos, S.below, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    have hl := S.loc z
    have hv := views z
    by_cases h1 : (isDest g (d, y) p (d, z) && (G (d, z)).any (·.ty.views)) = true
    · have h1' := h1
      simp only [Bool.and_eq_true] at h1'
      have h2 : isDest e (1, y) p (1, z) = true ∧ (c (1, z)).any (·.ty.views) = true :=
        ⟨dest z h1'.1, hv h1'.2⟩
      simp only [h1, ite_eq_left h2, ite_true]
      cases hc : c (1, z) with
      | none => rw [hc] at hl; rw [hl.none_]; trivial
      | some e1 =>
        rw [hc] at hl
        obtain ⟨g1, hg, R1⟩ := hl.left
        rw [hg]
        refine ⟨R1.ty, R1.nils, R1.fine, fun s hs => ?_⟩
        rcases List.mem_append.1 hs with hs | hs
        · exact (R1.img s hs).mono fun a h => List.mem_append_left _ h
        · exact (hb s hs).mono fun a h => List.mem_append_right _ h
    · simp only [h1, Bool.false_eq_true, ite_false, Option.map_id_fun', id]
      by_cases h2 : isDest e (1, y) p (1, z) = true ∧ (c (1, z)).any (·.ty.views) = true
      · simp only [ite_eq_left h2]
        cases hc : c (1, z) with
        | none => rw [hc] at hl; rw [hl.none_]; trivial
        | some e1 =>
          rw [hc] at hl
          obtain ⟨g1, hg, R1⟩ := hl.left
          rw [hg]
          exact ⟨R1.ty, R1.nils, R1.fine, fun s hs => (R1.img s hs).mono fun a h => List.mem_append_left _ h⟩
      · simp only [ite_eq_right h2, Option.map_id_fun', id]; exact hl
  · intro z hz
    have h := S.out z hz
    by_cases h1 : (isDest g (d, y) p z && (G z).any (·.ty.views)) = true
    · have h1' := h1
      simp only [Bool.and_eq_true] at h1'
      have hb0 := far z hz h1'.1 h1'.2
      simp only [h1, ite_true]
      cases hg : G z with
      | none => rw [hg] at h; exact h
      | some g1 =>
        rw [hg] at h
        cases h0 : G0 z with
        | none => rw [h0] at h; exact h
        | some e1 =>
          rw [h0] at h
          obtain ⟨a, n, f, i⟩ := h
          refine ⟨a, n, f, fun s hs => ?_⟩
          rcases List.mem_append.1 hs with hs | hs
          · exact i s hs
          · have := hb s hs; rw [hb0] at this
            rcases this with h | ⟨_, _, h⟩ | ⟨_, h, _⟩
            · exact .inr h
            · cases h
            · cases h
    · simp only [h1, Bool.false_eq_true, ite_false, Option.map_id_fun', id]; exact h
  · intro z g1 hz h hs s hsb
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨g2, hg, h⟩ := h
    split at h
    · rename_i h1
      simp only [Bool.and_eq_true] at h1
      subst h
      rcases List.mem_append.1 hsb with k | k
      · exact S.low z g2 hz hg hs s k
      · have := hb s k; rw [far z hz h1.1 h1.2] at this
        rcases this with h | ⟨_, _, h⟩ | ⟨_, h, _⟩
        · omega
        · cases h
        · cases h
    · subst h; exact S.low z g2 hz hg hs s hsb
  · intro n g1 h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨g2, hg, h⟩ := h
    have := S.ghost n g2 hg
    split at h
    · rename_i h1
      simp only [Bool.and_eq_true, noghost (0, n) rfl, Bool.false_eq_true, and_false] at h1
    · subst h; exact this
  · intro z hz ht
    simp [S.up z hz ht]

/-! ## Every statement but calls and raw code -/

theorem keep_of {y z : Nat} {p : Path} {c1 e f} (h : moveOut c (1, z) = some (c1, f)) (hy : c1 (1, y) = some e)
    (k : (!p.contains .star || match c (1, y), c (1, z) with
      | some e, some f => (inner f.ty f.bound).isEmpty || e.bound.all (·.1.1.1 != 0)
      | _, _ => true) = true) (hp : p.contains .star = true) : f.bound = [] ∨ ∀ a ∈ e.bound, a.1.1.1 ≠ 0 := by
  obtain ⟨f0, h0, _, rfl, rfl⟩ := moveOut_inv h
  have hne : ((1, y) : Var) ≠ (1, z) := by intro h; rw [h] at hy; simp at hy
  rw [set_ne _ _ hne] at hy
  obtain ⟨e0, h1, _, hb, _⟩ := access_inv hy
  simp only [hp, h1, h0, Bool.not_true, Bool.false_or, Bool.or_eq_true, List.isEmpty_iff, List.all_eq_true, bne_iff_ne] at k
  rw [hb]; exact k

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

theorem step_sim (S : Sim d σ G0 T N c G) {q c'} (kp : keeps c q = true) (h : Stores.check c (inFrame 1 q) = some c') :
    ∃ G', Stores.check G (inFrame d q) = some G' ∧ Sim d σ G0 T N c' G' := by
  have nil_ : ∀ {b : List (Src × Mode)}, ∀ s ∈ ([] : List (Src × Mode)), Img d σ b s := fun s h => by cases h
  cases q with
  | int x => exact S.fresh h (.new (fun _ h => h) nil_ .int)
  | lin x => exact S.fresh h (.new (fun _ h => h) nil_ .lin)
  | code x g => exact S.fresh h (.new (fun _ h => h) nil_ .code)
  | nil x t => exact S.fresh h (.new (fun _ h => h) nil_ (.opt (.refl t kp)))
  | borrow x k y p =>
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
          exact .inr (.inl ⟨y, rfl, by simp [ht]⟩)
        · split at hs
          · rename_i ht
            exact (R.img s hs).mono fun a h => List.mem_append_right _ (by
              rw [ite_eq_left (by simp only [Bool.or_eq_true] at ht ⊢; exact ht.imp id tu.views)]; exact h)
          · cases hs) (.view tu))
    exact ⟨G', ⟨_, k1, k2⟩, k3⟩
  | copy x y p =>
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
    simp only [inFrame, Stores.check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨⟨c1, e⟩, h1, h2⟩ := h
    obtain ⟨G1, g, k1, R, S1, _⟩ := S.moveOut h1
    simp only at h2
    split at h2 <;> try simp at h2
    rename_i hxy
    obtain ⟨G', k2, k3⟩ := S1.fresh h2 R
    exact ⟨G', ⟨_, k1, by simp only [← ne_iff (d := d), hxy, ite_false]; exact k2⟩, k3⟩
  | pair x y z =>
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
    simp only [inFrame, Stores.check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨⟨e, t⟩, h1, h2⟩ := h
    obtain ⟨g, u, k1, tu, _, R, _, _⟩ := S.place h1
    simp only at h2
    split at h2 <;> simp at h2
    rename_i ht
    subst h2
    exact ⟨_, ⟨_, k1, by simp only [tu.plain (by rw [ht]; rfl), ht, ite_true]⟩, S.access y p k⟩
  | drop x =>
    simp only [inFrame, Stores.check] at h ⊢
    split at h <;> try simp at h
    rename_i e he
    obtain ⟨hc, rfl⟩ := h
    have hl := S.loc x; rw [he] at hl
    obtain ⟨g, hg, R⟩ := hl.left
    exact ⟨_, by simp only [hg, R.ty.consumed R.nils hc, ite_true]; rfl, (S.access x [] .w).set x (by trivial)⟩
  | consume x =>
    simp only [inFrame, Stores.check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨⟨c1, e⟩, h1, h2⟩ := h
    obtain ⟨G1, g, k1, R, S1, _⟩ := S.moveOut h1
    simp only at h2
    split at h2 <;> simp at h2
    rename_i ht
    subst h2
    exact ⟨_, ⟨_, k1, by simp only [R.ty.plain (by rw [ht]; rfl), ht, ite_true]⟩, S1⟩
  | store y p z =>
    simp only [inFrame, Stores.check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨⟨c1, f⟩, h1, h2⟩ := h
    obtain ⟨G1, g, k1, R, S1, fs⟩ := S.moveOut h1
    obtain ⟨kt, kp⟩ := keep_plain h1 kp
    have gt : g.ty = f.ty := R.ty.plain kt
    simp only at h2
    refine wrap k1 ?_
    simp only
    by_cases hp : p = []
    · simp only [hp, ite_true] at h2 ⊢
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
    · simp only [hp, ite_false, Option.bind_eq_some_iff] at h2 ⊢
      obtain ⟨⟨e, t⟩, h3, h4⟩ := h2
      obtain ⟨g1, u, k3, tu, _, R1, hy, hg⟩ := S1.place h3
      simp only at h4
      split at h4 <;> try simp at h4
      rename_i hn
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true, Bool.not_eq_true', Bool.not_eq_false,
          ne_eq, Classical.not_not] at hn
      obtain rfl := tu.plain (by rw [hn.1.1]; exact kt)
      refine wrap k3 ?_
      simp only
      rw [ite_eq_right (by
        simp only [gt, hn.1.1, S1.hit R hn.2, consumed_mono R1.nils (by simpa [hn.1.1] using hn.1.2)]
        simp)]
      have nn : ∀ n ∈ f.nils.map (p ++ ·), n ∈ g.nils.map (p ++ ·) := by
        intro n h; simp only [List.mem_map] at h ⊢; exact h.imp fun m ⟨a, b⟩ => ⟨R.nils m a, b⟩
      split at h4
      · rename_i ht
        obtain ⟨c2, h5, h6⟩ := Option.bind_eq_some_iff.1 h4
        simp only [Option.some.injEq] at h6
        subst h6
        obtain ⟨G2, a, b⟩ := (S1.access y p .w).spread R1 R.img (keep_of h1 hy kp) h5
        exact ⟨_, by simp only [ht, ite_true]; exact Option.bind_eq_some_iff.2 ⟨G2, a, rfl⟩, b.addNils y _ nn⟩
      · rename_i ht
        simp only [Option.some.injEq] at h4
        subst h4
        exact ⟨_, by simp only [ht]; rfl, (S1.access y p .w).addNils y _ nn⟩
  | put y p z =>
    simp only [inFrame, Stores.check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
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
    suffices k : ∃ G', (if (decide (u ≠ .opt g.ty) || hit g (d, y) p .w) = true then none
        else if u.views = true then spread (Stores.access G1 (d, y) p .w) g1 (d, y) p g.bound
          else some (Stores.access G1 (d, y) p .w)) = some G' ∧ Sim d σ G0 T N c' G' by
      obtain ⟨G', a, b⟩ := k; exact ⟨G', ⟨_, k1, _, k3, a⟩, b⟩
    rw [ite_eq_right (by simp only [gt, hn.1, S1.hit R hn.2]; simp)]
    split at h4
    · rename_i ht
      simp only [ht, ite_true]
      exact (S1.access y p .w).spread R1 R.img (keep_of h1 hy kp) h4
    · rename_i ht
      simp only [Option.some.injEq] at h4
      subst h4
      exact ⟨_, by simp only [ht]; rfl, S1.access y p .w⟩

end Vestra.Stores.Joined
