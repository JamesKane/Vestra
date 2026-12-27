import Vestra.StoresSound
/-
Step 9, first part: a finer rule for copying through a view, for one function without calls.

`let t = copy p[0]` gives `t` everything that `p` holds, and so also the slot that `p` views. Then
`p[0] = t` is refused, for the slot would hold a view of itself. It would not: `t` holds what was in
the slot, and that is what the slot itself is known to hold. The rule here says so. On a way that
may write, the slot is one of the sources that `p` names (`landed`), and `t` holds what those hold.
-/
namespace Vestra.Stores.Fine
open Vestra (Mode conflict conflict_comm conflict_w)
variable {c : Env} {s : St}

/-- A `t` is stored in a `u` itself, not behind a view in it. -/
def within (t : Ty) : Ty → Bool
  | .pair a b => t = .pair a b || within t a || within t b
  | .opt a => t = .opt a || within t a
  | u => t = u

/-- The sources of `e` that could hold a `t`. -/
def slots (c : Env) (e : Ent) (t : Ty) : List (Src × Mode) := e.bound.filter fun b => (c b.1.1).any (within t ·.ty)

/-- What those are known to hold. -/
def behind (c : Env) (e : Ent) (t : Ty) : List (Src × Mode) := (slots c e t).flatMap fun b => match c b.1.1 with
  | some f => f.bound
  | none => []

/-- And it may be relied on. -/
def settled (c : Env) (e : Ent) (t : Ty) : Bool := (slots c e t).all fun b => (c b.1.1).all (!·.spoiled)

theorem within_self (t : Ty) : within t t = true := by cases t <;> simp [within]
theorem within_reach {t : Ty} {p : List Nat} : ∀ {u : Ty}, u.reach p = some t → 3 ∉ p → within t u = true := by
  induction p with
  | nil => intro u h _; cases u <;> simp [Ty.reach] at h <;> subst h <;> exact within_self _
  | cons n p ih =>
    intro u h h3
    simp at h3
    match u, n with
    | .pair a b, 0 | .pair a b, 1 | .opt a, 2 => simp [Ty.reach] at h; simp [within, ih h h3.2]
    | .view .., 3 => exact absurd rfl h3.1
    | .pair .., n + 2 | .opt _, 0 | .opt _, 1 | .opt _, n + 3 => simp [Ty.reach] at h
    | .int, _ | .lin, _ | .code _, _ | .obj .., _ => simp [Ty.reach] at h
    | .view .., 0 | .view .., 1 | .view .., 2 | .view .., n + 4 => simp [Ty.reach] at h

/-- As `check`, but for a copy on a way through `MutSpan`s alone. -/
def checkF (c : Env) : Stmt → Option Env
  | .copy x y p =>
    match place c y p .w with
    | some (e, t) =>
      if p.contains .star && settled c e t && t.copyable then
        fresh (access c y p .r) x ⟨t, inner t (behind c e t), false, nilsAt e.nils p⟩
      else check c (.copy x y p)
    | none => check c (.copy x y p)
  | q => check c q

/-- Storage is reached from the variable it belongs to. -/
theorem follow_inline {p : List Nat} : ∀ {P : Pt} {w}, P.v.get p = some w → 3 ∉ p →
    ∃ Q, follow s P p = some Q ∧ Q.v = w := by
  induction p with
  | nil => intro P w h _; exact ⟨P, rfl, by cases hv : P.v <;> simp_all [Val.get]⟩
  | cons n p ih =>
    intro P w h h3
    simp at h3
    match hv : P.v, n with
    | .pair a b, 0 =>
      rw [hv] at h
      obtain ⟨Q, h1, h2⟩ := ih (P := { P with loc := (P.loc.1, P.loc.2 ++ [0]), v := a }) (by simpa [Val.get] using h) h3.2
      exact ⟨Q, by simp only [follow, next, hv, Option.bind_some]; exact h1, h2⟩
    | .pair a b, 1 =>
      rw [hv] at h
      obtain ⟨Q, h1, h2⟩ := ih (P := { P with loc := (P.loc.1, P.loc.2 ++ [1]), v := b }) (by simpa [Val.get] using h) h3.2
      exact ⟨Q, by simp only [follow, next, hv, Option.bind_some]; exact h1, h2⟩
    | .some_ a, 2 =>
      rw [hv] at h
      obtain ⟨Q, h1, h2⟩ := ih (P := { P with loc := (P.loc.1, P.loc.2 ++ [2]), v := a }) (by simpa [Val.get] using h) h3.2
      exact ⟨Q, by simp only [follow, next, hv, Option.bind_some]; exact h1, h2⟩
    | .int, _ | .lin, _ | .code _, _ | .nil, _ | .view .., _ => rw [hv] at h; simp [Val.get] at h
    | .pair .., n + 2 => rw [hv] at h; simp [Val.get] at h
    | .some_ _, 0 | .some_ _, 1 | .some_ _, n + 3 => rw [hv] at h; simp [Val.get] at h

theorem get_inline : ∀ {p : List Nat} {v w : Val}, v.get p = some w → 3 ∉ p := by
  intro p
  induction p with
  | nil => intro v w _; simp
  | cons n p ih =>
    intro v w h
    match v, n with
    | .pair a _, 0 | .some_ a, 2 => simp [Val.get] at h; simpa using ih h
    | .pair _ b, 1 => simp [Val.get] at h; simpa using ih h
    | .int, _ | .lin, _ | .code _, _ | .nil, _ | .view .., _ => simp [Val.get] at h
    | .pair .., n + 2 => simp [Val.get] at h
    | .some_ _, 0 | .some_ _, 1 | .some_ _, n + 3 => simp [Val.get] at h

theorem own_pt {l : Loc} {w} (h : s.get l = some w) : 3 ∉ l.2 ∧ pt s l.1 l.2 = some ⟨l, [], none, .w, w⟩ := by
  simp only [St.get, Option.bind_eq_some_iff] at h
  obtain ⟨v, hv, h⟩ := h
  have h3 := get_inline h
  obtain ⟨Q, h1, h2⟩ := follow_inline (s := s) (P := ⟨(l.1, []), [], none, .w, v⟩) h h3
  have hp : pt s l.1 l.2 = some Q := by simp [pt, hv, h1]
  obtain ⟨a, b, d, e⟩ := pt_flat hp h3
  refine ⟨h3, hp.trans ?_⟩
  cases Q; simp_all

/-- On a way that may write, the variable reached is one that the view names. -/
theorem landed (I : Inv c s) {y e p P T} (hy : c y = some e) (hs : e.spoiled = false) (hP : pt s y p = some P)
    (h3 : 3 ∈ p) (hm : P.m = .w) (hT : e.ty.reach p = some T) : ∃ b ∈ slots c e T, b.1.1 = P.loc.1 := by
  obtain ⟨k3, hO⟩ := own_pt (pt_get hP)
  have near : Near P.loc (⟨P.loc, [], none, .w, P.v⟩ : Pt).loc := ⟨rfl, .inl List.prefix_rfl⟩
  have hc : conflict P.m Mode.w = true := by rw [hm]; rfl
  have ne : P.loc.1 ≠ y := by
    intro h
    rw [h] at hO
    rcases I.apart y e _ _ P _ hy hs hP hO near hc with ⟨u, hu⟩ | ⟨u, hu⟩
    · exact k3 (hu ▸ List.mem_append_left _ h3)
    · have hP' := hP
      rw [← hu] at hP' h3
      exact I.noloop y e _ u _ P hy hs hO hP' near.symm ((List.mem_append.1 h3).resolve_left k3)
  obtain ⟨g, hg, hgT⟩ := I.home y e p P hy (.inl hs) hP
  rcases I.rel y _ e g p _ P _ (Ne.symm ne) hy hg (.inl hs) (.inr k3) hP hO near hc with ⟨_, h, _⟩ | ⟨⟨q, j, h, _⟩, _⟩
  · obtain ⟨i, hi⟩ := pt_last hP h3
    have := h i hi; simp at this
  · exact ⟨_, List.mem_filter.2 ⟨h, by simp [hg, within_reach (hgT.trans hT) k3]⟩, rfl⟩

/-- What is copied out of `h`, reached through `y`, holds what `h` holds. `B` is that, or more. -/
theorem held_fine (I : Inv c s) {y : Var} {p : Path} {e T P L h f B} (hpl : place c y p .r = some (e, T)) (ct : T.copyable = true)
    (hy : c y = some e) (hs : e.spoiled = false) (hP : pt s y (emb p) = some P)
    (keep : ∀ t, Needed c s y p .r t → t ∈ L) (hh : P.loc.1 = h) (hf : c h = some f) (fs : f.spoiled = false)
    (sub : ∀ b ∈ f.bound, b ∈ B) (from_ : ∀ b ∈ B, ∃ z g, c z = some g ∧ g.spoiled = false ∧ b ∈ g.bound) :
    Held (access c y p .r) { s with live := L } P.v ⟨T, B, false, nilsAt e.nils p⟩ := by
  have H := held_copy I hpl ct hy hs hP keep
  obtain ⟨k3, hO⟩ := own_pt (pt_get hP)
  rw [hh] at hO
  have hT := place_reach hpl
  have wide : ∀ {x r k up}, Names f x r k up → Names ⟨T, B, false, nilsAt e.nils p⟩ x r k up :=
    fun ⟨q, j, a, b⟩ => ⟨q, j, sub _ a, b⟩
  -- a point of the copy is one of `h`
  have org : ∀ {q Q}, hp { s with live := L } P.v q = some Q →
      ∃ Q', pt s h (P.loc.2 ++ q) = some Q' ∧ Q'.v = Q.v ∧ (3 ∈ q → Q' = Q) := by
    intro q Q hq
    rw [hp_live (n := s.next)] at hq
    obtain ⟨Q', a, b, d⟩ := sim_eq (P' := ⟨P.loc, [], none, .w, P.v⟩) (by rfl) (by rfl) hq
    exact ⟨Q', by rw [pt_append, hO]; exact a, b, d⟩
  have old : ∀ {z g r}, access c y p .r z = some g → Seen g r →
      ∃ g', c z = some g' ∧ g.ty = g'.ty ∧ g.bound = g'.bound ∧ Seen g' r ∧ ∀ n ∈ g.nils, n ∈ g'.nils := by
    intro z g r h hg
    obtain ⟨g', a, b, d, h4, h5⟩ := access_inv h
    exact ⟨g', a, b, d, hg.imp (fun h => (h4 h).1) id, h5⟩
  constructor
  · exact H.typed
  · exact H.live
  · intro q Q z g r R h3 hq hz hg hR hl hc
    obtain ⟨_, b2, b3⟩ := H.rel q Q z g r R h3 hq hz hg hR hl hc
    refine ⟨wide ?_, b2, b3⟩
    have hm : Q.m = .r := copy_reads ct H.typed hq h3
    have hRm : R.m = .w := by rw [hm] at hc; cases h : R.m <;> simp_all [conflict]
    obtain ⟨Q', h1, _, h2⟩ := org hq
    obtain rfl := h2 h3
    obtain ⟨g', a1, _, _, a4, _⟩ := old hz hg
    rw [pt_live] at hR
    by_cases hzh : z = h
    · -- within `h`, one way would lead on from the other, and both would read or both write
      exfalso
      subst hzh
      rw [hf] at a1; cases a1
      have eq : ∀ {A B : Pt} {a b}, pt s z a = some A → pt s z (a ++ b) = some B → 3 ∉ b → A.m = B.m := by
        intro A B a b hA hB h3
        exact (flat (pt_split hA hB) h3).2.2.2.symm
      rcases I.apart z f _ _ _ R hf fs h1 hR hl hc with ⟨u, hu⟩ | ⟨u, hu⟩
      · subst hu
        have := eq h1 hR (I.noloop z f _ u _ R hf fs h1 hR hl)
        rw [hm, hRm] at this; cases this
      · rw [← hu] at h1
        have := eq hR h1 (I.noloop z f _ u R _ hf fs hR h1 hl.symm)
        rw [hm, hRm] at this; cases this
    · by_cases hup : R.loc.2 <+: Q'.loc.2
      · rcases I.rel h z f g' _ r _ R (Ne.symm hzh) hf a1 (.inl fs) a4 h1 hR hl hc with ⟨_, _, k⟩ | ⟨k, _⟩
        · have := (k hup).2 hRm
          rw [hm] at this; cases this
        · exact k
      · -- `R` is inside: go on to it from the copy
        obtain ⟨u, hu⟩ := hl.2.resolve_right hup
        have g1 := pt_get h1
        have g2 := pt_get hR
        have hv : Q'.v.get u = some R.v := by
          simp only [St.get] at g1 g2
          rw [← hl.1, ← hu] at g2
          cases hst : s.store Q'.loc.1 with
          | none => simp [hst] at g1
          | some w => simp only [hst, Option.bind_some] at g1 g2; rw [get_append, g1] at g2; simpa using g2
        obtain ⟨Q2, k1, _⟩ := follow_inline (s := s) hv (get_inline hv)
        obtain ⟨l1, _, _, l4⟩ := flat k1 (get_inline hv)
        have e2 : Q2.loc = R.loc := by rw [l1, hu, hl.1]
        have h1' := pt_join h1 k1
        rcases I.rel h z f g' _ r _ R (Ne.symm hzh) hf a1 (.inl fs) a4 h1' hR ⟨by rw [e2], .inl (by rw [e2]; exact List.prefix_rfl)⟩
          (by rw [l4]; exact hc) with ⟨_, _, k⟩ | ⟨⟨w, j, k5, k6, k7, k8⟩, _⟩
        · have := (k (by rw [e2]; exact List.prefix_rfl)).2 hRm
          rw [l4, hm] at this; cases this
        · exact ⟨w, j, k5, k6, by rw [← l4]; exact k7, fun _ => k8 (by rw [e2]; exact List.prefix_rfl)⟩
  · exact H.apart
  · exact H.noloop
  · intro q Q t a z g r R hq hv hw hz hg hR hl
    obtain ⟨Q', h1, h2, _⟩ := org hq
    obtain ⟨g', a1, _, _, a4, _⟩ := old hz hg
    rw [pt_live] at hR
    exact (I.reads z h g' f r _ R Q' t a a1 hf a4 fs hR h1 (h2.trans hv) hw hl).imp id fun k => wide k.2
  · exact H.into
  · exact H.self
  · exact H.nils
  · exact H.home
  · intro x g n hx hn ⟨q, j, hb, hr⟩
    obtain ⟨g', a1, _, _, _, a6⟩ := access_inv hx
    obtain ⟨z, g0, k1, k2, k3⟩ := from_ _ hb
    have hxz : x ≠ z := by rintro rfl; exact (I.src x g0 _ k1 k2 k3).1 rfl
    exact I.nilw x z g' g0 n hxz a1 k1 k2 (a6 n hn) ⟨q, j, k3, hr⟩
  · intro b hb
    obtain ⟨z, g0, k1, k2, k3⟩ := from_ b hb
    simpa [access] using (I.src z g0 b k1 k2 k3).2

theorem stepF_sound (I : Inv c s) {q c'} (h : checkF c q = some c') : Good c' (step s q) := by
  cases q
  case copy x y p =>
    simp only [checkF] at h
    split at h
    case h_2 => exact step_sound I h
    rename_i e T hw
    split at h
    case isFalse => exact step_sound I h
    rename_i hc
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
    obtain ⟨⟨h3, hq⟩, ct⟩ := hc
    -- a place that may be written may be read, and the way there is the same
    have hr : place c y p .r = some (e, T) := by
      simp only [place] at hw ⊢
      split at hw <;> try cases hw
      split at hw <;> try cases hw
      split at hw <;> simp_all
    obtain ⟨P, L, q1, hy, hs, hP, _, _, q7, _⟩ := access_ok I hr
    obtain ⟨P', _, _, _, _, hP', hm, _⟩ := access_ok I hw
    rw [hP] at hP'; cases hP'
    obtain ⟨b, hb, hl⟩ := landed I hy hs hP (List.mem_map.2 ⟨.star, h3, rfl⟩) (hm rfl) (place_reach hr)
    simp only [settled, List.all_eq_true] at hq
    obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 (I.src y e b hy hs (List.mem_filter.1 hb).1).2
    have fs : ∀ {a g}, a ∈ slots c e T → c a.1.1 = some g → g.spoiled = false := by
      intro a g ha hg; have := hq a ha; rw [hg] at this; simpa using this
    have H := (held_fine (B := behind c e T) I hr ct hy hs hP q7 hl.symm hf (fs hb hf)
      (fun a ha => List.mem_flatMap.2 ⟨b, hb, by rw [hf]; exact ha⟩)
      (fun a ha => by
        obtain ⟨d, hd, ha⟩ := List.mem_flatMap.1 ha
        split at ha
        · rename_i g hg; exact ⟨_, g, hg, fs hd hg, ha⟩
        · cases ha)).trim
    obtain ⟨s', m1, m2⟩ := give (inv_access I q7) H h
    simpa only [Good, step, q1, bind, Res.bind, m1] using m2
  all_goals exact step_sound I h

def checkAllF (c : Env) : List Stmt → Option Env
  | [] => some c
  | q :: p => (checkF c q).bind (checkAllF · p)

theorem runF_sound {p : List Stmt} : ∀ {c s c'}, Inv c s → checkAllF c p = some c' → Good c' (run s p) := by
  induction p with
  | nil => intro c s c' I h; simp [checkAllF] at h; subst h; exact I
  | cons q p ih =>
    intro c s c' I h
    simp only [checkAllF, Option.bind_eq_some_iff] at h
    obtain ⟨c1, h1, h2⟩ := h
    have := stepF_sound I h1
    simp only [run]
    cases hs : step s q with
    | ok s1 => rw [hs] at this; exact ih this h2
    | trap => trivial
    | stuck => rw [hs] at this; exact this.elim

/-- **A program that the finer checker accepts never gets stuck.** -/
theorem soundF {p : List Stmt} {c} (h : checkAllF .empty p = some c) : run .empty p ≠ .stuck := by
  have := runF_sound inv_empty h
  intro hs
  rw [hs] at this; exact this

/-! ## Both sides of the line -/

def okF (p : List Stmt) : Bool := (checkAllF .empty p).isSome && match run .empty p with | .ok _ => true | _ => false
def badF (p : List Stmt) : Bool := (checkAllF .empty p).isNone && match run .empty p with | .stuck => true | _ => false

/-- `0` and `1` are integers, `2` is a view of `0`, `3` of `1`, `4` is both, and `5` is a `MutSpan` of that. -/
def two : List Stmt := [.int 0, .int 1, .borrow 2 .r 0 [], .borrow 3 .r 1 [], .pair 4 2 3, .borrow 5 .w 4 []]
/-- `let t = copy p[0]; let u = copy p[1]; p[0] = u; p[1] = t`: as in a sort. -/
def swap : List Stmt := two ++ [.copy 6 5 [.star, .fst], .copy 7 5 [.star, .snd], .store 5 [.star, .fst] 7, .store 5 [.star, .snd] 6]
example : (checkAll .empty swap).isNone && okF swap := by decide
/-- And both may be used after, through `p` and then without it. -/
example : okF (swap ++ [.use .r 5 [.star, .fst, .star], .use .r 4 [.snd, .star]]) := by decide
/-- The slots still hold both integers: neither may change while they are used. -/
example : badF (swap ++ [.use .w 0 [], .use .r 4 [.snd, .star]]) := by decide
/-- What is known of the slots has gained nothing: `4` is made from `0` and `1`, as before. -/
example : ((checkAllF .empty swap).bind (· 4)).any (fun e => e.bound.all fun b => b.1.1 == 0 || b.1.1 == 1) := by decide
/-- What was copied may be used when `p` and the slots are gone, and not when what it views has changed. -/
def kept (last : List Stmt) : List Stmt := two ++ [.copy 6 5 [.star, .fst], .drop 5, .drop 4] ++ last ++ [.use .r 6 [.star]]
example : (checkAll .empty (kept [])).isNone && okF (kept []) && badF (kept [.use .w 0 []]) := by decide
/-- A cursor: `let t = copy p[]; p[] = t[]`, where the new view is made through the old one. -/
def cursor : List Stmt := [.int 0, .borrow 1 .r 0 [], .borrow 2 .w 1 [], .copy 3 2 [.star], .borrow 4 .r 3 [.star],
  .store 2 [.star] 4, .use .r 2 [.star, .star], .use .r 1 [.star]]
example : (checkAll .empty cursor).isNone && okF cursor := by decide
/-- Two `MutSpan`s deep. -/
def deep : List Stmt := [.int 0, .borrow 1 .r 0 [], .borrow 2 .w 1 [], .borrow 3 .w 2 [], .copy 4 3 [.star, .star],
  .store 3 [.star, .star] 4, .use .r 3 [.star, .star, .star], .use .r 1 [.star]]
example : (checkAll .empty deep).isNone && okF deep := by decide
/-- A view of the slot itself is still refused: `p[1] = Span.of(p[0])`. -/
def selfish : List Stmt := [.int 0, .int 1, .borrow 2 .r 1 [], .pair 3 0 2, .borrow 4 .w 3 [], .borrow 5 .r 4 [.star, .fst],
  .store 4 [.star, .snd] 5, .use .w 4 [.star, .fst], .use .r 4 [.star, .snd, .star]]
example : badF selfish := by decide

end Vestra.Stores.Fine

#print axioms Vestra.Stores.Fine.soundF
