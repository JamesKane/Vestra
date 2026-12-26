import Vestra.Stores
/-
The proof for `Vestra/Stores.lean`, first part: the invariant, and accesses. The other
parts are StoresMove (taking a value out, giving it to a variable), StoresSteps (the
statements that do not write), StoresCopy, StoresBorrow, StoresPut (a write through a
place) and StoresSound (`take`, `put`, `store`, and the theorem `sound`).
-/
namespace Vestra.Stores
open Vestra (Mode conflict)

/-! ## Points: what a variable reaches -/

/-- A place reached from a variable. A path here also enters optionals: 0 and 1 into a
pair, 2 into an optional, 3 through a view. -/
structure Pt where
  loc : Loc
  thr : List Nat                 -- the ids it is reached through
  last : Option Nat              -- the last view on the way
  m : Mode                       -- whether every view on the way may write
  v : Val

def next (s : St) (P : Pt) : Nat → Option Pt
  | 0 => match P.v with
    | .pair a _ => some { P with loc := (P.loc.1, P.loc.2 ++ [0]), v := a }
    | _ => none
  | 1 => match P.v with
    | .pair _ b => some { P with loc := (P.loc.1, P.loc.2 ++ [1]), v := b }
    | _ => none
  | 2 => match P.v with
    | .some_ a => some { P with loc := (P.loc.1, P.loc.2 ++ [2]), v := a }
    | _ => none
  | 3 => match P.v with
    | .view t a => (s.get t.loc).map fun w => ⟨t.loc, a, some t.id, Mode.min P.m t.mode, w⟩
    | _ => none
  | _ => none

def follow (s : St) (P : Pt) : List Nat → Option Pt
  | [] => some P
  | n :: r => (next s P n).bind (follow s · r)

def pt (s : St) (x : Var) (r : List Nat) : Option Pt :=
  (s.store x).bind fun v => follow s ⟨(x, []), [], none, .w, v⟩ r

def Step.num : Step → Nat | .fst => 0 | .snd => 1 | .star => 3
def emb (p : Path) : List Nat := p.map Step.num

def Ty.reach : Ty → List Nat → Option Ty
  | t, [] => some t
  | .pair a _, 0 :: p => a.reach p
  | .pair _ b, 1 :: p => b.reach p
  | .opt t, 2 :: p => t.reach p
  | .view _ t, 3 :: p => t.reach p
  | _, _ => none

def Fits : Ty → Val → Prop
  | .code g, .code h => g = h
  | .int, .int | .lin, .lin | .pair .., .pair .. | .opt _, .nil | .opt _, .some_ _ => True
  | .view m _, .view t _ => m = t.mode
  | _, _ => False

/-! ## The invariant -/

/-- One path leads to or through the other. -/
def Along (p q : List Nat) : Prop := p <+: q ∨ q <+: p
def Near (l m : Loc) : Prop := l.1 = m.1 ∧ Along l.2 m.2

/-- `e` holds a place of `x` that lies along `p`, as `k`; at or above `p` if `up`. -/
def Names (e : Ent) (x : Var) (p : List Nat) (k : Mode) (up : Prop) : Prop :=
  ∃ q j, ((x, q), j) ∈ e.bound ∧ Along (emb q) p ∧ (k = .w → j = .w) ∧ (up → emb q <+: p)

/-- The way `p` from `x` passes the storage `l`. -/
def At (s : St) (x : Var) (p : List Nat) (l : Loc) : Prop :=
  ∃ p' P', p' <+: p ∧ pt s x p' = some P' ∧ P'.loc = l

/-- What `Q`, reached from a variable known as `f`, was made from: the place `p` of `x`. -/
def Made (s : St) (f : Ent) (Q : Pt) (x : Var) (p : List Nat) (P : Pt) : Prop :=
  Names f x p Q.m (Q.loc.2 <+: P.loc.2) ∧ (∀ i, P.last = some i → i ∈ Q.thr) ∧
    (Q.loc.2 <+: P.loc.2 → At s x p Q.loc ∧ (Q.m = .w → P.m = .w))

/-- The invariant speaks of what an unspoiled variable reaches, and of the storage of any. -/
def Seen (e : Ent) (p : List Nat) : Prop := e.spoiled = false ∨ 3 ∉ p

structure Inv (c : Env) (s : St) : Prop where
  dom : ∀ x, (c x).isSome = (s.store x).isSome
  typed : ∀ x e p P, c x = some e → Seen e p → pt s x p = some P →
    ∃ t, e.ty.reach p = some t ∧ Fits t P.v
  live : ∀ x e p P t a, c x = some e → e.spoiled = false → pt s x p = some P → P.v = .view t a →
    t ∈ s.live ∧ t.id ∈ a ∧ (s.get t.loc).isSome
  /-- Two variables that reach overlapping storage, one of them to write. -/
  rel : ∀ x y e f p q P Q, x ≠ y → c x = some e → c y = some f → Seen e p → Seen f q →
    pt s x p = some P → pt s y q = some Q → Near P.loc Q.loc → conflict P.m Q.m = true →
    Made s f Q x p P ∨ Made s e P y q Q
  /-- Two ways within one variable that part do not conflict. -/
  apart : ∀ x e p q P Q, c x = some e → e.spoiled = false → pt s x p = some P → pt s x q = some Q →
    Near P.loc Q.loc → conflict P.m Q.m = true → Along p q
  /-- Nothing views itself. -/
  noloop : ∀ x e p q P Q, c x = some e → e.spoiled = false → pt s x p = some P → pt s x (p ++ q) = some Q →
    Near P.loc Q.loc → 3 ∉ q
  /-- Reading ends a borrow that may write, unless the reader came through it. -/
  reads : ∀ x y e f p q P Q t a, c x = some e → c y = some f → Seen e p → f.spoiled = false →
    pt s x p = some P → pt s y q = some Q → Q.v = .view t a → t.mode = .w → Near P.loc t.loc →
    t.id ∈ P.thr ∨ (x ≠ y ∧ Names f x p .w (t.loc.2 <+: P.loc.2))
  nils : ∀ x e n P, c x = some e → n ∈ e.nils → Seen e (emb n) → pt s x (emb n) = some P → P.v = .nil
  /-- The type of a variable is the type of its storage, whichever way it is reached. -/
  home : ∀ x e p P, c x = some e → Seen e p → pt s x p = some P →
    ∃ h, c P.loc.1 = some h ∧ h.ty.reach P.loc.2 = e.ty.reach p
  /-- No view may write what is known to be nil. -/
  nilw : ∀ x y e f n, x ≠ y → c x = some e → c y = some f → f.spoiled = false → n ∈ e.nils →
    ¬ Names f x (emb n) .w False
  /-- A variable holds views of others, and they are there. -/
  src : ∀ x e b, c x = some e → e.spoiled = false → b ∈ e.bound → b.1.1 ≠ x ∧ (c b.1.1).isSome

theorem inv_empty : Inv .empty .empty := by
  constructor <;> intros <;> simp_all [Env.empty, St.empty]

/-! ## Lemmas on points -/

theorem follow_append (s : St) (p q : List Nat) : ∀ P, follow s P (p ++ q) = (follow s P p).bind (follow s · q) := by
  induction p with
  | nil => intro P; rfl
  | cons n p ih =>
    intro P
    simp only [List.cons_append, follow]
    cases next s P n <;> simp [ih]

theorem pt_append {s : St} {x p q} : pt s x (p ++ q) = (pt s x p).bind (follow s · q) := by
  unfold pt; cases s.store x <;> simp [follow_append]

theorem get_append (v : Val) (p q : List Nat) : v.get (p ++ q) = (v.get p).bind (·.get q) := by
  induction p generalizing v with
  | nil => simp [Val.get]
  | cons n p ih =>
    match v, n with
    | .pair a _, 0 => simpa [Val.get] using ih a
    | .pair _ b, 1 => simpa [Val.get] using ih b
    | .some_ a, 2 => simpa [Val.get] using ih a
    | .int, _ | .lin, _ | .code _, _ | .nil, _ | .view .., _ => simp [Val.get]
    | .pair .., n + 2 => simp [Val.get]
    | .some_ _, 0 | .some_ _, 1 | .some_ _, n + 3 => simp [Val.get]

theorem next_get {s : St} {P Q n} (h : next s P n = some Q) (g : s.get P.loc = some P.v) :
    s.get Q.loc = some Q.v := by
  have ext : ∀ k w, P.v.get [k] = some w → s.get (P.loc.1, P.loc.2 ++ [k]) = some w := by
    intro k w hw
    simp only [St.get] at g ⊢
    cases hs : s.store P.loc.1 with
    | none => simp [hs] at g
    | some u =>
      simp only [hs, Option.bind_some] at g ⊢
      rw [get_append, g]; simpa using hw
  match n with
  | 0 | 1 | 2 =>
    simp only [next] at h
    split at h <;> simp at h
    subst h
    rename_i hv
    exact ext _ _ (by simp [hv, Val.get])
  | 3 =>
    simp only [next] at h
    split at h <;> simp at h
    obtain ⟨w, hw, rfl⟩ := h
    exact hw
  | n + 4 => simp [next] at h

theorem follow_get {s : St} {p} : ∀ {P Q}, follow s P p = some Q → s.get P.loc = some P.v →
    s.get Q.loc = some Q.v := by
  induction p with
  | nil => intro P Q h g; simp [follow] at h; subst h; exact g
  | cons n p ih =>
    intro P Q h g
    simp only [follow, Option.bind_eq_some_iff] at h
    obtain ⟨R, h1, h2⟩ := h
    exact ih h2 (next_get h1 g)

theorem pt_get {s : St} {x p P} (h : pt s x p = some P) : s.get P.loc = some P.v := by
  simp only [pt, Option.bind_eq_some_iff] at h
  obtain ⟨v, h1, h2⟩ := h
  exact follow_get h2 (by simp [St.get, h1, Val.get])

/-- Without a view on the way, a point is reached through the same views. -/
theorem follow_flat {s : St} {p} : ∀ {P Q}, follow s P p = some Q → 3 ∉ p → Q.thr = P.thr := by
  induction p with
  | nil => intro P Q h _; simp [follow] at h; rw [h]
  | cons n p ih =>
    intro P Q h h3
    simp only [follow, Option.bind_eq_some_iff] at h
    obtain ⟨R, h1, h2⟩ := h
    simp at h3
    rw [ih h2 h3.2]
    match n with
    | 0 | 1 | 2 =>
      simp only [next] at h1
      split at h1 <;> simp at h1
      rw [← h1]
    | 3 => exact absurd rfl h3.1
    | n + 4 => simp [next] at h1

theorem emb_append (p q : Path) : emb (p ++ q) = emb p ++ emb q := by simp [emb]

theorem reach_append (p q : List Nat) : ∀ t : Ty, t.reach (p ++ q) = (t.reach p).bind (·.reach q) := by
  induction p with
  | nil => intro t; cases t <;> simp [Ty.reach]
  | cons n p ih =>
    intro t
    match t, n with
    | .pair a b, 0 => simpa [Ty.reach] using ih a
    | .pair a b, 1 => simpa [Ty.reach] using ih b
    | .opt a, 2 => simpa [Ty.reach] using ih a
    | .view m a, 3 => simpa [Ty.reach] using ih a
    | .int, _ | .lin, _ | .code _, _ | .obj .., _ => simp [Ty.reach]
    | .pair .., n + 2 => simp [Ty.reach]
    | .opt _, 0 | .opt _, 1 | .opt _, n + 3 => simp [Ty.reach]
    | .view .., 0 | .view .., 1 | .view .., 2 | .view .., n + 4 => simp [Ty.reach]

theorem min_assoc (a b c : Mode) : Mode.min (Mode.min a b) c = Mode.min a (Mode.min b c) := by
  cases a <;> rfl
theorem min_w (a : Mode) : Mode.min a .w = a := by cases a <;> rfl

theorem near_iff {l m : Loc} : near l m = true ↔ Near l m := by
  simp [near, Near, Along, List.isPrefixOf_iff_prefix]

theorem mem_touch {L : List Tag} {l thr k u} :
    u ∈ touch L l thr k ↔ u ∈ L ∧ (Near u.loc l → conflict k u.mode = true → u.id ∈ thr) := by
  simp only [touch, List.mem_filter, ← near_iff]
  by_cases h1 : near u.loc l = true <;> by_cases h2 : conflict k u.mode = true <;>
    by_cases h3 : u.id ∈ thr <;> simp_all

theorem Near.symm {l m : Loc} (h : Near l m) : Near m l := ⟨h.1.symm, h.2.symm⟩

theorem emb_prefix {p q : Path} : emb p <+: emb q ↔ p <+: q := by
  constructor
  · induction p generalizing q with
    | nil => intro _; exact List.nil_prefix
    | cons a p ih =>
      cases q with
      | nil => intro h; simp [emb] at h
      | cons b q =>
        intro h
        simp only [emb, List.map_cons, List.cons_prefix_cons] at h ⊢
        refine ⟨?_, ih h.2⟩
        have := h.1
        cases a <;> cases b <;> simp_all [Step.num]
  · intro h; exact h.map _

theorem overlap_iff {p q : Path} : overlap p q = true ↔ Along (emb p) (emb q) := by
  simp [overlap, Along, List.isPrefixOf_iff_prefix, emb_prefix]

theorem not_hit {e : Ent} {x p k m up} (h : hit e x p k = false) (hn : Names e x (emb p) m up) :
    conflict k m = false := by
  obtain ⟨q, j, hj, ho, hm, _⟩ := hn
  simp only [hit, List.any_eq_false] at h
  have := h _ hj
  simp [overlap_iff.2 ho] at this
  cases k <;> cases m <;> cases j <;> simp_all [conflict]

/-! ## An access -/

/-- A borrow that some variable still needs after the access of `y.p` as `k`: one that `y`
reaches itself, or a variable that the access does not spoil. -/
def Needed (c : Env) (s : St) (y : Var) (p : Path) (k : Mode) (t : Tag) : Prop :=
  ∃ z f q Q a, c z = some f ∧ f.spoiled = false ∧ (z = y ∨ hit f y p k = false) ∧ pt s z q = some Q ∧ Q.v = .view t a

variable {c : Env} {s : St}

/-- Reading a view on the way to `y.p` ends no borrow that is still needed. -/
theorem way_keeps (I : Inv c s) {y e p k t r P t' a'} (hy : c y = some e) (hs : e.spoiled = false)
    (hP : pt s y r = some P) (hr : r <+: emb p) (hv : P.v = .view t' a')
    (hn : Needed c s y p k t) (hl : Near t.loc P.loc) (hc : conflict .r t.mode = true) : t.id ∈ P.thr := by
  obtain ⟨z, f, q, Q, a, hz, hf, nh, hQ, hQv⟩ := hn
  have hw : t.mode = .w := by cases h : t.mode <;> simp_all [conflict]
  rcases I.reads y z e f r q P Q t a hy hz (.inl hs) hf hP hQ hQv hw hl.symm with h | ⟨hne, h⟩
  · exact h
  · replace nh := nh.resolve_left (Ne.symm hne)
    -- the storage of `t` is there, and there is nothing inside a view
    have hsome := (I.live z f q Q t a hz hf hQ hQv).2.2
    have hup : t.loc.2 <+: P.loc.2 := by
      rcases hl.2 with h | h
      · exact h
      · obtain ⟨w, hw⟩ := h
        have hg := pt_get hP
        simp only [St.get] at hg hsome
        rw [hl.1, ← hw] at hsome
        cases hst : s.store P.loc.1 with
        | none => simp [hst] at hg
        | some u =>
          simp only [hst, Option.bind_some] at hg hsome
          rw [get_append, hg, hv] at hsome
          cases w with
          | nil => simp at hw; rw [hw]; exact List.prefix_rfl
          | cons => simp [Val.get] at hsome
    obtain ⟨ρ, j, hj, _, hjw, hρ⟩ := h
    have hn : Names f y (emb p) .w False := ⟨ρ, j, hj, .inl ((hρ hup).trans hr), hjw, False.elim⟩
    have := not_hit nh hn
    cases k <;> simp [conflict] at this

/-- The access at the end of the way ends no borrow that is still needed. -/
theorem end_keeps (I : Inv c s) {y e p k t P} (hy : c y = some e) (hs : e.spoiled = false)
    (hP : pt s y (emb p) = some P) (hk : k = .w → P.m = .w)
    (hn : Needed c s y p k t) (hl : Near t.loc P.loc) (hc : conflict k t.mode = true) : t.id ∈ P.thr := by
  obtain ⟨z, f, q, Q, a, hz, hf, nh, hQ, hQv⟩ := hn
  obtain ⟨_, hid, hsome⟩ := I.live z f q Q t a hz hf hQ hQv
  cases k with
  | r =>
    have hw : t.mode = .w := by cases h : t.mode <;> simp_all [conflict]
    rcases I.reads y z e f _ q P Q t a hy hz (.inl hs) hf hP hQ hQv hw hl.symm with h | ⟨hne, h⟩
    · exact h
    · have := not_hit (nh.resolve_left (Ne.symm hne)) h
      simp [conflict] at this
  | w =>
    -- the point that the view leads to
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hsome
    have hR : pt s z (q ++ [3]) = some ⟨t.loc, a, some t.id, Mode.min Q.m t.mode, w⟩ := by
      rw [pt_append, hQ]; simp [follow, next, hQv, hw]
    have hcf : conflict P.m (Mode.min Q.m t.mode) = true := by rw [hk rfl]; rfl
    by_cases hzy : y = z
    · subst hzy
      rw [hy] at hz; cases hz
      have thr_eq : ∀ {u R}, emb p = q ++ [3] ++ u → 3 ∉ u → R = P → t.id ∈ R.thr := by
        intro u R hu h3 hR'
        subst hR'
        have h := hP
        rw [hu, pt_append, hR, Option.bind_some] at h
        rw [follow_flat h h3]; exact hid
      rcases I.apart y e _ _ P _ hy hs hP hR hl.symm hcf with ⟨u, hu⟩ | ⟨u, hu⟩
      · have h3 := I.noloop y e _ u P _ hy hs hP (hu ▸ hR) hl.symm
        have : u = [] := by
          rcases List.eq_nil_or_concat u with h | ⟨u', b, rfl⟩
          · exact h
          · have h := congrArg List.getLast? hu
            simp at h
            exact absurd (by simp [h]) h3
        subst this
        exact thr_eq (u := []) (by simpa using hu) (by simp) rfl
      · have h3 := I.noloop y e _ u _ P hy hs hR (hu ▸ hP) hl
        exact thr_eq hu.symm h3 rfl
    · rcases I.rel y z e f _ _ P _ hzy hy hz (.inl hs) (.inl hf) hP hR hl.symm hcf with ⟨h, _⟩ | ⟨_, h⟩
      · have := not_hit (nh.resolve_left (Ne.symm hzy)) h
        simp [conflict] at this
      · exact h.1 _ rfl

theorem walk_ok (I : Inv c s) {y e p k} (hy : c y = some e) (hs : e.spoiled = false) (u : Path) :
    ∀ {r P T T' m' L}, emb p = r ++ emb u → pt s y r = some P → e.ty.reach r = some T → Fits T P.v →
      T.at_ u = some (T', m') → (∀ t, Needed c s y p k t → t ∈ L) →
      ∃ Q L', walk s P.loc P.thr P.m u L = some (Q.loc, Q.thr, Q.m, L') ∧ pt s y (emb p) = some Q ∧
        Q.m = Mode.min P.m m' ∧ Fits T' Q.v ∧ (∀ t, Needed c s y p k t → t ∈ L') ∧ ∀ t ∈ L', t ∈ L := by
  induction u with
  | nil =>
    intro r P T T' m' L hr hP _ hf hT hL
    simp [Ty.at_] at hT
    obtain ⟨rfl, rfl⟩ := hT
    refine ⟨P, L, rfl, ?_, (min_w _).symm, hf, hL, fun _ h => h⟩
    rw [hr]; simpa [emb] using hP
  | cons a u ih =>
    intro r P T T' m' L hr hP hty hf hT hL
    have hr' : emb p = (r ++ [a.num]) ++ emb u := by rw [hr]; simp [emb]
    -- the next point, its type, and what is left of the borrows
    have go : ∀ {N U m'' L''}, next s P a.num = some N → U.at_ u = some (T', m'') →
        T.reach [a.num] = some U → (∀ t, Needed c s y p k t → t ∈ L'') →
        walk s P.loc P.thr P.m (a :: u) L = walk s N.loc N.thr N.m u L'' →
        Mode.min N.m m'' = Mode.min P.m m' → (∀ t ∈ L'', t ∈ L) →
        ∃ Q L', walk s P.loc P.thr P.m (a :: u) L = some (Q.loc, Q.thr, Q.m, L') ∧ pt s y (emb p) = some Q ∧
          Q.m = Mode.min P.m m' ∧ Fits T' Q.v ∧ (∀ t, Needed c s y p k t → t ∈ L') ∧ ∀ t ∈ L', t ∈ L := by
      intro N U m'' L'' hN hU hTU hL'' hw hm hsub
      have hPN : pt s y (r ++ [a.num]) = some N := by rw [pt_append, hP]; simp [follow, hN]
      have htN : e.ty.reach (r ++ [a.num]) = some U := by rw [reach_append, hty]; simpa using hTU
      obtain ⟨U', h1, h2⟩ := I.typed y e _ N hy (.inl hs) hPN
      rw [htN] at h1; cases h1
      obtain ⟨Q, L', q1, q2, q3, q4, q5, q6⟩ := ih hr' hPN htN h2 hU hL''
      exact ⟨Q, L', hw.trans q1, q2, q3.trans hm, q4, q5, fun t h => hsub t (q6 t h)⟩
    cases a with
    | fst =>
      cases T <;> simp [Ty.at_] at hT
      rename_i A B
      cases hv : P.v <;> simp [hv, Fits] at hf
      exact go (N := { P with loc := (P.loc.1, P.loc.2 ++ [0]), v := _ }) (by simp [next, Step.num, hv]; rfl) hT
        (by simp [Ty.reach, Step.num]) hL rfl rfl (fun _ h => h)
    | snd =>
      cases T <;> simp [Ty.at_] at hT
      rename_i A B
      cases hv : P.v <;> simp [hv, Fits] at hf
      exact go (N := { P with loc := (P.loc.1, P.loc.2 ++ [1]), v := _ }) (by simp [next, Step.num, hv]; rfl) hT
        (by simp [Ty.reach, Step.num]) hL rfl rfl (fun _ h => h)
    | star =>
      cases T <;> simp [Ty.at_] at hT
      rename_i m A
      obtain ⟨m'', B, hT, rfl, rfl⟩ := hT
      cases hv : P.v <;> simp [hv, Fits] at hf
      rename_i t b
      subst hf
      obtain ⟨_, _, hsome⟩ := I.live y e r P t b hy hs hP hv
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hsome
      have keep : ∀ t, Needed c s y p k t → t ∈ touch L P.loc P.thr .r := fun t hn =>
        mem_touch.2 ⟨hL t hn, fun hl hc => way_keeps I hy hs hP ⟨_, hr.symm⟩ hv hn hl hc⟩
      have hmem : t ∈ touch L P.loc P.thr .r := keep t ⟨y, e, r, P, b, hy, hs, .inl rfl, hP, hv⟩
      exact go (N := ⟨t.loc, b, some t.id, Mode.min P.m t.mode, w⟩) (by simp [next, Step.num, hv, hw]) hT
        (by simp [Ty.reach, Step.num]) keep (by simp only [walk, pt_get hP, hv]; rw [ite_eq_left hmem])
        (min_assoc _ _ _) (fun _ h => (mem_touch.1 h).1)

/-- **An access that the checker allows does not get stuck**, and ends no borrow that is
still needed. -/
theorem access_ok (I : Inv c s) {y p k e T} (h : place c y p k = some (e, T)) :
    ∃ P L, at_ s y p k = .ok ({ s with live := L }, P.loc, P.thr, P.v) ∧ c y = some e ∧
      e.spoiled = false ∧ pt s y (emb p) = some P ∧ (k = .w → P.m = .w) ∧ Fits T P.v ∧
      (∀ t, Needed c s y p k t → t ∈ L) ∧ ∀ t ∈ L, t ∈ s.live := by
  simp only [place] at h
  split at h <;> try simp at h
  rename_i e' hy
  split at h <;> try simp at h
  rename_i T' m hT
  obtain ⟨⟨hs, hk⟩, rfl, rfl⟩ := h
  have hd := I.dom y
  rw [hy] at hd
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hd.symm
  have hP : pt s y [] = some ⟨(y, []), [], none, .w, v⟩ := by simp [pt, hv, follow]
  obtain ⟨T0, h1, h2⟩ := I.typed y _ [] _ hy (.inl hs) hP
  simp [Ty.reach] at h1
  subst h1
  obtain ⟨Q, L, q1, q2, q3, q4, q5, q6⟩ := walk_ok I (p := p) (k := k) hy hs p (r := []) (by simp) hP
    (by simp [Ty.reach]) h2 hT
    (L := s.live) (by
      intro t hn
      obtain ⟨z, f, q, Q, a, h1, h2, _, h4, h5⟩ := hn
      exact (I.live z f q Q t a h1 h2 h4 h5).1)
  have hkm : k = .w → Q.m = .w := by
    intro h; subst h; rw [q3]
    cases m
    · exact absurd rfl (hk rfl)
    · rfl
  refine ⟨Q, touch L Q.loc Q.thr k, ?_, hy, hs, q2, hkm, q4, fun t hn => mem_touch.2 ⟨q5 t hn, fun hl hc =>
    end_keeps I hy hs q2 hkm hn hl hc⟩, fun t h => q6 t (mem_touch.1 h).1⟩
  simp only [at_, q1, pt_get q2]
  rw [ite_eq_right]
  intro ⟨h1, h2⟩
  rw [hkm h1] at h2; cases h2

/-- The points of a variable depend on the storage alone. -/
theorem pt_live {L n x p} : pt { s with live := L, next := n } x p = pt s x p := by
  have : ∀ (p : List Nat) P, follow { s with live := L, next := n } P p = follow s P p := by
    intro p
    induction p with
    | nil => intro P; rfl
    | cons a p ih =>
      intro P
      have : next { s with live := L, next := n } P a = next s P a := by
        match a with
        | 0 | 1 | 2 | 3 => rfl
        | a + 4 => rfl
      simp only [follow, this]
      cases next s P a <;> simp [ih]
  simp only [pt]
  cases s.store x <;> simp [this]

theorem access_inv {x p k y f} (h : access c x p k y = some f) :
    ∃ e, c y = some e ∧ f.ty = e.ty ∧ f.bound = e.bound ∧
      (f.spoiled = false → e.spoiled = false ∧ hit e x p k = false) ∧ ∀ n ∈ f.nils, n ∈ e.nils := by
  simp only [access, Option.map_eq_some_iff] at h
  obtain ⟨e, h1, rfl⟩ := h
  refine ⟨e, h1, rfl, rfl, by simp, ?_⟩
  intro n hn
  simp only at hn
  split at hn
  · exact (List.mem_filter.1 hn).1
  · exact hn

/-- An access, where the variable itself may stay as it was. -/
theorem inv_acc (I : Inv c s) {c1 : Env} {y p k L n}
    (dom : ∀ x, (c1 x).isSome = (c x).isSome)
    (old : ∀ x f, c1 x = some f → ∃ e, c x = some e ∧ f.ty = e.ty ∧ f.bound = e.bound ∧
      (f.spoiled = false → e.spoiled = false ∧ (x = y ∨ hit e y p k = false)) ∧ ∀ n ∈ f.nils, n ∈ e.nils)
    (keep : ∀ t, Needed c s y p k t → t ∈ L) : Inv c1 { s with live := L, next := n } := by
  have seen : ∀ {x f q}, c1 x = some f → Seen f q →
      ∃ e, c x = some e ∧ f.ty = e.ty ∧ f.bound = e.bound ∧ Seen e q ∧ (∀ n ∈ f.nils, n ∈ e.nils) := by
    intro x f q h hs
    obtain ⟨e, h1, h2, h3, h4, h5⟩ := old x f h
    exact ⟨e, h1, h2, h3, hs.imp (fun h => (h4 h).1) id, h5⟩
  have nm : ∀ {f e : Ent} {x q m up}, f.bound = e.bound → Names e x q m up → Names f x q m up := by
    intro f e x q m up h hn; simpa [Names, h] using hn
  constructor
  · intro x; rw [dom]; exact I.dom x
  · intro x f q P h hs hp
    obtain ⟨e, h1, h2, _, h4, _⟩ := seen h hs
    rw [h2]; exact I.typed x e q P h1 h4 (pt_live ▸ hp)
  · intro x f q P t a h hs hp hv
    obtain ⟨e, h1, _, _, h4, _⟩ := old x f h
    obtain ⟨h5, h6⟩ := h4 hs
    rw [pt_live] at hp
    exact ⟨keep t ⟨x, e, q, P, a, h1, h5, h6, hp, hv⟩, (I.live x e q P t a h1 h5 hp hv).2⟩
  · intro x z f g q r P Q ne h1 h2 s1 s2 p1 p2 hl hc
    obtain ⟨e, e1, _, e3, e4, _⟩ := seen h1 s1
    obtain ⟨e', e1', _, e3', e4', _⟩ := seen h2 s2
    rw [pt_live] at p1 p2
    exact (I.rel x z e e' q r P Q ne e1 e1' e4 e4' p1 p2 hl hc).imp
      (fun ⟨a, b, d⟩ => ⟨nm e3' a, b, by simpa only [At, pt_live] using d⟩)
      (fun ⟨a, b, d⟩ => ⟨nm e3 a, b, by simpa only [At, pt_live] using d⟩)
  · intro x f q r P Q h hs p1 p2
    obtain ⟨e, h1, _, _, h4, _⟩ := old x f h
    rw [pt_live] at p1 p2
    exact I.apart x e q r P Q h1 (h4 hs).1 p1 p2
  · intro x f q r P Q h hs p1 p2
    obtain ⟨e, h1, _, _, h4, _⟩ := old x f h
    rw [pt_live] at p1 p2
    exact I.noloop x e q r P Q h1 (h4 hs).1 p1 p2
  · intro x z f g q r P Q t a h1 h2 s1 s2 p1 p2 hv hw hl
    obtain ⟨e, e1, _, _, e4, _⟩ := seen h1 s1
    obtain ⟨e', e1', _, e3', e4', _⟩ := old z g h2
    rw [pt_live] at p1 p2
    exact (I.reads x z e e' q r P Q t a e1 e1' e4 (e4' s2).1 p1 p2 hv hw hl).imp id
      (fun ⟨a, b⟩ => ⟨a, nm e3' b⟩)
  · intro x f n P h hn hs hp
    obtain ⟨e, h1, _, _, h4, h5⟩ := seen h hs
    rw [pt_live] at hp
    exact I.nils x e n P h1 (h5 n hn) h4 hp
  · intro x f q P h hs hp
    obtain ⟨e, h1, h2, _, h4, _⟩ := seen h hs
    rw [pt_live] at hp
    obtain ⟨g, g1, g2⟩ := I.home x e q P h1 h4 hp
    have := dom P.loc.1
    rw [g1] at this
    obtain ⟨g', hg'⟩ := Option.isSome_iff_exists.1 this
    obtain ⟨g0, k1, k2, _⟩ := old _ _ hg'
    rw [g1] at k1; cases k1
    exact ⟨g', hg', by rw [k2, g2, h2]⟩
  · intro x z f g n ne h1 h2 hs hn hN
    obtain ⟨e, e1, _, _, _, e5⟩ := old x f h1
    obtain ⟨e', e1', _, e3', e4', _⟩ := old z g h2
    exact I.nilw x z e e' n ne e1 e1' (e4' hs).1 (e5 n hn) (by simpa [Names, e3'] using hN)
  · intro x f b h hs hb
    obtain ⟨e, e1, _, e3, e4, _⟩ := old x f h
    rw [dom]
    exact I.src x e b e1 (e4 hs).1 (e3 ▸ hb)

/-- **An access keeps the invariant.** -/
theorem inv_access (I : Inv c s) {y p k L}
    (keep : ∀ t, Needed c s y p k t → t ∈ L) : Inv (access c y p k) { s with live := L } := by
  refine inv_acc (n := s.next) I (by intro x; simp [access]) ?_ keep
  intro x f h
  obtain ⟨e, h1, h2, h3, h4, h5⟩ := access_inv h
  exact ⟨e, h1, h2, h3, fun h => ⟨(h4 h).1, .inr (h4 h).2⟩, h5⟩

/-- Reading or changing an integer anywhere the checker allows. -/
theorem use_sound (I : Inv c s) {c' k y p} (h : check c (.use k y p) = some c') :
    ∃ s', step s (.use k y p) = .ok s' ∧ Inv c' s' := by
  simp only [check, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨e, T⟩, h1, h2⟩ := h
  simp only at h2
  split at h2 <;> simp at h2
  subst h2
  rename_i hT
  obtain ⟨P, L, q1, _, _, _, _, q6, q7, _⟩ := access_ok I h1
  subst hT
  have hv : P.v = .int := by cases hv : P.v <;> simp_all [Fits]
  refine ⟨{ s with live := L }, ?_, inv_access I q7⟩
  simp [step, q1, bind, Res.bind, hv]

end Vestra.Stores

