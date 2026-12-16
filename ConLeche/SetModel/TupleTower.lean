module

public import ConLeche.SetTheory.DefTactic

@[expose] public section

/-!
# The uniform tuple model: unit-terminated pair towers (agent/tuple-model)

The semantic carrier construction for directly-installed structures
(DESIGN.md, "AMENDMENT — the uniform tuple model"): every qualifying
structure's carrier is the **right-nested pair tower with unit
terminator**

    towerSet w ⟨F₀, …, F_{n−1}⟩ = F₀ ⋉ (F₁ ⋉ (… ⋉ (F_{n−1} ⋉ unitSetAt w)))

(each `⋉` a `sigmaSet w`, dependency right-nested along the field
telescope), the constructor is the uniform tupler `mkTower`, and the
semantic projection family is ONE definition depending only on the
index:

    projS i = sfst ∘ ssnd^i        (structure-independent)

The unit terminator is what buys index-only uniformity: with a bare
tail the last field would be read by `ssnd^{n−1}` (no `sfst`), making
the family depend on the arity — i.e. on the structure.  It also
gives the 0/1-field degeneracies for free (`n = 0`: the carrier is
the unit `unitSetAt w`, in the graph regime members exactly `∅ =
mkTower []`; `n = 1`: members are `spair a ∅` and `projS 0 = sfst` is
lawful).  The terminator is `{∅}`/`∅` rather than `{pt}`/`pt` (task
#342 C) so that a carrier never contains the proof point; `∅` is no
pair, so the destructors read it as they read `pt`.

**ProjCoherence by uniform tupling**: the constructor is one
instantiation-independent function with global left inverses
(`kpair_inj` iterated), so the parked study's boundary predicate is
discharged by representation — tier form `mkTower_inj`, proved through
the iota law alone.

**Projections need no zero-ness datum — `pt` is separate from pairs** (user refinement,
2026-09-04): the interface keeps the proof point apart from every
Kuratowski pair (`pt_ne_kpair`, the `Derive/Pt.lean` selection
principle, surfaced as `sfst_pt`/`ssnd_pt`; the task-#109 pt-freshness
battery is the systematic form), so the destructors fix `pt` and
`projS i pt = pt` holds outright.  A `Prop` structure's element
denotes `pt` and its proof fields denote `pt`, so projection-of-`pt`
is the *correct* answer by proof irrelevance — iota and membership
hold with one uniform `projS`, no per-structure variant.  The squash
membership law carries the proof-field premise `PropS` (every field
set a truth value — the levelwise `structSort = 0 → field sort = 0`
bound); that is not a datum on the projection but the per-use
legality the checker's own `infer_proj` Prop restriction discharges.
The two regimes are disjoint by the same separation: graph-regime
members of a nonempty tower are pairs, never `pt` (`pt_ne_kpair`),
squash members are exactly `pt`.

Everything here is over the bare `SetTheory` interface; no syntax, no
environment.  Kernel wiring is out of scope (post-B4; see the DESIGN
handoff record).
-/

namespace ConLeche.SetTheory.Tower

universe u

/-- A dependent field-set telescope over `V`, indexed by its length:
field `i`'s set may depend on the values of fields `0..i−1`. -/
inductive TeleS (V : Type u) : Nat → Type u where
  | nil : TeleS V 0
  | cons {n : Nat} (A : V) (B : V → TeleS V n) : TeleS V (n + 1)

@[reducible] def TeleS.head {V : Type u} {n : Nat} : TeleS V (n + 1) → V
  | .cons A _ => A

@[reducible] def TeleS.tail {V : Type u} {n : Nat} : TeleS V (n + 1) → V → TeleS V n
  | .cons _ B => B

variable {V : Type u} [SetTheory V]

/-- `FitsS T as`: the value list `as` fits the telescope `T` — right
length, each value in its field's set at the earlier values. -/
def FitsS : {n : Nat} → TeleS V n → List V → Prop
  | _, .nil, [] => True
  | _, .nil, _ :: _ => False
  | _, .cons _ _, [] => False
  | _, .cons A B, a :: as => a ∈ˢ A ∧ FitsS (B a) as

/-! ## First-order definability of value telescopes and list-consuming families -/

/-- First-order definability of a `k`-parameterized value telescope of length `n`:
each stage's domain is definable in the `k` outer parameters and all earlier fields. -/
def DefTeleS (k : Nat) : (n : Nat) → ((Fin k → V) → TeleS V n) → Prop
  | 0, _ => True
  | n + 1, T =>
    DefFun k (fun env => (T env).head) ∧
    DefTeleS (k + 1) n (fun v => (T (ftail v)).tail (v 0))

/-- Closed first-order definability of a value telescope `T : TeleS V n`. -/
abbrev HasTele {n : Nat} (T : TeleS V n) : Prop := DefTeleS 0 n (fun _ => T)

/-- First-order definability of a `k`-parameterized `n`-ary list-consuming function `Q env as`. -/
def DefListFun (k : Nat) : (n : Nat) → ((Fin k → V) → List V → V) → Prop
  | 0, Q => DefFun k (fun env => Q env [])
  | n + 1, Q => DefListFun (k + 1) n (fun v as => Q (ftail v) (v 0 :: as))

/-- Closed first-order definability of an `n`-ary list-consuming function `Q : List V → V`. -/
abbrev HasListFun (n : Nat) (Q : List V → V) : Prop := DefListFun 0 n (fun _ => Q)

/-- First-order definability of a `k`-parameterized `n`-ary list-consuming telescope `F env as`. -/
def DefListTeleS (k : Nat) : (n m : Nat) → ((Fin k → V) → List V → TeleS V m) → Prop
  | 0, m, F => DefTeleS k m (fun env => F env [])
  | n + 1, m, F => DefListTeleS (k + 1) n m (fun v as => F (ftail v) (v 0 :: as))

/-- First-order definability of a `k`-parameterized `n`-ary list-consuming predicate `P env as`. -/
def DefListRel (k : Nat) : (n : Nat) → ((Fin k → V) → List V → Prop) → Prop
  | 0, P => DefRel k (fun env => P env [])
  | n + 1, P => DefListRel (k + 1) n (fun v as => P (ftail v) (v 0 :: as))

theorem DefTeleS.congr : ∀ {n k : Nat} {T T' : (Fin k → V) → TeleS V n},
    DefTeleS k n T → (∀ env, T env = T' env) → DefTeleS k n T'
  | 0, _, _, _, _, _ => trivial
  | n + 1, _, _, _, hT, heq =>
    ⟨hT.1.congr fun env => by rw [heq env],
     DefTeleS.congr hT.2 fun v => by rw [heq (ftail v)]⟩

theorem DefTeleS.comp_tuple : ∀ {n k m : Nat} {T : (Fin k → V) → TeleS V n}
    {Gs : Fin k → (Fin m → V) → V},
    DefTeleS k n T → (∀ i, DefFun m (Gs i)) →
    DefTeleS m n (fun env => T (fun i => Gs i env))
  | 0, _, _, _, _, _, _ => trivial
  | n + 1, k, m, T, Gs, hT, hG =>
    ⟨DefFun.comp_tuple hT.1 hG,
     DefTeleS.congr
       (DefTeleS.comp_tuple (n := n) (k := k + 1) (m := m + 1)
         (Gs := fun i v => match i with
           | ⟨0, _⟩ => v 0
           | ⟨j + 1, hj⟩ => Gs ⟨j, Nat.lt_of_succ_lt_succ hj⟩ (ftail v))
         hT.2
         (fun i => match i with
           | ⟨0, _⟩ => DefFun.proj 0
           | ⟨j + 1, hj⟩ => DefFun.comp_tuple (hG ⟨j, Nat.lt_of_succ_lt_succ hj⟩)
               (fun l => DefFun.proj l.succ)))
       fun v => by
         have hft : ftail (fun i : Fin (k + 1) => match i with
             | ⟨0, _⟩ => v 0
             | ⟨j + 1, hj⟩ => Gs ⟨j, Nat.lt_of_succ_lt_succ hj⟩ (ftail v)) =
             fun j => Gs j (ftail v) := by
           funext j; rfl
         rw [hft]; rfl⟩

theorem DefTeleS.at {n k : Nat} {T : (Fin k → V) → TeleS V n}
    (hT : DefTeleS k n T) (env : Fin k → V) : HasTele (T env) :=
  DefTeleS.comp_tuple (m := 0) (Gs := fun i _ => env i) hT (fun i => DefFun.const (env i))

theorem HasTele.step {n : Nat} {A : V} {B : V → TeleS V n}
    (hT : HasTele (.cons A B)) (a : V) : HasTele (B a) :=
  hT.2.at (fcons a Fin.elim0)

@[fo_def] theorem DefTeleS.const {n k : Nat} {T : TeleS V n} (hT : HasTele T) :
    DefTeleS k n (fun _ => T) :=
  DefTeleS.comp_tuple (Gs := fun i _ => i.elim0) hT (fun i => i.elim0)

@[fo_def] theorem DefTeleS.nil {k : Nat} : DefTeleS (V := V) k 0 (fun _ => .nil) := trivial

theorem DefListFun.congr : ∀ {n k : Nat} {Q Q' : (Fin k → V) → List V → V},
    DefListFun k n Q → (∀ env as, as.length = n → Q env as = Q' env as) → DefListFun k n Q'
  | 0, _, _, _, hQ, heq => DefFun.congr hQ fun env => heq env [] rfl
  | n + 1, _, _, _, hQ, heq =>
    DefListFun.congr (n := n) hQ fun v as hl => heq (ftail v) (v 0 :: as) (by simp [hl])

theorem DefListFun.comp_tuple : ∀ {n k m : Nat} {Q : (Fin k → V) → List V → V}
    {Gs : Fin k → (Fin m → V) → V},
    DefListFun k n Q → (∀ i, DefFun m (Gs i)) →
    DefListFun m n (fun env as => Q (fun i => Gs i env) as)
  | 0, _, _, _, _, hQ, hG => DefFun.comp_tuple hQ hG
  | n + 1, k, m, Q, Gs, hQ, hG =>
    DefListFun.congr (n := n) (k := m + 1)
      (DefListFun.comp_tuple (n := n) (k := k + 1) (m := m + 1)
        (Gs := fun i v => match i with
          | ⟨0, _⟩ => v 0
          | ⟨j + 1, hj⟩ => Gs ⟨j, Nat.lt_of_succ_lt_succ hj⟩ (ftail v))
        hQ
        (fun i => match i with
          | ⟨0, _⟩ => DefFun.proj 0
          | ⟨j + 1, hj⟩ => DefFun.comp_tuple (hG ⟨j, Nat.lt_of_succ_lt_succ hj⟩)
              (fun l => DefFun.proj l.succ)))
      fun v as _ => by
        have hft : ftail (fun i : Fin (k + 1) => match i with
            | ⟨0, _⟩ => v 0
            | ⟨j + 1, hj⟩ => Gs ⟨j, Nat.lt_of_succ_lt_succ hj⟩ (ftail v)) =
            fun j => Gs j (ftail v) := by
          funext j; rfl
        rw [hft]; rfl

theorem DefListFun.at {n k : Nat} {Q : (Fin k → V) → List V → V}
    (hQ : DefListFun k n Q) (env : Fin k → V) : HasListFun n (Q env) :=
  DefListFun.comp_tuple (m := 0) (Gs := fun i _ => env i) hQ (fun i => DefFun.const (env i))

theorem HasListFun.step {n : Nat} {Q : List V → V}
    (hQ : HasListFun (n + 1) Q) (a : V) : HasListFun n (fun as => Q (a :: as)) :=
  DefListFun.at (k := 1) (n := n) hQ (fcons a Fin.elim0)

@[fo_def] theorem DefListFun.const {n k : Nat} {Q : List V → V} (hQ : HasListFun n Q) :
    DefListFun k n (fun _ => Q) :=
  DefListFun.comp_tuple (Gs := fun i _ => i.elim0) hQ (fun i => i.elim0)

@[fo_def] theorem DefListFun.constV : ∀ {k n : Nat} (c : V),
    DefListFun k n (fun _ _ => c)
  | _, 0, c => DefFun.const c
  | k, n + 1, c => DefListFun.constV (k := k + 1) (n := n) c

theorem DefListFun.of_defFun : ∀ {n k : Nat} {F : (Fin k → V) → V},
    DefFun k F → DefListFun k n (fun env _ => F env)
  | 0, _, _, hF => hF
  | n + 1, _, _, hF =>
    DefListFun.of_defFun (n := n) (DefFun.comp_tuple hF (fun i => DefFun.proj i.succ))

theorem DefListFun.of_defList : ∀ {n k : Nat} {Q : (Fin k → V) → List V → V},
    (∀ (m : Nat) (E : (Fin m → V) → Fin k → V) (L : (Fin m → V) → List V),
      (∀ i, DefFun m (fun v => E v i)) → DefList m n L →
      DefFun m (fun v => Q (E v) (L v))) →
    DefListFun k n Q := by
  intro n
  have aux : ∀ (r m k : Nat) (pre : (Fin m → V) → List V) (E : (Fin m → V) → Fin k → V)
      (Q : (Fin k → V) → List V → V),
      (∀ i, DefFun m (fun v => E v i)) →
      DefList m r pre →
      (∀ (p : Nat) (E' : (Fin p → V) → Fin k → V) (L : (Fin p → V) → List V),
        (∀ i, DefFun p (fun v => E' v i)) → DefList p (r + n) L →
        DefFun p (fun v => Q (E' v) (L v))) →
      DefListFun m n (fun env as => Q (E env) (pre env ++ as)) := by
    induction n with
    | zero =>
      intro r m k pre E Q hE hpre hQ
      refine (hQ m E pre hE (by simpa using hpre)).congr fun env => by simp
    | succ n ih =>
      intro r m k pre E Q hE hpre hQ
      show DefListFun (m + 1) n (fun v as => Q (E (ftail v)) (pre (ftail v) ++ (v 0 :: as)))
      have hpre' : DefList (m + 1) (r + 1) (fun v => pre (ftail v) ++ [v 0]) :=
        DefList.append
          ⟨fun v => hpre.length (ftail v),
           fun i hi => DefFun.comp_tuple (hpre.getD i hi) (fun j => DefFun.proj j.succ)⟩
          (DefList.cons (DefFun.proj 0) DefList.nil)
      have hE' : ∀ i, DefFun (m + 1) (fun v => E (ftail v) i) :=
        fun i => DefFun.comp_tuple (hE i) (fun j => DefFun.proj j.succ)
      refine (ih (r + 1) (m + 1) k (fun v => pre (ftail v) ++ [v 0]) (fun v => E (ftail v)) Q
        hE' hpre' (fun p E' L hE'' hL => hQ p E' L hE'' (by rwa [show r + (n + 1) = r + 1 + n by omega]))).congr
        fun v as _ => by simp [List.append_assoc]
  intro k Q hQ
  refine (aux 0 k k (fun _ => []) id Q (fun i => DefFun.proj i) DefList.nil
    (fun p E L hE hL => hQ p E L hE (by simpa using hL))).congr fun env as _ => by simp

theorem DefListFun.apply_defList : ∀ {n k : Nat} {Q : (Fin k → V) → List V → V}
    {L : (Fin k → V) → List V},
    DefListFun k n Q → DefList k n L → DefFun k (fun env => Q env (L env))
  | 0, _, Q, L, hQ, hL => DefFun.congr hQ fun env => by
    cases h : L env with
    | nil => rfl
    | cons a as => have := hL.length env; simp [h] at this
  | n + 1, k, Q, L, hQ, hL => by
    let L' : (Fin k → V) → List V := fun env => (L env).tail
    have hL' : DefList k n L' :=
      ⟨fun env => by have := hL.length env; cases h : L env <;> simp_all [L'],
       fun i hi => (hL.getD (i + 1) (Nat.succ_lt_succ hi)).congr fun env => by
         have := hL.length env
         cases h : L env with
         | nil => simp [h] at this
         | cons a as => simp [L', h]⟩
    have h0 : DefFun k (fun env => (L env).getD 0 empty) := hL.getD 0 (Nat.zero_lt_succ n)
    have hstep : DefListFun k n (fun env as => Q env ((L env).getD 0 empty :: as)) :=
      (DefListFun.comp_tuple (Gs := Fin.cases (fun env => (L env).getD 0 empty) (fun i env => env i))
        hQ (fun i => Fin.cases (motive := fun j => DefFun k (Fin.cases (fun env => (L env).getD 0 empty) (fun i env => env i) j))
          h0 (fun j => DefFun.proj j) i)).congr fun env as _ => by
        have hft : ftail (fun i : Fin (k + 1) =>
            Fin.cases (fun w => (L w).getD 0 empty) (fun j w => w j) i env) = env := by
          funext j; rfl
        rw [hft]; rfl
    refine (DefListFun.apply_defList hstep hL').congr fun env => ?_
    have := hL.length env
    cases h : L env with
    | nil => simp [h] at this
    | cons a as => simp [L', h]

theorem DefListRel.congr : ∀ {n k : Nat} {P P' : (Fin k → V) → List V → Prop},
    DefListRel k n P → (∀ env as, as.length = n → (P env as ↔ P' env as)) → DefListRel k n P'
  | 0, _, _, _, hP, heq => DefRel.congr hP fun env => heq env [] rfl
  | n + 1, _, _, _, hP, heq =>
    DefListRel.congr (n := n) hP fun v as hl => heq (ftail v) (v 0 :: as) (by simp [hl])

theorem DefListRel.of_defList : ∀ {n k : Nat} {P : (Fin k → V) → List V → Prop},
    (∀ (m : Nat) (E : (Fin m → V) → Fin k → V) (L : (Fin m → V) → List V),
      (∀ i, DefFun m (fun v => E v i)) → DefList m n L →
      DefRel m (fun v => P (E v) (L v))) →
    DefListRel k n P := by
  intro n
  have aux : ∀ (r m k : Nat) (pre : (Fin m → V) → List V) (E : (Fin m → V) → Fin k → V)
      (P : (Fin k → V) → List V → Prop),
      (∀ i, DefFun m (fun v => E v i)) →
      DefList m r pre →
      (∀ (p : Nat) (E' : (Fin p → V) → Fin k → V) (L : (Fin p → V) → List V),
        (∀ i, DefFun p (fun v => E' v i)) → DefList p (r + n) L →
        DefRel p (fun v => P (E' v) (L v))) →
      DefListRel m n (fun env as => P (E env) (pre env ++ as)) := by
    induction n with
    | zero =>
      intro r m k pre E P hE hpre hP
      refine (hP m E pre hE (by simpa using hpre)).congr fun env => by simp
    | succ n ih =>
      intro r m k pre E P hE hpre hP
      show DefListRel (m + 1) n (fun v as => P (E (ftail v)) (pre (ftail v) ++ (v 0 :: as)))
      have hpre' : DefList (m + 1) (r + 1) (fun v => pre (ftail v) ++ [v 0]) :=
        DefList.append
          ⟨fun v => hpre.length (ftail v),
           fun i hi => DefFun.comp_tuple (hpre.getD i hi) (fun j => DefFun.proj j.succ)⟩
          (DefList.cons (DefFun.proj 0) DefList.nil)
      have hE' : ∀ i, DefFun (m + 1) (fun v => E (ftail v) i) :=
        fun i => DefFun.comp_tuple (hE i) (fun j => DefFun.proj j.succ)
      refine (ih (r + 1) (m + 1) k (fun v => pre (ftail v) ++ [v 0]) (fun v => E (ftail v)) P
        hE' hpre' (fun p E' L hE'' hL => hP p E' L hE'' (by rwa [show r + (n + 1) = r + 1 + n by omega]))).congr
        fun v as _ => by simp [List.append_assoc]
  intro k P hP
  refine (aux 0 k k (fun _ => []) id P (fun i => DefFun.proj i) DefList.nil
    (fun p E L hE hL => hP p E L hE (by simpa using hL))).congr fun env as _ => by simp

theorem DefRel.fitsS_apply : ∀ {n k : Nat} {T : (Fin k → V) → TeleS V n}
    {L : (Fin k → V) → List V},
    DefTeleS k n T → DefList k n L → DefRel k (fun env => FitsS (T env) (L env))
  | 0, _, T, L, _, hL =>
    (DefRel.true (V := V)).congr fun env => by
      cases hT : T env with
      | nil =>
        cases h : L env with
        | nil => simp [FitsS]
        | cons _ _ => have := hL.length env; simp [h] at this
  | n + 1, k, T, L, hT, hL => by
    let L' : (Fin k → V) → List V := fun env => (L env).tail
    have hL' : DefList k n L' :=
      ⟨fun env => by have := hL.length env; cases h : L env <;> simp_all [L'],
       fun i hi => (hL.getD (i + 1) (Nat.succ_lt_succ hi)).congr fun env => by
         have := hL.length env
         cases h : L env with
         | nil => simp [h] at this
         | cons a as => simp [L', h]⟩
    have h0 : DefFun k (fun env => (L env).getD 0 empty) := hL.getD 0 (Nat.zero_lt_succ n)
    have hT' : DefTeleS k n (fun env => (T env).tail ((L env).getD 0 empty)) :=
      (DefTeleS.comp_tuple (Gs := Fin.cases (fun env => (L env).getD 0 empty) (fun i env => env i))
        hT.2 (fun i => Fin.cases (motive := fun j => DefFun k (Fin.cases (fun env => (L env).getD 0 empty) (fun i env => env i) j))
          h0 (fun j => DefFun.proj j) i)).congr fun env => by
        have hft : ftail (fun i : Fin (k + 1) =>
            Fin.cases (fun w => (L w).getD 0 empty) (fun j w => w j) i env) = env := by
          funext j; rfl
        rw [hft]; rfl
    refine (DefRel.and (DefRel.mem_apply h0 hT.1) (DefRel.fitsS_apply hT' hL')).congr fun env => ?_
    have := hL.length env
    cases h : L env with
    | nil => simp [h] at this
    | cons a as =>
      cases hTe : T env with
      | cons A B => simp [FitsS, L', h, TeleS.head, TeleS.tail]

theorem DefRel.exists_fitsS_and_aux : ∀ {n k : Nat} {T : (Fin k → V) → TeleS V n}
    {P : (Fin k → V) → List V → Prop},
    DefTeleS k n T → DefListRel k n P →
    DefRel k (fun env => ∃ as, FitsS (T env) as ∧ P env as)
  | 0, _, T, P, _, hP => DefRel.congr hP fun env => by
    cases hTe : T env with
    | nil =>
      constructor
      · intro h; exact ⟨[], trivial, h⟩
      · rintro ⟨as, has, hp⟩; cases as with | nil => exact hp | cons => exact has.elim
  | n + 1, k, T, P, hT, hP => by
    have ih := DefRel.exists_fitsS_and_aux (n := n) (k := k + 1) hT.2 hP
    have hstep : DefRel (k + 1) fun v =>
        v 0 ∈ˢ (T (ftail v)).head ∧ ∃ as, FitsS ((T (ftail v)).tail (v 0)) as ∧ P (ftail v) (v 0 :: as) :=
      DefRel.and (DefRel.mem_apply (DefFun.proj 0)
        (DefFun.comp_tuple hT.1 (fun i => DefFun.proj i.succ))) ih
    refine (DefRel.exists_curry (R := fun a env =>
      a ∈ˢ (T env).head ∧ ∃ as, FitsS ((T env).tail a) as ∧ P env (a :: as)) hstep).congr fun env => ?_
    cases hTe : T env with
    | cons A B =>
      constructor
      · rintro ⟨a, ha, as, has, hp⟩
        exact ⟨a :: as, ⟨by simpa [hTe, TeleS.head] using ha, by simpa [hTe, TeleS.tail] using has⟩, hp⟩
      · rintro ⟨as, has, hp⟩
        cases as with
        | nil => exact has.elim
        | cons a as =>
          exact ⟨a, by simpa [hTe, TeleS.head] using has.1, as, by simpa [hTe, TeleS.tail] using has.2, hp⟩

theorem DefRel.exists_fitsS_and {n k : Nat} {T : (Fin k → V) → TeleS V n}
    {P : (Fin k → V) → List V → Prop}
    (hT : DefTeleS k n T)
    (hP : ∀ (m : Nat) (E : (Fin m → V) → Fin k → V) (L : (Fin m → V) → List V),
      (∀ i, DefFun m (fun v => E v i)) → DefList m n L →
      DefRel m (fun v => P (E v) (L v))) :
    DefRel k (fun env => ∃ as, FitsS (T env) as ∧ P env as) :=
  DefRel.exists_fitsS_and_aux hT (DefListRel.of_defList hP)

theorem DefRel.exists_fitsS {n k : Nat} {T : (Fin k → V) → TeleS V n}
    (hT : DefTeleS k n T) :
    DefRel k (fun env => ∃ as, FitsS (T env) as) :=
  (DefRel.exists_fitsS_and hT (fun _ _ _ _ _ => DefRel.true)).congr fun _ =>
    ⟨fun ⟨as, h, _⟩ => ⟨as, h⟩, fun ⟨as, h⟩ => ⟨as, h, trivial⟩⟩

theorem DefRel.forall_fitsS_imp {n k : Nat} {T : (Fin k → V) → TeleS V n}
    {P : (Fin k → V) → List V → Prop}
    (hT : DefTeleS k n T)
    (hP : ∀ (m : Nat) (E : (Fin m → V) → Fin k → V) (L : (Fin m → V) → List V),
      (∀ i, DefFun m (fun v => E v i)) → DefList m n L →
      DefRel m (fun v => P (E v) (L v))) :
    DefRel k (fun env => ∀ as, FitsS (T env) as → P env as) := by
  refine (DefRel.not (DefRel.exists_fitsS_and (P := fun env as => ¬ P env as) hT
    (fun m E L hE hL => DefRel.not (hP m E L hE hL)))).congr fun env => ?_
  constructor
  · intro h as has; exact Classical.byContradiction fun hnp => h ⟨as, has, hnp⟩
  · rintro h ⟨as, has, hnp⟩; exact hnp (h as has)

/-! ## Tuple towers with a terminal set (`towerSetQ`) and with unit terminator (`towerSet`) -/

noncomputable def towerSetQAux (w : Nat) :
    {n : Nat} → (k : Nat) → (T : (Fin k → V) → TeleS V n) →
    (Q : (Fin k → V) → List V → V) →
    DefTeleS k n T → DefListFun k n Q →
    { F : (Fin k → V) → V // DefFun k F }
  | 0, _, _, Q, _, hQ => ⟨fun env => Q env [], hQ⟩
  | _ + 1, k, T, Q, hT, hQ =>
    let tail := towerSetQAux w (k + 1)
      (fun v => (T (ftail v)).tail (v 0))
      (fun v as => Q (ftail v) (v 0 :: as)) hT.2 hQ
    ⟨fun env => sigmaSet w (T env).head (fun a => tail.1 (fcons a env))
       (hasSigmaPairs_of_defFun1 (DefFun.comp_tuple tail.2
         (fun i => Fin.cases (motive := fun j => DefFun 1 (fun v => fcons (v 0) env j))
           (DefFun.proj 0) (fun j => DefFun.const (env j)) i))),
     DefFun.sigmaSet_apply w hT.1 tail.2⟩

/-- **The tuple tower with a terminal set `Q`**: the right-nested `sigmaSet w` over the
telescope, ending in `Q` at the values.  `towerSet w T` is the terminal unit
(`towerSet_eq_towerSetQ`); a payload with a trailing proposition (an index equation) is the
terminal truth value. -/
noncomputable def towerSetQ (w : Nat) {n : Nat} (T : TeleS V n) (Q : List V → V)
    (hT : HasTele T := by fo_def) (hQ : HasListFun n Q := by fo_def) : V :=
  (towerSetQAux w 0 (fun _ => T) (fun _ => Q) hT hQ).1 Fin.elim0

private theorem towerSetQAux_eq_at (w : Nat) :
    ∀ {n k : Nat} {T : (Fin k → V) → TeleS V n} {Q : (Fin k → V) → List V → V}
      (hT : DefTeleS k n T) (hQ : DefListFun k n Q) (env : Fin k → V),
      (towerSetQAux w k T Q hT hQ).1 env = towerSetQ w (T env) (Q env) (hT.at env) (hQ.at env)
  | 0, _, _, _, _, _, _ => rfl
  | n + 1, k, T, Q, hT, hQ, env => by
    show sigmaSet w (T env).head _ _ = sigmaSet w (T env).head _ _
    refine sigma_congr fun a _ => ?_
    have ih := towerSetQAux_eq_at w (n := n) (k := k + 1) hT.2 hQ (fcons a env)
    have ih0 := towerSetQAux_eq_at w (n := n) (k := 1) (hT.at env).2 (hQ.at env) (fcons a Fin.elim0)
    rw [ih, ih0]
    rfl

@[fo_def] theorem DefFun.towerSetQ_apply {w n k : Nat}
    {T : (Fin k → V) → TeleS V n} {Q : (Fin k → V) → List V → V}
    (hT : DefTeleS k n T) (hQ : DefListFun k n Q)
    {hT' : ∀ env, HasTele (T env)} {hQ' : ∀ env, HasListFun n (Q env)} :
    DefFun k fun env => towerSetQ w (T env) (Q env) (hT' env) (hQ' env) :=
  (towerSetQAux w k T Q hT hQ).2.congr fun env => by
    rw [towerSetQAux_eq_at w hT hQ env]

theorem hasSigmaPairs_towerSetQ (w : Nat) {n : Nat} {A : V} {B : V → TeleS V n} {Q : List V → V}
    (hT : HasTele (.cons A B)) (hQ : HasListFun (n + 1) Q) :
    HasSigmaPairs A fun a => towerSetQ w (B a) (fun as => Q (a :: as)) (hT.step a) (hQ.step a) :=
  hasSigmaPairs_of_defFun1 (DefFun.towerSetQ_apply hT.2 hQ)

@[simp] theorem towerSetQ_nil (w : Nat) (Q : List V → V) {hT : HasTele (.nil : TeleS V 0)}
    {hQ : HasListFun 0 Q} : towerSetQ w (.nil : TeleS V 0) Q hT hQ = Q [] := rfl

theorem towerSetQ_cons (w : Nat) {n : Nat} (A : V) (B : V → TeleS V n) (Q : List V → V)
    {hT : HasTele (.cons A B)} {hQ : HasListFun (n + 1) Q} :
    towerSetQ w (.cons A B) Q hT hQ =
      sigmaSet w A (fun a => towerSetQ w (B a) (fun as => Q (a :: as)) (hT.step a) (hQ.step a))
        (hasSigmaPairs_towerSetQ w hT hQ) := by
  show sigmaSet w A _ _ = sigmaSet w A _ _
  exact sigma_congr fun a _ => towerSetQAux_eq_at w hT.2 hQ (fcons a Fin.elim0)

/-- The carrier: the right-nested `sigmaSet w` tower over the
telescope, terminated by the unit at level `w` (`unitSetAt w`: `{pt}`
at `0`, `{∅}` above — task #342 C). -/
noncomputable def towerSet (w : Nat) {n : Nat} (T : TeleS V n)
    (hT : HasTele T := by fo_def) : V :=
  towerSetQ w T (fun _ => unitSetAt w) hT (DefListFun.constV (unitSetAt w))

theorem hasSigmaPairs_towerSet (w : Nat) {n : Nat} {A : V} {B : V → TeleS V n}
    (hT : HasTele (.cons A B)) :
    HasSigmaPairs A fun a => towerSet w (B a) (hT.step a) :=
  hasSigmaPairs_towerSetQ w hT (DefListFun.constV (unitSetAt w))

theorem towerSet_cons (w : Nat) {n : Nat} (A : V) (B : V → TeleS V n)
    {hT : HasTele (.cons A B)} :
    towerSet w (.cons A B) hT =
      sigmaSet w A (fun a => towerSet w (B a) (hT.step a)) (hasSigmaPairs_towerSet w hT) :=
  towerSetQ_cons w A B (fun _ => unitSetAt w)

@[fo_def] theorem DefFun.towerSet_apply {w n k : Nat}
    {T : (Fin k → V) → TeleS V n} (hT : DefTeleS k n T) {hT' : ∀ env, HasTele (T env)} :
    DefFun k fun env => towerSet w (T env) (hT' env) :=
  DefFun.towerSetQ_apply hT (DefListFun.constV (unitSetAt w))

/-- The uniform tupler: the right-nested Kuratowski pair tower with
`∅` (the sole member of the positive-level unit `unitSetAt (w+1)`) as
terminator.  The tupler is read only in the graph regime (`w ≠ 0`); a
squash-regime member is `pt` outright. -/
noncomputable def mkTower : List V → V
  | [] => empty
  | a :: as => spair a (mkTower as)

/-- **The uniform semantic projection family**: `projS i = sfst ∘
ssnd^i`.  One definition for every structure and every index. -/
noncomputable def projS : Nat → V → V
  | 0, x => sfst x
  | i + 1, x => projS i (ssnd x)

/-- The first-`n` projection tuple of a value. -/
noncomputable def projList : Nat → V → List V
  | 0, _ => []
  | n + 1, x => sfst x :: projList n (ssnd x)

/-- The `k`-fold second projection (task #210 Part A): the tuple tower
below `k` leading pair components — `projS (i + k) x = projS i (dropS k
x)`, so a projection table with offset `k` reads its fields off
`dropS k` of the subject (`k = 1` at the fixpoint route's tagged
tower, whose first component is the constructor tag). -/
noncomputable def dropS : Nat → V → V
  | 0, x => x
  | k + 1, x => dropS k (ssnd x)

theorem projS_add_dropS : ∀ (i k : Nat) (x : V), projS (i + k) x = projS i (dropS k x)
  | _, 0, _ => rfl
  | i, k + 1, x => by
    show projS (i + k) (ssnd x) = projS i (dropS k (ssnd x))
    exact projS_add_dropS i k (ssnd x)

theorem dropS_pt : ∀ k : Nat, dropS k (pt : V) = pt
  | 0 => rfl
  | k + 1 => by show dropS k (ssnd pt) = pt; rw [ssnd_pt, dropS_pt k]

/-- The `i`-th field set of a telescope at a prefix valuation
(`empty` out of range — never consumed in range). -/
noncomputable def teleNth : {n : Nat} → TeleS V n → Nat → List V → V
  | _, .nil, _, _ => empty
  | _, .cons A _, 0, _ => A
  | _, .cons _ B, i + 1, a :: as => teleNth (B a) i as
  | _, .cons _ _, _ + 1, [] => empty

/-- `PropS T`: every field set is a truth value, hereditarily — the
levelwise `structSort = 0 → field sort = 0` bound, telescope-side. -/
def PropS : {n : Nat} → TeleS V n → Prop
  | _, .nil => True
  | _, .cons A B => A ∈ˢ (univZero : V) ∧ ∀ a, a ∈ˢ A → PropS (B a)

/-- `BoundS w T`: every field set lives in `univ w`, hereditarily —
the formation premise (per-field sorts `≤ w` via cumulativity). -/
def BoundS (w : Nat) : {n : Nat} → TeleS V n → Prop
  | _, .nil => True
  | _, .cons A B => A ∈ˢ (univ w : V) ∧ ∀ a, a ∈ˢ A → BoundS w (B a)

/-! ## Auxiliary lemmas -/

theorem FitsS.length_eq : ∀ {n} {T : TeleS V n} {as : List V},
    FitsS T as → as.length = n
  | _, .nil, [], _ => rfl
  | _, .cons _ _, _ :: _, h =>
    congrArg Nat.succ (FitsS.length_eq h.2)

theorem projList_length : ∀ (n : Nat) (x : V), (projList n x).length = n
  | 0, _ => rfl
  | n + 1, x => congrArg Nat.succ (projList_length n (ssnd x))

theorem projList_get : ∀ (n i : Nat) (x : V) (h : i < n),
    (projList n x)[i]'((projList_length n x).symm ▸ h) = projS i x
  | _ + 1, 0, _, _ => rfl
  | n + 1, i + 1, x, h =>
    projList_get n i (ssnd x) (Nat.lt_of_succ_lt_succ h)

theorem projList_take : ∀ (n i : Nat) (x : V), i ≤ n →
    (projList n x).take i = projList i x
  | _, 0, _, _ => rfl
  | n + 1, i + 1, x, h => by
    show sfst x :: (projList n (ssnd x)).take i = sfst x :: projList i (ssnd x)
    rw [projList_take n i (ssnd x) (Nat.le_of_succ_le_succ h)]

theorem projList_mkTower : ∀ (n : Nat) (as : List V), as.length = n →
    projList n (mkTower as) = as
  | 0, [], _ => rfl
  | n + 1, a :: as, h => by
    show sfst (spair a (mkTower as)) :: projList n (ssnd (spair a (mkTower as)))
      = a :: as
    rw [sfst_spair, ssnd_spair, projList_mkTower n as (Nat.succ.inj h)]

theorem projList_pt : ∀ n : Nat, projList n (pt : V) = List.replicate n pt
  | 0 => rfl
  | n + 1 => by
    show sfst (pt : V) :: projList n (ssnd (pt : V)) = pt :: List.replicate n pt
    rw [sfst_pt, ssnd_pt, projList_pt n]

/-- `projS` fixes `pt`: the interface's pt-vs-pair separation
(`sfst_pt`/`ssnd_pt`, from `pt_ne_kpair`) makes projection-of-`pt`
return `pt` — the correct proof-field answer, with no separate
`Prop`-structure variant. -/
theorem projS_pt : ∀ i : Nat, projS i (pt : V) = pt
  | 0 => sfst_pt
  | i + 1 => by rw [projS, ssnd_pt, projS_pt i]

/-- `FitsS` reads off `teleNth` membership: each fitting value is in
its field's set at the earlier values. -/
theorem fitsS_mem_teleNth : ∀ {n} {T : TeleS V n} {as : List V},
    (hf : FitsS T as) → ∀ (i : Nat) (h : i < n),
    as[i]'(FitsS.length_eq hf ▸ h) ∈ˢ teleNth T i (as.take i)
  | _, .cons _ _, _ :: _, hf, 0, _ => hf.1
  | _, .cons _ B, a :: as, hf, i + 1, h =>
    fitsS_mem_teleNth (T := B a) (as := as) hf.2 i (Nat.lt_of_succ_lt_succ h)

/-- `PropS` forces every fitting value to `pt`, so the all-`pt` list
fits whenever anything does. -/
theorem fitsS_replicate_of_prop : ∀ {n} {T : TeleS V n} {as : List V},
    PropS T → FitsS T as → FitsS T (List.replicate n pt)
  | _, .nil, [], _, _ => trivial
  | _, .cons _ B, a :: as, hP, hf => by
    have ha : a = pt := eq_pt_of_mem_univZero hP.1 hf.1
    show (pt : V) ∈ˢ _ ∧ FitsS (B pt) (List.replicate _ pt)
    exact ⟨ha ▸ hf.1, ha ▸ fitsS_replicate_of_prop (hP.2 a hf.1) hf.2⟩

/-! ## The law families (frozen in the DESIGN amendment) -/

/-- **Intro** (graph regime): a fitting tuple's tower is in the
carrier. -/
theorem mkTower_mem {w : Nat} (hw : w ≠ 0) :
    ∀ {n} {T : TeleS V n} {hT : HasTele T} {as : List V},
    FitsS T as → mkTower as ∈ˢ towerSet w T hT
  | _, .nil, _, [], _ => by
    show (empty : V) ∈ˢ unitSetAt w
    rw [← unitAt_pos hw]; exact unitAt_mem_unitSetAt w
  | _, .cons A B, hT, a :: _, hf => by
    rw [towerSet_cons w A B]
    exact spair_mem hw hf.1 (mkTower_mem hw (T := B a) (hT := hT.step a) hf.2)

/-- **Intro** (squash regime): the carrier at `w = 0` is the truth
value of fittability. -/
theorem pt_mem_tower : ∀ {n} {T : TeleS V n} {hT : HasTele T} {as : List V},
    FitsS T as → (pt : V) ∈ˢ towerSet 0 T hT
  | _, .nil, _, [], _ => by
    show (pt : V) ∈ˢ unitSetAt 0
    rw [unitSetAt_zero]; exact pt_mem_unitSet
  | _, .cons A B, hT, a :: _, hf => by
    rw [towerSet_cons 0 A B]
    exact pt_mem_sigma hf.1 (pt_mem_tower (T := B a) (hT := hT.step a) hf.2)

/-- **Iota — UNCONDITIONAL**: no membership premise, no level.  The
checker's `.proj`/`mk` reduction is denotation-sound with no typing of
the fields at all. -/
theorem projS_mkTower : ∀ (i : Nat) (as : List V) (h : i < as.length),
    projS i (mkTower as) = as[i]
  | 0, a :: as, _ => by
    show sfst (spair a (mkTower as)) = a
    exact sfst_spair a (mkTower as)
  | i + 1, a :: as, h => by
    show projS i (ssnd (spair a (mkTower as))) = as[i]'(Nat.lt_of_succ_lt_succ h)
    rw [ssnd_spair]
    exact projS_mkTower i as (Nat.lt_of_succ_lt_succ h)

/-- The projection list of a point-terminated tower is the fields'
prefix (task #210: the fixpoint route's constructor payload). -/
theorem projList_mkTower_take {fs : List V} {i : Nat} (hi : i ≤ fs.length) :
    projList i (mkTower (fs ++ [pt])) = fs.take i := by
  have h1 : projList (fs.length + 1) (mkTower (fs ++ [pt])) = fs ++ [pt] := projList_mkTower _ _ (by simp)
  have h2 := projList_take (fs.length + 1) i (mkTower (fs ++ [pt])) (by omega)
  rw [h1, List.take_append_of_le_length hi] at h2
  exact h2.symm

/-- A field projection of a point-terminated tower, `getD`-form. -/
theorem projS_mkTower_getD {fs : List V} {i : Nat} (hi : i < fs.length) :
    projS i (mkTower (fs ++ [pt])) = fs.getD i pt := by
  rw [projS_mkTower i (fs ++ [pt]) (by simp; omega), List.getElem_append_left hi,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- **Eta + elim** (graph regime): every carrier member IS the tower
of its own projections, and those projections fit the telescope. -/
theorem towerSet_elim {w : Nat} (hw : w ≠ 0) :
    ∀ {n} (T : TeleS V n) {hT : HasTele T} {x : V}, x ∈ˢ towerSet w T hT →
    FitsS T (projList n x) ∧ x = mkTower (projList n x)
  | _, .nil, _, x, hx => ⟨trivial, by
    have := mem_unitSetAt_iff.mp hx
    rwa [unitAt_pos hw] at this⟩
  | _, .cons A B, hT, x, hx => by
    rw [towerSet_cons w A B] at hx
    obtain ⟨a, b, ha, hb, -, hpos⟩ :=
      mem_sigma_elim (A := A) (B := fun a => towerSet w (B a) (hT.step a)) hx
    have hx' : x = spair a b := hpos hw
    subst hx'
    obtain ⟨hfit, heta⟩ := towerSet_elim hw (B a) hb
    constructor
    · show sfst (spair a b) ∈ˢ A ∧ FitsS (B (sfst (spair a b)))
        (projList _ (ssnd (spair a b)))
      rw [sfst_spair, ssnd_spair]
      exact ⟨ha, hfit⟩
    · show spair a b
        = spair (sfst (spair a b)) (mkTower (projList _ (ssnd (spair a b))))
      rw [sfst_spair, ssnd_spair, ← heta]

/-- **Elim** (squash regime): a `w = 0` carrier member is `pt`, and
some tuple fits. -/
theorem towerSet_zero_elim : ∀ {n} (T : TeleS V n) {hT : HasTele T} {x : V},
    x ∈ˢ towerSet 0 T hT → x = pt ∧ ∃ as, FitsS T as
  | _, .nil, _, x, hx => ⟨by
    have := mem_unitSetAt_iff.mp (by simpa [towerSet] using hx)
    rwa [unitAt_zero] at this, [], trivial⟩
  | _, .cons A B, hT, x, hx => by
    rw [towerSet_cons 0 A B] at hx
    obtain ⟨a, b, ha, hb, hz, -⟩ :=
      mem_sigma_elim (A := A) (B := fun a => towerSet 0 (B a) (hT.step a)) hx
    obtain ⟨-, as, hfit⟩ := towerSet_zero_elim (B a) hb
    exact ⟨hz rfl, a :: as, ha, hfit⟩

/-- **Membership** (graph regime): the `i`-th projection lands in the
`i`-th field set at the earlier projections. -/
theorem projS_mem {w : Nat} (hw : w ≠ 0) {n} {T : TeleS V n} {hT : HasTele T} {x : V}
    (hx : x ∈ˢ towerSet w T hT) (i : Nat) (h : i < n) :
    projS i x ∈ˢ teleNth T i (projList i x) := by
  obtain ⟨hfit, -⟩ := towerSet_elim hw T hx
  have hm := fitsS_mem_teleNth hfit i h
  rw [projList_take n i x (Nat.le_of_lt h)] at hm
  rw [← projList_get n i x h]
  exact hm

/-- **Membership** (squash regime): the SAME statement, with the
proof-field premise `PropS` in place of `w ≠ 0` — every member is
`pt`, `projS` fixes it, and every truth-value field set at the
all-`pt` prefix contains it (proof irrelevance, semantically). -/
theorem projS_mem_zero {n} {T : TeleS V n} {hT : HasTele T} {x : V} (hP : PropS T)
    (hx : x ∈ˢ towerSet 0 T hT) (i : Nat) (h : i < n) :
    projS i x ∈ˢ teleNth T i (projList i x) := by
  obtain ⟨rfl, as, hfit⟩ := towerSet_zero_elim T hx
  have hrep := fitsS_replicate_of_prop hP hfit
  have hm := fitsS_mem_teleNth hrep i h
  rw [List.take_replicate, Nat.min_eq_left (Nat.le_of_lt h),
    List.getElem_replicate] at hm
  rw [projS_pt, projList_pt]
  exact hm

/-- **Coherence by uniform tupling**: `ProjCoh` holds by
representation — equal towers of equal arity have equal components.
Proved through the iota law alone (`kpair_inj` iterated). -/
theorem mkTower_inj {as bs : List V} (hlen : as.length = bs.length)
    (h : mkTower as = mkTower bs) : as = bs := by
  apply List.ext_getElem hlen
  intro i h1 h2
  rw [← projS_mkTower i as h1, ← projS_mkTower i bs h2, h]

/-- **Formation**: the carrier lives at the structure's own level,
given the per-field bound (cumulativity is applied by the consumer
when a field's sort is `< w`). -/
theorem towerSet_mem_univ {w : Nat} : ∀ {n} (T : TeleS V n) {hT : HasTele T},
    BoundS w T → towerSet w T hT ∈ˢ (univ w : V)
  | _, .nil, _, _ => unitSetAt_mem_univ w
  | _, .cons A B, hT, hb => by
    rw [towerSet_cons w A B]
    have h := sigma_mem_univ (u := w) (v := w) (hS := hasSigmaPairs_towerSet w hT) hb.1
      (fun a ha => towerSet_mem_univ (B a) (hT := hT.step a) (hb.2 a ha))
    rwa [show Nat.max w w = w from Nat.max_self w] at h

/-- **Formation, squash regime — UNCONDITIONAL**: at `w = 0` the
carrier is a truth value with no field bounds at all (`sigmaSet 0`
truncates whatever its arguments are), so definitely-`Prop`
structures with arbitrary-sorted data fields (`Exists`) still get a
lawful carrier; only their *projections* wait on `PropS`. -/
theorem towerSet_zero_mem_univZero : ∀ {n} (T : TeleS V n) {hT : HasTele T},
    towerSet 0 T hT ∈ˢ (univZero : V)
  | _, .nil, _ => univ_zero (V := V) ▸ unitSetAt_mem_univ 0
  | _, .cons A B, hT => by
    rw [towerSet_cons 0 A B, sigmaSet_zero]
    exact truthVal_mem_univZero _

/-- **The 0-field degeneracy**: the empty tower is the unit at its
level — hence unit-likeness and, at `w = 0`, the correct truth value
`⟦True⟧`. -/
theorem towerSet_nil {w : Nat} {hT : HasTele (.nil : TeleS V 0)} :
    towerSet w (.nil : TeleS V 0) hT = unitSetAt w :=
  rfl

/-! ## Telescope algebra: appending, splitting fits -/

/-- **A telescope followed by a dependent one**: the parameters `T`, then the fields
`F as` at the parameters' values `as`.  The length index is `m + n` (fields first), so the
`cons` clause reduces definitionally. -/
def TeleS.append {m : Nat} : {n : Nat} → TeleS V n → (List V → TeleS V m) → TeleS V (m + n)
  | _, .nil, F => F []
  | _, .cons A T, F => .cons A fun a => TeleS.append (T a) fun as => F (a :: as)

omit [SetTheory V] in
@[simp] theorem TeleS.append_nil {m : Nat} (F : List V → TeleS V m) :
    TeleS.append TeleS.nil F = F [] := rfl
omit [SetTheory V] in
theorem TeleS.append_cons {m n : Nat} (A : V) (T : V → TeleS V n) (F : List V → TeleS V m) :
    TeleS.append (.cons A T) F = .cons A fun a => TeleS.append (T a) fun as => F (a :: as) := rfl

/-- **A fit of an append is a fit of each part.** -/
theorem FitsS_append {m : Nat} : ∀ {n : Nat} (T : TeleS V n) (F : List V → TeleS V m)
    {as bs : List V}, as.length = n →
    (FitsS (T.append F) (as ++ bs) ↔ FitsS T as ∧ FitsS (F as) bs)
  | _, .nil, F, [], bs, _ => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | _, .cons A T, F, a :: as, bs, h => by
    show (a ∈ˢ A ∧ FitsS (TeleS.append (T a) fun as => F (a :: as)) (as ++ bs)) ↔
      (a ∈ˢ A ∧ FitsS (T a) as) ∧ FitsS (F (a :: as)) bs
    rw [FitsS_append (T a) (fun as => F (a :: as)) (by simpa using h)]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩

theorem FitsS.append {m n : Nat} {T : TeleS V n} {F : List V → TeleS V m} {as bs : List V}
    (ha : FitsS T as) (hb : FitsS (F as) bs) : FitsS (T.append F) (as ++ bs) :=
  (FitsS_append T F ha.length_eq).mpr ⟨ha, hb⟩

/-- **Splitting a fit of an append** at the first part's length. -/
theorem FitsS.split {m : Nat} : ∀ {n : Nat} {T : TeleS V n} {F : List V → TeleS V m}
    {cs : List V}, FitsS (T.append F) cs →
    FitsS T (cs.take n) ∧ FitsS (F (cs.take n)) (cs.drop n) ∧ cs = cs.take n ++ cs.drop n
  | _, .nil, _, cs, h => ⟨trivial, by simpa using h, by simp⟩
  | _, .cons A T, F, [], h => h.elim
  | n + 1, .cons A T, F, c :: cs, h => by
    obtain ⟨hc, h'⟩ := h
    obtain ⟨h1, h2, -⟩ := FitsS.split (T := T c) (F := fun as => F (c :: as)) h'
    exact ⟨⟨hc, h1⟩, h2, by simp⟩

/-- A fit of an append, split into its two parts. -/
theorem FitsS.split_exists {m n : Nat} {T : TeleS V n} {F : List V → TeleS V m} {cs : List V}
    (h : FitsS (T.append F) cs) :
    ∃ as bs, cs = as ++ bs ∧ FitsS T as ∧ FitsS (F as) bs :=
  let ⟨h1, h2, h3⟩ := h.split
  ⟨_, _, h3, h1, h2⟩

/-- The value at position `i` of a fit lies in the `i`-th domain at the earlier values
(`getD` form of `fitsS_mem_teleNth`). -/
theorem FitsS.getD_mem {n : Nat} {T : TeleS V n} {as : List V} (h : FitsS T as) {i : Nat}
    (hi : i < n) (d : V) : as.getD i d ∈ˢ teleNth T i (as.take i) := by
  have hl := h.length_eq
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hl ▸ hi), Option.getD_some]
  exact fitsS_mem_teleNth h i hi

/-- **A fit of length `n + 1` is a fit of its initial part followed by its last value.** -/
theorem FitsS.eq_dropLast {n : Nat} {T : TeleS V (n + 1)} {as : List V} (h : FitsS T as) :
    as = as.dropLast ++ [as.getLastD pt] := by
  have hl := h.length_eq
  have key : ∀ bs : List V, bs ≠ [] → bs = bs.dropLast ++ [bs.getLastD pt] := by
    intro bs hbs
    induction bs with
    | nil => exact absurd rfl hbs
    | cons b bs ih =>
      cases bs with
      | nil => rfl
      | cons c cs =>
        have := ih (List.cons_ne_nil _ _)
        simp only [List.dropLast_cons_cons, List.getLastD_cons, List.cons_append] at this ⊢
        exact congrArg (b :: ·) this
  exact key as (by rintro rfl; simp at hl)


/-- **Two telescopes agree along fits**: equal first domains, and agreeing continuations at
every member of it.  What two readings of one stored telescope satisfy. -/
def TeleEq : {n : Nat} → TeleS V n → TeleS V n → Prop
  | _, .nil, .nil => True
  | _, .cons A T, .cons A' T' => A = A' ∧ ∀ a, a ∈ˢ A → TeleEq (T a) (T' a)

theorem TeleEq_cons {n : Nat} {A A' : V} {T T' : V → TeleS V n} :
    TeleEq (.cons A T) (.cons A' T') ↔ A = A' ∧ ∀ a, a ∈ˢ A → TeleEq (T a) (T' a) := Iff.rfl

theorem TeleEq.refl : ∀ {n : Nat} (T : TeleS V n), TeleEq T T
  | _, .nil => trivial
  | _, .cons _ T => TeleEq_cons.mpr ⟨rfl, fun a _ => TeleEq.refl (T a)⟩

theorem TeleEq.symm : ∀ {n : Nat} {T T' : TeleS V n}, TeleEq T T' → TeleEq T' T
  | _, .nil, .nil, _ => trivial
  | _, .cons _ _, .cons _ _, h => by
    obtain ⟨rfl, h'⟩ := TeleEq_cons.mp h
    exact TeleEq_cons.mpr ⟨rfl, fun a ha => (h' a ha).symm⟩

/-- Agreeing telescopes have the same fits. -/
theorem TeleEq.fitsS_iff : ∀ {n : Nat} {T T' : TeleS V n}, TeleEq T T' →
    ∀ {as : List V}, FitsS T as ↔ FitsS T' as
  | _, .nil, .nil, _, _ => Iff.rfl
  | _, .cons _ _, .cons _ _, _, [] => Iff.rfl
  | _, .cons _ T, .cons _ T', h, a :: as => by
    obtain ⟨rfl, h'⟩ := TeleEq_cons.mp h
    show (a ∈ˢ _ ∧ FitsS (T a) as) ↔ (a ∈ˢ _ ∧ FitsS (T' a) as)
    exact ⟨fun ⟨ha, hf⟩ => ⟨ha, ((h' a ha).fitsS_iff).mp hf⟩,
      fun ⟨ha, hf⟩ => ⟨ha, ((h' a ha).fitsS_iff).mpr hf⟩⟩


/-! ## The tower with a terminal set (task NOTERM, L1) -/

/-- The tupler with a terminal value. -/
noncomputable def mkTowerQ (as : List V) (q : V) : V := as.foldr spair q

@[simp] theorem mkTowerQ_nil (q : V) : mkTowerQ [] q = q := rfl
theorem mkTowerQ_cons (a : V) (as : List V) (q : V) :
    mkTowerQ (a :: as) q = spair a (mkTowerQ as q) := rfl

theorem towerSet_eq_towerSetQ (w : Nat) {n : Nat} (T : TeleS V n) {hT : HasTele T} :
    towerSet w T hT = towerSetQ w T (fun _ => unitSetAt w) hT (DefListFun.constV (unitSetAt w)) :=
  rfl

theorem mkTower_eq_mkTowerQ : ∀ as : List V, mkTower as = mkTowerQ as empty
  | [] => rfl
  | a :: as => by rw [mkTowerQ_cons, ← mkTower_eq_mkTowerQ as]; rfl

/-- **Membership in the tower with a terminal set**: the point at level `0` exactly when some
fit and terminal value exist (the terminal values truth values there), above `0` a tupled fit
and terminal value. -/
theorem mem_towerSetQ_iff {w : Nat} :
    ∀ {n : Nat} {T : TeleS V n} {Q : List V → V} {hT : HasTele T} {hQ : HasListFun n Q} {x : V},
    (w = 0 → ∀ as, FitsS T as → Q as ∈ˢ (univZero : V)) →
    (x ∈ˢ towerSetQ w T Q hT hQ ↔
      (w = 0 ∧ x = pt ∧ ∃ as q, FitsS T as ∧ q ∈ˢ Q as) ∨
      (w ≠ 0 ∧ ∃ as q, FitsS T as ∧ q ∈ˢ Q as ∧ x = mkTowerQ as q))
  | _, .nil, Q, _, _, x, hQ => by
    rw [towerSetQ_nil]
    by_cases hw : w = 0
    · have hQ0 := hQ hw [] trivial
      refine ⟨fun hx => Or.inl ⟨hw, eq_pt_of_mem_univZero hQ0 hx, [], x, trivial, hx⟩, ?_⟩
      rintro (⟨-, rfl, as, q, has, hq⟩ | ⟨hw', -⟩)
      · cases as with
        | nil => rwa [eq_pt_of_mem_univZero hQ0 hq] at hq
        | cons => exact has.elim
      · exact absurd hw hw'
    · refine ⟨fun hx => Or.inr ⟨hw, [], x, trivial, hx, rfl⟩, ?_⟩
      rintro (⟨hw', -⟩ | ⟨-, as, q, has, hq, rfl⟩)
      · exact absurd hw' hw
      · cases as with
        | nil => exact hq
        | cons => exact has.elim
  | _, .cons A B, Q, hT, hQ, x, hQ0 => by
    have ih : ∀ a, a ∈ˢ A → ∀ y : V,
        (y ∈ˢ towerSetQ w (B a) (fun as => Q (a :: as)) (hT.step a) (hQ.step a)) ↔
        ((w = 0 ∧ y = pt ∧ ∃ as q, FitsS (B a) as ∧ q ∈ˢ Q (a :: as)) ∨
          (w ≠ 0 ∧ ∃ as q, FitsS (B a) as ∧ q ∈ˢ Q (a :: as) ∧ y = mkTowerQ as q)) :=
      fun a ha y => mem_towerSetQ_iff fun hw as has => hQ0 hw (a :: as) ⟨ha, has⟩
    rw [towerSetQ_cons]
    constructor
    · intro hx
      obtain ⟨a, y, ha, hy, h0, hpos⟩ := mem_sigma_elim hx
      rcases (ih a ha y).mp hy with ⟨hw, -, as, q, has, hq⟩ | ⟨hw, as, q, has, hq, rfl⟩
      · exact Or.inl ⟨hw, h0 hw, a :: as, q, ⟨ha, has⟩, hq⟩
      · exact Or.inr ⟨hw, a :: as, q, ⟨ha, has⟩, hq, hpos hw⟩
    · rintro (⟨rfl, rfl, as', q, has', hq⟩ | ⟨hw, as', q, has', hq, rfl⟩)
      · cases as' with
        | nil => exact has'.elim
        | cons a as =>
          obtain ⟨ha, has⟩ := has'
          exact pt_mem_sigma ha ((ih a ha pt).mpr (Or.inl ⟨rfl, rfl, as, q, has, hq⟩))
      · cases as' with
        | nil => exact has'.elim
        | cons a as =>
          obtain ⟨ha, has⟩ := has'
          exact spair_mem hw ha ((ih a ha _).mpr (Or.inr ⟨hw, as, q, has, hq, rfl⟩))

/-- Above `0`, the tower with a terminal set is its tupled fits. -/
theorem mem_towerSetQ_pos {w : Nat} (hw : w ≠ 0) {n : Nat} {T : TeleS V n} {Q : List V → V}
    {hT : HasTele T} {hQ : HasListFun n Q} {x : V} :
    x ∈ˢ towerSetQ w T Q hT hQ ↔ ∃ as q, FitsS T as ∧ q ∈ˢ Q as ∧ x = mkTowerQ as q := by
  rw [mem_towerSetQ_iff fun h => absurd h hw]
  exact ⟨fun h => h.resolve_left (fun h' => hw h'.1) |>.2, fun h => Or.inr ⟨hw, h⟩⟩

/-- **Intro**, above `0`. -/
theorem mkTowerQ_mem {w : Nat} (hw : w ≠ 0) {n : Nat} {T : TeleS V n} {Q : List V → V}
    {hT : HasTele T} {hQ : HasListFun n Q}
    {as : List V} {q : V} (has : FitsS T as) (hq : q ∈ˢ Q as) :
    mkTowerQ as q ∈ˢ towerSetQ w T Q hT hQ :=
  (mem_towerSetQ_pos hw).mpr ⟨as, q, has, hq, rfl⟩

/-- **Intro**, at `0`: the point, at a fit and a terminal value. -/
theorem pt_mem_towerSetQ_zero :
    ∀ {n : Nat} {T : TeleS V n} {Q : List V → V} {hT : HasTele T} {hQ : HasListFun n Q}
      {as : List V} {q : V},
    (∀ as, FitsS T as → Q as ∈ˢ (univZero : V)) → FitsS T as → q ∈ˢ Q as →
    (pt : V) ∈ˢ towerSetQ 0 T Q hT hQ := by
  intro n T Q hT hQ as q hQ0 has hq
  exact (mem_towerSetQ_iff fun _ => hQ0).mpr (Or.inl ⟨rfl, rfl, as, q, has, hq⟩)

/-- The projections of a tupled value with a terminal value. -/
theorem projS_mkTowerQ : ∀ (i : Nat) (as : List V) (q : V) (h : i < as.length),
    projS i (mkTowerQ as q) = as[i]
  | 0, a :: as, q, _ => sfst_spair a (mkTowerQ as q)
  | i + 1, a :: as, q, h => by
    show projS i (ssnd (spair a (mkTowerQ as q))) = as[i]'(Nat.lt_of_succ_lt_succ h)
    rw [ssnd_spair]; exact projS_mkTowerQ i as q _

/-- Dropping the tupled values reaches the terminal value. -/
theorem dropS_mkTowerQ : ∀ (as : List V) (q : V), dropS as.length (mkTowerQ as q) = q
  | [], _ => rfl
  | a :: as, q => by
    show dropS as.length (ssnd (spair a (mkTowerQ as q))) = q
    rw [ssnd_spair]; exact dropS_mkTowerQ as q

/-- **`dropS` past a prefix of a tuple** is the tuple of the rest. -/
theorem dropS_mkTower_append (as bs : List V) :
    dropS as.length (mkTower (as ++ bs)) = mkTower bs := by
  rw [mkTower_eq_mkTowerQ, mkTowerQ, List.foldr_append, ← mkTowerQ, dropS_mkTowerQ,
    mkTower_eq_mkTowerQ]; rfl

/-- `dropS` at a length. -/
theorem dropS_mkTower {k : Nat} {as bs : List V} (h : as.length = k) :
    dropS k (mkTower (as ++ bs)) = mkTower bs := h ▸ dropS_mkTower_append as bs

/-- A field past a prefix. -/
theorem projS_mkTower_append (i : Nat) (as bs : List V) (h : i < bs.length) :
    projS (i + as.length) (mkTower (as ++ bs)) = bs[i] := by
  rw [projS_add_dropS, dropS_mkTower_append, projS_mkTower]

/-! ### Typing, congruence, level -/

/-- **Formation**: domains and terminal sets in `univ w`. -/
theorem towerSetQ_mem_univ {w : Nat} :
    ∀ {n : Nat} (T : TeleS V n) {Q : List V → V} {hT : HasTele T} {hQ : HasListFun n Q},
    BoundS w T → (∀ as, FitsS T as → Q as ∈ˢ (univ w : V)) → towerSetQ w T Q hT hQ ∈ˢ (univ w : V)
  | _, .nil, _, _, _, _, hQ => hQ [] trivial
  | _, .cons A B, Q, hT, hQ, hb, hQ0 => by
    rw [towerSetQ_cons]
    have h := sigma_mem_univ (u := w) (v := w) (hS := hasSigmaPairs_towerSetQ w hT hQ) hb.1
      (fun a ha => towerSetQ_mem_univ (B a) (hT := hT.step a) (hQ := hQ.step a)
        (hb.2 a ha) fun as has => hQ0 (a :: as) ⟨ha, has⟩)
    rwa [show Nat.max w w = w from Nat.max_self w] at h

/-- At `0` a tower with at least one stage is a truth value, unconditionally. -/
theorem towerSetQ_zero_mem_univZero {n : Nat} (A : V) (B : V → TeleS V n) (Q : List V → V)
    {hT : HasTele (.cons A B)} {hQ : HasListFun (n + 1) Q} :
    towerSetQ 0 (.cons A B) Q hT hQ ∈ˢ (univZero : V) := by
  rw [towerSetQ_cons, sigmaSet_zero]; exact truthVal_mem_univZero _

/-- A tower with a terminal set is a type where its terminal sets are. -/
theorem IsTy_towerSetQ (w : Nat) :
    ∀ {n : Nat} (T : TeleS V n) {Q : List V → V} {hT : HasTele T} {hQ : HasListFun n Q},
    (∀ as, FitsS T as → IsTy (Q as)) → IsTy (towerSetQ w T Q hT hQ)
  | _, .nil, _, _, _, hQ => hQ [] trivial
  | _, .cons A B, _, _, _, _ => by
    rw [towerSetQ_cons]; exact IsTy_of_Fib (Fib_sigmaSet w A _)

/-- A tower is a type. -/
theorem IsTy_towerSet (w : Nat) {n : Nat} (T : TeleS V n) {hT : HasTele T} :
    IsTy (towerSet w T hT) := by
  rw [towerSet_eq_towerSetQ]
  exact IsTy_towerSetQ w T fun _ _ => IsTy_of_Fib (Fib_unitSetAt w)

/-- **Congruence**: agreeing telescopes and terminal sets agreeing on the fits give one tower. -/
theorem towerSetQ_congr (w : Nat) :
    ∀ {n : Nat} {T T' : TeleS V n} {Q Q' : List V → V}
      {hT : HasTele T} {hT' : HasTele T'} {hQ : HasListFun n Q} {hQ' : HasListFun n Q'},
    TeleEq T T' → (∀ as, FitsS T as → Q as = Q' as) →
      towerSetQ w T Q hT hQ = towerSetQ w T' Q' hT' hQ'
  | _, .nil, .nil, _, _, _, _, _, _, _, h => h [] trivial
  | _, .cons _ B, .cons _ B', Q, Q', hT, hT', hQ, hQ', hTT, h => by
    obtain ⟨rfl, hTeq⟩ := TeleEq_cons.mp hTT
    rw [towerSetQ_cons, towerSetQ_cons]
    exact sigma_congr fun a ha =>
      towerSetQ_congr w (hTeq a ha) fun as has => h (a :: as) ⟨ha, has⟩

theorem towerSet_congr (w : Nat) {n : Nat} {T T' : TeleS V n} {hT : HasTele T} {hT' : HasTele T'}
    (h : TeleEq T T') : towerSet w T hT = towerSet w T' hT' := by
  rw [towerSet_eq_towerSetQ, towerSet_eq_towerSetQ]
  exact towerSetQ_congr w h fun _ _ => rfl

/-- **Level change above `0`**: a tower reads its level only through its regime. -/
theorem towerSetQ_level {w w' : Nat} (hw : w ≠ 0) (hw' : w' ≠ 0) :
    ∀ {n : Nat} (T : TeleS V n) (Q : List V → V) {hT : HasTele T} {hQ : HasListFun n Q},
    towerSetQ w T Q hT hQ = towerSetQ w' T Q hT hQ
  | _, .nil, _, _, _ => rfl
  | _, .cons A B, Q, hT, hQ => by
    rw [towerSetQ_cons, towerSetQ_cons, sigmaSet_pos hw, sigmaSet_pos hw']
    exact sigmaPairs_congr fun a _ =>
      towerSetQ_level hw hw' (B a) _ (hT := hT.step a) (hQ := hQ.step a)

theorem towerSet_level {w w' : Nat} (hw : w ≠ 0) (hw' : w' ≠ 0) {n : Nat} (T : TeleS V n)
    {hT : HasTele T} : towerSet w T hT = towerSet w' T hT := by
  rw [towerSet_eq_towerSetQ, towerSet_eq_towerSetQ, towerSetQ_level hw hw',
    unitSetAt_pos hw, unitSetAt_pos hw']

/-! ### The "point at level `0`" wrapper -/

/-- **The value at a level**: the point at `0`, `x` above (what `tupW`, `injW` and `unitAt`
each spell). -/
noncomputable def ptAt (w : Nat) (x : V) : V := if w = 0 then pt else x

theorem ptAt_zero (x : V) : ptAt 0 x = (pt : V) := rfl
theorem ptAt_pos {w : Nat} (hw : w ≠ 0) (x : V) : ptAt w x = x := ite_eq_right hw

theorem unitAt_eq_ptAt (w : Nat) : (unitAt w : V) = ptAt w empty := rfl

/-- `ptAt` of a member of a set that holds the point at `0`. -/
theorem ptAt_mem {w : Nat} {S x : V} (h0 : w = 0 → (pt : V) ∈ˢ S) (hx : w ≠ 0 → x ∈ˢ S) :
    ptAt w x ∈ˢ S := by
  by_cases hw : w = 0
  · rw [hw, ptAt_zero]; exact h0 hw
  · rw [ptAt_pos hw]; exact hx hw

/-- **The tupled fit at a level is a member of the tower.** -/
theorem ptAt_mkTower_mem {w n : Nat} {T : TeleS V n} {hT : HasTele T} {as : List V}
    (has : FitsS T as) : ptAt w (mkTower as) ∈ˢ towerSet w T hT :=
  ptAt_mem (fun h => h ▸ pt_mem_tower has) fun hw => mkTower_mem hw has

/-! ### First-order definability helpers for tuples, projections, and append -/

@[fo_def] theorem DefFun.ptAt_apply {k : Nat} (w : Nat) {F : (Fin k → V) → V} (hF : DefFun k F) :
    DefFun k fun env => ptAt w (F env) := by
  unfold ptAt; fo_def

@[fo_def] theorem DefFun.projS_apply : ∀ (i : Nat) {k : Nat} {F : (Fin k → V) → V},
    DefFun k F → DefFun k fun env => projS i (F env)
  | 0, _, _, hF => DefFun.sfst_apply hF
  | i + 1, _, _, hF => DefFun.projS_apply i (DefFun.ssnd_apply hF)

@[fo_def] theorem DefFun.dropS_apply : ∀ (i : Nat) {k : Nat} {F : (Fin k → V) → V},
    DefFun k F → DefFun k fun env => dropS i (F env)
  | 0, _, _, hF => hF
  | i + 1, _, _, hF => DefFun.dropS_apply i (DefFun.ssnd_apply hF)

@[fo_def] theorem DefList.projList_apply : ∀ (n : Nat) {k : Nat} {F : (Fin k → V) → V},
    DefFun k F → DefList k n fun env => projList n (F env)
  | 0, _, _, _ => DefList.nil
  | n + 1, _, _, hF => DefList.cons (DefFun.sfst_apply hF) (DefList.projList_apply n (DefFun.ssnd_apply hF))

@[fo_def] theorem DefFun.mkTowerQ_apply : ∀ {k n : Nat} {L : (Fin k → V) → List V}
    {Q : (Fin k → V) → V}, DefList k n L → DefFun k Q →
    DefFun k fun env => mkTowerQ (L env) (Q env)
  | _, 0, L, Q, hL, hQ => hQ.congr fun env => by
    cases h : L env with
    | nil => rfl
    | cons _ _ => have := hL.length env; simp [h] at this
  | k, n + 1, L, Q, hL, hQ => by
    let L' : (Fin k → V) → List V := fun env => (L env).tail
    have hL' : DefList k n L' :=
      ⟨fun env => by have := hL.length env; cases h : L env <;> simp_all [L'],
       fun i hi => (hL.getD (i + 1) (Nat.succ_lt_succ hi)).congr fun env => by
         have := hL.length env; cases h : L env with
         | nil => simp [h] at this | cons _ _ => simp [L', h]⟩
    have h0 := hL.getD 0 (Nat.zero_lt_succ n)
    refine (DefFun.spair_apply h0 (DefFun.mkTowerQ_apply hL' hQ)).congr fun env => ?_
    have := hL.length env
    cases h : L env with
    | nil => simp [h] at this
    | cons a as => simp [L', h, mkTowerQ_cons]

@[fo_def] theorem DefFun.mkTower_apply {k n : Nat} {L : (Fin k → V) → List V} (hL : DefList k n L) :
    DefFun k fun env => mkTower (L env) :=
  (DefFun.mkTowerQ_apply hL (DefFun.empty (V := V))).congr fun _ => (mkTower_eq_mkTowerQ _).symm

@[fo_def] theorem DefTeleS.append : ∀ {m n k : Nat} {T : (Fin k → V) → TeleS V n}
    {F : (Fin k → V) → List V → TeleS V m},
    DefTeleS k n T → DefListTeleS k n m F →
    DefTeleS k (m + n) (fun env => (T env).append (F env))
  | _, 0, _, T, F, _, hF =>
    hF.congr fun env => by cases h : T env; rfl
  | m, n + 1, k, T, F, hT, hF => by
    refine ⟨hT.1.congr fun env => by dsimp only; cases T env; rfl, ?_⟩
    exact (DefTeleS.append (m := m) (n := n) (k := k + 1) hT.2 hF).congr fun v => by
      dsimp only; cases T (ftail v); rfl

/-! ## Degeneracy checks (build-time regressions) -/

/-- `n = 1`: the terminator makes `projS 0 = sfst` lawful — the sole
field of a one-field tower reads back. -/
example (a : V) : projS 0 (mkTower [a]) = a :=
  projS_mkTower 0 [a] (by simp)

/-- `n = 2`: both indices read back through the one uniform family. -/
example (a b : V) : projS 0 (mkTower [a, b]) = a ∧ projS 1 (mkTower [a, b]) = b :=
  ⟨projS_mkTower 0 [a, b] (by simp), projS_mkTower 1 [a, b] (by simp)⟩

/-- `n = 0`: the empty tower's sole member is `mkTower []` (graph
regime). -/
example {w : Nat} (hw : w ≠ 0) {x : V} (hx : x ∈ˢ towerSet w (.nil : TeleS V 0)) :
    x = mkTower [] :=
  (towerSet_elim hw .nil hx).2

end ConLeche.SetTheory.Tower
