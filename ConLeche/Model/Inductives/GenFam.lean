module

public import ConLeche.Model.Inductives.ClassGen
public import ConLeche.Model.Inductives.GenRec
import ConLeche.SetModel.DefTactic

public section

/-!
# The generated recursor family from the class data, on values (task NOTERM, wave B, L5 Gen)

The assembly of a block's generated recursors as ONE `RecFam` (`SetModel/RecFam.lean`) from
the class data (`TgtCls`, `TargetClasses.lean`; member and outside classes, `memberCls` /
`tgtClsOf`) and the generated rule's shape on values (`GenIh`, `genCall`, `genStep`,
`ClassGen.lean`).  It replaces the old route `GenRecAssembly.genIhdAV`/`genCallT` →
`ClassRecKit.graphKitR` → `BlockRecTower.famCandG` → `blockRecAV`:

* `GenFam` — the data: classes `C` (class `c` is recursor `c`'s), the motive universe `ℓ`, the
  common prefix length `rP`, recursor `c`'s value telescope `T c`, and at a prefix spine `xs`
  the motives' values `mot xs c is x`, the minors' values `mn xs c j` and the `ih` data
  `ihd xs c j fs`;
* `GenFam.F`, `call`, `st` — famKit's motive (at an index TUPLE, read back by `projList`),
  calls and step at a prefix spine;
* `GenFam.Good xs` — famKit's premises at `xs` (motive typing, step typing, the large
  elimination criterion, the class induction);
* `GenFam.kit` — the kit at EVERY prefix spine, total: the classes' guard strengthened by
  `Good` (`GenFam.C'`), so that off `Good` the classes are empty and the premises vacuous
  (no choice of a junk kit);
* `GenFam.Split` — the recursor side's reading, the one row the family asks of the run: at a
  fitting recursor spine the prefix is `Good`, the class live, the index spine fits the class's
  index telescope and the major lies in the class's former at its parameters and the indices
  (the major domain's value, the old `GenClsSplit`/`hsplit` reading);
* `GenFam.fam` — the `RecFam` (`hsplit` from `Split` through the clause's `leaf`,
  `hconcl` by `projList` of the index tuple);
* `fam_leaf_mem_type` — a recursor's type law from the reading of its stored type.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory (GraphRecKit tagged unionSet mem_unionSet tagged_mem_unionSet tagged_inj)
open ConLeche.SetTheory.Tower (TeleS FitsS TeleEq HasTele HasListFun DefTeleS DefListFun
  projList projList_mkTower projList_pt ptAt ptAt_pos ptAt_zero)
open ConLeche (Name Expr ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]

/-! ## 1. The index tuple read back -/

/-- **A fitting index spine is its tuple's `projList`** (at a live class: at index sort `0`
every index is the point). -/
theorem TgtCls.projList_tupOf {C : TgtCls V} {M : Name → List Nat → V} {K : Nat}
    (h : C.Ok M K) {c : Nat} (hc : c < K) {xs is : List V} (hl : C.Live xs c)
    (his : FitsS (C.ids xs c) is) : projList (C.nIdx c) (C.tupOf c is) = is := by
  have hlen : is.length = C.nIdx c := his.length_eq
  by_cases hu : C.u c = 0
  · have h0 : TeleIn 0 (C.ids xs c) := by
      have := (h.cl c hc).idxOk _ _ hl.2 _ (h.lt_N hc); rw [← hu]; exact this
    rw [TgtCls.tupOf, hu, ptAt_zero, projList_pt, ← hlen]
    exact (List.eq_replicate_iff.mpr ⟨rfl, TgtCls.eq_pt_of_fitsS_teleIn_zero h0 his⟩).symm
  · rw [TgtCls.tupOf, ptAt_pos hu, projList_mkTower _ _ hlen]

/-! ## 2. The data -/

/-- **The generated family's data on values** (see the module docstring), carrying first-order
definability witnesses for the classes, telescopes, motives, minors, and `ih` data. -/
structure GenFam (V : Type w) [SetTheory V] (M : Name → List Nat → V) (K : Nat)
    (nT : Nat → Nat) where
  /-- the classes, one per recursor -/
  C : TgtCls V
  /-- the classes are clauses -/
  ok : C.Ok M K
  /-- the motive universe -/
  ℓ : Nat
  /-- the common prefix length (parameters, motives, minors) -/
  rP : Nat
  /-- first-order definability of the classes -/
  C_def : C.Def rP K
  /-- the prefix lies before the major -/
  hrP : ∀ c, c < K → rP ≤ nT c
  /-- recursor `c`'s value telescope (prefix, indices, major) -/
  T : (c : Nat) → TeleS V (nT c + 1)
  /-- each recursor's value telescope is first-order definable -/
  hT_def : ∀ c, HasTele (T c)
  /-- the motive's value at a prefix spine, a class, an index spine and a major -/
  mot : List V → Nat → List V → V → V
  /-- first-order definability of `mot` in `(xs, is, x)` -/
  hmot_def : ∀ c nXs nIs, DefFunCtx fun q : (Fin nXs → V) × (Fin nIs → V) × V =>
    mot (List.ofFn q.1) c (List.ofFn q.2.1) q.2.2
  /-- the minor's value at a prefix spine, a class and a constructor -/
  mn : List V → Nat → Nat → V
  /-- first-order definability of `mn` in `xs` -/
  hmn_def : ∀ c, c < K → ∀ j, j < C.nCt c → ∀ nXs, DefFun nXs fun v => mn (List.ofFn v) c j
  /-- the `ih` data at a prefix spine, a decoding -/
  ihd : List V → Nat → Nat → List V → List (GenIh V)
  /-- `ihd` length is independent of `(xs, fs)` -/
  ihd_len : ∀ xs c j fs, (ihd xs c j fs).length = (ihd [] c j []).length
  /-- first-order definability of each `ih` in `(xs, fs)` -/
  ihd_def : ∀ c, c < K → ∀ j, j < C.nCt c → ∀ (l : Nat) (hl : l < (ihd [] c j []).length)
    (nXs : Nat),
    let q0 := (ihd [] c j [])[l]
    ∃ (T0 : (Fin nXs → V) → (Fin (C.nF c j) → V) → TeleS V q0.n)
      (is0 : (Fin nXs → V) → (Fin (C.nF c j) → V) → List V → List V)
      (x0 : (Fin nXs → V) → (Fin (C.nF c j) → V) → List V → V),
      DefTeleS (nXs + C.nF c j) q0.n (fun v => T0 (ftake v) (fdrop v)) ∧
      (∀ xs fs bs, (is0 xs fs bs).length = (q0.is []).length) ∧
      DefList ((nXs + C.nF c j) + q0.n) (q0.is []).length (fun v =>
        is0 (ftake (ftake v)) (fdrop (ftake v)) (List.ofFn (fdrop v))) ∧
      DefListFun (nXs + C.nF c j) q0.n (fun v bs => x0 (ftake v) (fdrop v) bs) ∧
      ∀ xs fs q, (ihd (List.ofFn xs) c j (List.ofFn fs))[l]? = some q →
        q.t = q0.t ∧ ∃ hn : q.n = q0.n, (hn ▸ q.tele) = T0 xs fs ∧
          (∀ bs, q.is bs = is0 xs fs bs) ∧ (∀ bs, q.x bs = x0 xs fs bs)

namespace GenFam

variable {M : Name → List Nat → V} {K : Nat} {nT : Nat → Nat} (G : GenFam V M K nT)

/-- famKit's motive at the prefix spine `xs` (at an index tuple, read back). -/
@[expose] noncomputable def F (xs : List V) (c : Nat) (i x : V) : V :=
  G.mot xs c (projList (G.C.nIdx c) i) x

/-- famKit's calls at the prefix spine `xs`: the generated calls. -/
@[expose] def call (xs : List V) : Nat → Nat → List V → V → Prop :=
  genCall (G.ihd xs) G.C.tupOf

/-- famKit's step at the prefix spine `xs`: the generated step. -/
@[expose] noncomputable def st (xs : List V) : Nat × Nat × List V → V → V :=
  genStep (G.mn xs) (G.ihd xs) G.C.tupOf

/-! ### First-order definability of `F`, `call`, `st`, and `B` -/

private theorem list_ofFn_getD_eq {n : Nat} {L : List V} (hL : L.length = n) :
    (List.ofFn fun i : Fin n => L.getD i.val empty) = L := by
  apply List.ext_getElem (by simp [hL])
  intro i _ h2
  simp only [List.getElem_ofFn, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h2, Option.getD_some]

private theorem genIh_fits_congr {q : GenIh V} {n0 : Nat} {T0 : TeleS V n0}
    (hn : q.n = n0) (htele : (hn ▸ q.tele) = T0) (bs : List V) :
    FitsS q.tele bs ↔ FitsS T0 bs := by
  subst hn; subst htele; rfl

private theorem genIh_lamTele_congr {q : GenIh V} {n0 : Nat} {T0 : TeleS V n0}
    (hn : q.n = n0) (htele : (hn ▸ q.tele) = T0)
    {g : List V → V} {g' : List V → V} {hT : HasTele q.tele} {hT' : HasTele T0}
    {hg : HasListFun q.n g} {hg' : HasListFun n0 g'}
    (heq : ∀ bs, FitsS T0 bs → g bs = g' bs) :
    lamTele q.tele g hT hg = lamTele T0 g' hT' hg' := by
  subst hn; subst htele
  exact lamTele_congr q.tele fun bs hbs => heq bs hbs

theorem hF_defP {p nXs : Nat} {Xs : (Fin p → V) → List V} (hXs : DefList p nXs Xs) (c : Nat) :
    DefFunCtx fun q : (Fin p → V) × V × V => G.F (Xs q.1) c q.2.1 q.2.2 := by
  unfold DefFunCtx F
  dsimp only [DefCtx.arity, DefCtx.decode]
  have hL1 : DefList (p + (1 + 1)) nXs fun v => Xs (ftake v) :=
    ⟨fun v => hXs.length (ftake v), fun i hi => (hXs.getD i hi).comp fun j =>
      DefFun.ftake_proj (V := V) (k := p) (p := 1 + 1) j⟩
  have hL2 : DefList (p + (1 + 1)) (G.C.nIdx c) fun v => projList (G.C.nIdx c) (ftake (fdrop v) 0) :=
    ConLeche.SetTheory.Tower.DefList.projList_apply (G.C.nIdx c)
      ((DefFun.ftake_proj (V := V) (k := 1) (p := 1) 0).comp fun j =>
        DefFun.fdrop_proj (V := V) (k := p) (p := 1 + 1) j)
  exact ((G.hmot_def c nXs (G.C.nIdx c)).comp
    (T := fun v : Fin (p + (1 + 1)) → V =>
      ((fun i => (Xs (ftake v)).getD i.val empty : Fin nXs → V),
       (fun i => (projList (G.C.nIdx c) (ftake (fdrop v) 0)).getD i.val empty : Fin (G.C.nIdx c) → V),
       fdrop (fdrop v) 0))
    (fun idx => by fo_def [hL1.getD, hL2.getD])).congr fun v => by
      dsimp only [ftake]
      rw [list_ofFn_getD_eq (hXs.length _), list_ofFn_getD_eq (ConLeche.SetTheory.Tower.projList_length _ _)]

theorem hF_def_at (xs : List V) (c : Nat) :
    DefFunCtx fun q : V × V => G.F xs c q.1 q.2 := by
  have hXs : DefList 0 xs.length fun _ => xs := DefList.const xs
  have h := G.hF_defP (p := 0) hXs c
  exact (h.comp (T := fun v : Fin 2 → V => ((fun i : Fin 0 => i.elim0 : Fin 0 → V), v 0, v 1))
    fun idx => by fo_def).congr fun v => rfl

@[fo_def] theorem _root_.ConLeche.SetTheory.DefFun.genFam_F_apply {p : Nat}
    (G : GenFam V M K nT) (xs : List V) (c : Nat) {I X : (Fin p → V) → V}
    (hI : DefFun p I) (hX : DefFun p X) :
    DefFun p fun env => G.F xs c (I env) (X env) :=
  (G.hF_def_at xs c).comp (T := fun env => (I env, X env)) (fun idx => by fo_def [hI, hX])

@[fo_def] theorem _root_.ConLeche.SetModel.DefListFun.genFam_F_ih
    (G : GenFam V M K nT) (xs : List V) (q : GenIh V) :
    DefListFun 0 q.n fun _ bs => G.F xs q.t (G.C.tupOf q.t (q.is bs)) (q.x bs) :=
  DefListFun.of_defList fun _ _ _ _ hL => by fo_def

theorem hcallP {p nXs : Nat} {Xs : (Fin p → V) → List V} (hXs : DefList p nXs Xs)
    {c : Nat} (hc : c < K) {j : Nat} (hj : j < G.C.nCt c) :
    DefRelCtx fun q : (Fin p → V) × (Fin (G.C.nF c j) → V) × V =>
      G.call (Xs q.1) c j (List.ofFn q.2.1) q.2.2 := by
  unfold DefRelCtx call genCall
  dsimp only [DefCtx.arity, DefCtx.decode]
  let L := (G.ihd [] c j []).length
  let qlen := p + (G.C.nF c j + 1)
  have hL : DefRel qlen fun v => ∃ l, l < L ∧ ∃ q,
      (G.ihd (Xs (ftake v)) c j (List.ofFn (ftake (fdrop v))))[l]? = some q ∧
      ∃ bs, FitsS q.tele bs ∧
        fdrop (fdrop v) 0 = tagged q.t (G.C.tupOf q.t (q.is bs)) (q.x bs) := by
    refine DefRel.finExists_lt (V := V) (n := L) fun l hl => ?_
    obtain ⟨T0, is0, x0, hT0, his0len, his0, hx0, heq⟩ := G.ihd_def c hc j hj l hl nXs
    let q0 := (G.ihd [] c j [])[l]
    have hT0' : DefTeleS qlen q0.n fun v =>
        T0 (fun i => (Xs (ftake v)).getD i.val empty) (ftake (fdrop v)) :=
      (hT0.comp_tuple (Gs := fun idx v => fappend (fun i => (Xs (ftake v)).getD i.val empty)
          (ftake (fdrop v)) idx)
        (DefFun.fappend_apply
          (fun i => (hXs.getD i.val i.isLt).comp fun idx => DefFun.ftake_proj (V := V) (k := p) (p := G.C.nF c j + 1) idx)
          (fun i => (DefFun.ftake_proj (V := V) (k := G.C.nF c j) (p := 1) i).comp fun idx =>
            DefFun.fdrop_proj (V := V) (k := p) (p := G.C.nF c j + 1) idx))).congr fun v => by
        rw [ftake_fappend, fdrop_fappend]
    have hmatch : DefRel qlen fun v => ∃ bs,
        FitsS (T0 (fun i => (Xs (ftake v)).getD i.val empty) (ftake (fdrop v))) bs ∧
        fdrop (fdrop v) 0 = tagged q0.t
          (G.C.tupOf q0.t (is0 (fun i => (Xs (ftake v)).getD i.val empty) (ftake (fdrop v)) bs))
          (x0 (fun i => (Xs (ftake v)).getD i.val empty) (ftake (fdrop v)) bs) := by
      refine ConLeche.SetTheory.Tower.DefRel.exists_fitsS_and hT0' fun m E Lb hE hLb => ?_
      have his' : DefList m (q0.is []).length fun w =>
          is0 (fun i => (Xs (ftake (E w))).getD i.val empty) (ftake (fdrop (E w))) (Lb w) := by
        have hG1 : ∀ idx : Fin (nXs + G.C.nF c j + q0.n), DefFun m fun w =>
            fappend (fappend (fun i => (Xs (ftake (E w))).getD i.val empty)
              (ftake (fdrop (E w)))) (fun i => (Lb w).getD i.val empty) idx :=
          DefFun.fappend_apply
            (DefFun.fappend_apply
              (fun i => (hXs.getD i.val i.isLt).comp fun idx =>
                (DefFun.ftake_proj (V := V) (k := p) (p := G.C.nF c j + 1) idx).comp fun idx' => hE idx')
              (fun i => ((DefFun.ftake_proj (V := V) (k := G.C.nF c j) (p := 1) i).comp fun idx =>
                DefFun.fdrop_proj (V := V) (k := p) (p := G.C.nF c j + 1) idx).comp fun idx' => hE idx'))
            (fun i => hLb.getD i.val i.isLt)
        refine ⟨fun w => his0len _ _ _, fun i hi => ?_⟩
        · exact ((his0.getD i hi).comp hG1).congr fun w => by
            rw [ftake_fappend, fdrop_fappend, ftake_fappend, fdrop_fappend,
              list_ofFn_getD_eq (hLb.length w)]
      have hx' : DefFun m fun w =>
          x0 (fun i => (Xs (ftake (E w))).getD i.val empty) (ftake (fdrop (E w))) (Lb w) := by
        have hcomp := DefListFun.comp_tuple hx0
          (Gs := fun idx w => fappend (fun i => (Xs (ftake (E w))).getD i.val empty)
            (ftake (fdrop (E w))) idx)
          (DefFun.fappend_apply
            (fun i => (hXs.getD i.val i.isLt).comp fun idx =>
              (DefFun.ftake_proj (V := V) (k := p) (p := G.C.nF c j + 1) idx).comp fun idx' => hE idx')
            (fun i => ((DefFun.ftake_proj (V := V) (k := G.C.nF c j) (p := 1) i).comp fun idx =>
              DefFun.fdrop_proj (V := V) (k := p) (p := G.C.nF c j + 1) idx).comp fun idx' => hE idx'))
        exact DefListFun.apply_defList (hcomp.congr fun w bs _ => by rw [ftake_fappend, fdrop_fappend]) hLb
      have hV : DefFun m fun w => fdrop (fdrop (E w)) 0 :=
        ((DefFun.fdrop_proj (V := V) (k := G.C.nF c j) (p := 1) 0).comp fun idx =>
          DefFun.fdrop_proj (V := V) (k := p) (p := G.C.nF c j + 1) idx).comp fun idx => hE idx
      exact DefRel.eq_apply hV (DefFun.tagged_apply q0.t (DefFun.tgtCls_tupOf_apply G.C q0.t his') hx')
    exact hmatch.congr fun v => by
      have hlen : l < (G.ihd (Xs (ftake v)) c j (List.ofFn (ftake (fdrop v)))).length := by
        rw [G.ihd_len]; exact hl
      let q := (G.ihd (Xs (ftake v)) c j (List.ofFn (ftake (fdrop v))))[l]'hlen
      have hq : (G.ihd (Xs (ftake v)) c j (List.ofFn (ftake (fdrop v))))[l]? = some q :=
        List.getElem?_eq_getElem hlen
      have hXsEq : Xs (ftake v) = List.ofFn fun i : Fin nXs => (Xs (ftake v)).getD i.val empty :=
        (list_ofFn_getD_eq (hXs.length _)).symm
      rw [hXsEq] at hq
      obtain ⟨ht, hn, htele, his, hx⟩ := heq _ _ q hq
      rw [← hXsEq] at hq
      have hfits := genIh_fits_congr hn htele
      constructor
      · rintro ⟨bs, hbs, htag⟩
        refine ⟨q, hq, bs, (hfits bs).mpr hbs, ?_⟩
        rw [ht, his, hx]; exact htag
      · rintro ⟨q', hq', bs, hbs, htag⟩
        rw [hq] at hq'; obtain rfl := Option.some.inj hq'
        refine ⟨bs, (hfits bs).mp hbs, ?_⟩
        rw [← ht, ← his, ← hx]; exact htag
  exact hL.congr fun v => by
    constructor
    · rintro ⟨l, _, q, hq, bs, hbs, htag⟩
      exact ⟨q, List.mem_of_getElem? hq, bs, hbs, htag⟩
    · rintro ⟨q, hmem, bs, hbs, htag⟩
      obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.mp hmem
      have hll : l < L := by dsimp only [L]; rw [← G.ihd_len (Xs (ftake v)) c j (List.ofFn (ftake (fdrop v)))]; exact hl
      exact ⟨l, hll, _, List.getElem?_eq_getElem hl, bs, hbs, htag⟩

theorem hcall_def_at (xs : List V) {c : Nat} (hc : c < K) {j : Nat} (hj : j < G.C.nCt c) :
    DefRelCtx fun q : (Fin (G.C.nF c j) → V) × V => G.call xs c j (List.ofFn q.1) q.2 := by
  have hXs : DefList 0 xs.length fun _ => xs := DefList.const xs
  have h := G.hcallP (p := 0) hXs hc hj
  exact (h.comp (T := fun v : Fin (G.C.nF c j + 1) → V =>
    ((fun i : Fin 0 => i.elim0 : Fin 0 → V), ftake v, fdrop v 0))
    fun idx => by fo_def).congr fun v => Iff.rfl

theorem hstP {p nXs : Nat} {Xs : (Fin p → V) → List V} (hXs : DefList p nXs Xs)
    {c : Nat} (hc : c < K) {j : Nat} (hj : j < G.C.nCt c) :
    DefFunCtx fun q : (Fin p → V) × (Fin (G.C.nF c j) → V) × V =>
      G.st (Xs q.1) (c, j, List.ofFn q.2.1) q.2.2 := by
  unfold DefFunCtx st genStep
  dsimp only [DefCtx.arity, DefCtx.decode]
  let L := (G.ihd [] c j []).length
  let qlen := p + (G.C.nF c j + 1)
  have hmn : DefFun qlen fun v => G.mn (Xs (ftake v)) c j := by
    have hm := (G.hmn_def c hc j hj nXs).comp (k := qlen) fun i =>
      (hXs.getD i.val i.isLt).comp fun idx => DefFun.ftake_proj (V := V) (k := p) (p := G.C.nF c j + 1) idx
    exact hm.congr fun v => by rw [list_ofFn_getD_eq (hXs.length _)]
  have hfs : DefList qlen (G.C.nF c j) fun v => List.ofFn (ftake (fdrop v)) :=
    DefList.ofFn (V := V) fun idx =>
      (DefFun.ftake_proj (V := V) (k := G.C.nF c j) (p := 1) idx).comp fun idx' =>
        DefFun.fdrop_proj (V := V) (k := p) (p := G.C.nF c j + 1) idx'
  have hihs : DefList qlen L fun v =>
      (G.ihd (Xs (ftake v)) c j (List.ofFn (ftake (fdrop v)))).map fun q =>
        genIhVal G.C.tupOf (fdrop (fdrop v) 0) q := by
    refine ⟨fun v => by simp [G.ihd_len, L], fun l hl => ?_⟩
    obtain ⟨T0, is0, x0, hT0, his0len, his0, hx0, heq⟩ := G.ihd_def c hc j hj l hl nXs
    let q0 := (G.ihd [] c j [])[l]
    have hT0' : DefTeleS qlen q0.n fun v =>
        T0 (fun i => (Xs (ftake v)).getD i.val empty) (ftake (fdrop v)) :=
      (hT0.comp_tuple (Gs := fun idx v => fappend (fun i => (Xs (ftake v)).getD i.val empty)
          (ftake (fdrop v)) idx)
        (DefFun.fappend_apply
          (fun i => (hXs.getD i.val i.isLt).comp fun idx => DefFun.ftake_proj (V := V) (k := p) (p := G.C.nF c j + 1) idx)
          (fun i => (DefFun.ftake_proj (V := V) (k := G.C.nF c j) (p := 1) i).comp fun idx =>
            DefFun.fdrop_proj (V := V) (k := p) (p := G.C.nF c j + 1) idx))).congr fun v => by
        rw [ftake_fappend, fdrop_fappend]
    have hlamB : ConLeche.SetTheory.Tower.DefListFun qlen q0.n fun v bs =>
        app (fdrop (fdrop v) 0) (tagged q0.t (G.C.tupOf q0.t
          (is0 (fun i => (Xs (ftake v)).getD i.val empty) (ftake (fdrop v)) bs))
          (x0 (fun i => (Xs (ftake v)).getD i.val empty) (ftake (fdrop v)) bs)) :=
      ConLeche.SetTheory.Tower.DefListFun.of_defList fun m E Lb hE hLb => by
        have his' : DefList m (q0.is []).length fun w =>
            is0 (fun i => (Xs (ftake (E w))).getD i.val empty) (ftake (fdrop (E w))) (Lb w) := by
          have hG1 : ∀ idx : Fin (nXs + G.C.nF c j + q0.n), DefFun m fun w =>
              fappend (fappend (fun i => (Xs (ftake (E w))).getD i.val empty)
                (ftake (fdrop (E w)))) (fun i => (Lb w).getD i.val empty) idx :=
            DefFun.fappend_apply
              (DefFun.fappend_apply
                (fun i => (hXs.getD i.val i.isLt).comp fun idx =>
                  (DefFun.ftake_proj (V := V) (k := p) (p := G.C.nF c j + 1) idx).comp fun idx' => hE idx')
                (fun i => ((DefFun.ftake_proj (V := V) (k := G.C.nF c j) (p := 1) i).comp fun idx =>
                  DefFun.fdrop_proj (V := V) (k := p) (p := G.C.nF c j + 1) idx).comp fun idx' => hE idx'))
              (fun i => hLb.getD i.val i.isLt)
          refine ⟨fun w => his0len _ _ _, fun i hi => ?_⟩
          · exact ((his0.getD i hi).comp hG1).congr fun w => by
              rw [ftake_fappend, fdrop_fappend, ftake_fappend, fdrop_fappend,
                list_ofFn_getD_eq (hLb.length w)]
        have hx' : DefFun m fun w =>
            x0 (fun i => (Xs (ftake (E w))).getD i.val empty) (ftake (fdrop (E w))) (Lb w) := by
          have hcomp := DefListFun.comp_tuple hx0
            (Gs := fun idx w => fappend (fun i => (Xs (ftake (E w))).getD i.val empty)
              (ftake (fdrop (E w))) idx)
            (DefFun.fappend_apply
              (fun i => (hXs.getD i.val i.isLt).comp fun idx =>
                (DefFun.ftake_proj (V := V) (k := p) (p := G.C.nF c j + 1) idx).comp fun idx' => hE idx')
              (fun i => ((DefFun.ftake_proj (V := V) (k := G.C.nF c j) (p := 1) i).comp fun idx =>
                DefFun.fdrop_proj (V := V) (k := p) (p := G.C.nF c j + 1) idx).comp fun idx' => hE idx'))
          exact DefListFun.apply_defList (hcomp.congr fun w bs _ => by rw [ftake_fappend, fdrop_fappend]) hLb
        have hG : DefFun m fun w => fdrop (fdrop (E w)) 0 :=
          ((DefFun.fdrop_proj (V := V) (k := G.C.nF c j) (p := 1) 0).comp fun idx =>
            DefFun.fdrop_proj (V := V) (k := p) (p := G.C.nF c j + 1) idx).comp fun idx => hE idx
        fo_def [hG, hx', DefFun.tgtCls_tupOf_apply G.C q0.t his']
    have hlam : DefFun qlen fun v =>
        lamTele (T0 (fun i => (Xs (ftake v)).getD i.val empty) (ftake (fdrop v)))
          (fun bs => app (fdrop (fdrop v) 0) (tagged q0.t (G.C.tupOf q0.t
            (is0 (fun i => (Xs (ftake v)).getD i.val empty) (ftake (fdrop v)) bs))
            (x0 (fun i => (Xs (ftake v)).getD i.val empty) (ftake (fdrop v)) bs)))
          (hT0'.at _) (hlamB.at _) :=
      DefFun.lamTele_apply hT0' hlamB
    exact hlam.congr fun v => by
      have hlen : l < (G.ihd (Xs (ftake v)) c j (List.ofFn (ftake (fdrop v)))).length := by
        rw [G.ihd_len]; exact hl
      let q := (G.ihd (Xs (ftake v)) c j (List.ofFn (ftake (fdrop v))))[l]'hlen
      have hq : (G.ihd (Xs (ftake v)) c j (List.ofFn (ftake (fdrop v))))[l]? = some q :=
        List.getElem?_eq_getElem hlen
      have hXsEq : Xs (ftake v) = List.ofFn fun i : Fin nXs => (Xs (ftake v)).getD i.val empty :=
        (list_ofFn_getD_eq (hXs.length _)).symm
      rw [hXsEq] at hq
      obtain ⟨ht, hn, htele, his, hx⟩ := heq _ _ q hq
      rw [← hXsEq] at hq
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, hq, Option.map_some, Option.getD_some]
      unfold genIhVal
      refine (genIh_lamTele_congr hn htele fun bs _ => ?_).symm
      rw [ht, his, hx]
  exact DefFun.appList_apply hmn (DefList.append hfs hihs)

theorem hst_def_at (xs : List V) {c : Nat} (hc : c < K) {j : Nat} (hj : j < G.C.nCt c) :
    DefFunCtx fun q : (Fin (G.C.nF c j) → V) × V => G.st xs (c, j, List.ofFn q.1) q.2 := by
  have hXs : DefList 0 xs.length fun _ => xs := DefList.const xs
  have h := G.hstP (p := 0) hXs hc hj
  exact (h.comp (T := fun v : Fin (G.C.nF c j + 1) → V =>
    ((fun i : Fin 0 => i.elim0 : Fin 0 → V), ftake v, fdrop v 0))
    fun idx => by fo_def).congr fun v => rfl

/-- **famKit's premises at the classes `C`** at the prefix spine `xs`. -/
@[expose] def GoodAt (C : TgtCls V) (xs : List V) : Prop :=
  (∀ c, c < K → ∀ i, i ∈ˢ C.Is xs c → ∀ x, x ∈ˢ app (C.Cr xs c) i →
    G.F xs c i x ∈ˢ (univ G.ℓ : V)) ∧
  (∀ c, c < K → ∀ j, j < C.nCt c → ∀ (i : V) (fs : List V),
    i ∈ˢ C.Is xs c → C.fit xs c i j fs → ∀ g : V,
    (∀ v, v ∈ˢ unionSet K (C.Is xs) (C.Cr xs) → G.call xs c j fs v →
      app g v ∈ˢ famMot K (G.F xs) v) →
    G.st xs (c, j, fs) g ∈ˢ G.F xs c i (C.injX c j fs)) ∧
  (G.ℓ ≠ 0 → ∀ c, c < K → (C.D c).w (C.ψ c) = 0 → ∀ i, i ∈ˢ C.Is xs c →
    ∀ j fs j' fs', C.fit xs c i j fs → C.fit xs c i j' fs' → j = j' ∧ fs = fs') ∧
  C.ClassInd K (G.call xs) xs

/-- famKit's premises at the family's classes. -/
@[expose] def Good (xs : List V) : Prop := G.GoodAt G.C xs

/-- **The classes guarded by `Good`**: the family's classes where famKit's premises hold, empty
elsewhere. -/
@[expose] def C' : TgtCls V := { G.C with G := fun c xs => G.C.G c xs ∧ G.Good xs }

theorem ok' : G.C'.Ok M K := ⟨G.ok.cl, G.ok.mem⟩

theorem live'_iff {xs : List V} {c : Nat} : G.C'.Live xs c ↔ G.C.Live xs c ∧ G.Good xs := by
  simp only [TgtCls.Live, C']
  exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨⟨a, c⟩, b⟩, fun ⟨⟨a, c⟩, b⟩ => ⟨⟨a, b⟩, c⟩⟩

theorem Is'_of {xs : List V} (h : G.Good xs) : G.C'.Is xs = G.C.Is xs := by
  funext c
  by_cases hl : G.C.Live xs c
  · rw [TgtCls.Is_of ((G.live'_iff).mpr ⟨hl, h⟩), TgtCls.Is_of hl]; rfl
  · rw [TgtCls.Is_of_not (fun h' => hl ((G.live'_iff).mp h').1), TgtCls.Is_of_not hl]

theorem Is'_of_not {xs : List V} (h : ¬ G.Good xs) (c : Nat) : G.C'.Is xs c = empty :=
  TgtCls.Is_of_not fun h' => h ((G.live'_iff).mp h').2

/-- **famKit's premises at the guarded classes, everywhere**: from `Good` where it holds,
vacuously elsewhere. -/
theorem goodAt' (xs : List V) : G.GoodAt G.C' xs := by
  by_cases h : G.Good xs
  · have hIs := G.Is'_of h
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hIs]; exact h1
    · rw [hIs]; exact h2
    · rw [hIs]; exact h3
    · simp only [TgtCls.ClassInd] at h4 ⊢
      rw [hIs]; exact h4
  · have he : ∀ c i, ¬ i ∈ˢ G.C'.Is xs c := fun c i hi => by
      rw [G.Is'_of_not h c] at hi; exact not_mem_empty i hi
    refine ⟨fun c _ i hi => absurd hi (he c i), fun c _ j _ i _ hi => absurd hi (he c i),
      fun _ c _ _ i hi => absurd hi (he c i), fun P _ _ v hv => ?_⟩
    obtain ⟨c, -, i, hi, -⟩ := mem_unionSet.mp hv
    exact absurd hi (he c i)

/-- **The kit at a prefix spine**, total. -/
@[expose] noncomputable def kit (xs : List V) :
    GraphRecKit G.ℓ (unionSet K (G.C'.Is xs) (G.C'.Cr xs)) :=
  G.C'.kitAt G.ok' G.ℓ xs (G.call xs) (G.F xs) (G.st xs)
    (fun _ hc _ hj => G.hcall_def_at xs hc hj)
    (fun c _ => G.hF_def_at xs c)
    (fun _ hc _ hj => G.hst_def_at xs hc hj)
    (G.goodAt' xs).1 (G.goodAt' xs).2.1 (G.goodAt' xs).2.2.1 (G.goodAt' xs).2.2.2

theorem kit_B (xs : List V) : (G.kit xs).B = famMot K (G.F xs) := rfl
theorem kit_st (xs : List V) : (G.kit xs).st = famStV (K := K) G.C'.nCt G.C'.nF (G.st xs) := rfl
theorem kit_pred (xs : List V) :
    (G.kit xs).pred = famPredV (K := K) (G.C'.Is xs) (G.C'.Cr xs) G.C'.nCt G.C'.nF (G.call xs)
      (hasSep_famPredV (K := K) (G.C'.Is xs) (G.C'.Cr xs) G.C'.nCt G.C'.nF (G.call xs)
        (fun _ hc _ hj => G.hcall_def_at xs hc hj)) := rfl
theorem kit_Dec (xs : List V) :
    (G.kit xs).Dec = famDecV (K := K) (G.C'.Is xs) G.C'.injX G.C'.nCt G.C'.nF (G.C'.fit xs) := rfl

/-- Recursor `c`'s body at a spine: the motive at the prefix, the indices and the major. -/
@[expose] noncomputable def B (c : Nat) (as : List V) : V :=
  G.mot (as.dropLast.take G.rP) c (as.dropLast.drop G.rP) (as.getLastD pt)

theorem hB_def (c : Nat) : HasListFun (nT c + 1) (G.B c) := by
  refine ConLeche.SetTheory.Tower.DefListFun.of_defList fun m _ L _ hL => ?_
  have hdropLast : DefList m (nT c) fun v => (L v).dropLast := DefList.dropLast hL
  have hxs : DefList m (min G.rP (nT c)) fun v => (L v).dropLast.take G.rP :=
    DefList.take G.rP hdropLast
  have his : DefList m (nT c - G.rP) fun v => (L v).dropLast.drop G.rP :=
    DefList.drop G.rP hdropLast
  have hx : DefFun m fun v => (L v).getLastD pt :=
    ConLeche.SetModel.DefFun.list_getLastD_apply hL DefFun.pt
  exact ((G.hmot_def c (min G.rP (nT c)) (nT c - G.rP)).comp
    (T := fun v : Fin m → V =>
      ((fun i => ((L v).dropLast.take G.rP).getD i.val empty : Fin (min G.rP (nT c)) → V),
       (fun i => ((L v).dropLast.drop G.rP).getD i.val empty : Fin (nT c - G.rP) → V),
       (L v).getLastD pt))
    (fun idx => by fo_def [hxs.getD, his.getD, hx])).congr fun v => by
      rw [list_ofFn_getD_eq (hxs.length v), list_ofFn_getD_eq (his.length v)]
      rfl

/-! ## 3. The recursor side's reading and the family -/

/-- **The recursor side's reading** (the one row the family asks of the run): at a fitting
recursor spine the prefix is `Good`, the class live, the index spine fits the class's index
telescope and the major lies in the class's former at its parameters and the indices. -/
@[expose] def Split : Prop :=
  ∀ c, c < K → ∀ (ps : List V) (x : V), FitsS (G.T c) (ps ++ [x]) →
    G.Good (ps.take G.rP) ∧ G.C.Live (ps.take G.rP) c ∧
    FitsS (G.C.ids (ps.take G.rP) c) (ps.drop G.rP) ∧
    x ∈ˢ appList (M ((G.C.D c).member (G.C.m c)) ((G.C.D c).lps.map (G.C.ψ c)))
      (G.C.ps c (ps.take G.rP) ++ ps.drop G.rP)

variable {G}

theorem split_mem (hS : G.Split) {c : Nat} (hc : c < K) {ps : List V} {x : V}
    (hfit : FitsS (G.T c) (ps ++ [x])) :
    G.C.tupOf c (ps.drop G.rP) ∈ˢ G.C'.Is (ps.take G.rP) c ∧
      x ∈ˢ app (G.C'.Cr (ps.take G.rP) c) (G.C.tupOf c (ps.drop G.rP)) := by
  obtain ⟨hg, hl, his, hx⟩ := hS c hc ps x hfit
  exact TgtCls.split_of_former G.ok' hc ((G.live'_iff).mpr ⟨hl, hg⟩) his hx

variable (G) in
/-- **The generated family** (`RecFam`), at the recursor side's reading. -/
@[expose] noncomputable def fam (hS : G.Split) : RecFam V G.ℓ K nT where
  rP := fun _ => G.rP
  T := G.T
  B := G.B
  Is := G.C'.Is
  Cr := G.C'.Cr
  tupOf := G.C.tupOf
  kit := G.kit
  hT_def := G.hT_def
  hB_def := G.hB_def
  rawRec := fun c as =>
    if hc : c < K then
      G.C.rawAt K G.ℓ (as.dropLast.take G.rP) (G.call (as.dropLast.take G.rP))
        (G.F (as.dropLast.take G.rP)) (G.st (as.dropLast.take G.rP))
        (fun c hc j hj => G.hcall_def_at (as.dropLast.take G.rP) hc hj)
        (fun c _ => G.hF_def_at (as.dropLast.take G.rP) c)
        (fun c hc j hj => G.hst_def_at (as.dropLast.take G.rP) hc hj)
        (tagged c (G.C.tupOf c (as.dropLast.drop G.rP)) (as.getLastD pt))
    else empty
  hraw_def := fun c => by
    by_cases hc : c < K
    · refine ConLeche.SetTheory.Tower.DefListFun.of_defList fun m _ L _ hL => ?_
      have hdropLast : DefList m (nT c) fun v => (L v).dropLast := DefList.dropLast hL
      have hxs0 := DefList.take G.rP hdropLast
      have hxs : DefList m G.rP fun v => (L v).dropLast.take G.rP :=
        ⟨fun v => by rw [hxs0.length v, Nat.min_eq_left (G.hrP c hc)],
         fun i hi => hxs0.getD i (by have := G.hrP c hc; omega)⟩
      have his : DefList m (nT c - G.rP) fun v => (L v).dropLast.drop G.rP :=
        DefList.drop G.rP hdropLast
      have hx : DefFun m fun v => (L v).getLastD pt :=
        ConLeche.SetModel.DefFun.list_getLastD_apply hL DefFun.pt
      have hU : DefFun m fun v => tagged c (G.C.tupOf c ((L v).dropLast.drop G.rP)) ((L v).getLastD pt) :=
        by fo_def [his, hx]
      have hraw := DefFun.tgtCls_rawAt_apply (ℓ := G.ℓ) G.ok G.C_def hxs
        (call := fun env => G.call ((L env).dropLast.take G.rP))
        (F := fun env => G.F ((L env).dropLast.take G.rP))
        (st := fun env => G.st ((L env).dropLast.take G.rP))
        (hcall_def := fun env _ hc' _ hj => G.hcall_def_at ((L env).dropLast.take G.rP) hc' hj)
        (hF_def := fun env c' _ => G.hF_def_at ((L env).dropLast.take G.rP) c')
        (hst_def := fun env _ hc' _ hj => G.hst_def_at ((L env).dropLast.take G.rP) hc' hj)
        (fun _ hc' _ hj => G.hcallP hxs hc' hj)
        (fun c' _ => G.hF_defP hxs c')
        (fun _ hc' _ hj => G.hstP hxs hc' hj)
        hU
      exact hraw.congr fun v => by rw [dite_eq_left hc]
    · exact (DefListFun.constV (V := V) empty).congr fun _ _ _ => by rw [dite_eq_right hc]
  hraw_eq := fun c hc as has => by
    rw [dite_eq_left hc]
    have heq := has.eq_dropLast
    have has' : FitsS (G.T c) (as.dropLast ++ [as.getLastD pt]) := heq ▸ has
    obtain ⟨hg, -⟩ := hS c hc as.dropLast (as.getLastD pt) has'
    have hIs := (G.Is'_of hg).symm
    let xs := as.dropLast.take G.rP
    let u := tagged c (G.C.tupOf c (as.dropLast.drop G.rP)) (as.getLastD pt)
    have hcongr : G.C.rawAt K G.ℓ xs (G.call xs) (G.F xs) (G.st xs)
          (fun _ hc' _ hj => G.hcall_def_at xs hc' hj)
          (fun c' _ => G.hF_def_at xs c')
          (fun _ hc' _ hj => G.hst_def_at xs hc' hj) u =
        G.C'.rawAt K G.ℓ xs (G.call xs) (G.F xs) (G.st xs)
          (fun _ hc' _ hj => G.hcall_def_at xs hc' hj)
          (fun c' _ => G.hF_def_at xs c')
          (fun _ hc' _ hj => G.hst_def_at xs hc' hj) u :=
      famRecAtRaw_congr (fun c' _ => congrFun hIs c') (fun _ _ => rfl)
        (fun _ _ _ _ _ _ _ _ => Iff.rfl) (fun _ _ _ _ _ _ _ _ => Iff.rfl)
        (fun _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl) u
    exact hcongr.trans (G.C'.rawAt_eq_kitAt G.ok' G.ℓ xs (G.call xs) (G.F xs) (G.st xs)
      (fun _ hc' _ hj => G.hcall_def_at xs hc' hj)
      (fun c' _ => G.hF_def_at xs c')
      (fun _ hc' _ hj => G.hst_def_at xs hc' hj)
      (G.goodAt' xs).1 (G.goodAt' xs).2.1 (G.goodAt' xs).2.2.1 (G.goodAt' xs).2.2.2 u)
  hrP := G.hrP
  hsplit := fun c hc ps x hfit => split_mem hS hc hfit
  hconcl := fun c hc ps x hfit => by
    obtain ⟨-, hl, his, -⟩ := hS c hc ps x hfit
    show famMot K (G.F _) _ = _
    rw [famMot_tagged hc, F, TgtCls.projList_tupOf G.ok hc hl his, B]
    simp

/-! ## 4. famKit's premises from the generated rule's rows -/

/-- **`Good` from the generated rows** at a prefix spine: the motive is a family in `univ ℓ`
over the classes' fitting index spines and majors (`hmot`), every `ih` of a decoding calls a
major of the classes (`hcall`), the minor applied to the fields and values of the `ih` binders'
types lands in the motive at the constructed element (`hminor`: the minor premise's type), the
large elimination criterion (`hlic`) and the class induction (`hind`). -/
theorem good_of {xs : List V}
    (hmot : ∀ c, c < K → G.C.Live xs c → ∀ is, FitsS (G.C.ids xs c) is →
      ∀ x, x ∈ˢ app (G.C.Cr xs c) (G.C.tupOf c is) → G.mot xs c is x ∈ˢ (univ G.ℓ : V))
    (hcall : ∀ c, c < K → ∀ j, j < G.C.nCt c → ∀ (i : V) (fs : List V),
      i ∈ˢ G.C.Is xs c → G.C.fit xs c i j fs → ∀ q ∈ G.ihd xs c j fs, q.t < K ∧
        ∀ bs, FitsS q.tele bs →
          tagged q.t (G.C.tupOf q.t (q.is bs)) (q.x bs) ∈ˢ unionSet K (G.C.Is xs) (G.C.Cr xs))
    (hminor : ∀ c, c < K → ∀ j, j < G.C.nCt c → ∀ (i : V) (fs : List V),
      i ∈ˢ G.C.Is xs c → G.C.fit xs c i j fs →
      ∀ hs : List V, hs.length = (G.ihd xs c j fs).length →
      (∀ (l : Nat) (q : GenIh V) (h : V), (G.ihd xs c j fs)[l]? = some q → hs[l]? = some h →
        h ∈ˢ piTele q.tele fun bs => G.F xs q.t (G.C.tupOf q.t (q.is bs)) (q.x bs)) →
      appList (G.mn xs c j) (fs ++ hs) ∈ˢ G.F xs c i (G.C.injX c j fs))
    (hlic : G.ℓ ≠ 0 → ∀ c, c < K → (G.C.D c).w (G.C.ψ c) = 0 → ∀ i, i ∈ˢ G.C.Is xs c →
      ∀ j fs j' fs', G.C.fit xs c i j fs → G.C.fit xs c i j' fs' → j = j' ∧ fs = fs')
    (hind : G.C.ClassInd K (G.call xs) xs) : G.Good xs := by
  refine ⟨fun c hc i hi x hx => ?_, fun c hc j hj i fs hi hf g hg => ?_, hlic, hind⟩
  · obtain ⟨hl, is, his, rfl⟩ := TgtCls.Is_cases hi
    rw [F, TgtCls.projList_tupOf G.ok hc hl his]
    exact hmot c hc hl is his x hx
  · have hF : ∀ c, c < K → ∀ i, i ∈ˢ G.C.Is xs c → ∀ x, x ∈ˢ app (G.C.Cr xs c) i →
        G.F xs c i x ∈ˢ (univ G.ℓ : V) := fun c hc i hi x hx => by
      obtain ⟨hl, is, his, rfl⟩ := TgtCls.Is_cases hi
      rw [F, TgtCls.projList_tupOf G.ok hc hl his]
      exact hmot c hc hl is his x hx
    exact genStepS_mem (fun _ _ => DefListFun.of_defList fun _ _ _ _ hL => by fo_def)
      (fun q => DefListFun.of_defList fun _ _ _ _ hL => by fo_def)
      hF (hcall c hc j hj i fs hi hf) (hminor c hc j hj i fs hi hf) hg

end GenFam

end ConLeche.Model
