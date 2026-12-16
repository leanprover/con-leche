module

import ConLeche.Model.Inductives.GenClsData
public import ConLeche.Model.Inductives.GenFrame
import ConLeche.Model.Inductives.GenRuleDec
import ConLeche.Verify.IndFrame

public section

/-!
# The generated calls land in their hole, at a plain block (task NOTERM, Gen bulk G11)

`GenCallCrest` (`GenClsData.lean`, the one row `genClsS_classInd` — the class induction at a
block whose recursors' classes are all members — asks of the generated calls) at the run's
family `genIhd`, reduced to the walked-field row `GenWalkDom`:

* `genIhdS_x` — an `ih`'s applied field is the decoding's field `i` applied along the `ih`
  telescope (the generator's syntax: the declared fields are opened at the rule prefix, the
  `ih` binders at the rule frame, `setFs` reads them back);
* `GenWalkDom` — **the walked field read at the frame is the clause's field domain**: at a hole
  fit at a tuple `Y`, recursive field `i`'s `ih` telescope fits the callee's index telescope and
  the clause's `i`-th field domain at `Y`'s holes is `∀ a⃗, hole_t (indices)` over the `ih`
  telescope.  This is the positivity walk's content (the walked normal form `x.tyN` of the
  declared field, its node agreement K.53′ `classFieldsAgree`, and the crest `LfpCtorReads`):
  the old route `genCall_data` / `k53_rename` / `fieldCall_core` read both sides as Terms; on
  values it needs the walk's whnf soundness at the datum entry, a positivity-walk record that has
  no value form yet — so it is the premise, stated exactly;
* `genCallCrestS_of` — `GenCallCrest` at a plain block from `GenWalkDom`, the run's callee
  facts (`GenRuleRun.callee`) and the declared field count;
* `genClsS_classInd_walk` — the class induction at a plain block (`hind`) from those.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory (InTupleSpace TupleLe)
open ConLeche.SetTheory.Tower (TeleS FitsS teleNth)
open ConLeche (Expr Name ConstantVal ClassGen ClassRead ClassCtor ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]

/-! ## 1. The applied field of an `ih` -/

/-- The frame's valuation reads the decoding's field `i` at its level `rP + i`. -/
theorem setFs_frame_field {xs fs : List V} {i D : Nat} (hD : xs.length + i < D)
    (hi : i < fs.length) (as : List V) :
    setFs (setFs σ₀ 0 (xs ++ fs)) D as (xs.length + i) = fs.getD i empty := by
  rw [setFs_lt as hD]
  have h := setFs_at (xs ++ fs) (σ := (σ₀ : Nat → V)) (i := 0) (k := xs.length + i)
    (by simp; omega)
  rw [Nat.zero_add] at h
  rw [h, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]

/-- **An `ih`'s applied field is the decoding's field applied** along the `ih` telescope: the
`ih` of the recursive field `r = (i, t, tele)` applies the field variable `fvar (rP + i)` to the
`ih` binders `fvar (rP + nF + k)`, read at the frame's values. -/
theorem genIhdS_x {M : Name → List Nat → V} {φ : Name → Nat} {g : ClassGen} {rd : ClassRead}
    {xs fs : List V} {c j : Nat} {x : ClassCtor} (hxe : genCtorAt g rd c j = x)
    {fvs : List Expr} {res : Expr}
    (hop : ConLeche.openPisAtFvars x.nF x.tyD g.pre.length = some (fvs, res))
    (hxl : xs.length = g.pre.length) (hfl : fs.length = x.nF)
    {l : Nat} {r : Nat × Nat × Nat} (hr : x.recs[l]? = some r) {q : GenIh V}
    (hq : (genIhd M φ g rd xs c j fs)[l]? = some q) :
    ∀ as, as.length = q.n → q.x as = appList (fs.getD r.1 empty) as := by
  subst hxe
  unfold genIhd at hq
  rw [List.getElem?_map, hr, Option.map_some, Option.some.injEq] at hq
  subst hq
  have hi : r.1 < (genCtorAt g rd c j).nF := ClassCtor.recs_lt (List.mem_of_getElem? hr)
  have hfvl := ConLeche.Verify.openPisAtFvars_length _ hop
  obtain ⟨ty, hfv⟩ := ConLeche.openPisAtFvars_index _ _ _ hop r.1 (fvs.getD r.1 default)
    (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl)
  intro as has
  simp only [hop, Option.map_some, Option.getD_some] at has ⊢
  generalize hP : g.ihParts r.2.1 r.2.2
    (((ConLeche.targetPiDomsWith fvs (genCtorAt g rd c j).tyN).getD []).getD r.1 default)
    (g.pre.length + (genCtorAt g rd c j).nF) = P
  -- the `ih` binders are the frame's next free variables
  have hbs : ∀ (k : Nat) (y : Expr), (P.getD ([], [])).1[k]? = some y →
      ∃ ty, y = .fvar (g.pre.length + (genCtorAt g rd c j).nF + k) ty := by
    cases P with
    | none => intro k y hk; exact nomatch hk
    | some p =>
      obtain ⟨bs, idx⟩ := p
      unfold ClassGen.ihParts at hP
      obtain ⟨⟨ys, leaf⟩, hop2, hP⟩ := Option.bind_eq_some_iff.mp hP
      simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hP
      obtain ⟨rfl, -⟩ := hP
      exact ConLeche.openPisAtFvars_index _ _ _ hop2
  rw [eval_mkAppN, ← List.foldl_map (g := fun v (a : V) => app v a), hfv, eval_fvar]
  have hlen : ((P.getD ([], [])).1).length = as.length := by
    rw [has, hP, List.length_map]
  rw [eval_fvars_setFsAt _ _ hbs (by omega), hlen, List.take_length, ← hxl,
    setFs_frame_field (by omega) (by omega)]
  rfl

/-! ## 2. The walked field read at the frame -/

/-- **The walked field read at the frame is the clause's field domain** — the premise of the
own-group landing, the positivity walk's content on values: at a hole fit of constructor `j` of
a live class `c` at a tuple `Y` below the carrier, the `l`-th `ih` (recursive field `r.1`) has
index arguments fitting the callee's index telescope along its own telescope, and the clause's
field domain `r.1` at `Y`'s holes (after the earlier fields) is `∀ a⃗, hole_{t} (indices)` over
the `ih` telescope.  Producer: the positivity walk's soundness at the datum entry (the walked
normal form `x.tyN` of the declared field with the node agreement `classFieldsAgree`, read
against the canonical crest `LfpCtorReads`). -/
@[expose] def GenWalkDom (C : TgtCls V) (K : Nat) (D : LfpDatum V) (ψ : Name → Nat)
    (ps : List V → List V) (g : ClassGen) (rd : ClassRead)
    (ihd : List V → Nat → Nat → List V → List (GenIh V)) (xs : List V) : Prop :=
  ∀ Y, InTupleSpace (D.w ψ) D.N (D.idx ψ (ps xs)) Y →
    TupleLe D.N (D.idx ψ (ps xs)) Y (D.carrier ψ (ps xs)) →
    ∀ c, c < K → C.Live xs c → ∀ t, t ∈ˢ D.idx ψ (ps xs) (C.m c) →
    ∀ j fs, D.HFits ψ (ps xs) Y t (C.m c) j fs →
    ∀ (l : Nat) (r : Nat × Nat × Nat) (q : GenIh V), (genCtorAt g rd c j).recs[l]? = some r →
      (ihd xs c j fs)[l]? = some q →
      (∀ bs, FitsS q.tele bs → FitsS (D.ids (C.m q.t) ψ (ps xs)) (q.is bs)) ∧
      teleNth (D.fields ψ (C.m c) j (ps xs) (D.holes ψ (ps xs) Y)) r.1 (fs.take r.1) =
        piTele q.tele (fun bs => appList ((D.holes ψ (ps xs) Y).getD (C.m q.t) empty) (q.is bs))
          q.tele_def (ConLeche.SetTheory.Tower.DefListFun.of_defList fun _ _ _ _ hL => by fo_def)

/-! ## 3. The own-group landing -/

/-- **`GenCallCrest` at a plain block**: every class of the family one clause at one frame
(`hone`), the run's rule facts (`GenRuleRun`: the declared fields open, the callees are the
family's), the declared field counts the clause's, and the walked fields read as the clause's
field domains (`GenWalkDom`). -/
theorem genCallCrestS_of {M : Name → List Nat → V} {ψ : Name → Nat} {g : ClassGen}
    {rd : ClassRead} {C : TgtCls V} {K : Nat} (hC : C.Ok M K) {D : LfpDatum V}
    {ps : List V → List V}
    (hone : ∀ c, c < K → C.D c = D ∧ C.ψ c = ψ ∧ C.ps c = ps)
    (hG : ∀ c xs, C.G c xs)
    (hrun : ∀ c, c < K → ∀ j, j < C.nCt c → GenRuleRun g rd K c j)
    (hnF : ∀ c, c < K → ∀ j, j < C.nCt c → (genCtorAt g rd c j).nF = D.nF (C.m c) j)
    {xs : List V} (hxl : xs.length = g.pre.length)
    (hW : GenWalkDom C K D ψ ps g rd (genIhd M ψ g rd) xs) :
    GenCallCrest C K D ψ ps (genIhd M ψ g rd) xs := by
  intro Y hY hle c hc hl t ht j fs hf q hq
  obtain ⟨hDc, hψc, hpc⟩ := hone c hc
  have hj : j < C.nCt c := by
    show j < (C.D c).nctors (C.m c); rw [hDc]; exact hf.1
  have R := hrun c hc j hj
  obtain ⟨l, hql⟩ := List.mem_iff_getElem?.mp hq
  have hql' := hql
  unfold genIhd at hql'
  rw [List.getElem?_map] at hql'
  cases hr : (genCtorAt g rd c j).recs[l]? with
  | none => rw [hr] at hql'; exact nomatch hql'
  | some r =>
    rw [hr, Option.map_some, Option.some.injEq] at hql'
    have hrm : r ∈ (genCtorAt g rd c j).recs := List.mem_of_getElem? hr
    obtain ⟨-, hqK⟩ := R.callee r hrm
    have hqt : q.t = genRecIdx rd r.2.1 := by
      have hqt' := congrArg GenIh.t hql'
      exact hqt'.symm
    have hqtK : q.t < K := hqt ▸ hqK
    obtain ⟨hDq, hψq, hpq⟩ := hone q.t hqtK
    have hlq : C.Live xs q.t := by
      refine ⟨hG _ _, ?_⟩
      rw [hDq, hψq, hpq]
      have := hl.2; rw [hDc, hψc, hpc] at this; exact this
    have hmk : C.m q.t < D.k := by
      have := hC.mem q.t hqtK; rw [hDq] at this; exact this
    obtain ⟨hids, hdom⟩ := hW Y hY hle c hc hl t ht j fs hf l r q hr hql
    obtain ⟨fvs, res, hop⟩ := R.open_
    have hfl : fs.length = (genCtorAt g rd c j).nF := by
      rw [hf.2.1.length_eq, hnF c hc j hj]
    have hi : r.1 < D.nF (C.m c) j := by
      rw [← hnF c hc j hj]; exact ClassCtor.recs_lt hrm
    refine ⟨hqtK, hlq, hmk, r.1, fun bs hbs => ⟨hids bs hbs, ?_⟩, ?_⟩
    · exact genIhdS_x rfl hop hxl hfl hr hql bs hbs.length_eq
    · rw [← hdom]; exact hf.2.1.getD_mem hi empty

/-- **The class induction at a plain block, from the walked fields** (`genClsS_classInd` with its
`GenCallCrest` discharged): the run's classes all members, the rule facts, the field counts,
the walked-field row. -/
theorem genClsS_classInd_walk {M : Name → List Nat → V} {ψ : Name → Nat} {g : ClassGen}
    {rd : ClassRead} {DB : LfpDatum V} {Dc : Nat → LfpDatum V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal} {K : Nat} (hC : (genCls M ψ g rd DB Dc mc cvc).Ok M K)
    (hmem : ∀ c, c < K → (g.cls.getD (genClsOf rd c) default).member.isSome = true)
    (hrun : ∀ c, c < K → ∀ j, j < (genCls M ψ g rd DB Dc mc cvc).nCt c →
      GenRuleRun g rd K c j)
    (hnF : ∀ c, c < K → ∀ j, j < (genCls M ψ g rd DB Dc mc cvc).nCt c →
      (genCtorAt g rd c j).nF = DB.nF ((genCls M ψ g rd DB Dc mc cvc).m c) j)
    {xs : List V} (hxl : xs.length = g.pre.length)
    (hW : GenWalkDom (genCls M ψ g rd DB Dc mc cvc) K DB ψ (fun xs => xs.take g.nP) g rd
      (genIhd M ψ g rd) xs) :
    (genCls M ψ g rd DB Dc mc cvc).ClassInd K
      (genCall (genIhd M ψ g rd xs) (genCls M ψ g rd DB Dc mc cvc).tupOf) xs :=
  genClsS_classInd hC hmem
    (genCallCrestS_of hC (genClsS_one hmem) (fun _ _ => trivial) hrun hnF hxl hW)

end ConLeche.Model
