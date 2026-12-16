module

public import ConLeche.Model.Inductives.GenSplitRun
import ConLeche.Model.Inductives.GenRecPreRun
import ConLeche.Verify.Inductives.RecStageFacts

public section

/-!
# The elimination guard's uniqueness, from the run (task NOTERM, wave B, L5 Gen bulk)

`genLic_run` — the `lic` field of `GenStageInputs` (`GenRecStageRun.lean`), the old
`GenRecPreRun.genRun_lic` on values: under a nonzero elimination level a class of sort zero is
the block's ONE member (the elimination guard `R.helim`, `blockLargeElim_counting`: the block
is large, has one member, no container bit and at most one constructor — an outside class would
set the container bit), and its fields are a function of the index tuple.

The block-install facts it reads (`GenLicIn`), each stated on the recorded data:

* `wB` — the block's datum has the block's result sort as its width (`LfpReads` reads the
  formers' value `piTele … univ (D.w ψ)`; the install builds `D.w ψ` from `pp.resSort`);
* `wOut` — an outside class, live at a prefix, has the block's result sort as its width (the
  old `genRun_outW`: the class check's `TargetMajorRun.outside` compares the container's
  instance sort with `resSort` by `isEquiv`, read through the container's run);
* `nctors` — the member's constructor count is the block's (`pp.numCtors`);
* `fields` — at a large `Prop` block, two hole fits of one constructor at one index tuple have
  equal fields (the old `blockDeclaredFit_srcVals_zero`: the large-elimination criterion makes
  every field a `Prop` or one of the result indices).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (FitsS)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal BlockShape TargetMajor ClassGen
  ClassRead FEnv GenRecRun NestState mkFEnv ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]

/-- **The block-install facts the elimination guard's uniqueness reads** (see the module
docstring). -/
structure GenLicIn {envI envC : Env} {pp : BlockShape} {nb : Bool} {pos : NestState}
    {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModel V envC) (DB : LfpDatum V) (Dc : Nat → LfpDatum V) (mc : Nat → Nat)
    (cvc : Nat → ConstantVal) : Prop where
  /-- the block's datum has the block's result sort as its width -/
  wB : ∀ ψ : Name → Nat, DB.w ψ = Level.eval ψ pp.resSort
  /-- an outside class holding an index has the block's result sort as its width (`genRun_outW`:
  along a fit of its member's telescope) -/
  wOut : ∀ (ψ : Name → Nat) (xs : List V) (c : Nat), c < out.length →
    (genCi R.g R.rd c).member = none → ∀ i : V, i ∈ˢ (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Is xs c →
    (Dc c).w ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).ψ c) = Level.eval ψ pp.resSort
  /-- the block's members have at most the block's constructor count -/
  nctors : ∀ t, t < DB.k → DB.nctors t ≤ pp.numCtors
  /-- at a large `Prop` block a hole fit's fields are a function of the index tuple -/
  fields : pp.large = true → ∀ (ψ : Name → Nat), DB.w ψ = 0 → ∀ (ps : List V),
    FitsS (DB.params ψ) ps → ∀ (t : V) (m j : Nat) (fs fs' : List V),
    DB.HFits ψ ps (DB.carrier ψ ps) t m j fs → DB.HFits ψ ps (DB.carrier ψ ps) t m j fs' →
    fs = fs'

/-- **The elimination guard's uniqueness from the run** (`GenStageInputs.lic`). -/
theorem genLic_run {envI envC : Env} {pp : BlockShape} {nb : Bool} {pos : NestState}
    {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModel V envC) {DB : LfpDatum V} {Dc : Nat → LfpDatum V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal}
    (hC : ∀ ψ, (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Ok mC.M out.length)
    {hCdef : ∀ ψ, (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Def R.g.pre.length out.length}
    (H : GenLicIn R mC DB Dc mc cvc) :
    ∀ ψ (xs : List V), FitsS (openTele mC.M ψ ρ₀ σ₀ 0 R.g.pre) xs →
    (genFamOf mC.M R.g R.rd out.length (genRunTys out) ψ _ (hC ψ) (hCdef ψ)).ℓ ≠ 0 →
    ∀ c, c < out.length →
    ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c).w ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).ψ c)
      = 0 →
    ∀ i, i ∈ˢ (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Is xs c →
    ∀ j fs j' fs', (genCls mC.M ψ R.g R.rd DB Dc mc cvc).fit xs c i j fs →
      (genCls mC.M ψ R.g R.rd DB Dc mc cvc).fit xs c i j' fs' → j = j' ∧ fs = fs' := by
  intro ψ xs _ hℓ c hc hw i hi j fs j' fs' hf hf'
  -- the block is large
  have hL : pp.large = true := by
    cases hl : pp.large with
    | true => rfl
    | false =>
      exfalso; apply hℓ
      show Level.eval ψ (ConLeche.structElimLevel pp.elim pp.large) = 0
      simp [ConLeche.structElimLevel, hl, Level.eval]
  have hallow : ConLeche.blockLargeElimAllowed pp (nb || R.Ms₀.any (·.member.isNone)) = true := by
    have he := R.helim
    rw [hL] at he
    simpa using he
  have hlive := TgtCls.live_of_mem_Is hi
  have hcT : c < (ConLeche.tgtRs out).length := by simpa [ConLeche.tgtRs] using hc
  cases hmb : (genCi R.g R.rd c).member with
  | none =>
    exfalso
    obtain ⟨h1, -, -, -⟩ := genClsS_out (M := mC.M) (ψ := ψ) (DB := DB) (Dc := Dc) (mc := mc)
      (cvc := cvc) (g := R.g) (rd := R.rd) (c := c) hmb
    rw [h1, H.wOut ψ xs c hc hmb i hi] at hw
    obtain ⟨-, -, hnest, -⟩ := blockLargeElim_counting hallow hw
    have hlt := genRun_cls_lt R hcT
    obtain ⟨key, M₀, nfs, hMs, hMs₀, -⟩ := genRun_class R hlt
    have hci : genCi R.g R.rd c = { M₀ with nfs := nfs } := by
      show R.Ms.getD (genClsOf R.rd c) default = _
      rw [List.getD_eq_getElem?_getD, hMs, Option.getD_some]
    have hM0 : M₀.member = none := by rw [hci] at hmb; exact hmb
    have hany : R.Ms₀.any (·.member.isNone) = true :=
      List.any_eq_true.mpr ⟨M₀, List.mem_of_getElem? hMs₀, by simp [hM0]⟩
    rw [hany] at hnest
    simp at hnest
  | some t =>
    have hms : (R.g.cls.getD (genClsOf R.rd c) default).member.isSome = true := by
      show (genCi R.g R.rd c).member.isSome = true
      rw [hmb]; rfl
    obtain ⟨h1, h2, h3, -⟩ := genClsS_member (M := mC.M) (ψ := ψ) (DB := DB) (Dc := Dc)
      (mc := mc) (cvc := cvc) (g := R.g) (rd := R.rd) (c := c) hms
    rw [h1, h2] at hw
    have hw' : Level.eval ψ pp.resSort = 0 := by rw [← H.wB ψ]; exact hw
    obtain ⟨-, -, -, hnc⟩ := blockLargeElim_counting hallow hw'
    -- the fits are the datum's hole fits at the class's component
    have hfD := hf
    unfold TgtCls.fit at hfD
    rw [h1, h2] at hfD
    have hfD' := hf'
    unfold TgtCls.fit at hfD'
    rw [h1, h2] at hfD'
    have hmk : (genCls mC.M ψ R.g R.rd DB Dc mc cvc).m c < DB.k := by
      have := (hC ψ).mem c hc; rw [h1] at this; exact this
    have hnc' := H.nctors _ hmk
    have hj : j = 0 := by have := hfD.1; omega
    have hj' : j' = 0 := by have := hfD'.1; omega
    subst hj hj'
    have hpf := hlive.2
    rw [h1, h2] at hpf
    exact ⟨rfl, H.fields hL ψ hw _ hpf _ _ _ _ _ hfD hfD'⟩

/-- **Under a large eliminator a `Prop` class holding an index is a member of the block**: an
outside class has the block's result sort as its width (`wOut`), never zero under the guard
(`blockLargeElim_counting`: an outside class sets the container bit). -/
theorem genLic_member {envI envC : Env} {pp : BlockShape} {nb : Bool} {pos : NestState}
    {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModel V envC) {DB : LfpDatum V} {Dc : Nat → LfpDatum V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal}
    (hC : ∀ ψ, (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Ok mC.M out.length)
    {hCdef : ∀ ψ, (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Def R.g.pre.length out.length}
    (H : GenLicIn R mC DB Dc mc cvc) (ψ : Name → Nat) (xs : List V)
    (hℓ : (genFamOf mC.M R.g R.rd out.length (genRunTys out) ψ _ (hC ψ) (hCdef ψ)).ℓ ≠ 0)
    {c : Nat} (hc : c < out.length)
    (hw : ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).D c).w
      ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).ψ c) = 0)
    {i : V} (hi : i ∈ˢ (genCls mC.M ψ R.g R.rd DB Dc mc cvc).Is xs c) :
    (genCi R.g R.rd c).member.isSome = true := by
  have hL : pp.large = true := by
    cases hl : pp.large with
    | true => rfl
    | false =>
      exfalso; apply hℓ
      show Level.eval ψ (ConLeche.structElimLevel pp.elim pp.large) = 0
      simp [ConLeche.structElimLevel, hl, Level.eval]
  have hallow : ConLeche.blockLargeElimAllowed pp (nb || R.Ms₀.any (·.member.isNone)) = true := by
    have he := R.helim
    rw [hL] at he
    simpa using he
  have hcT : c < (ConLeche.tgtRs out).length := by simpa [ConLeche.tgtRs] using hc
  cases hmb : (genCi R.g R.rd c).member with
  | some _ => rfl
  | none =>
    exfalso
    obtain ⟨h1, -, -, -⟩ := genClsS_out (M := mC.M) (ψ := ψ) (DB := DB) (Dc := Dc) (mc := mc)
      (cvc := cvc) (g := R.g) (rd := R.rd) (c := c) hmb
    rw [h1, H.wOut ψ xs c hc hmb i hi] at hw
    obtain ⟨-, -, hnest, -⟩ := blockLargeElim_counting hallow hw
    have hlt := genRun_cls_lt R hcT
    obtain ⟨key, M₀, nfs, hMs, hMs₀, -⟩ := genRun_class R hlt
    have hci : genCi R.g R.rd c = { M₀ with nfs := nfs } := by
      show R.Ms.getD (genClsOf R.rd c) default = _
      rw [List.getD_eq_getElem?_getD, hMs, Option.getD_some]
    have hM0 : M₀.member = none := by rw [hci] at hmb; exact hmb
    have hany : R.Ms₀.any (·.member.isNone) = true :=
      List.any_eq_true.mpr ⟨M₀, List.mem_of_getElem? hMs₀, by simp [hM0]⟩
    rw [hany] at hnest
    simp at hnest

end ConLeche.Model
