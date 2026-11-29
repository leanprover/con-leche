module

public import ConLeche.Model.Inductives.BlockStepS
public import ConLeche.Model.Inductives.GenRuleRowsRun
import ConLeche.Model.Inductives.GenRecPreRun
import ConLeche.Verify.Inductives.GenNodeFacts

public section

/-!
# The Gen lane's open rows at the block install's situation: the block-side records
(task NOTERM, wave B, L5 Gen bulk, phase 4 sub-lane J2)

The rows of `GenOpenS` (`BlockStepS.lean`) that are records of the block or of its recorded
blocks rather than facts of the generated stage:

* `lfpCtorParsBackS_ofOk` — the converse parameter clause the generated rows read
  (`LfpCtorParsBackS`, `GenRuleWire.lean`) is the recorded `LfpCtorParsS` (inside `LfpOkS`);
* `genLpsSubS_ofRun` — the run's datum's level parameters are the recursors' (`GenLpsSubS`);
* `genOutDc`/`genOutMc`/`genOutCvc` — the outside classes' data, canonically selected
  (`lfpSel`), its member and inductive chosen where a record exists; `genOut_rec` — every
  outside class of a run has its record there (`tgtOutCls_selR` at the run's checked majors);
* `genClsS_ok_run` — the class data are clauses (`tgtClsOf_ok`), the `hC` of `GenOpenS`.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal BlockShape TargetMajor GenRecRun
  mkFEnv)

universe w

variable {V : Type w} [SetTheory V]

/-! ## 1. Records of every recorded block -/

/-- **The converse parameter clause** of a recorded block, in the form the generated rows read. -/
theorem lfpCtorParsBackS_ofOk {env : Env} {M : Name → List Nat → V} {D : LfpDatumS V}
    (h : LfpOkS env M D) : LfpCtorParsBackS env M D :=
  fun c hc j hj cv iT hf ψ ps _ hfit => h.2.2.2.2.2.1.1 c hc j hj cv iT hf ψ ps hfit

/-- The converse parameter clause at every recorded block of a model. -/
theorem lfpCtorParsBackS_blocks {env : Env} (m : EnvModelS V env) :
    ∀ D ∈ m.lfpBlocks, LfpCtorParsBackS env m.M D :=
  fun D hD => lfpCtorParsBackS_ofOk (m.lfp_ok D hD)

/-! ## 2. The run's datum's level parameters -/

/-- **The run's datum's level parameters are among the recursors'** (`GenLpsSubS`). -/
theorem genLpsSubS_ofRun (M₀ : Name → List Nat → V) (p : BlockShape)
    (isorts : List (List Level)) : GenLpsSubS p (BlockDataS.ofRun M₀ p isorts).toLfp := by
  intro q hq
  change q ∈ p.lps at hq
  unfold ConLeche.recLps
  split
  · exact List.mem_cons_of_mem _ hq
  · exact hq

/-! ## 3. The outside classes' data -/

section Out

variable {envI envC : Env} {pp : BlockShape} {nb : Bool} {pos : ConLeche.NestState}
  {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}

/-- **An outside class's recorded block**, canonically selected (`lfpSel`). -/
@[expose] noncomputable def genOutDc (mC : EnvModelS V envC) (DB : LfpDatumS V)
    (g : ConLeche.ClassGen) (rd : ConLeche.ClassRead) (c : Nat) : LfpDatumS V :=
  lfpSel mC DB (genCi g rd c).ind

/-- The member and the inductive of an outside class's record, where one exists. -/
@[expose] noncomputable def genOutRec (mC : EnvModelS V envC) (DB : LfpDatumS V)
    (g : ConLeche.ClassGen) (rd : ConLeche.ClassRead) (c : Nat) : Nat × ConstantVal :=
  open Classical in
  if h : ∃ mm cvI, TgtOutClsS mC (genCi g rd c) (genOutDc mC DB g rd c) mm cvI
  then (h.choose, h.choose_spec.choose) else (0, default)

/-- The member of an outside class's record. -/
@[expose] noncomputable def genOutMc (mC : EnvModelS V envC) (DB : LfpDatumS V)
    (g : ConLeche.ClassGen) (rd : ConLeche.ClassRead) (c : Nat) : Nat :=
  (genOutRec mC DB g rd c).1

/-- The inductive of an outside class's record. -/
@[expose] noncomputable def genOutCvc (mC : EnvModelS V envC) (DB : LfpDatumS V)
    (g : ConLeche.ClassGen) (rd : ConLeche.ClassRead) (c : Nat) : ConstantVal :=
  (genOutRec mC DB g rd c).2

/-- Where a record exists, the chosen data are one. -/
theorem genOutRec_spec {mC : EnvModelS V envC} {DB : LfpDatumS V} {g : ConLeche.ClassGen}
    {rd : ConLeche.ClassRead} {c : Nat}
    (h : ∃ mm cvI, TgtOutClsS mC (genCi g rd c) (genOutDc mC DB g rd c) mm cvI) :
    TgtOutClsS mC (genCi g rd c) (genOutDc mC DB g rd c) (genOutMc mC DB g rd c)
      (genOutCvc mC DB g rd c) := by
  classical
  have e : genOutRec mC DB g rd c = (h.choose, h.choose_spec.choose) := by
    unfold genOutRec; exact dite_eq_left_of_eq_true (eq_true h)
  unfold genOutMc genOutCvc
  rw [e]
  exact h.choose_spec.choose_spec

/-- **Every outside class of a run has its record** at the canonical selection: the class is a
checked major (`GenRecRun.cls_run`), outside, whose run selects a covered block holding it
(`tgtOutCls_selR`). -/
theorem genOut_rec
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModelS V envC) (hcov : LfpCover mC []) (DB : LfpDatumS V) {c : Nat}
    (hc : c < out.length) (hm : (genCi R.g R.rd c).member = none) :
    TgtOutClsS mC (genCi R.g R.rd c) (genOutDc mC DB R.g R.rd c) (genOutMc mC DB R.g R.rd c)
      (genOutCvc mC DB R.g R.rd c) := by
  refine genOutRec_spec ?_
  have hlt : genClsOf R.rd c < R.Ms.length :=
    genRun_cls_lt R (by simpa [ConLeche.tgtRs] using hc)
  have hM : R.g.cls[genClsOf R.rd c]? = some (genCi R.g R.rd c) := by
    show R.Ms[genClsOf R.rd c]? = some (R.Ms.getD (genClsOf R.rd c) default)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
  obtain ⟨M₀, key, nfs, hM₀, ⟨CR⟩⟩ := R.cls_run hM
  have hm₀ : M₀.member = none := by rw [hM₀] at hm; exact hm
  obtain ⟨mm, cvI, h⟩ := tgtOutCls_selR hcov DB CR.major hm₀
  refine ⟨mm, cvI, ?_⟩
  unfold genOutDc
  rw [hM₀]
  exact ⟨h.hD, h.hmm, h.hmem, h.hfind, h.hnd, h.hnN, h.hkN, h.hlen, h.hctor⟩

/-- **The class data of a run are clauses** (`hC` of `GenOpenS`): the block's own clause at the
member classes, the selected records' at the outside ones. -/
theorem genClsS_ok_run
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (mC : EnvModelS V envC) (hcov : LfpCover mC []) {DB : LfpDatumS V}
    (hDB : DB ∈ mC.lfpBlocks) (hmB : ∀ c, c < out.length → ∀ t,
      (genCi R.g R.rd c).member = some t → t < DB.k) (ψ : Name → Nat) :
    (genClsS mC.M ψ R.g R.rd DB (genOutDc mC DB R.g R.rd) (genOutMc mC DB R.g R.rd)
      (genOutCvc mC DB R.g R.rd)).Ok mC.M out.length := by
  refine tgtClsOf_ok (mC.lfp_ok DB hDB).1 (fun c hc hs => ?_) (fun c hc hm => ?_)
  · obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hs
    have ht' : (genCi R.g R.rd c).member = some t := ht
    show ((genCi R.g R.rd c).member).getD 0 < DB.k
    rw [ht']; exact hmB c hc t ht'
  · have h := genOut_rec R mC hcov DB hc hm
    exact ⟨(mC.lfp_ok _ h.hD).1, h.hmm⟩

end Out

end ConLeche.Model
