module

public import ConLeche.Model.RuleEqsSound
public import ConLeche.Verify.Inductives.PosNodes
public import ConLeche.Model.Inductives.PosDerivTie
public import ConLeche.Model.Inductives.BlockHoleRead
public import ConLeche.Model.WellDenotedTransport
public import ConLeche.Model.CtxOkKit
public import ConLeche.Model.Currency
public import ConLeche.Model.Env.EnvModel
public import ConLeche.Model.Env.Laws
public import ConLeche.Model.Env.BlockLfp
public import ConLeche.Model.Inductives.TargetClass
public import ConLeche.Model.Inductives.TargetNodeRb
public import ConLeche.Model.Inductives.TargetNodeTie
public import ConLeche.Model.Inductives.TargetNodeList
public import ConLeche.Model.Inductives.GenRecStage
public import ConLeche.Model.Inductives.GenRecClasses
public import ConLeche.Model.Inductives.GenRecPins
public import ConLeche.Model.Inductives.GenRecParams
public import ConLeche.Model.Inductives.GenNodeCalls
public import ConLeche.Model.Inductives.GenRecPre
public import ConLeche.Model.Inductives.GenSynKit
public import ConLeche.Model.Inductives.GenRecStageRun
public import ConLeche.Model.Inductives.BlockStepS
public import ConLeche.Model.Env.EnvModelM
public import ConLeche.Model.Install
public import ConLeche.Model.NatEqsS
public import ConLeche.Model.NatSemS
public import ConLeche.Model.DivModS
public import ConLeche.Model.NatWfS
public import ConLeche.Model.NatStepS
public import ConLeche.Model.DivModCertS
public import ConLeche.Model.Capstone
public import ConLeche.Model.BasisConsS
public import ConLeche.Model.EqTowerS
public import ConLeche.Model.BasisStepS
public import ConLeche.Model.BasisEmptyS
public import ConLeche.Model.BasisFalseS
public import ConLeche.Model.BasisBlocksS
public import ConLeche.Model.BasisQuotS
public import ConLeche.Model.BasisEqS
public import ConLeche.Model.AxiomPinS
public import ConLeche.Model.HarvestS
public import ConLeche.Model.Fold
public import ConLeche.Model.DeclsRun
public import ConLeche.Model.StreamConsts
public import ConLeche.Semantics.Tower.TowerKit
public import ConLeche.Verify.Denote
public import ConLeche.Model.Reading.Levels
-- Modules named here so `lake build ConLecheModel` roots the whole tree.
public import ConLeche.Model.AxiomMemS
public import ConLeche.Model.AxiomReduceS
public import ConLeche.Model.RecRulesConsS
public import ConLeche.Model.ReduceOpsS
public import ConLeche.Model.Modular.Step
public import ConLeche.Model.Modular.Valid
public import ConLeche.Model.Modular.Restrict
public import ConLeche.Model.IsModelBridge
public import ConLeche.Model.Env.LawsS
public import ConLeche.Model.Env.LfpS
public import ConLeche.Model.Env.EnvModelS
public import ConLeche.Model.RulesS.Motive
public import ConLeche.Model.RulesS.RedSound
public import ConLeche.Model.RulesS.InferSound
public import ConLeche.Model.RulesS.IORel
public import ConLeche.Model.ProofLeavesS
public import ConLeche.Model.Env.LfpFormerS
public import ConLeche.Model.Inductives.BlockLfpOkS
public import ConLeche.Model.Inductives.ContAccRelS
public import ConLeche.Model.Inductives.ContAccS
public import ConLeche.Model.Inductives.FixTeleS
public import ConLeche.Model.Inductives.GenRecLawS
public import ConLeche.Model.Inductives.StructBodyS
public import ConLeche.Model.Inductives.TargetClassS
public import ConLeche.Model.Inductives.TargetNodePresS
public import ConLeche.Model.Reading.LpDefFS
public import ConLeche.Model.IndTier
public import ConLeche.Model.Inductives.GenNodeForest
public import ConLeche.Model.Inductives.GenNodeLandRoot
public import ConLeche.Model.Inductives.GenNodeListOpenRun
public import ConLeche.Model.Inductives.GenWalkDerKit
public import ConLeche.Model.Inductives.GenWalkDerOwn
public import ConLeche.Model.Inductives.GenWalkDerRes
public import ConLeche.Model.Inductives.GenWalkDerSyn
public import ConLeche.Model.Inductives.GenWalkDerRun
public import ConLeche.Model.Inductives.GenNodeTieRun
public import ConLeche.Model.Inductives.NodeMonoRun
public import ConLeche.Model.Inductives.NodeMonoTyRun
public import ConLeche.Model.Inductives.NodeTrueValS
public import ConLeche.Model.Inductives.TypeStep
public import ConLeche.Model.IsModelCompare
public import ConLeche.Model.IsModelOlean
public import ConLeche.Model.Modular.SeesCompare

@[expose] public section

/-!
# `ConLeche.Model` — the graded model

The graded model: the stored-term reading's facts that read the
environment invariant (`Reading/*`; the rest is `Verify/Denote/*`),
`EnvModel`/`EnvModelM`, the per-rule soundness rows, the
basis/inductive/projection install families, the fold (`Model/Fold.lean`)
and the capstone.  It stands on `ConLeche/{Verify,Semantics,SetModel,
SetTheory}/*`, which may not import it;
`tests/layering.sh` enforces that by path.

The shipped driver's theorem lives with the driver it is about
(`no_proof_of_Empty_cached`, `ConLeche/Verify/Cached/MainC.lean`).
-/
