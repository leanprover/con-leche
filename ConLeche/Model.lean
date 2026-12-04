module

public import ConLeche.Model.RuleEqsSound
public import ConLeche.Verify.Inductives.PosNodes
public import ConLeche.Model.Inductives.PosDerivTie
public import ConLeche.Model.Inductives.BlockHoleRead
public import ConLeche.Model.Inductives.TargetClass
public import ConLeche.Model.Inductives.TargetNodeRb
public import ConLeche.Model.Inductives.TargetNodeTie
public import ConLeche.Model.Inductives.TargetNodeList
public import ConLeche.Model.Inductives.GenRecStage
public import ConLeche.Model.Inductives.GenRecPins
public import ConLeche.Model.Inductives.GenNodeCalls
public import ConLeche.Model.Inductives.GenRecStageRun
public import ConLeche.Model.Inductives.BlockStep
public import ConLeche.Model.Install
public import ConLeche.Model.NatEqs
public import ConLeche.Model.NatSem
public import ConLeche.Model.DivMod
public import ConLeche.Model.NatWf
public import ConLeche.Model.NatStep
public import ConLeche.Model.DivModCert
public import ConLeche.Model.Capstone
public import ConLeche.Model.BasisCons
public import ConLeche.Model.EqTower
public import ConLeche.Model.BasisStep
public import ConLeche.Model.BasisEmpty
public import ConLeche.Model.BasisFalse
public import ConLeche.Model.BasisBlocks
public import ConLeche.Model.BasisQuot
public import ConLeche.Model.BasisEq
public import ConLeche.Model.AxiomPin
public import ConLeche.Model.Harvest
public import ConLeche.Model.Fold
public import ConLeche.Model.DeclsRun
public import ConLeche.Model.StreamConsts
-- Modules named here so `lake build ConLecheModel` roots the whole tree.
public import ConLeche.Model.AxiomMem
public import ConLeche.Model.AxiomReduce
public import ConLeche.Model.RecRulesCons
public import ConLeche.Model.ReduceOps
public import ConLeche.Model.Modular.Step
public import ConLeche.Model.Modular.Valid
public import ConLeche.Model.Modular.Restrict
public import ConLeche.Model.IsModelBridge
public import ConLeche.Model.Env.Laws
public import ConLeche.Model.Env.Lfp
public import ConLeche.Model.Env.EnvModel
public import ConLeche.Model.Rules.Motive
public import ConLeche.Model.Rules.RedSound
public import ConLeche.Model.Rules.InferSound
public import ConLeche.Model.Rules.IORel
public import ConLeche.Model.Rules.SpineSound
public import ConLeche.Model.ProofLeaves
public import ConLeche.Model.Env.LfpFormer
public import ConLeche.Model.Inductives.BlockLfpOk
public import ConLeche.Model.Inductives.ContAccRel
public import ConLeche.Model.Inductives.ContAcc
public import ConLeche.Model.Inductives.FixTele
public import ConLeche.Model.Inductives.GenRecLaw
public import ConLeche.Model.Inductives.StructBody
public import ConLeche.Model.Inductives.TargetClassS
public import ConLeche.Model.Inductives.TargetNodePres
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
public import ConLeche.Model.Inductives.NodeTrueVal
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
