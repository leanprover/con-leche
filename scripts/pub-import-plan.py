#!/usr/bin/env python3
"""Phase 3's plan: which import edges may stop being `public`.

TWO constraints, both of them about the PUBLIC closure — a private import
gives the importer the imported module's public interface and nothing more:

  coverage   for every constant a module mentions ANYWHERE (proof terms
             included), some DIRECT import of it must carry that constant
             publicly.  This is what the first attempt missed: demoting an
             edge three tiers down breaks a module that never mentions it.
  publicness a module's import must be PUBLIC when the module's own public
             interface (scripts/pub-iface.lean) needs something that import
             carries.

Everything starts public; an edge is demoted only when neither constraint
breaks anywhere.  The build is the confirmation, not the search.

TWO MODES.

    scripts/pub-import-plan.py            the PLAN: run the fixpoint from the
                                          all-public tree and write
                                          $PUBPLAN_DIR/plan.json for
                                          scripts/pub-import-apply.py.
    scripts/pub-import-plan.py --check    the GATE (task #235): start from the
                                          tree's ACTUAL `public import` set
                                          and report every edge that is
                                          individually demotable.  Exit 1 if
                                          any is — the tree is then not at a
                                          local minimum.

The gate deliberately does NOT compare against a freshly computed plan: the
fixpoint is greedy, so its result depends on the order it tries edges in, and
a plan edge that is plain here and public there is not a finding.  "No public
import can be demoted on its own" is order-independent.

Inputs (regenerate with `tests/shake.sh`, which is this script's caller in the
standard battery):

    $PUBPLAN_DIR/census.tsv   lake env lean --run scripts/dead-census.lean <mods>
    $PUBPLAN_DIR/pub.tsv      lake env lean --run scripts/pub-iface.lean   <mods>

`$PUBPLAN_DIR` defaults to `_tmp/m3`.
"""
import re, subprocess, json, collections, os, sys

CHECK = '--check' in sys.argv[1:]
DIR   = os.environ.get('PUBPLAN_DIR', '_tmp/m3')

# THE PER-FILE FALLBACK (task #231 phase 3, kept by task #235).  The model is
# a filter on candidate demotions, never a claim, and two files' re-exports
# are reached by DOT-NOTATION, which no census row and no source-identifier
# scan can attribute to a module: `RecCtorsStored.cons` in Model/Install and
# a lemma of the Denote tier in Semantics/IndRecsCore.  Demoting these builds
# a tree whose `rfl`s stop closing, so they stay public and the gate must not
# ask for them again.
FALLBACK = {
    # task #630: `BasisBlock.lean`'s statements name `blockSplitRecs` (`Kernel.Install`'s
    # re-export, `BasisBlock.lean:39`) and reach `BasisKind.installed` by dot-notation
    # (`EnvPreds`, `:29`); the census attributes them elsewhere since `Positivity` imports
    # `StructInstall`.  Each measured by demoting it alone (unknown identifier `blockSplitRecs`;
    # invalid field `installed`).
    ('ConLeche.Verify.BasisBlock', 'ConLeche.Kernel.Install'),
    ('ConLeche.Verify.BasisBlock', 'ConLeche.Verify.EnvPreds'),
    # task NOTERM L7: each demoted alone in its module (one demotion per module per batch),
    # the build asked for it back; the census does not see a `variable` binder's class, a
    # dot-notation field or a re-export consumed two imports down.  The failure, per edge:




    # lane #8 preservation: ConLeche.Model.Modular.Sees -> ConLeche.Model.Modular.IsModel:
    # Unknown identifier `EnvModel` (`:57`), `OffBase`, `EqReads` (re-exports consumed through it)
    ('ConLeche.Model.Modular.Sees', 'ConLeche.Model.Modular.IsModel'),
    # task #644: ConLeche.Model.Inductives.GenRuleWire (two imports down) -> GenExtraRows through
    # GenExtraRowsTU: Unknown identifier `recRuleLevelsS_plain` (`:256`)
    ('ConLeche.Model.Inductives.GenExtraRowsTU', 'ConLeche.Model.Inductives.GenExtraRows'),
    # task #644: ConLeche.Verify.Inductives.ClassGenReadFacts's own statements: Unknown
    # identifier `Expr` (`:28`), `Expr.ErasedEq`, `Level` (re-exported by these two)
    ('ConLeche.Verify.Inductives.ClassGenReadFacts', 'ConLeche.Verify.Inductives.ClassGenScope'),
    ('ConLeche.Verify.Inductives.ClassGenReadFacts', 'ConLeche.Verify.Inductives.ClassGenSyntax'),
    # task #646: WalkKinds' `classFieldsOf_kind`: Unknown identifier `BlockShape`, `Expr`,
    # `ClassField`, `classFieldsOf` (`:32`, measured by demoting it alone)
    ('ConLeche.Verify.Inductives.WalkKinds', 'ConLeche.Kernel.Inductives.GenRec'),
    # task #646: ConLeche.Unique.OrdDom's own statements: Unknown identifier `SetTheory`
    # (`:44`, the `variable` binder's class; measured by demoting it alone)
    ('ConLeche.Unique.OrdDom', 'ConLeche.Unique.WalkedN'),
    # task #646: ConLeche.Verify.Inductives.BlockFind's own statements, each demoted alone:
    # Unknown identifier `ConLeche.MemberAt` (`:32`), `blkMem` (`:64`)
    ('ConLeche.Verify.Inductives.BlockFind', 'ConLeche.Verify.Inductives.BlockInv'),
    ('ConLeche.Verify.Inductives.BlockFind', 'ConLeche.Verify.Inductives.BlockIx'),
    # task #646: ConLeche.Verify.Inductives.BlockSpec's `SpecWF.genScoped` field: Unknown
    # identifier `ClassGenScoped` (`:106`)
    ('ConLeche.Verify.Inductives.BlockSpec', 'ConLeche.Verify.Inductives.ClassGenScope'),
    # task #646: ConLeche.Unique.Res's own statements: Unknown identifier `Expr`, `Name`, `Level`
    # (`:49`, measured by demoting it alone)
    ('ConLeche.Unique.Res', 'ConLeche.Unique.OrdDom'),
    # task #646: ConLeche.Unique.ResMem's own statements: Unknown identifier `SetTheory`
    # (`:64`, the `variable` binder's class; measured by demoting it alone)
    ('ConLeche.Unique.ResMem', 'ConLeche.Unique.IxMem'),
    # task #646: BlockSpec's `classRecTysOk_defeq`: Unknown identifier `ClassRecTyRun` (`:592`)
    ('ConLeche.Verify.Inductives.BlockSpec', 'ConLeche.Verify.Inductives.GenRecRun'),
    # task #646: BlockSpec's `SpecWF.formerFacts`: Unknown identifier `blkMem` (`:307`)
    ('ConLeche.Verify.Inductives.BlockSpec', 'ConLeche.Verify.Inductives.BlockIx'),
    # task #646: BlockAccept's `RunView.hMs`: Unknown identifier `ClassOutParams` (`:144`)
    ('ConLeche.Verify.Inductives.BlockAccept', 'ConLeche.Verify.Inductives.TargetAuxFire'),
    # task #646: BlockSpec's `SpecWF.recLps` field: Unknown identifier `ConLeche.recLps` (`:303`)
    ('ConLeche.Verify.Inductives.BlockSpec', 'ConLeche.Verify.Inductives.GenRecCons'),
    # ConLeche.Model.Inductives.StoredRecs -> ConLeche.Verify.Inductives.StreamRecsInv: Unknown identifier `ConLeche.streamRecs` (`:618`)
    ('ConLeche.Model.Inductives.StoredRecs', 'ConLeche.Verify.Inductives.StreamRecsInv'),
    # ConLeche.Model.Inductives.GenNodeForest -> ConLeche.Verify.Inductives.PosKeyLeaves: Unknown identifier `ConLeche.NodeLeafOk` (`:81`)
    ('ConLeche.Model.Inductives.GenNodeForest', 'ConLeche.Verify.Inductives.PosKeyLeaves'),
    # ConLeche.Model.Install -> ConLeche.Model.RecRulesCons: Unknown identifier `EnvExtS` (`:45`)
    ('ConLeche.Model.Install', 'ConLeche.Model.RecRulesCons'),
    # task #653: ConLeche.Rules.PiInv's own statements: Unknown identifier `Level` (`:28`), `Env`,
    # `Expr`, `DefEq` (`:67`)
    ('ConLeche.Rules.PiInv', 'ConLeche.Rules.Rel'),
    # ConLeche.Model.Inductives.BlockEvalKit -> ConLeche.Model.Env.Laws: Unknown identifier `piDom` (`:285`)
    ('ConLeche.Model.Inductives.BlockEvalKit', 'ConLeche.Model.Env.Laws'),
    # ConLeche.Model.Inductives.GenRunRows -> ConLeche.Model.Inductives.GenSplit: Unknown identifier `GenClsRead` (`:222`)
    ('ConLeche.Model.Inductives.GenRunRows', 'ConLeche.Model.Inductives.GenSplit'),
    # ConLeche.Model.Inductives.StoredRecs -> ConLeche.Model.Inductives.GenRec: Unknown identifier `BlockRecStaged` (`:619`)
    ('ConLeche.Model.Inductives.StoredRecs', 'ConLeche.Model.Inductives.GenRec'),
    # ConLeche.Model.Inductives.BlockInstall -> ConLeche.Model.Inductives.BlockOverride: Unknown identifier `ofStored_ctorTele` in ConLeche/Model/Inductives/BlockTables.lean (`:313`)
    ('ConLeche.Model.Inductives.BlockInstall', 'ConLeche.Model.Inductives.BlockOverride'),
    # ConLeche.Model.Inductives.StructBody -> ConLeche.Model.Inductives.BlockRead: Unknown identifier `ofStored_ctorTele` in ConLeche/Model/Inductives/BlockTables.lean (`:313`)
    ('ConLeche.Model.Inductives.StructBody', 'ConLeche.Model.Inductives.BlockRead'),
    # ConLeche.Model.Inductives.GenSplit -> ConLeche.Semantics.EvalGen: Unknown identifier `evalTele_classGenRecTy` in ConLeche/Model/Inductives/GenRunRows.lean (`:235`)
    ('ConLeche.Model.Inductives.GenSplit', 'ConLeche.Semantics.EvalGen'),
    # ConLeche.Model.Inductives.CtorCrest -> ConLeche.Semantics.EvalKit: Unknown identifier `evalTele_classGenRecTy` in ConLeche/Model/Inductives/GenRunRows.lean (`:235`)
    ('ConLeche.Model.Inductives.CtorCrest', 'ConLeche.Semantics.EvalKit'),
    # ConLeche.Model.Inductives.GenWalkSynRun -> ConLeche.Model.Inductives.GenCallData: Unknown identifier `GenRecRun` (`:384`)
    ('ConLeche.Model.Inductives.GenWalkSynRun', 'ConLeche.Model.Inductives.GenCallData'),
    # ConLeche.Model.Inductives.GenNodeForest -> ConLeche.Model.Inductives.TargetNodeOwn: Unknown identifier `ParentPtrs` (`:83`)
    ('ConLeche.Model.Inductives.GenNodeForest', 'ConLeche.Model.Inductives.TargetNodeOwn'),
    # ConLeche.Model.Inductives.GenWalkDerKit -> ConLeche.Model.Inductives.TargetNodeRb: Unknown identifier `nodeRb` (`:104`)
    ('ConLeche.Model.Inductives.GenWalkDerKit', 'ConLeche.Model.Inductives.TargetNodeRb'),
    # ConLeche.Verify.Inductives.RecStage -> ConLeche.Verify.Inductives.BlockRecRun: Unknown identifier `RecTyGen` (`:138`)
    ('ConLeche.Verify.Inductives.RecStage', 'ConLeche.Verify.Inductives.BlockRecRun'),
    # ConLeche.Verify.Inductives.GenK53Rename -> ConLeche.Verify.Inductives.ClassMatchRun: Unknown identifier `ErasedEqs` (`:85`)
    ('ConLeche.Verify.Inductives.GenK53Rename', 'ConLeche.Verify.Inductives.ClassMatchRun'),
    # ConLeche.Model.Rules.RedSound -> ConLeche.Model.Rules.Motive: Unknown identifier `SetTheory` (`:29`)
    ('ConLeche.Model.Rules.RedSound', 'ConLeche.Model.Rules.Motive'),
    # ConLeche.Model.Inductives.RunEnv -> ConLeche.Model.Cover: Unknown identifier `SetTheory` (`:25`)
    ('ConLeche.Model.Inductives.RunEnv', 'ConLeche.Model.Cover'),
    # ConLeche.Model.Install -> ConLeche.Model.BasisStep: Unknown identifier `ConsTransport` (`:69`)
    ('ConLeche.Model.Install', 'ConLeche.Model.BasisStep'),
    # ConLeche.Model.DivModCert -> ConLeche.Model.NatEqs: Unknown identifier `SetTheory` (`:44`)
    ('ConLeche.Model.DivModCert', 'ConLeche.Model.NatEqs'),
    # ConLeche.Model.BasisBlocks -> ConLeche.Model.BasisNatRec: Unknown identifier `WD_natZeroA_type` (`:49`)
    ('ConLeche.Model.BasisBlocks', 'ConLeche.Model.BasisNatRec'),
    # ConLeche.Model.StreamConsts -> ConLeche.Cached.Decls: Unknown identifier `DeclsRun` (`:184`)
    ('ConLeche.Model.StreamConsts', 'ConLeche.Cached.Decls'),
    # ConLeche.Model.Rules.ProofFastSound -> ConLeche.Model.Rules.Kit: Unknown identifier `SetTheory` (`:34`)
    ('ConLeche.Model.Rules.ProofFastSound', 'ConLeche.Model.Rules.Kit'),
    # ConLeche.Model.BasisEmpty -> ConLeche.Semantics.BasisTypes: Unknown identifier `WD_natZeroA_type` in ConLeche/Model/BasisBlocks.lean (`:49`)
    ('ConLeche.Model.BasisEmpty', 'ConLeche.Semantics.BasisTypes'),
    # ConLeche.Model.BasisNatRec -> ConLeche.Semantics.BasisTypes: Unknown identifier `WD_natZeroA_type` in ConLeche/Model/BasisBlocks.lean (`:49`)
    ('ConLeche.Model.BasisNatRec', 'ConLeche.Semantics.BasisTypes'),
    # ConLeche.Model.Rules.IotaSound -> ConLeche.Model.Rules.Kit: Unknown identifier `SetTheory` (`:63`)
    ('ConLeche.Model.Rules.IotaSound', 'ConLeche.Model.Rules.Kit'),
    # ConLeche.Model.Inductives.BlockFormers -> ConLeche.Model.Cover: Unknown identifier `LfpCover` (`:263`)
    ('ConLeche.Model.Inductives.BlockFormers', 'ConLeche.Model.Cover'),
    # ConLeche.Model.Inductives.GenRunRows -> ConLeche.Model.Inductives.GenRecExtra: Unknown identifier `GenSpine` (`:104`)
    ('ConLeche.Model.Inductives.GenRunRows', 'ConLeche.Model.Inductives.GenRecExtra'),
    # ConLeche.Model.Inductives.BlockOverride -> ConLeche.Model.Inductives.BlockRead: Unknown identifier `SetTheory` (`:50`)
    ('ConLeche.Model.Inductives.BlockOverride', 'ConLeche.Model.Inductives.BlockRead'),
    # ConLeche.Model.Inductives.GenExtraRun -> ConLeche.Model.Inductives.GenRuleWdRun: Unknown identifier `SetTheory` (`:41`)
    ('ConLeche.Model.Inductives.GenExtraRun', 'ConLeche.Model.Inductives.GenRuleWdRun'),
    # ConLeche.Model.Inductives.ContKey -> ConLeche.SetModel.PiTeleSort: Unknown identifier `IsTy_piTele_univ` in ConLeche/Model/Inductives/ContFrameRead.lean (`:460`)
    ('ConLeche.Model.Inductives.ContKey', 'ConLeche.SetModel.PiTeleSort'),
    # ConLeche.Model.Inductives.GenWalkSynRun -> ConLeche.Verify.Inductives.BlockAccSyn: Unknown identifier `rootOpen` (`:346`)
    ('ConLeche.Model.Inductives.GenWalkSynRun', 'ConLeche.Verify.Inductives.BlockAccSyn'),
    # ConLeche.Model.Inductives.StoredRecs -> ConLeche.Model.Inductives.BlockCtors: Unknown identifier `setFList` (`:178`)
    ('ConLeche.Model.Inductives.StoredRecs', 'ConLeche.Model.Inductives.BlockCtors'),
    # ConLeche.Model.Inductives.GenNodeForest -> ConLeche.Model.Inductives.GenNodeListRun: Unknown identifier `ConLeche.MemberAt` (`:69`)
    ('ConLeche.Model.Inductives.GenNodeForest', 'ConLeche.Model.Inductives.GenNodeListRun'),
    # ConLeche.Model.Inductives.GenRuleDec -> ConLeche.Model.Inductives.GenRecRules: Unknown identifier `genRecIdx_spec` in ConLeche/Model/Inductives/GenWalkBlkRun.lean (`:448`)
    ('ConLeche.Model.Inductives.GenRuleDec', 'ConLeche.Model.Inductives.GenRecRules'),
    # ConLeche.Model.Inductives.BlockRecs -> ConLeche.Semantics.Inductives.DeclBlock: Unknown identifier `genRecIdx_spec` in ConLeche/Model/Inductives/GenWalkBlkRun.lean (`:448`)
    ('ConLeche.Model.Inductives.BlockRecs', 'ConLeche.Semantics.Inductives.DeclBlock'),
    # ConLeche.Model.Inductives.GenNodeListRun -> ConLeche.Model.Inductives.BlockCtorsStage: Unknown identifier `rootRunS_of` in ConLeche/Model/Inductives/GenNodeForest.lean (`:92`)
    ('ConLeche.Model.Inductives.GenNodeListRun', 'ConLeche.Model.Inductives.BlockCtorsStage'),
    # ConLeche.Verify.Inductives.PosKeyLeaves -> ConLeche.Verify.Inductives.NestContInv: Unknown identifier `rootRunS_of` in ConLeche/Model/Inductives/GenNodeForest.lean (`:92`)
    ('ConLeche.Verify.Inductives.PosKeyLeaves', 'ConLeche.Verify.Inductives.NestContInv'),
    # ConLeche.Verify.Inductives.GenNodeFacts -> ConLeche.Verify.Inductives.ClassGenScope: Unknown identifier `rootRunS_of` in ConLeche/Model/Inductives/GenNodeForest.lean (`:92`)
    ('ConLeche.Verify.Inductives.GenNodeFacts', 'ConLeche.Verify.Inductives.ClassGenScope'),
    # ConLeche.Model.Inductives.BlockStep -> ConLeche.Model.Inductives.StoredRecs: Unknown identifier `recEntries` (`:302`)
    ('ConLeche.Model.Inductives.BlockStep', 'ConLeche.Model.Inductives.StoredRecs'),
    # ConLeche.Model.Inductives.GenWalkDerKit -> ConLeche.Model.Inductives.ContFrameRead: Unknown identifier `FrameAt` (`:188`)
    ('ConLeche.Model.Inductives.GenWalkDerKit', 'ConLeche.Model.Inductives.ContFrameRead'),
    # ConLeche.Model.Inductives.GenCallData -> ConLeche.Model.Inductives.GenCallKit: Unknown identifier `genRecIdx_spec` in ConLeche/Model/Inductives/GenWalkBlkRun.lean (and GenWalkOutRun, GenWal (`:448`)
    ('ConLeche.Model.Inductives.GenCallData', 'ConLeche.Model.Inductives.GenCallKit'),
    # ConLeche.Model.Inductives.GenNodeListOpenRun -> ConLeche.Model.Inductives.GenNodeFamFit: Unknown identifier `genRun_nodeFrameTie_placed` in ConLeche/Model/Inductives/GenWalkDerRun.lean (`:1456`)
    ('ConLeche.Model.Inductives.GenNodeListOpenRun', 'ConLeche.Model.Inductives.GenNodeFamFit'),
    # ConLeche.Model.Inductives.NodePlacedRun -> ConLeche.Model.Inductives.GenNodeFamFit: Unknown identifier `genRun_nodeFrameTie_placed` in ConLeche/Model/Inductives/GenWalkDerRun.lean (`:1456`)
    ('ConLeche.Model.Inductives.NodePlacedRun', 'ConLeche.Model.Inductives.GenNodeFamFit'),
    # ConLeche.Model.Inductives.BlockInstall -> ConLeche.Model.Inductives.BlockLfpOk: Unknown identifier `genRun_nodeFrameTie_placed` in ConLeche/Model/Inductives/GenWalkDerRun.lean (`:1456`)
    ('ConLeche.Model.Inductives.BlockInstall', 'ConLeche.Model.Inductives.BlockLfpOk'),
    # ConLeche.Verify.Inductives.BlockAccSyn -> ConLeche.Verify.Inductives.PositivityInv: Unknown identifier `genRun_nodeFrameTie_placed` in ConLeche/Model/Inductives/GenWalkDerRun.lean (`:1456`)
    ('ConLeche.Verify.Inductives.BlockAccSyn', 'ConLeche.Verify.Inductives.PositivityInv'),
    # knot_induct₂ (agent/fuelfree): `EnvExt.lean`'s statements name `pureFns` (`knot_ext`),
    # `whnfTelescope` and `reducedFormer` through this; the census attributes them elsewhere.
    # Measured by demoting it alone (unknown identifier `pureFns`,
    # `EnvExt.lean:556`; `whnfTelescope`, `:579`; `reducedFormer`, `:607`).
    ('ConLeche.Verify.EnvExt', 'ConLeche.Kernel.Inductives.BlockTail'),
    # fuel-free port: `BridgeWfImp.lean`'s statements name `Expr`, `Name`, `natOpNames`
    # (`BridgeWfImp.lean:42`, `:52`) and `Bridge.lean`'s `Env`, `WhnfCoreBridge`
    # (`Bridge.lean:32`, `:33`) through these.  Each measured by demoting it alone (unknown
    # identifier at the cited line).
    ('ConLeche.Verify.BridgeWfImp', 'ConLeche.Kernel.Checker'),
    ('ConLeche.Verify.Rules.Bridge', 'ConLeche.Verify.Rules.Defs'),
    # task #629 (con-ron #166): `PureRun.lean`'s statements name `BlockRun` (through `Scoped`) and
    # `FreshNames` (`PushChain`, through `IotaRead`); `IsModelRecords.lean`'s name `constantsOf`
    # (`IsModel`), `checkDecl` (`Kernel.CheckDecl`) and reach `ConstantInfo.dropCaps` by
    # dot-notation (`BasisBlock`).  Each measured by demoting it alone (unknown identifier
    # `BlockRun`, `PureRun.lean:195`; `FreshNames`, `:82`; `constantsOf`, `IsModelRecords.lean:77`;
    # `checkDecl`, `:467`; invalid field `dropCaps`, `:798`).
    ('ConLeche.Verify.Cached.PureRun', 'ConLeche.Verify.Cached.Scoped'),
    ('ConLeche.Verify.Cached.PureRun', 'ConLeche.Verify.Inductives.IotaRead'),
    ('ConLeche.Verify.IsModelRecords', 'ConLeche.IsModel'),
    ('ConLeche.Verify.IsModelRecords', 'ConLeche.Kernel.CheckDecl'),
    ('ConLeche.Verify.IsModelRecords', 'ConLeche.Verify.BasisBlock'),
    # task #627: the Verify olean files' statements name the specification's `ViewOf`,
    # `InClosure` (`Files.lean:643`, `:653`) and `Under`, `FS.AgreeUnder` (`Local.lean:149`,
    # `:150`) through these.  Each measured by demoting it alone (unknown identifier at the line).
    ('ConLeche.Verify.Frontend.Olean.Files', 'ConLeche.Frontend.Olean.Snapshot'),
    # task #627: `Verify/Driver/Graph.lean`'s statements name `Node` (`Graph.lean:33`) and reach
    # `Roots.Ok`/`Roots.bare` by dot-notation (`:72`).  Each measured by demoting it alone.
    ('ConLeche.Verify.Driver.Graph', 'ConLeche.Driver.Graph'),
    ('ConLeche.Verify.Driver.Graph', 'ConLeche.Verify.Frontend.Olean.Roots'),
    ('ConLeche.Verify.Frontend.Olean.Local', 'ConLeche.Frontend.Olean.Snapshot'),
    # task #618: `SeesOwn.lean`'s statements name `entryConstants` (`OleanInput`), `StoredAs`
    # (`IsModelRecords`) and `R.names`'s membership (`Run`, through `Routes`).  Measured by
    # demoting each (unknown identifier `entryConstants`, `SeesOwn.lean:45`; `StoredAs`, `:337`;
    # a stuck `Membership Name`, `:302`).
    ('ConLeche.Verify.Driver.SeesOwn', 'ConLeche.OleanInput'),
    ('ConLeche.Verify.Driver.SeesOwn', 'ConLeche.Verify.IsModelRecords'),
    ('ConLeche.Verify.Driver.SeesOwn', 'ConLeche.Verify.Driver.Routes'),
    # task #608: `ReachFrom.lean`'s statements reach `Roots.Trims` by dot-notation (`a.Trims L`).
    # Measured by demoting it alone (invalid field `Trims`, `ReachFrom.lean:163`).
    ('ConLeche.Verify.Driver.ReachFrom', 'ConLeche.Verify.Frontend.Olean.Roots'),
    # task #607: `Verify/Frontend/Olean/Local.lean`'s statements name `modDir`/`modFile`, `FS`,
    # `ModelIO`, `Roots` and `readOleansAt` through this.  Measured by demoting it alone (unknown
    # identifier `Frontend.Olean.modDir`, `Local.lean:34`; `FS`, `:38`).
    ('ConLeche.Verify.Frontend.Olean.Local', 'ConLeche.Frontend.Olean.Records'),
    # task #501: `PropPart.lean`'s statements name `CState`, `typeIsPropC` (through
    # `ConLeche.Driver.Reach`) and `EnvWF`; `RouteCtx.lean`'s name `StmtRecord` (`Copies`),
    # `homeMerged` (`Provenance`) and `Run.cap`'s membership (`ComposeReads`).  Each measured by
    # demoting it alone (unknown identifier `CState`, `PropPart.lean:41`; `EnvWF`, `:40`;
    # `StmtRecord`, `RouteCtx.lean:460`; `homeMerged`, `:526`; a stuck `Membership`, `:489`).
    ('ConLeche.Verify.Driver.PropPart', 'ConLeche.Driver.Reach'),
    ('ConLeche.Verify.Driver.PropPart', 'ConLeche.Verify.EnvWF'),
    ('ConLeche.Verify.Driver.RouteCtx', 'ConLeche.Verify.Driver.ComposeReads'),
    ('ConLeche.Verify.Driver.RouteCtx', 'ConLeche.Verify.Driver.Copies'),
    ('ConLeche.Verify.Driver.RouteCtx', 'ConLeche.Verify.Driver.Provenance'),
    # task #448: `ReachFrom.lean`'s statements name `PartKey`, `ModelIO.AllOk` and `SM.Good`
    # (the last by dot-notation) through these.  Each measured by demoting it alone (unknown
    # identifier `PartKey`, `ReachFrom.lean:42`; unknown constant `ModelIO.AllOk`, `:225`;
    # invalid field `Good`, `:149`).
    ('ConLeche.Verify.Driver.ReachFrom', 'ConLeche.Driver.Reach'),
    ('ConLeche.Verify.Driver.ReachFrom', 'ConLeche.Verify.Frontend.ModelIO'),
    ('ConLeche.Verify.Driver.ReachFrom', 'ConLeche.Verify.Frontend.Olean.Sparse'),
    # task #619: statements name `CheckerOps`, `CheckMode`, `FEnv` (`ViewCongr.lean:49`) and
    # `EntryScoped` (`Scoped.lean:53`), `DeclQuotRun` (`:361`), `checkDeclKind` (`:306`),
    # `ClassMajorRun` (`:571`) through these.  Each measured by demoting it alone (unknown
    # identifier at the cited line).
    ('ConLeche.Verify.Cached.ViewCongr', 'ConLeche.Cached.Justify'),
    ('ConLeche.Verify.Cached.Scoped', 'ConLeche.Modular'),
    ('ConLeche.Verify.Cached.Scoped', 'ConLeche.Semantics.DeclRun'),
    ('ConLeche.Verify.Cached.Scoped', 'ConLeche.Semantics.Inductives.DeclBlock'),
    ('ConLeche.Verify.Cached.Scoped', 'ConLeche.Verify.Inductives.GenRecRun'),
    # task #469 (measured in #463's merge): `Verify/Rules/Refine.lean`'s statements name
    # `inferTypeCoreIO`, `whnfTelescope`, `EnvRefines` through these (unknown identifier at
    # `Refine.lean:43`, `:68`, `:30` when each is demoted alone; `inferTypeCoreIO` is now
    # `inferTypeIO`, in `Kernel/TypeChecker`).
    ('ConLeche.Verify.Rules.Refine', 'ConLeche.Kernel.TypeChecker'),
    ('ConLeche.Verify.Rules.Refine', 'ConLeche.Kernel.Inductives.Positivity'),
    ('ConLeche.Verify.Rules.Refine', 'ConLeche.Rules.Refine'),
    # task #463: the context model's files state over `Env`, `Expr`, `natFragOk` through these.
    # Each measured by demoting it alone (unknown identifier `Env`, `RestrictLfp.lean:29`;
    # `Name`, `RestrictNat.lean:29`; `natFragOk`, `RestrictNat.lean:68`).
    ('ConLeche.Model.Modular.RestrictLfp', 'ConLeche.Model.Modular.RestrictBase'),
    ('ConLeche.Model.Modular.RestrictNat', 'ConLeche.Model.Modular.RestrictBase'),
    ('ConLeche.Model.Modular.RestrictNat', 'ConLeche.Verify.NatOpFrag'),
    # (`Main.lean:29`, unknown identifier `SetTheory` in its `variable`s, when demoted alone)
    ('ConLeche.Model.Modular.Main', 'ConLeche.Model.Modular.Instance'),
    # task #521: the uniform install's well-formedness lemmas' public statements
    # name `DeclBlockRun`, `BlockRun`, `MemberDeclaredWF`, `EnvWF`; the census
    # attributes them elsewhere.  Measured by demoting both (unknown identifier
    # `Env`, `EnvWF`, `BlockShape`, `DeclBlockWF.lean:40`).
    ('ConLeche.Semantics.Inductives.DeclBlockWF', 'ConLeche.Semantics.Inductives.DeclBlock'),
    ('ConLeche.Semantics.Inductives.DeclBlockWF', 'ConLeche.Verify.Inductives.BlockWF'),
    # task #521: the axiom installs read `nonempty_shapes`, `ofReducePin_type`,
    # `reduceElem_sort` (`Verify/StdAxiomPin`) through these two re-exports, in
    # proofs the census does not attribute.  Measured by demoting each (unknown
    # identifier `nonempty_shapes`, `AxiomPin.lean:179`; `ofReducePin_type`,
    # `AxiomReduce.lean:60`).
    ('ConLeche.Model.AxiomMem', 'ConLeche.Verify.StdAxiomPin'),
    ('ConLeche.Model.AxiomPin', 'ConLeche.Model.AxiomMem'),
    # task #498 L4: the recursor stage's equations state the twins (`genRecCheckC`,
    # `targetCtorAtC`, …) against the specification at `sharedOpsC`.
    # Measured: demoting the edge breaks the file (unknown identifier `TargetMajor`,
    # `targetCtorAtC`, `IndRecC.lean:30`).
    ('ConLeche.Verify.Cached.IndRecC', 'ConLeche.Cached.CheckerC'),
    # task #498: the inductive check's walk lemmas state the cached walks
    # (`replaceFVarsP`, `replaceFVarsC`, …) against the specification's
    # (`Expr.replaceFVars`, `closeTelescope`, …).  Measured: demoting either breaks
    # the file (unknown identifier `replaceFVarsP`, `IndWalksC.lean:40`; unknown
    # field `replaceFVars`, `IndWalksC.lean:32`).
    ('ConLeche.Verify.Cached.IndWalksC', 'ConLeche.Cached.ExprOpsC'),
    ('ConLeche.Verify.Cached.IndWalksC', 'ConLeche.Kernel.Inductives.GenRec'),
    # task #579: the overlay lemmas' public statements name `FEnv`, `ConstantInfo`,
    # `BlockShape`; once the file reads the lookup through `lookupIn` (`Kernel/FEnv`) the
    # census attributes them to the private `KnotCongr` import.  Measured: demoting the
    # edge breaks the file (unknown identifier `FEnv`, `BlockOverlay.lean:99`).
    ('ConLeche.Verify.Cached.BlockOverlay', 'ConLeche.Cached.CheckerC'),
    # task #498 L2: the positivity twins' equations name `Name`, `Expr`, `sharedOpsC`
    # (`IndPositivityC.lean:33`, unknown identifier); `DiscC4`'s guard lemmas after the
    # openers moved out (`DiscC4.lean:455`, the kernel no longer finds `projRowsC_spec`).
    # Each measured by demoting it alone.
    ('ConLeche.Verify.Cached.IndPositivityC', 'ConLeche.Cached.CheckerC'),
    ('ConLeche.Verify.Cached.DiscC4', 'ConLeche.Verify.ProjGuard'),
    # task #498 L3: the pass's and the classes' twin equations state the twins
    # against the specification at `sharedOpsC`.  Measured: demoting the import
    # breaks the file (unknown identifier `FEnv`, `IndBlockC.lean:34`).
    ('ConLeche.Verify.Cached.IndBlockC', 'ConLeche.Cached.CheckerC'),
    # task #498 L5: the tail's equations state the twins (`streamRecsCheckC`, …) against the
    # specification at `sharedOpsC` (`FEnv`, `Level`).  Measured:
    # demoting it breaks the file (unknown identifier `FEnv`, `IndTailC.lean:29`).
    ('ConLeche.Verify.Cached.IndTailC', 'ConLeche.Cached.CheckerC'),
    # task #492: the guard-row lemmas' public statements name `projGuardRowsGo`,
    # `GuardRowsWS`'s `WScoped`; the census attributes them to the private imports
    # (`LooseBVar`, `Subst`).  Measured: demoting either breaks the file (unknown
    # identifier `projGuardRowsGo`, `ProjGuard.lean:45`; `Expr.WScoped`, `ProjGuard.lean:30`).
    ('ConLeche.Verify.ProjGuard', 'ConLeche.Kernel.CoreDefs'),
    ('ConLeche.Verify.ProjGuard', 'ConLeche.Verify.Shift'),
    # task #480 (the merge of #481): `readOleansAt_filled` and its neighbours state `OleanRead`,
    # `readOleansAt`, `Merged`, `mergeAll`, `blocksOk`, `declsOf`.  Measured: demoting either
    # breaks the file (unknown identifier `OleanRead`, `Files.lean:544`).
    ('ConLeche.Verify.Frontend.Olean.Files', 'ConLeche.Frontend.Olean.Records'),
    ('ConLeche.Verify.Frontend.Olean.Files', 'ConLeche.Verify.Frontend.Olean.Merge'),
    # task #480: `reducedFormer_cv` and its neighbours state `CheckerOps`, `reducedFormer` and `WScoped`.
    # Measured: demoting either breaks the file (`NestContInv.lean:28`, unknown identifier).
    ('ConLeche.Verify.Inductives.NestContInv', 'ConLeche.Kernel.Inductives.Positivity'),
    ('ConLeche.Verify.Inductives.NestContInv', 'ConLeche.Verify.Shift'),
    # task #480: `checkBlockPositivity_deriv` states `BlockShape` and `checkBlockPositivity`.  Measured.
    ('ConLeche.Verify.Inductives.PosDerivInv', 'ConLeche.Kernel.Inductives.BlockInstall'),
    # task #480: `OpenedCtx`'s `variable`s name `SetTheory` through it.
    # Measured: demoting it breaks the file (unknown identifier `SetTheory`,
    # `OpenedCtx.lean:29`).
    ('ConLeche.Model.OpenedCtx', 'ConLeche.Model.Currency'),
    # task #497: `ViewCongr`'s public statements name `CheckerOps`, `CheckMode`, `FEnv`,
    # `sharedOpsC`; once it imports `PinsC` (which re-exports `ParsedC`) the census
    # attributes them to that private import.  Measured: demoting it breaks the file
    # (unknown identifier `CheckerOps`, `ViewCongr.lean:44`).
    ('ConLeche.Verify.Cached.ViewCongr', 'ConLeche.Cached.ParsedC'),
    # task #515: each MEASURED by demoting it alone.  `UnitSound`'s `variable`s
    # name `SetTheory` through `Inputs` (unknown identifier `SetTheory`,
    # `UnitSound.lean:47`); the certificate bridges' statements name
    # `iotaCertsFullFueled` (`Knot`, `Certs.lean:38`) and `DefEqBridge`
    # (`Defs`, `Certs.lean:35`); the census attributes them to the private imports.
    ('ConLeche.Model.Rules.UnitSound', 'ConLeche.Model.Rules.Inputs'),
    ('ConLeche.Verify.Rules.Certs', 'ConLeche.Verify.Knot'),
    ('ConLeche.Verify.Rules.Certs', 'ConLeche.Verify.Rules.Defs'),
    # task #480: each MEASURED by demoting it alone (the module stops building).
    ('ConLeche.Verify.Cached.PushChain', 'ConLeche.Verify.Cached.DeclPushes'),
    ('ConLeche.Verify.Inductives.NestNfScope', 'ConLeche.Verify.Inductives.PositivityInv'),
    ('ConLeche.Model.Inductives.BlockDatum', 'ConLeche.Model.Inductives.RunEnv'),
    ('ConLeche.Model.Inductives.DeclaredShapes', 'ConLeche.Verify.Inductives.NestScope'),
    ('ConLeche.Verify.Inductives.GenRecRun', 'ConLeche.Verify.EnvWF'),
    # task #470: the olean proofs' public statements name `Region`, `nameP`,
    # `exprP` (through the reader's `Fast`) and `IsKind`, `Kid`, `KindOK`
    # (through `Kids`); the census attributes them to the private imports.
    # Each measured by demoting it (unknown identifier `Region`,
    # `Engine.lean:25`; `IsKind`, `Sparse.lean:104`).
    ('ConLeche.Verify.Frontend.Olean.Engine', 'ConLeche.Frontend.Olean.Fast'),
    ('ConLeche.Verify.Frontend.Olean.Sparse', 'ConLeche.Verify.Frontend.Olean.Kids'),
    # task #481: the snapshot theorems' public statements name `ModelIO.Det`,
    # `foldList`; the model finds the module's other public-interface miss first
    # (`Verify.Frontend.Olean.Emit`), one token, so that this one adds nothing.
    # Measured by demoting it (no field `Det`, `Files.lean:54`).
    ('ConLeche.Verify.Frontend.Olean.Files', 'ConLeche.Verify.Frontend.ModelIO'),
    # task #443: `FormerRead`, `familyTelescope_read` and their neighbours state
    # `EnvModelM`, `RulesInputs`, `TeleRed`, `CtxOkP` through these; `RunEnv`'s
    # importers reach `EnvModelM.lfp_ok_transport` by dot-notation through it.
    # Measured by demoting them (unknown identifier `RulesInputs`, `TeleRed`, `CtxOkP`,
    # `FamilyRun.lean:53-55`; invalid field `lfp_ok_transport`, `StreamRecsSwap.lean:138`).
    ('ConLeche.Model.Inductives.FamilyRun', 'ConLeche.Model.Env.EnvModelM'),
    ('ConLeche.Model.Inductives.FamilyRun', 'ConLeche.Model.Rules.Inputs'),
    ('ConLeche.Model.Inductives.FamilyRun', 'ConLeche.Verify.Rules.Refine'),
    ('ConLeche.Model.Inductives.FamilyRun', 'ConLeche.Model.CtxOkP'),
    ('ConLeche.Model.Inductives.RunEnv', 'ConLeche.Model.Env.CanonCrest'),
    # `ExportC`'s public definitions name `Declaration`, `ConstantVal`
    # (unknown identifier, `ExportC.lean:65`); the census attributes them to
    # its other imports.
    ('ConLeche.Frontend.ExportC', 'ConLeche.Kernel.Env'),
    # (likewise `Region`, `ImportF`: unknown identifier, `Reads.lean:40`)
    ('ConLeche.Verify.Frontend.Olean.Reads', 'ConLeche.Frontend.Olean.Reads'),
    ('ConLeche.Verify.Frontend.Olean.Prefix', 'ConLeche.Frontend.Olean.Fast'),
    ('ConLeche.Verify.Frontend.Olean.Reads', 'ConLeche.Frontend.Olean.Header'),
    # lane CHEAPPROJ: `DefEqBridge`'s public statements name `DefEqBridge`/
    # `DefEq` (through `Defs`) and `QuickExit`/`quickDefEqFueled` (through
    # `DefEqStepInv`); the census attributes them to its private `RedBridge`
    # import instead.  Each MEASURED by demoting it alone (unknown
    # identifier `DefEqBridge`, `DefEqBridge.lean:39`; `QuickExit`, `:40`).
    ('ConLeche.Verify.Rules.DefEqBridge', 'ConLeche.Verify.Rules.Defs'),
    ('ConLeche.Verify.Rules.DefEqBridge', 'ConLeche.Verify.Rules.DefEqStepInv'),
    # task #431: `StreamRecsInv`'s public statements name `RecShape`,
    # `streamRecs`, `consBlockRecsT` (all through `BlockTail`); the census
    # attributes them elsewhere.  Measured by demoting it (unknown
    # identifier `RecShape`, `StreamRecsInv.lean:21`).
    ('ConLeche.Verify.Inductives.StreamRecsInv', 'ConLeche.Kernel.Inductives.BlockTail'),
    # task #431: `DeclBlockStep`'s public `declBlock` names
    # `Semantics.DeclBlockRun`, which it receives through this re-export.
    # Measured by demoting it (unknown identifier
    # `ConLeche.Semantics.DeclBlockRun`, `DeclBlockStep.lean:76`).
    ('ConLeche.Model.Inductives.DeclBlock', 'ConLeche.Semantics.Inductives.DeclBlock'),
    # task #431: `StreamRecsSem`'s public statements name `PiTeleAV` and
    # `recTyCheck`/`ruleAgree`; the census attributes them elsewhere.
    # Measured by demoting each alone (unknown identifier `PiTeleAV`,
    # `StreamRecsSem.lean:120`; `ConLeche.recTyCheck`, `:224`).
    ('ConLeche.Model.Inductives.StreamRecsSem', 'ConLeche.Model.IndTele'),
    ('ConLeche.Model.Inductives.StreamRecsSem', 'ConLeche.Kernel.Inductives.StreamRecs'),
    # lane SIMP-AD: measured — demoting it breaks the file's own statements
    # (`Expr.eraseFVarTys`, `NestCallSyn.lean:34`; `targetPiDomsWith`, `:112`).
    ('ConLeche.Verify.Inductives.NestCallSyn', 'ConLeche.Kernel.Inductives.RecCheck'),
    # lane NODESIMP (M1, the dead-code cut): the census calls these
    # demotable, but demoting each file's pair breaks its build (measured:
    # `PosFieldLeaf` — `Expr`, `:33`, with both demoted; `PosTree`, `:88`,
    # with only `PosNodes` demoted; `Expr.ErasedEq`/`LocList` otherwise;
    # `BlockRuleGrading` — `SetTheory`, `:36`, with both demoted).
    ('ConLeche.Model.Inductives.PosFieldLeaf', 'ConLeche.Model.Inductives.TargetRecRead'),
    ('ConLeche.Model.Inductives.PosFieldLeaf', 'ConLeche.Verify.Inductives.PosNodes'),
    ('ConLeche.Model.Inductives.BlockRuleGrading', 'ConLeche.Model.Inductives.BlockRuleRun'),
    # lane GENREC (G): measured by demoting each alone (unknown identifier
    # `blockRulePdomsAV`, `GenRecParams.lean:732`; `BlockMembersRun`, `:730`;
    # `SameDoms`, `:58`).
    ('ConLeche.Model.Inductives.GenRecParams', 'ConLeche.Model.Inductives.BlockRecData'),
    ('ConLeche.Model.Inductives.GenRecParams', 'ConLeche.Model.Inductives.BlockRecTyShapeRun'),
    ('ConLeche.Model.Inductives.GenRecParams', 'ConLeche.Model.Inductives.GenRecStage'),
    # lane GENREC (F): the generated run's scoping and the positivity
    # check's table invariant name their inputs in PUBLIC statements; each
    # MEASURED by demoting it alone (unknown identifier `GenRecRun`,
    # `GenRecScoped.lean:364`; `ScB`, `:377`; `EnvWF`, `NestNfScope.lean:629`;
    # `ScB`, `:56`; `NestCtxOk`, `:82`; `blockNestCtx_inv`, reached by
    # `GenRecScoped.lean:368` through `NestNfScope`).
    ('ConLeche.Verify.Inductives.GenRecScoped', 'ConLeche.Verify.Inductives.GenRecRun'),
    ('ConLeche.Verify.Inductives.GenRecScoped', 'ConLeche.Verify.Inductives.NestNfScope'),
    ('ConLeche.Verify.Inductives.NestNfScope', 'ConLeche.Verify.EnvWF'),
    ('ConLeche.Verify.Inductives.NestNfScope', 'ConLeche.Verify.Inductives.ClassGenScope'),
    ('ConLeche.Verify.Inductives.NestNfScope', 'ConLeche.Verify.Inductives.NestScope'),
    # lane GENREC: the generated stage's run records name the stage's
    # kernel data (`classStreamRecs`, `ClassKey`, …) and the target check's
    # major record (`TargetMajorRun`) in their PUBLIC statements; each
    # MEASURED by demoting it alone (unknown identifier `classStreamRecs`,
    # `GenRecRun.lean:74`; unknown identifier `TargetMajorRun`, `:103`).
    # lane GENREC (D1): the generated constant's facts (`ConstChecked`,
    # re-exported by BlockRecRun) in PUBLIC statements; MEASURED by demoting
    # it alone (unknown identifier `ConstChecked`, `GenRecRun.lean:337`).
    ('ConLeche.Verify.Inductives.GenRecRun', 'ConLeche.Verify.Inductives.BlockRecRun'),
    ('ConLeche.Verify.Inductives.GenRecRun', 'ConLeche.Kernel.Inductives.GenRec'),
    ('ConLeche.Verify.Inductives.GenRecRun', 'ConLeche.Verify.Inductives.RecCheckRun'),
    # sub-lane GENREC-D: the generated stage's cached simulation states its
    # lemmas over the stage's kernel data (`ClassSlot`, `classReadSlots`, …)
    # and the cached kit's (`WScoped`, `CState`, `TargetMajScoped`, `SimG`
    # through `TargetRecC`'s re-exports); each MEASURED by demoting it alone
    # (unknown identifier `ClassSlot`, `GenRecC.lean:52`; unknown identifier
    # `WScoped`, `:69`).
    ('ConLeche.Verify.Cached.GenRecC', 'ConLeche.Kernel.Inductives.GenRec'),
    ('ConLeche.Verify.Cached.GenRecC', 'ConLeche.Verify.Cached.TargetRecC'),
    # sub-lane SIMPAD-DF: `blockNestCtxS_sim₂`'s public statement names
    # `NestCtxOk` (reached through `BlockRunC`'s public `NestPosC` import
    # until the container memo went); MEASURED by demoting it alone
    # (unknown identifier `NestCtxOk`, `GenRecC.lean:275`).
    ('ConLeche.Verify.Cached.GenRecC', 'ConLeche.Verify.Inductives.NestScope'),
    # sub-lane GENREC-A: `GenRecStage`'s public statements name the run
    # record, the stage record, the generator's scoping and its syntax
    # predicates; each MEASURED by demoting it alone (unknown identifier
    # `GenRecRun`, `GenRecStage.lean:329`; `RecTyGen`, `:378`;
    # `ClassGenScoped`, `:221`; unknown constant `ConLeche.Expr.Plain`, `:77`).
    ('ConLeche.Model.Inductives.GenRecStage', 'ConLeche.Verify.Inductives.GenRecRun'),
    ('ConLeche.Model.Inductives.GenRecStage', 'ConLeche.Verify.Inductives.RecStage'),
    ('ConLeche.Model.Inductives.GenRecStage', 'ConLeche.Verify.Inductives.ClassGenScope'),
    ('ConLeche.Model.Inductives.GenRecStage', 'ConLeche.Verify.Inductives.ClassGenSyntax'),
    # lane LIBMERGE (the block library merged into fewer modules): four
    # re-exports the model calls demotable, each MEASURED by demoting it
    # alone.  `BlockRecTower`'s public statements name `dnegSpace`,
    # `choiceV`, `piR`, `ITerm`, `interp` through `TowerKit`
    # (`Unknown identifier dnegSpace`, `BlockRecTower.lean:64`);
    # `StructEntryKit`'s namespace block opens `SetTheory` and its public
    # statements name `fvsD`/`tfvD`/`projArgsD`, reached through
    # `StructRecKit` and its `DirectGen` re-export (`Unknown identifier
    # SetTheory`, `StructEntryKit.lean:57`; `ConLeche.fvsD`, `:1152`);
    # `DeclBlock`'s `DeclNative` re-export carries `spineFit_take` to
    # `BlockRecData` (`Unknown identifier spineFit_take`,
    # `BlockRecData.lean:1898`).
    ('ConLeche.Semantics.Tower.BlockRecTower', 'ConLeche.Semantics.Tower.TowerKit'),
    ('ConLeche.Model.Inductives.StructEntryKit', 'ConLeche.Model.Inductives.StructRecKit'),
    ('ConLeche.Model.Inductives.StructRecKit', 'ConLeche.Verify.Inductives.DirectGen'),
    ('ConLeche.Model.Inductives.DeclBlock', 'ConLeche.Model.Inductives.DeclNative'),
    # lane DNEWB: `FixTeleBound` lost its `FixNoBVar` import (deleted whole)
    # and now reaches `SetTheory` (its public `variable [SetTheory V]`)
    # through `StructEntryFree`; MEASURED by demoting it alone (unknown
    # identifier `SetTheory`, `FixTeleBound.lean:37`).
    ('ConLeche.Model.Inductives.FixKit', 'ConLeche.Model.Inductives.StructEntryKit'),
    # lane PARKFIX: moving the parked completeness modules to
    # `ConLeche/Complete/` changed the census's IMPORT ORDER (the module list
    # is alphabetical), and with it which module a lazily realised auxiliary
    # constant (`….eq_1` and the like) is attributed to — `Verify/Subst`'s
    # rows became `Verify/PropRead`'s — so the model stopped seeing these two
    # re-exports.  Each MEASURED by demoting it alone: `BlockCallCerts`
    # (unknown identifier `SetTheory`, `BlockCallCerts.lean:29`),
    # `StructBits` (unknown `ConLeche.whnf_sort`/`inferTypeCore_forallE_eq`,
    # `BlockRecPreRun.lean:2330–2363`).
    ('ConLeche.Model.Inductives.BlockCallCerts', 'ConLeche.Model.Inductives.BlockRep'),
    ('ConLeche.Model.Inductives.StructFrameKit', 'ConLeche.Verify.BinderLoop'),
    # lane DELMOD s2: `StructRecSpine`'s `IndPinGrade` re-export is what the
    # struct/fix proofs downstream reach `IndPinGrade`/`IndReduct` through;
    # MEASURED by demoting it alone (unknown identifier: `wellDenoted_instSeq`
    # at `StructBodyFrames.lean:295` and `FixEntryLaw.lean:261`, then
    # `denoteMeta_mkAppN_of` at `BlockRecTyShapeRun.lean:242`).
    ('ConLeche.Model.Inductives.StructRecKit', 'ConLeche.Model.IndPinGrade'),
    # lane RPTIE: two re-exports the model calls demotable, each MEASURED by
    # demoting it alone.  `NestScope`'s public statements name `TargetMajor`
    # and `targetSeeds` (`mem_targetSeeds`, `targetSeeds_mem`; unknown
    # identifier `TargetMajor`, `NestScope.lean:517`) from `RecCheck`;
    # `StructFrameKit`'s name `PiTeleAV` (`StructFrameKit.lean:762`) from
    # `IndTowerRead` — the census now attributes it elsewhere.
    ('ConLeche.Verify.Inductives.NestScope', 'ConLeche.Kernel.Inductives.RecCheck'),
    ('ConLeche.Model.Inductives.StructFrameKit', 'ConLeche.Model.IndTowerRead'),
    # lane SEEDDEFEQ M2: `ClassMatchRun`'s public statements reach
    # `Expr.replaceFVars` by dot-notation (`targetCanonParams`' unfolding,
    # `:85`) through `RecCheck`, and `Expr.ErasedEq` (`:35`) through
    # `Subst`; MEASURED by demoting each alone.
    ('ConLeche.Verify.Inductives.ClassMatchRun', 'ConLeche.Kernel.Inductives.RecCheck'),
    ('ConLeche.Verify.Inductives.ClassMatchRun', 'ConLeche.Verify.Subst'),
    # lane NESTIND session 28 (the calls' kit, landed with its consumer):
    # six re-exports the model calls demotable, each MEASURED by demoting it
    # alone.  `TargetCallEntry` loses `Expr.ErasedEqL` (`:40`, via
    # `TargetNodeRb`) and `TargetCallRun` (`:55`, `RecCheckRun`);
    # `TargetCallRead` loses `ITerm.substAV` (`:46`, `Reading.SubstFvars`),
    # `holeP` (`:202`, `NestPosMono`), `LocList` (`:77`, `TargetNodeRead`);
    # `NestCallRun` loses `FEnv` (`:42`, `RecCheckRun`).
    ('ConLeche.Model.Inductives.TargetCallEntry', 'ConLeche.Model.Inductives.TargetNodeRb'),
    ('ConLeche.Model.Inductives.TargetCallEntry', 'ConLeche.Verify.Inductives.RecCheckRun'),
    ('ConLeche.Model.Inductives.TargetCallRead', 'ConLeche.Model.Reading.SubstFvars'),
    ('ConLeche.Model.Inductives.TargetCallRead', 'ConLeche.Model.Inductives.NestPosMono'),
    ('ConLeche.Model.Inductives.TargetCallRead', 'ConLeche.Model.Inductives.TargetNodeRead'),
    ('ConLeche.Verify.Inductives.NestCallRun', 'ConLeche.Verify.Inductives.RecCheckRun'),
    # lane RP-ANNOT: `TargetCallGen` gained private imports (the move kit),
    # which changed the census's attribution; the model then calls its two
    # re-exports demotable.  Each MEASURED by demoting it alone: without
    # `TargetNodeRead`, `variable [SetTheory V]` fails (unknown identifier
    # `SetTheory`, `TargetCallGen.lean:59`); without `RecCheckRun`, the
    # statements' `TargetCallRun` (unknown identifier, `:381`).
    ('ConLeche.Model.Inductives.TargetCallGen', 'ConLeche.Model.Inductives.TargetNodeRead'),
    ('ConLeche.Model.Inductives.TargetCallGen', 'ConLeche.Verify.Inductives.RecCheckRun'),
    # lane NESTIND s23: `TargetNodeSem`'s public statements name `NodesSem`/
    # `NodeSemAt` (PosDerivNodes) and `BlockData`/`BlockNamesOk`/
    # `BlockHoleCtxFacts` (TargetNodeCover's re-exports); MEASURED by
    # demoting each (unknown identifier, `TargetNodeSem.lean:124` and `:47`).
    ('ConLeche.Model.Inductives.TargetNodeSem', 'ConLeche.Model.Inductives.PosDerivNodes'),
    ('ConLeche.Model.Inductives.TargetNodeSem', 'ConLeche.Model.Inductives.TargetNodeCover'),
    # lane NESTIND s23: `TargetNodeDynOf`'s public statements name `trueVal`
    # (TargetNodeAdm) and `NestedNodeDynOwed` (TargetNodeSem); MEASURED by
    # demoting each (unknown identifier, `TargetNodeDynOf.lean:75` and `:926`).
    ('ConLeche.Model.Inductives.TargetNodeDynOf', 'ConLeche.Model.Inductives.TargetNodeAdm'),
    ('ConLeche.Model.Inductives.TargetNodeDynOf', 'ConLeche.Model.Inductives.TargetNodeSem'),
    # task #643: `Unique/RecTy`'s public statements name `FEnv`/`ClassGen`/
    # `classRecTyOk` (GenRecRun) and `SetTheory`/`EnvModel`/`OffBase` (Install);
    # MEASURED by demoting each (unknown identifier, `RecTy.lean:45` and `:125`).
    ('ConLeche.Unique.RecTy', 'ConLeche.Verify.Inductives.GenRecRun'),
    ('ConLeche.Unique.RecTy', 'ConLeche.Model.Install'),
    # task #643: `Unique/Run`'s public statements name `SetTheory` (BlockStep, task #646:
    # once through `Unique/View`) and `ClassOutParams` (TargetAuxFire); MEASURED by demoting
    # each (unknown identifier, `Run.lean:34` and `:135`).
    ('ConLeche.Unique.Run', 'ConLeche.Model.Inductives.BlockStep'),
    ('ConLeche.Unique.Run', 'ConLeche.Verify.Inductives.TargetAuxFire'),
    # task #643: `Unique/Iota`'s public statements name `SetTheory` (EvalGen)
    # and `listRel` (IotaRead); MEASURED by demoting each (unknown identifier,
    # `Iota.lean:35` and `:144`).
    ('ConLeche.Unique.Iota', 'ConLeche.Semantics.EvalGen'),
    ('ConLeche.Unique.Iota', 'ConLeche.Verify.Inductives.IotaRead'),
    # task #643: `Unique/IotaRun`'s public statements name `idRd` (ReadPres);
    # MEASURED by demoting it (unknown identifier, `IotaRun.lean:227`).
    ('ConLeche.Unique.IotaRun', 'ConLeche.Unique.ReadPres'),
    # task #643: `Unique/Walked`'s public statements name `SetTheory` (BlockStep, task #646:
    # once through `Unique/PosView`) and `ftOf`/`FitsP` (RunSig); demoted, unknown identifiers
    ('ConLeche.Unique.Walked', 'ConLeche.Model.Inductives.BlockStep'),
    ('ConLeche.Unique.Walked', 'ConLeche.Unique.RunSig'),
    # task #643: `Unique/WalkedN`'s public statements name `SetTheory`, `PosView`, `ftOf`
    # (through Walked); demoted, unknown identifier `SetTheory` (`WalkedN.lean:36`)
    ('ConLeche.Unique.WalkedN', 'ConLeche.Unique.Walked'),
    # task #643 (moved #646): `Verify/Inductives/RootHead`'s public statements name `NestCtx`, `Name` and the walk
    # (Positivity); demoted, unknown identifiers `NestCtx`, `Name` (`RootHead.lean:26`)
    ('ConLeche.Verify.Inductives.RootHead', 'ConLeche.Kernel.Inductives.Positivity'),
    # task #646: `BlockSpec.installed`'s exposed body names `streamRecs` (StreamRecsInv);
    # demoted, unknown identifier `streamRecs` (`BlockSpec.lean:62`)
    ('ConLeche.Verify.Inductives.BlockSpec', 'ConLeche.Verify.Inductives.StreamRecsInv'),
    # task #646: `IsType`/`RecTyOk`/`RuleOk`'s exposed bodies name the rules tier's relations;
    # demoted, unknown identifier `Rules.Infer` (`BlockSpec.lean:81`)
    ('ConLeche.Verify.Inductives.BlockSpec', 'ConLeche.Rules.Rel'),
    # task #646: `Verify/Inductives/BlockAccept`'s own statements name `RunView` and
    # `IsType`/`ConstOk`; MEASURED by demoting each (unknown identifier, `BlockAccept.lean:123`
    # and `:36`)
    ('ConLeche.Verify.Inductives.BlockAccept', 'ConLeche.Verify.Inductives.BlockRunView'),
    ('ConLeche.Verify.Inductives.BlockAccept', 'ConLeche.Verify.Inductives.BlockSpec'),
    # lane COMPLETE-2/3: the completeness theorem's public statements name
    # `MemberCtorD` (PosDeriv); MEASURED by demoting it (unknown
    # identifier, `Complete/PosDerivComplete.lean:57`).
    ('ConLeche.Complete.PosDerivComplete', 'ConLeche.Verify.Inductives.PosDeriv'),
    # lane POSDERIV: the positivity inversion's public statements name
    # `NestCtxOk` (NestScope) and `BlockShape.nestCtx`/`checkBlockPositivity`
    # (PositivityInv); MEASURED by demoting each (unknown identifier,
    # `PosDerivInv.lean:161` and `:930`).
    ('ConLeche.Verify.Inductives.PosDerivInv', 'ConLeche.Verify.Inductives.NestScope'),
    ('ConLeche.Verify.Inductives.PosDerivInv', 'ConLeche.Verify.Inductives.PositivityInv'),
    # lane POSDERIV s2: `storedFieldShapes_of_walk`'s public statement names
    # `MemberCtorD`/`PosTree`; MEASURED by demoting it (unknown
    # identifier, `DeclaredShapes.lean:1049`).
    ('ConLeche.Model.Inductives.DeclaredShapes', 'ConLeche.Verify.Inductives.PosDeriv'),
    # lane FLATACC: after the flat (W) witness went (LfpHoleWitness,
    # TupleContainer, Container, BlockHoleFlat deleted) the model stopped
    # attributing these re-exports; each MEASURED by demoting it alone
    # (`nonempty_shapes`, `AxiomPin.lean:304`; `interp_sort_mem`,
    # `TowerCons.lean:161` (deleted by task #362), for both Claims→Skeleton and Skeleton→Univ;
    # `capsOk_cons_proj`, `ProjCons.lean:210`; `essOfR_fixCtorDataList_getD`,
    # `BlockStageCtors.lean:257`; `fixFibre_zero_elim`, `FixZeroField.lean:97`;
    # `CtxOk.nil`, `BlockRecRead.lean:176`).  (Its AxiomMem→StdAxiomPin
    # entry went at task #342 R1: the model keeps that edge public
    # without it.)
    ('ConLeche.Model.Claims', 'ConLeche.Semantics.Skeleton'),
    ('ConLeche.Model.IndProjEta', 'ConLeche.Model.IndProjCaps'),
    ('ConLeche.Model.Tiers', 'ConLeche.Model.CtxOkKit'),
    # lane NESTIND session 9: `TargetClassCall`'s public statements name
    # `replF` (`TargetCallKit`), `TgtOutCls` (`TargetClass`), `TgtDsOk`
    # (`TargetFrame`) and `tgtMajor` (`TargetIhData`'s re-exports); each
    # MEASURED by demoting it alone (`Unknown identifier replF`, `:70`;
    # `TgtOutCls`, `:667`; `TgtDsOk`, `:233`; `tgtMajor`, `:133`).
    # `TargetCallCore`'s `tgtCall_coreFitG` names `TgtDsOk` (`Unknown
    # identifier TgtDsOk`, `TargetCallCore.lean:190`).
    ('ConLeche.Model.Inductives.TargetClassCall', 'ConLeche.Model.Inductives.TargetCallKit'),
    ('ConLeche.Model.Inductives.TargetClassCall', 'ConLeche.Model.Inductives.TargetClass'),
    ('ConLeche.Model.Inductives.TargetClassCall', 'ConLeche.Model.Inductives.TargetFrame'),
    ('ConLeche.Model.Inductives.TargetClassCall', 'ConLeche.Model.Inductives.TargetIhData'),
    ('ConLeche.Model.Inductives.TargetCallCore', 'ConLeche.Model.Inductives.TargetFrame'),
    # lane NESTIND session 14: `BlockStageRec`'s public statements name the
    # generic cons `consBlockRecsR` and `RecRulesShape` (`BlockWF`); MEASURED
    # by demoting it alone (`Unknown identifier consBlockRecsR`,
    # `BlockStageRec.lean:254`).
    ('ConLeche.Model.Inductives.BlockStageRec', 'ConLeche.Verify.Inductives.BlockWF'),
    # lane NESTIND session 7: `TargetOutCerts`' public statements name
    # `TgtDsOk` (`TargetFrame`) and `tgtRP`/`TgtOutCls`/`RecStageG` (through
    # `TargetOutGrade`'s re-exports); each MEASURED by demoting it alone
    # (`Unknown identifier TgtDsOk`, `TargetOutCerts.lean:80`; `Unknown
    # identifier tgtRP`, `:83`).
    ('ConLeche.Model.Inductives.TargetOutCerts', 'ConLeche.Model.Inductives.TargetFrame'),
    ('ConLeche.Model.Inductives.TargetOutCerts', 'ConLeche.Model.Inductives.TargetOutGrade'),
    # lane NESTKERN session 2: `TargetRecC`'s statement at :1001 names
    # `TargetTyEntry` (`RecCheckRun`); MEASURED by demoting it alone
    # (`Unknown identifier TargetTyEntry`, `TargetRecC.lean:1001`).
    ('ConLeche.Verify.Cached.TargetRecC', 'ConLeche.Verify.Inductives.RecCheckRun'),
    # lane NESTKERN: `checkBlockRecT_run`'s public statement names the
    # kernel's `checkBlockRecT` (`BlockTail`); MEASURED by demoting it alone
    # (`Unknown identifier checkBlockRecT`, `RecCheckRun.lean:873`).
    ('ConLeche.Verify.Inductives.RecCheckRun', 'ConLeche.Kernel.Inductives.BlockTail'),
    # lane L2: `TargetAuxFire`'s public statements name the kernel's
    # `auxRuleFire`/`FEnv`/`RecShape` and the Verify tier's
    # `Expr.instSeq`; each MEASURED by demoting it alone (`Unknown
    # identifier FEnv`, `:49`; `Unknown constant ConLeche.Expr.instSeq`,
    # `:165`).  Nothing imports the module yet (L6's consumer).
    ('ConLeche.Verify.Inductives.TargetAuxFire', 'ConLeche.Kernel.Inductives.RecCheck'),
    ('ConLeche.Verify.Inductives.TargetAuxFire', 'ConLeche.Verify.Subst'),
    # lane HOLE2 session 3: `BlockHoleGrade`'s public statements name
    # `BlockHoleCtxFacts`/`BlockNamesOk` (through `BlockPosRun`) and
    # `BlockHoleFacts` (`BlockLfpHoles`); each MEASURED by demoting it alone
    # (`Unknown identifier BlockNamesOk`/`BlockHoleCtxFacts`, `:104`;
    # `Unknown identifier BlockHoleFacts`, `:433`).
    ('ConLeche.Model.Inductives.BlockHoleGrade', 'ConLeche.Model.Inductives.BlockPosRun'),
    ('ConLeche.Model.Inductives.BlockHoleGrade', 'ConLeche.Model.Inductives.BlockLfpHoles'),
    # lane CONTSEM session 2: `Expr.substFvars`/`frameCrest_eq` are stated
    # over the kernel's `instPisWith`/`nestAbstract`/`NestCtx` and `Expr`;
    # MEASURED by demoting it alone (`Unknown identifier Expr`,
    # `SubstFvars.lean:25`).
    ('ConLeche.Verify.SubstFvars', 'ConLeche.Kernel.Inductives.Positivity'),
    # lane RECLIB session 3: the target check's scoping lemmas state
    # `EnvWF`, `WScoped`, `Rules.Infer` and the kernel's `targetAbs`/
    # `targetWhnfPis` in PUBLIC statements; each MEASURED by demoting it
    # alone (`Unknown identifier EnvWF`/`Rules.Grade`/`WScoped`/...).
    ('ConLeche.Verify.Inductives.RecCheckScope', 'ConLeche.Verify.EnvWF'),
    ('ConLeche.Verify.Inductives.RecCheckScope', 'ConLeche.Rules.Rel'),
    ('ConLeche.Verify.Inductives.RecCheckScope', 'ConLeche.Verify.Shift'),
    ('ConLeche.Verify.Inductives.RecCheckScope', 'ConLeche.Kernel.Inductives.RecCheck'),
    # `TargetIhSlot`'s `variable [SetTheory V]` binder resolves through
    # `TargetRecRead` (`Unknown identifier SetTheory`, `:47`), measured.
    ('ConLeche.Model.Inductives.TargetIhSlot', 'ConLeche.Model.Inductives.TargetRecRead'),
    # task #480: re-exports the model calls demotable, each MEASURED by building
    # with it demoted (public statements name what it carries).
    ('ConLeche.Model.Inductives.ViewedStep', 'ConLeche.Model.Inductives.FormerSwap'),
    ('ConLeche.Verify.Cached.AgreeFloor', 'ConLeche.Cached.Decls'),
    ('ConLeche.Verify.EnvExt.Reads', 'ConLeche.Verify.EnvWF'),
    ('ConLeche.Verify.Inductives.TargetAuxFire', 'ConLeche.Verify.Inductives.GenRecRun'),
    ('ConLeche.Verify.Rules.RedBridge', 'ConLeche.Verify.Rules.Defs'),
    ('ConLeche.Verify.Cached.GenRecC', 'ConLeche.Verify.Cached.NestPosC'),
    ('ConLeche.Verify.EnvExt.Reads', 'ConLeche.Verify.EnvPreds'),
    ('ConLeche.Verify.Rules.RedBridge', 'ConLeche.Verify.Knot'),
    ('ConLeche.Model.Inductives.StreamRecsSwap', 'ConLeche.Verify.Extend.RecsTy'),
    ('ConLeche.Model.Inductives.StreamRecsSwap', 'ConLeche.Model.Inductives.DeclBlock'),
    ('ConLeche.Model.Inductives.DeclBlockStep', 'ConLeche.Model.Inductives.DeclBlock'),
    ('ConLeche.Model.Inductives.ViewedStep', 'ConLeche.Verify.EnvExt'),
    ('ConLeche.Model.Inductives.ViewedStep', 'ConLeche.Model.Inductives.DeclBlockStep'),
    ('ConLeche.Model.Fold', 'ConLeche.Semantics.Bridge.Sound'),
    # lane RECLIB session 5: the same `variable [SetTheory V]` binder
    # class, MEASURED by demoting each alone (`Unknown identifier
    # SetTheory`, `TargetCallCore.lean:67`, `TargetCallKit.lean:41`).
    ('ConLeche.Model.Inductives.TargetCallCore', 'ConLeche.Model.Inductives.TargetIhData'),
    ('ConLeche.Model.Inductives.TargetCallKit', 'ConLeche.Model.Inductives.TargetRecRead'),
    # lane GENREC-PORT: the generator's syntax modules, each MEASURED by
    # demoting it alone.  `ClassGenScope`'s `@[expose] def ScB` names
    # `WScoped` (`Unknown identifier WScoped`, `ClassGenScope.lean:57`);
    # `ClassGenSyntax`'s statements name `closeTelescope` (`:166`) and
    # `Expr.ErasedEq` (`:46`); `ClassGenMinorSyn`'s `Expr.ErasedEq` (`:204`).
    ('ConLeche.Verify.Inductives.ClassGenScope', 'ConLeche.Verify.Shift'),
    ('ConLeche.Verify.Inductives.ClassGenSyntax', 'ConLeche.Kernel.Inductives.Positivity'),
    ('ConLeche.Verify.Inductives.ClassGenSyntax', 'ConLeche.Verify.Subst'),
    ('ConLeche.Verify.Inductives.ClassGenMinorSyn', 'ConLeche.Verify.Subst'),
    # lane HOLE2 (the positivity walk's cached simulation): three
    # re-exports the model calls demotable, each MEASURED by demoting it
    # alone.  `NestPosC`'s public simulation theorems are stated over
    # `sharedOpsC` (`CheckerC`; `Unknown identifier sharedOpsC`, `:401`),
    # `pureOps` (`CheckerBase`; `:402`) and `SimC`/`CSOK`/`CState`
    # (`SimC`; `:115`), which the model does not attribute.
    ('ConLeche.Verify.Cached.NestPosC', 'ConLeche.Cached.CheckerC'),
    ('ConLeche.Verify.Cached.NestPosC', 'ConLeche.Kernel.CheckerBase'),
    ('ConLeche.Verify.Cached.NestPosC', 'ConLeche.Verify.Cached.SimC'),
    # lane RECLIB session 5 (HOLE2's files, after HOLE2 closed): nine
    # more, each MEASURED by demoting it alone.  WHY the model calls them
    # demotable: at the tree as it stands it already reports `('pub', M)`
    # imprecision for all four modules (`BlockPosRun`, `NestPosC`,
    # `NestScope`, `PositivityInv`), and the token is per MODULE, so the
    # rebased baseline masks every further demotion there.  Measured
    # failures: `NestScope` without `Positivity` loses `NestCtx`
    # (`:121`), without `Shift` loses `WScoped` (`:27`); `NestPosC`
    # without `NestScope` loses `NestCtxOk` (`:47`); `PositivityInv`
    # without `BlockInstall` loses `BlockShape`/`Expr` (`:26`);
    # `BlockPosRun` without `BlockLfpTup` loses `LfpDatum.CtorPos`
    # (`:185`), without `BlockHoleRead` `Expr.ErasedEqL` (`:114`),
    # without `BlockStageCtors` `BlockNamesOk` (`:165`), without
    # `NestPosMono` `PiPosThen` (`:77`), without `PositivityInv`
    # `BlockShape.nestCtx` (`:172`).  (Its sixth, `Model.Rules.Inputs`,
    # WAS demotable and is demoted.)
    # lane CONTSEM session 4: `ContN2`'s `keyFrame_eq_substE` states
    # `substTau` (`Reading.SubstFvars`); MEASURED by demoting it alone
    # (`Unknown identifier substTau`, `ContN2.lean:295`).
    ('ConLeche.Model.Inductives.ContN2', 'ConLeche.Model.Reading.SubstFvars'),
    # lane NESTIND session 3: `RecCheckRun`'s public statements
    # (`TargetMajorRun fe …`, `TargetTyEntry`) name `FEnv`/`BlockShape`/
    # `ConstantVal`/`Expr`, all through `BlockTail`; MEASURED by demoting it
    # alone (`Unknown identifier FEnv`, `RecCheckRun.lean:66`).
    ('ConLeche.Verify.Inductives.NestScope', 'ConLeche.Kernel.Inductives.Positivity'),
    ('ConLeche.Verify.Inductives.NestScope', 'ConLeche.Verify.Shift'),
    ('ConLeche.Verify.Cached.NestPosC', 'ConLeche.Verify.Inductives.NestScope'),
    ('ConLeche.Verify.Inductives.PositivityInv', 'ConLeche.Kernel.Inductives.BlockInstall'),
    ('ConLeche.Model.Inductives.BlockPosRun', 'ConLeche.Model.Env.BlockLfpTup'),
    ('ConLeche.Model.Inductives.BlockPosRun', 'ConLeche.Model.Inductives.BlockHoleRead'),
    ('ConLeche.Model.Inductives.BlockPosRun', 'ConLeche.Model.Inductives.BlockStageCtors'),
    ('ConLeche.Model.Inductives.BlockPosRun', 'ConLeche.Model.Inductives.NestPosMono'),
    ('ConLeche.Model.Inductives.BlockPosRun', 'ConLeche.Verify.Inductives.PositivityInv'),
    # task #315 (lane INVERT, the recursor stage's run records): the
    # re-exports the model calls demotable once the positional peels
    # went, each MEASURED by demoting it alone.  `BlockRecRun`'s records
    # are stated over the kernel's stage functions (`Unknown identifier
    # CheckMode`, `:63`); `BlockRecTyShapeRun`'s public statements name `blockRecRdsAV`
    # (`:138`, through `BlockRecMem`), `FieldReadAt` (`:842`, through
    # `BlockRecRule`) and `BlockData` (`:92`, through `BlockRecTyping`);
    # `StructRows` -> `Capstone` is how `BlockRecData` reaches
    # `Rules.RulesInputs.ofSem` (`BlockRecData.lean:3540`, the
    # dot-notation blind class).
    ('ConLeche.Verify.Inductives.BlockRecRun',
     'ConLeche.Kernel.Inductives.BlockInstall'),
    # task #315 (lane RECLIB, the target check's run records): the same
    # class as `BlockRecRun`'s — the records are stated over the kernel's
    # stage functions (`Unknown identifier BlockShape`, `:65`), MEASURED
    # by demoting it alone.
    ('ConLeche.Verify.Inductives.RecCheckRun',
     'ConLeche.Kernel.Inductives.RecCheck'),
    ('ConLeche.Model.Inductives.BlockRecTyShapeRun',
     'ConLeche.Model.Inductives.BlockRecMem'),
    ('ConLeche.Model.Inductives.BlockRecTyShapeRun',
     'ConLeche.Model.Inductives.BlockRecRule'),
    ('ConLeche.Model.Inductives.BlockRecTyShapeRun',
     'ConLeche.Model.Inductives.BlockRecTyping'),
    ('ConLeche.Model.Inductives.StructFrameKit',
     'ConLeche.Model.Capstone'),
    # task #315 (lane GRAPH1, the graph producer): MEASURED by demoting
    # it alone — `BlockRecPreRun`'s own public `@[expose] def
    # BlockRecSplitAt` names `prefOf`/`idxOf`/`majOf` (`Unknown
    # identifier prefOf`, `BlockRecPreRun.lean:280`), which the model
    # does not attribute to an exposed body.
    ('ConLeche.Model.Inductives.BlockRecPreRun',
     'ConLeche.Semantics.Tower.BlockRecTower'),
    # task #315 (lane D-OLD, the old one-member route's dead code
    # deleted): three re-exports the model calls demotable, each MEASURED
    # by demoting it alone.  `StructStageTable.lean`'s `variable` binder
    # gets `[SetTheory V]` through `StructBodyFrames` (`Unknown identifier
    # SetTheory`, `:41`).  `DeclSum` -> `StructStageTable` and
    # `FixAssemblyKit` -> `FixCtorsLoop` are the chain by which the Block
    # route's files see `Model.DomsBelow.getD_below`, a name that
    # `Semantics.DomsBelow.getD_below` shadows once the chain breaks
    # (`BlockRuleGrading.lean:1419`, `BlockKitIhRun.lean:518`: an
    # application type mismatch, the dot-notation blind class).
    ('ConLeche.Model.Inductives.SumKit',
     'ConLeche.Model.Inductives.StructEntryKit'),
    # task #315 (lane RM55, regime IND's rows): `BlockIndRuleRun.lean`'s one
    # remaining `public import` is where its `variable` binder gets
    # `[SetTheory V]` and its public statements get `blockRuleCaAV`.
    # MEASURED: demoting it alone fails the build with `Unknown identifier
    # SetTheory` (`:62`).
    ('ConLeche.Model.Inductives.BlockIndRuleRun',
     'ConLeche.Model.Inductives.BlockRuleCaRun'),
    # task #315 (lane FLOOR, the shake-gate follow-up): `BlockDeclRun`'s
    # two `public import`s, each MEASURED by demoting it alone.  Without
    # `BlockRuleRun` the file's `variable` binder loses `[SetTheory V]`
    # and its public statements `BlockNamesOk`/`blockRecEqs`/`blockRecAcv`
    # (`Unknown identifier SetTheory`, `:48`); without `BlockRecTyShapeRun`
    # its public statements lose `BlockMembersRun` (`:118`).
    ('ConLeche.Model.Inductives.BlockDeclRun',
     'ConLeche.Model.Inductives.BlockRuleRun'),
    ('ConLeche.Model.Inductives.BlockDeclRun',
     'ConLeche.Model.Inductives.BlockRecTyShapeRun'),
    # task #315 (lane ETA1), task #515 round 3: `BlockConsFind.lean`'s
    # re-export is named by its PUBLIC statements (`BlockShape`,
    # `consBlockInds`, `consSumCtors`, …), yet the model reports it
    # demotable.  MEASURED: demoting it fails with `Unknown identifier
    # Name` (`:33`).
    ('ConLeche.Semantics.Inductives.BlockConsFind',
     'ConLeche.Kernel.Inductives.BlockInstall'),
    # task #315 (lane RM52, the level-parameter kit): `BlockRuleParams.lean`
    # re-exports `Model/Inductives/BlockRuleRun.lean` because its `variable`
    # binder gets `[SetTheory V]` through that line and its public statements
    # name `blockRuleIhsRunAV`/`BlockCtorDataI`/`FvarList` (the census sees
    # none of a variable binder's class).  MEASURED: demoting it alone fails
    # the build with `Unknown identifier SetTheory` (`:39`); making
    # `Reading.Levels` public instead leaves `Unknown identifier FvarList` and
    # `EnvModelM`, the compiler naming `BlockRecRule` back.
    ('ConLeche.Model.Inductives.BlockRuleParams',
     'ConLeche.Model.Inductives.BlockRuleRun'),
    # task #315 (M5, the per-pair rule obligation): `BlockRuleFit.lean`
    # re-exports `Model/Inductives/BlockRecPreRun.lean` because
    # `BlockRecSplitAt` is named by THREE of its public statements, and
    # because that line is where the file's `variable` binder gets
    # `[SetTheory V]` (a class in a variable binder stores no census row —
    # the `BlockStageRec`/`EnvModelM` case below).  MEASURED: demoting it
    # fails the build with `Unknown identifier SetTheory`, and adding
    # `public import ...BlockRecData` instead leaves three `Unknown
    # identifier BlockRecSplitAt` with the compiler naming the line back.
    ('ConLeche.Model.Inductives.BlockRuleFit',
     'ConLeche.Model.Inductives.BlockRecPreRun'),
    # task #315 (M5, the pre-run file, session 22): `BlockRecPreRun.lean`'s
    # four re-exports, each MEASURED by demoting it alone and watching the
    # build fail — the #290 blind class four times over, a plain import
    # being invisible to a PUBLIC statement.  They became demotion
    # candidates for the first time when the file grew §40.7/§40.8 (the
    # census row grew by 56 constants), which is the greedy fixpoint's
    # order-dependence again, one entry below the `BlockRuleFit` one.
    #   BlockRecTyping  — `BlockRecTyShape`, named by `blockIndRegime_run`
    #                     and its satellites (`Unknown identifier
    #                     BlockRecTyShape` at `:5300`);
    #   BlockRecSqI     — `tagIdx` (`:4386`);
    #   BlockRecWfI     — `WfRecKit`/`wfData`, the WF regime's kit
    #                     (`:398`, `:410`);
    #   BlockRecData    — `blockRecTyAV`, which nearly every public
    #                     statement of the file names (`:521`).
    ('ConLeche.Model.Inductives.BlockRecPreRun',
     'ConLeche.Model.Inductives.BlockRecTyping'),
    ('ConLeche.Model.Inductives.BlockRecPreRun',
     'ConLeche.Semantics.Tower.BlockRecSqI'),
    ('ConLeche.Model.Inductives.BlockRecPreRun',
     'ConLeche.Semantics.Tower.BlockRecWfI'),
    ('ConLeche.Model.Inductives.BlockRecPreRun',
     'ConLeche.Model.Inductives.BlockRecData'),
    # task #315 (M5, same session): the entry above is a NEW public edge,
    # and the plan's fixpoint is greedy and order-dependent, so it made
    # `FixAssemblyKit -> FixWitness` look demotable for the first time —
    # a second public path to `FixWitness`'s content now exists.  It is
    # not demotable: MEASURED, demoting it fails the build with
    # `Unknown identifier recAt_iff_rsOf`, which
    # `Model/Inductives/BlockRecPreRun.lean` names in a public statement
    # and reaches only through this re-export.
    ('ConLeche.Model.Inductives.FixKit',
     'ConLeche.Model.Inductives.FixWitness'),
    ('ConLeche.Model.Install',        'ConLeche.Verify.Denote.ConstsBound'),
    ('ConLeche.Model.Install',        'ConLeche.Verify.Extend.Sibs'),
    ('ConLeche.Semantics.IndRecsCore','ConLeche.Verify.Denote.EnvExt'),
    ('ConLeche.Semantics.IndRecsCore','ConLeche.Verify.Denote.Levels'),
    # task #315: `BlockTablesStage EXTENDS BlockCtorsStage`, and a
    # structure's PARENT is reached by the generated `toBlockCtorsStage`
    # projection, which no census row attributes to the parent's module;
    # demoting it makes the `extends` clause say `sorryAx is not a
    # structure`.
    ('ConLeche.Model.Inductives.BlockStageTables',
     'ConLeche.Model.Inductives.BlockStageCtors'),
    # task #315 (M5, the recursor stage's Model half): three re-exports of
    # `Model/Inductives/BlockStageRec.lean` that the model drops and the
    # compiler asks back, MEASURED one at a time — `EnvModelM` carries the
    # `[SetTheory V]` the file's `variable` binder needs (a class in a
    # variable binder stores no census row), `Denote.ConstsBound` carries
    # `ConstsBound` (task #362: it came through `Reading.ConsCross`, then
    # deleted), and `IndBlockFacts` carries `SwapShList` / `SwapNResS`.
    # Demoting any one of them fails the build with an `Unknown identifier`
    # at the corresponding name.
    ('ConLeche.Model.Inductives.BlockStageRec',
     'ConLeche.Model.Env.EnvModelM'),
    ('ConLeche.Model.Inductives.BlockStageRec',
     'ConLeche.Verify.Denote.ConstsBound'),
    ('ConLeche.Model.Inductives.BlockStageRec',
     'ConLeche.Semantics.IndBlockFacts'),
    # task #315 (M5, O-1's file): `Model/Inductives/BlockRecRule.lean`
    # re-exports `Model/Inductives/FixRecRead.lean` for `EnvModel`,
    # `FieldReadAt`, `ihTeleAtR`, `ihIdxAtM` and `teleVarsAV`, all of which
    # `denoteMeta_blockIhSpinePis` states.  MEASURED (again at D-NEW):
    # demoting the line alone fails the build with `Unknown identifier
    # ConstsBound`.
    ('ConLeche.Model.Inductives.BlockRecRule',
     'ConLeche.Model.Inductives.FixRecRead'),
    # task #315 (M5, O-1's file, session 5): the same file re-exports
    # `Semantics/Tower/BlockRecTower.lean` for `prefVarsAV`, which the
    # STATEMENT of `prefVars_shift` names.  The census attributes the
    # definition to the module that DEFINES it, but the edge is reached
    # here through the generic reading battery's re-export chain, so the
    # model's candidate demotion is wrong.  MEASURED: demoting the line
    # fails the build with `Unknown identifier prefVarsAV`.
    ('ConLeche.Model.Inductives.BlockRecRule',
     'ConLeche.Semantics.Tower.BlockRecTower'),
    # task #315 (M5, the leaf's membership): `Model/Inductives/BlockRecMem.lean`
    # re-exports `Model/Env/EnvModelM.lean` for the kernel types its public
    # statements name through the file's `variable` binder (`CheckMode`,
    # `Env`, `ConstantVal`, `BlockShape`, `RecShape`) and
    # `Semantics/Tower/BlockRecTower.lean` for `blockRecAV`/`BlockRecPre`, which
    # appear only in HYPOTHESIS binders of `hmem_of_pre`/`hrd_of_pre` and are
    # attributed to no census row.  MEASURED one at a time: demoting either
    # line fails the build with `Unknown identifier` at exactly those names.
    ('ConLeche.Model.Inductives.BlockRecMem',
     'ConLeche.Model.Env.EnvModelM'),
    ('ConLeche.Model.Inductives.BlockRecMem',
     'ConLeche.Semantics.Tower.BlockRecTower'),
    # task #253: `PushChain` is an exposed `def … : Prop` whose BODY names
    # `NodupNames` (EnvBound); the model reads statements, not exposed
    # bodies, and the compiler wants the re-export.
    ('ConLeche.Verify.Cached.PushChain','ConLeche.Verify.EnvBound'),
    # task #641: `CompareJson`'s exposed definitions name `Cached.sideRecords_idem`
    # by a namespace-relative identifier the census does not attribute; the model
    # calls the edge demotable, and demoting it fails the build with
    # `Unknown identifier Cached.sideRecords_idem` (measured).
    ('ConLeche.Driver.CompareJson','ConLeche.Verify.Cached.Justify'),
    # task #305 closing: `FixRecRead`'s public signatures resolve
    # `SetTheory`, `ITerm`, `denoteMeta`, `EnvModel` and `openFvars`
    # only through `FixRecReadDefs`'s re-export; the model calls the edge
    # demotable once the file's two new plain imports (`Verify/Denote/Inst`,
    # `Verify/Denote/ErasedEq`, needed after `Model/Steps/*`'s re-exports went)
    # cover the constants, but a plain import is invisible to a public
    # statement (the #290 class) — the build says so for every substitute
    # tried.
    ('ConLeche.Model.Inductives.FixRecRead','ConLeche.Model.Inductives.FixKit'),
    # task #315 M3: `FixTeleBound`'s public statement resolves `SetTheory`
    # (the `open SetTheory` of its namespace block) only through
    # `FixChains`'s re-export; the model calls the edge demotable once the
    # file's other imports cover the constants, but a bare `open` needs the
    # NAMESPACE to exist in the public view — the build says
    # `unknown identifier SetTheory` (#223 §6's first blind class).
    ('ConLeche.Model.Inductives.FixKit','ConLeche.Model.Inductives.FixChains'),
    # task #315 M3: `BlockStageFormer`'s public statements resolve
    # `SetTheory` (its namespace block's bare `open`), `ITerm`,
    # `WellDenoted` and `Sat` only through `BlockLeafOk`'s re-export; the
    # model calls the edge demotable once the file's two plain imports
    # (`FixStageFormer`, `Verify/Inductives/BlockWF`, both PROOF-only)
    # cover the constants, but a plain import is invisible to a public
    # statement.  Demoting it makes the build say `unknown identifier
    # SetTheory` at the `open`, and adding the `public import
    # ConLeche.SetTheory.Core` lean's own note suggests only moves the
    # failure on to `ITerm`/`WellDenoted`/`Sat` — both blind classes
    # (#223 §6's first and the #290 one) in one line.
    ('ConLeche.Model.Inductives.BlockStageFormer','ConLeche.Model.Inductives.BlockLeafOk'),
    # task #315 (lane RECLIB session 6, the import gate after the old
    # recursor-stage proofs went): `FixRecRead.lean`'s public statement
    # `denoteMeta_shiftFromN` names `Expr.shiftFromN`, reached only
    # through the `Verify/Inductives/FixRec` re-export.  MEASURED:
    # demoting it alone fails the build with `Unknown constant
    # ConLeche.Expr.shiftFromN` (`:53`).
    ('ConLeche.Model.Inductives.FixRecRead','ConLeche.Verify.Inductives.DirectGen'),
    # lane HOLE2 session 5 (the gate after the slot machinery went): five
    # more, each MEASURED by demoting it alone.  Downstream reaches
    # through three of them (`consList_eq_chainFrame`,
    # `BlockDeclRun.lean:617`; `frameIdx_eq_reverse_map`,
    # `BlockStageCtors.lean:347`; `mkPisAV_below_of`,
    # `BlockRecData.lean:356`); `DeclaredShapes` states `NoBVar` (it held
    # `LfpHoleWitness`'s slot definitions after lane FLATACC deleted that file)
    # and `FixTeleBound`'s `variable [SetTheory V]` binder resolves
    # through `FixNoBVar` (`:36`).
    ('ConLeche.Model.Inductives.BlockRecGraph','ConLeche.Model.Inductives.BlockRecPreHpre'),
    ('ConLeche.Model.Inductives.FixKit','ConLeche.Semantics.Tower.FixTower'),
    ('ConLeche.Model.Inductives.DeclaredShapes','ConLeche.Semantics.NoBVar'),
    ('ConLeche.Model.Inductives.FixKit','ConLeche.Model.Inductives.FixNoBVar'),
    # lane HOLE2 stage E2 (the gate after the proof refactor): ten more,
    # each MEASURED by demoting it alone.  The file's own public statements
    # name the re-export: `NoBVar` (`HoleSubst.lean:403`), `Expr.nestOcc`
    # (`NestPosOut.lean:45`), `Expr.ErasedEq` (`:45`), `EnvWF` (`:254`),
    # `paramBvarsAt`/`BlockCtorDataI` (`DeclaredShapes.lean:784`), `holeP`
    # (`:348`), `HoleIn` (`:419`), the `ITerm`/`denoteMeta` of
    # `BlockHoleRead.lean:350`; downstream reaches through the other two
    # (`mkAppN_wellDenoted_of_pt`, `BlockRecData.lean:3549`; a `rw` over
    # `nestHoles` stops matching at `BlockHoleGrade.lean:322`).
    ('ConLeche.Model.Inductives.HoleSubst','ConLeche.Semantics.NoBVar'),
    ('ConLeche.Verify.Inductives.NestPosOut','ConLeche.Kernel.Inductives.Positivity'),
    ('ConLeche.Verify.Inductives.NestPosOut','ConLeche.Verify.Subst'),
    ('ConLeche.Verify.Inductives.NestPosOut','ConLeche.Verify.EnvWF'),
    ('ConLeche.Model.Inductives.DeclaredShapes','ConLeche.Model.Inductives.BlockData'),
    ('ConLeche.Model.Inductives.DeclaredShapes','ConLeche.Model.Inductives.NestPosMono'),
    ('ConLeche.Model.Inductives.DeclaredShapes','ConLeche.Verify.Inductives.NestPosOut'),
    # task #342 R3: `Reading/DenoteMeta` is gone (`denoteMeta` folded into
    # `denote`); the re-export moved to `TowerKit`.  MEASURED by demoting it
    # alone: unknown identifier `Term`, `BlockHoleRead.lean:396`.
    ('ConLeche.Model.Inductives.BlockHoleRead','ConLeche.Semantics.Tower.TowerKit'),
    # lane ALPHA1: after the positivity files' imports narrowed, the model
    # calls six more edges demotable; each MEASURED by demoting it alone,
    # all coverage failures one tier down: `IndFieldGrade` without
    # `IndParamGrade`'s `IndDomGrade` loses `instPisAt_length` (`:117`),
    # without its `IndRuns` `defEqListOk_getD` (`:272`); `IndZipper`
    # without `IndPlainParam`'s `IndFieldGrade` loses `fieldGradeFire`
    # (`:289`), without its `IndPrefixGrade` `prefixGradeFire` (`:258`);
    # `BlockHoleRead` without `FixRec` loses `Expr.ErasedEq` (`:70`);
    # `StructBodyFrames` without `StructRecSpine`'s `IndProjKit` loses
    # `wellDenoted_instSeq` (`:295`).
    ('ConLeche.Model.IndParamGrade', 'ConLeche.Model.IndDomGrade'),
    ('ConLeche.Model.IndParamGrade', 'ConLeche.Model.IndRuns'),
    ('ConLeche.Model.IndPlainParam', 'ConLeche.Model.IndFieldGrade'),
    ('ConLeche.Model.IndPlainParam', 'ConLeche.Model.IndPrefixGrade'),
    ('ConLeche.Model.Inductives.BlockHoleRead', 'ConLeche.Verify.Inductives.DirectGen'),
    ('ConLeche.Model.Inductives.StructRecKit', 'ConLeche.Model.IndProjKit'),
    # lane RECREST s2: `tgtRecPinsOk`'s public statement names both
    # `blockRecAcv` (BlockRecAssembly) and `RecRulePinsOk` (BlockRecLaw);
    # MEASURED by demoting each alone (unknown identifier,
    # `NestedRecPins.lean:182` and `:185`).
    ('ConLeche.Model.Inductives.NestedRecPins', 'ConLeche.Model.Inductives.BlockRecAssembly'),
    ('ConLeche.Model.Inductives.NestedRecPins', 'ConLeche.Model.Inductives.BlockRecLaw'),
    # lane GENREC-CLS (integration, the generated stage in the build):
    # the model calls these demotable; MEASURED as a FILE-LEVEL batch —
    # demoting each file's listed edges together fails the build
    # (`Unknown identifier`: `SetTheory` in `GenCallKit`, `ClassSlot`/
    # `NestCtx` in `GenNodeList`, `ConLeche.tgtMajorsOf`/`BlockNamesOk` in
    # `GenRecClasses`, `erasedEq_mkAppN_inv` in `GenClsSem` through
    # `GenRecPreRun`, `readOpenedDoms_getElem` in `GenClsRows` through
    # `GenRecRules`, `WellDenoted_mkAppN_args` in `FixKit` through
    # `IndPointKit`, `instPisWith_eq_instPisAt`/`targetK53_true` one tier
    # below `TargetIhSlot`/`TargetRuleData`, and the `GenDepth`/
    # `GenK53Rename` statements); not yet measured one
    # edge at a time.
    ('ConLeche.Model.IndPointKit', 'ConLeche.Model.IndDomGrade'),
    ('ConLeche.Model.Inductives.GenCallData', 'ConLeche.Model.Inductives.GenNodeList'),
    ('ConLeche.Model.Inductives.GenCallKit', 'ConLeche.Model.Inductives.GenRecAssembly'),
    ('ConLeche.Model.Inductives.GenCallKit', 'ConLeche.Model.Inductives.TargetNodeRead'),
    ('ConLeche.Model.Inductives.GenNodeList', 'ConLeche.Model.Inductives.GenRecAssembly'),
    ('ConLeche.Model.Inductives.GenNodeList', 'ConLeche.Model.Inductives.GenRecStage'),
    ('ConLeche.Model.Inductives.GenNodeList', 'ConLeche.Model.Inductives.PosDerivNodes'),
    ('ConLeche.Model.Inductives.GenNodeList', 'ConLeche.Model.Inductives.TargetNodeCover'),
    ('ConLeche.Model.Inductives.GenNodeList', 'ConLeche.Model.Inductives.TargetNodeList'),
    ('ConLeche.Model.Inductives.GenNodeList', 'ConLeche.Model.Inductives.TargetNodeSem'),
    ('ConLeche.Model.Inductives.GenRecClasses', 'ConLeche.Model.Inductives.BlockDeclRun'),
    ('ConLeche.Model.Inductives.GenRecClasses', 'ConLeche.Model.Inductives.NestedRecRest'),
    ('ConLeche.Model.Inductives.GenRecPreRun', 'ConLeche.Model.Inductives.ClassGenRead'),
    ('ConLeche.Model.Inductives.GenRecPreRun', 'ConLeche.Model.Inductives.GenRecStage'),
    ('ConLeche.Model.Inductives.GenRecRules', 'ConLeche.Model.Inductives.GenRecAssembly'),
    ('ConLeche.Model.Inductives.GenRecRules', 'ConLeche.Model.Inductives.GenRuleFree'),
    ('ConLeche.Model.Inductives.GenRecRules', 'ConLeche.Model.Inductives.GenRuleSyn'),
    ('ConLeche.Model.Inductives.PosDerivTie', 'ConLeche.Verify.Inductives.PosDerivInv'),
    ('ConLeche.Model.Inductives.TargetIhSlot', 'ConLeche.Verify.Inductives.RecCheckRun'),
    ('ConLeche.Model.Inductives.TargetOutSat', 'ConLeche.Model.Inductives.BlockRecData'),
    ('ConLeche.Model.Inductives.TargetOutSat', 'ConLeche.Model.Inductives.TargetClass'),
    ('ConLeche.Model.Inductives.TargetOutSat', 'ConLeche.Model.Inductives.TargetRuleData'),
    ('ConLeche.Model.Inductives.TargetRuleData', 'ConLeche.Verify.Inductives.RecCheckRun'),
    ('ConLeche.Verify.Inductives.GenDepth', 'ConLeche.Kernel.Inductives.GenRec'),
    ('ConLeche.Verify.Inductives.GenDepth', 'ConLeche.Verify.Inductives.ClassGenMinorSyn'),
    ('ConLeche.Verify.Inductives.GenDepth', 'ConLeche.Verify.Inductives.ClassGenScope'),
    ('ConLeche.Verify.Inductives.GenDepth', 'ConLeche.Verify.Shift'),
    ('ConLeche.Verify.Inductives.GenK53Rename', 'ConLeche.Kernel.Inductives.GenRec'),
    ('ConLeche.Verify.Inductives.GenK53Rename', 'ConLeche.Verify.Inductives.ClassGenMinorSyn'),
    ('ConLeche.Verify.Inductives.GenK53Rename', 'ConLeche.Verify.Inductives.NestCallSyn'),
    ('ConLeche.Verify.Inductives.GenK53Rename', 'ConLeche.Verify.Inductives.RecCheckRun'),
    # lane HOLEAPP (the Model tier at whole-application holes): seven
    # re-exports the model calls demotable, each MEASURED by demoting it
    # alone.  `ReplaceApps`' public statements reach `Expr.appHole?`/
    # `phApp?`/`replaceApps` by dot-notation through `Positivity`
    # (`ReplaceApps.lean:30`); `CanonCrest`'s name `canonParams`/`CanonOf`
    # (`:230`, through `EnvModelM`) and `ConstsBound` (`:34`, through
    # `Denote.ConstsBound` — `Reading.ConsCross` until task #362); `HoleBack`'s name `Expr`/`Name`/`Level` (`:24`,
    # through `SubstFvars`); `BlockHoleGrade`'s reach `Expr.occDeep` by
    # dot-notation (`:302`); and two re-exports downstream proofs use:
    # `BlockHoleRead`'s `ReplaceApps` (unknown `wscoped_instPisWith`,
    # `BlockCtorReads.lean:57`), `PosDerivInv`'s `HoleImg` (unknown
    # `nestHoleImg_lt_nP`, `NestNfScope.lean:230`).
    ('ConLeche.Verify.Inductives.ReplaceApps', 'ConLeche.Kernel.Inductives.Positivity'),
    ('ConLeche.Model.Env.CanonCrest', 'ConLeche.Model.Env.EnvModelM'),
    ('ConLeche.Model.Env.CanonCrest', 'ConLeche.Verify.Denote.ConstsBound'),
    ('ConLeche.Verify.Inductives.HoleBack', 'ConLeche.Verify.SubstFvars'),
    ('ConLeche.Model.Inductives.BlockHoleGrade', 'ConLeche.Verify.Inductives.NfMemberFree'),
    ('ConLeche.Model.Inductives.BlockHoleRead', 'ConLeche.Verify.Inductives.ReplaceApps'),
    ('ConLeche.Verify.Inductives.PosDerivInv', 'ConLeche.Verify.Inductives.HoleImg'),
    # task #342 (s4-shake): `Motive`'s own public statements name
    # `DenoteMetaSpine` directly; MEASURED by demoting it alone (unknown
    # identifier `DenoteMetaSpine`, `Motive.lean:240`, `:261`, `:281`,
    # `:282`, `:296`, `:297`).
    ('ConLeche.Model.Rules.Motive', 'ConLeche.Verify.Denote.Lemmas'),
    # task #342 (s4-shake): `CertsSound`'s and `ProofFastSound`'s own public
    # statements name `SetTheory` directly, reached only through `Inputs`'
    # public re-export of `SetTheory.Core`; MEASURED by demoting it alone
    # (unknown identifier `SetTheory`, `CertsSound.lean:30`,
    # `ProofFastSound.lean:52`).
    ('ConLeche.Model.Rules.CertsSound', 'ConLeche.Model.Rules.Inputs'),
    ('ConLeche.Model.Rules.ProofFastSound', 'ConLeche.Model.Rules.Inputs'),
    # task #342 (s4-shake): `ProofFastSound`'s own proof uses `Expr.proofDepth`
    # directly in a public declaration, reached only through
    # `PropReadInst`'s public re-export; MEASURED by demoting it alone
    # (unknown field `proofDepth`, `ProofFastSound.lean:614`).
    ('ConLeche.Model.Rules.ProofFastSound', 'ConLeche.Verify.PropReadInst'),
    # task #342 (s4-shake): `TargetCallLand`'s own public statements name
    # `substE` by dot-notation through `Reading.SubstFvars` (`:160`), and
    # `holeFam`/`IdxOk`/`tupW`/`idxSet`/`LfpDatum`/`EnvModelM`/`Sat`/
    # `frameIdx`/`AgreeOff` through `NestPosMono`'s own re-export chain
    # (`:48`, `:90`, `:91`, `:109`, `:113`, `:126`-`:131`, `:159`); each
    # MEASURED by demoting it alone.
    ('ConLeche.Model.Inductives.TargetCallLand', 'ConLeche.Model.Reading.SubstFvars'),
    ('ConLeche.Model.Inductives.TargetCallLand', 'ConLeche.Model.Inductives.NestPosMono'),
    # task #342 (s4-shake): `GenRecExtra`'s own public statements name
    # `SetTheory` directly, reached only through `GenClsData`'s public
    # re-export of `SetTheory.Core`; MEASURED by demoting it alone
    # (unknown identifier `SetTheory`, `GenRecExtra.lean:80`).
    ('ConLeche.Model.Inductives.GenRecExtra', 'ConLeche.Model.Inductives.GenClsData'),
    # task #342 (s4-shake): `GenClassNodes`'s own public statements name
    # `SetTheory` directly through `GenRecAssembly`'s re-export (`:37`), and
    # `TgtNodePres`/`TgtNodeHex` through `TargetNodePres`'s own re-export
    # (`:78`, `:81`); each MEASURED by demoting it alone.
    ('ConLeche.Model.Inductives.GenClassNodes', 'ConLeche.Model.Inductives.GenRecAssembly'),
    ('ConLeche.Model.Inductives.GenClassNodes', 'ConLeche.Model.Inductives.TargetNodePres'),
    # task #342 (s5c): `NestedRead` (a `def … : Prop`) and `ClassOutParams`
    # are named in these files' own public statements (`TargetAuxFire.lean:237`,
    # `TargetRecC.lean:433`, `GenRecC.lean:190`), which the census does not
    # attribute to the importing module; each MEASURED by demoting it alone
    # (unknown identifier).
    ('ConLeche.Verify.Inductives.TargetAuxFire', 'ConLeche.Verify.Inductives.NestedRead'),
    # task #356 (consolidation): `TargetAuxFire`'s own public statements name
    # `tgtFireOf`/`tgtMajorsOf` (`RecStage`, `TargetAuxFire.lean:733`); the model
    # reads the edge as demotable since `Verify/Cached`'s recursive triples are
    # proved by induction (no exported `._f` auxiliaries).  MEASURED by
    # demoting it alone (unknown identifier `tgtFireOf`).
    ('ConLeche.Verify.Inductives.TargetAuxFire', 'ConLeche.Verify.Inductives.RecStage'),
    ('ConLeche.Verify.Cached.TargetRecC', 'ConLeche.Verify.Inductives.NestedRead'),
    ('ConLeche.Verify.Cached.GenRecC', 'ConLeche.Verify.Inductives.TargetAuxFire'),
    # task #610: `GenRecFit1`'s public statements name `GenClsRd` (`GenClsSem`) and
    # `GenFit1`/`blockRecCtorTy` (re-exported by `GenRecFitBase`).  MEASURED by
    # demoting each alone (unknown identifier `GenClsRd`, `GenRecFit1.lean:298`;
    # `blockRecCtorTy`, `:330`).
    ('ConLeche.Model.Inductives.GenRecFit1', 'ConLeche.Model.Inductives.GenClsSem'),
    ('ConLeche.Model.Inductives.GenRecFit1', 'ConLeche.Model.Inductives.GenRecFitBase'),
    # task #646 (the root walk's syntax moved to `Verify`: `BlockAccSyn`, `CrestRes`, `WalkTele`;
    # `RootRun`/`rootRunS_of` into `BlockAccSyn`): the model then read these edges as demotable.
    # MEASURED by demoting them (unknown identifier, per edge): `Rules.Red`, `NestCtx`
    # (`WalkTele.lean`); `piBody`, `Env` (`CrestRes.lean`); `Model.rootCtx`, `WalkTele`
    # (`BlockSpec.lean`); `NodupNames` (`StreamConsts.lean`); `CloseOk` (`GenRecTyping`);
    # `genSlotOf` (`GenFrame`); `SetTheory` (`GenRecPins`); `genRun_motive`, `genTypeRows`
    # (`GenRecFit`, two imports down); `checkSound` (`GenWidthRun`, from `GenFitWire`);
    # `Rules.Frame.app`, `evalTele_closeTelescope_prefix` (`GenExtraRun`, from `GenRuleWdRun`);
    # `GenLvAt` (`GenRuleRowsRun`); `GenRecRun.ctor_decl` (`GenDeclRun`, from `GenRunRowsMF`).
    ('ConLeche.Verify.Inductives.WalkTele', 'ConLeche.Rules.Rel'),
    ('ConLeche.Verify.Inductives.WalkTele', 'ConLeche.Verify.Inductives.PosDeriv'),
    ('ConLeche.Verify.Inductives.CrestRes', 'ConLeche.Semantics.EvalTele'),
    ('ConLeche.Verify.Inductives.CrestRes', 'ConLeche.Verify.Inductives.BlockAccSyn'),
    ('ConLeche.Verify.Inductives.BlockSpec', 'ConLeche.Verify.Inductives.BlockAccSyn'),
    ('ConLeche.Verify.Inductives.BlockSpec', 'ConLeche.Verify.Inductives.WalkTele'),
    ('ConLeche.Model.StreamConsts', 'ConLeche.Verify.Cached.BridgeC'),
    ('ConLeche.Model.Inductives.GenRecTyping', 'ConLeche.Model.Inductives.GenRecFinal'),
    ('ConLeche.Model.Inductives.GenFrame', 'ConLeche.Model.Inductives.GenClsRhs'),
    ('ConLeche.Model.Inductives.GenRecPins', 'ConLeche.Model.Inductives.GenRecRules'),
    ('ConLeche.Model.Inductives.GenRecRules', 'ConLeche.Model.Inductives.GenRecPreRun'),
    ('ConLeche.Model.Inductives.GenRecRules', 'ConLeche.Model.Inductives.GenTypeRows'),
    ('ConLeche.Model.Inductives.GenFitWire', 'ConLeche.Model.Inductives.GenExtraRun'),
    ('ConLeche.Model.Inductives.GenRuleWdRun', 'ConLeche.Model.Capstone'),
    ('ConLeche.Model.Inductives.GenRuleWdRun', 'ConLeche.Model.Inductives.GenRuleCallRun'),
    ('ConLeche.Model.Inductives.GenRuleRowsRun', 'ConLeche.Model.Inductives.GenLevelRow'),
    ('ConLeche.Model.Inductives.GenRunRowsMF', 'ConLeche.Verify.Inductives.GenRunFacts'),
    # task #646 (the recursive fields' tie, `WalkRecTie`): MEASURED by demoting each alone:
    # unknown identifier `WalkRecShape`, `PosD`, `ClassField`, `classFieldsOf`
    # (`WalkRecTie.lean:110`, `:166`, `:174`); `extendF` (`WalkKinds.lean:224`, `walk_readBack`);
    # `Expr.piArity`, by dot notation (`WalkRecTie.lean:34`); `WalkRecShape` (`BlockSpec.lean:363`,
    # `SpecWF.walked`).
    ('ConLeche.Verify.Inductives.WalkRecTie', 'ConLeche.Verify.Inductives.GenWalkSyn'),
    ('ConLeche.Verify.Inductives.BlockSpec', 'ConLeche.Verify.Inductives.GenWalkFacts'),
    ('ConLeche.Verify.Inductives.WalkRecTie', 'ConLeche.Verify.Inductives.GenWalkFacts'),
    ('ConLeche.Verify.Inductives.WalkRecTie', 'ConLeche.Kernel.Inductives.GenRec'),
    ('ConLeche.Verify.Inductives.WalkKinds', 'ConLeche.Verify.Inductives.NestCallSyn'),
}

# `whitepaper/` (task #324) is its own lake library — the paper's Lean
# fragment, which imports nothing from `ConLeche.*` — outside the census
# roots of `tests/shake.sh` and outside this plan.  `lakefile.lean` is the
# package's build script, not a module, and so are the pinners'
# (`pinners/*/lakefile.lean`).  So are a pinner's forked sources
# (`pinners/*/`, task #578): built only by that pinner, on its own
# toolchain.
files=[f for f in subprocess.check_output(['git','ls-files','*.lean']).decode().split()
       if not f.startswith(('tests/e2e/src/','tests/trust-surface/','bridge/','scripts/',
                            'whitepaper/','pinners/')) and f != 'lakefile.lean']
mod=lambda f: f[:-5].replace('/','.')
fileof={mod(f):f for f in files}
UMBRELLA={'ConLeche.lean','ConLeche/Frontend/Olean.lean','ConLeche/SetModel.lean','ConLeche/Semantics.lean',
          'ConLeche/Model.lean','ConLeche/Verify/Cached.lean',
          'ConLeche/Kernel/Basis.lean','ConLeche/Complete.lean','ConLeche/Unique.lean'}
# frozen: the umbrellas exist to re-export, the classic roots have no `public`
# keyword, `tests/*` and the PinGen generator are outside the census roots.
CLASSIC={'tests/ProofDeps.lean','PinDump.lean','OleanCompare.lean'}
FROZEN_PREFIX=('tests/','ConLeche/PinGen/','ConLeche/Challenge.lean','ConLeche/PinGen.lean')
EXT=('Std','Lean','Init')

def imports(f):
    out=[]
    for i,l in enumerate(open(f).read().split('\n')):
        m=re.match(r'^(public\s+)?(meta\s+)?import\s+(all\s+)?([A-Za-z0-9_.]+)\s*$', l)
        if m and not m.group(3):
            out.append((i, bool(m.group(1)), bool(m.group(2)), m.group(4)))
    return out

mods=sorted(fileof)
idx={m:i for i,m in enumerate(mods)}
bit={m:1<<i for m,i in idx.items()}

# --- the graph: every non-meta, non-external import edge
D={m:[] for m in mods}
for m in mods:
    for _,_,ismeta,t in imports(fileof[m]):
        if ismeta or t.startswith(EXT): continue
        if t in idx: D[m].append(t)

# --- reach: every module whose constants this module mentions at all
declmod={}
deps=collections.defaultdict(set)
for line in open(DIR+'/census.tsv'):
    p=line.rstrip('\n').split('\t')
    if len(p)<3: continue
    declmod[p[0]]=p[1]
for line in open(DIR+'/census.tsv'):
    p=line.rstrip('\n').split('\t')
    if len(p)<4: continue
    for c in p[3].split():
        dm=declmod.get(c)
        if dm and dm in idx and dm!=p[1]: deps[p[1]].add(dm)
reach={m: 0 for m in mods}
for m,s in deps.items():
    if m in idx: reach[m]=sum(bit[x] for x in s if x in idx)

# --- opens: a bare `open N` needs N to EXIST in this module's view, which
# means some module in its cover must declare a constant under that prefix.
# (DESIGN #223 records this as the criterion `shake` misses.)
nsmods=collections.defaultdict(set)
for n,dm in declmod.items():
    parts=n.split('.')
    for k in range(1,len(parts)):
        nsmods['.'.join(parts[:k])].add(dm)
opens={}
for m in mods:
    src=open(fileof[m]).read()
    ns=set()
    for mm in re.finditer(r'^\s*open\s+([^\n]*)', src, re.M):
        seg=mm.group(1).split('--')[0]
        seg=re.sub(r'\(.*?\)','',seg)
        for tok in seg.replace(' in','').split():
            if re.fullmatch(r'[A-Za-z_][A-Za-z0-9_.]*', tok) and tok not in ('in','scoped'):
                ns.add(tok)
    opens[m]=[sum(bit[x] for x in nsmods.get(n,()) if x in idx) for n in sorted(ns)]
    opens[m]=[b for b in opens[m] if b]

# --- source identifiers: a lemma named in a TACTIC argument (`simp [f]`,
# `exact h`, …) need not appear in the resulting proof term, so the census
# does not see it.  Add every identifier the source mentions whose name has a
# unique declaring module.  This can only keep MORE imports public, never
# fewer — soundness over aggressiveness.
sufmods=collections.defaultdict(set)
for n,dm in declmod.items():
    if dm not in idx: continue
    parts=n.split('.')
    for k in range(len(parts)):
        sufmods['.'.join(parts[k:])].add(dm)
srcneed={}
for m in mods:
    src=open(fileof[m]).read()
    acc=0
    for tok in set(re.findall(r"[A-Za-z_][A-Za-z0-9_.'!?]*", src)):
        ms=sufmods.get(tok)
        if ms and len(ms)==1:
            d=next(iter(ms))
            if d!=m: acc |= bit[d]
    srcneed[m]=acc

need={m:0 for m in mods}
for line in open(DIR+'/pub.tsv'):
    if '\t' not in line: continue
    m,rest=line.rstrip('\n').split('\t',1)
    if m in idx: need[m]=sum(bit[x] for x in rest.split() if x in idx)

# --- topological order
order=[]; seen=set()
def visit(m, st=()):
    if m in seen or m in st: return
    for t in D[m]: visit(t, st+(m,))
    seen.add(m); order.append(m)
for m in mods: visit(m)

# A module can only depend on what it imports.  The census walks the FINAL
# environment and adds `@[csimp]`/`@[implemented_by]` edges, which an attribute
# in a LATER module can create — those are not import edges and show up as
# impossible backwards dependencies (`Kernel/ExprOps` "needing" `Verify/Level`).
# Restrict both sets to each module's real transitive import closure.
allcl={}
for m in order:
    acc=bit[m]
    for t in D[m]: acc |= allcl.get(t, bit.get(t,0))
    allcl[m]=acc
for m in mods:
    reach[m] = (reach[m] | srcneed[m]) & allcl[m]
    need[m]  &= allcl[m]

P={m:set(D[m]) for m in mods}                    # public imports; start: all

def closures():
    cl={}
    for m in order:
        acc=bit[m]
        for t in P[m]:
            acc |= cl.get(t, bit.get(t,0))
        cl[m]=acc
    return cl

_OKBASE=set()

def violations(cl):
    """Every constraint the configuration `P` breaks, as a set of tokens."""
    out=set()
    for m in mods:
        cov=bit[m]
        pubcov=0
        for t in D[m]:
            cov |= cl[t]
            if t in P[m]: pubcov |= cl[t]
        if reach[m] & ~cov: out.add(('cover', m))
        if need[m] & ~pubcov: out.add(('pub', m))
        for j,b in enumerate(opens[m]):
            if not (b & cov): out.add(('open', m, j))
    return out

def ok(cl):
    return violations(cl) <= _OKBASE

# The STARTING tree is correct by construction — it is the tree that builds —
# so anything the model reports there is the MODEL's imprecision (an `open`
# picked out of a docstring line; a match auxiliary the census attributes to
# the module that first generated it).  Record those and require only that
# nothing gets worse — the model is a filter on candidate demotions, never a
# claim.
def _rebase(label):
    global _OKBASE
    _OKBASE=set()
    b=violations(closures())
    if b: print(f'model imprecision at {label} (ignored):', sorted(b))
    _OKBASE=b

_rebase('baseline')

frozen={m for m in mods
        if fileof[m] in UMBRELLA or fileof[m] in CLASSIC
        or fileof[m].startswith(FROZEN_PREFIX)}
# every module we are allowed to narrow MUST be covered by the census, or its
# dependency set is silently empty and the fixpoint will happily strip it bare
# (that is what an incomplete root list did on the first run: the whole
# `Frontend/*` cone had no rows and lost every re-export).
seen_mods={l.split('\t')[1] for l in open(DIR+'/census.tsv') if '\t' in l}
missing=[m for m in mods if m not in frozen and m not in seen_mods]
assert not missing, f'census does not cover: {missing[:6]} ({len(missing)} modules)'
tot=sum(len(D[m]) for m in mods)

if CHECK:
    # The tree as it stands: an edge is public iff its line says `public`.
    for m in mods:
        pubs=set()
        for _,ispub,ismeta,t in imports(fileof[m]):
            if ismeta or t.startswith(EXT) or t not in idx: continue
            if ispub: pubs.add(t)
        P[m]=pubs & set(D[m])
    _rebase('the tree as it stands')
    bad=[]
    for m in mods:
        if m in frozen: continue
        for t in sorted(P[m]):
            if (m,t) in FALLBACK: continue
            P[m].discard(t)
            if ok(closures()): bad.append((m,t))
            P[m].add(t)
    pub=sum(len(P[m]) for m in mods)
    if bad:
        print(f'DEMOTABLE `public import` ({len(bad)}) — `public import X` is for a '
              're-export something else\'s PUBLIC statement needs:')
        for m,t in bad: print(f'  {fileof[m]}: public import {t}')
        raise SystemExit(1)
    print(f'pub-imports: {pub} of {tot} in-tree edges public, none demotable '
          f'({len(FALLBACK)} dot-notation fallbacks)')
    raise SystemExit(0)

changed=True
while changed:
    changed=False
    for m in reversed(order):                    # importers first
        if m in frozen: continue
        for t in sorted(P[m]):
            P[m].discard(t)
            if ok(closures()):
                changed=True
            else:
                P[m].add(t)
pub=sum(len(P[m]) for m in mods)
print(f'{pub} of {tot} in-tree import edges must stay public  ->  {tot-pub} narrow')
json.dump({m:sorted(P[m]) for m in mods}, open(DIR+'/plan.json','w'))
