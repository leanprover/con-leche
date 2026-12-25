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
    # task #693: names of the files' own public statements, which the census attributes elsewhere.
    # MEASURED, each demoted alone: `Cone.lean:30` (unknown identifier `ConstantVal`);
    # `AxiomRuleC.lean:47` (unknown identifier `Declaration`); `PureRun.lean:633` (invalid field
    # `SolutionC.Of`), `:646` (unknown identifier `DeclStateOK`) and `:650` (unknown identifier
    # `checkRecord`).
    ('ConLeche.Verify.Cached.Cone', 'ConLeche.Cached.Justify'),
    ('ConLeche.Verify.Cached.AxiomRuleC', 'ConLeche.Cached.AxiomRule'),
    ('ConLeche.Verify.Cached.PureRun', 'ConLeche.Kernel.CheckDecls'),
    ('ConLeche.Verify.Cached.PureRun', 'ConLeche.Verify.Cached.Cone'),
    ('ConLeche.Verify.Cached.PureRun', 'ConLeche.Verify.Cached.SimC'),
    # task #683: names of the files' own public statements, which the census attributes elsewhere.
    # MEASURED, each demoted alone: `IsModelOlean.lean:41` (unknown identifier `SetTheory`);
    # `AxiomRule.lean:56` (invalid field `mentions`) and `:25` (unknown identifier
    # `Driver.NeedsInv`); `BlockNames.lean:25` (unknown identifier `ConstantInfo`);
    # `IsModelRecords.lean:91` (unknown identifier `RecReads`); `IsModelCompareOlean.lean:107`
    # (unknown identifier `Driver.runArgs`) and `:105` (unknown identifier `SetTheory`).
    ('ConLeche.Model.IsModelOlean', 'ConLeche.OleanInputAxioms'),
    ('ConLeche.Model.IsModelCompareOlean', 'ConLeche.Driver.Cli'),
    ('ConLeche.Model.IsModelCompareOlean', 'ConLeche.OleanInputAxioms'),
    ('ConLeche.Verify.AxiomRule', 'ConLeche.IsModelWithAxioms'),
    ('ConLeche.Verify.AxiomRule', 'ConLeche.Verify.Driver.Reach'),
    ('ConLeche.Verify.BlockNames', 'ConLeche.Kernel.CheckDecl'),
    ('ConLeche.Verify.IsModelRecords', 'ConLeche.Verify.Inductives.IotaRead'),
    # task #682: three edges the census attributes elsewhere since the loop proofs.  MEASURED, each
    # demoted alone: `BridgeCSDecl` (`:42`, unknown identifier `push_mkFEnv`); `BlockPushes`' own
    # statements (`:23`, unknown identifier `Expr`); `VisitPair` (`:118`, invalid field
    # `constructorSupport`).
    ('ConLeche.Verify.Cached.BridgeCS4', 'ConLeche.Verify.CheckerF'),
    ('ConLeche.Verify.Cached.BlockPushes', 'ConLeche.Verify.Cached.GenRecC'),
    ('ConLeche.Model.Inductives.SupportNested', 'ConLeche.Model.Inductives.SupportConstructors'),
    # task #679: `ExprShape.lean`'s public statements name `Expr.ErasedEq` (Subst) and `ScB`
    # (ClassGenScope).  MEASURED: demoting either fails with unknown constant
    # `ConLeche.Expr.ErasedEq` (`ExprShape.lean:109`) / unknown identifier `ScB` (`:203`).
    ('ConLeche.Verify.Inductives.ExprShape', 'ConLeche.Verify.Subst'),
    ('ConLeche.Verify.Inductives.ExprShape', 'ConLeche.Verify.Inductives.ClassGenScope'),
    # task #679: the file's `variable` binder takes `[SetTheory V]` through this line.
    # MEASURED: demoting it fails with unknown identifier `SetTheory` (`InductParams.lean:30`).
    ('ConLeche.Model.Inductives.InductParams', 'ConLeche.Model.Inductives.InductMatch'),
    # task #679: as for InductParams: the `variable` binder's `[SetTheory V]`.  MEASURED:
    # demoting it fails with unknown identifier `SetTheory` (`Install.lean:24`).
    ('ConLeche.Model.Inductives.Install', 'ConLeche.Model.Fold'),
    # task #679: a re-export consumed one import down.  MEASURED: demoting it fails in
    # SupportNested with unknown identifier `supportReading` (`SupportNested.lean:255`).
    ('ConLeche.Model.Inductives.SupportConstructors', 'ConLeche.Model.Inductives.SupportField'),
    # task #679: a re-export consumed two imports down (through Support, VisitPair).
    # MEASURED: demoting it builds SupportNested and its importers, but fails in VisitRoot
    # with unknown identifier `transferHole` (`VisitRoot.lean:272`).
    ('ConLeche.Model.Inductives.SupportNested', 'ConLeche.Model.Inductives.SupportJoint'),
    # task #679: `RecStage.lean`'s public statement names `consBlockRecsBare` (BlockInstall),
    # `consBlockRecsBareF` and `mkFEnv` (RecCheck's re-exports).  MEASURED, each demoted alone:
    # unknown identifier `consBlockRecsBare` (`RecStage.lean:14`); `consBlockRecsBareF`,
    # `mkFEnv` (`:14`).
    ('ConLeche.Verify.Inductives.RecStage', 'ConLeche.Kernel.Inductives.BlockInstall'),
    ('ConLeche.Verify.Inductives.RecStage', 'ConLeche.Kernel.Inductives.RecCheck'),
    # task #679: the file's public statements name `WScoped`.  MEASURED: demoting it fails
    # with unknown identifier `WScoped` (`ReplaceApps.lean:238`).
    ('ConLeche.Verify.Inductives.ReplaceApps', 'ConLeche.Verify.Subst'),
    # task #679: the file's public statements name `RecShape`, `ConstantVal`, `TargetMajor`.
    # MEASURED: demoting it fails with unknown identifier `RecShape` (`StreamRecsInv.lean:25`).
    ('ConLeche.Verify.Inductives.StreamRecsInv', 'ConLeche.Kernel.Inductives.StreamRecs'),
    # task #679: the file's statements reach `Expr.fvarsBelow` by dot-notation.  MEASURED:
    # demoting it fails with invalid field `fvarsBelow` (`TargetAuxFire.lean:131`).
    ('ConLeche.Verify.Inductives.TargetAuxFire', 'ConLeche.Verify.Shift'),
    # task #630: `BasisBlock.lean`'s statements name `blockSplitRecs` (`Kernel.Install`'s
    # re-export, `BasisBlock.lean:39`) and reach `BasisKind.installed` by dot-notation
    # (`EnvPreds`, `:29`); the census attributes them elsewhere since `Positivity` imports
    # `StructInstall`.  Each measured by demoting it alone (unknown identifier `blockSplitRecs`;
    # invalid field `installed`).
    ('ConLeche.Verify.BasisBlock', 'ConLeche.Kernel.Install'),
    ('ConLeche.Verify.BasisBlock', 'ConLeche.Verify.EnvPreds'),
    # lane #8 preservation: ConLeche.Model.Modular.Sees -> ConLeche.Model.Modular.IsModel:
    # Unknown identifier `EnvModel` (`:57`), `OffBase`, `EqReads` (re-exports consumed through it)
    ('ConLeche.Model.Modular.Sees', 'ConLeche.Model.Modular.IsModel'),
    # task #661: five re-exports of the line scanner's proofs the model calls demotable, each
    # MEASURED by demoting it alone: Proof.Line -> JsonParse (unknown constant
    # `ConLeche.Json.parseText`, `Line.lean:44`), Proof.Line -> Spec.Schema (unknown
    # `decodeLine`, `:44`); FalseLines -> Digits (unknown `IsDec`, `FalseLines.lean:94`),
    # -> JsonParseCorrect (unknown `PlainChar`, `:90`), -> Proof.Line (unknown `lineRecord`,
    # `:126`).
    ('ConLeche.Verify.Scan.Proof.Line', 'ConLeche.Verify.Scan.Proof.JsonParse'),
    ('ConLeche.Verify.Scan.Proof.Line', 'ConLeche.Verify.Scan.Spec.Schema'),
    ('ConLeche.Verify.Frontend.FalseLines', 'ConLeche.Verify.Frontend.Digits'),
    ('ConLeche.Verify.Frontend.FalseLines', 'ConLeche.Verify.Scan.Proof.JsonParseCorrect'),
    ('ConLeche.Verify.Frontend.FalseLines', 'ConLeche.Verify.Scan.Proof.Line'),
    # task #644: ConLeche.Verify.Inductives.ClassGenReadFacts's own statements: Unknown
    # identifier `Expr` (`:28`), `Expr.ErasedEq`, `Level` (re-exported by these two)
    ('ConLeche.Verify.Inductives.ClassGenReadFacts', 'ConLeche.Verify.Inductives.ClassGenScope'),
    ('ConLeche.Verify.Inductives.ClassGenReadFacts', 'ConLeche.Verify.Inductives.ClassGenSyntax'),
    # ConLeche.Model.Install -> ConLeche.Model.RecRulesCons: Unknown identifier `EnvExtS` (`:45`)
    ('ConLeche.Model.Install', 'ConLeche.Model.RecRulesCons'),
    # task #653: ConLeche.Rules.PiInv's own statements: Unknown identifier `Level` (`:28`), `Env`,
    # `Expr`, `DefEq` (`:67`)
    ('ConLeche.Rules.PiInv', 'ConLeche.Rules.Rel'),
    # ConLeche.Model.Rules.RedSound -> ConLeche.Model.Rules.Motive: Unknown identifier `SetTheory` (`:29`)
    ('ConLeche.Model.Rules.RedSound', 'ConLeche.Model.Rules.Motive'),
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
    # lane SIMP-AD: measured — demoting it breaks the file's own statements
    # (`Expr.eraseFVarTys`, `NestCallSyn.lean:35`; `targetPiDomsWith`, `:151`).
    ('ConLeche.Verify.Inductives.NestCallSyn', 'ConLeche.Kernel.Inductives.RecCheck'),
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
    # lane RPTIE: a re-export the model calls demotable, MEASURED by
    # demoting it alone.  `NestScope`'s public statements name `TargetMajor`
    # and `targetSeeds` (`mem_targetSeeds`, `targetSeeds_mem`; unknown
    # identifier `TargetMajor`, `NestScope.lean:517`) from `RecCheck`.
    ('ConLeche.Verify.Inductives.NestScope', 'ConLeche.Kernel.Inductives.RecCheck'),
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
    # task #480: re-exports the model calls demotable, each MEASURED by building
    # with it demoted (public statements name what it carries).
    ('ConLeche.Verify.Inductives.TargetAuxFire', 'ConLeche.Verify.Inductives.GenRecRun'),
    ('ConLeche.Verify.Rules.RedBridge', 'ConLeche.Verify.Rules.Defs'),
    ('ConLeche.Verify.Cached.GenRecC', 'ConLeche.Verify.Cached.NestPosC'),
    ('ConLeche.Verify.Rules.RedBridge', 'ConLeche.Verify.Knot'),
    ('ConLeche.Model.Fold', 'ConLeche.Semantics.Bridge.Sound'),
    # lane GENREC-PORT: the generator's syntax modules, each MEASURED by
    # demoting it alone.  `ClassGenScope`'s `@[expose] def ScB` names
    # `WScoped` (`Unknown identifier WScoped`, `ClassGenScope.lean:57`);
    # `ClassGenSyntax`'s statements name `closeTelescope` (`:166`) and
    # `Expr.ErasedEq` (`:46`).
    ('ConLeche.Verify.Inductives.ClassGenScope', 'ConLeche.Verify.Shift'),
    ('ConLeche.Verify.Inductives.ClassGenSyntax', 'ConLeche.Kernel.Inductives.Positivity'),
    ('ConLeche.Verify.Inductives.ClassGenSyntax', 'ConLeche.Verify.Subst'),
    # lane HOLE2 (the positivity walk's cached simulation): three
    # re-exports the model calls demotable, each MEASURED by demoting it
    # alone.  `NestPosC`'s public simulation theorems are stated over
    # `sharedOpsC` (`CheckerC`; `Unknown identifier sharedOpsC`, `:401`),
    # `pureOps` (`CheckerBase`; `:402`) and `SimC`/`CSOK`/`CState`
    # (`SimC`; `:115`), which the model does not attribute.
    ('ConLeche.Verify.Cached.NestPosC', 'ConLeche.Cached.CheckerC'),
    ('ConLeche.Verify.Cached.NestPosC', 'ConLeche.Kernel.CheckerBase'),
    ('ConLeche.Verify.Cached.NestPosC', 'ConLeche.Verify.Cached.SimC'),
    # lane NESTIND session 3: `RecCheckRun`'s public statements
    # (`TargetMajorRun fe …`, `TargetTyEntry`) name `FEnv`/`BlockShape`/
    # `ConstantVal`/`Expr`, all through `BlockTail`; MEASURED by demoting it
    # alone (`Unknown identifier FEnv`, `RecCheckRun.lean:66`).
    ('ConLeche.Verify.Inductives.NestScope', 'ConLeche.Kernel.Inductives.Positivity'),
    ('ConLeche.Verify.Inductives.NestScope', 'ConLeche.Verify.Shift'),
    ('ConLeche.Verify.Cached.NestPosC', 'ConLeche.Verify.Inductives.NestScope'),
    ('ConLeche.Verify.Inductives.PositivityInv', 'ConLeche.Kernel.Inductives.BlockInstall'),
    # task #315 (lane RECLIB, the target check's run records): the records
    # are stated over the kernel's stage functions (`Unknown identifier
    # BlockShape`, `:65`), MEASURED by demoting it alone.
    ('ConLeche.Verify.Inductives.RecCheckRun',
     'ConLeche.Kernel.Inductives.RecCheck'),
    # task #235: the header's first case, `RecCtorsStored.cons`
    # (`Verify/Extend/Sibs`) reached by dot-notation through `Model/Install`.
    ('ConLeche.Model.Install',        'ConLeche.Verify.Extend.Sibs'),
    # task #253: `PushChain` is an exposed `def … : Prop` whose BODY names
    # `NodupNames` (EnvBound); the model reads statements, not exposed
    # bodies, and the compiler wants the re-export.
    ('ConLeche.Verify.Cached.PushChain','ConLeche.Verify.EnvBound'),
    # task #641: `CompareJson`'s exposed definitions name `Cached.sideRecords_idem`
    # by a namespace-relative identifier the census does not attribute; the model
    # calls the edge demotable, and demoting it fails the build with
    # `Unknown identifier Cached.sideRecords_idem` (measured).
    ('ConLeche.Driver.CompareJson','ConLeche.Verify.Cached.Justify'),
    # lane HOLEAPP (the Model tier at whole-application holes): two
    # re-exports the model calls demotable, each MEASURED by demoting it
    # alone.  `ReplaceApps`' public statements reach `Expr.appHole?`/
    # `phApp?`/`replaceApps` by dot-notation through `Positivity`
    # (`ReplaceApps.lean:30`); downstream proofs use `PosDerivInv`'s
    # `HoleImg` re-export (unknown `nestHoleImg_lt_nP`,
    # `NestNfScope.lean:218`).
    ('ConLeche.Verify.Inductives.ReplaceApps', 'ConLeche.Kernel.Inductives.Positivity'),
    ('ConLeche.Verify.Inductives.PosDerivInv', 'ConLeche.Verify.Inductives.HoleImg'),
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
    # task #675 (v4.37.0): `GenRecC`'s public statements name `streamRecs`
    # (`StreamRecsInv`, `GenRecC.lean:1313`), which the census no longer
    # attributes to the importing module.  MEASURED by demoting it alone
    # (unknown identifier `streamRecs`).
    ('ConLeche.Verify.Cached.GenRecC', 'ConLeche.Verify.Inductives.StreamRecsInv'),
    # task #690: the files' own public statements.  MEASURED, each demoted alone: `LoopTotalC.lean:42`
    # (unknown constant `Std.WP.Triple`) and `:115` (unknown identifier `OutOnly`); `WhnfLe.lean:39`
    # (unknown identifier `Expr`).
    ('ConLeche.Verify.Cached.LoopTotalC', 'ConLeche.Verify.Cached.Grind'),
    ('ConLeche.Verify.Cached.LoopTotalC', 'ConLeche.Verify.Cached.LoopOutC'),
    ('ConLeche.Verify.WhnfLe', 'ConLeche.Kernel.TypeChecker'),
}

# `whitepaper/` (task #324) is its own lake library — the paper's Lean
# fragment, which imports nothing from `ConLeche.*` — outside the census
# roots of `tests/shake.sh` and outside this plan.  So are the pinners:
# their build scripts (`pinners/*/lakefile.lean`) are not modules, and a
# pinner's forked sources (`pinners/*/`, task #578) are built only by that
# pinner, on its own toolchain.
files=[f for f in subprocess.check_output(['git','ls-files','*.lean']).decode().split()
       if not f.startswith(('tests/e2e/src/','tests/trust-surface/','bridge/','scripts/',
                            'whitepaper/','pinners/'))]
mod=lambda f: f[:-5].replace('/','.')
fileof={mod(f):f for f in files}
UMBRELLA={'ConLeche.lean','ConLeche/Frontend/Olean.lean','ConLeche/SetModel.lean','ConLeche/Semantics.lean',
          'ConLeche/Model.lean','ConLeche/Verify/Cached.lean',
          'ConLeche/Kernel/Basis.lean','ConLeche/Complete.lean'}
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
