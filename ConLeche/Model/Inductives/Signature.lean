module

public import ConLeche.Semantics.Inductives.DeclBlock
import ConLeche.Verify.Cached.BlockPushes
public import ConLeche.Verify.Inductives.GenRecRun
import ConLeche.Verify.CheckerF
import ConLeche.Verify.Inductives.PositivityInv
import ConLeche.Verify.Inductives.BlockShapeInv

public section

/-!
# The block's signature

`IndSig env block raw env₂` is everything the model's proof of an inductive block reads off
one accepted run of the block's install (`BlockRun env block raw env₂`): the reduced member
shapes and the checked block shape `p`, the environment `E` holding the formers, the runs of
the formers', constructors', positivity, recursor and projection-table checks, and the
equation for the installed environment `env₂`.  `CtorSig` is the same for one constructor.
`IndSig.ofRun` builds the record from the run; every later file of `Model/Inductives/` takes
an `IndSig` and never inverts the run again.
-/

namespace ConLeche.Model

variable {lim : Nat}
open Semantics

/-- **One constructor's checks**, at member `ms` and constructor `ctor` (its record and field
count), with `nf` its type as the positivity check normalised it: the constructor check's run
and sorts, its level parameters, its type abstracted over the members (`abstracted`, which
then mentions no member) and opened at the nesting context's holes (`opened`, which infers to
a sort), and the field-sort check on the normalised type. -/
structure CtorSig (lim : Nat) (E : Env) (p : BlockShape) (ctx : NestCtx) (holes : List Expr)
    (ms : MemberShape) (ctor : ConstantVal × Nat) (nf : Expr) where
  sorts : List Level
  run : SumCtorRun (.verified lim) E E ms.cvT.name p.lps p.nP ms.nIdx p.resSort p.isProp
    p.large ctor.1 ctor.2 ms.cvT ctor.1 sorts
  levels : ctor.1.levelParams = p.lps
  abstracted : Expr
  canon : nestCanonCrest p.memberNames (p.lps.map .param) p.nP ctor.1.type = some abstracted
  closed : abstracted.nestOcc p.memberNames 0 0 = false
  opened : Expr
  opening : nestCrest p.memberNames (p.lps.map .param) ctx.params holes ctor.1.type = some opened
  typed : ∃ ty u, (pureOps (.verified lim)).inferType E (ctx.hiAt 0) opened = .ok ty ∧
    (pureOps (.verified lim)).ensureSort E (ctx.hiAt 0) ty = .ok u
  levelsDefined : nf.allLevelParamsDefined p.lps = true
  normal : ∃ xq, openPisAtFvars ctor.2 nf (ctx.hiAt 0) = some xq ∧
    checkStructFieldSortsI (pureOps (.verified lim)) E (Level.isEquiv p.resSort .zero)
      false p.resSort (ctx.hiAt 0) xq.1 [] ctor.2 = .ok ()

/-- **The block's signature**: the data and the facts of one accepted run of the block install
from `env` to `env₂`, recorded once.  `p` is the checked block shape, `E` the environment
with the formers added, `gen` the generated recursors' run, `ctor` each constructor's
`CtorSig`, `positive` the positivity check, `stream`/`flags` the stored recursors' checks,
`tables` the projection tables, and `installed` the equation for `env₂`. -/
structure IndSig (lim : Nat) (env : Env) (block : List ConstantInfo) (raw : BlockShape) (env₂ : Env) where
  ms : List MemberShape
  p : BlockShape
  E : Env
  isorts : List (List Level)
  kinds : List (List (List NestFieldKind))
  nfs : List (List Expr)
  pos : NestState
  out : List (ConstantVal × TargetMajor × List Expr)
  tables : List ProjTable
  reduced : reduceMembers (m := CheckM) (pureOps (.verified lim)) env raw.nP raw.members = .ok ms
  atMember : ∀ m ∈ ms, MemberAt lim env raw.nP m
  inds : checkBlockInds (pureOps (.verified lim)) env {raw with members := ms}
    (blockIsRec {raw with members := ms}) = .ok (E, p)
  nodup : p.memberNames.Nodup
  unique : (p.allCtors.map (·.1.name)).Nodup
  boolNames : boolTrueName ∉ p.memberNames ∧ boolFalseName ∉ p.memberNames
  levels : ∀ c ∈ p.allCtors, c.1.levelParams = p.lps
  memberLevels : ∀ m ∈ p.members, m.declared.levelParams = p.lps
  sorts : BlockIdxSortsRun (.verified lim) E p p.members isorts
  gen : GenRecRun (.verified lim) (mkFEnv E) E (mkFEnv (consBlockCtors p.nP p.ctorGroups E))
    p (blockNestedBit p kinds) pos block out
  ctor : ∀ i : Fin p.members.length, ∀ j : Fin p.members[i.val].ctors.length,
    CtorSig lim E p gen.ctx gen.holes p.members[i.val] p.members[i.val].ctors[j.val]
      ((nfs.getD i []).getD j default)
  positive : PositivityRun (pureOps (.verified lim)) E E.find? p kinds nfs pos
  flags : streamKCheck (m := CheckM) p p.recs out = .ok ()
  major : ∀ (i : Nat) (r : RecShape) (o : ConstantVal × TargetMajor × List Expr),
    p.recs[i]? = some r → out[i]? = some o →
    r.tgt = o.2.1.member.getD p.k ∧ ∀ k, o.2.1.member = some k → k < p.k
  stream : streamRecsCheck (m := CheckM) (pureOps (.verified lim))
    (mkFEnv (consBlockRecsBare p 0 (out.map fun t => (t.1, t.2.1.nIdx))
      (consBlockCtors p.nP p.ctorGroups E))) p.recs (p.ruleOut out) = .ok ()
  projections : blockTables p p.projMembers = some tables
  checked : checkBlockTables (m := CheckM) (consBlockCtors p.nP p.ctorGroups E) tables = .ok ()
  installed : env₂ = (consBlockRecsT p 0 (streamRecs p.recs out)
    (consBlockCtors p.nP p.ctorGroups E)).pushDelta [] tables

namespace IndSig lim

variable {env env₂ : Env} {block : List ConstantInfo} {raw : BlockShape} {n : Nat}

private theorem constructors {E : Env} {p : BlockShape} {ctx : NestCtx} {holes : List Expr}
    {ss : List (List (List Level))} {ks : List (List (List NestFieldKind))}
    {ns : List (List Expr)} {pos : NestState}
    (hl : ∀ c ∈ p.allCtors, c.1.levelParams = p.lps)
    (hc : BlockCtorsRun (.verified lim) E E p p.members ss)
    (hx : blockNestCtx (m := CheckM) p E.find? = .ok (ctx, holes))
    (hp : PositivityRun (pureOps (.verified lim)) E E.find? p ks ns pos) :
    ∀ i : Fin p.members.length, ∀ j : Fin p.members[i.val].ctors.length,
      Nonempty (CtorSig lim E p ctx holes p.members[i.val] p.members[i.val].ctors[j.val]
        ((ns.getD i []).getD j default)) := by
  have levels : ∀ (c : Nat) (cs : List (ConstantVal × Nat)), p.memberCtors[c]? = some cs →
      ∀ a ∈ cs, a.1.levelParams = p.lps :=
    fun _ _ h _ ha => hl _ (List.mem_flatten.mpr ⟨_, List.mem_of_getElem? h, ha⟩)
  have ⟨cv, xs, rest, hs, head, op, hh, each⟩ := checkBlockPositivity_inv_gen hp levels
  have ⟨cv', xs', rest', head', op', eq, hh'⟩ := blockNestCtx_inv hx
  obtain rfl := Option.some.inj (head'.symm.trans head)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (op'.symm.trans op))
  subst ctx
  obtain rfl := Option.some.inj (hh'.symm.trans hh)
  intro i j
  have hi : i.val < p.members.length := i.isLt
  have hj := List.getElem?_eq_getElem j.isLt
  have hm : p.memberCtors[i.val]? = some p.members[i.val].ctors := by
    rw [BlockShape.memberCtors, List.getElem?_map, List.getElem?_eq_getElem hi]; rfl
  have ⟨_, _, checked⟩ := hc.2 _ _ (List.getElem?_eq_getElem hi)
  have ⟨_, sorts, _, run⟩ := checked.2.2 _ _ _ hj hj
  have ⟨a, nf, ha, hn, typed, defined, normal, b, hb, closed⟩ := each _ _ hm _ _ hj
  subst nf
  exact ⟨⟨sorts, run, levels _ _ hm _ (List.getElem_mem _), b, hb, closed, a, ha,
    typed, defined, normal⟩⟩

/-- **Every accepted block run has a signature.** -/
theorem ofRun (read : readBlock n block = .ok raw) (run : BlockRun lim env block raw env₂) :
    Nonempty (IndSig lim env block raw env₂) := by
  have ⟨ms, reduce, atM, _, distinct, nd, names, recFlag, E, p, ss, ctx, holes, rd, majors,
    kinds, nfs, pos, st, isorts, out, Q, inds, ctors, context, classes, positive, seeds, flag,
    idx, generated, flags, stream, proj, checked, final⟩ := run
  subst recFlag
  have hm : p.members = ms := checkBlockInds_members inds
  have hcs : p.allCtors = raw.allCtors := by
    unfold BlockShape.allCtors
    rw [hm]
    exact congrArg List.flatten
      (reduceMembers_inv (readBlock_declared read) reduce).2.2.2.2
  have all : ∀ m ∈ ms, m.declared.levelParams = raw.lps := by
    intro m h
    have hmem := List.mem_map_of_mem (f := MemberShape.declared) h
    rw [(reduceMembers_inv (readBlock_declared read) reduce).2.1] at hmem
    obtain ⟨m', h', eq⟩ := List.mem_map.mp hmem
    rw [← eq, readBlock_declared read m' h']
    exact (readBlock_inv read).2.2.2.1 m' h'
  have hls : p.lps = raw.lps := by
    have ⟨first, rest, _, _, _, hfirst, _⟩ := checkBlockInds_shape inds
    change ms = first :: rest at hfirst
    have hf : first ∈ ms := by rw [hfirst]; exact List.mem_cons_self
    unfold BlockShape.lps
    rw [hm, hfirst]
    exact (atM first hf).lps.trans (all first hf)
  have levels : ∀ c ∈ p.allCtors, c.1.levelParams = p.lps := by
    rw [hcs, hls]
    exact (readBlock_inv read).2.2.2.2.1
  have ⟨gen⟩ := genRecRun_of (fe₁ := mkFEnv E) (fe := mkFEnv (consBlockCtors p.nP p.ctorGroups E))
    (nestedBit := blockNestedBit p kinds) (mode := (.verified lim)) (p := p) (block := block)
    (out := out) (by rw [mkFEnv_find?_fun]; exact context) classes seeds generated
  have hs : p.members = ({raw with members := ms} : BlockShape).members := hm
  have ctxEq := gen.hctx
  rw [mkFEnv_find?_fun] at ctxEq
  refine ⟨⟨ms, p, E, isorts, kinds, nfs, pos, out, Q, reduce, atM, inds, ?_, ?_, ?_, levels, ?_,
    idx, gen, fun i j => Classical.choice (constructors levels ctors ctxEq positive i j),
    positive, flags, fun _ _ _ => genRecCheck_outMajor classes generated, stream, proj, checked, final⟩⟩
  · unfold BlockShape.memberNames; rw [hs]; exact nd
  · unfold BlockShape.allCtors; rw [hs]; exact distinct
  · unfold BlockShape.memberNames; rw [hs]; exact names
  · rw [hm, hls]; exact all

end IndSig lim
end ConLeche.Model
