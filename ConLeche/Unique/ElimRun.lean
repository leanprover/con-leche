module

public import ConLeche.Unique.IotaRun
import ConLeche.Unique.IotaIdx
import ConLeche.Model.RuleEqsSound
public import ConLeche.Model.IotaReadSem
import ConLeche.Model.BasisRename
import ConLeche.Model.Inductives.GenRuleSyn
import ConLeche.Model.Inductives.GenRecAssembly
import ConLeche.Model.Inductives.BlockFormers
import ConLeche.Verify.IsModelRecords
import ConLeche.Verify.Shift
import ConLeche.Verify.Inductives.ClassGenScope
import ConLeche.Verify.Inductives.IotaRead
import ConLeche.Verify.Inductives.GenRecRun
import ConLeche.Verify.Inductives.BlockAccept
import ConLeche.Verify.InferLemmas
import ConLeche.Semantics.Inductives.BlockConsFind
import ConLeche.Model.Inductives.GenExtraRows

public section

/-!
# The generated recursors as an eliminator, from the run (task #643)

`readElim` (`ReadPres.lean`) takes the generated rules' equations on values (`hι`); this module
supplies them for a plain block from the run (`SpecWF.iotaRun`): per class `t` and constructor
`j`, the stream recursor the rules call at `t` (`classRecOf`), its rule `j` (`SpecWF.ruleAt`),
read through the constructor (`blockReadsOk`) and held in the model (`RuleHolds`), is
`iota_of_ruleHolds`' equation, with the indices read by `ctorIdx_eval`.

The facts of the installed block are its spec's (`SpecWF`, reading the recognised block:
`BlockSpec.Of`) and the declaration step's ι reading check at the installed environment
(`hreads`, `acceptDecl`); the annotated arm's field transfer (`AnnFit`) follows from the
annotations' typing (`AnnTyped`, `annFit_of_typed`), a typing fact of the block's constructors
(`SpecWF.annTyped`, `Unique/AnnTyped.lean`).
-/

namespace ConLeche.Unique

open ConLeche.SetTheory ConLeche.Sem ConLeche.SetModel ConLeche.Model
open ConLeche.SetTheory.Tower (TeleS FitsS TeleEq)
open ConLeche (Env Expr Name Level ClassGen ClassCtor ClassRead ConstantInfo BlockShape TargetMajor
  mkFEnv ρ₀ σ₀)

universe u

variable {V : Type u} [SetTheory V]

/-! ## The installed block's facts, from the spec

Each is a `SpecWF` fact of the block's spec (task #646). -/

section Spec
variable {env : Env} {s : ConLeche.BlockSpec}

/-- **Every class of a plain block has a recursor** (`SpecWF.memberRec`: every class is a
member's). -/
theorem _root_.ConLeche.SpecWF.classRec (W : ConLeche.SpecWF env s)
    (hplainB : ∀ M ∈ s.g.cls, M.member.isSome = true) :
    ∀ t, t < s.g.cls.length → (ConLeche.classRecOf s.recCls s.cvGs t).isSome = true := by
  intro t ht
  obtain ⟨t', ht'⟩ := Option.isSome_iff_exists.mp (ConLeche.BlockSpec.plainMember hplainB ht)
  exact W.memberRec (c := t) (t := t') ht ht'

theorem allCtors_at (q : BlockShape) :
    ∀ c ∈ q.allCtors, ∃ (i j : Nat) (ms : ConLeche.MemberShape),
      q.members[i]? = some ms ∧ ms.ctors[j]? = some c := by
  intro c hc
  obtain ⟨l, hl, hcl⟩ := List.mem_flatten.mp hc
  obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp hl
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hms
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hcl
  exact ⟨i, j, ms, hi, hj⟩

/-- **The installed environment stores the block's constructors as such**
(`SpecWF.ctorFind_installed`). -/
theorem _root_.ConLeche.SpecWF.ctorStored (W : ConLeche.SpecWF env s) (Q : List ConLeche.ProjTable) :
    ∀ c ∈ s.p.allCtors, ∃ T,
      (s.installed env Q).find? c.1.name = some (.ctorInfo c.1 s.p.nP c.2 T) := by
  intro c hc
  obtain ⟨i, j, ms, hi, hj⟩ := allCtors_at s.p c hc
  refine ⟨ms.cvT.name, ?_⟩
  exact W.ctorFind_installed Q (List.mem_of_getElem? hi) (List.mem_of_getElem? hj)

/-- **The block's constructor types are closed**, fvar-free, with `nP + nF` binders over a
constant-headed conclusion (`SpecWF.ctor`). -/
theorem _root_.ConLeche.SpecWF.ctorClosed (W : ConLeche.SpecWF env s) :
    ∀ c ∈ s.p.allCtors, c.1.type.looseBVarsBounded 0 = true ∧
      c.1.type.hasFvar = false ∧ (c.1.type.stripPis (s.p.nP + c.2)).isSome = true ∧
      ∃ I us, (piBody (s.p.nP + c.2) c.1.type).getAppFn = .const I us := by
  intro c hc
  obtain ⟨i, j, ms, hi, hj⟩ := allCtors_at s.p c hc
  obtain ⟨hok, bs, es, hst⟩ := W.ctor i j ms c hi hj
  refine ⟨hok.closed, hok.noFvar, by rw [hst]; rfl, ms.cvT.name, s.p.lps.map .param, ?_⟩
  rw [ConLeche.Model.piBody_of_stripPis _ _ hst, ConLeche.Expr.getAppFn_mkAppN]
  rfl

end Spec

/-- **The annotated arm's field transfer**: where a plain rule of the block's constructor `ctor`
has stream field domains that are the constructor's up to consumed annotations, a fit of the
constructor's at a spine fitting the recursor's rule prefix is a fit of the stream's.  The
prefix premise is needed: an `optParam α d` domain reads as `α` only where `α` has a member
(`d`'s, by typing); over a junk spine with `α` empty it is the point.  Discharged by
`annFit_of_typed` from `AnnTyped`. -/
@[expose] def AnnFit (M' : Name → List Nat → V) (f : Name → Option ConstantInfo)
    (s : ConLeche.BlockSpec) : Prop :=
  ∀ rc ∈ s.p.recs, ∀ (i : Nat) (rl : ConLeche.RecRule) (p' : ConLeche.IotaParts)
    (ctor : ConLeche.ConstantVal × Nat) (p : ConLeche.IotaParts), ctor ∈ s.p.allCtors →
    rc.rules[i]? = some rl →
    ConLeche.iotaPartsOf rc.cvR rc.mI rc.rP i rl = some p' →
    ConLeche.iotaPartsAt ctor.1 s.p.nP rc.mI rc.rP { rl with fire := .plain } = some p →
    rl.nfields = ctor.2 →
    ConLeche.listRel (ConLeche.annEq f) p'.fieldDoms p.fieldDoms = true →
    ∀ (φ : Name → Nat) (xs : List V) (b b' : Expr) (vs : List V),
      FitsS (evalTele M' φ σ₀ rc.rP ρ₀ rc.cvR.type) xs →
      FitsS (openTele M' φ ρ₀ σ₀ 0 s.g.pre) xs →
      FitsS (evalTele M' φ σ₀ p.fieldDoms.length (pushList xs ρ₀) (p.fieldDoms.foldr .forallE b)) vs →
      FitsS (evalTele M' φ σ₀ p'.fieldDoms.length (pushList xs ρ₀) (p'.fieldDoms.foldr .forallE b')) vs

/-- **The annotations' arguments in the block's constructors fit their types** (`AnnTele`, the
typing fact `AnnFit` reduces to): at a spine fitting a stream recursor's rule prefix and fields
fitting a block constructor's field domains, read as in `AnnFit`, every consumed annotation's
arguments fit the annotation's stored type, read in `Mt`. -/
@[expose] def AnnTyped (M' Mt : Name → List Nat → V) (f : Name → Option ConstantInfo)
    (s : ConLeche.BlockSpec) : Prop :=
  ∀ rc ∈ s.p.recs, ∀ (i : Nat) (rl : ConLeche.RecRule) (ctor : ConLeche.ConstantVal × Nat)
    (p : ConLeche.IotaParts), ctor ∈ s.p.allCtors → rc.rules[i]? = some rl →
    ConLeche.iotaPartsAt ctor.1 s.p.nP rc.mI rc.rP { rl with fire := .plain } = some p →
    rl.nfields = ctor.2 →
    ∀ (φ : Name → Nat) (xs : List V) (b : Expr) (vs : List V),
      FitsS (evalTele M' φ σ₀ rc.rP ρ₀ rc.cvR.type) xs →
      FitsS (openTele M' φ ρ₀ σ₀ 0 s.g.pre) xs →
      FitsS (evalTele M' φ σ₀ p.fieldDoms.length (pushList xs ρ₀) (p.fieldDoms.foldr .forallE b)) vs →
      AnnTele f M' Mt φ σ₀ p.fieldDoms (pushList xs ρ₀) vs

/-- The recursors' conses store no definition. -/
theorem find?_consBlockRecsT_defnInfo {q : BlockShape} {n : Name} {cv : ConstantVal} {v : Expr}
    {hint : ConLeche.ReducibilityHint} :
    ∀ {k : Nat} {out : List (ConstantVal × TargetMajor × List Expr)} {E : Env},
      (ConLeche.consBlockRecsT q k out E).find? n = some (.defnInfo cv v hint) →
      E.find? n = some (.defnInfo cv v hint)
  | _, [], _, h => h
  | _, _ :: _, _, h => by
    simp only [ConLeche.consBlockRecsT] at h
    have h' := find?_consBlockRecsT_defnInfo h
    rw [ConLeche.Env.find?_cons] at h'
    split at h'
    · exact nomatch Option.some.inj h'
    · exact h'

/-- **A definition of the installed environment is one of the formers' environment**: the
block stores constructors, recursors and projection tables only. -/
theorem _root_.ConLeche.BlockSpec.installed_defnInfo {env : Env} (s : ConLeche.BlockSpec)
    (Q : List ConLeche.ProjTable) {n : Name} {cv : ConstantVal} {v : Expr}
    {hint : ConLeche.ReducibilityHint}
    (h : (s.installed env Q).find? n = some (.defnInfo cv v hint)) :
    (s.env₁ env).find? n = some (.defnInfo cv v hint) := by
  have hpush : ∀ E : Env, (E.pushDelta [] Q).find? n = E.find? n := fun E => by
    simp [Env.pushDelta, Env.find?]
  rw [ConLeche.BlockSpec.installed, hpush] at h
  exact ConLeche.Semantics.consBlockCtors_find?_defnInfo (find?_consBlockRecsT_defnInfo h)

/-- **`AnnFit` from the annotations' typing**, read in a model `mF` of the formers' environment
agreeing with `M'` there (`fitsS_annEq_rev`). -/
theorem annFit_of_typed {env : Env} {s : ConLeche.BlockSpec} (Q : List ConLeche.ProjTable)
    {M' : Name → List Nat → V} (mF : EnvModel V (s.env₁ env)) (hag : AgreeOn (s.env₁ env) mF.M M')
    (hT : AnnTyped M' mF.M (s.installed env Q).find? s) :
    AnnFit M' (s.installed env Q).find? s :=
  fun rc hrc i rl p' ctor p hct hrl _ hp hnf ha φ xs b b' vs hx hxs h =>
    fitsS_annEq_rev mF hag (fun _ _ _ _ hn => s.installed_defnInfo Q hn) p'.fieldDoms p.fieldDoms
      b' b ha (hT rc hrc i rl ctor p hct hrl hp hnf φ xs b vs hx hxs h) h

/-- A rule read off the recursor's type has a frame. -/
theorem iotaPartsOf_frame {cv : ConLeche.ConstantVal} {mI rP i : Nat} {rl : ConLeche.RecRule}
    {p' : ConLeche.IotaParts} (h : ConLeche.iotaPartsOf cv mI rP i rl = some p') :
    ∃ pre doms body, ConLeche.iotaFrame cv mI rP = some (pre, doms, body) := by
  unfold ConLeche.iotaPartsOf at h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨pre, doms, body⟩, h1, -⟩ := h
  exact ⟨pre, doms, body, h1⟩

/-- A rule read through its constructor is at the rule's constructor levels. -/
theorem iotaPartsAt_us {cvj : ConLeche.ConstantVal} {cnP mI rP : Nat} {rl : ConLeche.RecRule}
    {p : ConLeche.IotaParts} (h : ConLeche.iotaPartsAt cvj cnP mI rP rl = some p) :
    p.us = rl.ctorLevels cvj.levelParams := by
  unfold ConLeche.iotaPartsAt at h
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨-, -, -, -, -, -, rfl⟩ := h
  rfl

/-- **The generated rules' equations on values, from the run** (`readElim`'s `hι`, plain block):
in a model `M'` of the block's stream recursors (`hrhsE`, `htele`: `SpecWF.readsM`;
`hRH`: `SpecWF.inputs`' rules) at the family's level parameters `lpsR`, every class's
constructor rule holds on values. -/
theorem _root_.ConLeche.SpecWF.iotaRun {env : Env} {s : ConLeche.BlockSpec} (W : ConLeche.SpecWF env s)
    {p₀ : BlockShape} (hO : s.Of p₀) (Q : List ConLeche.ProjTable)
    (hreads : ConLeche.blockReadsOk (s.installed env Q).find? p₀ = .ok ()) (hplainB : ∀ M ∈ s.g.cls, M.member.isSome = true)
    (hnr : s.p.noRules = false) {G : Sig V} {lpsR : List Name}
    (L : Layout s.g G (ConLeche.classRecOf s.recCls s.cvGs) (lpsR.map Level.param))
    (M' : Name → List Nat → V)
    (hrhsE : ∀ (j : Nat) (rc : ConLeche.RecShape) (g : ConLeche.ConstantVal × TargetMajor × List Expr),
      s.p.recs[j]? = some rc → s.out[j]? = some g →
      ∀ (i : Nat) (r : ConLeche.RecRule) (gi : Expr), rc.rules[i]? = some r →
        g.2.2[i]? = some gi → ∀ φ : Name → Nat,
          eval M' φ σ₀ ρ₀ r.rhs = eval M' φ σ₀ ρ₀ gi)
    (htele : ∀ (j : Nat) (rc : ConLeche.RecShape) (g : ConLeche.ConstantVal × TargetMajor × List Expr),
      s.p.recs[j]? = some rc → s.out[j]? = some g → ∀ (φ : Name → Nat) (k : Nat),
        k ≤ rc.mI + 1 →
        TeleEq (evalTele M' φ σ₀ k ρ₀ rc.cvR.type) (evalTele M' φ σ₀ k ρ₀ g.1.type))
    (hlpsR : ∀ rc ∈ s.p.recs, rc.cvR.levelParams = lpsR) (hnd : lpsR.Nodup)
    {vals : List Nat} (hvl : vals.length = lpsR.length)
    (hRH : ∀ rc ∈ s.p.recs, ∀ i rl, rc.rules[i]? = some rl →
      ConLeche.RuleHolds V M' (Level.assign lpsR vals) rc.cvR rc.mI rc.rP i rl)
    (hann : AnnFit M' (s.installed env Q).find? s) {ps : List V} :
    ∀ t j, t < G.K → j < G.nC t → ∀ rhs,
      ConLeche.classGenRule s.g (ConLeche.classRecOf s.recCls s.cvGs) (lpsR.map Level.param) t
        (ctorAt s.g t j) = some rhs → ∀ xs fs,
      FitsS (openTele M' (Level.assign lpsR vals) ρ₀ σ₀ 0 s.g.pre) xs → xs.take s.g.nP = ps →
      FitsS (evalTele M' (Level.assign lpsR vals) (setFs σ₀ 0 xs) (ctorAt s.g t j).nF ρ₀
        (ctorAt s.g t j).tyD) fs →
      appList (recVal M' s.recCls s.cvGs vals t)
          (xs ++ (((ctorRes s.g (ctorAt s.g t j)).getAppArgs.drop
            (s.g.cls.getD t default).nPc).map
              (eval M' (Level.assign lpsR vals) (setFs σ₀ 0 (xs ++ fs)) ρ₀) ++
          [appList (M' (ctorAt s.g t j).cv.name
              ((s.g.cls.getD t default).lvls.map (Level.eval (Level.assign lpsR vals))))
            ((s.g.cls.getD t default).ds.map
              (eval M' (Level.assign lpsR vals) (setFs σ₀ 0 xs) ρ₀) ++ fs)])) =
        appList (eval M' (Level.assign lpsR vals) σ₀ ρ₀ rhs) (xs ++ fs) := by
  intro t j ht hj rhs hrule xs fs hxs htake hfs
  have hts := L.lt_slots ht
  have htK : t < s.g.cls.length := L.hK ▸ ht
  -- the class's constructor `j`
  have hxget := ctorAt_getElem? hts (L.nC t ht ▸ hj)
  generalize ctorAt s.g t j = x at hrule hfs hxget ⊢
  -- the stream recursor the rules call at `t`
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp (W.classRec hplainB t htK)
  obtain ⟨r, rc, gty, o, hrc, hr, hnm, hgty, -, ho, ho1⟩ := W.recCall hn
  obtain ⟨c', -, hc', -, -, htgt, hrP, hmI, -⟩ := W.recTy r rc hr
  obtain rfl : t = c' := Option.some.inj (hrc.symm.trans hc')
  have hrcm : rc ∈ s.p.recs := List.mem_of_getElem? hr
  have hlp := hlpsR rc hrcm
  obtain ⟨rl, gen, ctor, hrl, hctor, hnf, hgen, hcg, htl', hctorj, hxcv, hxnF, hD⟩ :=
    W.ruleAt hnr hr ho hrc hxget
  have hMt := ConLeche.BlockSpec.stageCls htl'
  rw [ho1] at hcg; dsimp only at hcg
  rw [hlp] at hcg
  obtain rfl : rhs = gen := Option.some.inj (hrule.symm.trans hcg)
  -- a member class
  have hmem := ConLeche.BlockSpec.plainMember hplainB htl'
  generalize hcls : s.g.cls.getD t default = cls at hMt hctorj hD htgt hmI hmem ⊢
  obtain ⟨ms, hms, hclv, hcds, hcnPc, hcctors, i, hmi, hmsi, -⟩ := W.memberClsAt hMt hmem
  have hctorA : ctor ∈ s.p.allCtors := by
    rw [hcctors] at hctorj
    exact List.mem_flatten.mpr ⟨ms.ctors, List.mem_map_of_mem hms, List.mem_of_getElem? hctorj⟩
  have hO := hO
  -- the rule reads through its constructor
  have hfire : ConLeche.recFire p₀ rc = .plain := by
    rw [hmi] at htgt
    have hik : i < s.p.members.length := (List.getElem?_eq_some_iff.mp hmsi).1
    have hk0 : s.p.members.length = p₀.members.length := by
      have := congrArg List.length hO.declared
      simp only [List.length_map] at this
      exact this
    unfold ConLeche.recFire
    rw [ite_eq_left (show rc.tgt < p₀.k by
      show rc.tgt < p₀.members.length; rw [htgt]; simp; omega)]
  have hrc₀ : rc ∈ p₀.recs := hO.recs ▸ hrcm
  have hRB := ConLeche.blockReadsOk_reads hreads _ (ConLeche.mem_blockRecs p₀ hrc₀) _ _ _ _ _ rfl
    j { rl with fire := .plain } (by rw [List.getElem?_map, hrl, hfire]; rfl)
  obtain ⟨p', cvj, cnP, nF, Tn, p, hp', hfc, hp, hidx, hus, hps, harm⟩ := ConLeche.ruleReadsB_inv hRB
  obtain ⟨Tc, hTc⟩ := W.ctorStored Q ctor hctorA
  rw [show ({ rl with fire := .plain } : ConLeche.RecRule).ctor = ctor.1.name by
    show rl.ctor = _; rw [hctor, hxcv], hTc] at hfc
  simp only [Option.some.injEq, ConstantInfo.ctorInfo.injEq] at hfc
  obtain ⟨rfl, rfl, -, -⟩ := hfc
  -- the pieces `iota_of_ruleHolds` reads
  obtain ⟨pre, doms, body, hf⟩ := iotaPartsOf_frame hp'
  have hnfl : ({ rl with fire := .plain } : ConLeche.RecRule).nfields = ctor.2 := by
    show rl.nfields = _; rw [hnf, hxnF]
  obtain ⟨hT0, hTf, hs, hch⟩ := W.ctorClosed ctor hctorA
  rw [← hnfl] at hs hch
  have hD' : ConLeche.instPisWith cls.ds ctor.1.type = some x.tyD := by
    have : ConLeche.targetCtorAt cls ctor.1 = ctor.1.type := by
      unfold ConLeche.targetCtorAt; rw [hmi]
    rwa [this] at hD
  obtain ⟨hpl, hpv⟩ := W.params_fvars
  have hdb : ∀ a ∈ cls.ds, a.looseBVarsBounded 0 = true := by
    intro a ha
    rw [hcds] at ha
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_of_mem_take ha)
    obtain ⟨ty, he⟩ := hpv k _ (List.getElem?_eq_getElem hk)
    rw [he]; rfl
  have hdl : cls.ds.length = s.p.nP := by rw [hcds, List.length_take, hpl]; omega
  have hlv : p.us.map (Level.eval (Level.assign lpsR vals)) =
      cls.lvls.map (Level.eval (Level.assign lpsR vals)) := by
    have hcl : ctor.1.levelParams = s.p.lps := W.ctorLps ctor hctorA
    rw [iotaPartsAt_us hp, hclv, hcl]
    rfl
  have hRv : M' rc.cvR.name (rc.cvR.levelParams.map fun n =>
      Level.eval (Level.assign lpsR vals) (.param n)) = recVal M' s.recCls s.cvGs vals t := by
    unfold recVal
    rw [hn, ← hnm, hlp]
    congr 1
    have := assign_map_param hnd hvl
    rw [List.map_map] at this
    exact this
  have hpl' := (ClassGen.prefixBinders_scoped L.hg L.hg.pre).1
  have hxl : xs.length = rc.rP := by
    rw [hrP, ← hpl']
    have := hxs.length_eq
    simpa using this
  have hmot : s.g.nP + (ClassRead.motiveSlot ⟨s.g.slots, []⟩ t).getD 0 < s.g.pre.length := by
    obtain ⟨s', hs'⟩ := L.mot t ht
    have := ClassRead.motiveSlot_lt hs'
    rw [hs']; simp only [Option.getD_some] at this ⊢; omega
  have hx : FitsS (evalTele M' (Level.assign lpsR vals) σ₀ rc.rP ρ₀ rc.cvR.type) xs := by
    refine ((htele r rc o hr ho _ rc.rP (by rw [hmI]; omega)).fitsS_iff).mpr ?_
    rw [(show o.1.type = gty by rw [ho1]), hrP, ← hpl', evalTele_classGenRecTy_pre L.hg hgty hmot σ₀ ρ₀]
    exact hxs
  have hdv : cls.ds.map (eval M' (Level.assign lpsR vals) (setFs σ₀ 0 xs) ρ₀) =
      xs.take s.p.nP := by
    rw [hcds]; exact W.params_eval (by rw [hxl, hrP, W.gnP]; exact Nat.le_add_right _ _) ρ₀
  have hfit : ∀ (b b' : Expr) (vs : List V),
      FitsS (evalTele M' (Level.assign lpsR vals) σ₀ p.fieldDoms.length (pushList xs ρ₀)
        (p.fieldDoms.foldr .forallE b)) vs →
      FitsS (evalTele M' (Level.assign lpsR vals) σ₀ p'.fieldDoms.length (pushList xs ρ₀)
        (p'.fieldDoms.foldr .forallE b')) vs := by
    intro b b' vs h
    rcases harm with hl | ⟨-, -, ha⟩
    · exact fitsS_lvlEq_rev _ _ b' b hl h
    · exact hann rc hrcm j rl p' ctor p hctorA hrl hp' hp (hnf.trans hxnF) ha _ xs b b' vs hx hxs h
  have hxT : x ∈ s.g.ctors.getD t [] := List.mem_of_getElem? hxget
  obtain ⟨-, fvs, res, -, -, -, -, hop, -⟩ := classGenRule_spec hrule
  have hres : ctorRes s.g x = res := by unfold ctorRes; rw [hop]; rfl
  have htyF : Expr.fvarsBelow rc.rP x.tyD := by
    rw [hrP]
    exact ConLeche.Expr.fvarsBelow_mono (Nat.le_add_right _ _) (L.hg.tyD t x hxT).1.fvarsBelow
  have hfl : fs.length = ({ rl with fire := .plain } : ConLeche.RecRule).nfields := by
    rw [hfs.length_eq]; exact hnf.symm
  rw [show x.nF = ({ rl with fire := .plain } : ConLeche.RecRule).nfields from hnf.symm,
    hpl', ← hrP] at hop
  have hiv := ctorIdx_eval (M := M') (φ := Level.assign lpsR vals) hp rfl hT0 hTf hs hch hD'
    hdb hdl htyF hxl hfl hdv hop
  rw [hres, hcnPc]
  exact iota_of_ruleHolds (rl := { rl with fire := .plain }) hf (hRH rc hrcm j rl hrl) hp' hp rfl hidx hus hps hT0 hTf hs hD' hdb hdl
    hnf.symm (W.rhsClosed rc hrcm rl (List.mem_of_getElem? hrl)) hctor hlv hRv
    (hrhsE r rc o hr ho j rl rhs hrl hgen _) hfit hxl hx hdv hfs hiv

/-- **The plain block's generated recursors present an eliminator in `M'`** (`readElim` from the
run): the stream recursors' values (`recVal`) at the family's level values `vals`, with the
run's facts as in `SpecWF.iotaRun` and the recursors in their types (`hRm`). -/
theorem _root_.ConLeche.SpecWF.readElimRun {env : Env} {s : ConLeche.BlockSpec} (W : ConLeche.SpecWF env s)
    {p₀ : BlockShape} (hO : s.Of p₀) (Q : List ConLeche.ProjTable)
    (hreads : ConLeche.blockReadsOk (s.installed env Q).find? p₀ = .ok ()) (hplainB : ∀ M ∈ s.g.cls, M.member.isSome = true)
    (hnr : s.p.noRules = false) {G : Sig V} {A : Alg G} {lpsR : List Name}
    (L : Layout s.g G (ConLeche.classRecOf s.recCls s.cvGs) (lpsR.map Level.param))
    (M' : Name → List Nat → V)
    (hty : ∀ (j : Nat) (rc : ConLeche.RecShape) (g : ConLeche.ConstantVal × TargetMajor × List Expr),
      s.p.recs[j]? = some rc → s.out[j]? = some g →
        ∀ φ : Name → Nat, eval M' φ σ₀ ρ₀ rc.cvR.type = eval M' φ σ₀ ρ₀ g.1.type)
    (hrhsE : ∀ (j : Nat) (rc : ConLeche.RecShape) (g : ConLeche.ConstantVal × TargetMajor × List Expr),
      s.p.recs[j]? = some rc → s.out[j]? = some g →
      ∀ (i : Nat) (r : ConLeche.RecRule) (gi : Expr), rc.rules[i]? = some r →
        g.2.2[i]? = some gi → ∀ φ : Name → Nat,
          eval M' φ σ₀ ρ₀ r.rhs = eval M' φ σ₀ ρ₀ gi)
    (htele : ∀ (j : Nat) (rc : ConLeche.RecShape) (g : ConLeche.ConstantVal × TargetMajor × List Expr),
      s.p.recs[j]? = some rc → s.out[j]? = some g → ∀ (φ : Name → Nat) (k : Nat),
        k ≤ rc.mI + 1 →
        TeleEq (evalTele M' φ σ₀ k ρ₀ rc.cvR.type) (evalTele M' φ σ₀ k ρ₀ g.1.type))
    (hRm : ∀ rc ∈ s.p.recs, ∀ vals : List Nat, vals.length = rc.cvR.levelParams.length →
      M' rc.cvR.name vals ∈ˢ eval M' (Level.assign rc.cvR.levelParams vals) σ₀ ρ₀ rc.cvR.type)
    (hlpsR : ∀ rc ∈ s.p.recs, rc.cvR.levelParams = lpsR) (hnd : lpsR.Nodup)
    {vals : List Nat} (hvl : vals.length = lpsR.length)
    (hRH : ∀ rc ∈ s.p.recs, ∀ i rl, rc.rules[i]? = some rl →
      ConLeche.RuleHolds V M' (Level.assign lpsR vals) rc.cvR rc.mI rc.rP i rl)
    (hann : AnnFit M' (s.installed env Q).find? s) {ps : List V} (hps : ps.length = s.g.nP)
    (hpar : ∀ k, k < s.g.nP → ps.getD k empty ∈ˢ
      eval M' (Level.assign lpsR vals) (setFs σ₀ 0 ps) ρ₀ (s.g.pre.getD k default))
    (hX : ∀ t is, A.X t is = rX M' (Level.assign lpsR vals) s.g ps t is) :
    (readPres M' (Level.assign lpsR vals) s.g ps G A).Elim
      (Level.eval (Level.assign lpsR vals) s.g.elim) := by
  obtain ⟨hR, hN⟩ := W.recVals M' hty hRm hlpsR hnd hvl
  refine readElim L hps hpar hX (recVal M' s.recCls s.cvGs vals)
    (fun t ht => hR t (W.classRec hplainB t (L.hK ▸ ht))) hN ?_
  intro t j ht hj rhs hrule xs fs hxs htake hfs
  exact W.iotaRun hO Q hreads hplainB hnr L M' hrhsE htele hlpsR hnd hvl hRH hann t j ht hj rhs hrule xs fs
    hxs htake hfs

end ConLeche.Unique
