module

import ConLeche.Unique.Iota
public import ConLeche.Unique.ReadPres
import ConLeche.Model.RuleEqsSound
import ConLeche.Verify.Inductives.BlockRunView
public import ConLeche.Model.Inductives.BlockStep
import ConLeche.Verify.ExceptBind
import ConLeche.Verify.Inductives.StreamRecsInv
import ConLeche.Verify.Inductives.GenRecRun
import ConLeche.Verify.Inductives.ClassGenReadFacts
import ConLeche.Model.Inductives.GenCallKit
import ConLeche.Model.Inductives.GenRecRules
import ConLeche.Model.Inductives.GenRecStage
import ConLeche.Model.BasisRename
import ConLeche.Model.Inductives.GenRunRows
import ConLeche.Model.Inductives.BlockCtors
import ConLeche.Verify.Inductives.PositivityInv
import ConLeche.Verify.Inductives.BlockAccept

public section

/-!
# The generated rules' equations from the run (task #643)

`readElim` (`ReadPres.lean`) takes the generated rules' equations on values (`hι`); a model of
the block states them over the STREAM recursor's binders (`RuleHolds`).  This module reads the
one as the other.

* `iota_of_ruleHolds` — run-free: a plain rule's `RuleHolds`, read through its constructor
  (`ruleReadsB`'s `lvlEq` arm), at a prefix spine fitting the stream type's prefix and fields
  fitting the class's constructor telescope, is `readElim`'s `hι` equation for that constructor,
  given the identifications (the recursor's value, the rule's right-hand side, the constructor's
  name, levels and parameters, the indices) as hypotheses.
-/

namespace ConLeche.Unique

open ConLeche.SetTheory ConLeche.Sem ConLeche.SetModel ConLeche.Model
open ConLeche.SetTheory.Tower (TeleS FitsS)
open ConLeche (Env Expr Name Level ClassGen ClassCtor ClassRead ConstantInfo BlockShape TargetMajor ForallBinders
  mkFEnv ρ₀ σ₀)

universe u

variable {V : Type u} [SetTheory V] {M : Name → List Nat → V} {φ : Name → Nat}

/-- **A recursor's frame, taken apart**: its type is the prefix's `∀`s over the rest. -/
theorem iotaFrame_inv {cv : ConLeche.ConstantVal} {mI rP : Nat} {pre doms : List Expr}
    {body : Expr} (h : ConLeche.iotaFrame cv mI rP = some (pre, doms, body)) :
    ∃ rest, cv.type.stripPis rP = some (pre, rest) := by
  unfold ConLeche.iotaFrame at h
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨⟨pre', rest⟩, h1, ⟨doms', body'⟩, -, h2⟩ := h
  obtain ⟨rfl, -⟩ := Prod.mk.inj h2
  exact ⟨rest, h1⟩

/-- **A plain rule's `RuleHolds` is `readElim`'s ι equation** (run-free).  The stream recursor
`cv` holds its rule `rl` (`RuleHolds`), whose parts read off its type (`p'`) are the parts read
through the constructor `cvj` (`p`) (a fit of the constructor's field domains is one of the stream's, `hfit`: `fitsS_lvlEq_rev` or the annotated arm); the class's
constructor `x` at the class `cls` is `cvj` at the class's closed parameters `cls.ds` (whose
values at the prefix spine `xs` are its first `cnP` entries).  Then at fields `fs` fitting
`x`'s telescope, the recursor's value `Rv` at `xs`, the indices' values `idxv` and the
constructor at the class's levels applied to the parameters and `fs` is the generated rule
`rhs` (whose value is the stream rule's) at `xs ++ fs`. -/
theorem iota_of_ruleHolds {cv cvj : ConLeche.ConstantVal} {cnP mI rP i : Nat}
    {rl : ConLeche.RecRule} {pre doms : List Expr} {body : Expr} {p' p : ConLeche.IotaParts}
    (hf : ConLeche.iotaFrame cv mI rP = some (pre, doms, body))
    (hRH : ConLeche.RuleHolds V M φ cv mI rP i rl)
    (hp' : ConLeche.iotaPartsOf cv mI rP i rl = some p')
    (hp : ConLeche.iotaPartsAt cvj cnP mI rP rl = some p) (hplain : rl.fire = .plain)
    (hidx : p'.idx = p.idx) (hus : p'.us = p.us) (hps : p'.params = p.params)
    (hT0 : cvj.type.looseBVarsBounded 0 = true) (hTf : cvj.type.hasFvar = false)
    (hs : (cvj.type.stripPis (cnP + rl.nfields)).isSome = true)
    {x : ClassCtor} {cls : TargetMajor}
    (hD : ConLeche.instPisWith cls.ds cvj.type = some x.tyD)
    (hdb : ∀ a ∈ cls.ds, a.looseBVarsBounded 0 = true) (hdl : cls.ds.length = cnP)
    (hnF : x.nF = rl.nfields) (hrb : rl.rhs.looseBVarsBounded 0 = true)
    (hname : rl.ctor = x.cv.name)
    (hlv : p.us.map (Level.eval φ) = cls.lvls.map (Level.eval φ))
    {Rv : V} (hRv : M cv.name (cv.levelParams.map fun n => Level.eval φ (.param n)) = Rv)
    {rhs : Expr} (hrhs : eval M φ σ₀ ρ₀ rl.rhs = eval M φ σ₀ ρ₀ rhs)
    {xs fs : List V}
    (hfit : ∀ (b b' : Expr) (vs : List V),
      FitsS (evalTele M φ σ₀ p.fieldDoms.length (pushList xs ρ₀) (p.fieldDoms.foldr .forallE b)) vs →
      FitsS (evalTele M φ σ₀ p'.fieldDoms.length (pushList xs ρ₀) (p'.fieldDoms.foldr .forallE b')) vs)
    (hxl : xs.length = rP)
    (hx : FitsS (evalTele M φ σ₀ rP ρ₀ cv.type) xs)
    (hdv : cls.ds.map (eval M φ (setFs σ₀ 0 xs) ρ₀) = xs.take cnP)
    (hfs : FitsS (evalTele M φ (setFs σ₀ 0 xs) x.nF ρ₀ x.tyD) fs)
    {idxv : List V} (hiv : p.idx.map (eval M φ σ₀ (pushList (xs ++ fs) ρ₀)) = idxv) :
    appList Rv (xs ++ (idxv ++
        [appList (M x.cv.name (cls.lvls.map (Level.eval φ)))
          (cls.ds.map (eval M φ (setFs σ₀ 0 xs) ρ₀) ++ fs)])) =
      appList (eval M φ σ₀ ρ₀ rhs) (xs ++ fs) := by
  obtain ⟨rest, hrest⟩ := iotaFrame_inv hf
  obtain ⟨hTeq, hpl⟩ := stripPis_eq_foldr rP hrest
  have hH := hRH (ConLeche.iotaEqMk cv rP pre rl p')
    (by unfold ConLeche.iotaEqOf; simp only [hf, hp', bind, Option.bind_some, pure])
  rw [hTeq, ← hpl] at hx
  rw [hnF] at hfs
  have := ruleHolds_ctor (setFs σ₀ 0 xs) hp hplain hidx hus hps hfit hH hT0 hTf hs hD hdb hrb hxl
    rest hx hdv hdl hfs
  rw [← hRv, ← hiv, ← hname, ← hlv, hdv, ← List.append_assoc, this, hrhs]

/-! ## The recursors' values -/

/-- **Class `t`'s recursor value** at the level values `vals`: the stream recursor the generated
rules call at `t` (`classRecOf`), read in `M'`. -/
@[expose] noncomputable def recVal (M' : Name → List Nat → V) (recCls : List Nat)
    (cvGs : List ConLeche.ConstantVal) (vals : List Nat) (t : Nat) : V :=
  match ConLeche.classRecOf recCls cvGs t with
  | some n => M' n vals
  | none => empty

/-- **The recursor values are `readElim`'s `Rv`** (its `hR` and `hN`): at a class the generated
rules can call (`classRecOf` finds a recursor, `hcov`), the value lies in the generated type,
and a rule's call at the family's shared level parameters `lpsR` is that value. -/
theorem _root_.ConLeche.RunView.recVals {env env₂ : Env} {block : List ConstantInfo} {p₀ : BlockShape}
    (v : RunView env block p₀ env₂)
    (R : ConLeche.GenStageRun .verified
      (mkFEnv (ConLeche.consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁)) v.p₁
      (ConLeche.blockNestedBit v.p₁ v.kinds) v.ctx.params v.st.ctorNfs.toList v.rd v.Ms block
      v.out)
    (hSF : ConLeche.Verify.StoredFacts env)
    (M' : Name → List Nat → V)
    (hty : ∀ (j : Nat) (rc : ConLeche.RecShape) (g : ConLeche.ConstantVal × TargetMajor × List Expr),
      v.p₁.recs[j]? = some rc → v.out[j]? = some g →
        ∀ φ : Name → Nat, eval M' φ σ₀ ρ₀ rc.cvR.type = eval M' φ σ₀ ρ₀ g.1.type)
    (hRm : ∀ rc ∈ v.p₁.recs, ∀ vals : List Nat, vals.length = rc.cvR.levelParams.length →
      M' rc.cvR.name vals ∈ˢ eval M' (Level.assign rc.cvR.levelParams vals) σ₀ ρ₀ rc.cvR.type)
    {lpsR : List Name} (hlpsR : ∀ rc ∈ v.p₁.recs, rc.cvR.levelParams = lpsR) (hnd : lpsR.Nodup)
    {vals : List Nat} (hvl : vals.length = lpsR.length) :
    (∀ t, (ConLeche.classRecOf v.rd.recCls R.cvGs t).isSome = true →
      ∃ T, ConLeche.classGenRecTy R.g t = some T ∧
        recVal M' v.rd.recCls R.cvGs vals t ∈ˢ eval M' (Level.assign lpsR vals) σ₀ ρ₀ T) ∧
    (∀ t n, ConLeche.classRecOf v.rd.recCls R.cvGs t = some n →
      M' n ((lpsR.map Level.param).map (Level.eval (Level.assign lpsR vals))) =
        recVal M' v.rd.recCls R.cvGs vals (genRecIdx (idRd R.g) t)) := by
  obtain ⟨C⟩ := ConLeche.checkBlockClasses_run v.hcls
  -- the recursor the rules call at `t`
  have W := v.specWF (v.genRunAt hSF R) hSF
  refine ⟨fun t ht => ?_, fun t n h => ?_⟩
  · obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp ht
    obtain ⟨r, rc, gty, o, hrc, hr, hnm, hgty, -, ho, ho1⟩ := W.recCall hn
    refine ⟨gty, hgty, ?_⟩
    have hlp := hlpsR rc (List.mem_of_getElem? hr)
    have hm := hRm rc (List.mem_of_getElem? hr) vals (by rw [hlp]; exact hvl)
    rw [hty r rc o hr ho, ho1, hlp] at hm
    unfold recVal; rw [hn, ← hnm]; exact hm
  · obtain ⟨r, -, -, -, hrc, -⟩ := W.recCall h
    obtain ⟨s, hs⟩ := ConLeche.classRead_recCls_motive C.hrd t (List.mem_of_getElem? hrc)
    have hts : t < R.g.slots.length := by
      have h1 := (ConLeche.motiveSlot_count hs).1
      have h2 := ClassRead.motiveSlot_lt hs
      have h3 := motiveCount_le v.rd.slots s
      show t < v.rd.slots.length
      simp only at h2; omega
    rw [genRecIdx_idRd hts, assign_map_param hnd hvl]
    unfold recVal; rw [h]

/-! ## The prefix of the generated type -/

/-- **The generated type's first `rP` binders are the prefix's telescope**: `classGenRecTy`'s
value telescope truncated at the prefix is `openTele` of `g.pre`. -/
theorem evalTele_classGenRecTy_pre {g : ClassGen} (hg : ConLeche.ClassGenScoped g) {c : Nat}
    {T : Expr} (h : ConLeche.classGenRecTy g c = some T)
    (hmot : g.nP + (ClassRead.motiveSlot ⟨g.slots, []⟩ c).getD 0 < g.pre.length)
    (σ : Nat → V) (ρ : ConLeche.BVarIdx → V) :
    evalTele M φ σ g.pre.length ρ T = openTele M φ ρ σ 0 g.pre := by
  obtain ⟨hpl, hpre⟩ := ClassGen.prefixBinders_scoped hg hg.pre
  obtain ⟨ifs, maj, hmaj, hlen, rfl, -, -⟩ := ConLeche.classGenRecTy_spec hg h
  obtain ⟨hifs, hmajS⟩ := ClassGen.major_scoped hg (by omega) hmaj
  have hbs : ∀ (k : Nat) (nd : Expr), (g.pre ++ ifs.map g.binder ++ [maj])[k]? = some nd →
      ConLeche.ScB (0 + k) nd := by
    intro k nd hk
    rw [Nat.zero_add]
    rcases Nat.lt_or_ge k g.pre.length with h1 | h1
    · rw [List.append_assoc, List.getElem?_append_left h1] at hk
      exact hpre k nd hk
    · rw [List.append_assoc, List.getElem?_append_right h1] at hk
      rcases Nat.lt_or_ge (k - g.pre.length) ifs.length with h2 | h2
      · rw [List.getElem?_append_left (by simpa using h2), List.getElem?_map] at hk
        obtain ⟨ty, hx, hty⟩ := hifs _ _ (List.getElem?_eq_getElem h2)
        rw [List.getElem?_eq_getElem h2, hx] at hk
        simp only [Option.map_some, Option.some.injEq] at hk
        subst hk
        exact hty.mono (by omega)
      · rw [List.getElem?_append_right (by simpa using h2)] at hk
        simp only [List.length_map, List.getElem?_singleton] at hk
        split at hk
        · obtain rfl := Option.some.inj hk
          exact hmajS.mono (by omega)
        · exact nomatch hk
  have hbody : ConLeche.ScB (0 + (g.pre ++ ifs.map g.binder ++ [maj]).length)
      (Expr.mkAppN (g.motVar c) (ifs ++ [.fvar (g.pre.length + ifs.length) maj])) := by
    refine ConLeche.ScB.mkAppN (ConLeche.ScB.fvar (by simp; omega) (ConLeche.ScB.sort _ _))
      fun a ha => ?_
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
      obtain ⟨ty, hx, hty⟩ := hifs k _ (List.getElem?_eq_getElem hk)
      rw [hx]; exact ConLeche.ScB.fvar (by simp; omega) hty
    · simp only [List.mem_singleton] at ha
      subst ha
      exact ConLeche.ScB.fvar (by simp) hmajS
  have hok := closeOk_closeTelescope_of_scoped hbs hbody
  rw [List.append_assoc] at hok ⊢
  exact evalTele_closeTelescope_prefix ρ hok

/-! ## The member classes -/

/-- **The canonical parameters are the first `nP` free variables** (the generator's scoping,
`SpecWF.genScoped`). -/
theorem _root_.ConLeche.RunView.params_fvars {env env₂ : Env} {block : List ConstantInfo} {p₀ : BlockShape}
    (v : RunView env block p₀ env₂) (hSF : ConLeche.Verify.StoredFacts env)
    (R : ConLeche.GenStageRun .verified
      (mkFEnv (ConLeche.consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁)) v.p₁
      (ConLeche.blockNestedBit v.p₁ v.kinds) v.ctx.params v.st.ctorNfs.toList v.rd v.Ms block
      v.out) :
    v.ctx.params.length = v.p₁.nP ∧
      ∀ i x, v.ctx.params[i]? = some x → ∃ ty, x = Expr.fvar i ty := by
  have W := v.specWF (v.genRunAt hSF R) hSF
  refine ⟨W.genScoped.params_len.trans W.gnP, fun i x hx => ?_⟩
  obtain ⟨ty, h, -⟩ := W.genScoped.params i x hx
  exact ⟨ty, h⟩

/-- **The canonical parameters' values at a spine** are its first `nP` entries. -/
theorem _root_.ConLeche.RunView.params_eval {env env₂ : Env} {block : List ConstantInfo} {p₀ : BlockShape}
    (v : RunView env block p₀ env₂) (hSF : ConLeche.Verify.StoredFacts env)
    (R : ConLeche.GenStageRun .verified
      (mkFEnv (ConLeche.consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁)) v.p₁
      (ConLeche.blockNestedBit v.p₁ v.kinds) v.ctx.params v.st.ctorNfs.toList v.rd v.Ms block
      v.out) {xs : List V} (hxl : v.p₁.nP ≤ xs.length) (ρ : ConLeche.BVarIdx → V) :
    (v.ctx.params.take v.p₁.nP).map (eval M φ (setFs σ₀ 0 xs) ρ) = xs.take v.p₁.nP := by
  obtain ⟨hl, hv⟩ := v.params_fvars hSF R
  rw [List.take_of_length_le (by omega)]
  refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
  simp only [List.length_map] at h1
  obtain ⟨ty, hx⟩ := hv i _ (List.getElem?_eq_getElem h1)
  have hs := setFs_at xs (σ := σ₀) (i := 0) (k := i) (by simp at h2; omega)
  rw [Nat.zero_add] at hs
  rw [List.getElem_map, hx, eval_fvar, List.getElem_take, hs, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp at h2; omega)]
  simp

/-- **A class of the stage's generator, as the stage holds it.** -/
theorem _root_.ConLeche.RunView.stageCls {env env₂ : Env} {block : List ConstantInfo} {p₀ : BlockShape}
    (v : RunView env block p₀ env₂)
    (R : ConLeche.GenStageRun .verified
      (mkFEnv (ConLeche.consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁)) v.p₁
      (ConLeche.blockNestedBit v.p₁ v.kinds) v.ctx.params v.st.ctorNfs.toList v.rd v.Ms block
      v.out) {t : Nat} (ht : t < R.g.cls.length) :
    R.Ms[t]? = some (R.g.cls.getD t default) := by
  have h1 : R.g.cls = R.Ms := rfl
  rw [h1] at ht ⊢
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]; rfl

/-- **A plain block's class is a member class** (`hplainB`, read through the classes' table run). -/
theorem _root_.ConLeche.RunView.plainMember {env env₂ : Env} {block : List ConstantInfo} {p₀ : BlockShape}
    (v : RunView env block p₀ env₂)
    (R : ConLeche.GenStageRun .verified
      (mkFEnv (ConLeche.consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁)) v.p₁
      (ConLeche.blockNestedBit v.p₁ v.kinds) v.ctx.params v.st.ctorNfs.toList v.rd v.Ms block
      v.out) (hplainB : ∀ M ∈ v.Ms, M.member.isSome = true) {t : Nat}
    (ht : t < R.g.cls.length) : (R.g.cls.getD t default).member.isSome = true := by
  have hMt := v.stageCls R ht
  obtain ⟨hlN, hallN⟩ := ConLeche.classesNfs_run R.hMs
  have htl : t < v.Ms.length := by
    have := (List.getElem?_eq_some_iff.mp hMt).1; omega
  obtain ⟨nfs, hMt', -⟩ := hallN t _ (List.getElem?_eq_getElem htl)
  rw [Option.some.inj (hMt.symm.trans hMt')]
  exact hplainB v.Ms[t] (List.getElem_mem htl)

/-- **A member class is its member** at the block's levels and parameters (`SpecWF.memberCls`). -/
theorem _root_.ConLeche.RunView.memberCls {env env₂ : Env} {block : List ConstantInfo} {p₀ : BlockShape}
    (v : RunView env block p₀ env₂) (hSF : ConLeche.Verify.StoredFacts env)
    (R : ConLeche.GenStageRun .verified
      (mkFEnv (ConLeche.consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁)) v.p₁
      (ConLeche.blockNestedBit v.p₁ v.kinds) v.ctx.params v.st.ctorNfs.toList v.rd v.Ms block
      v.out)
    {t : Nat} {M : TargetMajor} (hM : R.Ms[t]? = some M) (hmem : M.member.isSome = true) :
    ∃ ms ∈ v.p₁.members, M.lvls = v.p₁.lps.map .param ∧ M.ds = v.ctx.params.take v.p₁.nP ∧
      M.nPc = v.p₁.nP ∧ M.ctors = ms.ctors ∧ ∃ i, M.member = some i ∧ v.p₁.members[i]? = some ms ∧
      M.nIdx = ms.nIdx ∧ M.ind = v.p₁.memberNames.getD i .anonymous := by
  have W := v.specWF (v.genRunAt hSF R) hSF
  have hget : R.g.cls.getD t default = M := by
    show R.Ms.getD t default = M
    rw [List.getD_eq_getElem?_getD, hM]; rfl
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hmem
  obtain ⟨ms, hms, hcls, -⟩ := W.memberCls t i (by show (R.g.cls.getD t default).member = _; rw [hget, hi])
  change R.g.cls.getD t default = _ at hcls
  rw [hget] at hcls
  subst hcls
  have hpl : R.g.params.length = v.p₁.nP := W.genScoped.params_len.trans W.gnP
  refine ⟨ms, List.mem_of_getElem? hms, rfl, ?_, rfl, rfl, i, rfl, hms, rfl, rfl⟩
  have hgp : R.g.params = v.ctx.params := rfl
  show R.g.params = v.ctx.params.take v.p₁.nP
  rw [hgp] at hpl ⊢
  exact (List.take_of_length_le (Nat.le_of_eq hpl)).symm

end ConLeche.Unique
