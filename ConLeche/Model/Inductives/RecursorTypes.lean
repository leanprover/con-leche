module

public import ConLeche.Model.Inductives.HeadContext
import ConLeche.Model.Capstone
import ConLeche.Verify.Cached.Scoped
import ConLeche.Verify.CheckerF
import ConLeche.Verify.Extend.Inversions
import ConLeche.Verify.BridgeWfImp
import ConLeche.Verify.Inductives.RecStage
import ConLeche.Verify.Cached.BlockRunC
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.Inductives.RunInversions

public section

/-!
# The recursors' types and the block's lfp record

Each stored recursor's checked type is definitionally equal to the generated one, so in the
final model it reads as the generated type, where the `Elimination`'s recursor lies
(`Stored.recType`).  `bareEnv` is the environment the stored rules are compared in: the
constructors' environment with each recursor pushed with its generated type and no rules;
`Stored.bareContext` gives it a model, which `Stored.fireLaw` uses for the rules' laws.  `Stored.record`
collects the block's lfp record (`LfpOk`) from the lfp clause and the facts about the stored
formers and constructors.
-/

namespace ConLeche.Model

variable {lim : Nat}
open Sem SetModel SetTheory Tower

universe w

/-- Pushing the bare recursors is a push of rule-free recursor records. -/
theorem consBlockRecsBare_layout (p : BlockShape) (d : Nat) (xs : List (ConstantVal × Nat))
    (base : Env) :
    ∃ cs : List ConstantInfo, consBlockRecsBare p d xs base = base.pushDelta cs [] ∧
      cs.map ConstantInfo.name = xs.map (·.1.name) ∧
      ∀ ci ∈ cs, ∃ x ∈ xs, ∃ mi rp, ci = .recInfo x.1 mi rp false [] := by
  induction xs generalizing d base with
  | nil => exact ⟨[], rfl, rfl, fun _ h => nomatch h⟩
  | cons x xs ih =>
    let c := ConstantInfo.recInfo x.1 (p.majorIdxAt d) (p.rulePrefixAt d) false []
    have ⟨cs, layout, names, entry⟩ := ih (d + 1) (base.consC c)
    refine ⟨c :: cs, layout.trans ?_, congrArg (c.name :: ·) names, fun ci hc => ?_⟩
    · simp [Env.pushDelta]
    rcases List.mem_cons.mp hc with rfl | h
    · exact ⟨x, List.mem_cons_self, _, _, rfl⟩
    have ⟨y, hy, eq⟩ := entry _ h
    exact ⟨y, List.mem_cons_of_mem _ hy, eq⟩

end ConLeche.Model

namespace ConLeche.Model.IndSig
open Sem SetModel SetTheory Tower

universe w
variable {V : Type w} [SetTheory V] {env env₂ : Env} {block : List ConstantInfo}

section

variable {raw : BlockShape} (I : IndSig lim env block raw env₂)

/-- The record `env₂` stores for the recursor `r`. -/
@[expose] def recInfo (r : RecShape) : ConstantInfo :=
  .recInfo r.cvR r.mI r.rP r.isK (r.rules.map ({ · with fire := recFire I.p r }))

theorem memRec {r : RecShape} {rs : List RecShape} (hr : r ∈ rs) :
    I.recInfo r ∈ blockRecs I.p rs := by
  induction rs with
  | nil => exact nomatch hr
  | cons a rs ih =>
    rcases List.mem_cons.mp hr with rfl | h
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (ih h)

/-- A block recursor's stored type passed the constant check at the constructors'
environment. -/
theorem checkedRec {r : RecShape} (hr : r ∈ I.p.recs) :
    checkConstantVal (pureOps (.verified lim)) I.headEnv r.cvR = .ok () := by
  have h := Cached.classStreamRecs_checked I.gen.hcvRis _ hr
  rw [checkConstantValF_eq] at h
  exact h

variable {I} (S : I.Stored) (m : EnvModel V env)
include S

/-- The final model values the stored recursor `i` as the `Elimination`'s recursor. -/
theorem Stored.recValue (R : I.Elimination V) (i : Fin I.p.recs.length)
    {r : RecShape} (hr : I.p.recs[i.val]? = some r) (ls : List Nat) :
    R.values m.M r.cvR.name ls = R.recursor i ls := by
  have mem : I.recInfo r ∈ blockConstants I.p :=
    List.mem_append_right _ (I.memRec (List.mem_of_getElem? hr))
  have hf : env₂.find? r.cvR.name = some (I.recInfo r) := S.find mem
  have fresh : env.find? r.cvR.name = none := S.fresh.2 _ (List.mem_map_of_mem mem)
  have nd := targetRecPins_nodupR I.gen.pins
  have idx := nd.idxOf_getElem i.val (by rw [List.length_map]; exact i.isLt)
  have eq := (List.getElem?_eq_some_iff.mp hr).2
  rw [List.getElem_map, eq] at idx
  simp [Elimination.values, fresh, hf, recInfo, interpret, idx, i.isLt]

/-- A stored recursor's type is well denoted in the final model and has the value of the
generated type in `heads`. -/
theorem Stored.recRead (b : EnvModel V I.headEnv) (hb : b.M = I.heads m.M)
    (R : I.Elimination V) {i : Nat} {r : RecShape} {cv : ConstantVal}
    (hr : I.p.recs[i]? = some r) (hc : I.gen.cvGs[i]? = some cv)
    (ok : classConstOk (pureOps (.verified lim)) (mkFEnv I.headEnv) cv = .ok ()) (ψ : Name → Nat) :
    WellDenotedTy (R.values m.M) ψ σ₀ ρ₀ r.cvR.type ∧
    evalS (R.values m.M) ψ r.cvR.type = evalS (I.heads m.M) ψ cv.type := by
  have cmp := classStreamComparison I.gen.hcvRis I.gen.hcvGs hr hc
  rw [pureOps_isDefEq] at cmp
  have ck := I.checkedRec (List.mem_of_getElem? hr)
  have ⟨_, _, bs, fs, _, _, _, cs, _⟩ := checkConstantVal_inv ck
  have ⟨_, _, bg, fg, _, cg, _, _, inf, sort⟩ := classConstOk_inv ok
  have claims := harvestClaims (lim := lim) b.normalize b.normalize_offBase ψ
  have wd := checkedType b.normalize b.normalize_offBase ck ψ
  have ⟨wg, tg⟩ := sortRow claims b.wf inf sort fg bg
  have eq := claims.defeq cmp (frame0_of_closed fs bs) (frame0_of_closed fg bg)
    σ₀ (fvarsOk_of_nil (Expr.fvarLeaves_eq_nil_of_not_hasFvar fs))
    (fvarsOk_of_nil (Expr.fvarLeaves_eq_nil_of_not_hasFvar fg)) wd.1 wg wd.2.ne_pt
      (IsTy_of_mem_univ tg).ne_pt
  have ag : AgreeOn I.headEnv b.normalize.M (I.heads m.M) := by
    intro n hn
    rw [← b.normalize_agree n hn, hb]
  have ext : AgreeOn I.headEnv b.normalize.M (R.values m.M) :=
    fun n hn => (ag n hn).trans (S.headsAgree m R n hn)
  refine ⟨⟨(WD_congr_M ext ρ₀ cs).mp wd.1, ?_⟩, ?_⟩
  · rw [← eval_congr_M ext ρ₀ cs]; exact wd.2
  unfold evalS
  rw [← eval_congr_M ext ρ₀ cs, ← eval_congr_M ag ρ₀ cg]
  exact eq

/-- **A stored recursor has its type** (`ConstTy`) in the final model. -/
theorem Stored.recType (b : EnvModel V I.headEnv) (hb : b.M = I.heads m.M)
    (scope : ClassGenScoped I.gen.g)
    (sound : ∀ ls xs, FitsS (I.recPrefix m.M ls) xs → (I.algebra m.M ls xs).Sound)
    {r : RecShape} (hr : r ∈ I.p.recs) :
    ConstTy ((I.elimination m.M sound).values m.M) (I.recInfo r) := by
  let R := I.elimination m.M sound
  have ⟨k, hk⟩ := List.getElem?_of_mem hr
  let i : Fin I.p.recs.length := ⟨k, (List.getElem?_eq_some_iff.mp hk).1⟩
  have lt : k < I.out.length := by rw [I.gen.out_length]; exact i.isLt
  have ⟨rc, c, G, rhs, hrc, hcls, hcv, ho, gen, _, _, ok, _⟩ := I.gen.out_at lt
  have levels : rc.cvR.levelParams = recLps I.p := I.gen.lps_eq _ (List.mem_of_getElem? ho)
  have ec := Option.some.inj (hcls.symm.trans (R.layout i))
  have er := Option.some.inj (hrc.symm.trans hk)
  subst rc c
  intro ls _
  change WellDenotedTy (R.values m.M) (Level.assign r.cvR.levelParams ls) σ₀ ρ₀ r.cvR.type ∧
    R.values m.M r.cvR.name ls ∈ˢ evalS (R.values m.M) (Level.assign r.cvR.levelParams ls) r.cvR.type
  rw [levels, S.recValue m R i hk]
  have ⟨wd, eq⟩ := S.recRead m b hb R hk hcv ok (I.recAssign ls)
  refine ⟨wd, ?_⟩
  change _ ∈ˢ evalS _ (I.recAssign ls) _
  rw [eq, evalGenerated scope (R.position i) gen]
  exact R.recMem i ls

end

section

variable {raw : BlockShape} (I : IndSig lim env block raw env₂)

/-- **The environment the stored rules are compared in**: the constructors' environment with
each recursor pushed with its generated type and no rules. -/
@[expose] def bareEnv := consBlockRecsBare I.p 0 (I.out.map fun t => (t.1, t.2.1.nIdx)) I.headEnv

/-- The generator's environment for the rule comparison is `bareEnv`. -/
theorem bareEq :
    classFeR I.p I.gen.Ms I.gen.cvGs I.gen.rd.recCls (mkFEnv I.headEnv) = mkFEnv I.bareEnv := by
  unfold classFeR bareEnv
  rw [consBlockRecsBareF_mkFEnv]
  refine congrArg (fun cs => mkFEnv (consBlockRecsBare I.p 0 cs I.headEnv)) (List.ext_getElem? fun i => ?_)
  by_cases hi : i < I.out.length
  · have ⟨r, c, G, _, _, hcls, hcv, ho, _⟩ := I.gen.out_at hi
    have z : (I.gen.cvGs.zip I.gen.rd.recCls)[i]? = some ({r.cvR with type := G}, c) :=
      List.getElem?_zip_eq_some.mpr ⟨hcv, hcls⟩
    rw [List.getElem?_map, z, List.getElem?_map, ho]
    rfl
  have hn : I.gen.cvGs.length ≤ i := by
    rw [(classRecTysOk_run I.gen.hcvGs).1, ← I.gen.out_length]
    exact Nat.le_of_not_lt hi
  rw [List.getElem?_eq_none (by rw [List.length_map, List.length_zip]; omega),
    List.getElem?_eq_none (by rw [List.length_map]; omega)]

theorem outChecked {o : ConstantVal × TargetMajor × List Expr} (h : o ∈ I.out) :
    classConstOk (pureOps (.verified lim)) (mkFEnv I.headEnv) o.1 = .ok () := by
  have ⟨i, hi⟩ := List.getElem?_of_mem h
  have ⟨_, _, _, _, _, _, _, ho, _, _, _, check, _⟩ :=
    I.gen.out_at (List.getElem?_eq_some_iff.mp hi).1
  rw [Option.some.inj (hi.symm.trans ho)]
  exact check

/-- `bareEnv` is well-formed. -/
theorem bareWF (wf : EnvWF I.headEnv) : EnvWF I.bareEnv := by
  refine Cached.envWF_consBlockRecsBare wf ?_ ?_
  · intro c hc
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hc
    exact classConstOk_typeWF (I.outChecked ho)
  intro c hc
  obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hc
  exact classConstOk_litShapeAt (I.outChecked ho)

variable {I} (S : I.Stored) (m : EnvModel V env)
include S

/-- A recursor with its generated type and no rules has its type in the final model. -/
theorem Stored.generatedType (b : EnvModel V I.headEnv) (hb : b.M = I.heads m.M)
    (scope : ClassGenScoped I.gen.g)
    (sound : ∀ ls xs, FitsS (I.recPrefix m.M ls) xs → (I.algebra m.M ls xs).Sound)
    {o : ConstantVal × TargetMajor × List Expr} (ho : o ∈ I.out) (mi rp : Nat) :
    ConstTy ((I.elimination m.M sound).values m.M) (.recInfo o.1 mi rp false []) := by
  let R := I.elimination m.M sound
  have ⟨k, hk⟩ := List.getElem?_of_mem ho
  have ⟨rc, _, G, _, hr, _, hcv, he, _, _, _, ok, _⟩ :=
    I.gen.out_at (List.getElem?_eq_some_iff.mp hk).1
  have eq := Option.some.inj (hk.symm.trans he)
  subst o
  intro ls hl
  let ψ := Level.assign rc.cvR.levelParams ls
  have ⟨_, mem⟩ := S.recType m b hb scope sound (List.mem_of_getElem? hr) ls hl
  have cmp := (S.recRead m b hb R hr hcv ok ψ).2
  have ⟨_, _, bound, fv, _, cr, _, _, inf, sort⟩ := classConstOk_inv ok
  have ⟨wd, ht⟩ := sortRow (harvestClaims (lim := lim) b.normalize b.normalize_offBase ψ) b.wf inf sort fv bound
  have ag : AgreeOn I.headEnv b.normalize.M (R.values m.M) := by
    intro n hn
    rw [← b.normalize_agree n hn, hb, S.headsAgree m R n hn]
  change WellDenotedTy (R.values m.M) ψ σ₀ ρ₀ G ∧ R.values m.M rc.cvR.name ls ∈ˢ evalS (R.values m.M) ψ G
  refine ⟨⟨(WD_congr_M ag ρ₀ cr).mp wd, ?_⟩, ?_⟩
  · rw [← eval_congr_M ag ρ₀ cr]
    exact IsTy_of_mem_univ ht
  change R.values m.M rc.cvR.name ls ∈ˢ evalS (R.values m.M) ψ rc.cvR.type at mem
  rw [cmp] at mem
  unfold evalS
  rw [← eval_congr_M (S.headsAgree m R) ρ₀ cr]
  exact mem

/-- **`bareEnv` has a model** valued by the final model, given the types of the block's
constants. -/
theorem Stored.bareContext (b : EnvModel V I.headEnv) (hb : b.M = I.heads m.M)
    (scope : ClassGenScoped I.gen.g)
    (sound : ∀ ls xs, FitsS (I.recPrefix m.M ls) xs → (I.algebra m.M ls xs).Sound)
    (types : ∀ ci, I.Entry ci → ConstTy ((I.elimination m.M sound).values m.M) ci) :
    ∃ a : EnvModel V I.bareEnv, a.M = (I.elimination m.M sound).values m.M := by
  let R := I.elimination m.M sound
  have ⟨cs, layout, names, entry⟩ := consBlockRecsBare_layout I.p 0
      (I.out.map fun t => (t.1, t.2.1.nIdx)) I.headEnv
  have eq : I.bareEnv = env.pushDelta (I.headList ++ cs) [] := by
    unfold bareEnv
    rw [layout, I.headLayout]
    simp [Env.pushDelta]
  have sub : ((I.headList ++ cs).map ConstantInfo.name).Sublist
      ((blockConstants I.p).map ConstantInfo.name) := by
    change List.Sublist _ ((I.headList ++ blockRecs I.p I.p.recs).map ConstantInfo.name)
    rw [List.map_append, List.map_append, names, List.map_map, blockRecs_names, ← I.gen.names_eq]
    exact List.Sublist.refl _
  suffices ∀ ci ∈ I.headList ++ cs, BeforeRules (R.values m.M) ci by
    have ⟨a, ha, _⟩ := S.prefixModel m (R.agree m.M) (I.bareWF b.wf) eq sub this
    exact ⟨a, ha⟩
  intro ci h
  rcases List.mem_append.mp h with h | h
  · have e := I.entry_of_mem (I.headSub.subset h)
    refine ⟨e.data, types _ e, R.arity m.M S e, ?_⟩
    rcases List.mem_append.mp h with h | h
    · obtain ⟨i, rfl⟩ := I.formerEntry h
      exact fun _ _ _ _ _ e => nomatch e
    obtain ⟨i, j, rfl⟩ := I.ctorEntryOf h
    exact fun _ _ _ _ _ e => nomatch e
  obtain ⟨x, hx, mi, rp, rfl⟩ := entry ci h
  obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hx
  refine ⟨.recursor, S.generatedType m b hb scope sound ho mi rp,
    (fun _ _ _ _ e => nomatch e), ?_⟩
  intro _ _ _ _ _ e
  exact (ConstantInfo.recInfo.inj e).2.2.2.2.symm

end

section

variable {raw : BlockShape} {I : IndSig lim env block raw env₂}

/-- **The block's lfp record** (`LfpOk`) at `env₂`, in any model `N` that agrees with `m` on
`env` and with `heads` on the formers' environment and realizes the block, given the datum is
well-formed (`Positive`). -/
theorem Stored.record (S : I.Stored) (m : EnvModel V env) (off : OffBase env m.M)
    (a : EnvModel V I.E) (pos : Positive (I.datum m.M)) {N : Name → List Nat → V}
    (agree : AgreeOn env m.M N) (ext : AgreeOn I.E (I.heads m.M) N) (r : I.Realizes m.M N) :
    LfpOk env₂ N (I.datum m.M) := by
  let D := I.datum m.M
  have ctorReads : LfpCtorReads env₂ N D := by
    refine ⟨List.length_map _, ?_⟩
    intro c hc j hj
    let i : Fin I.p.members.length := ⟨c, hc⟩
    rw [I.ctorCount m.M i] at hj
    let k : Fin I.p.members[i.val].ctors.length := ⟨j, hj⟩
    let C := I.ctor i k
    refine ⟨_, _, S.ctorAt (M := m.M) i k, ?_, ?_, ?_, C.abstracted, ?_, C.closed, ?_⟩
    · rw [I.entry_eq i k]
      exact (checkConstantVal_typeWF C.run.1.2).1
    · rw [I.entry_eq i k]
      exact C.levels
    · intro ψ ps hp _
      exact (S.domains m off ext i k ψ).2.fitsS_iff.mpr hp
    · rw [I.entry_eq i k, C.levels]
      exact C.canon
    · have ⟨strip, args, body⟩ := I.crest i k
      refine ⟨strip, ⟨_, args, body, fun ψ ps hs fs _ => ?_⟩, fun ψ ps hs hp _ _ => ?_⟩
      · have eq := (I.readBody m a agree i k ψ ps hs).2 fs
        rw [body, Expr.getAppArgs_mkAppN] at eq
        exact eq
      · have ⟨eq, idx⟩ := I.readBody m a agree i k ψ ps hs
        refine ⟨?_, fun fs _ => ?_⟩
        · exact eq.symm ▸ TeleEq.refl _
        rw [idx fs]
        exact I.crestApp body ψ ps hs fs hp.length_eq
  have ctorResult : LfpCtorRes env₂ N D := by
    refine ⟨S.ctorPars m off ext, ?_⟩
    intro c hc j hj cv t hf ψ ps fs hp fits
    let i : Fin I.p.members.length := ⟨c, hc⟩
    rw [I.ctorCount m.M i] at hj
    let k : Fin I.p.members[i.val].ctors.length := ⟨j, hj⟩
    have eq := Option.some.inj (hf.symm.trans (S.ctorAt (M := m.M) i k))
    have ec := (ConstantInfo.ctorInfo.inj eq).1
    subst cv
    exact ((decode m a agree (r.applied hp) i k hp).2 fs fits.length_eq).1
  exact ⟨I.clause _ _ pos r, S.present m.M, S.reads m off agree, ctorReads, S.capsOk m, ctorResult⟩

end

end ConLeche.Model.IndSig
