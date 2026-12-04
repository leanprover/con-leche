module

public import ConLeche.Unique.RunSig
import ConLeche.Verify.Inductives.CrestRes
import ConLeche.Unique.IotaRun
import ConLeche.Unique.Input
import ConLeche.Unique.Run
import ConLeche.Verify.Inductives.GenRecCons
import ConLeche.Verify.Inductives.GenRecScoped
import ConLeche.Model.Inductives.GenParamsLive
import ConLeche.Model.Inductives.GenRuleSyn
import ConLeche.Model.Inductives.GenCallCrestRun
import ConLeche.Verify.Inductives.TargetAuxFire

public section

/-!
# The run side from the run (task #643)

Step 5′: the `RunSide` facts of `RunSig.lean`, discharged from the run where they are the run's.
A plain block's classes are its members at the block's level parameters and the canonical
parameters (`SpecWF.plainCls`), so a model's carriers `rX` and constructor values `cvOf` read
the level values only at the block's level parameters: at every elimination level they are the
ones at `ℓ = 0` (`SpecWF.rX_elim`, `SpecWF.cvOf_elim`).
-/

namespace ConLeche.Unique

open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.Model
open ConLeche.SetTheory.Tower (TeleS FitsS teleNth)
open ConLeche (Env Expr Name Level ConstantInfo BlockShape TargetMajor ClassGen σ₀ ρ₀ mkFEnv)

universe u

variable {V : Type u} [SetTheory V]

variable {env env₂ : Env} {block : List ConstantInfo} {p₀ : BlockShape}

/-- **A plain block's class**: at the block's level parameters and the canonical parameters. -/
theorem _root_.ConLeche.SpecWF.plainCls (W : ConLeche.SpecWF env s)
    (hplainB : ∀ M ∈ s.g.cls, M.member.isSome = true) {t : Nat} (ht : t < s.g.cls.length) :
    (s.g.cls.getD t default).lvls = s.p.lps.map .param ∧
      (s.g.cls.getD t default).ds = s.g.params.take s.p.nP := by
  have hMt := ConLeche.BlockSpec.stageCls ht
  have hmem := ConLeche.BlockSpec.plainMember hplainB ht
  obtain ⟨-, -, hclv, hcds, -⟩ := W.memberClsAt hMt hmem
  exact ⟨hclv, hcds⟩

/-- **A plain block's class, with its former**: member `i` of the block, its index count and its
former type the member's. -/
theorem _root_.ConLeche.SpecWF.plainFormer (W : ConLeche.SpecWF env s)
    (hplainB : ∀ M ∈ s.g.cls, M.member.isSome = true) {t : Nat} (ht : t < s.g.cls.length) :
    ∃ i, i < s.p.k ∧ (s.g.cls.getD t default).member = some i ∧
      (s.g.cls.getD t default).nIdx = (blkMem s.p i).nIdx ∧
      s.g.formerTys.getD t default = (blkMem s.p i).cvT.type := by
  have hMt := ConLeche.BlockSpec.stageCls ht
  have hmem := ConLeche.BlockSpec.plainMember hplainB ht
  obtain ⟨ms, -, -, -, -, -, i, hmi, hmsi, hnI, -⟩ := W.memberClsAt hMt hmem
  have hik : i < s.p.k := (List.getElem?_eq_some_iff.mp hmsi).1
  have hbm : blkMem s.p i = ms := by
    unfold blkMem; rw [List.getD_eq_getElem?_getD, hmsi]; rfl
  have hW := W.memberCls t i
  obtain ⟨ms', hms', -, hft⟩ := hW hmi
  obtain rfl := Option.some.inj (hms'.symm.trans hmsi)
  exact ⟨i, hik, hmi, by rw [hnI, hbm], by rw [hft, hbm]⟩

/-- The recursors' level values agree with the block's on the block's level parameters. -/
theorem assign_elimVals {p : BlockShape} (hnd : (ConLeche.recLps p).Nodup) {ℓ : Nat}
    {lvals : List Nat} {n : Name} (hn : n ∈ p.lps) :
    Level.assign (ConLeche.recLps p) (elimVals p ℓ lvals) n = Level.assign p.lps lvals n := by
  unfold ConLeche.recLps elimVals at *
  split
  · rename_i hl
    simp only [hl] at hnd
    have hne : p.elim ≠ n := fun h => (List.nodup_cons.mp hnd).1 (h ▸ hn)
    simp [Level.assign, hne]
  · rfl

/-- The block's level parameters, evaluated. -/
theorem lps_eval {lps : List Name} {φ φ' : Name → Nat} (h : ∀ n ∈ lps, φ n = φ' n) :
    (lps.map Level.param).map (Level.eval φ) = (lps.map Level.param).map (Level.eval φ') := by
  simp only [List.map_map]
  exact List.map_congr_left fun n hn => by simp [Level.eval, h n hn]

/-- **The carriers read the level values only at the block's level parameters.** -/
theorem _root_.ConLeche.SpecWF.rX_elim (W : ConLeche.SpecWF env s)
    (hplainB : ∀ M ∈ s.g.cls, M.member.isSome = true) (hnd : (ConLeche.recLps s.p).Nodup)
    (M' : Name → List Nat → V) {ps : List V} (hps : ps.length = s.g.nP) {lvals : List Nat}
    (ℓ ℓ' : Nat) (t : Nat) (is : List V) :
    rX M' (Level.assign (ConLeche.recLps s.p) (elimVals s.p ℓ lvals)) s.g ps t is =
      rX M' (Level.assign (ConLeche.recLps s.p) (elimVals s.p ℓ' lvals)) s.g ps t is := by
  by_cases ht : t < s.g.cls.length
  · obtain ⟨hlv, hds⟩ := W.plainCls hplainB ht
    unfold rX
    rw [hlv, hds, W.params_eval (show s.p.nP ≤ ps.length from Nat.le_of_eq (by rw [hps, W.gnP])), W.params_eval (show s.p.nP ≤ ps.length from Nat.le_of_eq (by rw [hps, W.gnP])),
      lps_eval (φ' := Level.assign (ConLeche.recLps s.p) (elimVals s.p ℓ' lvals))
        fun n hn => (assign_elimVals hnd hn).trans (assign_elimVals hnd hn).symm]
  · have : s.g.cls.getD t default = default := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt ht)]; rfl
    unfold rX; rw [this]; rfl

/-- **The constructor values read the level values only at the block's level parameters.** -/
theorem _root_.ConLeche.SpecWF.cvOf_elim (W : ConLeche.SpecWF env s)
    (hplainB : ∀ M ∈ s.g.cls, M.member.isSome = true) (hnd : (ConLeche.recLps s.p).Nodup)
    (M' : Name → List Nat → V) {ps : List V} (hps : ps.length = s.g.nP) {lvals : List Nat}
    (ℓ ℓ' : Nat) (t j : Nat) :
    cvOf M' (Level.assign (ConLeche.recLps s.p) (elimVals s.p ℓ lvals)) s.g ps t j =
      cvOf M' (Level.assign (ConLeche.recLps s.p) (elimVals s.p ℓ' lvals)) s.g ps t j := by
  by_cases ht : t < s.g.cls.length
  · obtain ⟨hlv, hds⟩ := W.plainCls hplainB ht
    unfold cvOf
    rw [hlv, hds, W.params_eval (show s.p.nP ≤ ps.length from Nat.le_of_eq (by rw [hps, W.gnP])), W.params_eval (show s.p.nP ≤ ps.length from Nat.le_of_eq (by rw [hps, W.gnP])),
      lps_eval (φ' := Level.assign (ConLeche.recLps s.p) (elimVals s.p ℓ' lvals))
        fun n hn => (assign_elimVals hnd hn).trans (assign_elimVals hnd hn).symm]
  · have : s.g.cls.getD t default = default := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt ht)]; rfl
    unfold cvOf; rw [this]; rfl

/-- **The run's facts about a model at one level-value assignment** not yet discharged from the run
(`SpecWF.runSide` supplies the rest of `RunSide`). -/
structure RunRest (g : ClassGen) (ps : List V) (T : TSig V) (M' : Name → List Nat → V)
    (φ : Name → Nat) : Prop where
  ctorMem : ∀ t j fs, t < T.K → j < T.nC t → FitsS (ftOf M' φ g ps t j) fs →
    appList (cvOf M' φ g ps t j) fs ∈ˢ rX M' φ g ps t (resOf M' φ g ps t j fs)

/-- `instPisWith` succeeds on a long enough `∀`-telescope. -/
theorem instPisWith_isSome_of : ∀ (ds : List Expr) {F : Expr} (n : Nat),
    (F.stripPis (ds.length + n)).isSome = true → ∃ r, ConLeche.instPisWith ds F = some r
  | [], F, _, _ => ⟨F, rfl⟩
  | a :: as, .forallE A B, n, h => by
    have h' : (B.stripPis (as.length + n)).isSome = true := by
      rw [show (a :: as).length + n = (as.length + n) + 1 by simp; omega] at h
      simpa [Expr.stripPis] using h
    exact instPisWith_isSome_of as n (Expr.stripPis_instantiate1_isSome (v := a) _ 0 h')
  | _ :: as, .bvar _, _, h | _ :: as, .fvar _ _, _, h | _ :: as, .sort _, _, h
  | _ :: as, .const _ _, _, h | _ :: as, .app _ _, _, h | _ :: as, .lam _ _, _, h
  | _ :: as, .letE _ _ _, _, h | _ :: as, .lit _, _, h | _ :: as, .proj _ _ _, _, h => by
    rw [List.length_cons, Nat.add_right_comm] at h
    simp [Expr.stripPis] at h

/-- **A plain class's index telescope at the parameters** is its member's former telescope past
the parameters, read at the parameters' values. -/
theorem _root_.ConLeche.SpecWF.clsTy_eval (W : ConLeche.SpecWF env s)
    (hplainB : ∀ M ∈ s.g.cls, M.member.isSome = true)
    {ps : List V} (hps : ps.length = s.g.nP) {t : Nat} (ht : t < s.g.cls.length) :
    ∃ i, i < s.p.k ∧ (s.g.cls.getD t default).member = some i ∧
      (s.g.cls.getD t default).nIdx = (blkMem s.p i).nIdx ∧
      ∀ (M : Name → List Nat → V) (φ : Name → Nat),
        (evalTele M φ (setFs σ₀ 0 ps) (s.g.cls.getD t default).nIdx ρ₀ (clsTy s.g t) : TeleS V _) =
          evalTele M φ σ₀ _ (pushList ps ρ₀) (piBody s.p.nP (blkMem s.p i).cvT.type) := by
  obtain ⟨-, hds⟩ := W.plainCls hplainB ht
  obtain ⟨i, hik, hmi, hnI, hF⟩ := W.plainFormer hplainB ht
  have hFF := W.formerFacts hik
  obtain ⟨-, hfv, -, -, ⟨u, bs, hst, -⟩⟩ := hFF
  obtain ⟨hpl, hpv⟩ := W.params_fvars
  have hdl : (s.g.params.take s.p.nP).length = s.p.nP := by simp [hpl]
  have hdb : ∀ a ∈ s.g.params.take s.p.nP, a.looseBVarsBounded 0 = true := fun a ha => by
    obtain ⟨k, hk⟩ := List.getElem?_of_mem (List.mem_of_mem_take ha)
    obtain ⟨ty, rfl⟩ := hpv k a hk
    rfl
  have hstr : ((blkMem s.p i).cvT.type.stripPis
      ((s.g.params.take s.p.nP).length + (s.g.cls.getD t default).nIdx)).isSome = true := by
    rw [hdl, hnI, hst]; rfl
  obtain ⟨r, hr⟩ := instPisWith_isSome_of _ _ hstr
  have hc : clsTy s.g t = r := by unfold clsTy; rw [hds, hF, hr]; rfl
  have hpl' : s.p.nP ≤ ps.length := Nat.le_of_eq (by rw [hps, W.gnP])
  refine ⟨i, hik, hmi, hnI, fun M φ => ?_⟩
  rw [hc, (ConLeche.Sem.evalTele_instPisWith (setFs σ₀ 0 ps) _ ρ₀ _ hr hdb hstr).1,
    W.params_eval hpl', List.take_of_length_le (Nat.le_of_eq (by rw [hps, W.gnP])), hdl,
    evalTele_fvar_irrel _ σ₀ _ _ (hasFvar_piBody _ hfv)]

/-- **A plain class's index telescope at the parameters** is read alike in two models agreeing
on the pre-block environment, at two level-value assignments agreeing on the block's level
parameters. -/
theorem _root_.ConLeche.SpecWF.clsTy_tele (W : ConLeche.SpecWF env s)
    (hplainB : ∀ M ∈ s.g.cls, M.member.isSome = true) {M M' : Name → List Nat → V}
    (hag : AgreeOn env M M') {φ φ' : Name → Nat} (hφ : ∀ n ∈ s.p.lps, φ n = φ' n)
    {ps : List V} (hps : ps.length = s.g.nP) {t : Nat} (ht : t < s.g.cls.length) :
    (evalTele M φ (setFs σ₀ 0 ps) (s.g.cls.getD t default).nIdx ρ₀ (clsTy s.g t) : TeleS V _) =
      evalTele M' φ' (setFs σ₀ 0 ps) _ ρ₀ (clsTy s.g t) := by
  obtain ⟨i, hik, -, -, key⟩ := W.clsTy_eval hplainB hps ht
  have hFF := W.formerFacts hik
  obtain ⟨hres, -, -, hlpd, -⟩ := hFF
  rw [key, key, evalTele_congr_M hag _ _ (piBody_constsResolve _ hres),
    evalTele_congr_φ hφ _ _ (piBody_allLevelParamsDefined _ hlpd)]

/-- **The parameters fit the generated prefix in a model** when they fit the block's parameter
telescope (the first former's, the run's datum's `params`) in a model agreeing on the pre-block
environment, at level values agreeing on the block's level parameters. -/
theorem _root_.ConLeche.SpecWF.params_side (W : ConLeche.SpecWF env s)
    {M M' : Name → List Nat → V}
    (hag : AgreeOn env M M') {φ φ' : Name → Nat} (hφ : ∀ n ∈ s.p.lps, φ n = φ' n)
    {ps : List V} (hpf : FitsS (evalTele M φ σ₀ s.p.nP ρ₀ (blkMem s.p 0).cvT.type) ps) :
    ∀ k, k < s.g.nP → ps.getD k empty ∈ˢ eval M' φ' (setFs σ₀ 0 ps) ρ₀ (s.g.pre.getD k default) := by
  obtain ⟨rest, hop⟩ := W.params
  replace hop : ConLeche.openPisAtFvars s.p.nP (blkMem s.p 0).cvT.type 0 =
    some (s.g.params, rest) := hop
  generalize hp : s.g.params = fvsP at hop
  have hFF := W.formerFacts W.hk
  obtain ⟨hres, hfv, -, hlpd, -⟩ := hFF
  rw [evalTele_congr_M hag _ _ hres, evalTele_congr_φ hφ _ _ hlpd] at hpf
  obtain ⟨hlen, hheq, -⟩ := openTele_openPisAtFvars (M := M') (φ := φ') ρ₀ s.p.nP σ₀ hop
    (fvarsBelow_zero_of_hasFvar hfv)
  have h2 := (FitsS_of_heq (by simpa using hlen) hheq ps).mpr hpf
  have hsc : ∀ (k : Nat) (b : Expr), (fvsP.map Expr.fvarTypeD)[k]? = some b →
      Expr.fvarsBelow (0 + k) b := by
    intro k b hb
    rw [List.getElem?_map] at hb
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hb
    obtain ⟨ty, rfl, hty⟩ := (W.genScoped).params k x (by rw [hp]; exact hx)
    rw [Nat.zero_add]; exact hty.1.fvarsBelow
  have hmem := FitsS_openTele_mem ρ₀ _ hsc h2
  obtain ⟨slotBs, hpre⟩ := ConLeche.Model.ClassGen.pre_params (W.genScoped)
  have hpsl : ps.length = fvsP.length := by
    have := FitsS.length_eq h2; simpa using this
  intro k hk
  have hkl : k < fvsP.length := by rw [hlen, ← W.gnP]; exact hk
  rw [hpre, hp, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simpa using hkl),
    List.getElem?_eq_getElem (by omega : k < ps.length)]
  exact hmem k _ _ (List.getElem?_eq_getElem _) (by simp [hkl])

/-! ## The `ih` majors -/

/-- `recOf` picks the fields at the recursive positions. -/
theorem recOf_eq_filter : ∀ (ks : List Bool) (fs : List V),
    recOf ks fs = ((List.range ks.length).filter (fun i => ks.getD i false)).map
      (fun i => fs.getD i empty)
  | [], _ => rfl
  | b :: ks, fs => by
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map]
    have ih := recOf_eq_filter ks fs.tail
    have hc : ((fun i => (b :: ks).getD i false) ∘ Nat.succ) = fun i => ks.getD i false := rfl
    have hf : (fun i => fs.getD i empty) ∘ Nat.succ = fun i => fs.tail.getD i empty := by
      funext i; cases fs <;> simp
    cases b <;> simp only [recOf, List.getD_cons_zero, Bool.false_eq_true, ite_false, ite_true,
      List.map_cons, List.map_map, hc, hf, ih] <;> cases fs <;> rfl

theorem filterMap_congr_mem {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.filterMap_cons, List.filterMap_cons, h a List.mem_cons_self,
      filterMap_congr_mem fun b hb => h b (List.mem_cons_of_mem a hb)]

/-- The recursive positions of a constructor are its `recs`' field positions. -/
theorem recs_fst (x : ClassCtor) :
    x.recs.map (·.1) = (List.range (kindsB x).length).filter (fun i => (kindsB x).getD i false) := by
  unfold ClassCtor.recs
  rw [kindsB_length, List.map_filterMap, ← List.filterMap_eq_filter]
  refine filterMap_congr_mem fun i hi => ?_
  have hi' : i < x.nF := List.mem_range.mp hi
  simp only [kindsB, List.getD_eq_getElem?_getD, List.getElem?_map]
  split <;> simp_all [Option.guard]

/-- **The `r`-th recursive field** of the fields `fs`. -/
theorem recOf_getD (x : ClassCtor) (fs : List V) {r : Nat} (hr : r < x.recs.length) :
    (recOf (kindsB x) fs).getD r empty = fs.getD (x.recs.getD r default).1 empty := by
  rw [recOf_eq_filter, ← recs_fst, List.map_map, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr]

/-- **The `ih` majors are the recursive fields applied** (`RunSide.ihX`), from the layout: every
constructor has a generated rule, so its declared telescope opens at the rule prefix. -/
theorem ihX_of_layout {g : ClassGen} {ps : List V} {M₀ : Name → List Nat → V} {φ₀ : Name → Nat}
    {rof : Nat → Option Name} {rlvls : List Level}
    (L : Layout g (runTSig M₀ φ₀ g ps).sig rof rlvls) (hpsl : ps.length = g.nP)
    (M' : Name → List Nat → V) (φ : Name → Nat) :
    ∀ t j fs, t < (runTSig M₀ φ₀ g ps).K → j < (runTSig M₀ φ₀ g ps).nC t →
      FitsS (ftOf M' φ g ps t j) fs →
      ∀ r (h : r < (genIhd M' φ g (idRd g) (xs0 g ps) t j fs).length) a,
        FitsS (genIhd M' φ g (idRd g) (xs0 g ps) t j fs)[r].tele a →
        (genIhd M' φ g (idRd g) (xs0 g ps) t j fs)[r].x a =
          appList ((recOf ((runTSig M₀ φ₀ g ps).ks t j) fs).getD r empty) a := by
  intro t j fs ht hj hfs r hr a ha
  obtain ⟨rhs, hrule⟩ := L.rule t ht j hj
  obtain ⟨s, fvs, res, ws, ihs, -, -, hop, -⟩ := classGenRule_spec hrule
  have hfl := hfs.length_eq
  have hxl : (xs0 g ps).length = g.pre.length := by
    unfold xs0
    rw [ConLeche.ClassGen.prefixBinders_length L.hg.pre, L.hg.params_len]
    simp [hpsl]
  have hrl : r < (ctorAt g t j).recs.length := by simpa [genIhd, ctorAt] using hr
  rw [genIhdS_x (rd := idRd g) rfl hop hxl hfl (List.getElem?_eq_getElem hrl)
    (List.getElem?_eq_getElem hr) a ha.length_eq]
  show _ = appList ((recOf (kindsB (ctorAt g t j)) fs).getD r empty) a
  rw [recOf_getD _ _ hrl, List.getD_eq_getElem?_getD (l := (ctorAt g t j).recs),
    List.getElem?_eq_getElem hrl]
  rfl

/-- **`RunSide` from the run**: the carriers and constructor values at elimination level `0`
serve every level; the index telescopes and the parameters' fit are the pre-block model's. -/
theorem _root_.ConLeche.SpecWF.runSide (W : ConLeche.SpecWF env s)
    (hplainB : ∀ M ∈ s.g.cls, M.member.isSome = true)
    (hnd : (ConLeche.recLps s.p).Nodup) {M₀ M' : Name → List Nat → V} (hag : AgreeOn env M₀ M')
    {ps : List V} (hps : ps.length = s.g.nP) {lvals : List Nat}
    (hpf : FitsS (evalTele M₀ (Level.assign (ConLeche.recLps s.p) (elimVals s.p 0 lvals)) σ₀
      s.p.nP ρ₀ (blkMem s.p 0).cvT.type) ps) {ℓ : Nat}
    {rof : Nat → Option Name} {rlvls : List Level}
    (L : Layout s.g (runTSig M₀ (Level.assign (ConLeche.recLps s.p) (elimVals s.p 0 lvals))
      s.g ps).sig rof rlvls)
    (hR : RunRest s.g ps (runTSig M₀ (Level.assign (ConLeche.recLps s.p) (elimVals s.p 0 lvals))
      s.g ps) M' (Level.assign (ConLeche.recLps s.p) (elimVals s.p ℓ lvals)))
    (hX : ∀ t, t < s.g.cls.length → ∀ i, FitsS ((runTSig M₀
        (Level.assign (ConLeche.recLps s.p) (elimVals s.p 0 lvals)) s.g ps).IT t) i → IsTy
      (rX M' (Level.assign (ConLeche.recLps s.p) (elimVals s.p 0 lvals)) s.g ps t i)) :
    RunSide s.g ps (runTSig M₀ (Level.assign (ConLeche.recLps s.p) (elimVals s.p 0 lvals)) s.g ps)
      M' (Level.assign (ConLeche.recLps s.p) (elimVals s.p ℓ lvals))
      (rX M' (Level.assign (ConLeche.recLps s.p) (elimVals s.p 0 lvals)) s.g ps)
      (cvOf M' (Level.assign (ConLeche.recLps s.p) (elimVals s.p 0 lvals)) s.g ps) where
  IT t i ht := by
    show FitsS (evalTele M₀ (Level.assign (ConLeche.recLps s.p) (elimVals s.p 0 lvals))
      (setFs σ₀ 0 ps) (s.g.cls.getD t default).nIdx ρ₀ (clsTy s.g t)) i ↔ _
    rw [W.clsTy_tele hplainB hag (φ' := Level.assign (ConLeche.recLps s.p) (elimVals s.p ℓ lvals))
      (fun n hn => (assign_elimVals hnd hn).trans (assign_elimVals hnd hn).symm) hps ht]
  ihX := ihX_of_layout L hps M' _
  ctorMem t j fs ht hj hfs := by
    rw [W.cvOf_elim hplainB hnd M' hps 0 ℓ, W.rX_elim hplainB hnd M' hps 0 ℓ]
    exact hR.ctorMem t j fs ht hj hfs
  carrier t is := W.rX_elim hplainB hnd M' hps 0 ℓ t is
  cvEq t j := W.cvOf_elim hplainB hnd M' hps ℓ 0 t j
  Xty := hX
  params := W.params_side hag
    (fun n hn => (assign_elimVals hnd hn).trans (assign_elimVals hnd hn).symm) hpf

end ConLeche.Unique
