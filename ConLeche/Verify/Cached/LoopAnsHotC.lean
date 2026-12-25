module

public import ConLeche.Verify.Cached.LoopAnsRunC
public import ConLeche.Verify.Cached.LoopAnsNatC
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.ExceptBind
import ConLeche.Verify.Cached.LoopIotaC
import ConLeche.Verify.Cached.LoopCoreC

public section

/-!
# The loops answer at every term that stops

The induction, once a recursor is specialised: on the progress of the instance (`Stops.acc`), and
within `whnfCore`'s loop on the depth of the head.
-/

namespace ConLeche.Cached

open ConLeche Expr Std.WP
open scoped Lean.Order
open Lean.Order (PartialOrder.rel_refl)

variable {lim : Nat} {eager : Bool} {env : Env} {G : CoreFns} {r₀ : CoreFnsC} {d : Nat}

/-- What is known of the constructor applications, at all that `z` leads to. -/
@[expose] def LeafAns (lim : Nat) (eager : Bool) (env : Env) (r₀ : CoreFnsC) (d : Nat) (z : Expr) : Prop :=
  ∀ z₁, Reach (.verified lim) eager env d z z₁ → LoopEnv env → ¬ Leaf env z₁ →
    ∀ M, Leaf env M → WAns lim eager env r₀ d M

theorem projInLoop_ans (C : Ctx lim eager env G r₀) {sn : Name} {i : Nat} {pe z : Expr} {σ args : List Expr}
    {s : CState} (hs : CSOK (.verified lim) eager env s) (hh : Hot s) (he : LTm s.loops.specs d (.proj sn i pe))
    (hz : Inst lim eager env d s σ (.proj sn i pe) args z) (hL : Local G (.verified lim) eager env d z) :
    Ans (projInLoopI .verified (mkFEnv env) r₀ d sn i pe) s := by
  have hE := hs.loops.lits hh
  have hpe : LTm s.loops.specs d pe := ⟨he.ok, by
    have := he.ws; simpa [unspec, unspecL, mkAppN, WScoped] using this⟩
  rw [projInLoopI.eq_def]
  refine (foldProjM_ansIx hs.loops.ix).ans.bind fun o s₁ h₁ => ?_
  obtain ⟨hst₁, -⟩ := foldProjM_run hs hE hpe.ok h₁
  cases o with
  | some _ => exact .pure _ _
  | none =>
    have hbd : (Expr.proj sn i (unspec s.loops.specs pe)).looseBVarsBounded σ.length = true := hz.bd
    have hip : Inst lim eager env d s σ pe [] _ := ⟨hz.closing, by simpa [looseBVarsBounded] using hbd, by simp [InstArgs], rfl⟩
    obtain ⟨σ₁, hip₁⟩ := hip.grow hst₁ hs (.inl hh) hpe
    obtain ⟨pe₀, c, hg, hm⟩ := hL.proj sn i (mkAppN ((unspec s.loops.specs pe).instantiateLift σ) []) args hz.eq
    refine ((C.inner hg _ hm _ (.refl _)).inn hst₁.ok (hst₁.hot hh) (hpe.grow hst₁.le) hip₁).bind fun c s₂ _ => ?_
    split <;> exact .pure _ _

/-- **One step answers**, the head's normalisation given. -/
theorem hotStep_ans (C : Ctx lim eager env G r₀) {e z : Expr} {σ args : List Expr} {s : CState}
    (hS : Stops G (.verified lim) eager env d z)
    (H : ∀ z', Prog (.verified lim) eager env d z z' → Good lim eager env r₀ d z')
    (hleaf : LeafAns lim eager env r₀ d z)
    (hs : CSOK (.verified lim) eager env s) (hh : Hot s) (he : LTm s.loops.specs d e)
    (hz : Inst lim eager env d s σ e args z)
    (hhead : ∀ {s : CState} {σ : List Expr} {h : Expr} {args : List Expr}, CSOK (.verified lim) eager env s →
      Hot s → LTm s.loops.specs d h → Inst lim eager env d s σ h args z → headSize h < headSize e →
      Ans (r₀.whnfCore .loops d h) s) :
    Ans (whnfCoreStepI .verified (mkFEnv env) r₀ .loops d e.getAppFn e) s := by
  have hE := hs.loops.lits hh
  rw [whnfCoreStepI.eq_def]
  cases e with
  | sort | fvar | forallE | lam | const | lit => exact .pure _ _
  | app g a =>
    dsimp only
    split
    · exact whnfStuck_ans C (hS.here.iotaAt 0 _) rfl (Nat.le_refl _) (fun _ => hS.here)
        (fun z' h => H z' h.prog) (hleaf z (.refl _)) hs (.inl hh) he hz
    rename_i hst
    refine Ans.step (x := pure _) rfl (Ans.step (isHotM_loops_eq s) ?_)
    rw [ite_eq_left (by simpa [Hot] using hh)]
    have hn : specNum? (Expr.app g a).getAppFn = none := by
      cases hf : (Expr.app g a).getAppFn with
      | fvar i ty => rw [hf] at hst; exact absurd rfl hst
      | _ => rfl
    obtain ⟨hokh, hokargs⟩ := he.ok.head hn
    have heq : Expr.app g a = mkAppN (Expr.app g a).getAppFn (getAppArgsArr (Expr.app g a)).toList := by
      rw [getAppArgsArr_toList, mkAppN_getApp]
    have hsz : headSize (Expr.app g a).getAppFn < headSize (Expr.app g a) := by
      conv => rhs; rw [heq, headSize_mkAppN]
      rw [getAppArgsArr_toList]
      simp [getAppArgs]
    have hopn : isOpen (Expr.app g a) = false → ∀ x ∈ (getAppArgsArr (Expr.app g a)).toList,
        x.looseBVarsBounded 0 = true := fun ho x hx =>
      isOpen_false.mp ((isOpen_mkAppN (heq ▸ ho)).2 x hx)
    generalize (Expr.app g a).getAppFn = h at *
    generalize getAppArgsArr (Expr.app g a) = A at *
    generalize isOpen (Expr.app g a) = opn at *
    generalize Expr.app g a = e at *
    subst heq
    have hoka : ∀ a ∈ A.toList, SpecOK s.loops.specs a 0 := (SpecOK_mkAppN.mp he.ok).2
    have hl := (he.mkAppN_inv hokh).1
    refine (foldHeadM_ansIx hs.loops.ix).ans.bind fun o s₁ h₁ => ?_
    obtain ⟨hst₁, -⟩ := foldHead_run hs hE hokh h₁
    cases o with
    | some _ => exact .pure _ _
    | none =>
    dsimp only
    obtain ⟨σ₁, hz₁⟩ := hz.grow hst₁ hs (.inl hh) he
    have he₁ := he.grow hst₁.le
    have hl₁ := hl.grow hst₁.le
    have hh₁ := hst₁.hot hh
    obtain ⟨as, hzh, -⟩ := hz₁.front he₁ hl₁.ok
    refine (hhead hst₁.ok hh₁ hl₁ hzh hsz).bind fun v s₂ h₂ => ?_
    have hr := (C.loops.core hst₁.ok (.inl hh₁) hl₁ h₂).1
    have ha := hr.app hl₁.ok fun a ha => (hoka a ha).grow hst₁.le
    have hlv := ha.ltm he₁
    have hh₂ := hr.step.hot hh₁
    obtain ⟨σ₂, z₂, hz₂, hm⟩ := hz₁.res ha hst₁.ok (.inl hh₁) he₁ trivial
    have hS₂ := hS.meets hm.meets
    have H₂ : ∀ z', Strict (.verified lim) eager env d z₂ z' → Good lim eager env r₀ d z' :=
      fun z' h => H z' (hm.strict h).prog
    split
    · rw [mkAppRange_size, List.drop_zero]
      have hgf : v.getAppFn = (mkAppN v A.toList).getAppFn := by rw [getAppFn_mkAppN]
      rw [hgf]
      exact whnfStuck_ans C (hS₂.here.iotaAt 0 _) rfl (Nat.le_refl _) (fun _ => hS₂.here) H₂ (hleaf z₂ hm)
        hr.step.ok (.inl hh₂) hlv hz₂
    · exact whnfApp_ans C (n := 0) (hS₂.here.iotaAt 0 _) H₂ (hleaf z₂ hm) _ 0 v rfl hr.step.ok (.inl hh₂)
        hr.memo.val (by rw [List.drop_zero]; exact hlv) (by unfold Inst; rw [List.drop_zero]; exact hz₂)
        (Nat.zero_le _) (Nat.le_refl _)
  | proj sn i pe =>
    dsimp only
    refine Ans.step (isHotM_loops_eq s) ?_
    rw [ite_eq_left (by simpa [Hot] using hh)]
    exact projInLoop_ans C hs hh he hz hS.here
  | letE t v b =>
    dsimp only
    refine Ans.bind (by split; exact isHotM_ans _ _; exact .pure _ _) fun x s₁ _ => ?_
    split
    · exact .pure _ _
    · rw [inst1M_eq]; exact Ans.step (x := pure _) rfl (.pure _ _)
  | bvar i =>
    dsimp only
    refine Ans.step (isHotM_loops_eq s) ?_
    rw [ite_eq_left (by simpa [Hot] using hh)]
    exact .pure _ _

/-- **`whnfCore`'s loop answers.** -/
theorem hotCore_ans (C : Ctx lim eager env G r₀) {z : Expr}
    (hS : Stops G (.verified lim) eager env d z)
    (H : ∀ z', Prog (.verified lim) eager env d z z' → Good lim eager env r₀ d z')
    (hleaf : LeafAns lim eager env r₀ d z) :
    ∀ (n : Nat) {e : Expr} {σ args : List Expr} {s : CState}, headSize e ≤ n →
    CSOK (.verified lim) eager env s → Hot s → LTm s.loops.specs d e → Inst lim eager env d s σ e args z →
    ∀ pend pendC : List Expr, Ans (whnfCoreLoopI .verified (mkFEnv env) r₀ .loops d pend pendC e) s := by
  intro n
  induction n with
  | zero | succ n ih =>
  intro e σ args s hn hs hh he hz pend pendC
  rw [whnfCoreLoopI.eq_def]
  dsimp only
  split
  · exact (storeChainI_ans _ _ _ _ _).bind fun _ _ _ => .pure _ _
  obtain ⟨o, ho⟩ : ∃ o, (if whnfCoreKeyC e.getAppFn e then whnfCoreLookupI .loops e else pure none :
      CheckCM (Option Expr)) s = .ok (o, s) := by
    split
    · exact whnfCoreLookupI_eq _ _ _
    · exact ⟨none, rfl⟩
  refine Ans.step ho ?_
  cases o with
  | some r => exact (storeChainI_ans _ _ _ _ _).bind fun _ _ _ => .pure _ _
  | none =>
  dsimp only
  refine (hotStep_ans C hS H hleaf hs hh he hz fun hs hh he hz hlt => ?_).bind fun r s₁ h₂ => ?_
  · rw [C.core_eq]
    first
    | exact absurd hlt (by omega)
    | exact ih (by omega) hs hh he hz _ _
  have hO := whnfCoreStep_run C.henv C.sound C.loops hs (.inl hh) he h₂
  have hh₁ := hO.res.step.hot hh
  have hl := hO.res.ltm he
  cases r with
  | done v => exact (storeChainI_ans _ _ _ _ _).bind fun _ _ _ => .pure _ _
  | cont e' =>
    dsimp only
    rcases hO.prog e' rfl with hp | ⟨-, hu, hlt⟩
    · obtain ⟨σ', z', hz', hpr⟩ := hz.prog hp hs (.inl hh) he
      exact (H z' hpr _ (.refl _)).core hO.res.step.ok hh₁ hl hz' _ _
    · change headSize e' < _ at hlt
      first
      | exact absurd hlt (by omega)
      | refine ih (e := e') (σ := σ) (args := args) (by omega) hO.res.step.ok hh₁ hl ?_ _ _
        show InstT _ _ _ _ _ _ (unspec s₁.loops.specs e') _ _
        rw [hO.res.step.nv hh, hu]; exact hz

/-! ## `whnf` -/

/-- The rest of a round of `whnf`'s loop, after `whnfCore`. -/
theorem hotRound_ans (C : Ctx lim eager env G r₀) {z e₁ : Expr} {σ : List Expr} {s : CState}
    (hS : Stops G (.verified lim) eager env d z)
    (H : ∀ z', Prog (.verified lim) eager env d z z' → Good lim eager env r₀ d z')
    (hs : CSOK (.verified lim) eager env s) (hh : Hot s) (he : LTm s.loops.specs d e₁)
    (hz : Inst lim eager env d s σ e₁ [] z) :
    Ans (do
      match ← reduceNatI (mkFEnv env) r₀ (if ← isHotM .loops then .loops else .full) d e₁ with
      | some e₂ =>
        if e₂.isLit then pure e₂ else whnfLoopI (mkFEnv env) r₀ .loops d e₂
      | none =>
        match ← (do if ← isHotM .loops then unfoldLoopI (mkFEnv env) r₀ d false e₁ else unfoldDefinitionI (mkFEnv env) e₁) with
        | some e₂ => whnfLoopI (mkFEnv env) r₀ .loops d e₂
        | none => pure e₁) s := by
  have hE := hs.loops.lits hh
  have hot : ∀ {s : CState}, Hot s → (!s.loops.specs.isEmpty) = true := fun h => by simpa [Hot] using h
  refine Ans.step (isHotM_loops_eq s) ?_
  rw [ite_eq_left (hot hh)]
  -- an operation on literals
  have hN : Ans (reduceNatI (mkFEnv env) r₀ .loops d e₁) s := by
    by_cases hc : ∃ c us, e₁.getAppFn = .const c us ∧ (c ∈ litOpNames ∨ c = natSuccName)
    · -- its head is no recursor
      obtain ⟨c, us, hf, hc⟩ := hc
      have hf' : z.getAppFn = .const c us := by
        rw [hz.eq]; exact getAppFn_instantiateLift (unspec_const he.ok hf).1 σ 0
      obtain ⟨o, ho⟩ := hS.here.nat fun p as hp => iotaRec_none fun c' us' cv mI rP isK rules hp' hc' => by
        rw [hp, getAppFn_mkAppN, hp'] at hf'
        injection hf' with hcc _
        subst hcc
        rcases hc with hc | rfl
        · obtain ⟨_, _, _, h⟩ := hE.ops _ hc _ hc'; exact nomatch h
        · obtain ⟨_, _, _, _, h⟩ := hE.succ _ hc'; exact nomatch h
      exact reduceNat_ans C hs hh he hz ho
    · exact reduceNat_ans_other fun c us hf => ⟨fun h => hc ⟨c, us, hf, .inl h⟩, fun h => hc ⟨c, us, hf, .inr h⟩⟩
  refine hN.bind fun o s₁ h₁ => ?_
  have hO := reduceNatLoop_run C.henv C.sound C.loops hs hh he h₁
  have hh₁ := hO.step.hot hh
  cases o with
  | some r =>
    dsimp only
    split
    · exact .pure _ _
    obtain ⟨hval, hle⟩ := hO.value r rfl
    have hwr : ∀ d, WScoped d r := fun d => by rcases hval with ⟨l, rfl⟩ | rfl | rfl <;> simp [WScoped]
    have hle : OpenStep (.verified lim) eager env s.loops.natVar (· = 0) (unspec s.loops.specs e₁)
        (unspec s₁.loops.specs r) := by rw [unspec_WScoped (hwr 0)]; exact hle
    obtain ⟨σ₁, z₁, hz₁, hstr⟩ := hz.stepRel hle hO.step hs (.inl hh) he rfl
    exact (H z₁ hstr.prog _ (.refl _)).loop hO.step.ok hh₁ (.of_WScoped (hwr d)) hz₁
  | none =>
    dsimp only
    obtain ⟨σ₁, hz₁⟩ := hz.grow hO.step hs (.inl hh) he
    have he₁ := he.grow hO.step.le
    have hnat : isOpen e₁ = false → reduceNat (.verified lim) (pureFns (.verified lim) eager env) env d
        (unspec s₁.loops.specs e₁) = .ok none := fun ho => by
      rw [unspec_grow hO.step.le he.ok]; exact hO.exact_ ho
    have hu : ∀ x, (do if ← isHotM .loops then unfoldLoopI (mkFEnv env) r₀ d false e₁ else unfoldDefinitionI (mkFEnv env) e₁ : CheckCM (Option Expr)) s₁ = x ↔
        unfoldLoopI (mkFEnv env) r₀ d false e₁ s₁ = x := fun x => by
      show ((if (!s₁.loops.specs.isEmpty) = true then _ else _ : CheckCM _) s₁ = x) ↔ _
      rw [ite_eq_left (hot hh₁)]
    obtain ⟨o, s₂, h₂⟩ := unfoldLoop_ans C hO.step.ok hh₁ he₁ (fun _ => hnat) hz₁ fun z' h => H z' h.prog
    refine Ans.step ((hu _).mpr h₂) ?_
    have hC := unfoldLoop_run C.henv C.loops hO.step.ok hh₁ he₁ (fun _ => hnat) h₂
    cases o with
    | none => exact .pure _ _
    | some e₂ =>
      obtain ⟨σ₂, z₂, hz₂, hpr⟩ := hz₁.prog (hC.prog he₁.ok) hO.step.ok (.inl hh₁) he₁
      exact (H z₂ hpr _ (.refl _)).loop hC.1.ok (hC.1.hot hh₁) ((hC.res he₁.ok).ltm he₁) hz₂

/-- **One round of the induction.** -/
theorem hot_ans (C : Ctx lim eager env G r₀) {z : Expr} (hS : Stops G (.verified lim) eager env d z)
    (H : ∀ z', Prog (.verified lim) eager env d z z' → Good lim eager env r₀ d z')
    (hleaf : LeafAns lim eager env r₀ d z) : WAns lim eager env r₀ d z := by
  have core : ∀ {s σ e args}, CSOK (.verified lim) eager env s → Hot s → LTm s.loops.specs d e →
      Inst lim eager env d s σ e args z → ∀ pend pendC : List Expr,
        Ans (whnfCoreLoopI .verified (mkFEnv env) r₀ .loops d pend pendC e) s :=
    fun hs hh he hz => hotCore_ans C hS H hleaf _ (Nat.le_refl _) hs hh he hz
  -- past `whnfCore`
  have after : ∀ {s s₁ σ e e₁ args}, CSOK (.verified lim) eager env s → Hot s → LTm s.loops.specs d e →
      Inst lim eager env d s σ e args z → r₀.whnfCore .loops d e s = .ok (e₁, s₁) →
      CSOK (.verified lim) eager env s₁ ∧ Hot s₁ ∧ LTm s₁.loops.specs d e₁ ∧ ∃ σ₁ z₁,
        Inst lim eager env d s₁ σ₁ e₁ args z₁ ∧ Reach (.verified lim) eager env d z z₁ := by
    intro s s₁ σ e e₁ args hs hh he hz h
    have hr := (C.loops.core hs (.inl hh) he h).1
    exact ⟨hr.step.ok, hr.step.hot hh, hr.ltm he, hz.res hr hs (.inl hh) he trivial⟩
  have loop : ∀ {s σ e}, CSOK (.verified lim) eager env s → Hot s → LTm s.loops.specs d e →
      Inst lim eager env d s σ e [] z → Ans (whnfLoopI (mkFEnv env) r₀ .loops d e) s := by
    intro s σ e hs hh he hz
    rw [whnfLoopI.eq_def]
    refine Ans.bind (by rw [C.core_eq]; exact core hs hh he hz _ _) fun e₁ s₁ h₁ => ?_
    obtain ⟨hs₁, hh₁, he₁, σ₁, z₁, hz₁, hm⟩ := after hs hh he hz h₁
    exact hotRound_ans C (hS.meets hm.meets) (fun z' h => H z' (hm.prog h)) hs₁ hh₁ he₁ hz₁
  constructor
  · exact core
  · intro s σ e args hs hh he hz
    rw [C.rule_eq, whnfRuleLoopI.eq_def]
    refine Ans.bind (by rw [C.core_eq]; exact core hs hh he hz _ _) fun e₁ s₁ h₁ => ?_
    obtain ⟨hs₁, hh₁, he₁, σ₁, z₁, hz₁, hm⟩ := after hs hh he hz h₁
    refine (unfoldLoop_ans (body := true) C hs₁ hh₁ he₁ (fun h => nomatch h) hz₁ fun z' h =>
      H z' (hm.strict h).prog).bind fun o s₂ h₂ => ?_
    have hC := unfoldLoop_run (body := true) C.henv C.loops hs₁ hh₁ he₁ (fun h => nomatch h) h₂
    cases o with
    | none => exact .pure _ _
    | some e₂ =>
      obtain ⟨σ₂, z₂, hz₂, hpr⟩ := hz₁.prog (hC.prog he₁.ok) hs₁ (.inl hh₁) he₁
      have := (H z₂ (hm.prog hpr) _ (.refl _)).rule hC.1.ok (hC.1.hot hh₁) ((hC.res he₁.ok).ltm he₁) hz₂
      rw [C.rule_eq] at this
      exact this
  · intro s σ v opn args args' hs hh hv he hz hopn
    exact whnfApp_ans C (n := 0) (hS.here.iotaAt 0 _) (fun z' h => H z' h.prog) (hleaf z (.refl _)) _ 0 v rfl hs
      (.inl hh) hv (by rw [List.drop_zero]; exact he) (by unfold Inst; rw [List.drop_zero]; exact hz)
      (Nat.zero_le _) (Nat.le_refl _)
  · intro s σ e args hs hh he hz
    exact whnfStuck_ans C (hS.here.iotaAt 0 _) rfl (Nat.le_refl _) (fun _ => hS.here)
      (fun z' h => H z' h.prog) (hleaf z (.refl _)) hs (.inl hh) he hz
  · exact loop
  · intro s σ e hs hh he hz
    rw [C.inn_eq]
    split
    · exact .pure _ _
    obtain ⟨o, ho⟩ := lookupInM_eq e s
    refine Ans.step ho ?_
    cases o with
    | some r => exact .pure _ _
    | none =>
      refine Ans.bind (by rw [whnfBodyI.eq_def]; exact loop hs hh he hz) fun r s₁ _ => ?_
      exact (storeInM_ans _ _ _).bind fun _ _ _ => .pure _ _
  · intro s σ sr major M hs hh hw he hz hf hl hM
    obtain ⟨cv, hc, hus, hpi⟩ := hw.stored
    obtain ⟨o, ho⟩ := hS.here.iota z [] rfl
    obtain ⟨m, hm⟩ := iotaRec_prepared hf hc hl hus hpi ho
    rw [hM] at hm
    exact loopRule_ans C hs hh he hz hm (hleaf z (.refl _) (hs.loops.lits hh) (not_leaf hf hc) M)

/-! ## Constructor applications -/

theorem Leaf.noStep (hE : LoopEnv env) {M z : Expr} (hM : Leaf env M) :
    ¬ Step (.verified lim) eager env d M z := by
  obtain ⟨c, us, cv, nP, nF, T, hf, hc⟩ := isCtorApp_iff.mp hM.1
  have hcore : whnfCore (.verified lim) eager env d M = .ok M :=
    whnfCore_const hf fun _ _ _ _ _ h => by rw [hc] at h; exact nomatch h
  rintro (h | h)
  · exact h.head c us hf
  · cases h with
    | head h =>
      obtain ⟨sn, i, pe, hp⟩ := (headNF_of_whnfCore hcore).headRed PartialOrder.rel_refl h
      rw [hf] at hp; exact nomatch hp
    | delta h =>
      obtain ⟨k, _, _, _, _, hk, hd⟩ := unfoldDefinition_head h
      rw [hf] at hk; injection hk with hk _
      rw [← hk, hc] at hd; exact nomatch hd
    | nat _ h => rw [reduceNat_ctor hE hM.1 hM.2] at h; exact nomatch h

theorem Leaf.stops (hE : LoopEnv env) {M : Expr} (hM : Leaf env M) :
    Stops G (.verified lim) eager env d M := by
  obtain ⟨c, us, cv, nP, nF, T, hf, hc⟩ := isCtorApp_iff.mp hM.1
  refine .intro ⟨fun p as hp => ⟨none, iotaRec_none fun c' us' cv' mI rP isK rules hf' hc' => ?_⟩,
    fun _ => ⟨none, reduceNat_ctor hE hM.1 hM.2⟩, fun sn i pe as hp => ?_⟩ fun z h => absurd h (hM.noStep hE)
  · rw [hp, getAppFn_mkAppN, hf'] at hf; injection hf with h _
    subst h; rw [hc] at hc'; exact nomatch hc'
  · rw [hp, getAppFn_mkAppN] at hf; exact nomatch hf

theorem Leaf.reach (hE : LoopEnv env) {M z : Expr} (hM : Leaf env M)
    (h : Reach (.verified lim) eager env d M z) : z = M := by
  rcases h with rfl | ⟨y, y', x, h, hr, -⟩ | ⟨t', h, -⟩
  · rfl
  · cases h with
    | refl => exact absurd (.inr hr) (hM.noStep hE)
    | step h _ => exact absurd (.inl h) (hM.noStep hE)
  · exact absurd (.inl h) (hM.noStep hE)

/-! ## The induction -/

/-- **The loops answer at every term that stops**, and at the scrutinees at its head. -/
theorem good_of_stops (C : Ctx lim eager env G r₀) {z : Expr} (hS : Stops G (.verified lim) eager env d z) :
    Good lim eager env r₀ d z := by
  have leaf : LoopEnv env → ∀ M, Leaf env M → WAns lim eager env r₀ d M := fun hE M hM =>
    hot_ans C (hM.stops hE)
      (fun z' h => by
        obtain rfl := hM.reach hE h.reach
        rcases h with ⟨y, y', x, h, hr, -⟩ | ⟨t', h, -⟩
        · cases h with
          | refl => exact absurd (.inr hr) (hM.noStep hE)
          | step h _ => exact absurd (.inl h) (hM.noStep hE)
        · exact absurd (.inl h) (hM.noStep hE))
      fun z₁ h _ hn => absurd (by rw [hM.reach hE h]; exact hM) hn
  have hacc := hS.acc
  induction hacc with
  | intro z _ ih =>
    have hW : WAns lim eager env r₀ d z :=
      hot_ans C hS (fun z' h => ih z' h (hS.meets h.reach.meets)) fun _ _ hE _ => leaf hE
    intro t ht
    cases ht with
    | refl => exact hW
    | proj h sn i as =>
      obtain ⟨pe₀, c, hg, hm⟩ := hS.here.proj sn i _ as rfl
      exact C.inner hg _ hm t h

end ConLeche.Cached
