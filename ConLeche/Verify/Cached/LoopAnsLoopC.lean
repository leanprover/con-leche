module

public import ConLeche.Verify.Cached.LoopAnsC
import ConLeche.Verify.Cached.LoopAnsNatC
import ConLeche.Verify.Cached.LoopAnsRuleC
import ConLeche.Verify.Cached.LoopAnsRunC
import ConLeche.Verify.Cached.LoopWhnfC
import ConLeche.Verify.InferLemmas

public section

/-!
# The loops answer at every term that stops

The induction, once a recursor is specialised: on the progress of the instance (`Stops.acc`).  Without progress,
`whnfCore`'s loop folds projections, which makes the head less deep (`headSize`), and `whnf`'s unfolds markers, which
are then less deeply nested at the head (`markDepth`).
-/

namespace ConLeche.Cached

open ConLeche Expr Std.WP
open scoped Lean.Order
open Lean.Order (PartialOrder.rel_refl)

variable {lim : Nat} {eager : Bool} {env : Env} {G : CoreFns} {r₀ : CoreFnsC} {d : Nat}

/-- What is known of the constructor applications, at all that `z` leads to. -/
@[expose] def LeafAns (lim : Nat) (eager : Bool) (env : Env) (r₀ : CoreFnsC) (d : Nat) (z : Expr) : Prop :=
  ∀ z₁, Reach (.verified lim) eager env d z z₁ → LoopEnv env → ¬ ToLeaf (.verified lim) eager env d z₁ →
    ∀ M, ToLeaf (.verified lim) eager env d M → WAns lim eager env r₀ d M

theorem projInLoop_ans (C : Ctx lim eager env G r₀) {sn : Name} {i : Nat} {pe z : Expr} {σ args : List Expr}
    {s : CState} (hs : CSOK (.verified lim) eager env s) (hh : HasSpecs s) (he : LTm s.loops.specs d (.proj sn i pe))
    (hz : Inst lim eager env d s σ (.proj sn i pe) args z) (hL : Local G (.verified lim) eager env d z) :
    Ans (projInLoopI .verified (mkFEnv env) r₀ d sn i pe) s := by
  have hE := hs.loops.lits hh
  have hpe : LTm s.loops.specs d pe := ⟨he.ok, by
    have := he.ws; simpa [unspec, unspecL, mkAppN, WScoped] using this⟩
  rw [projInLoopI.eq_def]
  refine (resolveProjM_ansIx hs.loops.ix).ans.bind fun o s₁ h₁ => ?_
  obtain ⟨hst₁, -⟩ := resolveProjM_run hE hs hh hpe.ok h₁
  cases o with
  | some _ => exact .pure _ _
  | none =>
    have hbd : (Expr.proj sn i (unspec s.loops.specs pe)).looseBVarsBounded σ.length = true := hz.bd
    have hip : Inst lim eager env d s σ pe [] _ := 
      ⟨hz.closing, by simpa [looseBVarsBounded] using hbd, by simp [InstArgs], rfl⟩
    obtain ⟨σ₁, hip₁⟩ := hip.grow hst₁ hs (.inl hh) hpe
    obtain ⟨pe₀, c, hg, hm⟩ := hL.proj sn i (mkAppN ((unspec s.loops.specs pe).instantiateLift σ) []) args hz.eq
    refine ((C.inner hg _ hm _ (.refl _)).inn hst₁.ok (hst₁.hasSpecs hh) (hpe.grow hst₁.le) hip₁).bind fun c s₂ _ => ?_
    split <;> exact .pure _ _

/-- **One step answers**, the head's normalisation given. -/
theorem loopStep_ans (C : Ctx lim eager env G r₀) {e z : Expr} {σ args : List Expr} {s : CState}
    (hS : Stops G (.verified lim) eager env d z)
    (H : ∀ z', Prog (.verified lim) eager env d z z' → Good lim eager env r₀ d z')
    (hleaf : LeafAns lim eager env r₀ d z)
    (hs : CSOK (.verified lim) eager env s) (hh : HasSpecs s) (he : LTm s.loops.specs d e)
    (hz : Inst lim eager env d s σ e args z)
    (hhead : ∀ {s : CState} {σ : List Expr} {h : Expr} {args : List Expr}, CSOK (.verified lim) eager env s →
      HasSpecs s → LTm s.loops.specs d h → Inst lim eager env d s σ h args z → headSize h < headSize e →
      Ans (r₀.whnfCore .loops d h) s) :
    Ans (whnfCoreStepI .verified (mkFEnv env) r₀ .loops d e.getAppFn e) s := by
  have hE := hs.loops.lits hh
  rw [whnfCoreStepI.eq_def]
  cases e with
  | sort | fvar | forallE | lam | const | lit => exact .pure _ _
  | app g a =>
    dsimp only
    split
    · exact whnfStuck_ans C (fun _ => hh) (hS.here.iotaAt 0 _) rfl (Nat.le_refl _) (fun _ => hS.here)
        (fun z' h => H z' h.prog) (hleaf z (.refl _)) hs (.inl hh) he hz
    rename_i hst
    refine Ans.step (x := pure _) rfl (Ans.step (hasSpecsAtM_loops_eq s) ?_)
    rw [ite_eq_left (by simpa [HasSpecs] using hh)]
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
    refine (resolveHeadM_ansIx hs.loops.ix).ans.bind fun o s₁ h₁ => ?_
    obtain ⟨hst₁, -⟩ := resolveHead_run hs hE hh hokh h₁
    cases o with
    | some _ => exact .pure _ _
    | none =>
    dsimp only
    obtain ⟨σ₁, hz₁⟩ := hz.grow hst₁ hs (.inl hh) he
    have he₁ := he.grow hst₁.le
    have hl₁ := hl.grow hst₁.le
    have hh₁ := hst₁.hasSpecs hh
    obtain ⟨as, hzh, -⟩ := hz₁.front he₁ hl₁.ok
    refine (hhead hst₁.ok hh₁ hl₁ hzh hsz).bind fun v s₂ h₂ => ?_
    have hr := (C.loops.core hst₁.ok (.inl hh₁) hl₁ h₂).1
    have ha := hr.app hl₁.ok fun a ha => (hoka a ha).grow hst₁.le
    have hlv := ha.ltm he₁
    have hh₂ := hr.step.hasSpecs hh₁
    obtain ⟨σ₂, z₂, hz₂, hm⟩ := hz₁.res ha hst₁.ok (.inl hh₁) he₁ trivial
    have hS₂ := hS.meets hm.meets
    have H₂ : ∀ z', Strict (.verified lim) eager env d z₂ z' → Good lim eager env r₀ d z' :=
      fun z' h => H z' (hm.strict h).prog
    split
    · rw [mkAppRange_size, List.drop_zero]
      have hgf : v.getAppFn = (mkAppN v A.toList).getAppFn := by rw [getAppFn_mkAppN]
      rw [hgf]
      exact whnfStuck_ans C (fun _ => hh₂) (hS₂.here.iotaAt 0 _) rfl (Nat.le_refl _) (fun _ => hS₂.here) H₂ (hleaf z₂ hm)
        hr.step.ok (.inl hh₂) hlv hz₂
    · exact whnfApp_ans C (n := 0) (hS₂.here.iotaAt 0 _) H₂ (hleaf z₂ hm) _ 0 v rfl hr.step.ok (fun _ => hh₂) (.inl hh₂)
        hr.memo.val (by rw [List.drop_zero]; exact hlv) (by unfold Inst; rw [List.drop_zero]; exact hz₂)
        (Nat.zero_le _) (Nat.le_refl _)
  | proj sn i pe =>
    dsimp only
    refine Ans.step (hasSpecsAtM_loops_eq s) ?_
    rw [ite_eq_left (by simpa [HasSpecs] using hh)]
    exact projInLoop_ans C hs hh he hz hS.here
  | letE t v b =>
    dsimp only
    refine Ans.bind (by split; exact hasSpecsAtM_ans _ _; exact .pure _ _) fun x s₁ _ => ?_
    split
    · exact .pure _ _
    · rw [inst1M_eq]; exact Ans.step (x := pure _) rfl (.pure _ _)
  | bvar i =>
    dsimp only
    refine Ans.step (hasSpecsAtM_loops_eq s) ?_
    rw [ite_eq_left (by simpa [HasSpecs] using hh)]
    exact .pure _ _

/-- **`whnfCore`'s loop answers.** -/
theorem loopCore_ans (C : Ctx lim eager env G r₀) {z : Expr}
    (hS : Stops G (.verified lim) eager env d z)
    (H : ∀ z', Prog (.verified lim) eager env d z z' → Good lim eager env r₀ d z')
    (hleaf : LeafAns lim eager env r₀ d z) :
    ∀ (n : Nat) {e : Expr} {σ args : List Expr} {s : CState}, headSize e ≤ n →
    CSOK (.verified lim) eager env s → HasSpecs s → LTm s.loops.specs d e → Inst lim eager env d s σ e args z →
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
  refine (loopStep_ans C hS H hleaf hs hh he hz fun hs hh he hz hlt => ?_).bind fun r s₁ h₂ => ?_
  · rw [C.core_eq]
    first
    | exact absurd hlt (by omega)
    | exact ih (by omega) hs hh he hz _ _
  have hO := whnfCoreStep_run C.henv C.sound C.loops hs (.inl hh) he h₂
  have hh₁ := hO.res.step.hasSpecs hh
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

/-- What δ answers, at the instance: a step further, or fewer markers at the head. -/
theorem UnfoldOK.inst {e e₂ z : Expr} {σ args : List Expr} {s s₂ : CState}
    (h : UnfoldOK lim eager env e (some e₂) s s₂) (hs : CSOK (.verified lim) eager env s) (hh : HasSpecs s)
    (he : LTm s.loops.specs d e) (hz : Inst lim eager env d s σ e args z) :
    LTm s₂.loops.specs d e₂ ∧ ∃ σ₂ z₂, Inst lim eager env d s₂ σ₂ e₂ args z₂ ∧
      Reach (.verified lim) eager env d z z₂ ∧ (Strict (.verified lim) eager env d z z₂ ∨
        markDepth s₂.loops.specs e₂ < markDepth s.loops.specs e) := by
  refine ⟨⟨h.ok e₂ rfl, (h.le e₂ rfl).ws d he.ws⟩, ?_⟩
  rcases h.prog e₂ rfl with hp | hlt
  · obtain ⟨σ₂, z₂, hz₂, hs'⟩ := hz.stepRel hp h.step hs (.inl hh) he trivial
    exact ⟨σ₂, z₂, hz₂, hs'.prog.reach, .inl hs'⟩
  · obtain ⟨σ₂, z₂, hz₂, hr⟩ := hz.stepRel (h.le e₂ rfl) h.step hs (.inl hh) he trivial
    exact ⟨σ₂, z₂, hz₂, hr, .inr hlt⟩

/-- The rest of a round of `whnf`'s loop, after `whnfCore`: `hA` answers for the term of a marker at the head, `K` for
the next round. -/
theorem loopRound_ans (C : Ctx lim eager env G r₀) {z e₁ : Expr} {σ : List Expr} {s : CState}
    (hS : Stops G (.verified lim) eager env d z)
    (H : ∀ z', Prog (.verified lim) eager env d z z' → WAns lim eager env r₀ d z')
    (hs : CSOK (.verified lim) eager env s) (hh : HasSpecs s) (he : LTm s.loops.specs d e₁)
    (hz : Inst lim eager env d s σ e₁ [] z)
    (hA : MarkHead s.loops.specs e₁ → ∀ {s₁ σ b args}, CSOK (.verified lim) eager env s₁ → HasSpecs s₁ →
      LTm s₁.loops.specs d b → ¬ MarkHead s₁.loops.specs b → Inst lim eager env d s₁ σ b args z →
      Ans (r₀.whnfRule d b) s₁)
    (K : ∀ {s₂ σ₂ e₂ z₂}, CSOK (.verified lim) eager env s₂ → HasSpecs s₂ → LTm s₂.loops.specs d e₂ →
      Inst lim eager env d s₂ σ₂ e₂ [] z₂ → Reach (.verified lim) eager env d z z₂ →
      (Strict (.verified lim) eager env d z z₂ ∨ markDepth s₂.loops.specs e₂ < markDepth s.loops.specs e₁) →
      Ans (whnfLoopI (mkFEnv env) r₀ .loops d e₂) s₂) :
    Ans (do
      match ← reduceNatI (mkFEnv env) r₀ (if ← hasSpecsAtM .loops then .loops else .full) d e₁ with
      | some e₂ =>
        if e₂.isLit then pure e₂ else whnfLoopI (mkFEnv env) r₀ .loops d e₂
      | none =>
        match ← (do
          if ← hasSpecsAtM .loops then unfoldLoopI (mkFEnv env) r₀ d false e₁
          else unfoldDefinitionI (mkFEnv env) false e₁) with
        | some e₂ => whnfLoopI (mkFEnv env) r₀ .loops d e₂
        | none => pure e₁) s := by
  have hE := hs.loops.lits hh
  have spd : ∀ {s : CState}, HasSpecs s → (!s.loops.specs.isEmpty) = true := fun h => by simpa [HasSpecs] using h
  refine Ans.step (hasSpecsAtM_loops_eq s) ?_
  rw [ite_eq_left (spd hh)]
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
  have hh₁ := hO.step.hasSpecs hh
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
    exact K hO.step.ok hh₁ (.of_WScoped (hwr d)) hz₁ hstr.prog.reach (.inl hstr)
  | none =>
    dsimp only
    obtain ⟨σ₁, hz₁⟩ := hz.grow hO.step hs (.inl hh) he
    have he₁ := he.grow hO.step.le
    have hu : ∀ x, (do
          if ← hasSpecsAtM .loops then unfoldLoopI (mkFEnv env) r₀ d false e₁
          else unfoldDefinitionI (mkFEnv env) false e₁ : CheckCM (Option Expr)) s₁ = x ↔
        unfoldLoopI (mkFEnv env) r₀ d false e₁ s₁ = x := fun x => by
      show ((if (!s₁.loops.specs.isEmpty) = true then _ else _ : CheckCM _) s₁ = x) ↔ _
      rw [ite_eq_left (spd hh₁)]
    obtain ⟨o, s₂, h₂⟩ := unfoldLoop_ans (body := false) C hO.step.ok hh₁ he₁ hz₁
      (fun h => hA (h.of_grow hO.step.le he.ok)) H
    refine Ans.step ((hu _).mpr h₂) ?_
    have hC := unfoldLoop_run C.henv C.loops hO.step.ok hh₁ he₁ (fun _ ho hm => by
      rw [unspec_grow hO.step.le he.ok]; exact hO.exact_ ho fun h => hm (h.grow hO.step.le)) h₂
    cases o with
    | none => exact .pure _ _
    | some e₂ =>
      obtain ⟨hl, σ₂, z₂, hz₂, hr, hp⟩ := hC.inst hO.step.ok hh₁ he₁ hz₁
      rw [show markDepth s₁.loops.specs e₁ = _ from markDepthL_grow hO.step.le he.ok _] at hp
      exact K hC.step.ok (hC.step.hasSpecs hh₁) hl hz₂ hr hp

/-- **`whnf`'s loops answer**, at a term with fewer than `k` markers nested at its head. -/
theorem loops_ans (C : Ctx lim eager env G r₀) : ∀ (k : Nat) {z : Expr},
    Stops G (.verified lim) eager env d z →
    (∀ z', Prog (.verified lim) eager env d z z' → Good lim eager env r₀ d z') →
    LeafAns lim eager env r₀ d z → ∀ {s : CState} {σ args : List Expr} {e : Expr},
      CSOK (.verified lim) eager env s → HasSpecs s → LTm s.loops.specs d e → markDepth s.loops.specs e < k →
      Inst lim eager env d s σ e args z → (args = [] → Ans (whnfLoopI (mkFEnv env) r₀ .loops d e) s) ∧
        Ans (whnfRuleLoopI (mkFEnv env) r₀ d e) s := by
  intro k
  induction k with
  | zero => intro z _ _ _ s σ args e _ _ _ h; exact absurd h (Nat.not_lt_zero _)
  | succ k ih =>
  intro z hS H hleaf s σ args e hs hh he hd hz
  obtain ⟨e₁, s₁, h₁⟩ : Ans (r₀.whnfCore .loops d e) s := by
    rw [C.core_eq]; exact loopCore_ans C hS H hleaf _ (Nat.le_refl _) hs hh he hz _ _
  have hr := (C.loops.core hs (.inl hh) he h₁).1
  have hs₁ := hr.step.ok
  have hh₁ := hr.step.hasSpecs hh
  have he₁ := hr.ltm he
  -- a marker at the head was there, or there is progress
  obtain ⟨σ₁, z₁, hz₁, hm, hmk⟩ : ∃ σ₁ z₁, Inst lim eager env d s₁ σ₁ e₁ args z₁ ∧
      Reach (.verified lim) eager env d z z₁ ∧ (MarkHead s₁.loops.specs e₁ →
        markDepth s₁.loops.specs e₁ < k + 1 ∨ Prog (.verified lim) eager env d z z₁) := by
    by_cases hmk : MarkHead s₁.loops.specs e₁
    · rcases hr.mark he.ok hmk with rfl | hp
      · obtain ⟨σ₁, z₁, hz₁, hm⟩ := hz.res hr hs (.inl hh) he trivial
        exact ⟨σ₁, z₁, hz₁, hm, fun _ => .inl (by rw [markDepth, markDepthL_grow hr.step.le he.ok]; exact hd)⟩
      · obtain ⟨σ₁, z₁, hz₁, hm⟩ := hz.prog ⟨hr, hp⟩ hs (.inl hh) he
        exact ⟨σ₁, z₁, hz₁, hm.reach, fun _ => .inr hm⟩
    · obtain ⟨σ₁, z₁, hz₁, hm⟩ := hz.res hr hs (.inl hh) he trivial
      exact ⟨σ₁, z₁, hz₁, hm, fun h => absurd h hmk⟩
  have hS₁ := hS.meets hm.meets
  have H₁ : ∀ z', Prog (.verified lim) eager env d z₁ z' → Good lim eager env r₀ d z' := fun z' h => H z' (hm.prog h)
  have hleaf₁ : LeafAns lim eager env r₀ d z₁ := fun z' h => hleaf z' (hm.trans h)
  -- the term of a marker at the head
  have hA : MarkHead s₁.loops.specs e₁ → ∀ {s₂ σ b args}, CSOK (.verified lim) eager env s₂ → HasSpecs s₂ →
      LTm s₂.loops.specs d b → ¬ MarkHead s₂.loops.specs b → Inst lim eager env d s₂ σ b args z₁ →
      Ans (r₀.whnfRule d b) s₂ := by
    intro h s₂ σ b args hs₂ hh₂ hb hnm hz₂
    rcases hmk h with hlt | hp
    · rw [C.rule_eq]
      refine (ih hS₁ H₁ hleaf₁ hs₂ hh₂ hb ?_ hz₂).2
      rw [markDepth, markDepthL_zero hnm]
      have := h.depth_pos; omega
    · exact (H z₁ hp _ (.refl _)).rule hs₂ hh₂ hb hz₂
  -- the next round
  have K : ∀ {s₂ σ₂ e₂ z₂}, CSOK (.verified lim) eager env s₂ → HasSpecs s₂ → LTm s₂.loops.specs d e₂ →
      Inst lim eager env d s₂ σ₂ e₂ args z₂ → Reach (.verified lim) eager env d z₁ z₂ →
      (Strict (.verified lim) eager env d z₁ z₂ ∨ markDepth s₂.loops.specs e₂ < markDepth s₁.loops.specs e₁) →
      (args = [] → Ans (whnfLoopI (mkFEnv env) r₀ .loops d e₂) s₂) ∧ Ans (whnfRuleLoopI (mkFEnv env) r₀ d e₂) s₂ := by
    intro s₂ σ₂ e₂ z₂ hs₂ hh₂ he₂ hz₂ hr₂ hp
    have further : Prog (.verified lim) eager env d z z₂ → _ := fun h =>
      (⟨by rintro rfl; exact (H z₂ h _ (.refl _)).loop hs₂ hh₂ he₂ hz₂, by
        have := (H z₂ h _ (.refl _)).rule hs₂ hh₂ he₂ hz₂
        rwa [C.rule_eq] at this⟩ : (args = [] → Ans (whnfLoopI (mkFEnv env) r₀ .loops d e₂) s₂) ∧
          Ans (whnfRuleLoopI (mkFEnv env) r₀ d e₂) s₂)
    rcases hp with hp | hlt
    · exact further (hm.prog hp.prog)
    · have hmh : MarkHead s₁.loops.specs e₁ := Classical.byContradiction fun h => by
        rw [show markDepth s₁.loops.specs e₁ = 0 from markDepthL_zero h _] at hlt
        exact Nat.not_lt_zero _ hlt
      rcases hmk hmh with hd | hp
      · exact ih (hS₁.meets hr₂.meets) (fun z' h => H₁ z' (hr₂.prog h)) (fun z' h => hleaf₁ z' (hr₂.trans h)) hs₂ hh₂ he₂
          (by omega) hz₂
      · exact further (hp.trans_reach hr₂)
  constructor
  · rintro rfl
    rw [whnfLoopI.eq_def]
    exact Ans.step h₁ (loopRound_ans C hS₁ (fun z' h => H₁ z' h _ (.refl _)) hs₁ hh₁ he₁ hz₁ hA
      fun hs hh he hz hr hp => (K hs hh he hz hr hp).1 rfl)
  · rw [whnfRuleLoopI.eq_def]
    refine Ans.step h₁ ((unfoldLoop_ans (body := true) C hs₁ hh₁ he₁ hz₁ hA
      fun z' h => H₁ z' h _ (.refl _)).bind fun o s₂ h₂ => ?_)
    have hC := unfoldLoop_run (body := true) C.henv C.loops hs₁ hh₁ he₁ (fun h => nomatch h) h₂
    cases o with
    | none => exact .pure _ _
    | some e₂ =>
      obtain ⟨hl, σ₂, z₂, hz₂, hr, hp⟩ := hC.inst hs₁ hh₁ he₁ hz₁
      exact (K hC.step.ok (hC.step.hasSpecs hh₁) hl hz₂ hr hp).2

/-- **One round of the induction.** -/
theorem loopAll_ans (C : Ctx lim eager env G r₀) {z : Expr} (hS : Stops G (.verified lim) eager env d z)
    (H : ∀ z', Prog (.verified lim) eager env d z z' → Good lim eager env r₀ d z')
    (hleaf : LeafAns lim eager env r₀ d z) : WAns lim eager env r₀ d z := by
  have loop : ∀ {s σ e}, CSOK (.verified lim) eager env s → HasSpecs s → LTm s.loops.specs d e →
      Inst lim eager env d s σ e [] z → Ans (whnfLoopI (mkFEnv env) r₀ .loops d e) s :=
    fun hs hh he hz => (loops_ans C _ hS H hleaf hs hh he (Nat.lt_succ_self _) hz).1 rfl
  constructor
  · exact fun hs hh he hz => loopCore_ans C hS H hleaf _ (Nat.le_refl _) hs hh he hz
  · intro s σ e args hs hh he hz
    rw [C.rule_eq]
    exact (loops_ans C _ hS H hleaf hs hh he (Nat.lt_succ_self _) hz).2
  · intro s σ v opn args args' hs hh hv he hz hopn
    exact whnfApp_ans C (n := 0) (hS.here.iotaAt 0 _) (fun z' h => H z' h.prog) (hleaf z (.refl _)) _ 0 v rfl hs
      (fun _ => hh) (.inl hh) hv (by rw [List.drop_zero]; exact he) (by unfold Inst; rw [List.drop_zero]; exact hz)
      (Nat.zero_le _) (Nat.le_refl _)
  · exact loop
  · intro s σ e hs hh he hz
    -- a term that the loop knows with specialised constants is looked up as such, once
    have key : ∀ {e}, LTm s.loops.specs d e → Inst lim eager env d s σ e [] z →
        (∀ e', knownAsM e s = .ok (some e', s) → Ans (r₀.whnfIn d e') s) → Ans (r₀.whnfIn d e) s := by
      intro e he hz hk
      rw [C.inn_eq]
      split
      · exact .pure _ _
      obtain ⟨o, ho⟩ := lookupInM_eq e s
      refine Ans.step ho ?_
      cases o with
      | some r => exact .pure _ _
      | none =>
        dsimp only
        have store : ∀ (r : Expr) (s : CState), Ans (do storeInM e r; pure r : CheckCM Expr) s := fun r s =>
          (storeInM_ans _ _ _).bind fun _ _ _ => .pure _ _
        obtain ⟨k, hk'⟩ := knownAsM_eq e s
        refine Ans.step hk' ?_
        cases k with
        | some e' => exact (hk e' hk').bind fun r s₁ _ => store r s₁
        | none => exact Ans.bind (by rw [whnfBodyI.eq_def]; exact loop hs hh he hz) fun r s₁ _ => store r s₁
    refine key he hz fun e' hk => ?_
    obtain ⟨-, hok, hself, hu, hms⟩ := (knownAsM_run hs hk).2 e' rfl
    refine key ⟨hok, by rw [hu, ← hself]; exact he.ws⟩ (by unfold Inst; rw [hu, ← hself]; exact hz) fun e'' h => ?_
    unfold knownAsM at h
    rw [ite_eq_left (by rw [hms, Bool.or_true])] at h
    exact nomatch h
  · intro s σ sr major M hs hh hw he hz hf hl hM
    obtain ⟨cv, hc, hus, hpi⟩ := hw.stored
    have hm := PrepAns.of_iota hf hc hl hus hpi (hS.here.iota z [] rfl)
    rw [hM] at hm
    have hl := hleaf z (.refl _) (hs.loops.lits hh) (not_leaf hf hc) M
    exact ⟨loopRule_ans C hs hh he hz hm hl, fun hk hf => PrepAns.inn C hs hh he hz (hk ▸ hm) hf hl⟩

/-! ## The induction -/

/-- **The loops answer at every term that stops**, and at the scrutinees at its head. -/
theorem good_of_stops (C : Ctx lim eager env G r₀) {z : Expr} (hS : Stops G (.verified lim) eager env d z) :
    Good lim eager env r₀ d z := by
  -- the scrutinees at the head of a term that stops
  have scr : ∀ {z}, Stops G (.verified lim) eager env d z → WAns lim eager env r₀ d z → Good lim eager env r₀ d z :=
    fun hS hW t ht => by
      cases ht with
      | refl => exact hW
      | proj h sn i as =>
        obtain ⟨pe₀, c, hg, hm⟩ := hS.here.proj sn i _ as rfl
        exact C.inner hg _ hm t h
  have leaf : LoopEnv env → ∀ M, ToLeaf (.verified lim) eager env d M → WAns lim eager env r₀ d M := by
    intro hE M hM
    have hacc := (hM.stops (G := G) hE).acc
    induction hacc with
    | intro M _ ih =>
      refine loopAll_ans C (hM.stops hE) (fun z' h => ?_) fun z₁ h _ hn => absurd (hM.meets hE h.meets) hn
      have hz' := hM.meets hE h.reach.meets
      exact scr (hz'.stops hE) (ih z' h hz')
  have hacc := hS.acc
  induction hacc with
  | intro z _ ih =>
    have hW : WAns lim eager env r₀ d z :=
      loopAll_ans C hS (fun z' h => ih z' h (hS.meets h.reach.meets)) fun _ _ hE _ => leaf hE
    exact scr hS hW

end ConLeche.Cached
