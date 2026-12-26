module

public import ConLeche.Verify.Cached.LoopCoreC
import ConLeche.Verify.Cached.Admissible
import ConLeche.Verify.Cached.DiscC4
import ConLeche.Verify.Cached.LoopNatC
import ConLeche.Verify.Cached.LoopIotaC
import Std.Data.HashMap.Lemmas
import ConLeche.Verify.Deep
import ConLeche.Verify.InferLeaves
import ConLeche.Verify.Cached.Erase
import ConLeche.Verify.InferLemmas

public section

/-!
# `whnf`'s loop, and its way out

`whnfTopC_spec`: `whnf` with its loops run specialised answers what the pure `whnf` answers.  The
loop's answer reduces as the question (`whnfLoop_run`), and one that `isWhnfAnswer` accepts is, with
the specialised recursors unfolded, its own `whnf`.
-/

set_option experimental.vcgen true

namespace ConLeche.Cached

variable {lim : Nat}

open ConLeche Expr Std.WP
open scoped Lean.Order
open Lean.Order (admissible_pi admissible_pi_apply)

variable {eager : Bool} {env : Env} {S : Array SpecRec} {d : Nat} {r₀ : CoreFnsC}

/-- `Nat.succ` of what is no literal is its own `whnf`. -/
theorem succ_final (hE : LoopEnv env) {v : Expr} (hv : v.isNatSuccApp = true)
    (h : reduceNat (.verified lim) (pureFns (.verified lim) eager env) env d v = .ok none) :
    whnf (.verified lim) eager env d v = .ok v := by
  obtain ⟨t, rfl⟩ := isNatSuccApp_iff.mp hv
  rw [whnf_eq_bind, whnfCore_const (k := natSuccName) (us := []) rfl]
  · show (reduceNat (.verified lim) _ env d _ >>= _) = _
    rw [h]
    show (match unfoldDefinition env _ with | some e₂ => _ | none => _) = _
    have hud : unfoldDefinition env (.app (.const natSuccName []) t) = none := by
      show (match env.find? natSuccName with
        | some (.defnInfo cv value _) => _
        | _ => none) = none
      cases h : env.find? natSuccName with
      | none => rfl
      | some ci => obtain ⟨_, _, _, _, rfl⟩ := hE.succ _ h; rfl
    rw [hud]; rfl
  · intro cv mI rP isK rules hc
    obtain ⟨_, _, _, _, h'⟩ := hE.succ _ hc; exact nomatch h'

theorem FinalOK.of_reduceNat (henv : EnvWF env) (hE : LoopEnv env) {v : Expr} (hok : SpecOK S v 0)
    (hw : WScoped d (unspec S v))
    (h : reduceNat (.verified lim) (pureFns (.verified lim) eager env) env d (unspec S v) = .ok none) :
    FinalOK (.verified lim) eager env S v := fun hs d' hw' => by
  obtain ⟨t, rfl⟩ := isNatSuccApp_iff.mp hs
  refine succ_final hE ((isNatSuccApp_unspec hok (c := natSuccName) (us := []) rfl).trans hs) ?_
  rw [reduceNat_depth_inv henv hw'.to_wscopedB hw.to_wscopedB]; exact h

/-! ## Outside the loops -/

/-- An operation on literals that the pure `whnf` runs. -/
theorem _root_.ConLeche.OpenStep.of_reduceNat (henv : EnvWF env) {nv : Option Nat} {e r : Expr}
    (hb : e.looseBVarsBounded 0 = true) (hw : WScoped d e)
    (hc : whnfCore (.verified lim) eager env d e = .ok e)
    (h : reduceNat (.verified lim) (pureFns (.verified lim) eager env) env d e = .ok (some r)) :
    OpenStep (.verified lim) eager env nv (· = 0) e r := by
  have hr := reduceNat_value h
  have hrb : r.looseBVarsBounded 0 = true := by rcases hr with ⟨l, rfl⟩ | rfl | rfl <;> rfl
  refine .of_closed hb hrb (fun d' _ => by rcases hr with ⟨l, rfl⟩ | rfl | rfl <;> simp [WScoped])
    fun d' hw' args _ ha => ?_
  obtain rfl := List.eq_nil_of_length_eq_zero ha
  refine (.single (.nat ?_ ?_))
  · exact (whnfCore_depth_inv henv hw'.to_wscopedB hw.to_wscopedB).trans hc
  · exact (reduceNat_depth_inv henv hw'.to_wscopedB hw.to_wscopedB).trans h

/-- δ outside the loops, for the term alone. -/
theorem _root_.ConLeche.OpenStep.of_delta (henv : EnvWF env) {nv : Option Nat} {e e₂ : Expr}
    (hb : e.looseBVarsBounded 0 = true) (hw : WScoped d e) (h : unfoldDefinition env e = some e₂)
    (hn : reduceNat (.verified lim) (pureFns (.verified lim) eager env) env d e = .ok none) :
    OpenStep (.verified lim) eager env nv (· = 0) e e₂ := by
  refine .of_closed hb (unfoldDefinition_looseBVars henv h hb)
    (fun d' hw' => unfoldDefinition_WScoped henv h hw') fun d' hw' args _ ha => ?_
  obtain rfl := List.eq_nil_of_length_eq_zero ha
  exact (.single (.delta h
    ((reduceNat_depth_inv henv hw'.to_wscopedB hw.to_wscopedB).trans hn)))

/-! ## The loop -/

theorem LRes.weaken {A B : Nat → Prop} {e v : Expr} {s s' : CState}
    (h : LRes (.verified lim) eager env A e v s s') (hB : ∀ n, B n → A n) :
    LRes (.verified lim) eager env B e v s s' :=
  ⟨h.step, h.memo.key, h.memo.val, h.memo.le.weaken hB⟩

/-- **`whnf`'s loop.** -/
theorem whnfLoop_run (henv : EnvWF env) (ih : SSimCSound (.verified lim) eager env r₀) (il : LSim lim eager env r₀) :
    ∀ (e : Expr) {v : Expr} {s s' : CState},
    CSOK (.verified lim) eager env s → InLoop s e → LTm s.loops.specs d e →
    whnfLoopI (mkFEnv env) r₀ .loops d e s = .ok (v, s') →
    LRes (.verified lim) eager env (· = 0) e v s s' ∧
      (isOpen e = false ∨ isOpen v = false → Hot s' → FinalOK (.verified lim) eager env s'.loops.specs v) ∧
      (¬ Hot s' → whnfLoopI (mkFEnv env) r₀ .full d e s = .ok (v, s')) := by
    refine whnfLoopI.fixpoint_induct (mkFEnv env) r₀ .loops d
      (fun f => ∀ e {v s s'}, CSOK (.verified lim) eager env s → InLoop s e → LTm s.loops.specs d e → f e s = .ok (v, s') →
        LRes (.verified lim) eager env (· = 0) e v s s' ∧
          (isOpen e = false ∨ isOpen v = false → Hot s' → FinalOK (.verified lim) eager env s'.loops.specs v) ∧
          (¬ Hot s' → whnfLoopI (mkFEnv env) r₀ .full d e s = .ok (v, s'))) ?_ ?_
    · exact admissible_pi_apply _ fun _ => admissible_pi _ fun _ => admissible_pi _ fun _ =>
        admissible_pi _ fun _ => admissible_pi _ fun _ => admissible_pi _ fun _ =>
        admissible_pi _ fun _ => CheckCM.admissible_run _ _ _
    intro f ihf e v s s' hs hh he h
    simp only at h
    rw [whnfLoopI_full]
    obtain ⟨e₁, s₁, h₁, h⟩ := run_bind.mp h
    obtain ⟨hr₁, hf₁⟩ := il.core hs hh he h₁
    have hin₁ := hr₁.inLoop hs he.ok hh
    have hl₁ := hr₁.ltm he
    have hr₁' : LRes (.verified lim) eager env (· = 0) e e₁ s s₁ := hr₁.weaken fun _ _ => trivial
    have hclosed : isOpen e = false → isOpen e₁ = false := fun ho => by
      rcases hr₁.inLoop (s := s) hs he.ok (.inr ho) with _ | h
      · refine isOpen_false.mpr (bounded_of_unspec hr₁.step.ok.loops.fulls hr₁.memo.val ?_)
        exact (hr₁.le' he.ok).bd 0 (he.closed hs.loops ho)
      · exact h
    -- the rest of the chain, from `e₂`
    have next : ∀ {e₂ : Expr} {s₂ : CState}, LRes (.verified lim) eager env (· = 0) e₁ e₂ s₁ s₂ →
        f e₂ s₂ = .ok (v, s') →
        LRes (.verified lim) eager env (· = 0) e v s s' ∧
          (isOpen e = false ∨ isOpen v = false → Hot s' → FinalOK (.verified lim) eager env s'.loops.specs v) ∧
          LStep (.verified lim) eager env s₂ s' ∧
          (¬ Hot s' → whnfLoopI (mkFEnv env) r₀ .full d e₂ s₂ = .ok (v, s')) := by
      intro e₂ s₂ hr₂ h
      have hr := hr₁'.trans hr₂ hs he.ok hh
      obtain ⟨h₃, h₄, h₅⟩ := ihf e₂ hr.step.ok (hr.inLoop hs he.ok hh) (hr.ltm he) h
      refine ⟨hr.trans h₃ hs he.ok hh, fun ho => h₄ (ho.imp (fun ho => ?_) id), h₃.step, h₅⟩
      refine isOpen_false.mpr (bounded_of_unspec hr.step.ok.loops.fulls hr.memo.val ?_)
      exact (hr.le' he.ok).bd 0 (he.closed hs.loops ho)
    -- the chain ends at `e₁`
    have fin : ∀ {s₂ : CState}, LStep (.verified lim) eager env s₁ s₂ →
        (isOpen e = false ∨ isOpen e₁ = false → reduceNat (.verified lim) (pureFns (.verified lim) eager env) env d (unspec s₁.loops.specs e₁) =
          .ok none) → LRes (.verified lim) eager env (· = 0) e e₁ s s₂ ∧
          (isOpen e = false ∨ isOpen e₁ = false → Hot s₂ → FinalOK (.verified lim) eager env s₂.loops.specs e₁) := by
      intro s₂ hst hn
      refine ⟨hr₁'.trans (.of hst hl₁.ok (hl₁.ok.grow hst.le)
        (by rw [unspec_grow hst.le hl₁.ok]; exact .refl _)) hs he.ok hh, fun ho hh₂ => ?_⟩
      refine .of_reduceNat henv (hst.ok.loops.lits hh₂) (hl₁.ok.grow hst.le) (hl₁.grow hst.le).ws ?_
      rw [unspec_grow hst.le hl₁.ok]; exact hn ho
    obtain ⟨b, s₂, h₂, h⟩ := run_bind.mp h
    obtain ⟨rfl, hb⟩ := isHotM_loops h₂
    obtain ⟨o, s₂, h₃, h⟩ := run_bind.mp h
    by_cases hot : Hot s₁
    · -- a recursor is specialised
      have hE := hr₁.step.ok.loops.lits hot
      rw [ite_eq_left (hb.mpr hot)] at h₃
      have hN := reduceNatLoop_run henv ih il hr₁.step.ok hot hl₁ h₃
      suffices h : LRes (.verified lim) eager env (· = 0) e v s s' ∧
          (isOpen e = false ∨ isOpen v = false → Hot s' → FinalOK (.verified lim) eager env s'.loops.specs v) ∧ Hot s' from
        ⟨h.1, h.2.1, fun hn => absurd h.2.2 hn⟩
      have hot₂ := hN.step.hot hot
      cases o with
      | some r =>
        obtain ⟨hval, hle⟩ := hN.value r rfl
        have hwr : WScoped 0 r := by rcases hval with ⟨l, rfl⟩ | rfl | rfl <;> simp [WScoped]
        have hr₂ : LRes (.verified lim) eager env (· = 0) e₁ r s₁ s₂ :=
          .of hN.step hl₁.ok (SpecOK_WScoped hwr 0) (by rw [unspec_WScoped hwr]; exact hle.toLe)
        simp only at h
        split at h
        · rename_i hlit
          obtain ⟨rfl, rfl⟩ := run_pure.mp h
          refine ⟨hr₁'.trans hr₂ hs he.ok hh, fun _ _ hs => ?_, hot₂⟩
          rcases hval with ⟨l, rfl⟩ | rfl | rfl <;> exact nomatch hs
        · obtain ⟨h₄, h₅, h₆, -⟩ := next hr₂ h
          exact ⟨h₄, h₅, h₆.hot hot₂⟩
      | none =>
        simp only at h
        obtain ⟨o, s₃, h₄, h⟩ := run_bind.mp h
        obtain ⟨b', s₄, h₅, h₄⟩ := run_bind.mp h₄
        obtain ⟨rfl, hb'⟩ := isHotM_loops h₅
        rw [ite_eq_left (hb'.mpr hot₂)] at h₄
        have hnat : isOpen e₁ = false → reduceNat (.verified lim) (pureFns (.verified lim) eager env) env d
            (unspec s₂.loops.specs e₁) = .ok none := fun ho => by
          rw [unspec_grow hN.step.le hl₁.ok]; exact hN.exact_ ho
        have hC := unfoldLoop_run henv il hN.step.ok hot₂ (hl₁.grow hN.step.le) (fun _ => hnat) h₄
        have hst := hN.step.trans hC.1
        cases o with
        | some e₂ =>
          have hr₂ : LRes (.verified lim) eager env (· = 0) e₁ e₂ s₁ s₃ := by
            refine (LRes.of hst hl₁.ok (hC.2 e₂ rfl).1 ?_).weaken fun _ _ => trivial
            have := (hC.2 e₂ rfl).2
            rw [unspec_grow hN.step.le hl₁.ok, hN.step.nv hot] at this; exact this.toLe
          obtain ⟨h₅, h₆, h₇, -⟩ := next hr₂ h
          exact ⟨h₅, h₆, h₇.hot (hst.hot hot)⟩
        | none =>
          obtain ⟨rfl, rfl⟩ := run_pure.mp h
          obtain ⟨h₅, h₆⟩ := fin hst fun ho => hN.exact_ (ho.elim hclosed id)
          exact ⟨h₅, h₆, hst.hot hot⟩
    · -- not yet
      rw [ite_eq_right (fun h => hot (hb.mp h))] at h₃
      have hn₀ : ¬ Hot s := fun h => hot (hr₁.step.hot h)
      have ho := hh.resolve_left hn₀
      have ho₁ := isOpen_false.mp (hin₁.resolve_left hot)
      have hw := he.ws
      rw [unspec_cold hn₀] at hw
      have hw₁ := hl₁.ws
      rw [unspec_cold hot] at hw₁
      have hcore : whnfCore (.verified lim) eager env d e₁ = .ok e₁ :=
        whnfCore_idem (run_sound (ih.whnfCoreFull hs hw) (hf₁ hot)).2.1
      obtain ⟨hs₂, hnat, hwo⟩ := run_sound (reduceNatC_spec ih hr₁.step.ok hw₁) h₃
      have hst₂ := LStep.of_cold hot hs₂
      cases o with
      | some r =>
        have hwr : WScoped d r := hwo
        have hr₂ : LRes (.verified lim) eager env (· = 0) e₁ r s₁ s₂ := by
          refine .of hst₂ hl₁.ok (SpecOK_WScoped hwr 0) ?_
          rw [unspec_cold hot, unspec_WScoped hwr]
          exact (OpenStep.of_reduceNat henv ho₁ hw₁ hcore hnat).toLe
        simp only at h
        split at h
        · rename_i hlit
          obtain ⟨rfl, rfl⟩ := run_pure.mp h
          refine ⟨hr₁'.trans hr₂ hs he.ok hh, fun _ _ hs => ?_, fun hn => ?_⟩
          · cases r with
            | lit l => exact nomatch hs
            | _ => exact absurd hlit Bool.false_ne_true
          · exact run_bind.mpr ⟨e₁, s₁, hf₁ hot, run_bind.mpr ⟨some r, s₂, h₃, by
              simp only; rw [ite_eq_left hlit]; rfl⟩⟩
        · rename_i hlit
          obtain ⟨h₄, h₅, h₆, h₇⟩ := next hr₂ h
          exact ⟨h₄, h₅, fun hn => run_bind.mpr ⟨e₁, s₁, hf₁ hot, run_bind.mpr ⟨some r, s₂, h₃, by
              simp only; rw [ite_eq_right hlit]; exact h₇ hn⟩⟩⟩
      | none =>
        simp only at h
        have hnat' : ∀ S : Array SpecRec, reduceNat (.verified lim) (pureFns (.verified lim) eager env) env d (unspec S e₁) =
            .ok none := fun S => by rw [unspec_WScoped hw₁]; exact hnat
        obtain ⟨o, s₃, h₄, h⟩ := run_bind.mp h
        obtain ⟨b', s₄, h₅, h₄⟩ := run_bind.mp h₄
        obtain ⟨rfl, hb'⟩ := isHotM_loops h₅
        by_cases hot₂ : Hot s₂
        · rw [ite_eq_left (hb'.mpr hot₂)] at h₄
          have hC := unfoldLoop_run henv il hs₂ hot₂ (hl₁.grow hst₂.le) (fun _ _ => hnat' _) h₄
          have hst := hst₂.trans hC.1
          have hot₃ := hC.1.hot hot₂
          cases o with
          | some e₂ =>
            have hr₂ : LRes (.verified lim) eager env (· = 0) e₁ e₂ s₁ s₃ := by
              refine (LRes.of hst hl₁.ok (hC.2 e₂ rfl).1 ?_).weaken fun _ _ => trivial
              have := (hC.2 e₂ rfl).2
              rw [unspec_grow hst₂.le hl₁.ok] at this
              exact this.toLe.nv_closed (by rw [unspec_cold hot]; exact ho₁)
            obtain ⟨h₅, h₆, h₇, -⟩ := next hr₂ h
            exact ⟨h₅, h₆, fun hn => absurd (h₇.hot hot₃) hn⟩
          | none =>
            obtain ⟨rfl, rfl⟩ := run_pure.mp h
            obtain ⟨h₅, h₆⟩ := fin hst fun _ => hnat' _
            exact ⟨h₅, h₆, fun hn => absurd hot₃ hn⟩
        · rw [ite_eq_right (fun h => hot₂ (hb'.mp h))] at h₄
          obtain ⟨hf₃, hu⟩ := run_spec (unfoldDefinitionC_spec hs₂.tables e₁) h₄
          have hs₃ := hs₂.fill hf₃
          have hst := hst₂.trans (.of_cold hot₂ hs₃)
          have hot₃ : ¬ Hot s₃ := by
            unfold Hot at hot₂ ⊢; rw [hf₃.loops]; exact hot₂
          cases o with
          | some e₂ =>
            have hwe₂ := unfoldDefinition_WScoped henv hu.symm hw₁
            have hr₂ : LRes (.verified lim) eager env (· = 0) e₁ e₂ s₁ s₃ := by
              refine .of hst hl₁.ok (SpecOK_WScoped hwe₂ 0) ?_
              rw [unspec_cold hot, unspec_WScoped hwe₂]
              exact (OpenStep.of_delta henv ho₁ hw₁ hu.symm hnat).toLe
            obtain ⟨h₅, h₆, -, h₇⟩ := next hr₂ h
            exact ⟨h₅, h₆, fun hn => run_bind.mpr ⟨e₁, s₁, hf₁ hot, run_bind.mpr ⟨none, s₂, h₃,
              run_bind.mpr ⟨some e₂, s₃, h₄, h₇ hn⟩⟩⟩⟩
          | none =>
            obtain ⟨rfl, rfl⟩ := run_pure.mp h
            obtain ⟨h₅, h₆⟩ := fin hst fun _ => hnat' _
            exact ⟨h₅, h₆, fun hn => run_bind.mpr ⟨e₁, s₁, hf₁ hot, run_bind.mpr ⟨none, s₂, h₃,
              run_bind.mpr ⟨none, s₃, h₄, rfl⟩⟩⟩⟩

/-- **`whnf`'s loop on a body**: its steps are the same whatever further arguments the body gets. -/
theorem whnfRuleLoop_run (henv : EnvWF env) (il : LSim lim eager env r₀) :
    ∀ (e : Expr) {v : Expr} {s s' : CState}, CSOK (.verified lim) eager env s → Hot s →
      LTm s.loops.specs d e → whnfRuleLoopI (mkFEnv env) r₀ d e s = .ok (v, s') →
      LRes (.verified lim) eager env AnyArgs e v s s' := by
  refine whnfRuleLoopI.fixpoint_induct (mkFEnv env) r₀ d
    (fun f => ∀ e {v s s'}, CSOK (.verified lim) eager env s → Hot s → LTm s.loops.specs d e →
      f e s = .ok (v, s') → LRes (.verified lim) eager env AnyArgs e v s s') ?_ ?_
  · exact admissible_pi_apply _ fun _ => admissible_pi _ fun _ => admissible_pi _ fun _ =>
      admissible_pi _ fun _ => admissible_pi _ fun _ => admissible_pi _ fun _ =>
      admissible_pi _ fun _ => CheckCM.admissible_run _ _ _
  intro f ihf e v s s' hs hh he h
  obtain ⟨e₁, s₁, h₁, h⟩ := run_bind.mp h
  have hr₁ := (il.core hs (.inl hh) he h₁).1
  have hh₁ := hr₁.step.hot hh
  have hl₁ := hr₁.ltm he
  obtain ⟨o, s₂, h₂, h⟩ := run_bind.mp h
  have hC := unfoldLoop_run (body := true) henv il hr₁.step.ok hh₁ hl₁ (fun h => nomatch h) h₂
  cases o with
  | some e₂ =>
    have hr := hr₁.trans (hC.res hl₁.ok) hs he.ok (.inl hh)
    exact hr.trans (ihf e₂ hr.step.ok (hr.step.hot hh) (hr.ltm he) h) hs he.ok (.inl hh)
  | none =>
    obtain ⟨rfl, rfl⟩ := run_pure.mp h
    exact hr₁.trans (.of hC.1 hl₁.ok (hl₁.ok.grow hC.1.le)
      (by rw [unspec_grow hC.1.le hl₁.ok]; exact .refl _)) hs he.ok (.inl hh)

/-! ## The entry points inside the loop -/

theorem whnfBodyLoops_run (henv : EnvWF env) (ih : SSimCSound (.verified lim) eager env r₀)
    (il : LSim lim eager env r₀)
    {e v : Expr} {s s' : CState} (hs : CSOK (.verified lim) eager env s) (hh : InLoop s e)
    (he : LTm s.loops.specs d e)
    (h : whnfBodyI (mkFEnv env) r₀ .loops d e s = .ok (v, s')) :
    LRes (.verified lim) eager env (· = 0) e v s s' ∧
      (isOpen e = false ∨ isOpen v = false → Hot s' → FinalOK (.verified lim) eager env s'.loops.specs v) ∧
      (¬ Hot s' → whnfBodyI (mkFEnv env) r₀ .full d e s = .ok (v, s')) := by
  rw [whnfBodyI.eq_def] at h ⊢
  exact whnfLoop_run henv ih il e hs hh he h

theorem LoopOK.storeWhnf {l : LoopState} (hl : LoopOK (.verified lim) eager env l) {k v : Expr}
    (h : MemoLe (.verified lim) eager env l.specs l.natVar (· = 0) k v)
    (hF : isOpen k = false ∨ isOpen v = false → FinalOK (.verified lim) eager env l.specs v) :
    LoopOK (.verified lim) eager env (l.storeWhnf k v) := by
  unfold LoopState.storeWhnf
  split
  · refine ⟨hl.lits, hl.specs, hl.hyps, hl.specIx, hl.projIx, hl.ruleC, hl.hotC, hl.coreC, hl.whnfC,
      hl.openCoreC, fun k' v' h' => ?_, hl.outC, hl.inC⟩
    simp only [Std.HashMap.getElem?_insert] at h'
    split at h'
    · rename_i heq
      obtain rfl := eq_of_beq heq
      obtain rfl := Option.some.inj h'
      exact ⟨h, fun ho => hF (.inr ho)⟩
    · exact hl.openWhnfC k' v' h'
  · rename_i ho
    have ho : isOpen k = false := by simpa using ho
    have hc := isOpen_false.mp ho
    refine ⟨hl.lits, hl.specs, hl.hyps, hl.specIx, hl.projIx, hl.ruleC, hl.hotC, hl.coreC,
      fun k' v' h' => ?_, hl.openCoreC, hl.openWhnfC, hl.outC, hl.inC⟩
    simp only [Std.HashMap.getElem?_insert] at h'
    split at h'
    · rename_i heq
      obtain rfl := eq_of_beq heq
      obtain rfl := Option.some.inj h'
      exact ⟨hc, ⟨h.key, h.val, h.le.nv_closed (unspec_bounded hl.outs h.key hc)⟩, hF (.inl ho)⟩
    · exact hl.whnfC k' v' h'

theorem storeInM_run {e r : Expr} {u : Unit} {s s' : CState} (hs : CSOK (.verified lim) eager env s)
    (h : MemoLe (.verified lim) eager env s.loops.specs s.loops.natVar (· = 0) e r)
    (hF : isOpen e = false ∨ isOpen r = false → FinalOK (.verified lim) eager env s.loops.specs r)
    (hr : storeInM e r s = .ok (u, s')) :
    LStep (.verified lim) eager env s s' ∧ s'.loops.specs = s.loops.specs := by
  have h' := Except.ok.inj hr
  injection h' with _ h'
  have hsp : (s.loops.storeWhnf e r).specs = s.loops.specs ∧
      (s.loops.storeWhnf e r).natVar = s.loops.natVar := by
    unfold LoopState.storeWhnf; split <;> exact ⟨rfl, rfl⟩
  rw [← h']
  exact ⟨⟨hs.setLoops (hs.loops.storeWhnf h hF), by show SpecsLe _ _; rw [hsp.1]; exact .refl _,
    fun _ => hsp.2⟩, hsp.1⟩

theorem FinalOK.of_not {v : Expr} (h : v.isNatSuccApp = false) : FinalOK (.verified lim) eager env S v :=
  fun hs => by rw [h] at hs; exact nomatch hs

theorem FinalOK.of_whnf (henv : EnvWF env) {e v : Expr} (hw : WScoped d v)
    (h : whnf (.verified lim) eager env d e = .ok v) : FinalOK (.verified lim) eager env S v := fun _ d' hw' => by
  rw [unspec_WScoped hw] at hw' ⊢
  rw [whnf_depth_inv henv hw'.to_wscopedB hw.to_wscopedB]; exact whnf_idem h

theorem lookupInM_run (henv : EnvWF env) {e : Expr} {o : Option Expr} {s s' : CState}
    (hs : CSOK (.verified lim) eager env s) (he : LTm s.loops.specs d e) (h : lookupInM e s = .ok (o, s')) :
    s = s' ∧ ∀ r, o = some r → LRes (.verified lim) eager env (· = 0) e r s s ∧
      (isOpen e = false ∨ isOpen r = false → FinalOK (.verified lim) eager env s.loops.specs r) := by
  unfold lookupInM at h
  replace h := run_get_bind.mp h
  split at h
  · rename_i ho
    obtain ⟨rfl, rfl⟩ := run_pure.mp h
    exact ⟨rfl, fun r hr => ⟨⟨.refl hs, (hs.loops.openWhnfC e r hr).1⟩, fun h => by
      refine (hs.loops.openWhnfC e r hr).2 (h.resolve_left fun h => ?_)
      rw [ho] at h; exact nomatch h⟩⟩
  rename_i ho
  have ho : isOpen e = false := by simpa using ho
  have hcl := isOpen_false.mp ho
  cases hm : s.loops.whnfC[e]? with
  | some x =>
    simp only [hm] at h
    obtain ⟨rfl, rfl⟩ := run_pure.mp h
    refine ⟨rfl, fun r hr => ?_⟩
    obtain rfl := Option.some.inj hr
    obtain ⟨-, h₁, h₂⟩ := hs.loops.whnfC e x hm
    exact ⟨⟨.refl hs, h₁.key, h₁.val, h₁.le.nv_closed (he.closed hs.loops ho)⟩, fun _ => h₂⟩
  | none =>
    simp only [hm] at h
    obtain ⟨rfl, rfl⟩ := run_pure.mp h
    refine ⟨rfl, fun r hr => ?_⟩
    split at hr
    · exact nomatch hr
    rename_i hms
    have hself : unspec s.loops.specs e = e := unspecL_of_not_mentions (by simpa using hms) []
    have hw := he.ws
    rw [hself] at hw
    have hrun : whnf (.verified lim) eager env d e = .ok r := hs.plain.whnfC e r hr d hw.to_wscopedB
    have hwr := whnf_WScoped henv hrun hw
    refine ⟨.of (.refl hs) he.ok (SpecOK_WScoped hwr 0) ?_, fun _ => .of_whnf henv hwr hrun⟩
    rw [hself, unspec_WScoped hwr]
    exact .of_whnf_at henv hcl hw hrun

/-! ### The entry points over the knot's own

One unfolding of the knot: every entry point's body, over the entry points `r₀` (those of the eager
tower: `rE`).  The fixpoint induction on the knot (`ssimC`) goes from a claim about `r₀` to the claim
about these. -/

/-- The bodies of the entry points, over the entry points `r₀`. -/
@[expose, instance_reducible] def stepFns (mode : CheckMode) (fe : FEnv) (eager : Bool)
    (r₀ rE : CoreFnsC) : CoreFnsC where
  whnfCore c d e := whnfCoreBodyI mode fe r₀ c d e
  whnf d e := if whnfEasy e then pure e
    else memoEI (·.whnfC) (fun st mp => { st with whnfC := mp }) (whnfTopI fe r₀) d e
  whnfIn d e := if whnfEasy e then pure e
    else do
      match ← lookupInM e with
      | some r => pure r
      | none =>
        let r ← whnfBodyI fe r₀ .loops d e
        storeInM e r
        pure r
  whnfRule d e := whnfRuleLoopI fe r₀ d e
  infer io d e := if io then
      memoEI (·.inferIOC) (fun st mp => { st with inferIOC := mp }) (inferBodyIOI fe r₀) d e
    else memoEI (·.inferC) (fun st mp => { st with inferC := mp }) (inferBodyI fe r₀ false) d e
  defeq d a b := memoBI (defeqBodyI mode fe eager r₀) d a b
  defeqE d a b := withEagerMemos eager (rE.defeq d a b)

section StepFns

variable {mode : CheckMode} {fe : FEnv} {rE : CoreFnsC} {d : Nat}

theorem stepFns_whnfCore {c : CoreAt} {e : Expr} :
    (stepFns mode fe eager r₀ rE).whnfCore c d e = whnfCoreBodyI mode fe r₀ c d e := rfl
theorem stepFns_whnf {e : Expr} : (stepFns mode fe eager r₀ rE).whnf d e =
    if whnfEasy e then pure e
    else memoEI (·.whnfC) (fun st mp => { st with whnfC := mp }) (whnfTopI fe r₀) d e := rfl
theorem stepFns_whnfIn {e : Expr} : (stepFns mode fe eager r₀ rE).whnfIn d e =
    (if whnfEasy e then pure e
    else do
      match ← lookupInM e with
      | some r => pure r
      | none =>
        let r ← whnfBodyI fe r₀ .loops d e
        storeInM e r
        pure r) := rfl
theorem stepFns_infer {io : Bool} {e : Expr} : (stepFns mode fe eager r₀ rE).infer io d e =
    if io then
      memoEI (·.inferIOC) (fun st mp => { st with inferIOC := mp }) (inferBodyIOI fe r₀) d e
    else memoEI (·.inferC) (fun st mp => { st with inferC := mp }) (inferBodyI fe r₀ false) d e :=
  rfl
theorem stepFns_defeq {a b : Expr} : (stepFns mode fe eager r₀ rE).defeq d a b =
    memoBI (defeqBodyI mode fe eager r₀) d a b := rfl

end StepFns

theorem whnfIn_run (henv : EnvWF env) (ih : SSimCSound (.verified lim) eager env r₀) (il : LSim lim eager env r₀)
    {rE : CoreFnsC} {e v : Expr} {s s' : CState} (hs : CSOK (.verified lim) eager env s) (hh : Hot s)
    (he : LTm s.loops.specs d e)
    (h : (stepFns .verified (mkFEnv env) eager r₀ rE).whnfIn d e s = .ok (v, s')) :
    LRes (.verified lim) eager env (· = 0) e v s s' ∧
      (isOpen e = false ∨ isOpen v = false → FinalOK (.verified lim) eager env s'.loops.specs v) := by
  rw [stepFns_whnfIn] at h
  split at h
  · rename_i heasy
    obtain ⟨rfl, rfl⟩ := run_pure.mp h
    refine ⟨.of (.refl hs) he.ok he.ok (.refl _), fun _ => .of_not ?_⟩
    cases e with
    | app => exact absurd heasy Bool.false_ne_true
    | _ => rfl
  obtain ⟨o, s₁, h₁, h⟩ := run_bind.mp h
  obtain ⟨rfl, hm⟩ := lookupInM_run henv hs he h₁
  cases o with
  | some r =>
    obtain ⟨rfl, rfl⟩ := run_pure.mp h
    obtain ⟨h₂, h₃⟩ := hm r rfl
    exact ⟨h₂, h₃⟩
  | none =>
    simp only at h
    obtain ⟨r, s₁, h₂, h⟩ := run_bind.mp h
    obtain ⟨u, s₂, h₃, h⟩ := run_bind.mp h
    obtain ⟨rfl, rfl⟩ := run_pure.mp h
    obtain ⟨hr, hF, -⟩ := whnfBodyLoops_run henv ih il hs (.inl hh) he h₂
    have hot₁ := hr.step.hot hh
    obtain ⟨hst, hsp⟩ := storeInM_run hr.step.ok (by rw [hr.step.nv hh]; exact hr.memo)
      (fun ho => hF ho hot₁) h₃
    refine ⟨.of (hr.step.trans hst) he.ok (hr.memo.val.grow hst.le) (by rw [hsp]; exact hr.le' he.ok),
      fun hb => ?_⟩
    rw [hsp]; exact hF hb hot₁

/-- What the entry points keep, the bodies over them keep: those of the eager tower (`rE`) too, from
which the eager comparison starts. -/
theorem KeepsC.step {S : Array SpecRec} {mode : CheckMode} {fe : FEnv} {rE : CoreFnsC}
    (h : KeepsC S r₀) (hE : KeepsC S rE) : KeepsC S (stepFns mode fe eager r₀ rE) where
  whnfCore := whnfCoreBodyI_keeps h
  whnf d e := by
    rw [stepFns_whnf]
    split
    · vcgen
    · exact memoEI_keeps S (set' := fun st mp => { st with whnfC := mp }) (fun _ _ => rfl)
        (whnfTopI_keeps h) d e
  whnfIn d e := by
    rw [stepFns_whnfIn]
    vcgen [lookupInM_keeps S, whnfBodyI, whnfLoopI_keeps h, storeInM_keeps S]
  whnfRule := whnfRuleLoopI_keeps h
  infer io d e := by
    rw [stepFns_infer]
    split
    · exact memoEI_keeps S (set' := fun st mp => { st with inferIOC := mp }) (fun _ _ => rfl)
        (inferBodyIOI_keeps h) d e
    · exact memoEI_keeps S (set' := fun st mp => { st with inferC := mp }) (fun _ _ => rfl)
        (inferBodyI_keeps h _) d e
  defeq := memoBI_keeps S (defeqBodyI_keeps h)
  defeqE d a b := withEagerMemos_keeps S fun _ => hE.defeq d a b

/-- **The loops' entry points, one unfolding on.** -/
theorem LSim.step (henv : EnvWF env) (ih : SSimCSound (.verified lim) eager env r₀) (il : LSim lim eager env r₀)
    {rE : CoreFnsC} (hE : ∀ S, KeepsC S rE) :
    LSim lim eager env (stepFns .verified (mkFEnv env) eager r₀ rE) where
  core hs hh he h := whnfCoreLoops_run henv ih il hs hh he h
  inn hs hh he h := whnfIn_run henv ih il hs hh he h
  rule hs hh he h := whnfRuleLoop_run henv il _ hs hh he h
  keeps S := (il.keeps S).step (hE S)

/-! ## The way out -/

theorem enterLoop_run {e e' : Expr} {o : Option Expr} {s s' : CState} (hs : CSOK (.verified lim) eager env s)
    (he : WScoped d e) (h : enterLoopM e s = .ok ((e', o), s')) :
    s = s' ∧ SpecOK s.loops.specs e' 0 ∧ unspec s.loops.specs e' = e ∧ s.loops.whnfC[e']? = o := by
  unfold enterLoopM at h
  replace h := run_get_bind.mp h
  obtain ⟨hp, rfl⟩ := run_pure.mp h
  injection hp with h₁ h₂
  subst h₁
  refine ⟨rfl, ?_⟩
  cases hi : s.loops.inC[e]? with
  | none =>
    rw [hi] at h₂
    exact ⟨SpecOK_WScoped he 0, unspec_WScoped he, h₂⟩
  | some x =>
    rw [hi] at h₂
    obtain ⟨h₃, h₄⟩ := hs.loops.inC e x hi
    exact ⟨h₃, h₄, h₂⟩

/-- **The loop's answer for a term that enters it.** -/
theorem whnfEnter_run (ih : SSimCSound (.verified lim) eager env r₀) (il : LSim lim eager env r₀)
    (henv : EnvWF env) {e r : Expr} {s₀ s₁ : CState} (hs : CSOK (.verified lim) eager env s₀)
    (hw : WScoped d e) (ho : isOpen e = false) (h₁ : whnfEnterI (mkFEnv env) r₀ d e s₀ = .ok (r, s₁)) :
    ∃ e', SpecOK s₀.loops.specs e' 0 ∧ unspec s₀.loops.specs e' = e ∧
      LRes (.verified lim) eager env (· = 0) e' r s₀ s₁ ∧ (Hot s₁ → FinalOK (.verified lim) eager env s₁.loops.specs r) ∧
      (¬ Hot s₁ → whnfBodyI (mkFEnv env) r₀ .full d e s₀ = .ok (r, s₁)) := by
  rw [whnfEnterI.eq_def] at h₁
  obtain ⟨b, s₂, h₂, h₁⟩ := run_bind.mp h₁
  obtain ⟨rfl, rfl⟩ := run_hasSpecs.mp h₂
  split at h₁
  · rename_i hc
    have hn : ¬ Hot s₂ := by
      simp only [Bool.not_not, Array.isEmpty_iff] at hc; exact fun h => h hc
    have hself := unspec_cold hn e
    obtain ⟨hr, hF, hfull⟩ := whnfBodyLoops_run henv ih il hs (.inr ho)
      (.of_WScoped hw) h₁
    exact ⟨e, SpecOK_WScoped hw 0, hself, hr, hF (.inl ho), hfull⟩
  · rename_i hc
    have hh : Hot s₂ := by
      simp only [Bool.not_not, Array.isEmpty_iff] at hc; exact hc
    obtain ⟨⟨e', o⟩, s₃, h₃, h₁⟩ := run_bind.mp h₁
    obtain ⟨rfl, hok, hu, ho'⟩ := enterLoop_run hs hw h₃
    have he' : LTm s₂.loops.specs d e' := ⟨hok, by rw [hu]; exact hw⟩
    have hop : isOpen e' = false := isOpen_false.mpr
      (bounded_of_unspec hs.loops.fulls hok (by rw [hu]; exact isOpen_false.mp ho))
    cases o with
    | some x =>
      obtain ⟨rfl, rfl⟩ := run_pure.mp h₁
      obtain ⟨-, h₄, h₅⟩ := hs.loops.whnfC e' x ho'
      exact ⟨e', hok, hu, ⟨.refl hs, h₄.key, h₄.val, h₄.le.nv_closed (he'.closed hs.loops hop)⟩,
        fun _ => h₅, fun hn => absurd hh hn⟩
    | none =>
      obtain ⟨hr, hF, -⟩ := whnfBodyLoops_run henv ih il hs (.inl hh) he' h₁
      exact ⟨e', hok, hu, hr, hF (.inl hop), fun hn => absurd (hr.step.hot hh) hn⟩

/-- **`whnf`, with its loops run specialised, answers what the pure `whnf` answers.** -/
theorem whnfTopC_spec (ih : SSimCSound (.verified lim) eager env r₀) (il : LSim lim eager env r₀)
    (henv : EnvWF env) :
    BodySpec (.verified lim) eager env (whnfTopI (mkFEnv env) r₀)
      (whnfBody (.verified lim) (pureFns (.verified lim) eager env) env) := by
  intro s₀ d e hs hw
  refine triple_iff_run.mpr fun v s' h => ?_
  have plain : ∀ {s : CState}, CSOK (.verified lim) eager env s →
      whnfBodyI (mkFEnv env) r₀ .full d e s = .ok (v, s') →
      CSOK (.verified lim) eager env s' ∧ whnfBody (.verified lim) (pureFns (.verified lim) eager env) env d e = .ok v ∧
        WScoped d v := fun hs h => run_spec (whnfBodyC_spec ih henv hs hw) h
  rw [whnfTopI.eq_def] at h
  replace h := run_get_bind.mp h
  split at h
  · exact plain hs h
  rename_i hc
  have ho : isOpen e = false := by
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc; exact hc.1
  clear hc
  obtain ⟨r, s₁, h₁, h⟩ := run_bind.mp h
  -- the loop's answer
  obtain ⟨e', hok, hu, hr, hF, hfull⟩ := whnfEnter_run ih il henv hs hw ho h₁
  obtain ⟨b, s₂, h₂, h⟩ := run_bind.mp h
  obtain ⟨rfl, rfl⟩ := run_hasSpecs.mp h₂
  split at h
  · rename_i hc
    have hn : ¬ Hot s₂ := by
      simp only [Bool.not_not, Array.isEmpty_iff] at hc; exact fun h => h hc
    obtain ⟨rfl, rfl⟩ := run_pure.mp h
    exact plain hs (hfull hn)
  rename_i hc
  have hh : Hot s₂ := by
    simp only [Bool.not_not, Array.isEmpty_iff] at hc; exact hc
  split at h
  · rename_i ha
    obtain ⟨rfl, hs', -⟩ := unspecM_run hr.step.ok hr.memo.val h
    have hE := hr.step.ok.loops.lits hh
    have hle := hr.le' hok
    rw [hu] at hle
    have hwr := hle.ws d hw
    have hrun : whnf (.verified lim) eager env d e = .ok (unspec s₂.loops.specs r) :=
      hle.exact rfl hE (A := (· = 0)) rfl (isOpen_false.mp ho) hw
        (whnf_answer hE hr.memo.val ha (hF hh) hwr) (isWhnfAnswer_good hr.memo.val ha).2
    exact ⟨hs', by rw [← whnf_unfold]; exact hrun, hwr⟩
  · exact plain hr.step.ok h

end ConLeche.Cached
