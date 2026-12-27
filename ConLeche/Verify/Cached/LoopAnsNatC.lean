module

public import ConLeche.Verify.Cached.LoopAnsC
public import ConLeche.Verify.Cached.LoopNatC
import ConLeche.Verify.Cached.GuardsC
import ConLeche.Verify.Cached.LoopIotaC
import ConLeche.Verify.EnvBound
import ConLeche.Verify.ExceptBind
import ConLeche.Verify.InferLemmas

public section

/-!
# The loops answer: the operations on literals
-/

namespace ConLeche.Cached

open ConLeche Expr Std.WP
open scoped Lean.Order

variable {lim : Nat} {eager : Bool} {env : Env} {G : CoreFns} {r₀ : CoreFnsC} {d : Nat}

/-- An argument of an operation is evaluated where the specification does; and if the loop's answer is a
literal, it is the specification's. -/
theorem whnfArg_ans (C : Ctx lim eager env G r₀) {e z v : Expr} {σ : List Expr} {s : CState}
    (hs : CSOK (.verified lim) eager env s) (hh : HasSpecs s) (he : LTm s.loops.specs d e)
    (hz : Inst lim eager env d s σ e [] z) (hg : G.whnf d z = .ok v) :
    ∃ w s', whnfArgI (mkFEnv env) r₀ .loops d e s = .ok (w, s') ∧ LStep (.verified lim) eager env s s' ∧
      (LitArg w → v = w) := by
  have hE := hs.loops.lits hh
  have key : Ans (whnfArgI (mkFEnv env) r₀ .loops d e) s := by
    rw [whnfArgI.eq_def]
    refine ((C.asked hg).inn hs hh he hz).bind fun w s₁ h₁ => ?_
    have hw := (C.loops.inn hs hh he h₁).1
    split
    · exact .pure _ _
    rename_i hc
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
    have hcl := he.closed hs.loops hc.1.2
    obtain rfl := hz.eq_closed hcl
    refine (unspecM_ans _ _).bind fun out s₂ h₂ => ?_
    have he₁ := he.grow hw.step.le
    obtain ⟨rfl, hs₂, -⟩ := unspecM_run hw.step.ok he₁.ok h₂
    refine outsideM_ans hs₂ fun s₃ hs₃ => .of_total (C.total.whnf hs₃ he₁.ws fun _ => ⟨v, ?_⟩)
    rw [unspec_grow hw.step.le he.ok]; exact hg
  obtain ⟨w, s', h⟩ := key
  have hA := whnfArg_run C.henv C.sound C.loops hs hh he h
  refine ⟨w, s', h, hA.step, fun hl => ?_⟩
  have hle := hA.le
  rw [hl.unspec] at hle
  have := hl.inst hE hle hz.closing he.ws hz.bd
  have h' := C.whnf_le hg
  rw [hz.eq] at h'
  exact Except.ok.inj (h'.symm.trans this)

/-- **The operations on literals answer** where the specification's do. -/
theorem reduceNat_ans (C : Ctx lim eager env G r₀) {e z : Expr} {o : Option Expr} {σ : List Expr} {s : CState}
    (hs : CSOK (.verified lim) eager env s) (hh : HasSpecs s) (he : LTm s.loops.specs d e)
    (hz : Inst lim eager env d s σ e [] z) (hN : reduceNat (.verified lim) G env d z = .ok o) :
    Ans (reduceNatI (mkFEnv env) r₀ .loops d e) s := by
  have limit : ∀ {s : CState} {f : Nat → CheckCM (Option Expr)}, CSOK (.verified lim) eager env s →
      Ans (f (CoreConfig.verified lim).maxNatSize) s → Ans (maxNatSizeM >>= f) s := fun {s f} hs h => by
    refine Ans.step (x := maxNatSizeM) (s₁ := s) (a := s.maxNatSize) (by rw [maxNatSizeM]; rfl) ?_
    rw [hs.limit]; exact h
  rw [reduceNatI.eq_def]
  cases e with
  | app f₁ b =>
    cases f₁ with
    | const c us =>
      cases us with
      | cons _ _ => exact .pure _ _
      | nil =>
        have hb : LTm s.loops.specs d b := ⟨he.ok.2, by
          have := he.ws; rw [unspec_app (by trivial)] at this; simp only [WScoped] at this; exact this.2⟩
        have hbd : (Expr.app (.const c []) (unspec s.loops.specs b)).looseBVarsBounded σ.length = true := hz.bd
        simp only [looseBVarsBounded, Bool.and_eq_true] at hbd
        have hib : Inst lim eager env d s σ b [] _ := ⟨hz.closing, hbd.2, by simp [InstArgs], rfl⟩
        have hzeq : z = .app (.const c []) (mkAppN ((unspec s.loops.specs b).instantiateLift σ) []) := hz.eq
        generalize mkAppN ((unspec s.loops.specs b).instantiateLift σ) [] = B at hib hzeq
        subst hzeq
        unfold reduceNat at hN
        dsimp only
        refine Ans.step (x := pure _) rfl ?_
        split
        · rename_i hc
          rw [mkFEnv_natLit] at hc
          rw [ite_eq_left hc] at hN
          obtain ⟨v, hg, hN⟩ := exceptBind_ok hN
          obtain ⟨w, s₁, h₁, hst, hv⟩ := whnfArg_ans C hs hh hb hib hg
          refine Ans.step h₁ (Ans.step (x := pure _) rfl ?_)
          rw [rawNatLitC?_spec]
          cases hr : rawNatLit? w with
          | none => exact .pure _ _
          | some n =>
            obtain rfl := hv (rawNatLit_arg hr)
            rw [hr] at hN
            dsimp only at hN ⊢
            refine limit hst.ok ?_
            split
            · rename_i hbig; rw [ite_eq_left hbig] at hN; exact nomatch hN
            · exact .pure _ _
        rename_i hns
        rw [mkFEnv_natLit] at hns
        rw [ite_eq_right hns] at hN
        split
        · rename_i hc
          rw [nameIsC_eq] at hc
          rw [ite_eq_left (of_decide_eq_true hc)] at hN
          obtain ⟨v, hg, hN⟩ := exceptBind_ok hN
          obtain ⟨w, s₁, h₁, hst, hv⟩ := whnfArg_ans C hs hh hb hib hg
          refine Ans.step h₁ (Ans.step (x := pure _) rfl ?_)
          split <;> exact .pure _ _
        · exact .pure _ _
    | app f₂ a =>
      cases f₂ with
      | const c us =>
        cases us with
        | cons _ _ => exact .pure _ _
        | nil =>
          have hok : SpecOK s.loops.specs (.app (.const c []) a) 0 := ⟨trivial, he.ok.1.2⟩
          have hws := he.ws
          rw [unspec_app hok, unspec_app (by trivial)] at hws
          simp only [WScoped] at hws
          have ha : LTm s.loops.specs d a := ⟨he.ok.1.2, hws.1.2⟩
          have hb : LTm s.loops.specs d b := ⟨he.ok.2, hws.2⟩
          have hbd : (Expr.app (.app (.const c []) (unspec s.loops.specs a))
            (unspec s.loops.specs b)).looseBVarsBounded σ.length = true := hz.bd
          simp only [looseBVarsBounded, Bool.and_eq_true] at hbd
          have hia : Inst lim eager env d s σ a [] _ := ⟨hz.closing, hbd.1.2, by simp [InstArgs], rfl⟩
          have hib : Inst lim eager env d s σ b [] _ := ⟨hz.closing, hbd.2, by simp [InstArgs], rfl⟩
          have hzeq : z = .app (.app (.const c []) (mkAppN ((unspec s.loops.specs a).instantiateLift σ) []))
              (mkAppN ((unspec s.loops.specs b).instantiateLift σ) []) := hz.eq
          generalize mkAppN ((unspec s.loops.specs a).instantiateLift σ) [] = A at hia hzeq
          generalize mkAppN ((unspec s.loops.specs b).instantiateLift σ) [] = B at hib hzeq
          subst hzeq
          unfold reduceNat at hN
          dsimp only
          cases hop : NatBinOp.ofName? c with
          | some op =>
            obtain ⟨hc, hres⟩ := NatBinOp.ofName?_some hop
            rw [ite_eq_left hc] at hN
            obtain ⟨v₁, hg₁, hN⟩ := exceptBind_ok hN
            obtain ⟨w₁, s₁, h₁, hst₁, hv₁⟩ := whnfArg_ans C hs hh ha hia hg₁
            refine Ans.step h₁ (Ans.step (x := pure _) rfl ?_)
            rw [rawNatLitC?_spec]
            cases hr₁ : rawNatLit? w₁ with
            | none => exact .pure _ _
            | some n₁ =>
              obtain rfl := hv₁ (rawNatLit_arg hr₁)
              rw [hr₁] at hN
              dsimp only at hN ⊢
              obtain ⟨v₂, hg₂, hN⟩ := exceptBind_ok hN
              obtain ⟨σ₁, hib₁⟩ := hib.grow hst₁ hs (.inl hh) hb
              obtain ⟨w₂, s₂, h₂, hst₂, hv₂⟩ :=
                whnfArg_ans C hst₁.ok (hst₁.hasSpecs hh) (hb.grow hst₁.le) hib₁ hg₂
              refine Ans.step h₂ (Ans.step (x := pure _) rfl ?_)
              rw [rawNatLitC?_spec]
              cases hr₂ : rawNatLit? w₂ with
              | none => exact .pure _ _
              | some n₂ =>
                obtain rfl := hv₂ (rawNatLit_arg hr₂)
                rw [hr₂] at hN
                dsimp only at hN ⊢
                rw [NatBinOp.refusal_eq hop] at hN
                refine limit hst₂.ok ?_
                split
                · rename_i herr; rw [herr] at hN; exact nomatch hN
                · rename_i herr
                  rw [herr, hres] at hN
                  dsimp only at hN
                  rw [NatBinOp.resultRefused_eq hop] at hN
                  refine Ans.step (x := pure _) rfl ?_
                  split
                  · rename_i hbig; rw [ite_eq_left hbig] at hN; exact nomatch hN
                  · exact .pure _ _
          | none =>
            have hc := NatBinOp.ofName?_none hop
            rw [ite_eq_right hc] at hN
            dsimp only
            split
            · rename_i hc'
              rw [nameIsC_eq] at hc'
              rw [ite_eq_left (of_decide_eq_true hc')] at hN
              obtain ⟨v₁, hg₁, hN⟩ := exceptBind_ok hN
              obtain ⟨w₁, s₁, h₁, hst₁, hv₁⟩ := whnfArg_ans C hs hh ha hia hg₁
              refine Ans.step h₁ (Ans.step (x := pure _) rfl ?_)
              cases hr₁ : rawByteLit? w₁ with
              | none => exact .pure _ _
              | some n₁ =>
                obtain rfl := hv₁ (rawByteLit_arg hr₁)
                rw [hr₁] at hN
                dsimp only at hN ⊢
                obtain ⟨v₂, hg₂, hN⟩ := exceptBind_ok hN
                obtain ⟨σ₁, hib₁⟩ := hib.grow hst₁ hs (.inl hh) hb
                obtain ⟨w₂, s₂, h₂, hst₂, hv₂⟩ :=
                  whnfArg_ans C hst₁.ok (hst₁.hasSpecs hh) (hb.grow hst₁.le) hib₁ hg₂
                refine Ans.step h₂ (Ans.step (x := pure _) rfl ?_)
                split <;> exact .pure _ _
            · exact .pure _ _
      | _ => exact .pure _ _
    | _ => exact .pure _ _
  | _ => exact .pure _ _

/-- No operation on literals is at the head. -/
theorem reduceNat_ans_other {e : Expr} {s : CState}
    (h : ∀ c us, e.getAppFn = .const c us → c ∉ litOpNames ∧ c ≠ natSuccName) :
    Ans (reduceNatI (mkFEnv env) r₀ .loops d e) s := by
  rw [reduceNatI.eq_def]
  split
  · split
    · rename_i c us
      obtain ⟨h₁, h₂⟩ := h c us rfl
      split
      · exact .pure _ _
      refine Ans.step (x := pure _) rfl ?_
      split
      · rename_i hc; exact absurd hc.1 h₂
      split
      · rename_i hc
        rw [nameIsC_eq] at hc
        exact absurd (of_decide_eq_true hc ▸ by decide) h₁
      · exact .pure _ _
    · split
      · rename_i c us
        obtain ⟨h₁, -⟩ := h c us rfl
        split
        · exact .pure _ _
        split
        · rename_i op hop
          refine absurd ?_ h₁
          rcases (NatBinOp.ofName?_some hop).1 with
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        · split
          · rename_i hc
            rw [nameIsC_eq] at hc
            exact absurd (of_decide_eq_true hc ▸ by decide) h₁
          · exact .pure _ _
      · exact .pure _ _
    · exact .pure _ _
  · exact .pure _ _

end ConLeche.Cached
