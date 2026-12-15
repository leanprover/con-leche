module

public import ConLeche.Model.Inductives.GenRunRowsMF
import ConLeche.Model.Inductives.GenRuleDec
import ConLeche.Verify.Inductives.GenRecCons
import ConLeche.Verify.EnvExt.Reads

public section

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (FitsS)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal RecRule TargetMajor BlockShape
  ClassGen ClassCtor ClassRead GenRecRun NestState mkFEnv)

universe w

variable {V : Type w} [SetTheory V]

/-! ## 1. Resolution, annotations forgotten, under instantiation -/

theorem RNF.instantiate1 {env : Env} {v e : Expr} (hv : RNF env v) (he : RNF env e) (k : Nat) :
    RNF env (e.instantiate1 v k) := by
  unfold RNF at *
  have h : stripTys (e.instantiate1 v k) = (stripTys e).instantiate1 (stripTys v) k := by
    clear he hv
    induction e generalizing k <;>
      simp_all only [stripTys, Expr.replaceFVars, Option.getD_some, Expr.instantiate1]
    split
    · rfl
    · split <;> rfl
  rw [h]
  exact ConLeche.Verify.res_instantiate1 hv _ k he

theorem RNF.instPisWith {env : Env} :
    ∀ {as : List Expr} {e r : Expr}, (∀ a ∈ as, RNF env a) → RNF env e →
      ConLeche.instPisWith as e = some r → RNF env r
  | [], e, r, _, he, h => by
    simp only [ConLeche.instPisWith, Option.some.injEq] at h; subst h; exact he
  | a :: as, e, r, has, he, h => by
    match e, h with
    | .forallE t b, h =>
      have h' : ConLeche.instPisWith as (b.instantiate1 a) = some r := h
      have hb : RNF env b := by
        simp only [RNF, stripTys, Expr.replaceFVars, Expr.constsResolve, Bool.and_eq_true] at he
        exact he.2
      exact RNF.instPisWith (fun x hx => has x (List.mem_cons_of_mem _ hx))
        (RNF.instantiate1 (has a List.mem_cons_self) hb 0) h'

/-! ## 2. `declRnf` -/

variable {envI envC : Env} {pp : BlockShape} {nb : Bool} {pos : NestState}
  {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}

/-- **The parameters of recursor `c`'s class resolve** (annotations forgotten): they are
arguments of the major domain of its stored type, which `classConstOk` resolved. -/
theorem genRun_ds_rnf
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    {c : Nat} (hc : c < out.length) : ∀ d ∈ (genCi R.g R.rd c).ds, RNF envC d := by
  obtain ⟨rc, cls, gty, rhss, -, hcls, -, -, hgty, -, -, hok, -⟩ := R.out_at hc
  have hcl : genClsOf R.rd c = cls := by
    simp [genClsOf, List.getD_eq_getElem?_getD, hcls]
  obtain ⟨-, -, -, -, -, hres, -⟩ := ConLeche.classConstOk_inv hok
  have hR : RNF envC gty := RNF.of_constsResolve hres
  unfold ConLeche.classGenRecTy at hgty
  obtain ⟨⟨ifs, maj⟩, hmaj, hgty⟩ := Option.bind_eq_some_iff.mp hgty
  simp only [Option.pure_def, Option.some.injEq] at hgty
  rw [← hgty] at hR
  have hRm : RNF envC maj :=
    ((RNF.closeTelescope _ _ _).mp hR).1 maj (List.mem_append_right _ List.mem_cons_self)
  obtain ⟨-, -, -, -, rfl⟩ := ConLeche.ClassGen.major_inv hmaj
  intro d hd
  rw [genCi, hcl] at hd
  exact ((RNF.mkAppN _ _).mp hRm).2 d (List.mem_append_left _ hd)

end ConLeche.Model
