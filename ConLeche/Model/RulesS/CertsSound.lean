module

public import ConLeche.Model.RulesS.Kit
import ConLeche.Kernel.PropRead

public section

/-!
# The telescope checks and `DefEqList` over `eval` (task NOTERM, wave B)

`Model/Rules/CertsSound.lean` on values: the arity-checked telescope (a spine of a member that
is not the point fits the telescope: `fit_of_spine`), the full-grade certificate `CertsF`
(each slot's comparison is between two types, so the conditional `DefEqSem` decides it), and
`DefEqList` (pointwise).
-/

namespace ConLeche.Model.RulesS
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (Env Expr Name Level BVarIdx push ρ₀)
open ConLeche.SetTheory.Tower (TeleS FitsS)
open ConLeche.Rules

universe w

variable {V : Type w} [SetTheory V] {M : Name → List Nat → V} {φ : Name → Nat}

/-- The checker's arity test (`Expr.peelPis`, no substitution) is `stripPis`'s. -/
theorem stripPis_isSome_of_peelPis :
    ∀ {n : Nat} {T : Expr}, (Expr.peelPis n T).isSome = true → (T.stripPis n).isSome = true
  | 0, _, _ => by simp [Expr.stripPis]
  | n + 1, .forallE _ b, h => by
    simp only [Expr.stripPis, Option.isSome_map]
    exact stripPis_isSome_of_peelPis (by simpa [Expr.peelPis] using h)
  | _ + 1, .bvar _, h | _ + 1, .fvar _ _, h | _ + 1, .sort _, h
  | _ + 1, .const _ _, h | _ + 1, .app _ _, h | _ + 1, .lam _ _, h
  | _ + 1, .letE _ _ _, h | _ + 1, .lit _, h | _ + 1, .proj _ _ _, h => by
    simp [Expr.peelPis] at h

/-- A spine of the point is the point. -/
theorem appList_pt : ∀ as : List V, appList (pt : V) as = pt
  | [] => rfl
  | a :: as => by rw [appList_cons, app_pt, appList_pt as]

/-- **A member of a graded ∀-telescope whose spine is applicable and not the point fits the
telescope**: every prefix of the spine is not the point, so it is a graph whose domain the
application clause reads the argument off (`AppliesTo.mem`). -/
theorem fit_of_spine {σ : Nat → V} : ∀ (vs : List V) {T : Expr} {ρ : BVarIdx → V} {f : V},
    (T.stripPis vs.length).isSome = true → WellDenoted M φ σ ρ T → f ∈ˢ eval M φ σ ρ T →
    SpineOk f vs → appList f vs ≠ pt →
    FitsS (evalTele M φ σ vs.length ρ T) vs ∧
      WellDenoted M φ σ (pushList vs ρ) (piBody vs.length T)
  | [], _, _, _, _, hw, _, _, _ => ⟨trivial, hw⟩
  | v :: vs, .forallE A B, ρ, f, hs, hw, hf, hsp, hne => by
    simp only [List.length_cons, Expr.stripPis, Option.isSome_map] at hs
    obtain ⟨hap, hsp'⟩ := hsp
    rw [appList_cons] at hne
    have hfv : SetTheory.app f v ≠ pt := fun h => hne (by rw [h, appList_pt])
    have hfne : f ≠ pt := fun h => hfv (by rw [h, app_pt])
    rw [eval_forallE] at hf
    rw [WD_forallE] at hw
    have hvA : v ∈ˢ eval M φ σ ρ A := hap.mem (mem_piSet_of_mem_piV hf hfne)
    obtain ⟨h1, h2⟩ := fit_of_spine vs hs (hw.2.2.1 v hvA) (app_mem_piV hf hvA) hsp' hne
    exact ⟨by simp only [List.length_cons, evalTele, FitsS_cons]; exact ⟨hvA, h1⟩, h2⟩
  | _ :: _, .bvar _, _, _, hs, _, _, _, _ | _ :: _, .fvar _ _, _, _, hs, _, _, _, _
  | _ :: _, .sort _, _, _, hs, _, _, _, _ | _ :: _, .const _ _, _, _, hs, _, _, _, _
  | _ :: _, .app _ _, _, _, hs, _, _, _, _ | _ :: _, .lam _ _, _, _, hs, _, _, _, _
  | _ :: _, .letE _ _ _, _, _, hs, _, _, _, _ | _ :: _, .lit _, _, _, hs, _, _, _, _
  | _ :: _, .proj _ _ _, _, _, hs, _, _, _, _ => by simp [Expr.stripPis] at hs

/-- **The arity check** (`teleArityOk`): no certificate, the telescope's syntactic arity only;
where the spine is not the point it fits its head's telescope. -/
theorem teleArity_sound {d : Nat} {T : Expr} {args : List Expr}
    (harity : (Expr.peelPis args.length T).isSome = true) :
    TeleAritySem M φ d T args := by
  intro _ _
  have hs := stripPis_isSome_of_peelPis harity
  refine ⟨hs, fun σ _ _ hwT _ f hf hsp hne => ?_⟩
  have h := fit_of_spine (args.map (eval M φ σ ρ₀)) (by rwa [List.length_map]) hwT hf hsp hne
  rwa [List.length_map] at h

/-! ### The full-grade certificate -/

theorem CertsF.nil_sound {d : Nat} {T : Expr} : CertsFSem M φ d T [] :=
  fun _ _ _ _ _ hwT => ⟨fun _ h => (nomatch h), hwT⟩

/-- The certified slot: the full-grade inference establishes the argument's grading and its
membership in its inferred type, a type equal to the binder's domain. -/
theorem CertsF.cert_sound {d : Nat} {ty body arg ta : Expr} {rest : List Expr}
    (hta : InferSemFull M φ d arg ta) (hd : DefEqSem M φ d ta ty)
    (hrest : CertsFSem M φ d (body.instantiate1 arg) rest) :
    CertsFSem M φ d (.forallE ty body) (arg :: rest) := by
  intro hfT hargs σ hσT hσa hwT
  have hfarg := hargs arg List.mem_cons_self
  have hσarg := hσa arg List.mem_cons_self
  obtain ⟨hfty, hwb, hbb, hLb, hsty, hsb⟩ := Frame.binder (Or.inr rfl) hfT
  obtain ⟨hfbi, hsubbi⟩ := Frame.inst hwb hbb hLb hfarg
  have hσbi : FvarsOk M φ σ (body.instantiate1 arg) := fun l hl =>
    (hsubbi l hl).elim (fun h => hσT l (hsb l h)) (hσarg l)
  obtain ⟨hfta, hsubta, hrowA⟩ := hta hfarg
  obtain ⟨hokA, hgtaA, hmem⟩ := hrowA σ hσarg
  rw [WD_forallE] at hwT
  obtain ⟨hwty, hIty, hwbody, -⟩ := hwT
  have heq := hd hfta hfty σ (hσarg.of_subset hsubta) (hσT.of_subset hsty) hgtaA.1 hwty
    hgtaA.2.ne_pt hIty.ne_pt
  have hmemA : eval M φ σ ρ₀ arg ∈ˢ eval M φ σ ρ₀ ty := heq ▸ hmem
  obtain ⟨hgrest, hfit⟩ := hrest hfbi (fun x hx => hargs x (List.mem_cons_of_mem arg hx)) σ hσbi
    (fun x hx => hσa x (List.mem_cons_of_mem arg hx))
    ((WD_inst0 hfarg.2.1 body hokA).mpr (hwbody _ hmemA))
  refine ⟨fun x hx => ?_, hmemA, hfit⟩
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact hokA
  · exact hgrest x hx'

/-! ### `DefEqList` -/

theorem DefEqList.nil_sound {d : Nat} : DefEqListSem M φ d [] [] :=
  ⟨rfl, fun _ _ _ _ _ _ _ p hp => by simp at hp⟩

theorem DefEqList.cons_sound {d : Nat} {a b : Expr} {as bs : List Expr}
    (h : DefEqSem M φ d a b) (hs : DefEqListSem M φ d as bs) :
    DefEqListSem M φ d (a :: as) (b :: bs) := by
  refine ⟨by simp [hs.1], fun hfa hfb σ hσa hσb hga hgb p hp => ?_⟩
  simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at hp
  rcases hp with rfl | hp
  · exact h (hfa a List.mem_cons_self) (hfb b List.mem_cons_self) σ
      (hσa a List.mem_cons_self) (hσb b List.mem_cons_self)
      (hga a List.mem_cons_self) (hgb b List.mem_cons_self)
  · exact hs.2 (fun x hx => hfa x (List.mem_cons_of_mem a hx))
      (fun x hx => hfb x (List.mem_cons_of_mem b hx)) σ
      (fun x hx => hσa x (List.mem_cons_of_mem a hx))
      (fun x hx => hσb x (List.mem_cons_of_mem b hx))
      (fun x hx => hga x (List.mem_cons_of_mem a hx))
      (fun x hx => hgb x (List.mem_cons_of_mem b hx)) p hp

end ConLeche.Model.RulesS
