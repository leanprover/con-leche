module

public import ConLeche.Model.RulesS.Kit
import ConLeche.Model.RulesS.RedSound
import ConLeche.Model.RulesS.CertsSound
public import ConLeche.Verify.PropReadInst
import ConLeche.Verify.PropWhen

public section

/-!
# The proof-irrelevance fast arm over `eval` (task NOTERM, wave B)

`Model/Rules/ProofFastSound.lean` on values: `isProofFast` (`Kernel/PropRead.lean`) answers
"a proof" off head symbols and stored types; such a term is the point
(`prf_of_isProofFast`).  A type former's application lands in its peeled sort
(`typeFormer_mem_univ`), a ∀ whose residual's sort is zero is a truth value
(`typeSort_mem_univZero`), and a member of a truth value is the point.

The identity-wrapper unfolding (`unwrapIdDefs`) is no longer a δ-step and β-steps: the
checker does not test the wrapper's level count there, so it is read on values — the
wrapper's model value is its stored value at any level values (`EnvModelS.defn`), a
λ-telescope projecting one of its arguments, which its applications are (`appList_lams`).
-/

namespace ConLeche.Model.RulesS
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (Env Expr Name Level ConstantInfo BVarIdx push ρ₀ σ₀)
open ConLeche.SetTheory.Tower (TeleS FitsS)
open ConLeche.Rules

universe w

variable {V : Type w} [SetTheory V] {φ : Name → Nat}

/-! ## λ-telescopes projecting an argument -/

/-- `m` nested λs around a body. -/
inductive IsLams : Nat → Expr → Expr → Prop where
  | zero {e : Expr} : IsLams 0 e e
  | succ {m : Nat} {t b body : Expr} :
      IsLams m b body → IsLams (m + 1) (.lam t b) body

theorem isLams_of_lamProj? :
    ∀ {k₀ : Nat} {e : Expr} {k j : Nat}, ConLeche.lamProj? k₀ e = some (k, j) →
      ∃ n, k = k₀ + n ∧ IsLams n e (.bvar j) ∧ j < k
  | k₀, .lam t b, k, j, h => by
    obtain ⟨n, hk, hl, hj⟩ := isLams_of_lamProj? (k₀ := k₀ + 1) (e := b) h
    exact ⟨n + 1, by omega, .succ hl, hj⟩
  | k₀, .bvar i, k, j, h => by
    simp only [ConLeche.lamProj?] at h
    split at h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨0, rfl, .zero, by assumption⟩
    · exact nomatch h
  | _, .fvar _ _, _, _, h | _, .sort _, _, _, h | _, .const _ _, _, _, h
  | _, .app _ _, _, _, h | _, .forallE _ _, _, _, h | _, .letE _ _ _, _, _, h
  | _, .lit _, _, _, h | _, .proj _ _ _, _, _, h => nomatch h

/-- **A λ-telescope applied to as many values**, applicable and not the point, is its body
under the values. -/
theorem appList_lams {M : Name → List Nat → V} {ψ : Name → Nat} {σ : Nat → V} :
    ∀ {n : Nat} {v body : Expr}, IsLams n v body → ∀ (ρ : BVarIdx → V) (xs : List V),
      xs.length = n → SpineOk (eval M ψ σ ρ v) xs → appList (eval M ψ σ ρ v) xs ≠ pt →
      appList (eval M ψ σ ρ v) xs = eval M ψ σ (pushList xs ρ) body
  | _, _, _, .zero, ρ, xs, hl, _, _ => by
    rw [List.length_eq_zero_iff.mp hl]; rfl
  | _, _, _, .succ (t := t) (b := b) hl, ρ, xs, hlen, hsp, hne => by
    cases xs with
    | nil => exact absurd hlen (by simp)
    | cons x xs =>
      obtain ⟨hap, hsp'⟩ := hsp
      rw [appList_cons] at hne ⊢
      have hxne : SetTheory.app (eval M ψ σ ρ (.lam t b)) x ≠ pt :=
        fun h => hne (by rw [h, appList_pt])
      have hlne : eval M ψ σ ρ (.lam t b) ≠ pt := fun h => hxne (by rw [h, app_pt])
      rw [eval_lam] at hlne hxne hap hsp' hne ⊢
      rw [lamV_eq_graph hlne] at hap hxne hsp' hne ⊢
      have hx := (appliesTo_graph.mp hap).2
      rw [app_graph hx] at hne hsp' ⊢
      exact appList_lams hl (push x ρ) xs (by simpa using hlen) hsp' hne

/-- A pushed list read below its length. -/
theorem pushList_lt : ∀ (xs : List V) (ρ : BVarIdx → V) (j : Nat), j < xs.length →
    pushList xs ρ j = xs.getD (xs.length - 1 - j) empty
  | [], _, _, h => absurd h (by simp)
  | x :: xs, ρ, j, h => by
    show pushList xs (push x ρ) j = _
    by_cases hj : j < xs.length
    · rw [pushList_lt xs (push x ρ) j hj]
      simp only [List.length_cons, Nat.add_sub_cancel]
      rw [show xs.length - j = (xs.length - 1 - j) + 1 by omega, List.getD_cons_succ]
    · have hj' : j = xs.length := by simp at h; omega
      subst hj'
      have hpl : ∀ (ys : List V) (ρ' : BVarIdx → V) (i : Nat),
          pushList ys ρ' (ys.length + i) = ρ' i := by
        intro ys; induction ys with
        | nil => intro _ i; simp [pushList]
        | cons y ys ih =>
          intro ρ' i
          show pushList ys (push y ρ') (ys.length + 1 + i) = ρ' i
          rw [Nat.add_assoc, Nat.add_comm 1 i, ih]
          rfl
      have h0 := hpl xs (push x ρ) 0
      rw [Nat.add_zero] at h0
      rw [h0]
      simp [push]

/-- **An identity wrapper's unfolding keeps the value** (`EnvModelS.defn` at any level values;
`appList_lams`). -/
theorem redSem_unwrapIdDefs {env : Env} (m : EnvModelS V env) {d : Nat} :
    ∀ (fuel : Nat) (e : Expr),
      RedSem m.M φ d e (ConLeche.unwrapIdDefs env.find? fuel e) := by
  intro fuel
  induction fuel with
  | zero => intro e; exact Red.refl_sound
  | succ fuel ih =>
    intro e
    simp only [ConLeche.unwrapIdDefs]
    split
    case h_2 => exact Red.refl_sound
    rename_i c us hfn
    split
    case h_2 => exact Red.refl_sound
    rename_i cv v hint hfc
    split
    case h_2 => exact Red.refl_sound
    rename_i k j hlp
    split
    case isFalse => exact Red.refl_sound
    rename_i hlen
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hlen
    refine Red.trans_sound ?_ (ih _)
    obtain ⟨n, hn, hl, hj⟩ := isLams_of_lamProj? hlp
    simp only [Nat.zero_add] at hn
    subst hn
    intro hf
    have hi : k - 1 - j < e.getAppArgs.length := by omega
    have hmem : e.getAppArgs.getD (k - 1 - j) e ∈ e.getAppArgs := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact List.getElem_mem hi
    obtain ⟨hfx, hsx⟩ := Frame.spine hf _ hmem
    refine ⟨hfx, hsx, fun σ _ hg hne => ?_⟩
    have he : e = Expr.mkAppN (.const c us) e.getAppArgs := by
      rw [← hfn]; exact (ConLeche.Expr.mkAppN_getApp e).symm
    have hev : eval m.M φ σ ρ₀ e =
        appList (m.M c (lv φ us)) (e.getAppArgs.map (eval m.M φ σ ρ₀)) := by
      have h := eval_mkAppN_appList (M := m.M) (φ := φ) (σ := σ) ρ₀ (.const c us) e.getAppArgs
      rw [← he, eval_const] at h; exact h
    have hg' := hg
    rw [he, WD_mkAppN_iff] at hg'
    obtain ⟨-, hwargs, hsp⟩ := hg'
    rw [eval_const] at hsp
    obtain ⟨hMv, -⟩ := m.defn c cv v hint hfc (lv φ us)
    obtain ⟨hnfv, -, -, hbv⟩ := (m.wf.consts _ (ConLeche.Env.find?_mem hfc)).2.2.2.2.1 cv v hint rfl
    have hMv' : m.M c (lv φ us) = eval m.M (Level.assign cv.levelParams (lv φ us)) σ ρ₀ v := by
      rw [hMv, eval_fvar_irrel hnfv σ₀ σ]
    rw [hMv'] at hsp
    have hne' := hne
    rw [hev, hMv'] at hne'
    have hres := appList_lams hl ρ₀ _ (by rw [List.length_map]; exact hlen.2) hsp hne'
    refine ⟨hwargs _ hmem, ?_⟩
    rw [hev, hMv', hres, eval_bvar, pushList_lt _ _ _ (by rw [List.length_map]; omega),
      List.length_map, hlen.2]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
      Option.map_some, Option.getD_some]

/-! ## Leaves of a spine's head -/

theorem mem_fvarLeaves_mkAppN : ∀ (as : List Expr) (f : Expr)
    (l : Nat × Expr), l ∈ f.fvarLeaves → l ∈ (Expr.mkAppN f as).fvarLeaves
  | [], _, _, h => h
  | a :: as, f, l, h =>
    mem_fvarLeaves_mkAppN as (.app f a) l (by simp [Expr.fvarLeaves, h])

theorem mem_fvarLeaves_of_getAppFn' {a hd : Expr} {l : Nat × Expr}
    (h : a.getAppFn = hd) (hl : l ∈ hd.fvarLeaves) : l ∈ a.fvarLeaves := by
  rw [← ConLeche.Expr.mkAppN_getApp a, h]
  exact mem_fvarLeaves_mkAppN _ _ _ hl

/-- A free-variable head's facts: its carried type is framed, a graded type, holding the
variable's value. -/
theorem fvarHead_facts {M : Name → List Nat → V} {d : Nat} {a ty : Expr} {k : Nat}
    {σ : Nat → V} (hfn : a.getAppFn = .fvar k ty) (hf : Frame d a) (hσ : FvarsOk M φ σ a) :
    Frame d ty ∧ LeavesSub ty a ∧ σ k ∈ˢ eval M φ σ ρ₀ ty ∧ WellDenotedTy M φ σ ρ₀ ty := by
  have hleaf : (k, ty) ∈ a.fvarLeaves :=
    mem_fvarLeaves_of_getAppFn' hfn (by simp [Expr.fvarLeaves])
  have hsubty : LeavesSub ty a := fun l hl =>
    mem_fvarLeaves_of_getAppFn' hfn (by simp [Expr.fvarLeaves, hl])
  have hwh : Expr.WScoped d (Expr.fvar k ty) := by rw [← hfn]; exact hf.1.getAppFn
  simp only [Expr.WScoped] at hwh
  exact ⟨⟨hwh.2.mono (by omega), hf.2.2 _ hleaf, fun l hl => hf.2.2 l (hsubty l hl)⟩,
    hsubty, (hσ _ hleaf).1, (hσ _ hleaf).2⟩

/-! ## Type formers and their sorts -/

/-- **A type former's application lands in its peeled sort**: the application is not the
point, so every prefix of its spine is a graph whose domain is the binder's, and an identity
wrapper on the way keeps the value (`redSem_unwrapIdDefs`). -/
theorem typeFormer_mem_univ {env : Env} (m : EnvModelS V env) {d : Nat} {σ : Nat → V} :
    ∀ (args : List Expr) {Ty : Expr} {Hv : V} {u0 : Level},
      Frame d Ty → FvarsOk m.M φ σ Ty → WellDenotedTy m.M φ σ ρ₀ Ty →
      Hv ∈ˢ eval m.M φ σ ρ₀ Ty →
      (∀ x ∈ args, Frame d x ∧ FvarsOk m.M φ σ x ∧ WellDenoted m.M φ σ ρ₀ x) →
      SpineOk Hv (args.map (eval m.M φ σ ρ₀)) → appList Hv (args.map (eval m.M φ σ ρ₀)) ≠ pt →
      ConLeche.peelPisW env.find? args.length Ty = some (.sort u0) →
      appList Hv (args.map (eval m.M φ σ ρ₀)) ∈ˢ (univ (u0.eval φ) : V)
  | [], Ty, Hv, u0, hf, hσ, hwT, hmem, _, _, _, hpeel => by
    simp only [List.length_nil, ConLeche.peelPisW] at hpeel
    have hu : ConLeche.unwrapIdDefs env.find? 4 Ty = .sort u0 := Option.some.inj hpeel
    obtain ⟨-, -, hrow⟩ := redSem_unwrapIdDefs (φ := φ) (d := d) m 4 Ty hf
    obtain ⟨-, heq⟩ := hrow σ hσ hwT.1 hwT.2.ne_pt
    rw [heq, hu, eval_sort] at hmem
    exact hmem
  | x :: xs, Ty, Hv, u0, hf, hσ, hwT, hmem, hargs, hsp, hne, hpeel => by
    simp only [List.length_cons] at hpeel
    rw [ConLeche.peelPisW_succ_eq] at hpeel
    have hW := redSem_unwrapIdDefs (φ := φ) (d := d) m 4 Ty hf
    revert hpeel hW
    cases hu : ConLeche.unwrapIdDefs env.find? 4 Ty with
    | forallE A B =>
      intro hpeel hW
      obtain ⟨hfTy', hsubTy', hrow⟩ := hW
      obtain ⟨hwT', heq⟩ := hrow σ hσ hwT.1 hwT.2.ne_pt
      rw [heq, eval_forallE] at hmem
      rw [WD_forallE] at hwT'
      obtain ⟨-, -, hwB, hIB⟩ := hwT'
      obtain ⟨hap, hsp'⟩ := hsp
      simp only [List.map_cons, appList_cons] at hne
      have hHne : Hv ≠ pt := fun h0 => hne (by rw [h0, app_pt, appList_pt])
      have hxA := hap.mem (mem_piSet_of_mem_piV hmem hHne)
      obtain ⟨hfx, hσx, hwx⟩ := hargs x List.mem_cons_self
      obtain ⟨-, hwbB, hbbB, hLbB, -, hsbB⟩ := Frame.binder (Or.inr rfl) hfTy'
      obtain ⟨hfB, hsubB⟩ := Frame.inst hwbB hbbB hLbB hfx
      have hσTy' := hσ.of_subset hsubTy'
      have hσB : FvarsOk m.M φ σ (B.instantiate1 x) := fun l hl =>
        (hsubB l hl).elim (fun h => hσTy' l (hsbB l h)) (hσx l)
      have hwBx : WellDenotedTy m.M φ σ ρ₀ (B.instantiate1 x) := by
        refine ⟨(WD_inst0 hfx.2.1 B hwx).mpr (hwB _ hxA), ?_⟩
        rw [eval_inst0 hfx.2.1]; exact hIB _ hxA
      have hmemB : SetTheory.app Hv (eval m.M φ σ ρ₀ x) ∈ˢ eval m.M φ σ ρ₀ (B.instantiate1 x) := by
        rw [eval_inst0 hfx.2.1]; exact app_mem_piV hmem hxA
      exact typeFormer_mem_univ m xs hfB hσB hwBx hmemB
        (fun y hy => hargs y (List.mem_cons_of_mem x hy)) hsp' hne
        (ConLeche.peelPisW_sort_instantiate1 env.find? xs.length B 0 hpeel)
    | _ => intro hpeel; exact nomatch hpeel

/-- The type-sort reader at a residual: a constant or free-variable type former's
application, whose type's peeled sort is zero at the levels. -/
theorem typeSort_head {env : Env} (m : EnvModelS V env) {T : Expr} {d : Nat} {σ : Nat → V}
    {pw : ConLeche.PropWhen}
    (h1 : ∀ ty b, T ≠ .forallE ty b) (h2 : ∀ u, T ≠ .sort u)
    (hf : Frame d T) (hσ : FvarsOk m.M φ σ T) (hwT : WellDenotedTy m.M φ σ ρ₀ T)
    (hpw : ConLeche.typeSortPW env.find? T = some pw) (hholds : pw.holds φ = true) :
    eval m.M φ σ ρ₀ T ∈ˢ (univ 0 : V) := by
  unfold ConLeche.typeSortPW at hpw
  rw [ConLeche.typeSortPWGo_eq_head _ _ _ h1 h2, ConLeche.Expr.numArgs_eq_length] at hpw
  have hspine := Frame.spine hf
  have he := (ConLeche.Expr.mkAppN_getApp T).symm
  have hev : eval m.M φ σ ρ₀ T = appList (eval m.M φ σ ρ₀ T.getAppFn)
      (T.getAppArgs.map (eval m.M φ σ ρ₀)) := by
    have h := eval_mkAppN_appList (M := m.M) (φ := φ) (σ := σ) ρ₀ T.getAppFn T.getAppArgs
    rw [← he] at h; exact h
  have hwT' := hwT.1
  rw [he, WD_mkAppN_iff] at hwT'
  obtain ⟨-, hwargs, hsp⟩ := hwT'
  have hargs : ∀ x ∈ T.getAppArgs, Frame d x ∧ FvarsOk m.M φ σ x ∧ WellDenoted m.M φ σ ρ₀ x :=
    fun x hx => ⟨(hspine x hx).1, hσ.of_subset (hspine x hx).2, hwargs x hx⟩
  have hne : appList (eval m.M φ σ ρ₀ T.getAppFn) (T.getAppArgs.map (eval m.M φ σ ρ₀)) ≠ pt := by
    rw [← hev]; exact hwT.2.ne_pt
  rw [hev]
  revert hpw hsp hne
  cases hfn : T.getAppFn with
  | bvar i => intro hpw; simp [ConLeche.headTypePW] at hpw
  | const I vs' =>
    intro hpw hsp hne
    simp only [ConLeche.headTypePW] at hpw
    revert hpw
    cases hfI : env.find? I with
    | none => intro hpw; exact nomatch hpw
    | some ci =>
      intro hpw
      dsimp only at hpw
      split at hpw
      · next hlen =>
        revert hpw
        cases hres : ConLeche.residualPW (ConLeche.peelPisW env.find? T.getAppArgs.length
            ci.toConstantVal.type) with
        | none => intro hpw; exact nomatch hpw
        | some p =>
          intro hpw
          obtain rfl := Option.some.inj hpw
          obtain ⟨u0, hpeel, rfl⟩ := ConLeche.residualPW_some_inv hres
          obtain ⟨hwTy, hmemI⟩ := m.const_at hfI hlen φ σ ρ₀
          obtain ⟨hnf, hbd⟩ := storedType_closed m.wf hfI vs'
          obtain ⟨hfTy, -, hσTy⟩ := frame_closed (d := d) (M := m.M) (φ := φ) (σ := σ) hnf hbd
          have hpeelTy : ConLeche.peelPisW env.find? T.getAppArgs.length
              (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams vs')
              = some (.sort (ConLeche.Level.subst ci.toConstantVal.levelParams vs' u0)) := by
            rw [ConLeche.peelPisW_instantiateLevelParams, hpeel]; rfl
          have hmem := typeFormer_mem_univ m T.getAppArgs hfTy hσTy hwTy hmemI hargs hsp hne
            hpeelTy
          have h0 : Level.eval φ (ConLeche.Level.subst ci.toConstantVal.levelParams vs' u0)
              = 0 := by
            rw [← ConLeche.Level.zeronessOf_subst, ConLeche.PropWhen.zeronessOf_sound]
              at hholds
            exact beq_iff_eq.mp hholds
          rw [h0] at hmem
          exact hmem
      · exact nomatch hpw
  | fvar k ty =>
    intro hpw hsp hne
    simp only [ConLeche.headTypePW] at hpw
    obtain ⟨u0, hpeel, rfl⟩ := ConLeche.residualPW_some_inv hpw
    obtain ⟨hfty, -, hσk, hwty⟩ := fvarHead_facts hfn hf hσ
    rw [eval_fvar] at hsp hne ⊢
    have hσty : FvarsOk m.M φ σ ty := fun l hl =>
      hσ l (mem_fvarLeaves_of_getAppFn' hfn (by simp [Expr.fvarLeaves, hl]))
    have hmem := typeFormer_mem_univ m T.getAppArgs hfty hσty hwty hσk hargs hsp hne hpeel
    have h0 : Level.eval φ u0 = 0 := by
      rw [ConLeche.PropWhen.zeronessOf_sound] at hholds
      exact beq_iff_eq.mp hholds
    rw [h0] at hmem
    exact hmem
  | sort _ | app _ _ | lam _ _ | forallE _ _ | letE _ _ _ | lit _ | proj _ _ _ =>
    intro hpw; simp [ConLeche.headTypePW] at hpw

/-- **A ∀ whose residual's sort is zero at the levels is a truth value.** -/
theorem typeSort_mem_univZero {env : Env} (m : EnvModelS V env) :
    ∀ (n : Nat) (T : Expr), T.sizeB < n →
      ∀ {d : Nat} {σ : Nat → V} {pw : ConLeche.PropWhen},
        Frame d T → FvarsOk m.M φ σ T → WellDenotedTy m.M φ σ ρ₀ T →
        ConLeche.typeSortPW env.find? T = some pw → pw.holds φ = true →
        eval m.M φ σ ρ₀ T ∈ˢ (univ 0 : V) := by
  intro n
  induction n with
  | zero => intro T h; omega
  | succ n ih =>
    intro T hT d σ pw hf hσ hwT hpw hholds
    match T, hT, hf, hσ, hwT, hpw with
    | .forallE A B, hT, hf, hσ, hwT, hpw =>
      have hpw' := ConLeche.typeSortPW_forallE_open env.find? d hpw
      have hsz : (B.instantiate1 (.fvar d A)).sizeB < n := by
        rw [ConLeche.Expr.sizeB_instantiate1 _ rfl]
        simp only [ConLeche.Expr.sizeB] at hT; omega
      obtain ⟨hfA, hwb, hbb, hLb, hsA, hsb⟩ := Frame.binder (Or.inr rfl) hf
      have hw := hwT.1
      rw [WD_forallE] at hw
      obtain ⟨hwA, hIA, hwB, hIB⟩ := hw
      have hfib : ∀ x, x ∈ˢ eval m.M φ σ ρ₀ A →
          eval m.M φ σ (push x ρ₀) B ∈ˢ (univZero : V) := by
        intro x hx
        have h := ih _ hsz (Frame.open hfA hwb hbb hLb)
          (FvarsOk.open (hσ.of_subset hsA) (hσ.of_subset hsb) hfA.1 hwb hx ⟨hwA, hIA⟩)
          ⟨(WD_open hwb.fvarsBelow x ρ₀).mpr (hwB x hx),
            by rw [eval_open hwb.fvarsBelow]; exact hIB x hx⟩ hpw' hholds
        rw [eval_open hwb.fvarsBelow, univ_zero] at h
        exact h
      rw [eval_forallE, univ_zero]
      exact piV_mem_univZero_of hfib
    | .sort u, _, _, _, _, hpw =>
      simp only [ConLeche.typeSortPW, ConLeche.typeSortPWGo] at hpw
      obtain rfl := Option.some.inj hpw
      rw [ConLeche.PropWhen.holds_never] at hholds
      exact nomatch hholds
    | .bvar _, _, hf, hσ, hwT, hpw | .fvar _ _, _, hf, hσ, hwT, hpw
    | .const _ _, _, hf, hσ, hwT, hpw | .app _ _, _, hf, hσ, hwT, hpw
    | .lam _ _, _, hf, hσ, hwT, hpw | .letE _ _ _, _, hf, hσ, hwT, hpw
    | .lit _, _, hf, hσ, hwT, hpw | .proj _ _ _, _, hf, hσ, hwT, hpw =>
      exact typeSort_head m (by intro _ _ h; cases h) (by intro _ h; cases h) hf hσ hwT hpw
        hholds

/-- The kernel's "definitely `Prop`" test on a datum holds at every valuation. -/
theorem holds_of_isProp {pw : ConLeche.PropWhen} (h : pw.isProp = true) (φ : Name → Nat) :
    pw.holds φ = true := by
  match pw, h with
  | .ifAllZero [], _ => rfl

/-- A head the proof reader answers for is the point. -/
theorem prf_head {env : Env} (m : EnvModelS V env) {d : Nat} {a : Expr} {σ : Nat → V}
    {pw : ConLeche.PropWhen} (hf : Frame d a) (hσ : FvarsOk m.M φ σ a)
    (hpw : ConLeche.headProofPW env.find? env.findTable? a = some pw)
    (hprop : pw.isProp = true) :
    eval m.M φ σ ρ₀ a = pt := by
  have hholds := holds_of_isProp hprop φ
  cases a with
  | const c us =>
    simp only [ConLeche.headProofPW] at hpw
    revert hpw
    cases hfc : env.find? c with
    | none => intro hpw; exact nomatch hpw
    | some ci =>
      intro hpw
      dsimp only at hpw
      split at hpw
      · next hlen =>
        revert hpw
        cases hts : ConLeche.typeSortPW env.find? ci.toConstantVal.type with
        | none => intro hpw; exact nomatch hpw
        | some pw0 =>
          intro hpw
          obtain rfl := Option.some.inj hpw
          have hts' := ConLeche.typeSortPW_instantiateLevelParams m.wf
            ci.toConstantVal.levelParams us hts
          obtain ⟨hwTy, hmemI⟩ := m.const_at hfc hlen φ σ ρ₀
          obtain ⟨hnf, hbd⟩ := storedType_closed m.wf hfc us
          obtain ⟨hfTy, -, hσTy⟩ := frame_closed (d := d) (M := m.M) (φ := φ) (σ := σ) hnf hbd
          have huniv := typeSort_mem_univZero m _ _ (Nat.lt_succ_self _) hfTy hσTy hwTy hts'
            hholds
          exact mem_univ_zero huniv hmemI
      · exact nomatch hpw
  | fvar k ty =>
    simp only [ConLeche.headProofPW] at hpw
    obtain ⟨hfty, hsty, hσk, hwty⟩ := fvarHead_facts (a := .fvar k ty) rfl hf hσ
    have huniv := typeSort_mem_univZero m _ _ (Nat.lt_succ_self _) hfty (hσ.of_subset hsty)
      hwty hpw hholds
    rw [eval_fvar]
    exact mem_univ_zero huniv hσk
  | sort _ | forallE _ _ | lit _ =>
    simp only [ConLeche.headProofPW] at hpw
    obtain rfl := Option.some.inj hpw
    simp at hprop
  | proj sn i e =>
    simp only [ConLeche.headProofPW] at hpw
    revert hpw
    split
    · split
      · split
        · next pw' _ =>
          intro hpw
          split at hpw
          · next hnev =>
            obtain rfl := Option.some.inj hpw
            rw [ConLeche.PropWhen.isNever_iff.mp hnev] at hprop
            simp at hprop
          · exact nomatch hpw
        · intro hpw; exact nomatch hpw
      · intro hpw; exact nomatch hpw
    · intro hpw; exact nomatch hpw
  | bvar _ | app _ _ | lam _ _ | letE _ _ _ =>
    simp [ConLeche.headProofPW] at hpw

/-- **A term whose stored data say "proof" is the point**, through its λs, `let`s and
applications to its head (`prf_head`). -/
theorem prf_core {env : Env} (m : EnvModelS V env) :
    ∀ (n : Nat) (a : Expr), a.proofDepth < n →
      ∀ {d : Nat} {σ : Nat → V} {pw : ConLeche.PropWhen},
        Frame d a → FvarsOk m.M φ σ a → WellDenoted m.M φ σ ρ₀ a →
        ConLeche.proofPW env.find? env.findTable? a = some pw → pw.isProp = true →
        eval m.M φ σ ρ₀ a = pt := by
  intro n
  induction n with
  | zero => intro a h; omega
  | succ n ih =>
    intro a hn d σ pw hf hσ hwa hpw hprop
    match a, hn, hf, hσ, hwa, hpw with
    | .lam ty b, hn, hf, hσ, hwa, hpw =>
      simp only [ConLeche.proofPW] at hpw
      simp only [ConLeche.Expr.proofDepth] at hn
      obtain ⟨hpw', hdep⟩ :=
        ConLeche.proofPW_instantiate1 env.find? env.findTable? (v := .fvar d ty) b 0 hpw
      obtain ⟨hfty, hwb, hbb, hLb, hsty, hsb⟩ := Frame.binder (Or.inl rfl) hf
      rw [WD_lam] at hwa
      obtain ⟨hwty, hIty, hwbody⟩ := hwa
      rw [eval_lam]
      refine lamV_eq_pt fun x hx => ?_
      have h := ih _ (by omega) (Frame.open hfty hwb hbb hLb)
        (FvarsOk.open (hσ.of_subset hsty) (hσ.of_subset hsb) hfty.1 hwb hx ⟨hwty, hIty⟩)
        ((WD_open hwb.fvarsBelow x ρ₀).mpr (hwbody x hx)) hpw' hprop
      rwa [eval_open hwb.fvarsBelow] at h
    | .letE ty v b, hn, hf, hσ, hwa, hpw =>
      simp only [ConLeche.proofPW] at hpw
      simp only [ConLeche.Expr.proofDepth] at hn
      obtain ⟨hfv, -, hfr', hsub⟩ := Frame.zeta hf
      obtain ⟨hpw', hdep⟩ := ConLeche.proofPW_instantiate1 env.find? env.findTable? (v := v) b 0 hpw
      rw [eval_zeta hfv.2.1]
      exact ih _ (by omega) hfr' (hσ.of_subset hsub) ((WD_zeta hfv.2.1).mp hwa).2 hpw' hprop
    | .app f x, hn, hf, hσ, hwa, hpw =>
      simp only [ConLeche.proofPW] at hpw
      simp only [ConLeche.Expr.proofDepth] at hn
      rw [WD_app] at hwa
      rw [eval_app, ih f (by omega) (Frame.app hf).1 (hσ.of_subset LeavesSub.app_fn) hwa.1 hpw
        hprop, app_pt]
    | .const _ _, _, hf, hσ, _, hpw | .fvar _ _, _, hf, hσ, _, hpw
    | .sort _, _, hf, hσ, _, hpw | .forallE _ _, _, hf, hσ, _, hpw
    | .lit _, _, hf, hσ, _, hpw | .proj _ _ _, _, hf, hσ, _, hpw
    | .bvar _, _, hf, hσ, _, hpw =>
      exact prf_head m hf hσ hpw hprop

/-- **A term whose stored data say "proof" is the point** — the `isProofFast` yes-arm's
justification. -/
theorem prf_of_isProofFast {env : Env} (m : EnvModelS V env) {d : Nat} {a : Expr}
    (h : ConLeche.isProofFast env.find? env.findTable? a = true) (hfa : Frame d a)
    (σ : Nat → V) (hσ : FvarsOk m.M φ σ a) (hwa : WellDenoted m.M φ σ ρ₀ a) :
    eval m.M φ σ ρ₀ a = (pt : V) := by
  obtain ⟨pw, hpw, hprop⟩ := ConLeche.isProofFast_inv env.find? env.findTable? h
  exact prf_core m _ a (Nat.lt_succ_self _) hfa hσ hwa hpw hprop

/-- Both sides are the point: vacuous at the conditional motive. -/
theorem DefEq.proofFast_sound {env : Env} (m : EnvModelS V env) {d : Nat} {a b : Expr}
    (ha : ConLeche.isProofFast env.find? env.findTable? a = true)
    (_hb : ConLeche.isProofFast env.find? env.findTable? b = true) :
    DefEqSem m.M φ d a b := fun hfa _ σ hσa _ hwa _ hna _ =>
  absurd (prf_of_isProofFast m ha hfa σ hσa hwa) hna

end ConLeche.Model.RulesS
