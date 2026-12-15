module

public import ConLeche.Model.Inductives.GenRecRules
public import ConLeche.Model.Inductives.GenRecPins
public import ConLeche.Model.Inductives.GenRuleSyn
public import ConLeche.Verify.Subst
import ConLeche.Model.Inductives.PosOcc

public section

/-!
# The generated rules' decoding rows (task NOTERM, wave B, L5 Gen bulk, sub-lane F9)

* `RNF env e` — the constants of `e` resolve, the free variables' annotations forgotten
  (`(stripTys e).constsResolve env`); it depends only on the erasure, is implied by
  `constsResolve`, passes to the pieces of a closed telescope and of a spine, and makes `eval`
  read alike in two models agreeing on `env` (`eval_congr_M_rnf`: `eval` reads no annotation);
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS TeleEq)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal RecRule TargetMajor BlockShape
  ClassGen ClassCtor ClassRead FEnv GenRecRun ClassGenScoped NestState ρ₀ σ₀ consBlockRecsT
  recLps mkFEnv)

universe w

variable {V : Type w} [SetTheory V]

/-! ## 1. Constants resolving, annotations forgotten -/

/-- The free variables with their annotations forgotten (indices kept). -/
@[expose] def stripTys (e : Expr) : Expr := e.replaceFVars fun i => some (.fvar i (.sort .zero))

theorem erased_stripTys (e : Expr) : Expr.ErasedEq e (stripTys e) := by
  induction e <;> simp_all [stripTys, Expr.replaceFVars, Expr.ErasedEq]

/-- **The constants of `e` resolve in `env`, the free variables' annotations forgotten.** -/
@[expose] def RNF (env : Env) (e : Expr) : Prop := (stripTys e).constsResolve env = true

theorem RNF.fvar {env : Env} (i : Nat) (T : Expr) : RNF env (.fvar i T) := by
  rfl

theorem RNF.resolve {env : Env} (e : Expr) :
    e.constsResolve env = true ↔ RNF env e ∧
      ∀ l ∈ e.fvarLeaves, l.2.constsResolve env = true := by
  induction e <;>
    simp only [RNF, stripTys, Expr.replaceFVars, Option.getD_some, Expr.constsResolve, Expr.fvarLeaves,
      Bool.and_eq_true, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil,
      false_implies, implies_true, and_true, true_and] at * <;>
    grind only

theorem RNF.of_constsResolve {env : Env} {e : Expr} (h : e.constsResolve env = true) : RNF env e :=
  ((RNF.resolve e).mp h).1

theorem RNF.abstract1 {env : Env} (i : Nat) (e : Expr) (k : Nat) :
    RNF env (e.abstract1 i k) ↔ RNF env e := by
  unfold RNF stripTys
  induction e generalizing k <;> simp_all [Expr.abstract1, Expr.replaceFVars, Expr.constsResolve]
  split <;> rfl

/-- A closed telescope's pieces carry its constants. -/
theorem RNF.closeTelescope {env : Env} (nds : List Expr) (i : Nat) (b : Expr) :
    RNF env (ConLeche.closeTelescope nds i b) ↔ (∀ nd ∈ nds, RNF env nd) ∧ RNF env b := by
  induction nds generalizing i with
  | nil => simp [ConLeche.closeTelescope]
  | cons d nds ih =>
    have hpi : ∀ t b, RNF env (.forallE t b) ↔ RNF env t ∧ RNF env b := by
      intro t b
      simp only [RNF, stripTys, Expr.replaceFVars, Expr.constsResolve, Bool.and_eq_true]
    rw [ConLeche.closeTelescope, hpi, RNF.abstract1, ih, List.forall_mem_cons, and_assoc]

theorem RNF.mkAppN {env : Env} :
    ∀ (as : List Expr) (f : Expr), RNF env (Expr.mkAppN f as) ↔ RNF env f ∧ ∀ a ∈ as, RNF env a
  | [], f => by simp [Expr.mkAppN]
  | a :: as, f => by
    have ih := RNF.mkAppN (env := env) as (.app f a)
    show RNF env (Expr.mkAppN (.app f a) as) ↔ _
    rw [ih]
    have happ : RNF env (.app f a) ↔ RNF env f ∧ RNF env a := by
      simp only [RNF, stripTys, Expr.replaceFVars, Expr.constsResolve, Bool.and_eq_true]
    rw [happ]
    simp only [List.mem_cons, forall_eq_or_imp, and_assoc]

theorem RNF.erased {env : Env} {e : Expr} (h : RNF env e) :
    ∃ t, Expr.ErasedEq e t ∧ t.constsResolve env = true :=
  ⟨stripTys e, erased_stripTys e, h⟩

/-- **`eval` reads no annotation**: a term whose constants resolve, annotations forgotten, reads
alike in two models agreeing on the environment. -/
theorem eval_congr_M_rnf {env : Env} {M M' : Name → List Nat → V} {φ : Name → Nat}
    (hM : AgreeOn env M M') {σ : Nat → V} :
    ∀ {e : Expr} (ρ : BVarIdx → V), RNF env e → eval M φ σ ρ e = eval M' φ σ ρ e := by
  intro e ρ h
  have ⟨t, he, ht⟩ := h.erased
  rw [eval_erasedEq σ he ρ, eval_erasedEq σ he ρ, eval_congr_M hM ρ ht]

/-- An opened telescope of resolving domains reads alike in two agreeing models. -/
theorem openTele_congr_M_rnf {env : Env} {M M' : Name → List Nat → V} {φ : Name → Nat}
    (hM : AgreeOn env M M') (ρ : BVarIdx → V) :
    ∀ (bs : List Expr) (σ : Nat → V) (i : Nat), (∀ b ∈ bs, RNF env b) →
      openTele M φ ρ σ i bs = openTele M' φ ρ σ i bs
  | [], _, _, _ => rfl
  | b :: bs, σ, i, h => by
    simp only [openTele]
    rw [eval_congr_M_rnf hM ρ (h b List.mem_cons_self)]
    congr 1; funext x
    exact openTele_congr_M_rnf hM ρ bs _ _ fun b' hb' => h b' (List.mem_cons_of_mem _ hb')

/-- **The invariant reads no annotation either**: a term whose constants resolve, annotations
forgotten, is graded alike in two models agreeing on the environment. -/
theorem WD_congr_M_rnf {env : Env} {M M' : Name → List Nat → V} {φ : Name → Nat}
    (hM : AgreeOn env M M') {σ : Nat → V} :
    ∀ {e : Expr} (ρ : BVarIdx → V), RNF env e →
      (WellDenoted M φ σ ρ e ↔ WellDenoted M' φ σ ρ e) := by
  intro e ρ h
  have ⟨t, he, ht⟩ := h.erased
  rw [WD_erasedEq σ he ρ, WD_erasedEq σ he ρ, WD_congr_M hM ρ ht]

/-! ## 3. The `ih` data across the recursors' cons -/

/-- **The `ih` pieces of recursor `c`'s `j`-th rule resolve, annotations forgotten** (the pieces
`genIhd` evaluates: the `ih` binders, the index arguments, the applied field). -/
@[expose] def GenIhdRNF (env : Env) (g : ClassGen) (rd : ClassRead) (c j : Nat) : Prop :=
  ∀ r ∈ (genCtorAt g rd c j).recs,
    let f := genRecField g (genCtorAt g rd c j) r
    RNF env (ConLeche.closeTelescope f.binders f.depth
      (Expr.mkAppN (g.motVar f.target) (f.indices ++ [f.major])))

/-- **The `ih` data reads alike in two models agreeing on `env`**, where its pieces resolve. -/
theorem genIhdS_congr {env : Env} {M M' : Name → List Nat → V} (hM : AgreeOn env M M')
    {g : ClassGen} {rd : ClassRead} {c j : Nat} (h : GenIhdRNF env g rd c j) (ψ : Name → Nat)
    (xs fs : List V) : genIhd M' ψ g rd xs c j fs = genIhd M ψ g rd xs c j fs := by
  unfold genIhd
  refine List.map_congr_left fun q hq => ?_
  have ⟨hb, hbody⟩ := (RNF.closeTelescope _ _ _).mp (h q hq)
  have he := ((RNF.mkAppN _ _).mp hbody).2
  simp only [GenRecField.read]
  rw [← openTele_congr_M_rnf hM ρ₀ _ _ _ hb]
  congr 1
  · funext as
    exact List.map_congr_left fun e hei =>
      (eval_congr_M_rnf hM ρ₀ (he e (List.mem_append_left _ hei))).symm
  · funext as
    exact (eval_congr_M_rnf hM ρ₀ (he _ (List.mem_append_right _ List.mem_cons_self))).symm

omit [SetTheory V] in
theorem inj_of_nodup_map {α β : Type} {f : α → β} :
    ∀ {l : List α}, (l.map f).Nodup → ∀ {a b : α}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => nomatch ha
  | x :: l, hnd, a, b, ha, hb, he => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp ha with ha' | ha'
    · rcases List.mem_cons.mp hb with hb' | hb'
      · rw [ha', hb']
      · subst ha'; exact absurd (he ▸ List.mem_map_of_mem hb') hnd.1
    · rcases List.mem_cons.mp hb with hb' | hb'
      · subst hb'; exact absurd (he.symm ▸ List.mem_map_of_mem ha') hnd.1
      · exact inj_of_nodup_map hnd.2 ha' hb' he

omit [SetTheory V] in
/-- At distinct names, the constructor found by its name is itself. -/
theorem find?_name_self {l : List ClassCtor} (hnd : (l.map (·.cv.name)).Nodup) {x x' : ClassCtor}
    (hx : x ∈ l) (h : l.find? (·.cv.name == x.cv.name) = some x') : x' = x := by
  have hx' := List.mem_of_find?_eq_some h
  have hn : x'.cv.name = x.cv.name := by simpa using List.find?_some h
  exact inj_of_nodup_map hnd hx' hx hn

omit [SetTheory V] in
/-- A recursive field's index is a field. -/
theorem ClassCtor.recs_lt {x : ClassCtor} {q : Nat × Nat × Nat} (hq : q ∈ x.recs) : q.1 < x.nF := by
  unfold ClassCtor.recs at hq
  obtain ⟨i, hi, hq⟩ := List.mem_filterMap.mp hq
  revert hq
  cases x.kinds.getD i .ordinary with
  | ordinary => intro hq; exact nomatch hq
  | recursive t tele =>
    intro hq
    simp only [Option.some.injEq] at hq
    rw [← hq]; exact List.mem_range.mp hi

/-! ### At a run -/

section RunIhd

variable {envI envC : Env} {pp : BlockShape} {nb : Bool} {pos : NestState}
  {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}

/-- **A class's constructors carry distinct names** (model-free; the class's constructors are
its inductive's, stored under distinct names). -/
@[expose] def GenCtorNames (g : ClassGen) : Prop :=
  ∀ cls, ((g.ctors.getD cls []).map (·.cv.name)).Nodup

omit [SetTheory V] in
/-- **The shared prefix resolves in the constructors' environment**: it is the binders of every
stored generated type (`classConstOk`). -/
theorem genRun_pre_rnf
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    {c : Nat} (hc : c < out.length) : ∀ b ∈ R.g.pre, RNF envC b := by
  obtain ⟨rc, cls, gty, rhss, -, -, -, -, hgty, -, -, hok, -⟩ := R.out_at hc
  obtain ⟨-, -, -, -, -, hres, -⟩ := ConLeche.classConstOk_inv hok
  have hR : RNF envC gty := RNF.of_constsResolve hres
  unfold ConLeche.classGenRecTy at hgty
  obtain ⟨⟨ifs, maj⟩, -, hgty⟩ := Option.bind_eq_some_iff.mp hgty
  simp only [Option.pure_def, Option.some.injEq] at hgty
  rw [← hgty] at hR
  intro b hb
  exact ((RNF.closeTelescope _ _ _).mp hR).1 b
    (List.mem_append_left _ (List.mem_append_left _ hb))

end RunIhd

end ConLeche.Model
