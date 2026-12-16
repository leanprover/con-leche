module

public import ConLeche.Model.Inductives.GenRecRules
public import ConLeche.Model.Inductives.GenRecPins
public import ConLeche.Model.Inductives.GenRecExtra
public import ConLeche.Model.Inductives.GenRuleFree
import ConLeche.Verify.Inductives.TargetAuxFire
import ConLeche.Verify.IndFrame

public section

/-!
# The generated rules' decoding rows (task NOTERM, wave B, L5 Gen bulk, sub-lane F9)

The rows `GenRecRules.lean` and `GenRecPins.lean` name, discharged from the run:

* `RNF env e` — the constants of `e` resolve, the free variables' annotations forgotten
  (`(eraseFVars e).constsResolve env`); it depends only on the erasure, is implied by
  `constsResolve`, passes to the pieces of a closed telescope and of a spine, and makes `eval`
  read alike in two models agreeing on `env` (`eval_congr_M_rnf`: `eval` reads no annotation);
* `genRuleIhdS_of` — `GenRuleIhd`: the `ih` pieces of a generated rule are the minor premise's
  (`classGenRule_spec`, `minorTy_spec'`) opened at another depth (`targetPiDomsWith_erase`,
  `ihParts_erase`), and the minor premise is a binder of the stored type, which resolves in the
  constructors' environment (`classConstOk`);
* `genPinLps_of` — `GenPinLps` at an outside class (`GenRecRun.nestedRead`);
* `genRulePins_of'` — the pins' grading with the two pin rows asked only at outside classes;
* `genIhdS_congr`, `genIhdRNF_of`, `genRun_ihdRNF`, `genRuleIhdS_of` — `GenRuleIhd` at a run,
  under the model-free `GenCtorNames` (a class's constructors carry distinct names).

Not here: `GenPinDs` (the class parameters graded at every fitting prefix — by the stored
type's inference at the major's depth, the claims, and annotation-invariance of `WellDenoted`;
no index fit is available) and `GenRuleDec` (restated by F13 in `GenRecRules.lean`: the
constructor application is the class's injection — the constructor spine's parameters are not
tied to the prefix by `RecRuleLaw`'s premises — or, at motive universe `0`, the right-hand side
lies in the recursor's body).

* `genRuleDecS_of` — `GenRuleDec` from three rows: `GenCtorInj` (the fired constructor spine
  is the class's injection of the rule's constructor at the fields), `GenDeclTele` (the class's
  field telescope at the carrier fits into the declared one at the prefix: F4's `declared_reads`)
  and `GenWidth` (the class's width is nonzero, or the motive universe is `0` and the
  right-hand side lies in the recursor's body); at nonzero width the decoding is
  `carrier_case` at the recursor's major (`genMajor_of_split`) and `mkInj`.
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

/-- **The constants of `e` resolve in `env`, the free variables' annotations forgotten.** -/
@[expose] def RNF (env : Env) (e : Expr) : Prop := (eraseFVars e).constsResolve env = true

theorem RNF.of_erase {env : Env} {a b : Expr} (h : eraseFVars a = eraseFVars b) :
    RNF env a ↔ RNF env b := by
  unfold RNF; rw [h]

theorem RNF.fvar {env : Env} (i : Nat) (T : Expr) : RNF env (.fvar i T) := by
  simp [RNF, F0, Expr.constsResolve]

theorem RNF.of_constsResolve {env : Env} : ∀ {e : Expr}, e.constsResolve env = true → RNF env e
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => by
    first | rfl | assumption
  | .fvar i T, _ => RNF.fvar i T
  | .app f a, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    have := RNF.of_constsResolve h.1; have := RNF.of_constsResolve h.2
    simp_all [RNF, eraseFVars, Expr.replaceFVars, Expr.constsResolve]
  | .lam t b, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    have := RNF.of_constsResolve h.1; have := RNF.of_constsResolve h.2
    simp_all [RNF, eraseFVars, Expr.replaceFVars, Expr.constsResolve]
  | .forallE t b, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    have := RNF.of_constsResolve h.1; have := RNF.of_constsResolve h.2
    simp_all [RNF, eraseFVars, Expr.replaceFVars, Expr.constsResolve]
  | .letE t v b, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    have := RNF.of_constsResolve h.1.1; have := RNF.of_constsResolve h.1.2
    have := RNF.of_constsResolve h.2
    simp_all [RNF, eraseFVars, Expr.replaceFVars, Expr.constsResolve]
  | .proj s i e, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    have := RNF.of_constsResolve h.2
    simp_all [RNF, eraseFVars, Expr.replaceFVars, Expr.constsResolve]

theorem RNF.abstract1 {env : Env} (i : Nat) :
    ∀ (e : Expr) (k : Nat), RNF env (e.abstract1 i k) → RNF env e := by
  intro e
  induction e with
  | fvar j T => intro _ _; exact RNF.fvar j T
  | app f a ihf iha =>
    intro k h
    simp only [RNF, Expr.abstract1, eraseFVars, Expr.replaceFVars, Expr.constsResolve,
      Bool.and_eq_true] at ihf iha h ⊢
    exact ⟨ihf k h.1, iha k h.2⟩
  | lam t b iht ihb =>
    intro k h
    simp only [RNF, Expr.abstract1, eraseFVars, Expr.replaceFVars, Expr.constsResolve,
      Bool.and_eq_true] at iht ihb h ⊢
    exact ⟨iht k h.1, ihb (k + 1) h.2⟩
  | forallE t b iht ihb =>
    intro k h
    simp only [RNF, Expr.abstract1, eraseFVars, Expr.replaceFVars, Expr.constsResolve,
      Bool.and_eq_true] at iht ihb h ⊢
    exact ⟨iht k h.1, ihb (k + 1) h.2⟩
  | letE t v b iht ihv ihb =>
    intro k h
    simp only [RNF, Expr.abstract1, eraseFVars, Expr.replaceFVars, Expr.constsResolve,
      Bool.and_eq_true] at iht ihv ihb h ⊢
    exact ⟨⟨iht k h.1.1, ihv k h.1.2⟩, ihb (k + 1) h.2⟩
  | proj s j e ih =>
    intro k h
    simp only [RNF, Expr.abstract1, eraseFVars, Expr.replaceFVars, Expr.constsResolve,
      Bool.and_eq_true] at ih h ⊢
    exact ⟨h.1, ih k h.2⟩
  | _ => intro k h; exact h

/-- A closed telescope's pieces carry its constants. -/
theorem RNF.closeTelescope {env : Env} :
    ∀ (nds : List Expr) (i : Nat) (b : Expr),
      RNF env (ConLeche.closeTelescope nds i b) → (∀ nd ∈ nds, RNF env nd) ∧ RNF env b
  | [], _, b, h => ⟨(fun _ h' => nomatch h'), h⟩
  | d :: nds, i, b, h => by
    simp only [ConLeche.closeTelescope, RNF, eraseFVars, Expr.replaceFVars, Expr.constsResolve,
      Bool.and_eq_true] at h
    have h2 : RNF env (ConLeche.closeTelescope nds (i + 1) b) := RNF.abstract1 i _ 0 h.2
    obtain ⟨hn, hb⟩ := RNF.closeTelescope nds (i + 1) b h2
    refine ⟨fun nd hnd => ?_, hb⟩
    rcases List.mem_cons.mp hnd with rfl | hnd
    · exact h.1
    · exact hn nd hnd

theorem RNF.mkAppN {env : Env} :
    ∀ (as : List Expr) (f : Expr), RNF env (Expr.mkAppN f as) ↔ RNF env f ∧ ∀ a ∈ as, RNF env a
  | [], f => by simp [Expr.mkAppN]
  | a :: as, f => by
    have ih := RNF.mkAppN (env := env) as (.app f a)
    show RNF env (Expr.mkAppN (.app f a) as) ↔ _
    rw [ih]
    have happ : RNF env (.app f a) ↔ RNF env f ∧ RNF env a := by
      simp only [RNF, eraseFVars, Expr.replaceFVars, Expr.constsResolve, Bool.and_eq_true]
    rw [happ]
    simp only [List.mem_cons, forall_eq_or_imp, and_assoc]

/-- **`eval` reads no annotation**: a term whose constants resolve, annotations forgotten, reads
alike in two models agreeing on the environment. -/
theorem eval_congr_M_rnf {env : Env} {M M' : Name → List Nat → V} {φ : Name → Nat}
    (hM : AgreeOn env M M') {σ : Nat → V} :
    ∀ {e : Expr} (ρ : BVarIdx → V), RNF env e → eval M φ σ ρ e = eval M' φ σ ρ e := by
  intro e
  induction e with
  | bvar | fvar | sort => intro _ _; rfl
  | const n us | lit l =>
    intro ρ h
    exact eval_congr_M hM ρ (by simpa [RNF, eraseFVars, Expr.replaceFVars] using h)
  | app f a ihf iha =>
    intro ρ h
    simp only [RNF, eraseFVars, Expr.replaceFVars, Expr.constsResolve, Bool.and_eq_true] at h
    simp only [eval_app, ihf ρ h.1, iha ρ h.2]
  | lam ty b iht ihb =>
    intro ρ h
    simp only [RNF, eraseFVars, Expr.replaceFVars, Expr.constsResolve, Bool.and_eq_true] at h
    simp only [eval_lam, iht ρ h.1]; congr 1; funext x; exact ihb _ h.2
  | forallE ty b iht ihb =>
    intro ρ h
    simp only [RNF, eraseFVars, Expr.replaceFVars, Expr.constsResolve, Bool.and_eq_true] at h
    simp only [eval_forallE, iht ρ h.1]; congr 1; funext x; exact ihb _ h.2
  | letE ty v b _ ihv ihb =>
    intro ρ h
    simp only [RNF, eraseFVars, Expr.replaceFVars, Expr.constsResolve, Bool.and_eq_true] at h
    simp only [eval_letE, ihv ρ h.1.2]; exact ihb _ h.2
  | proj s i e ih =>
    intro ρ h
    simp only [RNF, eraseFVars, Expr.replaceFVars, Expr.constsResolve, Bool.and_eq_true] at h
    simp only [eval_proj, ih ρ h.2]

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

/-! ## 2. The pins -/

section Pins

variable {envI envC : Env} {pp : BlockShape} {nb : Bool} {pos : NestState}
  {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}

omit [SetTheory V] in
/-- **`GenPinLps` at an outside class**: the pins read off the stored type name only the
recursor's level parameters (`GenRecRun.nestedRead`). -/
theorem genPinLps_of
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    {c : Nat} {t : ConstantVal × TargetMajor × List Expr} (ht : out[c]? = some t)
    (hm : t.2.1.member = none) : GenPinLps t.1 (pp.rulePrefixAt c) t.2.1 := by
  obtain ⟨-, -, hpins, -⟩ := R.nestedRead ht hm
  intro d hd
  exact (hpins _ (List.mem_map_of_mem hd)).2.1

/-- **The pins' grading at a new rule, the pin rows asked at outside classes only** (at a
member class no rule fires `.nested`). -/
theorem genRulePins_of' {M' : Name → List Nat → V}
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (hg : ClassGenScoped R.g) (φ : Name → Nat) {n : Name} {cv : ConstantVal} {mI rP : Nat}
    {isK : Bool} {rules : List RecRule} (hn : envC.find? n = none)
    (hf : (consBlockRecsT pp 0 out envC).find? n = some (.recInfo cv mI rP isK rules))
    {rl : RecRule} (hrl : rl ∈ rules)
    (hds : (R.g.cls.getD (R.rd.recCls.getD ((out.map (·.1.name)).idxOf n) 0) default).member
        = none →
      GenPinDs M' φ cv rP (R.g.cls.getD (R.rd.recCls.getD ((out.map (·.1.name)).idxOf n) 0)
        default)) :
    ∀ us : List Level, us.length = cv.levelParams.length →
      ∀ lvls pins, RecRule.fire rl = .nested lvls pins → ∀ i, i < pins.length →
        ∀ zs : List V, zs.length = rP →
          FitsS (teleS M' φ rP (cv.type.instantiateLevelParams cv.levelParams us)) zs →
          WellDenoted M' φ σ₀ (pushList zs ρ₀)
            ((pins.getD i default).instantiateLevelParams cv.levelParams us) := by
  obtain ⟨c, t, gty, hc, ht, hidx, -, hci, -, hM, -⟩ := R.new_find hf hn
  obtain ⟨rfl, rfl, rfl, -, rfl⟩ : t.1 = cv ∧ pp.majorIdxAt c = mI ∧ pp.rulePrefixAt c = rP ∧
      recKExpected pp t.2.1 = isK ∧ generatedRules (pp.rulePrefixAt c) t.2.1 t.2.2 = rules := by
    injection hci with h1 h2 h3 h4 h5; exact ⟨h1.symm, h2.symm, h3.symm, h4.symm, h5.symm⟩
  intro us hus lvls pins hfn
  cases hmb : t.2.1.member with
  | some _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hfire, _⟩ := R.rule_at ht hrl
    rw [hfire, hmb] at hfn; exact nomatch hfn
  | none =>
    have hmb' : (R.g.cls.getD (R.rd.recCls.getD ((out.map (·.1.name)).idxOf n) 0)
        default).member = none := by rw [hidx, ← hM]; exact hmb
    have hlp : GenPinLps t.1 (pp.rulePrefixAt c)
        (R.g.cls.getD (R.rd.recCls.getD ((out.map (·.1.name)).idxOf n) 0) default) := by
      rw [hidx, ← hM]; exact genPinLps_of R ht hmb
    exact genRulePins_of R hg φ hn hf hrl (hds hmb') hlp us hus lvls pins hfn

end Pins

/-! ## 3. The `ih` data across the recursors' cons -/

/-- **The `ih` pieces of recursor `c`'s `j`-th rule resolve, annotations forgotten** (the pieces
`genIhd` evaluates: the `ih` binders, the index arguments, the applied field). -/
@[expose] def GenIhdRNF (env : Env) (g : ClassGen) (rd : ClassRead) (c j : Nat) : Prop :=
  ∀ q ∈ (genCtorAt g rd c j).recs,
    (∀ b ∈ (((g.ihParts q.2.1 q.2.2
        ((((ConLeche.targetPiDomsWith (((ConLeche.openPisAtFvars (genCtorAt g rd c j).nF
          (genCtorAt g rd c j).tyD g.pre.length).map (·.1)).getD []) (genCtorAt g rd c j).tyN)).getD
          []).getD q.1 default) (g.pre.length + (genCtorAt g rd c j).nF)).getD ([], [])).1.map
          g.binder), RNF env b) ∧
    (∀ e ∈ ((g.ihParts q.2.1 q.2.2
        ((((ConLeche.targetPiDomsWith (((ConLeche.openPisAtFvars (genCtorAt g rd c j).nF
          (genCtorAt g rd c j).tyD g.pre.length).map (·.1)).getD []) (genCtorAt g rd c j).tyN)).getD
          []).getD q.1 default) (g.pre.length + (genCtorAt g rd c j).nF)).getD ([], [])).2,
        RNF env e) ∧
    RNF env (Expr.mkAppN ((((ConLeche.openPisAtFvars (genCtorAt g rd c j).nF
          (genCtorAt g rd c j).tyD g.pre.length).map (·.1)).getD []).getD q.1 default)
      ((g.ihParts q.2.1 q.2.2
        ((((ConLeche.targetPiDomsWith (((ConLeche.openPisAtFvars (genCtorAt g rd c j).nF
          (genCtorAt g rd c j).tyD g.pre.length).map (·.1)).getD []) (genCtorAt g rd c j).tyN)).getD
          []).getD q.1 default) (g.pre.length + (genCtorAt g rd c j).nF)).getD ([], [])).1)

private theorem genIh_mk_eq {V : Type w} [SetTheory V] {t n : Nat}
    {tele tele' : TeleS V n} {is is' : List V → List V} {x x' : List V → V}
    {ht1 : ConLeche.SetTheory.Tower.HasTele tele} {ht2 : ConLeche.SetTheory.Tower.HasTele tele'}
    {hl1 : ∀ bs, (is bs).length = (is []).length} {hl2 : ∀ bs, (is' bs).length = (is' []).length}
    {hi1 : DefList n (is []).length fun v => is (List.ofFn v)}
    {hi2 : DefList n (is' []).length fun v => is' (List.ofFn v)}
    {hx1 : ConLeche.SetTheory.Tower.HasListFun n x}
    {hx2 : ConLeche.SetTheory.Tower.HasListFun n x'}
    (ht : tele = tele') (his : is = is') (hx : x = x') :
    GenIh.mk t n tele is x ht1 hl1 hi1 hx1 = GenIh.mk t n tele' is' x' ht2 hl2 hi2 hx2 := by
  subst ht; subst his; subst hx; rfl

/-- **The `ih` data reads alike in two models agreeing on `env`**, where its pieces resolve. -/
theorem genIhdS_congr {env : Env} {M M' : Name → List Nat → V} (hM : AgreeOn env M M')
    {g : ClassGen} {rd : ClassRead} {c j : Nat} (h : GenIhdRNF env g rd c j) (ψ : Name → Nat)
    (xs fs : List V) : genIhd M' ψ g rd xs c j fs = genIhd M ψ g rd xs c j fs := by
  unfold genIhd
  refine List.map_congr_left fun q hq => ?_
  obtain ⟨hb, he, hx⟩ := h q hq
  simp only
  refine genIh_mk_eq (openTele_congr_M_rnf hM ρ₀ _ _ _ hb).symm ?_ ?_
  · funext as
    exact List.map_congr_left fun e hei => (eval_congr_M_rnf hM ρ₀ (he e hei)).symm
  · funext as
    exact (eval_congr_M_rnf hM ρ₀ hx).symm

/-! ### The pieces resolve, from the stored type -/

omit [SetTheory V] in
/-- The slot the generator finds is a minor slot of the class and the name. -/
theorem genSlotOf_slot {g : ClassGen} {c : Nat} {C : Name} {s : Nat}
    (h : genSlotOf g c C = some s) : ∃ ihs0, g.slots[s]? = some (.minor c C ihs0) := by
  unfold genSlotOf at h
  have hs := List.mem_range.mp (List.mem_of_find?_eq_some h)
  have hp := List.find?_some h
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs, Option.getD_some] at hp
  revert hp
  cases hsl : g.slots[s] with
  | motive _ => intro hp; exact nomatch hp
  | minor c' C' ihs0 =>
    intro hp
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    exact ⟨ihs0, by rw [List.getElem?_eq_getElem hs, hsl]⟩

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
theorem map_eq_getD {α β : Type} {f : α → β} (d : α) :
    ∀ {l l' : List α}, l.map f = l'.map f → ∀ i, f (l.getD i d) = f (l'.getD i d)
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => nomatch h
  | _ :: _, [], h, _ => nomatch h
  | a :: l, a' :: l', h, i => by
    simp only [List.map_cons, List.cons.injEq] at h
    cases i with
    | zero => simpa using h.1
    | succ i => simpa using map_eq_getD d h.2 i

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

omit [SetTheory V] in
/-- The binders and the leaf of an `ih`: its variables are free variables. -/
theorem ihParts_fvars {g : ClassGen} {t tele : Nat} {w : Expr} {d : Nat} {xs idx : List Expr}
    (h : g.ihParts t tele w d = some (xs, idx)) : ∀ y ∈ xs, ∃ i T, y = .fvar i T := by
  unfold ClassGen.ihParts at h
  obtain ⟨⟨ys, leaf⟩, hop, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  intro y hy
  obtain ⟨k, hk⟩ := List.getElem?_of_mem hy
  obtain ⟨T, rfl⟩ := ConLeche.openPisAtFvars_index _ _ _ hop k y hk
  exact ⟨_, T, rfl⟩

omit [SetTheory V] in
/-- Two lists agreeing after a map: every element of the first has a partner in the second. -/
theorem exists_of_map_eq {α β : Type} {f : α → β} {l l' : List α} (h : l.map f = l'.map f)
    {a : α} (ha : a ∈ l) : ∃ a' ∈ l', f a' = f a := by
  have : f a ∈ l'.map f := h ▸ List.mem_map_of_mem ha
  exact List.mem_map.mp this

/-- **The `ih` pieces resolve where the shared prefix does** (the minor premise of the rule's
constructor is a binder of the prefix): the rule's pieces are the minor premise's `ih` pieces
opened at the rule frame (`targetPiDomsWith_erase`, `ihParts_erase`). -/
theorem genIhdRNF_of {env : Env} {g : ClassGen} (hg : ClassGenScoped g) {rd : ClassRead}
    {c j : Nat} (hnd : ((g.ctors.getD (genClsOf rd c) []).map (·.cv.name)).Nodup)
    (hpre : ∀ b ∈ g.pre, RNF env b)
    (hx : genCtorAt g rd c j ∈ g.ctors.getD (genClsOf rd c) [])
    {recOf : Nat → Option Name} {rlvls : List Level} {gen : Expr}
    (hgen : ConLeche.classGenRule g recOf rlvls (genClsOf rd c) (genCtorAt g rd c j) = some gen) :
    GenIhdRNF env g rd c j := by
  unfold GenIhdRNF
  generalize genCtorAt g rd c j = x at hx hgen ⊢
  obtain ⟨s, fvs, res, ws, ihs, hslot, -, hop, hws, -, -, hih⟩ := classGenRule_spec hgen
  obtain ⟨ihs0, hss⟩ := genSlotOf_slot hslot
  obtain ⟨x', T', hfind, hmin, hpreT⟩ := ConLeche.ClassGen.prefixBinders_minor hg hss
  obtain rfl := find?_name_self hnd hx hfind
  have hT' : RNF env T' := hpre T' (List.mem_of_getElem? hpreT)
  obtain ⟨fvs', res', ws', ihs', concl, hop', hws', rfl, -, hih'⟩ := minorTy_spec' hmin
  have hT2 := (RNF.closeTelescope _ _ _ hT').1
  have hfl := ConLeche.Verify.openPisAtFvars_length _ hop
  have hfl' := ConLeche.Verify.openPisAtFvars_length _ hop'
  have hfv : ∀ y ∈ fvs, ∃ i T, y = .fvar i T := fun y hy => by
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hy
    obtain ⟨T, rfl⟩ := ConLeche.openPisAtFvars_index _ _ _ hop k y hk
    exact ⟨_, T, rfl⟩
  have hfv' : ∀ y ∈ fvs', ∃ i T, y = .fvar i T := fun y hy => by
    obtain ⟨k, hk⟩ := List.getElem?_of_mem hy
    obtain ⟨T, rfl⟩ := ConLeche.openPisAtFvars_index _ _ _ hop' k y hk
    exact ⟨_, T, rfl⟩
  have hwsE := targetPiDomsWith_erase fvs fvs' hfv hfv' (by rw [hfl, hfl']) rfl hws hws'
  intro q hq
  obtain ⟨l, hl⟩ := List.getElem?_of_mem hq
  obtain ⟨xs, idx, r, ih, -, hpart, -, -⟩ := hih l q hl
  obtain ⟨xs', idx', hpart', hihl⟩ := hih' l q hl
  have hih2 := hT2 _ (List.mem_append_right _ (List.mem_of_getElem? hihl))
  obtain ⟨hbs', hbody'⟩ := RNF.closeTelescope _ _ _ hih2
  have hidx' := ((RNF.mkAppN _ _).mp hbody').2
  have hwq : eraseFVars (ws.getD q.1 default) = eraseFVars (ws'.getD q.1 default) := by
    exact map_eq_getD default hwsE q.1
  obtain ⟨hxsE, hidxE⟩ := ihParts_erase hwq hpart hpart'
  simp only [hop, hws, hpart, Option.map_some, Option.getD_some]
  refine ⟨fun b hb => ?_, fun e he => ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    obtain ⟨y', hy', hE⟩ := exists_of_map_eq hxsE hy
    have := (RNF.of_erase hE).mp (hbs' _ (List.mem_map_of_mem hy'))
    exact this
  · obtain ⟨e', he', hE⟩ := exists_of_map_eq hidxE he
    exact (RNF.of_erase hE).mp (hidx' _ (List.mem_append_left _ he'))
  · refine (RNF.mkAppN _ _).mpr ⟨?_, fun y hy => ?_⟩
    · have hq1 : q.1 < fvs.length := by rw [hfl]; exact ClassCtor.recs_lt hq
      obtain ⟨i, T, he⟩ := hfv _ (List.getElem_mem hq1)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq1, Option.getD_some, he]
      exact RNF.fvar i T
    · obtain ⟨i, T, rfl⟩ := ihParts_fvars hpart y hy
      exact RNF.fvar i T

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
  exact (RNF.closeTelescope _ _ _ hR).1 b
    (List.mem_append_left _ (List.mem_append_left _ hb))

omit [SetTheory V] in
/-- **Every constructor of recursor `c`'s class has its `ih` pieces resolving** at a run. -/
theorem genRun_ihdRNF
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (hg : ClassGenScoped R.g) (hnd : GenCtorNames R.g) {c : Nat} (hc : c < out.length)
    (j : Nat) : GenIhdRNF envC R.g R.rd c j := by
  obtain ⟨rc, cls, gty, rhss, -, hcls, -, -, -, -, -, -, hrules⟩ := R.out_at hc
  have hcl : genClsOf R.rd c = cls := by
    simp [genClsOf, List.getD_eq_getElem?_getD, hcls]
  have hgc : genCtorAt R.g R.rd c j = (R.g.ctors.getD cls []).getD j default := by
    simp only [genCtorAt, hcl]
  by_cases hj : j < (R.g.ctors.getD cls []).length
  · have hxj : (R.g.ctors.getD cls [])[j]? = some (genCtorAt R.g R.rd c j) := by
      rw [hgc, ← List.getElem_eq_getD default, List.getElem?_eq_getElem hj]
    obtain ⟨gen, -, -, hgen, -⟩ := (ConLeche.classRulesOk_run hrules).2 j _ hxj
    rw [← hcl] at hgen hxj
    exact genIhdRNF_of hg (hnd _) (genRun_pre_rnf R hc) (List.mem_of_getElem? hxj) hgen
  · have hd : genCtorAt R.g R.rd c j = default := by
      rw [hgc, show (R.g.ctors.getD cls []).getD j default
        = ((R.g.ctors.getD cls [])[j]?).getD default from List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by omega)]; rfl
    intro q hq
    rw [hd] at hq
    change q ∈ ([] : List (Nat × Nat × Nat)) at hq
    exact nomatch hq

/-- **`GenRuleIhd` at a run** (F8's row): the `ih` data reads alike at the recursors' model
and the constructors'. -/
theorem genRuleIhdS_of {Mc : Name → List Nat → V}
    (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    (hg : ClassGenScoped R.g) (hnd : GenCtorNames R.g) {K : Nat} {nT : Nat → Nat}
    {Gm : (Name → Nat) → GenFam V Mc K nT} {hS : ∀ ψ, (Gm ψ).Split}
    (φ : Name → Nat) {cv : ConstantVal} {mI rP : Nat} {rl : RecRule} {c : Nat}
    (hc : c < out.length) :
    GenRuleIhd (genRecMS Mc Gm hS out pp) Mc (consBlockRecsT pp 0 out envC) R.g R.rd φ cv mI rP
      rl c := by
  have hag : AgreeOn envC Mc (genRecMS Mc Gm hS out pp) := agreeOn_recConsM (genRun_names_fresh R)
  intro us _ _ _ _ _ _ _ xs ys _ _ _ _ _ _ _ _ j
  exact genIhdS_congr hag (genRun_ihdRNF R hg hnd hc j) _ _ _

end RunIhd


/-! ## The decoding row at a class of nonzero width -/

section Dec

variable {Mc : Name → List Nat → V} {K : Nat} {nT : Nat → Nat}
  {Gm : (Name → Nat) → GenFam V Mc K nT}

/-- **The fired constructor spine is the class's injection** of the rule's constructor `j` at the
fields (from the constructor's own fit: `ctor_reads_carrier` at its parameters, the clause's
`ctor`, `injFrame` and the rule's levels — the block install's reading of the constructor). -/
@[expose] def GenCtorInj (M' : Name → List Nat → V) (env₃ : Env) (g : ClassGen) (rd : ClassRead)
    (Gm : (Name → Nat) → GenFam V Mc K nT) (φ : Name → Nat) (cv : ConstantVal) (mI rP : Nat)
    (rl : RecRule) (c : Nat) : Prop :=
  RuleSpine env₃ M' φ cv mI rP rl fun us usj _ ys cnP =>
    ∀ j, (g.ctors.getD (genClsOf rd c) [])[j]? = some (genCtorAt g rd c j) →
      RecRule.ctor rl = (genCtorAt g rd c j).cv.name →
      j < (Gm (Level.assign cv.levelParams (lv φ us))).C.nCt c ∧
      (ys.drop cnP).length = ((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).nF
        ((Gm (Level.assign cv.levelParams (lv φ us))).C.m c) j ∧
      ctorApp M' φ rl usj ys =
        (Gm (Level.assign cv.levelParams (lv φ us))).C.injX c j (ys.drop cnP)

/-- **Fields fitting the class's field telescope at the carrier fit the declared field
telescope at the prefix** (F4's `declared_reads` at `genCls_declared_member`/`genCls_declared_out`:
the two telescopes are `TeleEq`). -/
@[expose] def GenDeclTele (M' : Name → List Nat → V) (g : ClassGen) (rd : ClassRead)
    (Gm : (Name → Nat) → GenFam V Mc K nT) (rP : Nat) (c : Nat) : Prop :=
  ∀ (ψ : Name → Nat) (pre : List V) (j : Nat),
    (g.ctors.getD (genClsOf rd c) [])[j]? = some (genCtorAt g rd c j) →
    j < (Gm ψ).C.nCt c → (Gm ψ).C.Live pre c → pre.length = rP → ∀ fs : List V,
    FitsS (((Gm ψ).C.D c).fields ((Gm ψ).C.ψ c) ((Gm ψ).C.m c) j ((Gm ψ).C.ps c pre)
      (((Gm ψ).C.D c).holes ((Gm ψ).C.ψ c) ((Gm ψ).C.ps c pre)
        (((Gm ψ).C.D c).carrier ((Gm ψ).C.ψ c) ((Gm ψ).C.ps c pre)))) fs →
    FitsS (evalTele M' ψ (setFs σ₀ 0 pre) (genCtorAt g rd c j).nF ρ₀ (genCtorAt g rd c j).tyD) fs

/-- **The class's width is nonzero, or the `Prop` route holds** at every fired spine. -/
@[expose] def GenWidth (M' : Name → List Nat → V) (env₃ : Env) (Gm : (Name → Nat) → GenFam V Mc K nT)
    (φ : Name → Nat) (cv : ConstantVal) (mI rP : Nat) (rl : RecRule) (c : Nat) : Prop :=
  RuleSpine env₃ M' φ cv mI rP rl fun us usj xs ys cnP =>
    ((Gm (Level.assign cv.levelParams (lv φ us))).C.D c).w
        ((Gm (Level.assign cv.levelParams (lv φ us))).C.ψ c) ≠ 0 ∨
      ((Gm (Level.assign cv.levelParams (lv φ us))).ℓ = 0 ∧
        (ParamsAgree M' φ cv us rl usj xs ys cnP mI rP →
          appList (evalS M' φ ((RecRule.rhs rl).instantiateLevelParams cv.levelParams us))
            (xs.take rP ++ ys.drop cnP) ∈ˢ
          (Gm (Level.assign cv.levelParams (lv φ us))).B c
            (xs.take rP ++ xs.drop rP ++ [ctorApp M' φ rl usj ys])))

/-- **`GenRuleDec` from the injection row, the declared telescope and the width**: at a class
of nonzero width the fired major lies in the class's carrier at the recursor's index tuple
(`genMajor_of_split`), decodes there (`carrier_case`), and the decoding is the rule's
constructor at the fields (`mkInj` against `GenCtorInj`); the declared fields fit by
`GenDeclTele`.  Otherwise the `Prop` route. -/
theorem genRuleDecS_of {M' : Name → List Nat → V} {env₃ : Env} {g : ClassGen} {rd : ClassRead}
    (hS : ∀ ψ, (Gm ψ).Split) {φ : Name → Nat} {cv : ConstantVal} {mI rP : Nat} {rl : RecRule}
    {c : Nat} (hc : c < K) (hsp : GenSpine M' Gm φ cv mI rP c)
    (hinj : GenCtorInj M' env₃ g rd Gm φ cv mI rP rl c)
    (htele : GenDeclTele M' g rd Gm rP c)
    (hw : GenWidth M' env₃ Gm φ cv mI rP rl c) :
    GenRuleDec M' Mc env₃ g rd Gm φ cv mI rP rl c := by
  intro us hus cvj cnP cnF iT hfj usj xs ys hxl hyl husj hsub hsp' hpin hfit hfitj j hxj hnm
  rcases hw us hus cvj cnP cnF iT hfj usj xs ys hxl hyl husj hsub hsp' hpin hfit hfitj with
    hw0 | hprop
  case inr => exact Or.inr hprop
  refine Or.inl ?_
  obtain ⟨hj, hlen, hci⟩ :=
    hinj us hus cvj cnP cnF iT hfj usj xs ys hxl hyl husj hsub hsp' hpin hfit hfitj j hxj hnm
  obtain ⟨hl, -, hti, hx⟩ := genMajor_of_split hS hc hsp hus hfit
  have hok := (Gm (Level.assign cv.levelParams (lv φ us))).ok
  have hcl := hok.cl c hc
  rw [hci] at hx
  obtain ⟨j', fs', hf', heq⟩ :=
    hcl.carrier_case hl.2 (hok.lt_N hc) (TgtCls.idx_of_mem_Is hti) hx
  obtain ⟨rfl, rfl⟩ := hcl.mkInj _ hw0 _ (hok.lt_N hc) j (ys.drop cnP) j' fs' hj hf'.1 hlen
    hf'.2.1.length_eq heq
  refine ⟨hj, hci, hf', ?_⟩
  have hpl : (xs.take rP).length = rP := by
    rw [List.length_take, hxl, Nat.min_eq_left]
    have hmI := hsp.1
    have hrP := ((hsp.2 us hus).1)
    have := (Gm (Level.assign cv.levelParams (lv φ us))).hrP c hc
    omega
  exact htele _ (xs.take rP) j hxj hj hl hpl _ hf'.2.1

end Dec

end ConLeche.Model
