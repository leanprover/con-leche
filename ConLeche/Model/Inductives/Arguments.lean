module

public import ConLeche.Model.Inductives.RuleAt
import ConLeche.Model.Capstone
import ConLeche.Semantics.EvalGen
import ConLeche.Verify.Abstract
import ConLeche.Verify.Shift
import ConLeche.Verify.Inductives.RunInversions
import ConLeche.Verify.Inductives.ExprShape

public section

/-!
# The container parameters of a nested rule

A recursor whose major is a nested occurrence fires its rules at the container's levels and
parameters (`recFire`'s `.nested` pins), expressions over the recursor prefix.  `Stored.rulePin`
shows each pin well denoted in the recursors' model at every prefix that fits the stored recursor
type; the firing laws (`Stored.fireLaw`) need it to evaluate the pins.  The second section evaluates
the arguments of a telescope's conclusion after the telescope is opened at fresh variables
(`openPisAtFvars_getAppArgs_eval`, `targetPiDomsWith_eval`), for the minor premise, callee and field
proofs.
-/

namespace ConLeche.Model

variable {lim : Nat}
open Sem SetModel SetTheory Tower

universe w

section
open Model.Rules
variable {V : Type w} [SetTheory V]

omit [SetTheory V] in
theorem pushList_push (ys : List V) (x : V) (ρ : BVarIdx → V) :
    pushList ys (push x ρ) = instE ys.length x (pushList ys ρ) := by
  simpa [instE_zero] using pushList_instE x ys 0 ρ

end

section
open Model.Rules
variable {V : Type w} {M : Name → List Nat → V} {ψ : Name → Nat} [SetTheory V]

/-- Abstracting the first `xs.length` free variables of `e` into bound variables under `ys`
gives the same definedness and value with `xs` pushed onto the bound environment as `e` has
with `xs` assigned to the free variables. -/
theorem eval_abstractPrefix (xs ys : List V) {e : Expr} (sc : Expr.WScoped xs.length e)
    (bd : e.looseBVarsBounded ys.length = true) :
    (WellDenoted M ψ σ₀ (pushList ys (pushList xs ρ₀)) (Expr.abstractPrefix xs.length ys.length e) ↔
      WellDenoted M ψ (setFs σ₀ 0 xs) (pushList ys ρ₀) e) ∧
    eval M ψ σ₀ (pushList ys (pushList xs ρ₀)) (Expr.abstractPrefix xs.length ys.length e) =
      eval M ψ (setFs σ₀ 0 xs) (pushList ys ρ₀) e := by
  obtain ⟨zs, rfl⟩ : ∃ zs, xs = List.reverse zs := ⟨xs.reverse, (List.reverse_reverse _).symm⟩
  induction zs generalizing e ys with
  | nil => exact ⟨Iff.rfl, rfl⟩
  | cons x zs ih =>
    rw [List.reverse_cons] at sc ⊢
    rw [List.length_append, List.length_singleton] at sc
    have h := ih (x :: ys) (e := e.abstract1 zs.reverse.length ys.length)
      (bd := looseBVarsBounded_abstract1 _ _ bd) (sc := WScoped.abstract1 _ sc)
    simp only [List.length_append, List.length_nil, Expr.abstractPrefix, pushList_append,
      pushList, setFs_append, Nat.zero_add, setFs_cons, setFs_nil, List.length_cons] at h ⊢
    rw [h.1, h.2, pushList_push, WD_abstract1F x bd sc.fvarsBelow,
        eval_abstract1F x bd sc.fvarsBelow]
    exact ⟨Iff.rfl, rfl⟩

end

section
open Model.Rules
variable {V : Type w} [SetTheory V]

omit [SetTheory V] in
theorem setFList_eq_setFs (xs : List V) (σ : Nat → V) (d : Nat) : setFList σ d xs = setFs σ d
    xs := by
  induction xs generalizing σ d with
  | nil => rw [setFList_nil, setFs_nil]
  | cons x xs ih => rw [setFList_cons, setFs_cons, ih]

end

section
variable {V : Type w} {M : Name → List Nat → V} {ψ : Name → Nat} {σ : Nat → V} {τ : Nat → V}
  {ρ : BVarIdx → V} [SetTheory V]

theorem getAppArgs_eval_congr {e : Expr} {d : Nat} (sc : Expr.fvarsBelow d e)
    (eq : ∀ l, l < d → σ l = τ l) :
    e.getAppArgs.map (eval M ψ σ ρ) = e.getAppArgs.map (eval M ψ τ ρ) :=
  List.map_congr_left fun _ h => eval_congr_σ eq ρ (Expr.fvarsBelow_getAppArgs _ sc _ h)

end

section
variable {V : Type w} {M : Name → List Nat → V} {ψ : Name → Nat} {σ : Nat → V} {ρ : BVarIdx → V}
  [SetTheory V]

theorem piBody_getAppArgs_eval_instantiate1 {d : Nat} {e : Expr} {n : Nat} (ty : Expr) (x : V)
    (sc : Expr.fvarsBelow d e) (strip : (e.stripPis n).isSome = true) (k : Nat)
    (ys : List V) (len : ys.length = n) :
    (piBody n (e.instantiate1 (.fvar d ty) k)).getAppArgs.map
      (eval M ψ (setF σ d x) (pushList ys ρ)) =
    (piBody n e).getAppArgs.map (eval M ψ σ (pushList ys (instE k x ρ))) := by
  rw [piBody_instantiate1 _ _ _ strip, Expr.getAppArgs_instantiate1_fvar, List.map_map,
      pushList_instE, len]
  refine List.map_congr_left fun a h => ?_
  simp only [Function.comp_apply, eval_instantiate1 (by simp [Expr.looseBVarsBounded] :
    (Expr.fvar d ty).looseBVarsBounded 0 = true), eval_fvar, setF_same]
  exact eval_congr_σ (fun _ hl => setF_lt x hl) _
    (Expr.fvarsBelow_getAppArgs _ (fvarsBelow_piBodyE _ sc) _ h)

end

section
variable {V : Type w} {M : Name → List Nat → V} {ψ : Name → Nat} {σ : Nat → V} {ρ : BVarIdx → V}
  [SetTheory V]

/-- **Arguments after opening**: the conclusion of a telescope opened at free variables `d …`
assigned `xs` has the same argument values as the telescope's body with `xs` pushed as bound
variables. -/
theorem openPisAtFvars_getAppArgs_eval {n d : Nat} {e res : Expr} {vs : List Expr}
    (op : openPisAtFvars n e d = some (vs, res)) (sc : Expr.fvarsBelow d e)
    (xs : List V) (len : xs.length = n) :
    res.getAppArgs.map (eval M ψ (setFs σ d xs) ρ) =
      (piBody n e).getAppArgs.map (eval M ψ σ (pushList xs ρ)) := by
  induction n generalizing e d σ vs xs with
  | zero =>
    rw [List.length_eq_zero_iff.mp len]
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at op
    rw [← op.2]
    rfl
  | succ n ih =>
    obtain ⟨a, b, rfl, _⟩ := stripPis_succ (stripPis_isSome_of_openPisAtFvars _ op)
    cases h : openPisAtFvars n (b.instantiate1 (.fvar d a)) (d + 1) with
    | none => simp [openPisAtFvars, h] at op
    | some p =>
      have ⟨ws, t⟩ := p
      simp only [openPisAtFvars, h, Option.some.injEq, Prod.mk.injEq] at op
      have eq := op.2
      subst t
      cases xs with
      | nil => exact nomatch len
      | cons x xs =>
        have lx := Nat.succ.inj len
        rw [setFs_cons, ih h (Expr.fvarsBelow_instantiate1 0 sc.2) xs lx]
        have sh := stripPis_isSome_of_inst_fvar n b 0 (stripPis_isSome_of_openPisAtFvars _ h)
        rw [piBody_getAppArgs_eval_instantiate1 a x sc.2 sh 0 xs lx, instE_zero]
        rfl

end

section
variable {V : Type w} {M : Name → List Nat → V} {ψ : Name → Nat} {σ : Nat → V} {ρ : BVarIdx → V}
  [SetTheory V]

/-- **Arguments after a domain walk**: the `i`-th domain that `targetPiDomsWith` returns, with
the variables `vs` assigned `xs`, has the same telescope and the same conclusion argument values
as the `i`-th domain of `e` read with the first `i` values pushed as bound variables. -/
theorem targetPiDomsWith_eval {d i n : Nat} {e : Expr} {vs ws : List Expr}
    (op : targetPiDomsWith vs e = some ws)
    (vars : ∀ (k : Nat) (v : Expr), vs[k]? = some v → ∃ a, v = .fvar (d + k) a)
    (sc : Expr.fvarsBelow d e) (xs : List V) (len : xs.length = vs.length)
    (hi : i < vs.length) (strip : ((ws.getD i default).stripPis n).isSome = true) :
    (e.stripPis (i + 1)).isSome = true ∧ ((piDom i e).stripPis n).isSome = true ∧
    evalTele M ψ (setFs σ d xs) n ρ (ws.getD i default) =
      evalTele M ψ σ n (pushList (xs.take i) ρ) (piDom i e) ∧
    ∀ ys : List V, ys.length = n →
      (piBody n (ws.getD i default)).getAppArgs.map
        (eval M ψ (setFs σ d xs) (pushList ys ρ)) =
      (piBody n (piDom i e)).getAppArgs.map
        (eval M ψ σ (pushList ys (pushList (xs.take i) ρ))) := by
  induction vs generalizing d i σ e xs ws ρ with
  | nil => exact nomatch hi
  | cons v vs ih =>
    obtain ⟨ty, eq⟩ := vars 0 v rfl
    rw [Nat.add_zero] at eq
    subst v
    cases e <;> simp [targetPiDomsWith] at op
    rename_i A B
    obtain ⟨ds, hd, rfl⟩ := op
    have tail : ∀ (k : Nat) (v : Expr), vs[k]? = some v → ∃ a, v = .fvar (d + 1 + k) a := by
      intro k v h
      rw [show d + 1 + k = d + (k + 1) by omega]
      exact vars (k + 1) _ h
    cases i with
    | zero =>
      have ag : ∀ l, l < d → setFs σ d xs l = σ l := fun _ h => setFs_lt xs h
      exact ⟨rfl, strip, evalTele_congr_σ ag _ _ sc.1,
        fun _ _ => getAppArgs_eval_congr (fvarsBelow_piBodyE n sc.1) ag⟩
    | succ i =>
      cases xs with
      | nil => exact nomatch len
      | cons x xs =>
        have ⟨sh, hs, tele, args⟩ := ih (σ := setF σ d x) (ρ := ρ) hd tail
          (Expr.fvarsBelow_instantiate1 0 sc.2) xs (Nat.succ.inj len) (Nat.lt_of_succ_lt_succ hi) strip
        have sb := stripPis_isSome_of_inst_fvar _ B 0 sh
        rw [Rules.piDom_instantiate1 _ i 0 sb, Nat.zero_add] at hs tele args
        have sa := stripPis_isSome_of_inst_fvar _ _ _ hs
        have sa' := Rules.fvarsBelow_piDom i sc.2
        have lp : (xs.take i).length = i := by
          rw [List.length_take]
          simp only [List.length_cons] at hi len
          omega
        have eq : instE i x (pushList (xs.take i) ρ) = pushList (xs.take i) (push x ρ) := by
          rw [pushList_push, lp]
        refine ⟨by simpa [Expr.stripPis] using sb, sa, ?_, fun ys hy => ?_⟩
        · rw [(evalTele_open x n i _ sa' sa).1, eq] at tele
          exact tele
        have h := args ys hy
        rw [piBody_getAppArgs_eval_instantiate1 ty x sa' sa i ys hy, eq] at h
        exact h

end

end ConLeche.Model

namespace ConLeche.Model.IndSig
open Sem SetModel SetTheory Tower

universe w

section

open Model.Rules

variable {V : Type w} [SetTheory V] {env env₂ : Env} {block : List ConstantInfo}
  {raw : BlockShape} {I : IndSig lim env block raw env₂} {r : RecShape} {rl : RecRule}
  {M : Name → List Nat → V} {ψ : Name → Nat}

/-- The checker's harvested claims hold in any model of `I.E` whose values are the recursors'
model `R.values m.M`. -/
theorem Stored.claims (S : I.Stored) (m : EnvModel V env) (off : OffBase env m.M)
    (R : I.Elimination V) (a : EnvModel V I.E) (ha : a.M = R.values m.M) (ψ : Name → Nat) :
    HarvestClaims lim I.E a.M ψ := by
  have base : ∀ c, natOpName c = true → I.E.find? c = none → a.M c [] = pt := by
    intro c op h
    have no : env.find? c = none := by
      cases e : env.find? c with
      | none => rfl
      | some ci => rw [(S.formersExt m.wf).find _ _ e] at h; exact nomatch h
    have no' : env₂.find? c = none := by
      cases e : env₂.find? c with
      | none => rfl
      | some ci =>
        rcases S.lookup e with old | entry
        · rw [no] at old; exact nomatch old
        rw [← Env.find?_name e, entry.notOp] at op
        exact nomatch op
    simp [ha, Elimination.values, no, no', interpret, off.pt no]
  have h := checkSoundAtP5 (lim := lim) a (rulesInputsS_of a base ψ)
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- The checker inferred the types of a nested class's container parameters `ds`. -/
theorem checkedPins (c : Fin I.gen.Ms.length) (outside : (I.row c).member = none) :
    targetPinTys (pureOps (.verified lim)) I.E I.p.nP (I.row c).ds = .ok () := by
  have ⟨m, hm, eq, _⟩ := (genRun_Ms I.gen).2 _ (I.row c) (List.getElem?_eq_getElem c.isLt)
  have pins := classMajors_pins I.gen.hMs₀ _ (List.mem_of_getElem? hm)
  rw [eq] at outside ⊢
  unfold targetMajorPins at pins
  change m.member = none at outside
  simp only [outside, Option.isNone_none, ↓reduceIte] at pins
  have ⟨u, h, _⟩ := exceptBind_ok pins
  cases u
  exact h

end

section

open Model.Rules

variable {V : Type w} [SetTheory V] {env env₂ : Env} {block : List ConstantInfo}
  {raw : BlockShape} {I : IndSig lim env block raw env₂} {r : RecShape} {rl : RecRule}
  {M : Name → List Nat → V} {ψ : Name → Nat}

/-- A nested class's container parameter is scoped by the block's parameters, and its free
variables are well denoted at every fitting recursor prefix `xs`. -/
theorem pinFrame (scope : ClassGenScoped I.gen.g) (m : EnvModel V env) (off : OffBase env m.M)
    (ag : AgreeOn env m.M M) {xs : List V}
    (fit : FitsS (openTele M ψ ρ₀ σ₀ 0 I.gen.pre) xs) (c : Fin I.gen.Ms.length)
    (outside : (I.row c).member = none) {e : Expr} (he : e ∈ (I.row c).ds) :
    Frame I.p.nP e ∧ FvarsOk M ψ (setFs σ₀ 0 xs) e := by
  have members : ∀ cv ∈ I.p.formers, ScB 0 cv.type := by
    intro cv hc
    obtain ⟨ms, hm, rfl⟩ := List.mem_map.mp hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    have ⟨fv, bd⟩ := checkConstantVal_closed (I.checkedMember ⟨i, hi⟩)
    exact ScB.of_closed fv bd _
  have leaves := genRun_out_leaves I.gen members (M := I.row c)
    (List.getElem?_eq_getElem c.isLt) outside e he
  have sc : ScB I.p.nP e := by
    have row : I.gen.g.cls.getD c default = I.row c := by
      change I.gen.Ms.getD c default = _
      simp [List.getD_eq_getElem?_getD, c.isLt, row]
    exact scope.ds c e (row.symm ▸ he)
  have ⟨cv, body, hcv, op, _⟩ := genRun_ctx I.gen
  have ck : checkConstantVal (pureOps (.verified lim)) env cv = .ok () := by
    have h := List.mem_of_mem_head? hcv
    obtain ⟨ms, hm, rfl⟩ := List.mem_map.mp h
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    exact I.checkedMember ⟨i, hi⟩
  have ⟨fv, _, cr, bd⟩ := checkConstantVal_typeWF ck
  have wd := (WD_congr_M ag ρ₀ cr).mp (checkedType m off ck ψ).1
  have ⟨len, tele, _⟩ := openTele_openPisAtFvars (M := M) (φ := ψ) ρ₀ _ σ₀ op
    (members cv (List.mem_of_mem_head? hcv)).1.fvarsBelow
  have pre := scope.pre
  unfold ClassGen.prefixBinders at pre
  have ⟨bs, _, eq⟩ := Option.bind_eq_some_iff.mp pre
  simp only [Option.pure_def, Option.some.injEq] at eq
  change I.gen.ctx.params.map Expr.fvarTypeD ++ bs = I.gen.pre at eq
  have lx := fit.length_eq
  rw [← eq, List.length_append, List.length_map, len] at lx
  have plen : (xs.take I.p.nP).length = I.p.nP := by rw [List.length_take]; omega
  rw [← eq, ← List.take_append_drop I.p.nP xs] at fit
  have initial := ((FitsS_openTele_append _ _ _ _ _ (by rw [List.length_map, len]; exact plen)).mp fit).1
  have pars := (FitsS_of_heq (by rw [List.length_map, len]) tele _).mp initial
  have ⟨_, _, vs, _⟩ := openPisAtFvars_sem _ _ σ₀ op (frame0_of_closed fv bd)
    (stripPis_isSome_of_openPisAtFvars _ op) plen
    (fvarsOk_of_nil (Expr.fvarLeaves_eq_nil_of_not_hasFvar fv)) wd pars
  refine ⟨⟨sc.1, sc.2, fun l hl => ?_⟩, ?_⟩
  · have ⟨k, hk⟩ := List.getElem?_of_mem (leaves l hl)
    have ⟨_, hv, h⟩ := (genRun_params I.gen members).2 k _ hk
    rw [(Expr.fvar.inj hv).2]
    exact h.2
  apply Rules.FvarsOk.congr_below (σ := setFList σ₀ 0 (xs.take I.p.nP)) _ sc.1
  · intro l hl
    exact vs _ (leaves l hl) l (by simp [Expr.fvarLeaves])
  intro k hk
  rw [setFList_eq_setFs, ← List.take_append_drop I.p.nP xs, setFs_append, setFs_lt _ (by omega),
    List.take_append_of_le_length (by omega), List.take_take, Nat.min_self]

/-- A nested rule's pin is well denoted at a fitting prefix, in any model with the checker's
harvested claims. -/
theorem RuleAt.pin (q : I.RuleAt r rl) (scope : ClassGenScoped I.gen.g)
    (m : EnvModel V env) (off : OffBase env m.M) (ag : AgreeOn env m.M M)
    (claims : HarvestClaims lim I.E M ψ)
    {lvls : List Level} {pins : List Expr} (fire : recFire I.p r = .nested lvls pins)
    (i : Nat) (hi : i < pins.length) {xs : List V} (hx : xs.length = r.rP)
    (fit : FitsS (openTele M ψ ρ₀ σ₀ 0 I.gen.pre) xs) :
    WellDenoted M ψ σ₀ (pushList xs ρ₀) (pins.getD i default) := by
  rw [q.fire] at fire
  unfold generatedFire at fire
  cases hm : (I.row q.c).member with
  | some t => rw [hm] at fire; exact nomatch fire
  | none =>
    rw [hm] at fire
    have eq := (RecRuleFire.nested.inj fire).2
    subst pins
    have lt : i < (I.row q.c).ds.length := by simpa using hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem lt,
      Option.map_some, Option.getD_some, ← hx]
    have mem := List.getElem_mem (l := (I.row q.c).ds) lt
    have ⟨fr, ok⟩ := pinFrame scope m off ag fit q.c hm mem
    have ⟨_, inf⟩ := targetPinTys_infer (checkedPins q.c hm) mem
    have le : I.p.nP ≤ xs.length := by
      have h := (ClassGen.prefixBinders_scoped scope scope.pre).1
      rw [hx, q.prefixLen]
      change I.gen.g.nP ≤ I.gen.g.pre.length
      rw [h]
      omega
    exact (eval_abstractPrefix (M := M) (ψ := ψ) xs [] (fr.1.mono le) fr.2.1).1.mpr
      (claims.infer inf fr _ ok).1

/-- **A nested rule's pins are well denoted**: in the recursors' model, at a level
instantiation `us` and a prefix `xs` fitting the stored recursor type, each container
parameter of the rule's firing mode is well denoted. -/
theorem Stored.rulePin (S : I.Stored) (m : EnvModel V env) (off : OffBase env m.M)
    (R : I.Elimination V) (a : EnvModel V I.E) (ha : a.M = I.heads m.M)
    (b : EnvModel V I.headEnv) (hb : b.M = I.heads m.M)
    (d : EnvModel V I.bareEnv) (hd : d.M = R.values m.M)
    (q : I.RuleAt r rl) (scope : ClassGenScoped I.gen.g)
    {lvls : List Level} {pins : List Expr} (fire : recFire I.p r = .nested lvls pins)
    (i : Nat) (hi : i < pins.length) {xs : List V} (hx : xs.length = r.rP)
    (us : List Level) (fit : FitsS (teleS (R.values m.M) ψ r.rP
      (r.cvR.type.instantiateLevelParams r.cvR.levelParams us)) xs) :
    WellDenoted (R.values m.M) ψ σ₀ (pushList xs ρ₀)
      ((pins.getD i default).instantiateLevelParams r.cvR.levelParams us) := by
  let φ := Level.substFn ψ r.cvR.levelParams us
  have ag : AgreeOn I.E a.M (R.values m.M) := ha.symm ▸ S.formersAgree m.M R
  let a' := a.agree ag (a.laws.agree a.wf ag)
    (fun D h => LfpOk.transport a.wf ag (fun _ _ he _ => he) (a.lfp_ok D h))
  have claims : HarvestClaims lim I.E (R.values m.M) φ := S.claims m off R a' rfl φ
  rw [WD_instLevels]
  apply q.pin scope m off (R.agree m.M) claims fire i hi hx
  have ext : AgreeOn I.headEnv b.M d.M := by rw [hb, hd]; exact S.headsAgree m R
  have h := q.domains b d ext φ (k := r.rP) (by rw [q.major]; omega)
  have cr := (classConstOk_typeWF q.checkedTy).2.2.1
  change q.type.constsResolve I.headEnv = true at cr
  unfold teleS at fit h
  rw [evalTele_instLevels] at fit
  rw [evalTele_congr_M ext _ _ cr, hd] at h
  exact (FitsS_of_heq q.prefixLen (q.first scope _ φ) _).mp (h.fitsS_iff.mp fit)

end

section

variable {V : Type w} [SetTheory V] {M : Name → List Nat → V} {ψ : Name → Nat}
  {σ τ : Nat → V} {ρ : BVarIdx → V}

end

end ConLeche.Model.IndSig
