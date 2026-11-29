module

public import ConLeche.Model.Env.EnvModelS
public import ConLeche.Semantics.EvalLift
import ConLeche.Verify.Inductives.IotaRead
public import ConLeche.Verify.RuleEqs
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.InstLevels

public section

/-!
# The recursor rules' equations hold in an environment model (task NOTERM, L6b)

Every stored recursor rule's ι equation (`ConLeche.iotaEq`, read through the rule's constructor:
`∀ prefix fields, @Eq (motive indices major) (rec prefix indices major) (rhs prefix fields)`) has,
at every fit of its telescope, a type of the motive's universe for its `Eq` type, the left-hand
side a member of it and the right-hand side equal to it (`ruleEq_sides`).  This is what the
equation holds by, whatever `Eq` denotes; the bridge (`Model/IsModelBridge.lean`) reads it
through `Eq`'s law.  It comes from the model's two rule laws on values (`RecRuleLawS`, the
fired equation at a fit of the recursor's telescope, and `RecRuleFitS`, that fit from a fit of
the prefix and the fields), read at the recursor's own level parameters.

* §1 the syntax of telescopes and of the equation (model-free);
* §2 telescopes on values: a fit splits at an append, a fit of an instantiated telescope is a fit
  of its source at the instantiation's valuation;
* §3 `ruleEq_sides`.
-/

namespace ConLeche.Model

open ConLeche.Sem ConLeche.SetModel ConLeche.Verify SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal RecRule BVarIdx push ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]

/-! ## 1. Syntax -/

theorem find?_name {env : Env} {n : Name} {ci : ConstantInfo} (h : env.find? n = some ci) :
    ci.name = n := by
  have := List.find?_some h
  simpa using this

theorem ctorLevels_length (rl : RecRule) (lps : List Name) :
    (rl.ctorLevels lps).length = ConLeche.recFireLevelCount rl lps := by
  unfold RecRule.ctorLevels ConLeche.recFireLevelCount
  cases rl.fire <;> simp

/-- Levels read alike at `φ` give one composed assignment. -/
theorem substFn_map_subst_self (φ : Name → Nat) (lps : List Name) :
    ∀ (ks : List Name) (vs : List Level),
      Level.substFn φ ks (vs.map (Level.subst lps (lps.map Level.param)))
        = Level.substFn φ ks vs
  | [], _ => rfl
  | _ :: _, [] => rfl
  | k :: ks, v :: vs => by
    funext q
    simp only [List.map_cons, Level.substFn]
    rw [Level.eval_subst, Level.substFn_param_self, substFn_map_subst_self φ lps ks vs]

/-- **The spec's constructor levels are the fired comparands** at the recursor's own levels. -/
theorem substFn_ctorLevels (φ : Name → Nat) (rl : RecRule) (cnP : Nat) (lps cvjLps : List Name)
    (rP : Nat) :
    Level.substFn φ cvjLps (rl.ctorLevels cvjLps)
      = Level.substFn φ cvjLps
          (ConLeche.recFireComparands rl cnP lps (lps.map Level.param) cvjLps [] rP).1 := by
  unfold RecRule.ctorLevels ConLeche.recFireComparands
  split <;> rename_i h <;> simp only [h]
  · exact (substFn_map_subst_self φ lps cvjLps _).symm
  · exact (substFn_map_subst_self φ lps cvjLps _).symm
  · rw [show cvjLps.map (fun p => Level.subst lps (lps.map Level.param) (.param p))
        = (cvjLps.map Level.param).map (Level.subst lps (lps.map Level.param)) by
      rw [List.map_map]; rfl]
    exact (substFn_map_subst_self φ lps cvjLps _).symm

/-! ## 3. Syntax: telescopes and spines -/

/-- A peeled telescope is its binders over its body. -/
theorem stripPis_eq_foldr : ∀ (k : Nat) {e : Expr} {ds : List Expr} {b : Expr},
    e.stripPis k = some (ds, b) → e = ds.foldr .forallE b ∧ ds.length = k
  | 0, e, ds, b, h => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | k + 1, e, ds, b, h => by
    match e, h with
    | .forallE ty bo, h =>
      simp only [Expr.stripPis, Option.map_eq_some_iff] at h
      obtain ⟨⟨ds', b'⟩, hs, heq⟩ := h
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      obtain ⟨rfl, hl⟩ := stripPis_eq_foldr k hs
      exact ⟨rfl, by simp [hl]⟩

/-- A telescope peels to its binders and body. -/
theorem stripPis_foldr : ∀ (ds : List Expr) (b : Expr),
    (ds.foldr .forallE b).stripPis ds.length = some (ds, b)
  | [], _ => rfl
  | d :: ds, b => by
    simp only [List.foldr_cons, List.length_cons, Expr.stripPis, stripPis_foldr ds b,
      Option.map_some]

/-- A telescope's body is bounded past its binders. -/
theorem looseBVarsBounded_foldr_body : ∀ (ds : List Expr) {b : Expr} {j : Nat},
    (ds.foldr .forallE b).looseBVarsBounded j = true → b.looseBVarsBounded (j + ds.length) = true
  | [], _, _, h => h
  | _ :: ds, _, j, h => by
    simp only [List.foldr_cons, Expr.looseBVarsBounded, Bool.and_eq_true] at h
    have := looseBVarsBounded_foldr_body ds h.2
    rwa [show j + 1 + ds.length = j + (ds.length + 1) by omega] at this

/-- A telescope's binders are bounded at their depth. -/
theorem looseBVarsBounded_foldr_dom : ∀ (ds : List Expr) {b : Expr} {j : Nat},
    (ds.foldr .forallE b).looseBVarsBounded j = true →
    ∀ i (h : i < ds.length), ds[i].looseBVarsBounded (j + i) = true
  | [], _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: ds, _, j, h, i, hi => by
    simp only [List.foldr_cons, Expr.looseBVarsBounded, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have := looseBVarsBounded_foldr_dom ds h.2 i (by simpa using hi)
      simpa [show j + 1 + i = j + (i + 1) by omega] using this

/-- A telescope without free variables has none in its body. -/
theorem hasFvar_foldr_body : ∀ (ds : List Expr) {b : Expr},
    (ds.foldr .forallE b).hasFvar = false → b.hasFvar = false
  | [], _, h => h
  | _ :: ds, _, h => by
    simp only [List.foldr_cons, Expr.hasFvar, Bool.or_eq_false_iff] at h
    exact hasFvar_foldr_body ds h.2

/-- A telescope's free variables bound its body's. -/
theorem fvarsBelow_foldr_body : ∀ (ds : List Expr) {b : Expr} {d : Nat},
    Expr.fvarsBelow d (ds.foldr .forallE b) → Expr.fvarsBelow d b
  | [], _, _, h => h
  | _ :: ds, _, _, h => fvarsBelow_foldr_body ds h.2

/-- Instantiation runs through a telescope, binder by binder. -/
theorem instantiateLift_foldr (vs : List Expr) : ∀ (ds : List Expr) (b : Expr) (d : Nat),
    ∃ ds' : List Expr, ds'.length = ds.length ∧
      (ds.foldr .forallE b).instantiateLift vs d
        = ds'.foldr .forallE (b.instantiateLift vs (d + ds.length)) ∧
      ∀ i (h : i < ds.length) (h' : i < ds'.length), ds'[i] = ds[i].instantiateLift vs (d + i)
  | [], _, _ => ⟨[], rfl, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | x :: ds, b, d => by
    obtain ⟨ds', hl, he, hi⟩ := instantiateLift_foldr vs ds b (d + 1)
    refine ⟨x.instantiateLift vs d :: ds', by simp [hl], ?_, fun i h h' => ?_⟩
    · simp only [List.foldr_cons, Expr.instantiateLift, he, List.length_cons,
        show d + 1 + ds.length = d + (ds.length + 1) by omega]
    · cases i with
      | zero => rfl
      | succ i =>
        simp only [List.getElem_cons_succ]
        rw [hi i (by simpa using h) (by simpa using h'), show d + 1 + i = d + (i + 1) by omega]

/-- At a constant head, instantiation maps the spine's arguments. -/
theorem getAppArgs_instantiateLift (vs : List Expr) (d : Nat) : ∀ (e : Expr),
    (∃ n us, e.getAppFn = .const n us) →
    (e.instantiateLift vs d).getAppArgs = e.getAppArgs.map (·.instantiateLift vs d)
  | .app f a, h => by
    simp only [Expr.getAppFn] at h
    simp only [Expr.instantiateLift, Expr.getAppArgs, getAppArgs_instantiateLift vs d f h,
      List.map_append, List.map_cons, List.map_nil]
  | .const _ _, _ => rfl
  | .bvar _, ⟨_, _, h⟩ | .fvar _ _, ⟨_, _, h⟩ | .sort _, ⟨_, _, h⟩ | .lam _ _, ⟨_, _, h⟩
  | .forallE _ _, ⟨_, _, h⟩ | .letE _ _ _, ⟨_, _, h⟩ | .lit _, ⟨_, _, h⟩
  | .proj _ _ _, ⟨_, _, h⟩ => by simp [Expr.getAppFn] at h

/-! ## 5. The equation's syntax -/

/-- **An ι equation, taken apart**: the records it was built from and its pieces. -/
theorem iotaEq_inv {find? : Name → Option ConstantInfo} {cv : ConstantVal} {mI rP : Nat}
    {rl : RecRule} {e : Expr} (h : ConLeche.iotaEq find? cv mI rP rl = some e) :
    ∃ (cvj : ConstantVal) (cnP cnF : Nat) (iT : Name) (pre idx pd fd : List Expr)
      (rest body ctorBody concl : Expr) (u : Level),
      find? rl.ctor = some (.ctorInfo cvj cnP cnF iT) ∧
      cv.type.stripPis rP = some (pre, rest) ∧
      rest.stripPis (mI - rP + 1) = some (idx, body) ∧
      ConLeche.motiveLevel? pre (mI - rP) body = some u ∧
      (cvj.type.instantiateLevelParams cvj.levelParams
        (rl.ctorLevels cvj.levelParams)).stripPis cnP = some (pd, ctorBody) ∧
      (ctorBody.instantiateLift (rl.iotaParams rP cnP).reverse).stripPis rl.nfields
        = some (fd, concl) ∧
      (rl.iotaParams rP cnP).length = cnP ∧ rP ≤ mI ∧
      (concl.getAppArgs.drop cnP).length = mI - rP ∧
      e = (pre ++ fd).foldr .forallE
        (.app (.app (.app (.const ConLeche.eqName [u])
          ((body.liftLooseBVars rl.nfields (mI - rP + 1)).instantiateLift
            (Expr.mkAppN (.const rl.ctor (rl.ctorLevels cvj.levelParams))
              ((rl.iotaParams rP cnP).map (·.liftLooseBVars rl.nfields 0) ++
                (List.range rl.nfields).map fun j => Expr.bvar (rl.nfields - 1 - j))
              :: (concl.getAppArgs.drop cnP).reverse)))
          (Expr.mkAppN (.const cv.name (cv.levelParams.map .param))
            ((List.range rP).map (fun i => Expr.bvar (rP + rl.nfields - 1 - i)) ++
              concl.getAppArgs.drop cnP ++
              [Expr.mkAppN (.const rl.ctor (rl.ctorLevels cvj.levelParams))
                ((rl.iotaParams rP cnP).map (·.liftLooseBVars rl.nfields 0) ++
                  (List.range rl.nfields).map fun j => Expr.bvar (rl.nfields - 1 - j))])))
          (Expr.mkAppN rl.rhs ((List.range rP).map (fun i => Expr.bvar (rP + rl.nfields - 1 - i)) ++
            (List.range rl.nfields).map fun j => Expr.bvar (rl.nfields - 1 - j)))) := by
  unfold ConLeche.iotaEq at h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨ci, hc, h⟩ := h
  · cases ci with
    | ctorInfo cvj cnP cnF iT =>
      obtain ⟨pre, idx, pd, fd, rest, body, ctorBody, concl, u, hpre, hbody, hu, hcb, hfd, h1, h2,
        h3, rfl⟩ := ConLeche.iotaEqAt_inv h
      exact ⟨cvj, cnP, cnF, iT, pre, idx, pd, fd, rest, body, ctorBody, concl, u, hc, hpre, hbody,
        hu, hcb, hfd, h1, h2, h3, rfl⟩
    | _ => exact nomatch h

/-- A telescope's peel past its binders is its body's. -/
theorem stripPis_foldr_add : ∀ (ds : List Expr) (b : Expr) (k : Nat),
    (ds.foldr .forallE b).stripPis (ds.length + k) = (b.stripPis k).map fun p => (ds ++ p.1, p.2)
  | [], b, k => by simp
  | d :: ds, b, k => by
    rw [List.length_cons, show ds.length + 1 + k = (ds.length + k) + 1 by omega]
    simp only [List.foldr_cons, Expr.stripPis, stripPis_foldr_add ds b k, Option.map_map]
    rfl

theorem piResult_foldr : ∀ (ds : List Expr) (b : Expr),
    (ds.foldr .forallE b).piResult = b.piResult
  | [], _ => rfl
  | _ :: ds, b => by simp only [List.foldr_cons, Expr.piResult, piResult_foldr ds b]

theorem getD_of_lt' {α : Type _} (L : List α) {i : Nat} {d : α} (h : i < L.length) :
    L.getD i d = L[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]


/-! ## 2. Telescopes on values -/

section Tele

variable {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V}

/-- A fit read at an equal binder count. -/
theorem fitsS_len {n n' : Nat} (h : n = n') {ρ : BVarIdx → V} {e : Expr} {xs : List V}
    (hf : FitsS (evalTele M φ σ n ρ e) xs) : FitsS (evalTele M φ σ n' ρ e) xs := by
  subst h; exact hf

/-- A telescope's body past its binders. -/
theorem piBody_foldr : ∀ (ds : List Expr) (b : Expr), piBody ds.length (ds.foldr .forallE b) = b
  | [], _ => rfl
  | _ :: ds, b => by
    simp only [List.length_cons, List.foldr_cons, piBody]
    exact piBody_foldr ds b

/-- A telescope's value telescope does not read its body. -/
theorem evalTele_foldr_body : ∀ (ds : List Expr) (b b' : Expr) (ρ : BVarIdx → V),
    evalTele M φ σ ds.length ρ (ds.foldr .forallE b) =
      evalTele M φ σ ds.length ρ (ds.foldr .forallE b')
  | [], _, _, _ => rfl
  | _ :: ds, b, b', ρ => by
    simp only [List.length_cons, List.foldr_cons, evalTele]
    congr 1; funext a
    exact evalTele_foldr_body ds b b' (push a ρ)

/-- **A fit of an appended telescope splits** at the append: the leading values fit the leading
binders, the rest fit the rest under them. -/
theorem fitsS_foldr_append : ∀ (P F : List Expr) (b : Expr) (ρ : BVarIdx → V) (xs fs : List V),
    xs.length = P.length →
    (FitsS (evalTele M φ σ (P ++ F).length ρ ((P ++ F).foldr .forallE b)) (xs ++ fs) ↔
      FitsS (evalTele M φ σ P.length ρ (P.foldr .forallE (F.foldr .forallE b))) xs ∧
      FitsS (evalTele M φ σ F.length (pushList xs ρ) (F.foldr .forallE b)) fs)
  | [], F, b, ρ, [], fs, _ => by
    simp only [List.nil_append, List.length_nil, List.foldr_nil, pushList]
    exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | [], _, _, _, _ :: _, _, h => absurd h (by simp)
  | _ :: _, _, _, _, [], _, h => absurd h (by simp)
  | A :: P, F, b, ρ, x :: xs, fs, h => by
    simp only [List.cons_append, List.length_cons, List.foldr_cons, evalTele, FitsS_cons,
      pushList]
    rw [fitsS_foldr_append P F b (push x ρ) xs fs (by simpa using h)]
    exact and_assoc.symm

/-- **A fit of an instantiated telescope is a fit of its source** at the instantiation's
valuation (`ilV`). -/
theorem evalTele_instantiateLift (vs : List Expr) : ∀ (n : Nat) (e : Expr) (d : Nat)
    (ρ : BVarIdx → V), (e.stripPis n).isSome = true →
    evalTele M φ σ n ρ (e.instantiateLift vs d) = evalTele M φ σ n (ilV M φ σ vs d ρ) e
  | 0, _, _, _, _ => rfl
  | n + 1, .forallE A B, d, ρ, h => by
    simp only [Expr.stripPis, Option.isSome_map] at h
    simp only [Expr.instantiateLift, evalTele, eval_instantiateLift]
    congr 1; funext a
    rw [evalTele_instantiateLift vs n B (d + 1) (push a ρ) h, push_ilV]
  | _ + 1, .bvar _, _, _, h | _ + 1, .fvar _ _, _, _, h | _ + 1, .sort _, _, _, h
  | _ + 1, .const _ _, _, _, h | _ + 1, .app _ _, _, _, h | _ + 1, .lam _ _, _, _, h
  | _ + 1, .letE _ _ _, _, _, h | _ + 1, .lit _, _, _, h | _ + 1, .proj _ _ _, _, _, h => by
    simp [Expr.stripPis] at h

/-- A telescope's value telescope reads its valuation below its loose bound variables only. -/
theorem evalTele_congr_ρ : ∀ (n : Nat) {e : Expr} {k : Nat} {ρ ρ' : BVarIdx → V},
    (e.stripPis n).isSome = true → e.looseBVarsBounded k = true → (∀ i, i < k → ρ i = ρ' i) →
    evalTele M φ σ n ρ e = evalTele M φ σ n ρ' e
  | 0, _, _, _, _, _, _, _ => rfl
  | n + 1, .forallE A B, k, ρ, ρ', hs, hb, hag => by
    simp only [Expr.stripPis, Option.isSome_map] at hs
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    simp only [evalTele]
    rw [eval_congr_ρ hb.1 hag]
    congr 1; funext a
    exact evalTele_congr_ρ n hs hb.2 fun i hi => by
      cases i with
      | zero => rfl
      | succ i => exact hag i (by omega)
  | _ + 1, .bvar _, _, _, _, h, _, _ | _ + 1, .fvar _ _, _, _, _, h, _, _
  | _ + 1, .sort _, _, _, _, h, _, _ | _ + 1, .const _ _, _, _, _, h, _, _
  | _ + 1, .app _ _, _, _, _, h, _, _ | _ + 1, .lam _ _, _, _, _, h, _, _
  | _ + 1, .letE _ _ _, _, _, _, h, _, _ | _ + 1, .lit _, _, _, _, h, _, _
  | _ + 1, .proj _ _ _, _, _, _, h, _, _ => by simp [Expr.stripPis] at h

/-- The grading of a telescope reaches its body along every fit. -/
theorem WD_foldr_fit : ∀ (ds : List Expr) {b : Expr} {ρ : BVarIdx → V} {vs : List V},
    WellDenoted M φ σ ρ (ds.foldr .forallE b) →
    FitsS (evalTele M φ σ ds.length ρ (ds.foldr .forallE b)) vs →
    WellDenoted M φ σ (pushList vs ρ) b
  | [], _, _, [], h, _ => h
  | [], _, _, _ :: _, _, hf => nomatch hf
  | _ :: _, _, _, [], _, hf => nomatch hf
  | _ :: ds, _, ρ, x :: vs, h, hf => by
    simp only [List.foldr_cons] at h
    rw [WD_forallE] at h
    exact WD_foldr_fit ds (ρ := push x ρ) (vs := vs) (h.2.2.1 x hf.1) hf.2

/-- A variable at the reversed position of a pushed list reads its entry. -/
theorem pushList_rev (L : List V) (ρ : BVarIdx → V) {n : Nat} (hn : L.length = n) (i : Nat)
    (hi : i < n) : pushList L ρ (n - 1 - i) = L[i]'(by omega) := by
  subst hn
  rw [pushList_lt L ρ _ (by omega), getD_of_lt' _ (by simp; omega), List.getElem_reverse]
  congr 1; omega

/-- A list of variables reads as the list it names. -/
theorem map_eval_bvars {n : Nat} (g : Nat → Nat) (ρ : BVarIdx → V) (L : List V)
    (hl : L.length = n) (h : ∀ i (hi : i < n), ρ (g i) = L[i]'(by omega)) :
    ((List.range n).map fun i => Expr.bvar (g i)).map (eval M φ σ ρ) = L := by
  apply List.ext_getElem (by simp [hl])
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range, eval_bvar]
  exact h i (by simpa using h1)

/-- **A telescope over true propositions is one**: where its body is the point's truth value at
every fit. -/
theorem pt_mem_eval_foldr (ds : List Expr) {b : Expr} {ρ : BVarIdx → V}
    (h : ∀ vs, FitsS (evalTele M φ σ ds.length ρ (ds.foldr .forallE b)) vs →
      IsTy (eval M φ σ (pushList vs ρ) b) ∧ (pt : V) ∈ˢ eval M φ σ (pushList vs ρ) b) :
    (pt : V) ∈ˢ eval M φ σ ρ (ds.foldr .forallE b) := by
  have hs : ((ds.foldr .forallE b).stripPis ds.length).isSome = true := by
    rw [stripPis_foldr]; rfl
  rw [eval_piTele _ ρ hs, pt_mem_piTele_iff]
  · intro vs hvs; rw [piBody_foldr]; exact (h vs hvs).2
  · intro vs hvs; rw [piBody_foldr]; exact (h vs hvs).1

end Tele

/-! ## 3. The equations' sides -/

/-- **The two sides of every stored ι equation**, at every fit of its telescope: an equation is a
telescope over `@Eq.{u} ty lhs rhs`, and at every fit `ty` is a type of the universe `u`, `lhs` a
member of it and `rhs` equal to `lhs`.  This is what an equation holds by, whatever `Eq` denotes;
it needs no `Eq` stored. -/
theorem ruleEq_sides {env : Env} (m : EnvModelS V env) {e : Expr}
    (he : e ∈ ConLeche.ruleEqs env) :
    ∃ (ds : List Expr) (u : Level) (ty lhs rhs : Expr),
      e = ds.foldr .forallE (ConLeche.eqApp u ty lhs rhs) ∧
      ∀ (φ : Name → Nat) (vs : List V),
        FitsS (evalTele m.M φ σ₀ ds.length ρ₀ e) vs →
        eval m.M φ σ₀ (pushList vs ρ₀) ty ∈ˢ (univ (Level.eval φ u) : V) ∧
        eval m.M φ σ₀ (pushList vs ρ₀) lhs ∈ˢ eval m.M φ σ₀ (pushList vs ρ₀) ty ∧
        eval m.M φ σ₀ (pushList vs ρ₀) rhs = eval m.M φ σ₀ (pushList vs ρ₀) lhs := by
  -- the recursor and the rule the equation was built from
  simp only [ConLeche.ruleEqs, List.mem_flatMap] at he
  obtain ⟨c, hcmem, he⟩ := he
  split at he
  rotate_left
  · exact absurd he List.not_mem_nil
  rename_i cv mI rP isK rules hf
  obtain ⟨rl, hrl, hiota⟩ := List.mem_filterMap.mp he
  obtain ⟨cvj, cnP, cnF, iT, pre, idx, pd, fd, rest, body, ctorBody, concl, u, hc, hpre, hbody,
    hu, hcb, hfd, hplen, hrPmI, hidx, rfl⟩ := iotaEq_inv hiota
  clear he
  have hnm : cv.name = c.name := by
    have := ConLeche.Env.find?_name hf
    simpa [ConLeche.ConstantInfo.name, ConstantInfo.toConstantVal] using this
  have hfR : env.find? cv.name = some (.recInfo cv mI rP isK rules) := by rw [hnm]; exact hf
  -- the records' syntax
  obtain ⟨hpreEq, hprel⟩ := stripPis_eq_foldr rP hpre
  obtain ⟨hrestEq, hidxl⟩ := stripPis_eq_foldr _ hbody
  obtain ⟨hcbEq, hpdl⟩ := stripPis_eq_foldr cnP hcb
  obtain ⟨hfdEq, hfdl⟩ := stripPis_eq_foldr _ hfd
  have hwfR := m.wf.consts _ (ConLeche.Env.find?_mem hfR)
  have hwfC := m.wf.consts _ (ConLeche.Env.find?_mem hc)
  have hlbR : cv.type.looseBVarsBounded 0 = true := hwfR.2.2.2.1
  have hlbC0 : cvj.type.looseBVarsBounded 0 = true := hwfC.2.2.2.1
  obtain ⟨-, -, -, hlbRhs, -⟩ := hwfR.2.2.2.2.2 cv mI rP isK rules rfl rl hrl
  generalize hps : rl.iotaParams rP cnP = ps at *
  generalize hind : List.drop cnP concl.getAppArgs = ind at *
  -- the recursor at its own levels, the constructor at the rule's
  generalize hus_def : cv.levelParams.map Level.param = us
  have hus : us.length = cv.levelParams.length := by rw [← hus_def]; simp
  have hself : ∀ e : Expr, e.instantiateLevelParams cv.levelParams us = e := fun e => by
    rw [← hus_def]; exact Expr.instantiateLevelParams_self _ e
  have hTV := hself cv.type
  have hrhs := hself rl.rhs
  generalize husj : rl.ctorLevels cvj.levelParams = usj at hcb hcbEq ⊢
  generalize hTVj : cvj.type.instantiateLevelParams cvj.levelParams usj = TVj at hcb hcbEq
  have hlbC : TVj.looseBVarsBounded 0 = true := by
    rw [← hTVj, Expr.looseBVarsBounded_instantiateLevelParams]; exact hlbC0
  refine ⟨pre ++ fd, u, _, _, _, rfl, fun φ vs hvf => ?_⟩
  -- the laws at `φ`
  obtain ⟨-, hmain, hextra, hlev, hfitL⟩ := m.laws.rec_rules φ c.name cv mI rP isK rules hf rl hrl
  have hlenj : usj.length = cvj.levelParams.length := by
    rw [← husj, ctorLevels_length]; exact hlev cvj cnP cnF iT hc
  have hsub : Level.substFn φ cvj.levelParams usj =
      Level.substFn φ cvj.levelParams (cmpLevels rl cnP cv cvj rP us) := by
    rw [← husj, ← hus_def]; exact substFn_ctorLevels φ rl cnP cv.levelParams cvj.levelParams rP
  -- the constructor's arity: its fields' telescope
  have harity := ((hextra us hus).2 cvj cnP cnF iT hc).1
  have harity' := Expr.stripPis_instantiateLevelParams_isSome cvj.levelParams usj _ harity
  rw [hTVj, hcbEq, ← hpdl, stripPis_foldr_add, Option.isSome_map] at harity'
  obtain ⟨⟨fdS, conclS⟩, hS⟩ := Option.isSome_iff_exists.mp harity'
  obtain ⟨hcbS, hfdSl⟩ := stripPis_eq_foldr _ hS
  have hTVjF : TVj = (pd ++ fdS).foldr .forallE conclS := by
    rw [hcbEq, hcbS, List.foldr_append]
  have hcbB : ctorBody.looseBVarsBounded cnP = true := by
    have := looseBVarsBounded_foldr_body pd (hcbEq ▸ hlbC); simpa [hpdl] using this
  -- the values: the prefix, the fields
  have hvl := FitsS.length_eq hvf
  obtain ⟨xs, fs, rfl, hxl, hfl⟩ : ∃ xs fs : List V, vs = xs ++ fs ∧ xs.length = rP ∧
      fs.length = rl.nfields :=
    ⟨vs.take rP, vs.drop rP, (List.take_append_drop _ _).symm,
      by simp [List.length_take]; simp at hvl; omega,
      by simp [List.length_drop]; simp at hvl; omega⟩
  obtain ⟨hxfit0, hffit0⟩ := (fitsS_foldr_append pre fd _ ρ₀ xs fs (by omega)).mp hvf
  have hxfit : FitsS (teleS m.M φ rP cv.type) xs := by
    have h := hxfit0
    rw [evalTele_foldr_body pre _ rest, ← hpreEq] at h
    exact fitsS_len hprel h
  obtain ⟨ρx, hρx⟩ : ∃ ρx : BVarIdx → V, ρx = pushList xs ρ₀ := ⟨_, rfl⟩
  obtain ⟨ρ', hρ'd⟩ : ∃ ρ' : BVarIdx → V, ρ' = pushList (xs ++ fs) ρ₀ := ⟨_, rfl⟩
  have hρ' : ρ' = pushList fs ρx := by rw [hρ'd, hρx]; exact pushList_append xs fs ρ₀
  rw [← hρ'd]
  rw [← hρx] at hffit0
  -- the constructor's parameters, read under the prefix
  let Ps : List V := ps.map (eval m.M φ σ₀ ρx)
  have hPl : Ps.length = cnP := by simp [Ps, hplen]
  have hilV : ∀ j, j < cnP → ilV m.M φ σ₀ ps.reverse 0 ρx j = pushList Ps ρ₀ j := by
    intro j hj
    rw [pushList_lt _ _ _ (by omega)]
    simp only [ilV, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, List.length_reverse, hplen, hj,
      ↓reduceDIte, Nat.add_zero, Ps]
    rw [getD_of_lt' _ (by simp [hplen]; omega)]
    simp
  -- the fields fit the constructor's telescope past the parameters' values
  have hskip : FitsS (evalTele m.M φ σ₀ rl.nfields (pushList Ps ρ₀) ctorBody) fs := by
    have h := hffit0
    rw [evalTele_foldr_body fd _ concl, ← hfdEq] at h
    have h2 := fitsS_len hfdl h
    rw [evalTele_instantiateLift _ _ _ _ _ (by rw [hcbS, ← hfdSl, stripPis_foldr]; rfl)] at h2
    rwa [evalTele_congr_ρ _ (by rw [hcbS, ← hfdSl, stripPis_foldr]; rfl) hcbB hilV] at h2
  -- the parameters are the rule's
  have hRPR : RuleParamsReadS m.M φ cv cnP us rl xs Ps := by
    refine ⟨hPl, fun i hi => ?_⟩
    split
    · rename_i lvls pins hfire
      have hpp : ps = pins := by rw [← hps]; simp [RecRule.iotaParams, hfire]
      subst hpp
      simp only [pinVal, hself, Ps]
      rw [getD_of_lt' _ (by simp; omega), getD_of_lt' _ (by omega), List.getElem_map]
      simp only [hρx]
    all_goals
      rename_i hfire
      have hpsE : ps = (List.range (min cnP rP)).map fun i => Expr.bvar (rP - 1 - i) := by
        rw [← hps]; unfold RecRule.iotaParams; split
        · rename_i h; rw [h] at hfire; exact absurd hfire (by simp)
        all_goals rfl
      have hcr : cnP ≤ rP := by
        have := hplen; rw [hpsE, List.length_map, List.length_range] at this; omega
      subst hpsE
      rw [getD_of_lt' _ (by simp [Ps]; omega), getD_of_lt' _ (by omega)]
      simp only [Ps, List.getElem_map, List.getElem_range, eval_bvar, hρx]
      exact pushList_rev xs ρ₀ hxl i (by omega)
  -- the rule's typing: the parameters fit, and then the whole telescope
  have hF := hfitL us hus cvj cnP cnF iT hc usj hlenj hsub xs Ps hxl (by rw [hTV]; exact hxfit)
    hRPR
  rw [hTVj] at hF
  obtain ⟨hF1, hF2⟩ := hF
  have hPfit := hF1 fs hfl (by
    show FitsS (evalTele m.M φ σ₀ fs.length (pushList Ps ρ₀) (piBody Ps.length TVj)) fs
    rw [hcbEq, hPl, ← hpdl, piBody_foldr]
    exact fitsS_len hfl.symm hskip)
  have hPFfit : FitsS (teleS m.M φ (Ps ++ fs).length TVj) (Ps ++ fs) := by
    have h := (fitsS_foldr_append pd fdS conclS ρ₀ Ps fs (by omega)).mpr ⟨by
      have h1 := fitsS_len (hPl.trans hpdl.symm) hPfit
      rw [hcbEq, hcbS] at h1; exact h1, by
      rw [← hcbS]; exact fitsS_len hfdSl.symm hskip⟩
    rw [← hTVjF] at h
    exact fitsS_len (by simp only [List.length_append]; omega) h
  -- the fields' conclusion, instantiated
  have hcE : concl = conclS.instantiateLift ps.reverse rl.nfields := by
    obtain ⟨fd', hfd'l, hiL, -⟩ := instantiateLift_foldr ps.reverse fdS conclS 0
    have h1 := stripPis_foldr fd' (conclS.instantiateLift ps.reverse (0 + fdS.length))
    rw [← hiL, hfd'l, hfdSl, ← hcbS, hfd] at h1
    simp only [Option.some.injEq, Prod.mk.injEq, Nat.zero_add] at h1
    rw [h1.2]
  have hlbS : conclS.looseBVarsBounded (cnP + rl.nfields) = true := by
    have := looseBVarsBounded_foldr_body _ (hTVjF ▸ hlbC)
    simpa [hpdl, hfdSl] using this
  -- the indices' values
  let Is : List V := ind.map (eval m.M φ σ₀ ρ')
  have hIl : Is.length = mI - rP := by simp [Is, hidx]
  have hpin : IotaIndexPinS m.M φ TVj (Ps ++ fs).length (Ps ++ fs) cnP mI rP (xs ++ Is) := by
    have hpb : piBody (Ps ++ fs).length TVj = conclS := by
      rw [hTVjF, show (Ps ++ fs).length = (pd ++ fdS).length by simp [hPl, hfl, hpdl, hfdSl],
        piBody_foldr]
    by_cases h0 : mI - rP = 0
    · exact ⟨conclS, [], by rw [hpb]; rfl, Or.inl (by omega), fun i hi => absurd hi (by omega)⟩
    -- the conclusion's head is a constant
    have hhead : ∃ n us, conclS.getAppFn = .const n us := by
      obtain ⟨us', hus'⟩ := m.wf.ctors _ (ConLeche.Env.find?_mem hc) cvj cnP cnF iT rfl
      have h1 : (TVj.piResult).getAppFn
          = (cvj.type.piResult.getAppFn).instantiateLevelParams cvj.levelParams usj := by
        rw [← hTVj, Expr.piResult_instantiateLevelParams, Expr.getAppFn_instantiateLevelParams]
      rw [hus', hTVjF, piResult_foldr] at h1
      simp only [Expr.instantiateLevelParams] at h1
      have hpr : conclS.piResult = conclS := by
        cases hcs : conclS with
        | forallE t b =>
          exfalso
          rw [hcs] at hcE
          rw [hcE] at hind
          simp [Expr.instantiateLift, Expr.getAppArgs] at hind
          subst hind; simp at hidx; omega
        | _ => rfl
      rw [hpr] at h1
      exact ⟨iT, _, h1⟩
    have hindE : ind = (conclS.getAppArgs.map (·.instantiateLift ps.reverse rl.nfields)).drop cnP := by
      rw [← hind, hcE, getAppArgs_instantiateLift _ _ _ hhead]
    have hcl0 : conclS.getAppArgs.length = cnP + (mI - rP) := by
      have := hidx; rw [hindE, List.length_drop, List.length_map] at this; omega
    refine ⟨_, _, by rw [hpb, Expr.mkAppN_getApp], Or.inr hcl0, fun i hi => ?_⟩
    have hj : cnP + i < conclS.getAppArgs.length := by omega
    rw [getD_of_lt' _ hj, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
      hxl, Nat.add_sub_cancel_left]
    simp only [Is, hindE, List.getElem?_map, List.getElem?_drop,
      List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]
    rw [eval_instantiateLift]
    refine eval_congr_ρ (looseBVarsBounded_getAppArgs hlbS _ (List.getElem_mem hj)) ?_
    intro j hjk
    rw [pushList_append, hρ']
    by_cases hjn : j < rl.nfields
    · simp only [ilV, hjn, ↓reduceIte]
      rw [pushList_lt _ _ _ (by omega), pushList_lt _ _ _ (by omega)]
    · have hsh : (fun i => pushList fs ρx (i + rl.nfields)) = ρx := by
        funext i; rw [pushList_ge _ _ _ (by omega), hfl, Nat.add_sub_cancel]
      simp only [ilV, hjn, ↓reduceIte, List.length_reverse, hplen,
        show j - rl.nfields < cnP by omega, ↓reduceDIte, hsh]
      rw [pushList_ge _ _ _ (by omega), hfl, pushList_lt _ _ _ (by omega)]
      rw [getD_of_lt' _ (by simp [hPl]; omega)]
      simp [Ps]
  -- the whole telescope fits, the motive's body in its universe
  obtain ⟨hfitRec, huniv⟩ := hF2 fs Is hfl hIl hPFfit hpin
  rw [hTV] at hfitRec huniv
  have hTu := huniv pre idx rest body u hpre hbody hu
  -- the major
  have hfsB : ((List.range rl.nfields).map fun j => Expr.bvar (rl.nfields - 1 - j)).map
      (eval m.M φ σ₀ ρ') = fs := by
    refine map_eval_bvars _ _ fs hfl fun i hi => ?_
    rw [hρ']; exact pushList_rev fs ρx hfl i hi
  have hxsB : ((List.range rP).map fun i => Expr.bvar (rP + rl.nfields - 1 - i)).map
      (eval m.M φ σ₀ ρ') = xs := by
    refine map_eval_bvars _ _ xs hxl fun i hi => ?_
    rw [hρ', pushList_ge _ _ _ (by omega), hfl,
      show rP + rl.nfields - 1 - i - rl.nfields = rP - 1 - i by omega, hρx]
    exact pushList_rev xs ρ₀ hxl i hi
  have hlift : (fun i => ρ' (i + rl.nfields)) = ρx := by
    funext i; rw [hρ', pushList_ge _ _ _ (by omega), hfl, Nat.add_sub_cancel]
  have hMaj : eval m.M φ σ₀ ρ' (Expr.mkAppN (.const rl.ctor usj)
      (ps.map (·.liftLooseBVars rl.nfields 0) ++
        (List.range rl.nfields).map fun j => Expr.bvar (rl.nfields - 1 - j))) = ctorApp m.M φ rl usj (Ps ++ fs) := by
    rw [eval_mkAppN_appList, List.map_append, hfsB, List.map_map]
    simp only [Function.comp_def, eval_liftLooseBVars, liftV_zero, hlift, eval_const]
    rfl
  -- the recursor's value along the fit lands in the motive's body
  have hsR : (cv.type.stripPis (mI + 1)).isSome = true := by
    rw [hpreEq, hrestEq, ← List.foldr_append,
      show mI + 1 = (pre ++ idx).length by simp [hprel, hidxl]; omega, stripPis_foldr]; rfl
  have hpbR : piBody (mI + 1) cv.type = body := by
    rw [hpreEq, hrestEq, ← List.foldr_append,
      show mI + 1 = (pre ++ idx).length by simp [hprel, hidxl]; omega, piBody_foldr]
  obtain ⟨-, hmemR⟩ := m.const_at hfR hus φ σ₀ ρ₀
  simp only [ConstantInfo.toConstantVal] at hmemR
  rw [hTV, eval_piTele _ ρ₀ hsR] at hmemR
  have hLmem := appList_mem _ hmemR hfitRec
  rw [hpbR] at hLmem
  -- the fired equation
  have hspine : SpineOk (m.M rl.ctor (lv φ usj)) (Ps ++ fs) := by
    obtain ⟨hwdC, hmemC⟩ := m.const_at hc hlenj φ σ₀ ρ₀
    have hsC : (TVj.stripPis (Ps ++ fs).length).isSome = true := by
      rw [hTVjF, show (Ps ++ fs).length = (pd ++ fdS).length by simp [hPl, hfl, hpdl, hfdSl],
        stripPis_foldr]; rfl
    simp only [ConstantInfo.toConstantVal, hTVj] at hwdC hmemC
    rw [eval_piTele _ ρ₀ hsC] at hmemC
    exact spineOk_of_mem _ hmemC (teleTy_of_WD _ hsC hwdC.1) hPFfit
  have hlaw := (hmain us hus).2.2 cvj cnP cnF iT hc usj (xs ++ Is) (Ps ++ fs)
    (by simp [hxl, hIl]; omega) (by simp [hPl, hfl]) hlenj hsub hspine
    (fun _ => by rw [← hTVj] at hpin; exact hpin) (by rw [hTV]; exact hfitRec)
    (by rw [← hTVj] at hPFfit; exact hPFfit) (by
      -- the parameters are the prefix's (plain) or the pins under it (nested), exactly
      have hgx : ∀ i, i < xs.length → (xs ++ Is).getD i empty = xs.getD i empty := fun i hi => by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
      have hgP : ∀ i, i < Ps.length → (Ps ++ fs).getD i empty = Ps.getD i empty := fun i hi => by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
      refine ⟨fun hp _ i hi _ _ _ => ?_, fun lvls pins hn _ i hi _ _ => ?_⟩
      · have hcr : cnP ≤ rP := by
          have := hplen
          rw [← hps] at this
          simp only [RecRule.iotaParams, hp, List.length_map, List.length_range] at this
          omega
        have h := hRPR.2 i hi
        rw [hp] at h
        rw [hgP i (by omega), h, hgx i (by omega)]
      · have h := hRPR.2 i hi
        rw [hn] at h
        rw [hgP i (by omega), h, List.take_left' hxl])
  obtain ⟨hEq, -⟩ := hlaw
  rw [hrhs, List.take_left' hxl, List.drop_left' hPl, ← hnm] at hEq
  -- the motive's body, read at the equation's valuation
  have hbB : body.looseBVarsBounded (mI + 1) = true := by
    have h := hlbR
    rw [hpreEq, hrestEq, ← List.foldr_append] at h
    have := looseBVarsBounded_foldr_body (pre ++ idx) h
    rwa [List.length_append, hprel, hidxl, Nat.zero_add,
      show rP + (mI - rP + 1) = mI + 1 by omega] at this
  have hT : ∀ majE : Expr, eval m.M φ σ₀ ρ' majE = ctorApp m.M φ rl usj (Ps ++ fs) →
      eval m.M φ σ₀ ρ' ((body.liftLooseBVars rl.nfields (mI - rP + 1)).instantiateLift
        (majE :: ind.reverse)) =
      eval m.M φ σ₀ (pushList (xs ++ Is ++ [ctorApp m.M φ rl usj (Ps ++ fs)]) ρ₀) body := by
    intro majE hmE
    have hil := hidx
    rw [eval_instantiateLift, eval_liftLooseBVars]
    refine eval_congr_ρ hbB fun (j : Nat) hj => ?_
    rw [pushList_append, pushList_append, ← hρx]
    rcases j with _ | j
    · simp [liftV, ilV, pushList, push, hmE]
    · by_cases hj1 : j < mI - rP
      · simp [liftV, ilV, pushList, push, hj1]
        split
        · rw [pushList_lt _ _ _ (by simp [Is]; omega), getD_of_lt' _ (by simp [Is]; omega)]
          simp [Is, List.getElem_reverse]
        · omega
      · simp [liftV, ilV, pushList, push, hj1]
        have hn : ¬ (j + 1 + rl.nfields < ind.length + 1) := by omega
        simp only [hn, ↓reduceDIte]
        have hIs : Is.length = ind.length := by simp [Is]
        have key : ∀ (j a b : Nat), b ≤ j → j + 1 + a - (b + 1) - a = j - b := by
          intro j a b h; omega
        rw [hρ', pushList_ge fs ρx (j + 1 + rl.nfields - (ind.length + 1)) (by omega),
          pushList_ge Is ρx j (by omega), hfl, hIs, key j _ _ (by omega)]
  simp only [bodyS, hpbR] at hTu
  -- the three sides
  refine ⟨?_, ?_, ?_⟩
  · rw [hT _ hMaj]; exact hTu
  · rw [hT _ hMaj, eval_mkAppN_appList, List.map_append, List.map_append, hxsB, List.map_singleton,
      hMaj]
    exact hLmem
  · rw [eval_mkAppN_appList, List.map_append, hxsB, hfsB, eval_closed hlbRhs ρ' ρ₀,
      eval_mkAppN_appList, List.map_append, List.map_append, hxsB, List.map_singleton, hMaj]
    exact hEq.symm

end ConLeche.Model
