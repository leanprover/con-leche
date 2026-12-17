module

public import ConLeche.Model.Inductives.ClassField
import ConLeche.Model.BasisRename
import ConLeche.Model.Env.CanonCrest
import ConLeche.Semantics.BasisTypesEq
import ConLeche.Semantics.EvalGen
import ConLeche.Verify.InstLevels
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.Subst
import ConLeche.Verify.Shift
import ConLeche.Model.Capstone
import ConLeche.Model.Rules.Motive
import ConLeche.Verify.Inductives.NestCallSyn
import ConLeche.Verify.Extend.Inversions

public section

/-!
# The recursor prefix's binder types, checked

The rules tier's soundness applies to a model of the formers' and constructors' environment
once it has the environment-level inputs; `Stored.headInputs` provides them for every model
whose values are the block's heads, and `claimsOf` extracts the harvested claims.  `Opened`
records that an expression, met while walking a checked type's telescope, is (up to binder
annotations) a term the checker typed at that depth, with its free variables tracked;
`prefixCheck` gives it for every binder of the recursor prefix, from the generated recursor
type.  The first section reads a class's constructor type in its class model
(`ClassModel.declared`).  `RuleParams`, `Child` and `FiringLaws` consume these.
-/

namespace ConLeche.Model.IndSig
open Sem SetModel SetTheory Tower

universe w

section

variable {V : Type w} [SetTheory V] {env env₂ : Env} {block : List ConstantInfo}
  {raw : BlockShape} {I : IndSig env block raw env₂} {N M : Name → List Nat → V}
  {C : TargetMajor} {ψ : Name → Nat} {σ : Nat → V} {ps fs : List V} {ls : List Nat}

/-- The substitution of `us` for the distinct parameters `ks`, read at `ks`, is `us`'s
values. -/
theorem paramMap {ks : List Name} {us : List Level} (φ : Name → Nat) (nd : ks.Nodup)
    (hl : us.length = ks.length) : ks.map (Level.substFn φ ks us) = lv φ us := by
  have read := assign_map_param nd (vals := lv φ us) ((List.length_map _).trans hl)
  rw [List.map_map] at read
  exact Eq.trans (List.map_congr_left fun p hp => (assign_map_eval φ ks us hl p hp).symm) read

/-- A branch's field telescope `tyD` is the constructor's type instantiated at the class's
parameters. -/
theorem declaredBranch (c : Fin I.gen.Ms.length) (j : Fin (I.branches c).length) :
    let x := (I.branches c).get j
    instPisWith (I.row c).ds (targetCtorAt (I.row c) x.cv) = some x.tyD := by
  have check := branchCheck (I.branchRun c) (I.branchAt c j) (List.getElem?_eq_getElem j.isLt)
  have ⟨run⟩ := classCtorOf_run check
  have h := run.hD
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem c.isLt] at h
  exact h

variable (A : ClassModel env₂ N C)

/-- The level assignment of the class model's level parameters: the major's levels `C.lvls`
read at `φ`. -/
@[expose] def ClassModel.assign (φ : Name → Nat) := Level.substFn φ A.D.lps C.lvls

/-- `ClassModel.assign` sends the datum's level parameters to the major's level values. -/
theorem ClassModel.mapped (φ : Name → Nat) : A.D.lps.map (A.assign φ) = lv φ C.lvls := by
  have ⟨cv, _, h, nd⟩ := A.own.lvlNodup _ A.t.isLt
  have ⟨_, _, e, levels, _⟩ := A.ok.2.2.1 _ A.t.isLt
  rw [h, Option.some.injEq, ConstantInfo.indInfo.injEq] at e
  rw [← e.1] at levels
  rw [levels] at nd
  exact paramMap _ nd A.levels

/-- **A branch read in its class model**: at the major's parameters, the branch's field
telescope admits the same values as the datum's field telescope, and at fitting fields its
indices and its constructor application are the datum's result indices and encoding. -/
theorem ClassModel.declared {j : Nat} {x : ClassCtor}
    (hit : C.ctors[j]? = some (x.cv, x.nF))
    (op : instPisWith C.ds (targetCtorAt C x.cv) = some x.tyD)
    (closed : ∀ e ∈ C.ds, e.looseBVarsBounded 0 = true)
    (hp : FitsS (A.D.params (A.assign ψ)) (C.ds.map (eval N ψ σ ρ₀))) :
    let φ := A.assign ψ
    let ps := C.ds.map (eval N ψ σ ρ₀)
    let hs := A.D.holes φ ps (A.D.carrier φ ps)
    let T := A.D.fields φ A.t j ps hs
    j < A.D.nctors A.t ∧
      (FitsS (evalTele N ψ σ x.nF ρ₀ x.tyD) fs ↔ FitsS T fs) ∧
      (FitsS T fs →
        ((piBody x.nF x.tyD).getAppArgs.drop C.nPc).map (eval N ψ σ (pushList fs ρ₀)) =
          A.D.resIdx φ A.t j ps hs fs ∧
        appList (N x.cv.name (lv ψ C.lvls)) (ps ++ fs) = A.D.inj φ A.t j fs) := by
  have ⟨hj, name, np, nf, levels, strip, t, found⟩ :=
    A.entries.2 j (List.getElem?_eq_some_iff.mp hit).1 _ _ hit
  have args := A.args
  rw [← name, ← np, ← nf] at found
  rw [← np, ← nf] at strip
  rw [← np] at args
  have decl : targetCtorAt C x.cv = x.cv.type.instantiateLevelParams A.D.lps C.lvls := by
    unfold targetCtorAt
    cases hm : C.member with
    | none => rw [levels]
    | some => rw [A.plain (by rw [hm]; rfl), Expr.instantiateLevelParams_self]
  rw [decl] at op
  have strip' := Expr.stripPis_instantiateLevelParams_isSome A.D.lps C.lvls _ strip
  rw [← args] at strip'
  have ⟨_, _, _, _, hf, _, _, conclusion, _⟩ := A.own.ctorConcl _ A.t.isLt j hj
  rw [found, Option.some.injEq, ConstantInfo.ctorInfo.injEq] at hf
  rw [← hf.1, ← hf.2.1, ← hf.2.2.1] at conclusion
  have head := stripBody conclusion
  have ⟨_, _, f, free, _⟩ := A.ok.2.2.2.1.2 _ A.t.isLt j hj
  rw [found, Option.some.injEq, ConstantInfo.ctorInfo.injEq] at f
  rw [← f.1] at free
  have irr : ∀ l, l < 0 → σ l = (σ₀ : Nat → V) l := fun _ h => absurd h (Nat.not_lt_zero _)
  have tel := (evalTele_instPisWith (M := N) (φ := ψ) σ C.ds ρ₀ _ op closed strip').1
  rw [args, piBody_instLevels, evalTele_instLevels, evalTele_congr_σ irr _ _ (closedBody free _)] at tel
  refine ⟨hj, ?_, ?_⟩
  · rw [← nf, tel]
    exact (A.domain hp hj found).fitsS_iff
  intro fit
  refine ⟨?_, ?_⟩
  · have fn : ∃ us, (piBody (C.ds.length + A.D.nF A.t j)
        (x.cv.type.instantiateLevelParams A.D.lps C.lvls)).getAppFn = .const (A.D.member A.t) us := by
      rw [args, piBody_instLevels, Expr.getAppFn_instantiateLevelParams, head, Expr.getAppFn_mkAppN]
      exact ⟨_, rfl⟩
    have ⟨_, fn⟩ := fn
    have eq := argsAt (N := N) (ψ := ψ) (σ := σ) op strip' closed fn fs fit.length_eq ρ₀
    rw [args, piBody_instLevels, Expr.getAppArgs_instantiateLevelParams, List.map_map] at eq
    have hs := A.ok.2.2.2.2.2.2 _ A.t.isLt _ hj _ _ found _ _ _ hp fit
    rw [splitBody strip, List.map_drop] at hs
    rw [← nf, ← np, List.map_drop, eq, ← hs]
    refine congrArg (List.drop _) (List.map_congr_left fun v hv => ?_)
    rw [Function.comp_apply, eval_instLevels]
    exact eval_congr_σ irr _ (Expr.fvarsBelow_getAppArgs _ (closedBody free _) _ hv)
  · rw [← name, ← A.mapped]
    exact A.inject hp hj fit

end

section

variable {V : Type w} [SetTheory V] {E : Env} {M : Name → List Nat → V}
  {φ : Name → Nat} {σ : Nat → V} {ρ : BVarIdx → V} {p d : Nat}

/-- Expressions equal up to binder annotations (`Expr.ErasedEq`) have the same value. -/
theorem annotation {a b : Expr} (h : Expr.ErasedEq a b) : eval M φ σ ρ a = eval M φ σ ρ b := by
  induction a generalizing b ρ with
  | app _ _ f x =>
    cases b <;> simp only [Expr.ErasedEq] at h
    rw [eval_app, eval_app, f h.1, x h.2]
  | lam _ _ dom body | forallE _ _ dom body =>
    cases b <;> simp only [Expr.ErasedEq] at h
    simp only [eval_lam, eval_forallE, dom h.1, body h.2]
  | letE _ _ _ _ v body =>
    cases b <;> simp only [Expr.ErasedEq] at h
    rw [eval_letE, eval_letE, v h.2.1, body h.2.2]
  | proj _ _ _ sub =>
    cases b <;> simp only [Expr.ErasedEq] at h
    rw [eval_proj, eval_proj, h.2.1, sub h.2.2]
  | fvar =>
    cases b <;> simp only [Expr.ErasedEq] at h
    rw [eval_fvar, eval_fvar, h]
  | const =>
    cases b <;> simp only [Expr.ErasedEq] at h
    rw [h.1, h.2]
  | _ => cases b <;> simp only [Expr.ErasedEq] at h <;> rw [h]

/-- Expressions equal up to binder annotations have the same telescope and equal bodies up to
annotations. -/
theorem teleErased {a b : Expr} (h : Expr.ErasedEq a b) (n : Nat) (ρ : BVarIdx → V) :
    evalTele M φ σ n ρ a = evalTele M φ σ n ρ b ∧ Expr.ErasedEq (piBody n a) (piBody n b) := by
  induction n generalizing a b ρ with
  | zero => exact ⟨rfl, h⟩
  | succ n ih =>
    cases a <;> cases b <;> simp only [Expr.ErasedEq] at h <;> try exact ⟨rfl, h⟩
    simp only [evalTele, piBody, TeleS.cons.injEq]
    exact ⟨⟨annotation h.1, funext fun x => (ih h.2 (push x ρ)).1⟩, (ih h.2 ρ).2⟩

/-- Scoping at depth `p` carries back along `Expr.ErasedEq`, which keeps free variables. -/
theorem scopeBack {a b : Expr} (h : Expr.ErasedEq a b)
    (ha : Expr.WScoped d a) (hb : Expr.WScoped p b) : Expr.WScoped p a := by
  induction a generalizing b with
  | fvar =>
    cases b <;> simp only [Expr.ErasedEq] at h
    simp only [Expr.WScoped] at ha hb ⊢
    exact ⟨h.symm ▸ hb.1, ha.2⟩
  | _ => cases b <;> simp_all [Expr.ErasedEq, Expr.WScoped] <;> grind

/-- Abstracting a free variable and instantiating it again gives the expression back, up to
the variable's annotation. -/
theorem reopen (a e : Expr) (k : Nat) (h : e.looseBVarsBounded k = true) :
    Expr.ErasedEq ((e.abstract1 d k).instantiate1 (.fvar d a) k) e := by
  induction e generalizing k with
  | bvar =>
    simp only [Expr.looseBVarsBounded, decide_eq_true_eq] at h
    simp [Expr.abstract1, Nat.ne_of_lt h, Nat.not_lt_of_ge (Nat.le_of_lt h),
      Expr.ErasedEq]
  | fvar i ty =>
    by_cases hi : i = d <;> simp [hi, Expr.abstract1, Expr.ErasedEq]
  | _ => simp_all [Expr.looseBVarsBounded, Expr.abstract1, Expr.instantiate1, Expr.ErasedEq]

/-- **A checked position in an opened telescope**: `e` equals, up to binder annotations, an
expression `a` the checker typed at depth `d` (a type when `sorted`), each of whose free
variables satisfies `Γ` and, below depth `p`, has a value in its type under `σ`. -/
inductive Opened (E : Env) (M : Name → List Nat → V) (φ : Name → Nat) (σ : Nat → V)
    (p d : Nat) (e : Expr) (Γ : Nat → Expr → Prop) (sorted : Bool) : Prop where
  | intro {a t : Expr} : Expr.ErasedEq a e → Frame d a →
    inferTypeCore .verified false E d a = .ok t →
    (sorted = true → ∃ u, whnf .verified false E d t = .ok (.sort u)) →
    (∀ l ∈ a.fvarLeaves, Γ l.1 l.2 ∧
      (l.1 < p → σ l.1 ∈ˢ eval M φ σ ρ₀ l.2 ∧ WellDenotedTy M φ σ ρ₀ l.2)) →
    Opened E M φ σ p d e Γ sorted

/-- Passing a Π-binder: its domain is `Opened`, and so is the body at depth `d + 1` once the new
variable is tracked and, below `p`, has a value in the domain. -/
theorem Opened.binder {b e : Expr} {Γ : Nat → Expr → Prop}
    (h : Opened E M φ σ p d (.forallE b (e.abstract1 d)) Γ true)
    (claims : HarvestClaims E M φ) (bound : e.looseBVarsBounded 0 = true) :
    Opened E M φ σ p d b Γ true ∧
      ((∀ A, Expr.ErasedEq A b → Γ d A) → (d < p → σ d ∈ˢ eval M φ σ ρ₀ b) →
        Opened E M φ σ p (d + 1) e Γ true) := by
  cases h with
  | @intro a t eq fr inf _ ok =>
    cases a <;> simp only [Expr.ErasedEq] at eq
    rename_i A B
    have ⟨_, _, _, _, fa, wa, fb, wb, _⟩ := inferTypeCore_forall_inv inf
    have ⟨dom, ws, bd, leaves, sa, sb⟩ := Rules.Frame.binder (Or.inr rfl) fr
    have body := Expr.ErasedEq.trans (Expr.ErasedEq.instantiate1 eq.2
      (v := .fvar d A) (v' := .fvar d b) rfl) (reopen b e 0 bound)
    refine ⟨.intro eq.1 dom fa (fun _ => ⟨_, wa⟩) (fun l hl => ok l (sa l hl)),
      fun track val => .intro body (Rules.Frame.open dom ws bd leaves) fb
        (fun _ => ⟨_, ensureSortCore_inv wb⟩) ?_⟩
    intro l hl
    rcases Expr.fvarLeaves_instantiate1 B 0 hl with old | var
    · exact ok _ (sb _ old)
    simp only [Expr.fvarLeaves, List.mem_cons] at var
    rcases var with rfl | old
    · refine ⟨track _ eq.1, fun lt => ?_⟩
      have wd := (claims.infer inf fr σ (fun l hl => (ok l hl).2
        (Nat.lt_trans (Expr.fvarLeaves_lt_of_wscoped fr.1 _ hl) lt))).1
      rw [WD_forallE] at wd
      refine ⟨?_, wd.1, wd.2.1⟩
      rw [annotation (M := M) (φ := φ) (σ := σ) (ρ := ρ₀) eq.1]
      exact val lt
    exact ok _ (sa _ old)

end

section

variable {V : Type w} [SetTheory V] {E : Env} {M : Name → List Nat → V}
  {φ : Name → Nat} {σ : Nat → V} {p d : Nat} {bs : List Expr} {e : Expr}

variable {Γ : Nat → Expr → Prop}

/-- `Opened.binder` along a closed telescope, up to binder `k`. -/
theorem Opened.atBinder (h : Opened E M φ σ p d (closeTelescope bs d e) Γ true)
    (claims : HarvestClaims E M φ) (dom : ∀ b ∈ bs, b.looseBVarsBounded 0 = true)
    (endB : e.looseBVarsBounded 0 = true) {k : Nat} {v : Expr} (slot : bs[k]? = some v)
    (val : ∀ (i : Nat) b, i < k → bs[i]? = some b →
      (∀ A, Expr.ErasedEq A b → Γ (d + i) A) ∧
      (d + i < p → σ (d + i) ∈ˢ eval M φ σ ρ₀ b)) :
    Opened E M φ σ p (d + k) v Γ true := by
  induction bs generalizing k d with
  | nil => exact nomatch slot
  | cons b bs ih =>
    have ⟨a, rest⟩ := h.binder claims
      (closeTelescope_bounded _ _ _ (fun x hx => dom x (.tail _ hx)) endB)
    cases k with
    | zero =>
      have eq : b = v := Option.some.inj slot
      exact eq ▸ a
    | succ k =>
      have ⟨tr, mem⟩ := val 0 b (by omega) rfl
      rw [show d + (k + 1) = d + 1 + k by omega]
      refine ih (rest tr mem) (fun x hx => dom x (.tail _ hx)) slot ?_
      intro i w hi
      rw [show d + 1 + i = d + (i + 1) by omega]
      exact val (i + 1) w (by omega)

/-- `Opened.binder` along a whole closed telescope, to its body. -/
theorem Opened.endBody (h : Opened E M φ σ p d (closeTelescope bs d e) Γ true)
    (claims : HarvestClaims E M φ) (ok : CloseOk closeTelescope d bs e)
    (val : ∀ (i : Nat) b, bs[i]? = some b →
      (∀ A, Expr.ErasedEq A b → Γ (d + i) A) ∧
      (d + i < p → σ (d + i) ∈ˢ eval M φ σ ρ₀ b)) :
    Opened E M φ σ p (d + bs.length) e Γ true := by
  induction bs generalizing d with
  | nil => exact h
  | cons b bs ih =>
    have ⟨tr, mem⟩ := val 0 b rfl
    rw [List.length_cons, show d + (bs.length + 1) = d + 1 + bs.length by omega]
    refine ih ((h.binder claims ok.1).2 tr mem) ok.2.2 ?_
    intro i w hi
    rw [show d + 1 + i = d + (i + 1) by omega]
    exact val (i + 1) w hi

variable {env env₂ : Env} {block : List ConstantInfo} {raw : BlockShape}
  {I : IndSig env block raw env₂}

/-- **The rules tier's inputs in the head model**: a model of an extension `E` of `env` that
gives the block's heads has the environment-level inputs of the rules soundness. -/
theorem Stored.headInputs (S : I.Stored) (m : EnvModel V env) (off : OffBase env m.M)
    (ext : EnvExtS env E) (b : EnvModel V E) (hb : b.M = I.heads m.M) (φ : Name → Nat) :
    Rules.RulesInputs b φ := by
  have base : ∀ n, natOpName n = true → E.find? n = none → b.M n [] = pt := by
    intro n op h
    have no : env.find? n = none := by
      cases e : env.find? n with
      | none => rfl
      | some ci =>
        rw [ext.find _ _ e] at h
        exact nomatch h
    have no' : env₂.find? n = none := by
      cases e : env₂.find? n with
      | none => rfl
      | some ci =>
        rcases S.lookup e with old | entry
        · rw [no] at old; exact nomatch old
        rw [← Env.find?_name e, entry.notOp] at op
        exact nomatch op
    simp [hb, heads, no, no', interpret, off.pt no]
  exact rulesInputsS_of b base φ

/-- The harvested claims of a model with the rules tier's inputs. -/
theorem claimsOf {b : EnvModel V E} (h : Rules.RulesInputs b φ) : HarvestClaims E b.M φ := by
  have sound := Rules.checkSoundAtP5 b h
  exact ⟨sound.2.1, sound.2.2.1, sound.2.2.2.1⟩

/-- **Every binder of the recursor prefix is `Opened`**: at a fitting prefix `xs`, binder `k`'s
type is a checked type at depth `k`, read from the generated recursor type. -/
theorem prefixCheck (scope : ClassGenScoped I.gen.g) {ls : List Nat} {xs : List V}
    (claims : HarvestClaims I.headEnv (I.heads M) (I.recAssign ls))
    (fit : FitsS (I.recPrefix M ls) xs) {k : Nat} {T : Expr} (slot : I.gen.pre[k]? = some T)
    (track : ∀ i b, i < k → I.gen.pre[i]? = some b → ∀ A, Expr.ErasedEq A b → Γ i A)
    (ag : ∀ i, i < k → σ i = setFs σ₀ 0 xs i) :
    Opened I.headEnv (I.heads M) (I.recAssign ls) σ p k T Γ true := by
  have lt : 0 < I.out.length := by
    rw [I.gen.out_length]
    have h := I.gen.hrd
    unfold classRead at h
    have ⟨r, hr, _⟩ := Option.bind_eq_some_iff.mp h
    exact List.length_pos_of_mem (List.mem_of_mem_head? hr)
  have ⟨_, _, G, _, _, _, _, _, ty, _, _, ok, _⟩ := I.gen.out_at lt
  have ⟨_, _, bound, free, _, _, _, _, inf, sort⟩ := classConstOk_inv ok
  have h : Opened I.headEnv (I.heads M) (I.recAssign ls) σ p 0 G Γ true :=
    .intro (Expr.ErasedEq.rfl _) (frame0_of_closed free bound) inf
      (fun _ => ⟨_, ensureSortCore_inv sort⟩) fun l hl => by
      change G.hasFvar = false at free
      rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar free] at hl
      exact nomatch hl
  have ⟨is, maj, _, _, eq, dom, endB⟩ := classGenRecTy_spec scope ty
  rw [eq, List.append_assoc] at h
  rw [List.append_assoc] at dom
  have hk : k < I.gen.g.pre.length := (List.getElem?_eq_some_iff.mp slot).1
  rw [← Nat.zero_add k]
  refine h.atBinder claims dom endB (by rw [List.getElem?_append_left hk]; exact slot) ?_
  intro i v hi hv
  rw [List.getElem?_append_left (Nat.lt_trans hi hk)] at hv
  rw [Nat.zero_add]
  refine ⟨track i v hi hv, fun _ => ?_⟩
  have sc := (ClassGen.prefixBinders_scoped scope scope.pre).2 i v hv
  rw [ag i hi, eval_congr_σ ag _ (sc.mono (Nat.le_of_lt hi)).1.fvarsBelow]
  exact I.prefixMem scope fit hv

end

end ConLeche.Model.IndSig
