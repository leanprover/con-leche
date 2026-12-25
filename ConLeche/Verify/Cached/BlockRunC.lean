module

public import ConLeche.Verify.Cached.BridgeCSDecl
import ConLeche.Verify.Cached.NestPosC
import ConLeche.Verify.Inductives.BlockWF
import ConLeche.Verify.Inductives.BlockInv
import ConLeche.Verify.Inductives.DirectInv

public section

/-!
# The cached uniform install at k members, bridged

`checkBlockKS` (`ConLeche/Cached/CheckerC.lean`), the cached mirror of
the uniform installer at any number of members, is reproduced by the
pure `checkBlock`.  This file holds the stages' simulations and
the rule stage's `SimG`; the pass (`checkBlockPassS_run`, which checks the
classes), the recursor stage, its install and the `.indDecl` dispatch
(`checkBlockTailS_run`, `checkBlockKS_run`, `checkModeledOrNativeSF_run`)
are in `ConLeche/Verify/Cached/GenRecC.lean`.

The file follows `BridgeCSDecl.lean`'s layout:

1. the scoping facts every cached operation's triple needs (they are
   stated at well-scoped inputs);
2. the single-environment stages as `Std.WP` triples, proved by `vcgen`
   and `grind`;
3. the rule stage, whose one rule alternates between the rule-less
   recursors' environment and the constructors' (`SimG`, a run-level
   simulation whose invariant may change at `sharedOpsRuleR`'s
   flushes);
4. the assembly, and the dispatch.

The twins enter at the specification's stages by their equations
(`ConLeche/Verify/Cached/IndBlockC.lean`).
-/

set_option experimental.vcgen true

namespace ConLeche.Cached

variable {lim : Nat}

open ConLeche
open Expr
open Std.WP
open scoped Lean.Order

variable {cfg : CoreConfig}

/-! ## 1. Scoping

Every cached operation's simulation is stated at a well-scoped input
(`WScoped`).  Most of the stages' inputs are OPENED telescopes of
checked (fvar-free) constants, and the opening lemmas
(`BridgeCS3.lean`'s vocabulary) cover them.  "fvar-free" is stated as
`WScoped 0` (`ws_of_ws0`), which composes with the opening lemmas; a
list of checked constants as the named predicate `CvsWS`. -/

theorem ws0_hasFvar {e : Expr} (h : WScoped 0 e) : e.hasFvar = false :=
  not_hasFvar_of_fvarsBelow_zero (WScoped.fvarsBelow h)

theorem ws_of_ws0 {d : Nat} {e : Expr} (h : WScoped 0 e) : WScoped d e :=
  WScoped.of_not_hasFvar (ws0_hasFvar h)

/-- Every constant of the list has an fvar-free type. -/
@[expose] def CvsWS (l : List ConstantVal) : Prop := ∀ cv ∈ l, WScoped 0 cv.type

@[conleche_grind =] theorem CvsWS.nil_eq : CvsWS [] = True := by
  simp [CvsWS]

@[conleche_grind =] theorem CvsWS.cons_eq (cv : ConstantVal) (l : List ConstantVal) :
    CvsWS (cv :: l) = (WScoped 0 cv.type ∧ CvsWS l) := by
  simp [CvsWS]

/-! ## 2. The single-environment stages, simulated -/

section Sims

variable {env : Env} {Tot : Prop}

theorem checkBlockTeleS_spec (henv : EnvWF env) {nP : Nat}
    {ms : MemberShape} {s₀ : CState} (hs : CSOK (.verified lim) false env s₀)
    (hG : Tot → Answers (checkBlockTele (pureOps (.verified lim)) env nP ms)) :
    ⦃fun s => s = s₀⦄ checkBlockTele (sharedOpsC .verified (mkFEnv env)) env nP ms
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧ checkBlockTele (pureOps (.verified lim)) env nP ms = .ok v ∧
      WScoped 0 v.1.type; FailsOnly Tot⦄ := by
  sym only [conleche_grind, checkBlockTele.eq_1, unwrapOr] =>
    vcgen [checkBlockTele, unwrapOr, checkConstantValS_spec (lim := lim) henv hs,
      checkSumTeleS_spec (lim := lim) (env := env)] <;> finish

theorem checkBlockTelesS_spec (henv : EnvWF env) {nP : Nat} :
    ∀ {mss : List MemberShape} {s₀ : CState}, CSOK (.verified lim) false env s₀ →
      (Tot → Answers (checkBlockTeles (pureOps (.verified lim)) env nP mss)) →
      ⦃fun s => s = s₀⦄ checkBlockTeles (sharedOpsC .verified (mkFEnv env)) env nP mss
      ⦃fun v s' => CSOK (.verified lim) false env s' ∧ checkBlockTeles (pureOps (.verified lim)) env nP mss = .ok v ∧
        CvsWS (v.map Prod.fst); FailsOnly Tot⦄ := by
  intro mss
  induction mss with
  | nil =>
    intro _ _ _
    sym only [conleche_grind, checkBlockTeles.eq_1, checkBlockTeles.eq_2, List.map_nil] =>
      vcgen [checkBlockTeles] <;> finish
  | cons _ rest ih =>
    intro _ _ _
    sym only [conleche_grind, checkBlockTeles.eq_2, checkBlockTeles.eq_1, List.map_cons] =>
      vcgen [checkBlockTeles, checkBlockTeleS_spec (lim := lim) henv, ih] <;> finish

theorem checkBlockDomsAtS_spec (henv : EnvWF env) {off : Nat}
    {fvs doms : List Expr}
    (hc : ∀ (i : Nat) (x : Expr), fvs[i]? = some x → WScoped (off + i) (Expr.fvarTypeD x))
    (ht : ∀ (i : Nat) (x : Expr), doms[i]? = some x → WScoped (off + i) x) :
    ∀ {j : Nat} {s₀ : CState}, CSOK (.verified lim) false env s₀ →
      (Tot → Answers ((checkBlockDomsAt (pureOps (.verified lim)) env off fvs doms j))) →
      ⦃fun s => s = s₀⦄ checkBlockDomsAt (sharedOpsC .verified (mkFEnv env)) env off fvs doms j
      ⦃fun v s' => CSOK (.verified lim) false env s' ∧
        (checkBlockDomsAt (pureOps (.verified lim)) env off fvs doms j) = .ok v; FailsOnly Tot⦄ := by
  intro j
  induction j with
  | zero =>
    intro _ _ _
    sym only [conleche_grind, checkBlockDomsAt.eq_1, checkBlockDomsAt.eq_2] => vcgen [checkBlockDomsAt] <;> finish
  | succ j ih =>
    intro _ _ _
    sym only [conleche_grind, checkBlockDomsAt.eq_2, checkBlockDomsAt.eq_1, unwrapOr] =>
      vcgen [checkBlockDomsAt, unwrapOr, defeqS_spec (lim := lim) henv, ih] <;> finish

theorem checkBlockAgreeS_spec (henv : EnvWF env) {nP : Nat}
    {cvTa0 : ConstantVal} {s0 : Level} (h0 : WScoped 0 cvTa0.type) :
    ∀ {cvs : List (ConstantVal × Level)} {s₀ : CState},
      CvsWS (cvs.map Prod.fst) → CSOK (.verified lim) false env s₀ →
      (Tot → Answers (checkBlockAgree (pureOps (.verified lim)) env nP cvTa0 s0 cvs)) →
      ⦃fun s => s = s₀⦄ checkBlockAgree (sharedOpsC .verified (mkFEnv env)) env nP cvTa0 s0 cvs
      ⦃fun v s' => CSOK (.verified lim) false env s' ∧
        checkBlockAgree (pureOps (.verified lim)) env nP cvTa0 s0 cvs = .ok v; FailsOnly Tot⦄ := by
  intro cvs
  induction cvs with
  | nil =>
    intro _ _ _ _
    sym only [conleche_grind, checkBlockAgree.eq_1, checkBlockAgree.eq_2] => vcgen [checkBlockAgree] <;> finish
  | cons x rest ih =>
    obtain ⟨cvTa, s⟩ := x
    intro _ _ _ _
    sym only [conleche_grind, checkBlockAgree.eq_2, checkBlockAgree.eq_1, unwrapOr, List.map_cons] =>
      vcgen [checkBlockAgree, unwrapOr, checkBlockDomsAtS_spec (lim := lim) henv, ih] <;> finish

theorem checkBlockIndsS_spec (henv : EnvWF env)
    {p : BlockShape} {isRec : Bool} {s₀ : CState} (hs : CSOK (.verified lim) false env s₀)
    (hG : Tot → Answers (checkBlockInds (pureOps (.verified lim)) env p isRec)) :
    ⦃fun s => s = s₀⦄ checkBlockInds (sharedOpsC .verified (mkFEnv env)) env p isRec
    ⦃fun v s' => CSOK (.verified lim) false env s' ∧ checkBlockInds (pureOps (.verified lim)) env p isRec = .ok v; FailsOnly Tot⦄ := by
  sym only [conleche_grind, checkBlockInds.eq_1] =>
    vcgen [checkBlockInds, checkBlockTeleS_spec (lim := lim) henv hs, checkBlockTelesS_spec (lim := lim) henv,
      checkBlockAgreeS_spec (lim := lim) henv] <;> finish

theorem checkBlockCtorsS_spec (henv : EnvWF env)
    {env₀ : Env} {p : BlockShape} :
    ∀ {l : List MemberShape} {s₀ : CState},
      (∀ x ∈ l, x.cvT.type.hasFvar = false) → CSOK (.verified lim) false env s₀ →
      (Tot → Answers (checkBlockCtors (pureOps (.verified lim)) env₀ env p l)) →
      ⦃fun s => s = s₀⦄ checkBlockCtors (sharedOpsC .verified (mkFEnv env)) env₀ env p l
      ⦃fun v s' => CSOK (.verified lim) false env s' ∧
        checkBlockCtors (pureOps (.verified lim)) env₀ env p l = .ok v; FailsOnly Tot⦄ := by
  intro l
  induction l with
  | nil =>
    intro _ _ _ _
    sym only [conleche_grind, checkBlockCtors.eq_1, checkBlockCtors.eq_2] => vcgen [checkBlockCtors] <;> finish
  | cons ms rest ih =>
    intro _ hl _ _
    sym only [conleche_grind, checkBlockCtors.eq_2, checkBlockCtors.eq_1] =>
      vcgen [checkBlockCtors, checkSumCtorsS_spec (lim := lim) henv
          (show ms.cvT.type.hasFvar = false from hl ms List.mem_cons_self),
        ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))] <;> finish

/-- An opened telescope's variables past a prefix carry types scoped at
their own frame. -/
theorem openers_drop_fvarTypeD_WScoped {n k : Nat} {e : Expr} {fvs : List Expr} {body : Expr}
    (h : openPisAtFvars n e 0 = some (fvs, body)) (he : WScoped 0 e) {i : Nat} {x : Expr}
    (hx : (fvs.drop k)[i]? = some x) : WScoped (k + i) x.fvarTypeD := by
  rw [List.getElem?_drop] at hx
  simpa using openers_fvarTypeD_WScoped h he hx
grind_pattern [conleche_grind] openers_drop_fvarTypeD_WScoped =>
  openPisAtFvars n e 0, some (fvs, body), (fvs.drop k)[i]?, x.fvarTypeD where
  guard openPisAtFvars n e 0 = some (fvs, body)
  guard (fvs.drop k)[i]? = some x

theorem checkBlockIdxSortsS_spec (henv : EnvWF env)
    {p : BlockShape} :
    ∀ {l : List MemberShape} {s₀ : CState},
      (∀ x ∈ l, WScoped 0 x.cvT.type) → CSOK (.verified lim) false env s₀ →
      (Tot → Answers (checkBlockIdxSorts (pureOps (.verified lim)) env p l)) →
      ⦃fun s => s = s₀⦄ checkBlockIdxSorts (sharedOpsC .verified (mkFEnv env)) env p l
      ⦃fun v s' => CSOK (.verified lim) false env s' ∧
        checkBlockIdxSorts (pureOps (.verified lim)) env p l = .ok v; FailsOnly Tot⦄ := by
  intro l
  induction l with
  | nil =>
    intro _ _ _ _
    sym only [conleche_grind, checkBlockIdxSorts.eq_1, checkBlockIdxSorts.eq_2] => vcgen [checkBlockIdxSorts] <;> finish
  | cons ms rest ih =>
    intro _ hl _ _
    sym only [conleche_grind, checkBlockIdxSorts.eq_2, checkBlockIdxSorts.eq_1, unwrapOr, FvsWS,
        show WScoped 0 ms.cvT.type from hl ms List.mem_cons_self] =>
      vcgen [checkBlockIdxSorts, unwrapOr, checkStructFieldSortsIS_spec (lim := lim) henv,
        ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))] <;> finish

end Sims


/-! ## 3. The rule stage: two environments, one state

One rule runs its first two operations at the rule-less recursors'
environment and the rest at the constructors'; `sharedOpsRuleR`
flushes entering the first and leaving the second.  `SimG` is `SimC`
with the state invariant at entry and at exit left free, so that a
chain of operations can change environment where a flush lets it. -/

/-- `SimC` across environment transitions: `Pre` of the entry state,
`Post` of the exit state. -/
@[expose] def SimG (Pre Post : CState → Prop) {β α : Type} (P : β → α → Prop) (c : CheckCM β)
    (p : CheckM α) : Prop :=
  ∀ s₀, Pre s₀ → ∀ v' s', c s₀ = .ok (v', s') → Post s' ∧ ∃ v, P v' v ∧ p = .ok v

/-- The rule stage's `inferType` at the rule-less recursors'
environment: it flushes first and last, so it hands on a state that is
an invariant state of ANY environment.  A triple, so that it also says where it answers. -/
theorem ruleR_infer_tot {envR : Env} (henvR : EnvWF envR)
    {d : Nat} {e : Expr} (hw : WScoped d e) {s₀ : CState}
    (hs : CSOK (.verified lim) false envR s₀)
    (hG : Tot → Answers ((pureOps (.verified lim)).inferType envR d e)) :
    ⦃fun s => s = s₀⦄ (sharedOpsRuleR .verified (mkFEnv envR)).inferType envR d e
    ⦃fun t s' => (∀ envT, CSOK (.verified lim) false envT s') ∧
      (pureOps (.verified lim)).inferType envR d e = .ok t ∧ WScoped d t; FailsOnly Tot⦄ := by
  have hs₀' : CSOK (.verified lim) false envR s₀.flushed := flushC_csok hs.declState
  have hT := triple_tot_iff_run.mp (opI_spec (Tot := Tot) henvR hs₀' hw hG)
  refine triple_tot_iff_run.mpr ⟨fun v' s' hr => ?_, fun err hr => ?_⟩
  · simp only [sharedOpsRuleR] at hr
    obtain ⟨u₀, s₀', hfl₀, hr⟩ := bindC_ok hr
    rw [flushC_run] at hfl₀
    injection hfl₀ with hfl₀
    obtain rfl : s₀.flushed = s₀' := congrArg Prod.snd hfl₀
    obtain ⟨t, s₁, hinf, hr⟩ := bindC_ok hr
    obtain ⟨hs₁, hF, hwt⟩ := hT.1 t s₁ hinf
    obtain ⟨u, s₂, hfl, hr⟩ := bindC_ok hr
    rw [flushC_run] at hfl
    injection hfl with hfl
    obtain rfl : s₁.flushed = s₂ := congrArg Prod.snd hfl
    obtain ⟨rfl, rfl⟩ := pureC_ok hr
    exact ⟨fun _ => flushC_csok hs₁.declState, hF, hwt⟩
  · simp only [sharedOpsRuleR] at hr
    rcases bindC_error hr with h | ⟨u₀, s₀', hfl₀, hr⟩
    · rw [flushC_run] at h; exact nomatch h
    · rw [flushC_run] at hfl₀
      injection hfl₀ with hfl₀
      obtain rfl : s₀.flushed = s₀' := congrArg Prod.snd hfl₀
      rcases bindC_error hr with h | ⟨t, s₁, hinf, hr⟩
      · exact hT.2 err h
      · rcases bindC_error hr with h | ⟨u, s₂, hfl, hr⟩
        · rw [flushC_run] at h; exact nomatch h
        · rw [flushC_run] at hfl
          injection hfl with hfl
          obtain rfl : s₁.flushed = s₂ := congrArg Prod.snd hfl
          exact nomatch hr

/-- The rule stage's `inferType` at the rule-less recursors'
environment: it flushes first and last, so it hands on a state that is
an invariant state of ANY environment. -/
theorem ruleR_infer_simG {envR : Env} (henvR : EnvWF envR)
    (envT : Env) {d : Nat} {e : Expr} (hw : WScoped d e) :
    SimG (CSOK (.verified lim) false envR) (CSOK (.verified lim) false envT) (RelEC d)
      ((sharedOpsRuleR .verified (mkFEnv envR)).inferType envR d e)
      ((pureOps (.verified lim)).inferType envR d e) := by
  intro s₀ hs v' s' hr
  obtain ⟨hs', hF, hwt⟩ := (triple_tot_iff_run.mp
    (ruleR_infer_tot (Tot := False) (lim := lim) henvR hw hs False.elim)).1 v' s' hr
  exact ⟨hs' envT, v', relEC_diag v' hwt, hF⟩

/-! ## 4. The assembly -/

/-- The rule-less recursors' cons is a `consBlockRecs` with no rules. -/
theorem consBlockRecsBare_eq_consBlockRecs (q : BlockShape) :
    ∀ (m : Nat) (cvRas : List (ConstantVal × Nat)) (env : Env),
      consBlockRecsBare q m cvRas env
        = consBlockRecs q m
            (cvRas.map fun c => (c.1, ([] : List Expr), c.2, ([] : List (ConstantVal × Nat))))
            env
  | _, [], _ => rfl
  | m, (cv, n) :: rest, env => by
    simp only [consBlockRecsBare, consBlockRecs, List.map_cons, sumRules]
    exact consBlockRecsBare_eq_consBlockRecs q (m + 1) rest _

/-- **The rule-less recursors' environment is well-formed** when their
checked types are. -/
theorem envWF_consBlockRecsBare {q : BlockShape} {cvRas : List (ConstantVal × Nat)} {env : Env}
    (henv : EnvWF env)
    (hall : ∀ c ∈ cvRas, c.1.type.hasFvar = false ∧
      c.1.type.allLevelParamsDefined c.1.levelParams = true ∧
      c.1.type.constsResolve env = true ∧ c.1.type.looseBVarsBounded 0 = true)
    (hlit : ∀ c ∈ cvRas, LitShapeAt c.1) :
    EnvWF (consBlockRecsBare q 0 cvRas env) := by
  rw [consBlockRecsBare_eq_consBlockRecs q]
  refine envWF_consBlockRecs henv ?_ ?_ ?_
  · intro r hr
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
    obtain ⟨h1, h2, h3, h4⟩ := hall c hc
    exact ⟨h1, h2, h3, h4, fun _ h => nomatch h⟩
  · intro j r hr i rhs ctor hrhs
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hr)
    exact nomatch hrhs
  · intro r hr
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
    exact hlit c hc

/-- The projection tables' checks at the cached driver: operation-free, the state unchanged, the
verdict the pure stage's. -/
theorem checkBlockTablesS_run (env : Env) :
    ∀ (Q : List ProjTable) {s₀ : CState} {u : Unit} {s' : CState},
      checkBlockTables (m := CheckCM) env Q s₀ = .ok (u, s') →
      s' = s₀ ∧ checkBlockTables (m := CheckM) env Q = .ok ()
  | [], s₀, u, s', h => by
    simp only [checkBlockTables] at h
    obtain ⟨-, rfl⟩ := pureC_ok h
    exact ⟨rfl, rfl⟩
  | t :: rest, s₀, u, s', h => by
    unfold checkBlockTables at h
    unfold checkBlockTables
    obtain ⟨u₁, s₁, h₁, h⟩ := bindC_ok h
    obtain ⟨rfl, hrest⟩ := checkBlockTablesS_run env rest h
    obtain ⟨rfl, hT⟩ := checkStructProjTableS_run env h₁
    refine ⟨rfl, ?_⟩
    simp only [hT, bind, Except.bind, hrest]

/-- The converse: where the pure stage accepts, the cached driver does, from every state. -/
theorem checkBlockTablesS_ok (env : Env) :
    ∀ (Q : List ProjTable), checkBlockTables (m := CheckM) env Q = .ok () →
      ∀ s₀ : CState, checkBlockTables (m := CheckCM) env Q s₀ = .ok ((), s₀)
  | [], _, s₀ => by
    simp only [checkBlockTables]
    rfl
  | t :: rest, h, s₀ => by
    unfold checkBlockTables at h ⊢
    cases hT : checkStructProjTable (m := CheckM) t env with
    | error e => simp only [hT, bind, Except.bind] at h; exact nomatch h
    | ok u =>
      simp only [hT, bind, Except.bind] at h
      have h₁ := checkStructProjTableS_ok env hT s₀
      simp only [Bind.bind, StateT.bind, h₁]
      exact checkBlockTablesS_ok env rest h s₀

/-- The constructors' stage stores fvar-free constructor types. -/
theorem checkBlockCtors_types {env₀ env : Env} {q : BlockShape}
    {l : List MemberShape}
    (h : checkBlockCtors (pureOps cfg) env₀ env q l = .ok ()) :
    ∀ ctorList ∈ l.map (·.ctors), ∀ c ∈ ctorList, WScoped 0 c.1.type := by
  obtain ⟨_, -, hall⟩ := checkBlockCtors_inv h
  intro ctorList hctor c hc
  obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp hctor
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hms
  obtain ⟨sortss, -, hcs⟩ := hall i ms hi
  obtain ⟨hlenC, -, hallc⟩ := hcs
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hc
  obtain ⟨-, sorts, -, hrun⟩ := hallc j c c hj hj
  exact WScoped.of_not_hasFvar (direct_sum_ctor_typeWF hrun).1

end ConLeche.Cached
