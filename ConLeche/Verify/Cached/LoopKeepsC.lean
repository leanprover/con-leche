module

public import ConLeche.Cached.CoreC
public import ConLeche.Verify.Cached.Unspec
public import Std.WP.Triple.Basic
public import Std.WP.Monad.Instances
public import Std.Do.Triple.SpecLemmas
import ConLeche.Verify.Cached.SimC
import ConLeche.Verify.Cached.Admissible
import ConLeche.Verify.Cached.LoopStateC

public section

/-!
# The cached core keeps the specialised recursors

Whatever the cached core runs, the recursors that were specialised before are specialised after,
under the same numbers.  So the plain core can run in the middle of `whnf`'s loop on the loops' own
tables (`outsideM`), and the terms of the loop that waits for it mean the same afterwards.

`Keeps S x` says it of a computation: an invariant of the state that no step looks at, so every proof
is `vcgen` on the body, with the callees' statements as its specs.  `KeepsC S r` is the hypothesis on
the entry points; the knot's induction (`ConLeche/Verify/Cached/KnotC.lean`) carries it along with the
simulation (`LSim.keeps`).
-/

set_option experimental.vcgen true

namespace ConLeche.Cached

open ConLeche Std.WP
open Lean.Order

/-- `x` keeps the specialised recursors `S`. -/
abbrev Keeps {α : Type} (S : Array SpecRec) (x : CheckCM α) : Prop :=
  ⦃fun s => SpecsLe S s.loops.specs⦄ x ⦃fun _ s => SpecsLe S s.loops.specs; ⊤⦄

/-- … that is, every run that answers does. -/
theorem keeps_iff_run {α : Type} {S : Array SpecRec} {x : CheckCM α} : Keeps S x ↔
    ∀ a s s', x s = .ok (a, s') → SpecsLe S s.loops.specs → SpecsLe S s'.loops.specs := by
  constructor
  · intro h a s s' hr hs
    have h := h.le_wp s hs
    rw [StateT.wp_apply_eq, StateT.run, Except.wp_apply_eq, hr] at h
    exact h
  · intro h
    refine ⟨fun s hs => ?_⟩
    rw [StateT.wp_apply_eq, StateT.run, Except.wp_apply_eq]
    cases hc : x s with
    | ok p => obtain ⟨a, s'⟩ := p; exact h a s s' hc hs
    | error e =>
      rw [Lean.Order.pushExcept_error, Lean.Order.top_apply, Lean.Order.top_prop_eq]; trivial

/-- What a computation keeps is admissible in it, so the loops keep it by fixpoint induction. -/
theorem keeps_admissible {α : Type} {S : Array SpecRec} :
    admissible (fun x : CheckCM α => Keeps S x) := by
  simp only [keeps_iff_run]
  exact admissible_pi _ fun a => admissible_pi _ fun s => admissible_pi _ fun s' =>
    CheckCM.admissible_run s (a, s') _

/-- … in a function of one argument, … -/
theorem admissible_keeps1 {A α : Type} {S : Array SpecRec} :
    admissible (fun f : A → CheckCM α => ∀ a, Keeps S (f a)) :=
  admissible_pi _ fun a => admissible_apply (fun _ (c : CheckCM α) => Keeps S c) a keeps_admissible

/-- … of two, … -/
theorem admissible_keeps2 {A B α : Type} {S : Array SpecRec} :
    admissible (fun f : A → B → CheckCM α => ∀ a b, Keeps S (f a b)) :=
  admissible_pi _ fun a =>
    admissible_apply (fun _ (f : B → CheckCM α) => ∀ b, Keeps S (f b)) a admissible_keeps1

/-- … of three, … -/
theorem admissible_keeps3 {A B C α : Type} {S : Array SpecRec} :
    admissible (fun f : A → B → C → CheckCM α => ∀ a b c, Keeps S (f a b c)) :=
  admissible_pi _ fun a =>
    admissible_apply (fun _ (f : B → C → CheckCM α) => ∀ b c, Keeps S (f b c)) a admissible_keeps2

/-- … and of four. -/
theorem admissible_keeps4 {A B C D α : Type} {S : Array SpecRec} :
    admissible (fun f : A → B → C → D → CheckCM α => ∀ a b c d, Keeps S (f a b c d)) :=
  admissible_pi _ fun a =>
    admissible_apply (fun _ (f : B → C → D → CheckCM α) => ∀ b c d, Keeps S (f b c d)) a
      admissible_keeps3

/-- The entry points keep the specialised recursors `S`. -/
structure KeepsC (S : Array SpecRec) (r : CoreFnsC) : Prop where
  whnfCore : ∀ c d e, Keeps S (r.whnfCore c d e)
  whnf : ∀ d e, Keeps S (r.whnf d e)
  whnfIn : ∀ d e, Keeps S (r.whnfIn d e)
  whnfRule : ∀ d e, Keeps S (r.whnfRule d e)
  infer : ∀ io d e, Keeps S (r.infer io d e)
  defeq : ∀ d a b, Keeps S (r.defeq d a b)
  defeqE : ∀ d a b, Keeps S (r.defeqE d a b)

/-! ## The operations on the state -/

section
variable (S : Array SpecRec) (fe : FEnv) (find? : Name → Option ConstantInfo)

theorem isEquivLM_keeps (l l') : Keeps S (isEquivLM l l') := by
  vcgen [isEquivLM] <;> grind

theorem isEquivListLM_keeps (ls ls') : Keeps S (isEquivListLM ls ls') := by
  induction ls generalizing ls' <;> cases ls' <;>
    vcgen [isEquivListLM.eq_def, isEquivLM_keeps S, *]

theorem instListM_keeps (e vs d) : Keeps S (instListM e vs d) := by
  vcgen [instListM] <;> grind

theorem constTyAtM_keeps (n n' us) : Keeps S (constTyAtM fe n n' us) := by
  vcgen [constTyAtM, instLevelParamsM] <;> assumption

theorem constValAtM_keeps (n n' us) : Keeps S (constValAtM fe n n' us) := by
  vcgen [constValAtM, instLevelParamsM] <;> assumption

theorem ruleBodyAtM_keeps (c' j' c j us) : Keeps S (ruleBodyAtM fe c' j' c j us) := by
  vcgen [ruleBodyAtM, instLevelParamsM] <;> assumption

theorem constBodyAtM_keeps (n us j) : Keeps S (constBodyAtM fe n us j) := by
  vcgen [constBodyAtM, instLevelParamsM] <;> assumption

theorem unfoldDefinitionI_keeps (opn e) : Keeps S (unfoldDefinitionI fe opn e) := by
  vcgen [unfoldDefinitionI, constValAtM_keeps S, mkAppNM, constBodyAtM_keeps S]

theorem litToCtorIfNatI_keeps (e) : Keeps S (litToCtorIfNatI fe e) := by
  vcgen [litToCtorIfNatI, refuseBigMajorM, maxNatSizeM]

/-! ### The loops' -/

theorem unspecM_keeps (e) : Keeps S (unspecM e) := by
  vcgen [unspecM]
  assumption

theorem newSpecM_keeps (sr ix) (hix : ∀ i l, (ix i l).specs = l.specs) : Keeps S (newSpecM sr ix) := by
  vcgen [newSpecM, modifyLoops]
  rw [hix]
  exact .trans ‹_› (.push _ _)

theorem getSpecM_keeps (c us mI rP isK rules nP pre) :
    Keeps S (getSpecM c us mI rP isK rules nP pre) := by
  vcgen [getSpecM, unspecM_keeps S, newSpecM_keeps S, modifyLoops] <;> grind

theorem getProjSpecM_keeps (i sr sn j) : Keeps S (getProjSpecM i sr sn j) := by
  vcgen [getProjSpecM, newSpecM_keeps S] <;> grind

theorem getProjSpecsM_keeps (i projs) : Keeps S (getProjSpecsM i projs) := by
  induction projs generalizing i <;> vcgen [getProjSpecsM.eq_def, getProjSpecM_keeps S, *]

theorem foldProjsM_keeps (b sn j ps) : Keeps S (foldProjsM b sn j ps) := by
  vcgen [foldProjsM, specHeadM, getProjSpecM_keeps S, getProjSpecsM_keeps S]

theorem resolveProjsM_cons {fe : FEnv} {verified : Bool} {e : Expr} {sn : Name} {j : Nat}
    {ps : List (Name × Nat)} (he : ∀ sn j b, e = .proj sn j b → False) :
    resolveProjsM fe verified e ((sn, j) :: ps) = (do
      match ← foldProjsM e sn j ps with
      | some f => pure (some f)
      | none =>
        match ctorField? fe verified sn j e with
        | some m => resolveProjsM fe verified m ps
        | none => pure none) := by
  rw [resolveProjsM.eq_3 _ _ _ _ _ _ he]
  congr 1; funext o
  split
  · rfl
  split <;> simp_all

theorem resolveProjsM_keeps (fe verified e ps) : Keeps S (resolveProjsM fe verified e ps) := by
  induction e, ps using resolveProjsM.induct fe verified with
  | case1 sn j b ps ih => rw [resolveProjsM.eq_1]; exact ih
  | case2 e he => rw [resolveProjsM.eq_2 _ _ _ he]; vcgen
  | case3 e sn j ps he ih =>
    rw [resolveProjsM_cons he]
    cases hc : ctorField? fe verified sn j e with
    | none => vcgen [foldProjsM_keeps S]
    | some m => vcgen [foldProjsM_keeps S, ih m hc]

theorem resolveHeadM_keeps (fe verified h) : Keeps S (resolveHeadM fe verified h) := by
  vcgen [resolveHeadM, resolveProjM, foldProjsM_keeps S, resolveProjsM_keeps S]

theorem markFiredM_keeps (i cj) : Keeps S (markFiredM i cj) := by
  vcgen [markFiredM, modifyLoops] <;> assumption

theorem specAppM_keeps (c us mI rP isK rules nP pre projs args k) :
    Keeps S (specAppM c us mI rP isK rules nP pre projs args k) := by
  vcgen [specAppM, getSpecM_keeps S, getProjSpecsM_keeps S]

theorem specialise_keeps (n : Nat) : (∀ e, sizeOf e ≤ n → Keeps S (specialiseM find? e)) ∧
    (∀ e k, sizeOf e ≤ n → Keeps S (specialiseArgM find? e k)) ∧
    ∀ e, sizeOf e ≤ n → Keeps S (specialiseHeadM find? e) := by
  induction n with
  | zero =>
    have (e : Expr) : ¬ sizeOf e ≤ 0 := by cases e <;> simp
    exact ⟨fun e h => absurd h (this e), fun e _ h => absurd h (this e), fun e h => absurd h (this e)⟩
  | succ n ih =>
    obtain ⟨ih₁, ih₂, ih₃⟩ := ih
    have hA (e k) (he : sizeOf e ≤ n + 1) : Keeps S (specialiseArgM find? e k) := by
      unfold specialiseArgM
      vcgen [ih₁, ih₂] <;> subst_vars <;> simp at he <;> omega
    have hH (e) (he : sizeOf e ≤ n + 1) : Keeps S (specialiseHeadM find? e) := by
      unfold specialiseHeadM
      vcgen [ih₁, ih₃, foldProjsM_keeps S] <;> subst_vars <;> simp at he <;> omega
    refine ⟨fun e he => ?_, hA, hH⟩
    unfold specialiseM
    vcgen [hA, hH, specHeadM, specAppM_keeps S] <;> assumption

theorem specialiseM_keeps (e) : Keeps S (specialiseM find? e) :=
  (specialise_keeps S find? _).1 e (Nat.le_refl _)

theorem specRuleBodyM_keeps (i sr rl) : Keeps S (specRuleBodyM fe i sr rl) := by
  vcgen [specRuleBodyM, ruleBodyAtM_keeps S]

theorem markHypsGo_keeps (c cj e) : Keeps S (markHypsGo c cj e) := by
  induction e <;> vcgen [markHypsGo.eq_def, markHypM, modifyLoops, *] <;> assumption

theorem markHypsM_keeps (c cj e) : Keeps S (markHypsM c cj e) := by
  vcgen [markHypsM, markHypsGo_keeps S]

theorem getMarkM_keeps (body k) : Keeps S (getMarkM body k) := by
  vcgen [getMarkM, unspecM_keeps S, newSpecM_keeps S] <;> grind

theorem markM_keeps (e) : Keeps S (markM e) := by
  vcgen [markM, getMarkM_keeps S]

theorem markArg_keeps (n : Nat) : (∀ e, sizeOf e ≤ n → Keeps S (markArgM find? e)) ∧
    ∀ e, sizeOf e ≤ n → Keeps S (markArgsM find? e) := by
  induction n with
  | zero =>
    have (e : Expr) : ¬ sizeOf e ≤ 0 := by cases e <;> simp
    exact ⟨fun e h => absurd h (this e), fun e h => absurd h (this e)⟩
  | succ n ih =>
    obtain ⟨ih₁, ih₂⟩ := ih
    constructor <;> intro e he
    · unfold markArgM
      vcgen [ih₁, ih₂, markM_keeps S, memoMark, modifyLoops] <;> subst_vars <;>
        first | assumption | (simp at he; omega)
    · unfold markArgsM
      vcgen [ih₁, ih₂] <;> subst_vars <;> simp at he <;> omega

theorem markArgM_keeps (e) : Keeps S (markArgM find? e) := (markArg_keeps S find? _).1 e (Nat.le_refl _)

theorem markBody_keeps (n : Nat) : (∀ e, sizeOf e ≤ n → Keeps S (markBodyM find? e)) ∧
    (∀ e, sizeOf e ≤ n → Keeps S (markForcedM find? e)) ∧
    ∀ e k, sizeOf e ≤ n → Keeps S (markSpineM find? e k) := by
  induction n with
  | zero =>
    have (e : Expr) : ¬ sizeOf e ≤ 0 := by cases e <;> simp
    exact ⟨fun e h => absurd h (this e), fun e h => absurd h (this e), fun e _ h => absurd h (this e)⟩
  | succ n ih =>
    obtain ⟨-, ih₂, ih₃⟩ := ih
    have hS (e k) (he : sizeOf e ≤ n + 1) : Keeps S (markSpineM find? e k) := by
      unfold markSpineM
      vcgen [ih₂, ih₃, markArgM_keeps S] <;> subst_vars <;> simp at he <;> omega
    have hB (e) (he : sizeOf e ≤ n + 1) : Keeps S (markBodyM find? e) := by
      unfold markBodyM
      vcgen [hS, specHeadM] <;> assumption
    refine ⟨hB, fun e he => ?_, hS⟩
    unfold markForcedM
    vcgen [hB, markArgM_keeps S] <;> assumption

theorem markStoredM_keeps (e) : Keeps S (markStoredM find? e) := by
  vcgen [markStoredM, (markBody_keeps S find? _).1 e (Nat.le_refl _), modifyLoops] <;> assumption

theorem markEntryM_keeps (args s) : Keeps S (markEntryM find? args s) := by
  have h (as) : Keeps S (markCodeM find? as) := by
    induction as <;> vcgen [markCodeM.eq_def, markM_keeps S, *]
  vcgen [markEntryM, h]

theorem storeCore_specs (l : LoopState) (k v : Expr) :
    (l.storeCore k v).specs = l.specs ∧ (l.storeCore k v).natVar = l.natVar := by
  unfold LoopState.storeCore; split <;> exact ⟨rfl, rfl⟩

theorem storeWhnf_specs (l : LoopState) (k v : Expr) : (l.storeWhnf k v).specs = l.specs := by
  unfold LoopState.storeWhnf; split <;> rfl

theorem storeChainI_keeps (at' pend pendC v) : Keeps S (storeChainI at' pend pendC v) := by
  have h (l : LoopState) : (pend.foldl (fun l k => l.storeCore k v) l).specs = l.specs := by
    induction pend generalizing l with
    | nil => rfl
    | cons k ks ih => exact (ih _).trans (storeCore_specs ..).1
  vcgen [storeChainI, hasSpecsAtM, hasSpecsM, modifyLoops] <;> grind [storeChain]

theorem whnfCoreLookupI_keeps (at' e) : Keeps S (whnfCoreLookupI at' e) := by
  vcgen [whnfCoreLookupI]

theorem lookupInM_keeps (e) : Keeps S (lookupInM e) := by
  vcgen [lookupInM]

theorem storeInM_keeps (e r) : Keeps S (storeInM e r) := by
  vcgen [storeInM]; rw [storeWhnf_specs]; assumption

theorem memoEI_keeps {get' set'} (hset : ∀ s m, (set' s m).loops = s.loops) {f}
    (hf : ∀ d e, Keeps S (f d e)) (d e) : Keeps S (memoEI get' set' f d e) := by
  vcgen [memoEI, hf]
  rw [hset, hset]
  assumption

theorem memoBI_keeps {f} (hf : ∀ d a b, Keeps S (f d a b)) (d a b) : Keeps S (memoBI f d a b) := by
  vcgen [memoBI, hf]
  assumption

/-- The eager tower has loops of its own, and the plain tower's are put back. -/
theorem withEagerMemos_keeps {α : Type} {eager : Bool} {x : CheckCM α}
    (h : eager = true → Keeps S x) : Keeps S (withEagerMemos eager x) := by
  refine keeps_iff_run.mpr fun a s s' hr hs => ?_
  unfold withEagerMemos at hr
  obtain ⟨saved, s₁, h₁, hr⟩ := run_bind.mp hr
  obtain ⟨a, s₂, h₂, hr⟩ := run_bind.mp hr
  obtain ⟨_, s₃, h₃, hr⟩ := run_bind.mp hr
  obtain ⟨-, rfl⟩ := run_pure.mp hr
  cases eager <;> cases h₁ <;> cases h₃
  · exact hs
  · exact keeps_iff_run.mp (h rfl) _ _ _ h₂ hs

end

/-! ## The bodies -/

variable {S : Array SpecRec} {r : CoreFnsC} {fe : FEnv} {mode : CheckMode} {eager : Bool} (h : KeepsC S r)
include h

theorem whnfArgI_keeps (at' d e) : Keeps S (whnfArgI fe r at' d e) := by
  vcgen [whnfArgI, h.whnf, h.whnfIn, unspecM_keeps S, outsideM, inBodyM, modifyLoops] <;> assumption

theorem reduceNatI_keeps (at' d e) : Keeps S (reduceNatI fe r at' d e) := by
  vcgen [reduceNatI, whnfArgI_keeps h, maxNatSizeM]

theorem iotaCertsFullIAux_keeps (d ty acc args) : Keeps S (iotaCertsFullIAux r d ty acc args) := by
  fun_induction iotaCertsFullIAux r d ty acc args <;> vcgen [instListM_keeps S, h.infer, h.defeq, *]

theorem iotaCertsFullI_keeps (d ty args) : Keeps S (iotaCertsFullI r d ty args) :=
  iotaCertsFullIAux_keeps h ..

theorem defEqListI_keeps (d as bs) : Keeps S (defEqListI r d as bs) := by
  induction as generalizing bs <;> cases bs <;> vcgen [defEqListI.eq_def, h.defeq, *]

theorem iotaIndexOkI_keeps (d mI rP cnP ty margs idx) :
    Keeps S (iotaIndexOkI r d mI rP cnP ty margs idx) := by
  vcgen [iotaIndexOkI, piResidualM, defEqListI_keeps h]

theorem defeqSpineI_keeps (d a b) : Keeps S (defeqSpineI r d a b) := by
  vcgen [defeqSpineI, isEquivListLM_keeps S, defEqListI_keeps h]

theorem proofIrrelI_keeps (d a b) : Keeps S (proofIrrelI r d a b) := by
  vcgen [proofIrrelI, h.infer, h.whnf, isEquivLM_keeps S]

theorem propIrrelI_keeps (d a b) : Keeps S (propIrrelI fe r d a b) := by
  vcgen [propIrrelI, h.infer, h.whnf, isEquivLM_keeps S]

omit h in
theorem projNodesI_keeps (S T b l) : Keeps S (projNodesI T b l) := by
  induction l <;> vcgen [projNodesI.eq_def, *]

theorem structEtaCertWithI_keeps (d a b wtb) : Keeps S (structEtaCertWithI fe r d a b wtb) := by
  vcgen [structEtaCertWithI, isEquivListLM_keeps S, defEqListI_keeps h, projNodesI_keeps S]

theorem structEtaFullI_keeps (d a b) : Keeps S (structEtaFullI fe r d a b) := by
  vcgen [structEtaFullI, h.infer, h.whnf, structEtaCertWithI_keeps h]

theorem structEtaExpandI_keeps (k d a b ta) : Keeps S (structEtaExpandI fe r k d a b ta) := by
  induction k generalizing d a b ta <;> cases ta <;>
    vcgen [structEtaExpandI.eq_def, structEtaFullI_keeps h, inst1M, *]

theorem structEtaCertI_keeps (d a b) : Keeps S (structEtaCertI fe r d a b) := by
  vcgen [structEtaCertI, h.infer, h.defeq, structEtaFullI_keeps h, structEtaExpandI_keeps h]

theorem isPropTypeI_keeps (d T) : Keeps S (isPropTypeI r d T) := by
  vcgen [isPropTypeI, h.infer, h.whnf, isEquivLM_keeps S]

theorem majorIsProofI_keeps (d rules m) : Keeps S (majorIsProofI fe r d rules m) := by
  vcgen [majorIsProofI, h.infer, isPropTypeI_keeps h]

theorem unitLikeFieldsI_keeps {ul} (hul : ∀ d e, Keeps S (ul d e)) (n d t) :
    Keeps S (unitLikeFieldsI r ul n d t) := by
  induction n generalizing d t <;> cases t <;>
    vcgen [unitLikeFieldsI.eq_def, isPropTypeI_keeps h, inst1M, *]

theorem unitLikeStructI_keeps {ul} (hul : ∀ d e, Keeps S (ul d e)) (d w) :
    Keeps S (unitLikeStructI fe r ul d w) := by
  vcgen [unitLikeStructI, unitLikeFieldsI_keeps h hul]

theorem unitLikeLoopI_keeps (n d T) : Keeps S (unitLikeLoopI fe r n d T) := by
  induction n generalizing d T with
  | zero => vcgen [unitLikeLoopI.eq_def]
  | succ n ih => vcgen [unitLikeLoopI.eq_def, h.whnf, inst1M, ih, unitLikeStructI_keeps h ih]

theorem structUnitCertI_keeps (d a b) : Keeps S (structUnitCertI fe r d a b) := by
  vcgen [structUnitCertI, h.infer, h.whnf, h.defeq, unitLikeLoopI_keeps h]

theorem etaCertI_keeps (d ty body b) : Keeps S (etaCertI mode r d ty body b) := by
  vcgen [etaCertI, h.infer, h.whnf, h.defeq, inst1M]

theorem formerSortLoopI_keeps (d n e) : Keeps S (formerSortLoopI r d n e) := by
  induction n generalizing d e <;> vcgen [formerSortLoopI.eq_def, h.whnf, inst1M, *]

theorem formerNeverZeroI_keeps (cvT caps us) : Keeps S (formerNeverZeroI r cvT caps us) := by
  vcgen [formerNeverZeroI, instLevelParamsM, formerSortLoopI_keeps h]

theorem iotaCase3I_keeps (find? isK induct us) : Keeps S (iotaCase3I r find? isK induct us) := by
  vcgen [iotaCase3I, formerNeverZeroI_keeps h]

theorem majorToCtorI_keeps (d n isK rules major) :
    Keeps S (majorToCtorI mode fe r d n isK rules major) := by
  vcgen [majorToCtorI, h.infer, h.whnf, h.defeq, certAtI, proofIrrelI_keeps h, projNodesI_keeps S,
    mkAppNM]

theorem prepareMajorI_keeps (d n isK rules major) :
    Keeps S (prepareMajorI mode fe r d n isK rules major) := by
  vcgen [prepareMajorI, h.whnf, majorToCtorI_keeps h, majorIsProofI_keeps h, litToCtorIfNatI_keeps S]

omit h in
theorem pinArgsI_keeps (S lps us args t ps) : Keeps S (pinArgsI lps us args t ps) := by
  induction ps <;> vcgen [pinArgsI.eq_def, instLevelParamsM, instSpineM, *]

theorem iotaRecI_keeps (d c us cv mI rP isK rules e args) :
    Keeps S (iotaRecI mode fe r d c us cv mI rP isK rules e args) := by
  vcgen [iotaRecI, prepareMajorI_keeps h, certAtI, substLevelTreesM, iotaCase3I_keeps h,
    isEquivListLM_keeps S, pinArgsI_keeps S, defEqListI_keeps h, constTyAtM_keeps S,
    iotaCertsFullI_keeps h, iotaIndexOkI_keeps h, ruleBodyAtM_keeps S, markHypsM_keeps S,
    instLevelParamsM]

theorem iotaRecAtI_keeps (d e) : Keeps S (iotaRecAtI mode fe r d e) := by
  vcgen [iotaRecAtI, iotaRecI_keeps h]

/-! ### Loops -/

theorem rescueInLoopI_keeps (d n isK rules major) :
    Keeps S (rescueInLoopI mode fe r d n isK rules major) := by
  vcgen [rescueInLoopI, unspecM_keeps S, outsideM, inBodyM, modifyLoops, majorToCtorI_keeps h] <;> assumption

theorem prepareInLoopI_keeps (d n isK rules major) :
    Keeps S (prepareInLoopI mode fe r d n isK rules major) := by
  vcgen [prepareInLoopI, openMajorView, h.whnfIn, litToCtorIfNatI_keeps S, rescueInLoopI_keeps h,
    unspecM_keeps S, outsideM, inBodyM, modifyLoops, majorIsProofI_keeps h] <;> assumption

theorem iotaInLoopI_keeps (d c us cv mI rP isK rules e args) :
    Keeps S (iotaInLoopI mode fe r d c us cv mI rP isK rules e args) := by
  vcgen [iotaInLoopI, prepareInLoopI_keeps h, ruleBodyAtM_keeps S, markHypsM_keeps S,
    unspecM_keeps S, outsideM, inBodyM, modifyLoops, iotaRecAtI_keeps h] <;> assumption

theorem iotaAtI_keeps (at' d c us cv mI rP isK rules e args) :
    Keeps S (iotaAtI mode fe r at' d c us cv mI rP isK rules e args) := by
  vcgen [iotaAtI, hasSpecsAtM, hasSpecsM, iotaInLoopI_keeps h, iotaRecI_keeps h]

theorem normBodyI_keeps (d v body) : Keeps S (normBodyI fe r d v body) := by
  vcgen [normBodyI, inBodyM, modifyLoops, h.whnfRule, specialiseM_keeps S, markStoredM_keeps S] <;> assumption

theorem normUnderLamsI_keeps (d v n ex e) : Keeps S (normUnderLamsI fe r d v n ex e) := by
  generalize hm : n + ex = m
  induction m generalizing v n ex e with
  | zero =>
    obtain ⟨rfl, rfl⟩ : n = 0 ∧ ex = 0 := by omega
    vcgen [normUnderLamsI.eq_def]
  | succ m ih =>
    unfold normUnderLamsI
    split
    · have ih (e) := ih v _ ex e (Nat.succ.inj ((Nat.succ_add _ _).symm.trans hm))
      vcgen [ih]
    · have ih (v e) := ih v 0 _ e (Nat.succ.inj hm)
      vcgen [normBodyI_keeps h, ih]
    · vcgen

theorem normRuleI_keeps (d key v n body) : Keeps S (normRuleI fe r d key v n body) := by
  vcgen [normRuleI, modifyLoops, normBodyI_keeps h, normUnderLamsI_keeps h] <;> assumption

theorem specRuleRootI_keeps (d i sr rl ex) : Keeps S (specRuleRootI fe r d i sr rl ex) := by
  vcgen [specRuleRootI, specRuleBodyM_keeps S, normRuleI_keeps h]

theorem normSpecRuleI_keeps (d i sr rl ex) : Keeps S (normSpecRuleI fe r d i sr rl ex) := by
  vcgen [normSpecRuleI, specRuleRootI_keeps h, normRuleI_keeps h]

theorem specRuleI_keeps (d i sr rl ex) : Keeps S (specRuleI fe r d i sr rl ex) := by
  vcgen [specRuleI, normSpecRuleI_keeps h, specRuleBodyM_keeps S, markFiredM_keeps S]

theorem loopRuleI_keeps (d sr major) : Keeps S (loopRuleI mode fe r d sr major) := by
  vcgen [loopRuleI, h.whnfIn, refuseBigMajorM, maxNatSizeM, prepareInLoopI_keeps h]

theorem specIotaI_keeps (d i args) : Keeps S (specIotaI mode fe r d i args) := by
  vcgen [specIotaI, loopRuleI_keeps h, specRuleI_keeps h]

theorem specStepI_keeps (d e) : Keeps S (specStepI mode fe r d e) := by
  vcgen [specStepI, specIotaI_keeps h]

theorem loopIotaI_keeps (d c us cv mI rP isK rules e pn args) :
    Keeps S (loopIotaI mode fe r d c us cv mI rP isK rules e pn args) := by
  vcgen [loopIotaI, specIotaI_keeps h, getSpecM_keeps S, markFiredM_keeps S, markEntryM_keeps S]

theorem markRuleI_keeps (d i k body ex) : Keeps S (markRuleI fe r d i k body ex) := by
  vcgen [markRuleI, normRuleI_keeps h]

theorem unfoldMarkI_keeps (d i opn args) : Keeps S (unfoldMarkI fe r d i opn args) := by
  vcgen [unfoldMarkI, markRuleI_keeps h]

theorem unfoldLoopI_keeps (d body e) : Keeps S (unfoldLoopI fe r d body e) := by
  vcgen [unfoldLoopI, unfoldMarkI_keeps h, unfoldDefinitionI_keeps S]

/-! ### `whnfCore` and `whnf` -/

theorem recEtaTeleI_keeps (k d f T) : Keeps S (recEtaTeleI mode fe r k d f T) := by
  induction k generalizing d f T <;>
    vcgen [recEtaTeleI.eq_def, iotaRecAtI_keeps h, h.infer, h.whnf, h.defeq, inst1M, abstract1M, *]

theorem recEtaCertI_keeps (d a b) : Keeps S (recEtaCertI mode fe r d a b) := by
  vcgen [recEtaCertI, h.infer, h.defeq, recEtaTeleI_keeps h]

theorem stuckIrrelI_keeps (d a b) : Keeps S (stuckIrrelI mode fe r d a b) := by
  vcgen [stuckIrrelI, recEtaCertI_keeps h, structEtaCertI_keeps h, structUnitCertI_keeps h,
    proofIrrelI_keeps h]

omit h in
theorem betaPeelI_keeps (S d opn t s args i) : Keeps S (betaPeelI d opn t s args i) := by
  fun_induction betaPeelI d opn t s args i <;> vcgen [*]

theorem whnfAppI_keeps (d at' opn v args i) : Keeps S (whnfAppI mode fe r d at' opn v args i) := by
  generalize hn : args.size - i = n
  induction n generalizing v i with
  | zero =>
    rw [whnfAppI.eq_def, dite_eq_right (by omega)]
    vcgen
  | succ n ih =>
    have ih (v) := ih v (i + 1) (by omega)
    vcgen [whnfAppI.eq_def, betaPeelI_keeps S, ifHypsM, loopIotaI_keeps h, iotaAtI_keeps h, ih]

theorem keepMajorI_keeps (d isK rules pos hd args e) : Keeps S (keepMajorI fe r d isK rules pos hd args e) := by
  vcgen [keepMajorI, h.whnfIn]

theorem whnfStuckI_keeps (d at' hd e) : Keeps S (whnfStuckI mode fe r d at' hd e) := by
  vcgen [whnfStuckI, ifHypsM, loopIotaI_keeps h, iotaAtI_keeps h, specStepI_keeps h, specHeadM,
    keepMajorI_keeps h]

theorem projInLoopI_keeps (d sn i pe) : Keeps S (projInLoopI mode fe r d sn i pe) := by
  vcgen [projInLoopI, resolveProjM, foldProjsM_keeps S, resolveProjsM_keeps S, h.whnfIn]

theorem whnfCoreStepI_keeps (at' d hd e) : Keeps S (whnfCoreStepI mode fe r at' d hd e) := by
  vcgen [whnfCoreStepI, whnfStuckI_keeps h, hasSpecsAtM, hasSpecsM, resolveHeadM_keeps S, h.whnfCore, h.whnf,
    whnfAppI_keeps h, projInLoopI_keeps h, inst1M]

theorem whnfCoreLoopI_keeps (at' d pend pendC e) :
    Keeps S (whnfCoreLoopI mode fe r at' d pend pendC e) := by
  refine whnfCoreLoopI.fixpoint_induct mode fe r at' d (fun f => ∀ p q e, Keeps S (f p q e))
    ?_ (fun f hf p q e => ?_) pend pendC e
  · exact admissible_keeps3
  · vcgen [storeChainI_keeps S, whnfCoreLookupI_keeps S, whnfCoreStepI_keeps h, hf]

theorem whnfCoreBodyI_keeps (at' d e) : Keeps S (whnfCoreBodyI mode fe r at' d e) :=
  whnfCoreLoopI_keeps h ..

theorem whnfLoopI_keeps (at' d e) : Keeps S (whnfLoopI fe r at' d e) := by
  refine whnfLoopI.fixpoint_induct fe r at' d (fun f => ∀ e, Keeps S (f e)) ?_ (fun f hf e => ?_) e
  · exact admissible_keeps1
  · vcgen [h.whnfCore, hasSpecsAtM, hasSpecsM, reduceNatI_keeps h, unfoldLoopI_keeps h,
      unfoldDefinitionI_keeps S, hf]

theorem whnfRuleLoopI_keeps (d e) : Keeps S (whnfRuleLoopI fe r d e) := by
  refine whnfRuleLoopI.fixpoint_induct fe r d (fun f => ∀ e, Keeps S (f e)) ?_ (fun f hf e => ?_) e
  · exact admissible_keeps1
  · vcgen [h.whnfCore, unfoldLoopI_keeps h, hf]

theorem whnfEnterI_keeps (d e) : Keeps S (whnfEnterI fe r d e) := by
  vcgen [whnfEnterI, hasSpecsM, enterLoopM, whnfBodyI, whnfLoopI_keeps h]

theorem whnfTopI_keeps (d e) : Keeps S (whnfTopI fe r d e) := by
  vcgen [whnfTopI, hasSpecsM, unspecM_keeps S, whnfBodyI, whnfLoopI_keeps h, whnfEnterI_keeps h]

/-! ### Inference -/

theorem defeqArgI_keeps (d a ta ty) : Keeps S (defeqArgI r d a ta ty) := by
  vcgen [defeqArgI, h.defeq, h.defeqE]

theorem inferSpineI_keeps (io d ty acc args) : Keeps S (inferSpineI r io d ty acc args) := by
  induction args generalizing ty acc <;>
    vcgen [inferSpineI.eq_def, instListRevM, h.infer, h.whnf, defeqArgI_keeps h, *]

theorem inferSpineIOI_keeps (d ty acc args) : Keeps S (inferSpineIOI r d ty acc args) := by
  induction args generalizing ty acc <;> vcgen [inferSpineIOI.eq_def, instListRevM, h.whnf, *]

theorem ensureSortI_keeps (d e) : Keeps S (ensureSortI r d e) := by
  vcgen [ensureSortI, h.whnf]

theorem checkGuardRowsI_keeps (u rows) : Keeps S (checkGuardRowsI r u rows) := by
  induction rows <;> vcgen [checkGuardRowsI.eq_def, h.infer, h.whnf, *]

theorem projGuardSortI_keeps (cvT caps us) : Keeps S (projGuardSortI r cvT caps us) := by
  vcgen [projGuardSortI, instLevelParamsM, formerSortLoopI_keeps h]

theorem checkProjRowsI_keeps (entry us u) : Keeps S (checkProjRowsI fe r entry us u) := by
  vcgen [checkProjRowsI, constTyAtM_keeps S, checkGuardRowsI_keeps h]

theorem checkProjGuardI_keeps (entry us) : Keeps S (checkProjGuardI fe r entry us) := by
  vcgen [checkProjGuardI, projGuardSortI_keeps h, checkProjRowsI_keeps h]

omit h in
theorem inferLamsOutI_keeps (S d stk k e) : Keeps S (inferLamsOutI d stk k e) := by
  induction stk generalizing k e <;> vcgen [inferLamsOutI.eq_def, abstractRangeM, *]

omit h in
theorem inferPisOutI_keeps (S us v) : Keeps S (inferPisOutI us v) := by
  induction us generalizing v <;> vcgen [inferPisOutI.eq_def, *]

theorem inferLamsLeafI_keeps (io d t k fvs stk) : Keeps S (inferLamsLeafI r io d t k fvs stk) := by
  vcgen [inferLamsLeafI, instListRevM, h.infer, abstractRangeM, inferLamsOutI_keeps S]

theorem inferLamsI_keeps (io d n t k fvs stk) : Keeps S (inferLamsI r io d n t k fvs stk) := by
  induction n generalizing t k fvs stk <;>
    vcgen [inferLamsI.eq_def, instListRevM, h.infer, h.whnf, inferLamsLeafI_keeps h, *]

theorem inferPisLeafI_keeps (io d t k fvs stk) : Keeps S (inferPisLeafI r io d t k fvs stk) := by
  vcgen [inferPisLeafI, instListRevM, h.infer, h.whnf, inferPisOutI_keeps S]

theorem inferPisI_keeps (io d n t k fvs stk) : Keeps S (inferPisI r io d n t k fvs stk) := by
  induction n generalizing t k fvs stk <;>
    vcgen [inferPisI.eq_def, instListRevM, h.infer, h.whnf, inferPisLeafI_keeps h, *]

theorem inferBodyI_keeps (io d e) : Keeps S (inferBodyI fe r io d e) := by
  vcgen [inferBodyI, constTyAtM_keeps S, maxNatSizeM, h.infer, h.whnf, h.defeq, peelFuelM,
    inferPisI_keeps h, inferLamsI_keeps h, inferSpineI_keeps h, checkProjGuardI_keeps h,
    ensureSortI_keeps h, inst1M]

theorem inferBodyIOI_keeps (d e) : Keeps S (inferBodyIOI fe r d e) := by
  vcgen [inferBodyIOI, h.infer, h.whnf, inferSpineIOI_keeps h, inst1M, ensureSortI_keeps h,
    abstract1M, inferBodyI_keeps h]

/-! ### Comparison -/

theorem defeqBindersInnerI_keeps (lam d a b) : Keeps S (defeqBindersInnerI mode r lam d a b) := by
  vcgen [defeqBindersInnerI, h.infer, h.defeq]

theorem defeqDomainI_keeps (d fvs a b b') : Keeps S (defeqDomainI r d fvs a b b') := by
  vcgen [defeqDomainI, instListRevM, h.defeq]

theorem defeqBindersI_keeps (lam n d fvs t₁ b₁ t₂ b₂) :
    Keeps S (defeqBindersI mode r lam n d fvs t₁ b₁ t₂ b₂) := by
  suffices H : ∀ m n, n < m → ∀ d fvs t₁ b₁ t₂ b₂,
      Keeps S (defeqBindersI mode r lam n d fvs t₁ b₁ t₂ b₂) from H _ n (Nat.lt_succ_self n) ..
  intro m
  induction m with
  | zero => exact fun n h => absurd h (Nat.not_lt_zero n)
  | succ m ih =>
    intro n hn d fvs t₁ b₁ t₂ b₂
    unfold defeqBindersI
    vcgen [instListRevM, defeqDomainI_keeps h, defeqBindersInnerI_keeps h, ih] <;> omega

theorem quickDefEqI_keeps (d a b) : Keeps S (quickDefEqI mode r d a b) := by
  vcgen [quickDefEqI, isEquivLM_keeps S, defeqBindersI_keeps h]

theorem defeqOffsetI_keeps (d a b) : Keeps S (defeqOffsetI r d a b) := by
  vcgen [defeqOffsetI, h.defeq]

theorem tryUnfoldProjAppI_keeps (d e) : Keeps S (tryUnfoldProjAppI r d e) := by
  vcgen [tryUnfoldProjAppI, h.whnfCore]

theorem deltaQuickI_keeps (d a b) : Keeps S (deltaQuickI mode r d a b) := by
  vcgen [deltaQuickI, quickDefEqI_keeps h]

theorem lazyDeltaStepI_keeps (d a b) : Keeps S (lazyDeltaStepI mode fe r d a b) := by
  vcgen [lazyDeltaStepI, deltaQuickI_keeps h, tryUnfoldProjAppI_keeps h, unfoldDefinitionI_keeps S,
    h.whnfCore, defeqSpineI_keeps h]

theorem lazyDeltaReductionI_keeps (d a b) :
    Keeps S (lazyDeltaReductionI mode fe eager r d a b) := by
  refine lazyDeltaReductionI.fixpoint_induct mode fe eager r d (fun f => ∀ a b, Keeps S (f a b))
    ?_ (fun f hf a b => ?_) a b
  · exact admissible_keeps2
  · vcgen [defeqOffsetI_keeps h, reduceNatI_keeps h, h.defeq, lazyDeltaStepI_keeps h, hf]

theorem lazyDeltaProjReductionI_keeps (d sn i a b) :
    Keeps S (lazyDeltaProjReductionI mode fe r d sn i a b) := by
  refine lazyDeltaProjReductionI.fixpoint_induct mode fe r d sn i (fun f => ∀ a b, Keeps S (f a b))
    ?_ (fun f hf a b => ?_) a b
  · exact admissible_keeps2
  · vcgen [h.defeq, lazyDeltaStepI_keeps h, hf]

theorem defeqProjPairI_keeps (d a b) : Keeps S (defeqProjPairI mode fe r d a b) := by
  vcgen [defeqProjPairI, lazyDeltaProjReductionI_keeps h]

theorem defeqStuckI_keeps (d a b) : Keeps S (defeqStuckI mode fe r d a b) := by
  vcgen [defeqStuckI, stuckIrrelI_keeps h, isEquivListLM_keeps S, h.defeq, defEqListI_keeps h,
    etaCertI_keeps h]

theorem defeqLazyI_keeps (d a b) : Keeps S (defeqLazyI mode fe eager r d a b) := by
  vcgen [defeqLazyI, quickDefEqI_keeps h, propIrrelI_keeps h, h.whnfCore, h.defeq,
    lazyDeltaReductionI_keeps h, defeqProjPairI_keeps h, defeqStuckI_keeps h]

theorem defeqBodyI_keeps (d a b) : Keeps S (defeqBodyI mode fe eager r d a b) := by
  vcgen [defeqBodyI, h.whnf, defeqLazyI_keeps h]

end ConLeche.Cached
