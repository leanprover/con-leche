module

public import ConLeche.Verify.Inductives.GenRecCons
public import ConLeche.Kernel.Inductives.IotaEq
public import ConLeche.Verify.Inductives.ClassGenReadFacts
import ConLeche.Verify.Denote.TeleOpen
import ConLeche.Verify.Denote.IndFrame
import ConLeche.Verify.Subst
import ConLeche.Verify.Inductives.DirectGen
import ConLeche.Verify.Rules.InferBridge
import ConLeche.Verify.InferLemmas

public section

/-!
# Model-free facts of the generated stage's run: the classes' constructors (Gen bulk phase 2)

The generator's constructors of a class are the class major's constructors, one run each
(`classesCtors_run`, `classCtorsOf_run`): the counts agree (`GenRecRun.ctors_length`), the
generator's `j`-th constructor is the major's `j`-th (`GenRecRun.ctor_at`), so their names agree
(`GenRecRun.ctor_names`).  A rule's constructor count of levels at a plain firing is trivial; at
a nested firing it is the major's level count (`GenRecRun.rule_fire_lvls`).
-/

namespace ConLeche

variable {mode : CheckMode} {fe₁ : FEnv} {env₁ envC : Env} {p : BlockShape} {nb : Bool}
  {pos : NestState} {block : List ConstantInfo}
  {out : List (ConstantVal × TargetMajor × List Expr)}

/-- The generator's classes are the run's classes. -/
theorem GenRecRun.g_cls (R : GenRecRun mode fe₁ env₁ (mkFEnv envC) p nb pos block out) :
    R.g.cls = R.Ms := rfl

/-- The generator's constructors are the run's. -/
theorem GenRecRun.g_ctors (R : GenRecRun mode fe₁ env₁ (mkFEnv envC) p nb pos block out) :
    R.g.ctors = R.ctors := rfl

/-- **Class `cls`'s constructors, one run each**: below the run's classes, the generator's
constructor list of the class has the major's length and its `j`-th entry is the major's `j`-th,
read by `classCtorOf`. -/
theorem GenRecRun.ctors_at (R : GenRecRun mode fe₁ env₁ (mkFEnv envC) p nb pos block out)
    {cls : Nat} {M : TargetMajor} (hM : R.Ms[cls]? = some M) :
    (R.g.ctors.getD cls []).length = M.ctors.length ∧
    ∀ (j : Nat) (ctor : ConstantVal × Nat), M.ctors[j]? = some ctor →
      ∃ x, (R.g.ctors.getD cls [])[j]? = some x ∧
        Nonempty (ClassCtorRun mode envC p (p.formers.map (·.type)) R.rd R.Ms cls ctor x) := by
  obtain ⟨-, hall⟩ := classesCtors_run R.hctors
  obtain ⟨xs, hxs, hrun⟩ := hall cls M hM
  rw [Nat.zero_add] at hrun
  have hg : R.g.ctors.getD cls [] = xs := by
    rw [R.g_ctors, List.getD_eq_getElem?_getD, hxs, Option.getD_some]
  rw [hg]
  exact classCtorsOf_run hrun

/-- **The generator's constructor count of a class is its major's.** -/
theorem GenRecRun.ctors_length (R : GenRecRun mode fe₁ env₁ (mkFEnv envC) p nb pos block out)
    (cls : Nat) : (R.g.ctors.getD cls []).length = (R.g.cls.getD cls default).ctors.length := by
  obtain ⟨hlen, -⟩ := classesCtors_run R.hctors
  by_cases hc : cls < R.Ms.length
  · have hM : R.Ms[cls]? = some R.Ms[cls] := List.getElem?_eq_getElem hc
    have hc' : R.g.cls.getD cls default = R.Ms[cls] := by
      rw [R.g_cls, List.getD_eq_getElem?_getD, hM, Option.getD_some]
    rw [hc']
    exact (R.ctors_at hM).1
  · have h1 : R.g.ctors.getD cls [] = [] := by
      rw [R.g_ctors, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    have h2 : R.g.cls.getD cls default = default := by
      rw [R.g_cls, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    rw [h1, h2]; rfl

/-- **The generator's `j`-th constructor of a class is the major's `j`-th**, with its run. -/
theorem GenRecRun.ctor_at (R : GenRecRun mode fe₁ env₁ (mkFEnv envC) p nb pos block out)
    {cls j : Nat} {x : ClassCtor} (hx : (R.g.ctors.getD cls [])[j]? = some x) :
    ∃ ctor, (R.g.cls.getD cls default).ctors[j]? = some ctor ∧ x.cv = ctor.1 ∧ x.nF = ctor.2 ∧
      Nonempty (ClassCtorRun mode envC p (p.formers.map (·.type)) R.rd R.Ms cls ctor x) := by
  obtain ⟨hlen, -⟩ := classesCtors_run R.hctors
  have hc : cls < R.Ms.length := by
    refine Nat.lt_of_not_le fun hc => ?_
    rw [R.g_ctors, List.getD_eq_getElem?_getD, List.getElem?_eq_none (l := R.ctors) (i := cls) (by omega)] at hx
    exact nomatch hx
  have hM : R.Ms[cls]? = some R.Ms[cls] := List.getElem?_eq_getElem hc
  obtain ⟨hl, hall⟩ := R.ctors_at hM
  have hj : j < R.Ms[cls].ctors.length := by
    rw [← hl]; exact (List.getElem?_eq_some_iff.mp hx).1
  obtain ⟨x', hx', ⟨CR⟩⟩ := hall j _ (List.getElem?_eq_getElem hj)
  rw [hx] at hx'
  obtain rfl := Option.some.inj hx'
  have hcls : R.g.cls.getD cls default = R.Ms[cls] := by
    rw [R.g_cls, List.getD_eq_getElem?_getD, hM, Option.getD_some]
  refine ⟨_, by rw [hcls]; exact List.getElem?_eq_getElem hj, ?_, ?_, ⟨CR⟩⟩
  · rw [CR.hx]
  · rw [CR.hx]

/-- **The generator's constructor names of a class are its major's.** -/
theorem GenRecRun.ctor_names (R : GenRecRun mode fe₁ env₁ (mkFEnv envC) p nb pos block out)
    (cls : Nat) :
    (R.g.ctors.getD cls []).map (·.cv.name) = (R.g.cls.getD cls default).ctors.map (·.1.name) := by
  refine List.ext_getElem? fun j => ?_
  rw [List.getElem?_map, List.getElem?_map]
  cases hx : (R.g.ctors.getD cls [])[j]? with
  | some x =>
    obtain ⟨ctor, hc, hcv, -⟩ := R.ctor_at hx
    rw [hc]; simp [hcv]
  | none =>
    have hl := R.ctors_length cls
    have : (R.g.cls.getD cls default).ctors[j]? = none := by
      rw [List.getElem?_eq_none_iff] at hx ⊢; omega
    rw [this]; rfl

/-- **The constructors' names of a class are distinct** where its major's are. -/
theorem GenRecRun.ctor_names_nodup (R : GenRecRun mode fe₁ env₁ (mkFEnv envC) p nb pos block out)
    {cls : Nat} (h : ((R.g.cls.getD cls default).ctors.map (·.1.name)).Nodup) :
    ((R.g.ctors.getD cls []).map (·.cv.name)).Nodup := by
  rw [R.ctor_names]; exact h

/-- **A rule's firing levels number the constructor's level parameters**: at a member major the
rule fires `.plain` (any count), at an outside major `.nested` at the major's levels, whose count
is the constructor's level parameters' where that is the major's. -/
theorem recFireLevelCount_generated {rP : Nat} {M : TargetMajor} {rhss : List Expr}
    {rl : RecRule} (hrl : rl ∈ generatedRules rP M rhss) {cvjLps : List Name}
    (hl : M.member = none → M.lvls.length = cvjLps.length) :
    recFireLevelCount rl cvjLps = cvjLps.length := by
  unfold generatedRules at hrl
  cases hm : M.member with
  | some _ =>
    rw [hm] at hrl
    have hsum : ∀ {cs : List (ConstantVal × Nat)} {rs : List Expr} {r : RecRule},
        r ∈ sumRules cs rs → r.fire = .plain := by
      intro cs
      induction cs with
      | nil => intro rs r h; simp [sumRules] at h
      | cons c cs ih =>
        intro rs r h
        cases rs with
        | nil => simp [sumRules] at h
        | cons r0 rs =>
          simp only [sumRules, List.mem_cons] at h
          rcases h with rfl | h
          · rfl
          · exact ih h
    simp [recFireLevelCount, hsum hrl]
  | none =>
    rw [hm] at hrl
    simp only [List.mem_map] at hrl
    obtain ⟨r0, -, rfl⟩ := hrl
    simp [recFireLevelCount, auxRuleFire, hl hm]

/-! ## The stored type's motive level (moved from `Model/Inductives/StreamRecsSem.lean`, model-free) -/

/-- A type whose `piResult` is a sort ends in it after its `∀`-binders. -/
private theorem endsInSort_of_piResult {u : Level} :
    ∀ (e : Expr), e.piResult = .sort u → ∃ j, ConLeche.EndsInSort j u e
  | .forallE _ b, h => by
    obtain ⟨j, hj⟩ := endsInSort_of_piResult b (by simpa only [Expr.piResult] using h)
    exact ⟨j + 1, hj⟩
  | .sort v, h => ⟨0, by simpa only [Expr.piResult, ConLeche.EndsInSort] using h⟩
  | .bvar _, h | .fvar _ _, h | .const _ _, h | .app _ _, h | .lam _ _, h | .letE _ _ _, h
  | .lit _, h | .proj _ _ _, h => by simp [Expr.piResult] at h

/-- **An opened binder keeps its domain's shape**: the `p`-th variable of an opening is
annotated with a type ending in `Sort u` after `j` binders when the stripped domain is. -/
private theorem openPis_dom_endsInSort {u : Level} {j : Nat} :
    ∀ (n : Nat) {e : Expr} {d : Nat} {fvs : List Expr} {o : Expr} {bs : List Expr} {b : Expr},
      openPisAtFvars n e d = some (fvs, o) → e.stripPis n = some (bs, b) →
      ∀ p, p < n → ConLeche.EndsInSort j u (bs.getD p default) →
      ∃ ty, fvs[p]? = some (.fvar (d + p) ty) ∧ ConLeche.EndsInSort j u ty
  | 0, _, _, _, _, _, _, _, _, _, hp, _ => absurd hp (Nat.not_lt_zero _)
  | n + 1, e, d, fvs, o, bs, b, hop, hst, p, hp, hE => by
    match e, hop, hst with
    | .forallE dom body, hop, hst =>
      simp only [openPisAtFvars] at hop
      split at hop
      · next fvs' o' hop' =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hop
        obtain ⟨rfl, rfl⟩ := hop
        simp only [Expr.stripPis, Option.map_eq_some_iff] at hst
        obtain ⟨⟨bs', b'⟩, hst', heq⟩ := hst
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        cases p with
        | zero => exact ⟨dom, by simp, by simpa using hE⟩
        | succ p =>
          have hsome := Expr.stripPis_instantiate1_isSome (v := .fvar d dom) n (e := body) 0
            (by rw [hst']; rfl)
          obtain ⟨⟨bs'', b''⟩, hst''⟩ := Option.isSome_iff_exists.mp hsome
          obtain ⟨-, hbs⟩ := Expr.stripPis_instantiate1_eq (v := .fvar d dom) n 0 hst' hst''
          have hl' : bs'.length = n := Expr.stripPis_length n hst'
          have hl'' : bs''.length = n := Expr.stripPis_length n hst''
          obtain ⟨x, hx⟩ : ∃ x, bs'[p]? = some x :=
            ⟨bs'[p]'(by omega), List.getElem?_eq_getElem (by omega)⟩
          obtain ⟨x', hx'⟩ : ∃ x', bs''[p]? = some x' :=
            ⟨bs''[p]'(by omega), List.getElem?_eq_getElem (by omega)⟩
          have hxx := hbs p x x' hx hx'
          have hEx : ConLeche.EndsInSort j u x := by
            simpa [List.getD, hx] using hE
          have hEx' : ConLeche.EndsInSort j u (bs''.getD p default) := by
            rw [List.getD, hx', Option.getD_some, hxx]
            exact ConLeche.EndsInSort.instantiate1' j _ hEx
          obtain ⟨ty, h1, h2⟩ := openPis_dom_endsInSort n hop' hst'' p (by omega) hEx'
          exact ⟨ty, by rw [List.getElem?_cons_succ, h1, Nat.add_assoc, Nat.add_comm 1 p], h2⟩
      · exact nomatch hop

/-- **The stored conclusion infers to the motive's sort** (`motiveLevel?`): a type inferred
at the empty context, opened `n + 1` binders deep, whose conclusion applies a rule-prefix
binder of type `∀ …, Sort u`, has its opened conclusion inferred to `Sort u`. -/
theorem storedMotive_sort {envK : Env} {S st : Expr} {n rP : Nat}
    {fvs : List Expr} {o : Expr} {pre idx : List Expr} {rest body : Expr} {u : Level}
    (hinf : inferTypeCore .verified false envK 0 S = .ok st)
    (hop : openPisAtFvars (n + 1) S 0 = some (fvs, o)) (hrP : rP ≤ n)
    (hpre : S.stripPis rP = some (pre, rest))
    (hidx : rest.stripPis (n - rP + 1) = some (idx, body))
    (hml : ConLeche.motiveLevel? pre (n - rP) body = some u) :
    inferTypeCore .verified false envK (n + 1) o = .ok (.sort u) ∧
      ensureSortCore .verified false envK (n + 1) (.sort u) = .ok u := by
  have hall := ConLeche.stripPis_append rP hpre hidx
  rw [show rP + (n - rP + 1) = n + 1 by omega] at hall
  have ho := ConLeche.Verify.openPisAtFvars_instSeq (n + 1) hop hall
  rw [Nat.add_sub_cancel] at ho
  have hpl : pre.length = rP := Expr.stripPis_length rP hpre
  unfold ConLeche.motiveLevel? at hml
  split at hml
  · next k hk =>
    split at hml
    · next hcond =>
      split at hml
      · next v hv =>
        obtain rfl := Option.some.inj hml
        rw [hpl] at hcond hv
        have hp : rP - 1 - (k - (n - rP + 1)) = n - k := by omega
        rw [hp] at hv
        obtain ⟨j, hE⟩ := endsInSort_of_piResult _ hv
        have hE' : ConLeche.EndsInSort j v ((pre ++ idx).getD (n - k) default) := by
          rw [List.getD, List.getElem?_append_left (by omega), ← List.getD]; exact hE
        obtain ⟨ty, hty, hEty⟩ := openPis_dom_endsInSort (n + 1) hop hall (n - k) (by omega) hE'
        rw [Nat.zero_add] at hty
        have hfl : fvs.length = n + 1 := ConLeche.Verify.openPisAtFvars_length _ hop
        have hcl : ∀ a ∈ fvs, a.looseBVarsBounded 0 = true := by
          intro a ha
          obtain ⟨q, hq⟩ := List.getElem?_of_mem ha
          obtain ⟨t, rfl⟩ := ConLeche.openPisAtFvars_index _ _ _ hop q a hq
          rfl
        have hb := Expr.instSeq_bvar fvs n k hcl (by omega) (by omega)
        rw [hty] at hb
        have hhead : Expr.instSeq fvs n (.bvar k) = .fvar (n - k) ty := (Option.some.inj hb).symm
        rw [← Expr.mkAppN_getApp body, hk, Expr.instSeq_mkAppN, hhead] at ho
        generalize List.map (Expr.instSeq fvs n ·) body.getAppArgs = as' at ho
        subst ho
        obtain ⟨bt, w, hbt, hw⟩ := inferTypeCore_openPis_body n hop hinf
        rw [Nat.zero_add] at hbt hw
        obtain ⟨tf, htf⟩ := inferTypeCore_mkAppN_fn_inv as' hbt
        obtain ⟨-, rfl⟩ := ConLeche.Rules.inferTypeCore_fvar_inv htf
        have hlen := inferTypeCore_mkAppN_endsInSort_len as' htf hEty hbt
          (ConLeche.ensureSortCore_inv hw)
        rw [← hlen] at hEty
        obtain ⟨bsT, hbsT⟩ := ConLeche.EndsInSort.stripPis _ hEty
        obtain rfl := inferTypeCore_mkAppN_sort as' htf hbsT hbt
        obtain rfl := ensureSortCore_sort_eq hw
        exact ⟨hbt, hw⟩
      · exact nomatch hml
    · exact nomatch hml
  · exact nomatch hml

/-- **The generator's declared constructor type** (`ClassCtorRun.hD`): the generator's `j`-th
constructor of class `cls` is the major's `j`-th, its declared type the major's constructor at
the class's levels (`targetCtorAt`) instantiated at the class's parameters, its name the
major constructor's, its field count the major's. -/
theorem GenRecRun.ctor_decl (R : GenRecRun mode fe₁ env₁ (mkFEnv envC) p nb pos block out)
    {cls j : Nat} {x : ClassCtor} (hx : (R.g.ctors.getD cls [])[j]? = some x) :
    ∃ ctor, (R.g.cls.getD cls default).ctors[j]? = some ctor ∧ x.cv = ctor.1 ∧ x.nF = ctor.2 ∧
      instPisWith (R.g.cls.getD cls default).ds
        (targetCtorAt (R.g.cls.getD cls default) ctor.1) = some x.tyD := by
  obtain ⟨ctor, hc, hcv, hnF, ⟨CR⟩⟩ := R.ctor_at hx
  exact ⟨ctor, hc, hcv, hnF, CR.hD⟩

/-! ## The motive level of a type at instantiated levels -/

theorem stripPis_instLevels_eq (ks : List Name) (us : List Level) :
    ∀ (n : Nat) (e : Expr), (e.instantiateLevelParams ks us).stripPis n =
      (e.stripPis n).map fun (bs, b) =>
        (bs.map (Expr.instantiateLevelParams ks us), b.instantiateLevelParams ks us)
  | 0, _ => rfl
  | n + 1, .forallE ty b => by
    simp only [Expr.instantiateLevelParams, Expr.stripPis, stripPis_instLevels_eq ks us n b,
      Option.map_map]
    rfl
  | n + 1, .bvar _ | n + 1, .fvar _ _ | n + 1, .sort _ | n + 1, .const _ _ | n + 1, .app _ _
  | n + 1, .lam _ _ | n + 1, .letE _ _ _ | n + 1, .lit _ | n + 1, .proj _ _ _ => rfl

theorem getAppFn_instLevels (ks : List Name) (us : List Level) :
    ∀ e : Expr, (e.instantiateLevelParams ks us).getAppFn =
      e.getAppFn.instantiateLevelParams ks us
  | .app f _ => by
    simp only [Expr.instantiateLevelParams, Expr.getAppFn]; exact getAppFn_instLevels ks us f
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lam _ _ | .forallE _ _ | .letE _ _ _
  | .lit _ | .proj _ _ _ => rfl

theorem piResult_instLevels (ks : List Name) (us : List Level) :
    ∀ e : Expr, (e.instantiateLevelParams ks us).piResult =
      e.piResult.instantiateLevelParams ks us
  | .forallE _ b => by
    simp only [Expr.instantiateLevelParams, Expr.piResult]; exact piResult_instLevels ks us b
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .app _ _ | .lam _ _ | .letE _ _ _
  | .lit _ | .proj _ _ _ => rfl

/-- **`motiveLevel?` at instantiated levels** is the instantiation of the one at the stored
type. -/
theorem motiveLevel?_instLevels (ks : List Name) (us : List Level) {e : Expr} {rP k nI : Nat}
    {pre idx : List Expr} {rest body : Expr} {u : Level}
    (h1 : (e.instantiateLevelParams ks us).stripPis rP = some (pre, rest))
    (h2 : rest.stripPis k = some (idx, body)) (h3 : motiveLevel? pre nI body = some u) :
    ∃ (pre0 idx0 : List Expr) (rest0 body0 : Expr) (u0 : Level),
      e.stripPis rP = some (pre0, rest0) ∧ rest0.stripPis k = some (idx0, body0) ∧
      motiveLevel? pre0 nI body0 = some u0 ∧ u = Level.subst ks us u0 := by
  rw [stripPis_instLevels_eq] at h1
  obtain ⟨⟨pre0, rest0⟩, hs0, he⟩ := Option.map_eq_some_iff.mp h1
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  rw [stripPis_instLevels_eq] at h2
  obtain ⟨⟨idx0, body0⟩, hs1, he⟩ := Option.map_eq_some_iff.mp h2
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  unfold motiveLevel? at h3
  rw [getAppFn_instLevels] at h3
  cases hf : body0.getAppFn with
  | bvar k' =>
    rw [hf] at h3
    simp only [Expr.instantiateLevelParams, List.length_map] at h3
    split at h3
    · next hc =>
      have hget : (pre0.map (Expr.instantiateLevelParams ks us)).getD
          (pre0.length - 1 - (k' - (nI + 1))) default =
          (pre0.getD (pre0.length - 1 - (k' - (nI + 1))) default).instantiateLevelParams ks us := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases pre0[pre0.length - 1 - (k' - (nI + 1))]? <;> rfl
      rw [hget, piResult_instLevels] at h3
      cases hp : (pre0.getD (pre0.length - 1 - (k' - (nI + 1))) default).piResult with
      | sort v =>
        rw [hp] at h3
        simp only [Expr.instantiateLevelParams, Option.some.injEq] at h3
        refine ⟨pre0, idx0, rest0, body0, v, hs0, hs1, ?_, h3.symm⟩
        unfold motiveLevel?
        simp only [hf, hc, and_self, ite_true, hp]
      | bvar _ | fvar _ _ | const _ _ | app _ _ | lam _ _ | forallE _ _ | letE _ _ _ | lit _
      | proj _ _ _ => rw [hp] at h3; exact nomatch h3
    · exact nomatch h3
  | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ | forallE _ _ | letE _ _ _ | lit _
  | proj _ _ _ => rw [hf] at h3; exact nomatch h3

end ConLeche
