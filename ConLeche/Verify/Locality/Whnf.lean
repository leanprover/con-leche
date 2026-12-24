module

public import ConLeche.Verify.Locality.Rel
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.IotaReduct
import ConLeche.Verify.Inductives.NestedRead

/-!
# A run does not see an extension of the environment: head normalization and inference (task #480)
-/

@[expose] public section

namespace ConLeche.Verify

open ConLeche

variable {N : Name → Prop} {env₁ env₂ : Env} {r₂ r₁ : CoreFns}

/-- What an optional result carries. -/
abbrev ResO (N : Name → Prop) (o : Option Expr) : Prop := ∀ x, o = some x → Sc N x

theorem resO_none : ResO N none := fun _ h => nomatch h

theorem nat_of_rawNatLit {w : Expr} {n : Nat} (hw : Sc N w) (h : rawNatLit? w = some n) :
    N natName ∨ N natZeroName ∨ N natSuccName := by
  cases w with
  | lit l =>
    cases l with
    | natVal m => exact .inl hw.1
    | strVal _ => exact nomatch h
    | byteArrayVal _ => exact nomatch h
  | const c us =>
    cases us with
    | nil =>
      simp only [rawNatLit?] at h
      split at h
      · rename_i hc
        subst hc
        exact .inr (.inl hw)
      · exact nomatch h
    | cons _ _ => exact nomatch h
  | _ => exact nomatch h

theorem nat_of_rawByteLit {w : Expr} {b : ByteArray} (hw : Sc N w)
    (h : rawByteLit? w = some b) : N natName ∨ N natZeroName ∨ N natSuccName := by
  match w, h with
  | .lit (.byteArrayVal _), _ => exact .inl hw.1

/-- A byte array literal's support, alike in the two environments. -/
theorem byteLit_ext_of_raw (hx : Agree N env₁ env₂) {w : Expr} {b : ByteArray} (hw : Sc N w)
    (h : rawByteLit? w = some b) : byteLitStored env₂ = byteLitStored env₁ := by
  match w, h with
  | .lit (.byteArrayVal _), _ => exact byteLit_of_res hx hw

theorem res_natOpResult (hx : Agree N env₁ env₂) {c : Name} {a b : Nat} {x : Expr} (hs : N c)
    (hn : N natName ∨ N natZeroName ∨ N natSuccName) (h : natOpResult c a b = some x) :
    Sc N x := by
  rcases natOpResult_cases h with ⟨n, rfl⟩ | ⟨hc, hb⟩
  · exact hx.natLit hn n
  · obtain ⟨ht, hfa⟩ := hx.bool (by rcases hc with rfl | rfl; exact .inl hs; exact .inr hs)
    rcases hb with rfl | rfl
    · exact ht
    · exact hfa

theorem projGuardRows_ext (hx : Agree N env₁ env₂) {entry : ProjEntry}
    (hc : N entry.ctor) (us : List Level) :
    projGuardRows env₂.find? entry us = projGuardRows env₁.find? entry us := by
  unfold projGuardRows
  rw [hx.find hc]

/-- What an opening leaves resolves. -/
theorem res_openPisAtFvars_body : ∀ (n : Nat) {e : Expr} (i : Nat) {fvs : List Expr} {b : Expr},
    Sc N e → openPisAtFvars n e i = some (fvs, b) → Sc N b
  | 0, _, _, _, _, he, h => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]; exact he
  | n + 1, e, i, fvs, b, he, h => by
    cases e with
    | forallE dom body =>
      obtain ⟨hd, hb⟩ := res_forall.mp he
      simp only [openPisAtFvars] at h
      split at h
      · rename_i fvs' e' heq
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact res_openPisAtFvars_body n (i + 1) (res_open hd hb) heq
      · exact nomatch h
    | _ => simp [openPisAtFvars] at h

/-- The rows of the field loop resolve. -/
theorem res_projGuardRowsGo : ∀ (k : Nat) {d : Nat} {r : Expr} {rows : List (Nat × Expr)},
    Sc N r → projGuardRowsGo k d r = some rows → ∀ row ∈ rows, Sc N row.2
  | 0, d, .forallE dom body, rows, he, h => by
    obtain ⟨hd, -⟩ := res_forall.mp he
    simp only [projGuardRowsGo, Option.some.injEq] at h
    subst h
    intro row hrow
    rcases List.mem_singleton.mp hrow with rfl
    exact hd
  | k + 1, d, .forallE dom body, rows, he, h => by
    obtain ⟨hd, hb⟩ := res_forall.mp he
    simp only [projGuardRowsGo] at h
    split at h
    · revert h
      cases hrec : projGuardRowsGo k (d + 1) (body.instantiate1 (.fvar d dom)) with
      | none => intro h; exact nomatch h
      | some rows' =>
        intro h
        simp only [Option.some.injEq] at h
        subst h
        intro row hrow
        rcases List.mem_cons.mp hrow with rfl | hrow
        · exact hd
        · exact res_projGuardRowsGo k (res_open hd hb) hrec row hrow
    · exact res_projGuardRowsGo k hb h
  | 0, _, .bvar _, _, _, h | 0, _, .fvar .., _, _, h | 0, _, .sort _, _, _, h
  | 0, _, .const .., _, _, h | 0, _, .app .., _, _, h | 0, _, .lam .., _, _, h
  | 0, _, .letE .., _, _, h | 0, _, .lit _, _, _, h | 0, _, .proj .., _, _, h
  | _ + 1, _, .bvar _, _, _, h | _ + 1, _, .fvar .., _, _, h | _ + 1, _, .sort _, _, _, h
  | _ + 1, _, .const .., _, _, h | _ + 1, _, .app .., _, _, h | _ + 1, _, .lam .., _, _, h
  | _ + 1, _, .letE .., _, _, h | _ + 1, _, .lit _, _, _, h | _ + 1, _, .proj .., _, _, h => by
    simp [projGuardRowsGo] at h

theorem res_projGuardRows (hx : Agree N env₁ env₂) {entry : ProjEntry} {us : List Level}
    (hN : N entry.ctor) {rows : List (Nat × Expr)} (h : projGuardRows env₁.find? entry us = some rows) :
    ∀ row ∈ rows, Sc N row.2 := by
  unfold projGuardRows at h
  cases hc : env₁.find? entry.ctor with
  | none => rw [hc] at h; exact nomatch h
  | some ci =>
    rw [hc] at h
    dsimp only at h
    split at h
    · rename_i fvs r heq
      have hty := res_inst ci.toConstantVal.levelParams us (hx.type hN hc)
      exact res_projGuardRowsGo _ (res_openPisAtFvars_body _ 0 hty heq) h
    · exact nomatch h

/-- A rule's comparands at resolved arguments. -/
theorem res_recFireComparands {rl : RecRule} (hrw : ∀ lvls pins, RecRule.fire rl = .nested lvls pins →
      ∀ p ∈ pins, Sc N p) {cnP rP : Nat} {lps : List Name} {us : List Level}
    {cvjLps : List Name} {args : List Expr} (hargs : ∀ a ∈ args, Sc N a) :
    ∀ a ∈ (recFireComparands rl cnP lps us cvjLps args rP).2, Sc N a := by
  unfold recFireComparands
  cases hf : RecRule.fire rl with
  | nested lvls pins =>
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    exact res_instSpine _ (res_inst _ _ (hrw lvls pins hf p hp)) (res_take hargs _)
  | plain => exact res_take hargs _
  | levels lvls => exact res_take hargs _

/-- A body under binders. -/
theorem res_lamBody : ∀ (n : Nat) {e : Expr}, Sc N e → Sc N (Expr.lamBody n e)
  | 0, _, h => h
  | n + 1, .lam _ b, h => res_lamBody n (e := b) h.2
  | _ + 1, .bvar _, h | _ + 1, .fvar _ _, h | _ + 1, .sort _, h | _ + 1, .const _ _, h
  | _ + 1, .app _ _, h | _ + 1, .forallE _ _, h | _ + 1, .letE _ _ _, h | _ + 1, .lit _, h
  | _ + 1, .proj _ _ _, h => h

section Bodies

variable (K : KR N r₂ r₁) (d : Nat) (hx : Agree N env₁ env₂)
include K hx

theorem majorToCtor_rel (cfg : CoreConfig) (name : Name) (isK : Bool) {rules : List RecRule}
    {major : Expr} (hrc : ∀ rl ∈ rules, N rl.ctor)
    (hm : Sc N major) :
    Rel (Sc N) (majorToCtor cfg r₂ env₂ d name isK rules major)
      (majorToCtor cfg r₁ env₁ d name isK rules major) := by
  unfold majorToCtor
  rw [isCtorApp_ext hx hm]
  refine Rel.ite (fun _ => Rel.ok hm) fun _ => ?_
  cases rules with
  | nil => exact Rel.ok hm
  | cons rl rest =>
    cases rest with
    | cons _ _ => exact Rel.ok hm
    | nil =>
      dsimp only
      have hs := hrc rl List.mem_cons_self
      rw [hx.find hs]
      cases hf : env₁.find? rl.ctor with
      | none => exact Rel.ok hm
      | some ci =>
        cases ci with
        | ctorInfo cvj cnP cnF T =>
          dsimp only
          have hT := hx.family hs hf
          rw [hx.find hT]
          cases hfT : env₁.find? T with
          | none => exact Rel.ok hm
          | some ci' =>
            cases ci' with
            | indInfo cvT caps =>
              dsimp only
              refine Rel.ite (fun _ => ?_) fun _ => ?_
              · -- K
                refine Rel.bind (K.inferIO d hm) fun ti hti =>
                  Rel.bind (K.whnf d hti) fun tmaj htm => ?_
                cases hfa : tmaj.getAppFn with
                | const T' ust =>
                  dsimp only
                  refine Rel.ite (fun _ => Rel.ite (fun _ => ?_) fun _ => Rel.ok hm)
                    fun _ => Rel.ok hm
                  have hfab : Sc N (Expr.mkAppN (.const rl.ctor ust)
                      (tmaj.getAppArgs.take cnP)) :=
                    res_mkAppN (res_const.mpr hs) (res_take (res_getAppArgs htm) _)
                  refine Rel.ite (fun _ => ?_) fun _ => Rel.ok hm
                  refine Rel.bind (K.inferIO d hfab) fun tf htf =>
                    Rel.bind (K.defeq d htm htf) fun v _ => ?_
                  refine Rel.iteB v (fun _ => ?_) fun _ => Rel.ok hm
                  refine Rel.bind (Q := TT) (Rel.ite (fun _ => proofIrrel_rel K d hfab hm)
                    fun _ => Rel.ok trivial) fun v' _ => ?_
                  exact Rel.iteB v' (fun _ => Rel.ok hfab) fun _ => Rel.ok hm
                | _ => exact Rel.ok hm
              rw [hx.table hT]
              cases he : etaRescueTable? (env₁.findTable? T) rl.ctor cvj cvT caps with
              | some tbl =>
                -- η
                dsimp only
                obtain ⟨-, -, hec, -⟩ := etaRescueTable?_inv he
                refine Rel.bind (K.inferIO d hm) fun ti hti =>
                  Rel.bind (K.whnf d hti) fun tmaj htm => ?_
                cases hfa : tmaj.getAppFn with
                | const T' ust =>
                  dsimp only
                  refine Rel.ite (fun _ => ?_) fun _ => Rel.ok hm
                  have hfab : Sc N (Expr.mkAppN (.const tbl.ctor ust)
                      (etaFabArgsE T tmaj.getAppArgs major tbl.numFields)) := by
                    refine res_mkAppN (res_const.mpr (by rw [hec]; exact hs)) fun a ha => ?_
                    rcases List.mem_append.mp ha with ha | ha
                    · exact res_getAppArgs htm a ha
                    · exact res_etaProjs hT hm _ a ha
                  exact Rel.ite (fun _ => Rel.ok hfab) fun _ => Rel.ok hm
                | _ => exact Rel.ok hm
              | none => exact Rel.ok hm
            | _ => exact Rel.ok hm
        | _ => exact Rel.ok hm

/-- The non-K major's tail, past the rescue on the major as found. -/
theorem prepareTail_rel (cfg : CoreConfig) (name : Name) (isK : Bool) {rules : List RecRule}
    {mE : Expr} (hrc : ∀ rl ∈ rules, N rl.ctor)
    (hmE : Sc N mE) :
    Rel (Sc N)
      (if (isCtorApp env₂ mE && !mE.isNatSuccApp) = true then pure mE
        else do if ← majorIsProof r₂ env₂ d rules mE then pure mE else
        let major₀ ← r₂.whnf d mE
        majorToCtor cfg r₂ env₂ d name isK rules (← natMajorToCtor cfg env₂ major₀))
      (if (isCtorApp env₁ mE && !mE.isNatSuccApp) = true then pure mE
        else do if ← majorIsProof r₁ env₁ d rules mE then pure mE else
        let major₀ ← r₁.whnf d mE
        majorToCtor cfg r₁ env₁ d name isK rules (← natMajorToCtor cfg env₁ major₀)) := by
  rw [isCtorApp_ext hx hmE]
  refine Rel.ite (fun _ => Rel.ok hmE) fun _ => ?_
  refine Rel.bind (majorIsProof_rel K d hx hrc hmE) fun p _ => Rel.iteB p (fun _ => Rel.ok hmE) fun _ => ?_
  refine Rel.bind (K.whnf d hmE) fun m₀ hm₀ => ?_
  rw [natMajorToCtor_ext hx cfg hm₀]
  exact Rel.bind ⟨rfl, fun _ h => res_natMajorToCtor hx hm₀ h⟩ fun v hv =>
    majorToCtor_rel K d hx cfg name isK hrc hv

theorem prepareMajor_rel (cfg : CoreConfig) (name : Name) (isK : Bool) {rules : List RecRule}
    {major : Expr} (hrc : ∀ rl ∈ rules, N rl.ctor)
    (hm : Sc N major) :
    Rel (Sc N) (prepareMajor cfg r₂ env₂ d name isK rules major)
      (prepareMajor cfg r₁ env₁ d name isK rules major) := by
  unfold prepareMajor
  refine Rel.ite (fun _ => majorToCtor_rel K d hx cfg name isK hrc hm) fun _ => ?_
  exact Rel.bind (majorToCtor_rel K d hx cfg name isK hrc hm) fun mE hmE =>
    prepareTail_rel K d hx cfg name isK hrc hmE

theorem reduceNat_rel {e : Expr} (he : Sc N e) :
    Rel (ResO N) (reduceNat cfg r₂ env₂ d e) (reduceNat cfg r₁ env₁ d e) := by
  match e, he with
  | .bvar _, _ | .fvar _ _, _ | .sort _, _ | .lam _ _, _ | .forallE _ _, _
  | .letE _ _ _, _ | .lit _, _ | .proj _ _ _, _ | .const _ _, _ => exact Rel.ok resO_none
  | .app f a, he =>
    obtain ⟨hf, ha⟩ := res_app.mp he
    match f, hf with
    | .bvar _, _ | .fvar _ _, _ | .sort _, _ | .lam _ _, _ | .forallE _ _, _
    | .letE _ _ _, _ | .lit _, _ | .proj _ _ _, _ => exact Rel.ok resO_none
    | .const c us, hf =>
      match us with
      | _ :: _ => exact Rel.ok resO_none
      | [] =>
        have hc := res_const.mp hf
        simp only [reduceNat]
        by_cases hs : c = natSuccName
        · subst hs
          rw [natLit_ext hx (.inr (.inr hc))]
          refine Rel.ite (fun _ => ?_) fun _ => Rel.ok resO_none
          refine Rel.bind (K.whnf d ha) fun w hw => ?_
          cases hr : rawNatLit? w with
          | none => exact Rel.ok resO_none
          | some n =>
            exact Rel.ite (fun _ => Rel.err _) fun _ => Rel.ok fun x h =>
              (Option.some.inj h) ▸ hx.natLit (nat_of_rawNatLit hw hr) (n + 1)
        · simp only [hs, false_and, ↓reduceIte]
          refine Rel.ite (fun _ => ?_) fun _ => Rel.ok resO_none
          refine Rel.bind (K.whnf d ha) fun w hw => ?_
          cases hr : rawByteLit? w with
          | none => exact Rel.ok resO_none
          | some b =>
            rw [byteLit_ext_of_raw hx hw hr]
            exact Rel.ok fun x h => by
              split at h
              · exact (Option.some.inj h) ▸ hx.natLit (nat_of_rawByteLit hw hr) b.size
              · exact nomatch h
    | .app f' a', hf =>
      match f', hf with
      | .bvar _, _ | .fvar _ _, _ | .sort _, _ | .lam _ _, _ | .forallE _ _, _
      | .letE _ _ _, _ | .lit _, _ | .proj _ _ _, _ | .app _ _, _ => exact Rel.ok resO_none
      | .const c us, hf =>
        match us with
        | _ :: _ => exact Rel.ok resO_none
        | [] =>
          obtain ⟨hcf, ha'⟩ := res_app.mp hf
          have hc := res_const.mp hcf
          simp only [reduceNat]
          refine Rel.ite (fun _ => ?_) fun _ => ?_
          rotate_left
          · refine Rel.ite (fun _ => ?_) fun _ => Rel.ok resO_none
            refine Rel.bind (K.whnf d ha') fun w₁ hw₁ => ?_
            cases hr₁ : rawByteLit? w₁ with
            | none => exact Rel.ok resO_none
            | some ba =>
              dsimp only
              refine Rel.bind (K.whnf d ha) fun w₂ _ => ?_
              cases rawNatLit? w₂ with
              | none => exact Rel.ok resO_none
              | some i =>
                rw [byteLit_ext_of_raw hx hw₁ hr₁]
                exact Rel.ok fun x h => by
                  split at h
                  · exact (Option.some.inj h) ▸ hx.natLit (nat_of_rawByteLit hw₁ hr₁) _
                  · exact nomatch h
          · refine Rel.bind (K.whnf d ha') fun w₁ hw₁ => ?_
            cases hr₁ : rawNatLit? w₁ with
            | none => exact Rel.ok resO_none
            | some n₁ =>
              dsimp only
              refine Rel.bind (K.whnf d ha) fun w₂ _ => ?_
              cases rawNatLit? w₂ with
              | none => exact Rel.ok resO_none
              | some n₂ =>
                dsimp only
                cases natNameRefusal cfg.maxNatSize c n₁ n₂ with
                | some err => exact Rel.err err
                | none =>
                  cases hres : natOpResult c n₁ n₂ with
                  | none => exact Rel.ok resO_none
                  | some x =>
                    refine Rel.ite (fun _ => Rel.err _) fun _ => Rel.ok fun y h => ?_
                    exact res_natOpResult hx hc (nat_of_rawNatLit hw₁ hr₁)
                      (by rw [hres, Option.some.inj h])

theorem iotaRec_rel (cfg : CoreConfig) {e : Expr} (he : Sc N e) :
    Rel (ResO N) (iotaRec cfg r₂ env₂ d e) (iotaRec cfg r₁ env₁ d e) := by
  unfold iotaRec
  cases hfn : e.getAppFn with
  | const c us =>
    dsimp only
    rw [hx.find (res_head he hfn)]
    cases hfc : env₁.find? c with
    | none => exact Rel.ok resO_none
    | some ci =>
      cases ci with
      | recInfo cv mI rP isK rules =>
        dsimp only
        have hargs := res_getAppArgs he
        refine Rel.ite (fun _ => ?_) fun _ => Rel.ok resO_none
        have hN := res_head he hfn
        have hrc : ∀ rl ∈ rules, N rl.ctor := fun rl hrl => (hx.rule hN hfc rl hrl).1
        refine Rel.bind (prepareMajor_rel K d hx cfg c isK hrc
          (res_getD hargs res_bvar)) fun major hmaj => ?_
        cases hfm : major.getAppFn with
        | const cj usj =>
          dsimp only
          rw [hx.find (res_head hmaj hfm)]
          cases hfj : env₁.find? cj with
          | none => exact Rel.ok resO_none
          | some cj' =>
            cases cj' with
            | ctorInfo cvj cnP cnF induct =>
              dsimp only
              have hty : Sc N cvj.type := hx.type (res_head hmaj hfm) hfj
              have hTs : N induct := hx.family (res_head hmaj hfm) hfj
              cases hrl : rules.find? (fun r' => r'.ctor == cj) with
              | none => exact Rel.ok resO_none
              | some rl =>
                dsimp only
                have hrm : rl ∈ rules := List.mem_of_find?_eq_some hrl
                have hmargs := res_getAppArgs hmaj
                refine Rel.ite (fun _ => ?_) fun _ => Rel.ok resO_none
                have hcmp := res_recFireComparands (rl := rl) (N := N) (cnP := cnP) (rP := rP)
                  (lps := cv.levelParams) (us := us) (cvjLps := cvj.levelParams)
                  (hx.rule hN hfc rl hrm).2.2 hargs
                have hres : Sc N (rl.iotaReduct cv.levelParams us rP
                    (e.getAppArgs.take rP ++ major.getAppArgs.drop cnP)) := by
                  rw [RecRule.iotaReduct_eq_instSpine]
                  refine res_instSpine _ (res_inst _ _
                    (res_lamBody _ (hx.rule hN hfc rl hrm).2.1)) fun a ha => ?_
                  rcases List.mem_append.mp ha with ha | ha
                  · exact res_take hargs _ a ha
                  · exact res_drop hmargs _ a ha
                refine Rel.bind (Q := TT) (Rel.ite (fun _ => ?_) fun _ => Rel.ok trivial) fun v _ =>
                  Rel.iteB v (fun _ => Rel.ok fun x h => (Option.some.inj h) ▸ hres)
                    fun _ => Rel.ok resO_none
                refine Rel.bind (iotaCaseAt_rel K hx isK hTs _) fun c3 _ => ?_
                refine Rel.iteB c3 (fun _ => ?_) fun _ => Rel.ok trivial
                refine Rel.ite (fun _ => ?_) fun _ => Rel.ok trivial
                refine Rel.bind (defEqList_rel K d _ _ (res_take hmargs _) hcmp) fun v₂ _ => ?_
                refine Rel.iteB v₂ (fun _ => ?_) fun _ => Rel.ok trivial
                have htyI := res_inst cvj.levelParams usj hty
                refine Rel.bind (iotaCertsFull_rel K d _ _ htyI hmargs) fun v₃ _ => ?_
                refine Rel.iteB v₃ (fun _ => ?_) fun _ => Rel.ok trivial
                exact iotaIndexOk_rel K d _ _ _ htyI hmargs (res_drop (res_take hargs _) _)
            | _ => exact Rel.ok resO_none
        | _ => exact Rel.ok resO_none
      | _ => exact Rel.ok resO_none
  | _ => exact Rel.ok resO_none

omit d in
theorem recEtaTele_rel (cfg : CoreConfig) :
    ∀ (k d : Nat) {f T : Expr}, Sc N f → Sc N T →
      Rel (ResO N) (recEtaTele cfg r₂ env₂ k d f T) (recEtaTele cfg r₁ env₁ k d f T)
  | 0, d, f, T, hf, hT => by
    unfold recEtaTele
    refine Rel.bind (iotaRec_rel K d hx cfg hf) fun o ho => ?_
    cases o with
    | none => exact Rel.ok resO_none
    | some e =>
      have he : Sc N e := ho e rfl
      dsimp only
      refine Rel.ite (fun _ => ?_) fun _ => Rel.ok fun _ h => Option.some.inj h ▸ he
      refine Rel.bind (K.infer d he) fun te hte => Rel.bind (K.defeq d hte hT) fun v _ => ?_
      exact Rel.iteB v (fun _ => Rel.ok fun _ h => Option.some.inj h ▸ he)
        fun _ => Rel.ok resO_none
  | k + 1, d, f, T, hf, hT => by
    unfold recEtaTele
    refine Rel.bind (K.whnf d hT) fun w hw => ?_
    cases w with
    | forallE dom body =>
      obtain ⟨hd, hbd⟩ := res_forall.mp hw
      have hv : Sc N (Expr.fvar d dom) := res_fvar.mpr hd
      dsimp only
      refine Rel.bind (recEtaTele_rel cfg k (d + 1) (res_app.mpr ⟨hf, hv⟩) (res_open hd hbd))
        fun o ho => ?_
      cases o with
      | none => exact Rel.ok resO_none
      | some e =>
        exact Rel.ok fun _ h => Option.some.inj h ▸
          res_lam.mpr ⟨hd, res_abstract1 d e 0 (ho e rfl)⟩
    | _ => exact Rel.ok resO_none

theorem recEtaCert_rel (cfg : CoreConfig) {a b : Expr} (ha : Sc N a) (hb : Sc N b) :
    Rel TT (recEtaCert cfg r₂ env₂ d a b) (recEtaCert cfg r₁ env₁ d a b) := by
  unfold recEtaCert
  rw [recEtaPartial_ext hx hb]
  refine Rel.ite (fun _ => Rel.ok trivial) fun _ => ?_
  cases recEtaPartial env₁ b with
  | none => exact Rel.ok trivial
  | some k =>
    dsimp only
    refine Rel.bind (K.inferIO d hb) fun tb htb =>
      Rel.bind (recEtaTele_rel K hx cfg k d hb htb) fun o ho => ?_
    cases o with
    | none => exact Rel.ok trivial
    | some lam => exact K.defeq d ha (ho lam rfl)

theorem stuckIrrel_rel (cfg : CoreConfig) {a b : Expr} (ha : Sc N a) (hb : Sc N b) :
    Rel TT (stuckIrrel cfg r₂ env₂ d a b) (stuckIrrel cfg r₁ env₁ d a b) := by
  unfold stuckIrrel
  refine Rel.bind (recEtaCert_rel K d hx cfg ha hb) fun v₁ _ => ?_
  refine Rel.iteB v₁ (fun _ => Rel.ok trivial) fun _ => ?_
  refine Rel.bind (recEtaCert_rel K d hx cfg hb ha) fun v₂ _ => ?_
  refine Rel.iteB v₂ (fun _ => Rel.ok trivial) fun _ => ?_
  refine Rel.bind (structEtaCert_rel K d hx ha hb) fun v _ => ?_
  refine Rel.iteB v (fun _ => Rel.ok trivial) fun _ => ?_
  refine Rel.bind (structEtaCert_rel K d hx hb ha) fun v' _ => ?_
  refine Rel.iteB v' (fun _ => Rel.ok trivial) fun _ => ?_
  refine Rel.bind (structUnitCert_rel K d hx ha hb) fun v'' _ => ?_
  exact Rel.iteB v'' (fun _ => Rel.ok trivial) fun _ => proofIrrel_rel K d ha hb

omit K in
/-- The projection rule reads the extension as the base, at a resolved scrutinee of a stored
structure, and its reduct resolves. -/
theorem reduceProjCore_ext (cfg : CoreConfig) {sn : Name} (i : Nat) {c : Expr}
    (hsn : N sn) (hc : Sc N c) :
    reduceProjCore cfg env₂ sn i c = reduceProjCore cfg env₁ sn i c ∧
      ResO N (reduceProjCore cfg env₁ sn i c) := by
  refine ⟨?_, fun x h => ?_⟩
  · unfold reduceProjCore
    rw [litProj?_ext hx hc, hx.findProj hsn]
    cases litProj? env₁ sn i c with
    | some _ => rfl
    | none =>
    cases env₁.findProj? sn i with
    | none => rfl
    | some entry =>
      dsimp only
      cases hfn : c.getAppFn with
      | const k us =>
        dsimp only
        have hcert : projCertAt env₂ cfg.mode.verifiedChecks k c.getAppArgs =
            projCertAt env₁ cfg.mode.verifiedChecks k c.getAppArgs := by
          unfold projCertAt projCert
          rw [hx.find (res_head hc hfn)]
        rw [hcert]
      | _ => rfl
  · rcases reduceProjCore_inv h with hl | ⟨us, entry, -, -, -, -, -, rfl, -⟩
    · exact res_litProj? hc hl
    · exact res_getD (res_getAppArgs hc) res_bvar

theorem whnfCoreBody_rel (cfg : CoreConfig) (c : Bool) {e : Expr} (he : Sc N e) :
    Rel (Sc N) (whnfCoreBody cfg r₂ env₂ c d e) (whnfCoreBody cfg r₁ env₁ c d e) := by
  match e, he with
  | .sort _, he | .fvar _ _, he | .forallE _ _, he | .lam _ _, he | .const _ _, he
  | .lit _, he => exact Rel.ok he
  | .bvar _, _ => exact Rel.err _
  | .letE _ v b, he =>
    obtain ⟨-, hv, hb⟩ := res_let.mp he
    exact K.whnfCore c d (res_instantiate1 hv b 0 hb)
  | .app f a, he =>
    obtain ⟨hf, ha⟩ := res_app.mp he
    refine Rel.bind (K.whnfCore c d hf) fun f' hf' => ?_
    have hrest : Rel (Sc N)
        (do match ← iotaRec cfg r₂ env₂ d (.app f' a) with
          | some e'' => r₂.whnfCore c d e''
          | none => pure (.app f' a))
        (do match ← iotaRec cfg r₁ env₁ d (.app f' a) with
          | some e'' => r₁.whnfCore c d e''
          | none => pure (.app f' a)) := by
      refine Rel.bind (iotaRec_rel K d hx cfg (res_app.mpr ⟨hf', ha⟩)) fun o ho => ?_
      cases o with
      | none => exact Rel.ok (res_app.mpr ⟨hf', ha⟩)
      | some e'' => exact K.whnfCore c d (ho _ rfl)
    cases f' with
    | lam t body => exact K.whnfCore c d (res_instantiate1 ha body 0 (res_lam.mp hf').2)
    | _ => exact hrest
  | .proj sn i pe, he =>
    obtain ⟨hsn, hpe⟩ := res_proj.mp he
    have hrest : ∀ c', Sc N c' → Rel (Sc N)
        (match reduceProjCore cfg env₂ sn i c' with
          | some m' => r₂.whnfCore c d m'
          | none => pure (.proj sn i pe))
        (match reduceProjCore cfg env₁ sn i c' with
          | some m' => r₁.whnfCore c d m'
          | none => pure (.proj sn i pe)) := by
      intro c' hc'
      obtain ⟨heq, ho⟩ := reduceProjCore_ext hx cfg i hsn hc'
      rw [heq]
      cases hr : reduceProjCore cfg env₁ sn i c' with
      | none => exact Rel.ok he
      | some m' => exact K.whnfCore c d (ho _ hr)
    cases c with
    | true => exact Rel.bind (K.whnfCore true d hpe) hrest
    | false => exact Rel.bind (K.whnf d hpe) hrest

theorem whnfBody_rel {e : Expr} (he : Sc N e) :
    Rel (Sc N) (whnfBody cfg r₂ env₂ d e) (whnfBody cfg r₁ env₁ d e) := by
  simp only [whnfBody, whnfStep]
  refine Rel.bind (K.whnfCore false d he) fun e₁ he₁ => ?_
  refine Rel.bind (reduceNat_rel K d hx he₁) fun o ho => ?_
  cases o with
  | some e₂ =>
    dsimp only
    split
    · exact Rel.ok (ho _ rfl)
    · exact K.whnf d (ho _ rfl)
  | none =>
    dsimp only
    rw [unfoldDefinition_ext hx he₁]
    cases hu : unfoldDefinition env₁ e₁ with
    | none => exact Rel.ok he₁
    | some e₂ => exact K.whnf d (res_unfoldDefinition hx he₁ hu)

omit hx in
theorem ensureSort_rel {e : Expr} (he : Sc N e) :
    Rel TT (ensureSort r₂ env₂ d e) (ensureSort r₁ env₁ d e) := by
  unfold ensureSort
  refine Rel.bind (K.whnf d he) fun w _ => ?_
  cases w <;> first | exact Rel.ok trivial | exact Rel.err _

end Bodies

theorem checkGuardRows_rel (K : KR N r₂ r₁) {inf₂ inf₁ : Nat → Expr → CheckM Expr}
    (hinf : ∀ d {e}, Sc N e → Rel (Sc N) (inf₂ d e) (inf₁ d e)) (guardSort : Level) :
    ∀ (rows : List (Nat × Expr)), (∀ row ∈ rows, Sc N row.2) →
      Rel TT (checkGuardRows inf₂ r₂.whnf guardSort rows) (checkGuardRows inf₁ r₁.whnf guardSort rows)
  | [], _ => Rel.ok trivial
  | (d, dom) :: rest, h => by
    simp only [checkGuardRows]
    have hd : Sc N dom := h (d, dom) List.mem_cons_self
    refine Rel.bind (hinf d hd) fun t ht => Rel.bind (K.whnf d ht) fun w _ => ?_
    cases w with
    | sort u =>
      dsimp only
      have hr := checkGuardRows_rel K hinf guardSort rest
        (fun row hrow => h row (List.mem_cons_of_mem _ hrow))
      refine Rel.ite (fun _ => hr) fun _ => Rel.err _
    | _ => exact Rel.err _

theorem projGuardSort_rel (K : KR N r₂ r₁) {cvT : ConstantVal} {caps : IndCaps} {us : List Level}
    (hT : Sc N cvT.type) :
    Rel TT (projGuardSort r₂.whnf cvT caps us) (projGuardSort r₁.whnf cvT caps us) := by
  unfold projGuardSort
  split
  · exact Rel.ok trivial
  · refine Rel.bind (formerSortLoop_rel K _ 0 (res_inst _ _ hT)) fun w _ => ?_
    cases w with
    | some s => exact Rel.ok trivial
    | none => exact Rel.err _

theorem checkProjGuard_rel (K : KR N r₂ r₁) (hx : Agree N env₁ env₂)
    {inf₂ inf₁ : Nat → Expr → CheckM Expr}
    (hinf : ∀ d {e}, Sc N e → Rel (Sc N) (inf₂ d e) (inf₁ d e)) {T : Name} {i : Nat}
    {entry : ProjEntry} (hT : N T) (hfp : env₁.findProj? T i = some entry) (us : List Level) :
    Rel TT (checkProjGuard inf₂ r₂.whnf env₂ entry us) (checkProjGuard inf₁ r₁.whnf env₁ entry us) := by
  unfold checkProjGuard
  have hst : N entry.structName := findProj?_structName hfp ▸ hT
  rw [hx.find hst, projGuardRows_ext hx (hx.entryCtor hT hfp)]
  cases hfs : env₁.find? entry.structName with
  | none => exact Rel.err _
  | some ci =>
    cases ci with
    | indInfo cvT caps =>
      dsimp only
      refine Rel.bind (projGuardSort_rel K (hx.type hst hfs)) fun o _ => ?_
      cases o with
      | none => exact Rel.ok trivial
      | some guardSort =>
        dsimp only
        cases hr : projGuardRows env₁.find? entry us with
        | none => exact Rel.err _
        | some rows => exact checkGuardRows_rel K hinf guardSort rows (res_projGuardRows hx (hx.entryCtor hT hfp) hr)
    | _ => exact Rel.err _

/-- A `.const` node's type. -/
theorem inferConst_rel (hx : Agree N env₁ env₂) {n : Name} {us : List Level}
    (hn : N n) :
    Rel (Sc N)
      (match env₂.find? n with
       | none => throw (unknownConstError n)
       | some ci => do
          let cv := ci.toConstantVal
          unless us.length = cv.levelParams.length do
            throw (.invalid s!"incorrect number of universe levels for {n}")
          pure (cv.type.instantiateLevelParams cv.levelParams us))
      (match env₁.find? n with
       | none => throw (unknownConstError n)
       | some ci => do
          let cv := ci.toConstantVal
          unless us.length = cv.levelParams.length do
            throw (.invalid s!"incorrect number of universe levels for {n}")
          pure (cv.type.instantiateLevelParams cv.levelParams us)) := by
  rw [hx.find hn]
  cases hf : env₁.find? n with
  | none => exact Rel.err _
  | some ci =>
    dsimp only
    refine Rel.ite (fun _ => Rel.ok (res_inst _ _ (hx.type hn hf))) fun _ => ?_
    exact Rel.bind (Q := TT) (Rel.err _) fun _ _ => Rel.ok (res_inst _ _ (hx.type hn hf))

/-- A `.proj` node's type at its inferred subject type. -/
theorem res_typeAt (hx : Agree N env₁ env₂) {T : Name} {i : Nat} {entry : ProjEntry}
    (hT : N T) (hfp : env₁.findProj? T i = some entry) (us : List Level) {targs : List Expr} {pe : Expr}
    (hlen : targs.length = entry.numParams) (ht : ∀ a ∈ targs, Sc N a) (hpe : Sc N pe) :
    Sc N (entry.typeAt us targs pe) := by
  rw [ProjEntry.typeAt_eq_instSpine entry us hlen pe]
  refine res_instSpine _ (res_inst _ _ (hx.entryBody hT hfp)) fun a ha => ?_
  rcases List.mem_append.mp ha with ha | ha
  · exact ht a ha
  · rw [List.mem_singleton.mp ha]; exact hpe

section Infer

variable (K : KR N r₂ r₁) (hx : Agree N env₁ env₂)
include K hx

theorem inferBody_rel (d : Nat) {e : Expr} (he : Sc N e) :
    Rel (Sc N) (inferBody cfg r₂ env₂ d e) (inferBody cfg r₁ env₁ d e) := by
  match e, he with
  | .sort _, _ => exact Rel.ok res_sort
  | .bvar _, _ => exact Rel.err _
  | .fvar idx ty, he =>
    exact Rel.ite (fun _ => Rel.ok (res_fvar.mp he)) fun _ => Rel.err _
  | .const n us, he => exact inferConst_rel hx (res_const.mp he)
  | .lit (.natVal v), he =>
    simp only [inferBody]
    rw [natLit_of_res hx he]
    exact Rel.ite (fun _ => Rel.ite (fun _ => Rel.err _) fun _ => Rel.ok (res_const.mpr he.1))
      fun _ => Rel.err _
  | .lit (.strVal v), he =>
    simp only [inferBody]
    rw [strLit_of_res hx he, strTable_of_res hx he]
    exact Rel.ite (fun _ => Rel.ok (res_const.mpr (res_strLit he).2.1)) fun _ => Rel.err _
  | .lit (.byteArrayVal v), he =>
    simp only [inferBody]
    rw [byteLit_of_res hx he, byteTable_of_res hx he]
    exact Rel.ite (fun _ => Rel.ok (res_const.mpr he.2.2.2.1))
      fun _ => Rel.err _
  | .forallE ty body, he =>
    obtain ⟨ht, hb⟩ := res_forall.mp he
    refine Rel.bind (K.infer d ht) fun s hs => Rel.bind (K.whnf d hs) fun w _ => ?_
    cases w with
    | sort u =>
      refine Rel.bind (K.infer (d + 1) (res_open ht hb)) fun t' ht' => ?_
      exact Rel.bind (ensureSort_rel K (d + 1) ht') fun v _ => Rel.ok res_sort
    | _ => exact Rel.err _
  | .lam ty body, he =>
    obtain ⟨ht, hb⟩ := res_lam.mp he
    refine Rel.bind (K.infer d ht) fun s hs => Rel.bind (K.whnf d hs) fun w _ => ?_
    cases w with
    | sort u =>
      exact Rel.bind (K.infer (d + 1) (res_open ht hb)) fun bt hbt =>
        Rel.ok (res_forall.mpr ⟨ht, res_abstract1 d bt 0 hbt⟩)
    | _ => exact Rel.err _
  | .app f a, he =>
    obtain ⟨hf, ha⟩ := res_app.mp he
    refine Rel.bind (K.infer d hf) fun tf htf => Rel.bind (K.whnf d htf) fun w hw => ?_
    cases w with
    | forallE ty body =>
      obtain ⟨hty, hbody⟩ := res_forall.mp hw
      refine Rel.bind (K.infer d ha) fun ta hta => ?_
      have hdef : Rel TT (defeqArg r₂ d a ta ty) (defeqArg r₁ d a ta ty) := by
        unfold defeqArg
        exact Rel.ite (fun _ => K.defeqE d hta hty) fun _ => K.defeq d hta hty
      refine Rel.bind hdef fun v _ => ?_
      dsimp only
      cases v
      · exact Rel.err _
      · exact Rel.ok (res_instantiate1 ha body 0 hbody)
    | _ => exact Rel.err _
  | .proj sn i pe, he =>
    obtain ⟨-, hpe⟩ := res_proj.mp he
    refine Rel.bind (K.infer d hpe) fun s hs => Rel.bind (K.whnf d hs) fun te hte => ?_
    cases hfn : te.getAppFn with
    | const T us =>
      dsimp only
      rw [hx.findProj (res_head hte hfn)]
      cases hfp : env₁.findProj? T i with
      | none => exact Rel.err _
      | some entry =>
        dsimp only
        refine Rel.ite (fun h => ?_) fun _ => Rel.err _
        refine Rel.bind (checkProjGuard_rel K hx K.inferIO (res_head hte hfn) hfp us) fun _ _ => ?_
        exact Rel.ok (res_typeAt hx (res_head hte hfn) hfp us h.2.1 (res_getAppArgs hte) hpe)
    | _ => exact Rel.err _
  | .letE ty v b, he =>
    obtain ⟨hty, hv, hb⟩ := res_let.mp he
    refine Rel.bind (K.infer d hty) fun s hs => Rel.bind (ensureSort_rel K d hs) fun _ _ => ?_
    refine Rel.bind (K.infer d hv) fun tv htv => Rel.bind (K.defeq d htv hty) fun w _ => ?_
    dsimp only
    cases w
    · exact Rel.err _
    · exact K.infer d (res_instantiate1 hv b 0 hb)

theorem inferBodyIO_rel (d : Nat) {e : Expr} (he : Sc N e) :
    Rel (Sc N) (inferBodyIO cfg r₂.ioView env₂ d e) (inferBodyIO cfg r₁.ioView env₁ d e) := by
  have KI := K.ioView
  match e, he with
  | .sort _, _ => exact Rel.ok res_sort
  | .bvar _, _ => exact Rel.err _
  | .fvar idx ty, he =>
    exact Rel.ite (fun _ => Rel.ok (res_fvar.mp he)) fun _ => Rel.err _
  | .const n us, he => exact inferConst_rel hx (res_const.mp he)
  | .lit (.natVal v), he =>
    simp only [inferBodyIO]
    rw [natLit_of_res hx he]
    exact Rel.ite (fun _ => Rel.ite (fun _ => Rel.err _) fun _ => Rel.ok (res_const.mpr he.1))
      fun _ => Rel.err _
  | .lit (.strVal v), he =>
    simp only [inferBodyIO]
    rw [strLit_of_res hx he, strTable_of_res hx he]
    exact Rel.ite (fun _ => Rel.ok (res_const.mpr (res_strLit he).2.1)) fun _ => Rel.err _
  | .lit (.byteArrayVal v), he =>
    simp only [inferBodyIO]
    rw [byteLit_of_res hx he, byteTable_of_res hx he]
    exact Rel.ite (fun _ => Rel.ok (res_const.mpr he.2.2.2.1))
      fun _ => Rel.err _
  | .forallE ty body, he =>
    obtain ⟨ht, hb⟩ := res_forall.mp he
    refine Rel.bind (KI.infer d ht) fun s hs => Rel.bind (KI.whnf d hs) fun w _ => ?_
    cases w with
    | sort u =>
      refine Rel.bind (KI.infer (d + 1) (res_open ht hb)) fun t' ht' => ?_
      exact Rel.bind (ensureSort_rel KI (d + 1) ht') fun v _ => Rel.ok res_sort
    | _ => exact Rel.err _
  | .lam ty body, he =>
    obtain ⟨ht, hb⟩ := res_lam.mp he
    exact Rel.bind (KI.infer (d + 1) (res_open ht hb)) fun bt hbt =>
      Rel.ok (res_forall.mpr ⟨ht, res_abstract1 d bt 0 hbt⟩)
  | .app f a, he =>
    obtain ⟨hf, ha⟩ := res_app.mp he
    refine Rel.bind (KI.infer d hf) fun tf htf => Rel.bind (KI.whnf d htf) fun w hw => ?_
    cases w with
    | forallE ty body => exact Rel.ok (res_instantiate1 ha body 0 (res_forall.mp hw).2)
    | _ => exact Rel.err _
  | .proj sn i pe, he =>
    obtain ⟨-, hpe⟩ := res_proj.mp he
    refine Rel.bind (KI.infer d hpe) fun s hs => Rel.bind (KI.whnf d hs) fun te hte => ?_
    cases hfn : te.getAppFn with
    | const T us =>
      dsimp only
      rw [hx.findProj (res_head hte hfn)]
      cases hfp : env₁.findProj? T i with
      | none => exact Rel.err _
      | some entry =>
        dsimp only
        refine Rel.ite (fun h => ?_) fun _ => Rel.err _
        refine Rel.bind (checkProjGuard_rel KI hx KI.infer (res_head hte hfn) hfp us) fun _ _ => ?_
        exact Rel.ok (res_typeAt hx (res_head hte hfn) hfp us h.2.1 (res_getAppArgs hte) hpe)
    | _ => exact Rel.err _
  | .letE ty v b, he =>
    obtain ⟨-, hv, hb⟩ := res_let.mp he
    exact KI.infer d (res_instantiate1 hv b 0 hb)

end Infer

end ConLeche.Verify
