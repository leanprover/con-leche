module

public import ConLeche.Verify.EnvExt.Rel
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.IotaReduct
import ConLeche.Verify.Inductives.NestedRead

/-!
# A run does not see an extension of the environment: head normalization and inference (task #480)
-/

@[expose] public section

namespace ConLeche.Verify

open ConLeche

variable {env₁ env₂ : Env} {r₂ r₁ : CoreFns}

/-- What an optional result carries. -/
abbrev ResO (env : Env) (o : Option Expr) : Prop := ∀ x, o = some x → Res env x

theorem resO_none {env : Env} : ResO env none := fun _ h => nomatch h

theorem natOpResult_cases {c : Name} {a b : Nat} {x : Expr} (h : natOpResult c a b = some x) :
    (∃ n, x = .lit (.natVal n)) ∨
      ((c = natBeqName ∨ c = natBleName) ∧
        (x = .const boolTrueName [] ∨ x = .const boolFalseName [])) := by
  have key : ∀ {G : Prop} {q : Prop} [Decidable q] {u v : Option Expr},
      (q → u = some x → G) → (¬q → v = some x → G) → (if q then u else v) = some x → G := by
    intro G q _ u v h₁ h₂ he
    by_cases hq : q
    · exact h₁ hq (by simpa only [hq, ↓reduceIte] using he)
    · exact h₂ hq (by simpa only [hq, ↓reduceIte] using he)
  have hbool : ∀ q [Decidable q], ((if q then boolTrueName else boolFalseName) = boolTrueName ∨
      (if q then boolTrueName else boolFalseName) = boolFalseName) := by
    intro q _
    by_cases hq : q <;> simp [hq]
  unfold natOpResult at h
  revert h
  repeat' refine key (fun hq => ?_) (fun hq => ?_)
  all_goals
    intro h
    first
    | (obtain rfl := Option.some.inj h; exact .inl ⟨_, rfl⟩)
    | (obtain rfl := Option.some.inj h
       rcases hbool (a = b) with he | he
       · exact .inr ⟨.inl hq, .inl (by rw [he])⟩
       · exact .inr ⟨.inl hq, .inr (by rw [he])⟩)
    | (obtain rfl := Option.some.inj h
       rcases hbool (a ≤ b) with he | he
       · exact .inr ⟨.inr hq, .inl (by rw [he])⟩
       · exact .inr ⟨.inr hq, .inr (by rw [he])⟩)
    | simp at h

theorem nat_of_rawNatLit {w : Expr} {n : Nat} (hw : Res env₁ w) (h : rawNatLit? w = some n) :
    (env₁.find? natName).isSome = true ∨ (env₁.find? natZeroName).isSome = true ∨
      (env₁.find? natSuccName).isSome = true := by
  cases w with
  | lit l =>
    cases l with
    | natVal m =>
      simp only [Res, Expr.constsResolve, Bool.and_eq_true] at hw
      exact .inl hw.1.1
    | strVal _ => exact nomatch h
    | byteArrayVal _ => exact nomatch h
  | const c us =>
    cases us with
    | nil =>
      simp only [rawNatLit?] at h
      split at h
      · rename_i hc
        subst hc
        exact .inr (.inl (res_const.mp hw))
      · exact nomatch h
    | cons _ _ => exact nomatch h
  | _ => exact nomatch h

theorem nat_of_rawByteLit {w : Expr} {b : ByteArray} (hw : Res env₁ w)
    (h : rawByteLit? w = some b) :
    (env₁.find? natName).isSome = true ∨ (env₁.find? natZeroName).isSome = true ∨
      (env₁.find? natSuccName).isSome = true := by
  match w, h with
  | .lit (.byteArrayVal _), _ =>
    simp only [Res, Expr.constsResolve, byteLitStored_iff] at hw
    exact .inl hw.1

/-- A resolved byte array literal's support, alike in the extension. -/
theorem byteLit_ext_of_raw (hx : EnvExt env₁ env₂) {w : Expr} {b : ByteArray} (hw : Res env₁ w)
    (h : rawByteLit? w = some b) : byteLitStored env₂ = byteLitStored env₁ := by
  match w, h with
  | .lit (.byteArrayVal _), _ =>
    have hs : byteLitStored env₁ = true := by
      simpa only [Res, Expr.constsResolve] using hw
    unfold byteLitStored natLitStored at hs ⊢
    simp only [Bool.and_eq_true] at hs
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := hs
    rw [hx.find_of_isSome h1, hx.find_of_isSome h2, hx.find_of_isSome h3,
      hx.find_of_isSome h4, hx.find_of_isSome h5, hx.find_of_isSome h6, hx.find_of_isSome h7,
      hx.find_of_isSome h8, hx.find_of_isSome h9, hx.find_of_isSome h10,
      hx.find_of_isSome h11, hx.find_of_isSome h12]

theorem res_natOpResult (hf : StoredFacts env₁) {c : Name} {a b : Nat} {x : Expr}
    (hs : (env₁.find? c).isSome = true)
    (hn : (env₁.find? natName).isSome = true ∨ (env₁.find? natZeroName).isSome = true ∨
      (env₁.find? natSuccName).isSome = true)
    (h : natOpResult c a b = some x) : Res env₁ x := by
  rcases natOpResult_cases h with ⟨n, rfl⟩ | ⟨hc, hx⟩
  · exact res_natLit hf hn n
  · obtain ⟨ht, hfa⟩ := hf.boolCtors (by rcases hc with rfl | rfl; exact .inl hs; exact .inr hs)
    rcases hx with rfl | rfl
    · exact res_const.mpr ht
    · exact res_const.mpr hfa

theorem andRescueSlots_ext (hx : EnvExt env₁ env₂) (hA : (env₁.find? andName).isSome = true)
    (ctor : Name) (nP : Nat) : andRescueSlots env₂ ctor nP = andRescueSlots env₁ ctor nP := by
  unfold andRescueSlots andRescueSlotsOf
  simp only [hx.findProj hA]

theorem projGuardRows_ext (hx : EnvExt env₁ env₂) {entry : ProjEntry}
    (hc : (env₁.find? entry.ctor).isSome = true) (us : List Level) :
    projGuardRows env₂.find? entry us = projGuardRows env₁.find? entry us := by
  unfold projGuardRows
  rw [hx.find_of_isSome hc]

/-- What an opening leaves resolves. -/
theorem res_openPisAtFvars_body : ∀ (n : Nat) {e : Expr} (i : Nat) {fvs : List Expr} {b : Expr},
    Res env₁ e → openPisAtFvars n e i = some (fvs, b) → Res env₁ b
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
    Res env₁ r → projGuardRowsGo k d r = some rows → ∀ row ∈ rows, Res env₁ row.2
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

theorem res_projGuardRows (hf : StoredFacts env₁) {entry : ProjEntry} {us : List Level}
    {rows : List (Nat × Expr)} (h : projGuardRows env₁.find? entry us = some rows) :
    ∀ row ∈ rows, Res env₁ row.2 := by
  unfold projGuardRows at h
  cases hc : env₁.find? entry.ctor with
  | none => rw [hc] at h; exact nomatch h
  | some ci =>
    rw [hc] at h
    dsimp only at h
    split at h
    · rename_i fvs r heq
      have hty := res_inst ci.toConstantVal.levelParams us (hf.type hc)
      exact res_projGuardRowsGo _ (res_openPisAtFvars_body _ 0 hty heq) h
    · exact nomatch h

/-- A rule's comparands at resolved arguments. -/
theorem res_recFireComparands {rl : RecRule} (hrw : ∀ lvls pins, RecRule.fire rl = .nested lvls pins →
      ∀ p ∈ pins, Res env₁ p) {cnP rP : Nat} {lps : List Name} {us : List Level}
    {cvjLps : List Name} {args : List Expr} (hargs : ∀ a ∈ args, Res env₁ a) :
    ∀ a ∈ (recFireComparands rl cnP lps us cvjLps args rP).2, Res env₁ a := by
  unfold recFireComparands
  cases hf : RecRule.fire rl with
  | nested lvls pins =>
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    exact res_instSpine _ (res_inst _ _ (hrw lvls pins hf p hp)) (res_take hargs _)
  | plain => exact res_take hargs _
  | levels lvls => exact res_take hargs _

section Bodies

variable (K : KR env₁ r₂ r₁) (d : Nat) (hx : EnvExt env₁ env₂)
include K hx

theorem majorToCtor_rel (mode : CheckMode) (name : Name) (isK : Bool) {rules : List RecRule}
    {major : Expr} (hrc : ∀ rl ∈ rules, (env₁.find? rl.ctor).isSome = true)
    (hm : Res env₁ major) :
    Rel (Res env₁) (majorToCtor mode r₂ env₂ d name isK rules major)
      (majorToCtor mode r₁ env₁ d name isK rules major) := by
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
      rw [hx.find_of_isSome hs]
      cases hf : env₁.find? rl.ctor with
      | none => exact Rel.ok hm
      | some ci =>
        cases ci with
        | ctorInfo cvj cnP cnF T =>
          dsimp only
          have hty : Res env₁ cvj.type := hx.facts.type hf
          obtain ⟨us₀, hft⟩ := hx.facts.wf.ctorHead hf
          have hT := res_head (res_piResult hty) hft
          rw [hx.find_of_isSome hT]
          cases hfT : env₁.find? T with
          | none => exact Rel.ok hm
          | some ci' =>
            cases ci' with
            | indInfo cvT caps =>
              dsimp only
              have hTy : Res env₁ cvT.type := hx.facts.type hfT
              refine Rel.ite (fun _ => ?_) fun _ => ?_
              · -- K
                refine Rel.bind (K.inferIO d hm) fun ti hti =>
                  Rel.bind (K.whnf d hti) fun tmaj htm => ?_
                cases hfa : tmaj.getAppFn with
                | const T' ust =>
                  dsimp only
                  refine Rel.ite (fun _ => Rel.ite (fun _ => ?_) fun _ => Rel.ok hm)
                    fun _ => Rel.ok hm
                  have hfab : Res env₁ (Expr.mkAppN (.const rl.ctor ust)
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
              rw [hx.table T hT]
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
                  refine Rel.bind (familyNeverZeroAt_rel K hTy) fun v _ => ?_
                  refine Rel.iteB v (fun _ => ?_) fun _ => Rel.ok hm
                  have hfab : Res env₁ (Expr.mkAppN (.const tbl.ctor ust)
                      (etaFabArgsE T tmaj.getAppArgs major tbl.numFields)) := by
                    refine res_mkAppN (res_const.mpr (by rw [hec]; exact hs)) fun a ha => ?_
                    rcases List.mem_append.mp ha with ha | ha
                    · exact res_getAppArgs htm a ha
                    · exact res_etaProjs hT hm _ a ha
                  exact Rel.ite (fun _ => Rel.ok hfab) fun _ => Rel.ok hm
                | _ => exact Rel.ok hm
              | none =>
              dsimp only
              refine Rel.ite (fun hA => ?_) fun _ => Rel.ok hm
              · -- `And`
                have hAs : (env₁.find? andName).isSome = true := hA ▸ hT
                refine Rel.bind (K.inferIO d hm) fun ti hti =>
                  Rel.bind (K.whnf d hti) fun tmaj htm => ?_
                cases hfa : tmaj.getAppFn with
                | const T' ust =>
                  dsimp only
                  rw [andRescueSlots_ext hx hAs]
                  refine Rel.ite (fun _ => ?_) fun _ => Rel.ok hm
                  have hfab : Res env₁ (Expr.mkAppN (.const rl.ctor ust)
                      (tmaj.getAppArgs ++ [.proj T 0 major, .proj T 1 major])) := by
                    refine res_mkAppN (res_const.mpr hs) fun a ha => ?_
                    rcases List.mem_append.mp ha with ha | ha
                    · exact res_getAppArgs htm a ha
                    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
                      rcases ha with rfl | rfl <;> exact res_proj.mpr ⟨hT, hm⟩
                  refine Rel.ite (fun _ => ?_) fun _ => Rel.ok hm
                  refine Rel.bind (K.inferIO d hfab) fun tf htf =>
                    Rel.bind (K.defeq d htm htf) fun v _ => ?_
                  refine Rel.iteB v (fun _ => ?_) fun _ => Rel.ok hm
                  refine Rel.bind (Q := TT) (Rel.ite (fun _ => proofIrrel_rel K d hfab hm)
                    fun _ => Rel.ok trivial) fun v' _ => ?_
                  exact Rel.iteB v' (fun _ => Rel.ok hfab) fun _ => Rel.ok hm
                | _ => exact Rel.ok hm
            | _ => exact Rel.ok hm
        | _ => exact Rel.ok hm

theorem litMajorToCtor_rel {e : Expr} (he : Res env₁ e) :
    Rel (Res env₁) (litMajorToCtor r₂ env₂ d e) (litMajorToCtor r₁ env₁ d e) := by
  by_cases hs : ∃ s, e = .lit (.strVal s)
  · obtain ⟨s, rfl⟩ := hs
    simp only [litMajorToCtor]
    rw [strLit_of_res hx he, strTable_of_res hx he]
    exact Rel.ite (fun _ => K.whnf d (res_strLitToConstructor he)) fun _ => Rel.ok he
  by_cases hb : ∃ b, e = .lit (.byteArrayVal b)
  · obtain ⟨b, rfl⟩ := hb
    simp only [litMajorToCtor]
    rw [byteLit_of_res hx he]
    exact Rel.ite (fun _ => Rel.ok (res_byteLitToConstructor he)) fun _ => Rel.ok he
  · have h₁ : ∀ env r, litMajorToCtor r env d e = .ok (litToCtorIfNat env e) := by
      intro env r
      cases e with
      | lit l =>
        cases l with
        | natVal _ => rfl
        | strVal s => exact absurd ⟨s, rfl⟩ hs
        | byteArrayVal b => exact absurd ⟨b, rfl⟩ hb
      | _ => rfl
    rw [h₁, h₁, litToCtorIfNat_ext hx he]
    exact Rel.ok (res_litToCtorIfNat he)

theorem projLitToCtor_rel {e : Expr} (he : Res env₁ e) :
    Rel (Res env₁) (projLitToCtor r₂ env₂ d e) (projLitToCtor r₁ env₁ d e) := by
  by_cases hs : ∃ s, e = .lit (.strVal s)
  · obtain ⟨s, rfl⟩ := hs
    simp only [projLitToCtor]
    rw [strLit_of_res hx he, strTable_of_res hx he]
    exact Rel.ite (fun _ => K.whnf d (res_strLitToConstructor he)) fun _ => Rel.ok he
  by_cases hb : ∃ b, e = .lit (.byteArrayVal b)
  · obtain ⟨b, rfl⟩ := hb
    simp only [projLitToCtor]
    rw [byteLit_of_res hx he]
    exact Rel.ite (fun _ => Rel.ok (res_byteLitToConstructor he)) fun _ => Rel.ok he
  · have h₁ : ∀ env r, projLitToCtor r env d e = .ok e := by
      intro env r
      cases e with
      | lit l =>
        cases l with
        | natVal _ => rfl
        | strVal s => exact absurd ⟨s, rfl⟩ hs
        | byteArrayVal b => exact absurd ⟨b, rfl⟩ hb
      | _ => rfl
    rw [h₁, h₁]
    exact Rel.ok he

/-- The non-K major's tail, past the rescue on the major as found. -/
theorem prepareTail_rel (mode : CheckMode) (name : Name) (isK : Bool) {rules : List RecRule}
    {mE : Expr} (hrc : ∀ rl ∈ rules, (env₁.find? rl.ctor).isSome = true)
    (hmE : Res env₁ mE) :
    Rel (Res env₁)
      (if (isCtorApp env₂ mE && !mE.isNatSuccApp) = true then pure mE
        else do if ← majorIsProof r₂ env₂ d rules mE then pure mE else
        let major₀ ← r₂.whnf d mE
        let major₁ ← litMajorToCtor r₂ env₂ d major₀
        majorToCtor mode r₂ env₂ d name isK rules major₁)
      (if (isCtorApp env₁ mE && !mE.isNatSuccApp) = true then pure mE
        else do if ← majorIsProof r₁ env₁ d rules mE then pure mE else
        let major₀ ← r₁.whnf d mE
        let major₁ ← litMajorToCtor r₁ env₁ d major₀
        majorToCtor mode r₁ env₁ d name isK rules major₁) := by
  rw [isCtorApp_ext hx hmE]
  refine Rel.ite (fun _ => Rel.ok hmE) fun _ => ?_
  refine Rel.bind (majorIsProof_rel K d hx hrc hmE) fun p _ => Rel.iteB p (fun _ => Rel.ok hmE) fun _ => ?_
  exact Rel.bind (K.whnf d hmE) fun m₀ hm₀ => Rel.bind (litMajorToCtor_rel K d hx hm₀) fun m₁ hm₁ =>
    majorToCtor_rel K d hx mode name isK hrc hm₁

theorem prepareMajor_rel (mode : CheckMode) (name : Name) (isK : Bool) {rules : List RecRule}
    {major : Expr} (hrc : ∀ rl ∈ rules, (env₁.find? rl.ctor).isSome = true)
    (hm : Res env₁ major) :
    Rel (Res env₁) (prepareMajor mode r₂ env₂ d name isK rules major)
      (prepareMajor mode r₁ env₁ d name isK rules major) := by
  unfold prepareMajor
  refine Rel.ite (fun _ => ?_) fun _ => ?_
  · refine Rel.bind (majorToCtor_rel K d hx mode name isK hrc hm) fun mk hmk => ?_
    rw [isCtorApp_ext hx hmk]
    exact Rel.ite (fun _ => litMajorToCtor_rel K d hx hmk) fun _ => Rel.ok hmk
  · dsimp only
    refine Rel.ite (fun _ => prepareTail_rel K d hx mode name isK hrc hm) fun _ =>
      Rel.bind (majorToCtor_rel K d hx mode name isK hrc hm) fun mE hmE =>
        prepareTail_rel K d hx mode name isK hrc hmE

theorem reduceNat_rel {e : Expr} (he : Res env₁ e) :
    Rel (ResO env₁) (reduceNat r₂ env₂ d e) (reduceNat r₁ env₁ d e) := by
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
            exact Rel.ok fun x h => (Option.some.inj h) ▸ res_natLit hx.facts
              (nat_of_rawNatLit hw hr) (n + 1)
        · simp only [hs, false_and, ↓reduceIte]
          refine Rel.ite (fun _ => ?_) fun _ => Rel.ok resO_none
          refine Rel.bind (K.whnf d ha) fun w hw => ?_
          cases hr : rawByteLit? w with
          | none => exact Rel.ok resO_none
          | some b =>
            rw [byteLit_ext_of_raw hx hw hr]
            exact Rel.ok fun x h => by
              split at h
              · exact (Option.some.inj h) ▸ res_natLit hx.facts (nat_of_rawByteLit hw hr) b.size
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
                  · exact (Option.some.inj h) ▸ res_natLit hx.facts (nat_of_rawByteLit hw₁ hr₁) _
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
                exact Rel.ok fun x h => res_natOpResult hx.facts hc
                  (nat_of_rawNatLit hw₁ hr₁) h

theorem iotaRec_rel (mode : CheckMode) {e : Expr} (he : Res env₁ e) :
    Rel (ResO env₁) (iotaRec mode r₂ env₂ d e) (iotaRec mode r₁ env₁ d e) := by
  unfold iotaRec
  cases hfn : e.getAppFn with
  | const c us =>
    dsimp only
    rw [hx.find_of_isSome (res_head he hfn)]
    cases hfc : env₁.find? c with
    | none => exact Rel.ok resO_none
    | some ci =>
      cases ci with
      | recInfo cv mI rP isK rules =>
        dsimp only
        have hargs := res_getAppArgs he
        refine Rel.ite (fun _ => ?_) fun _ => Rel.ok resO_none
        have hrc : ∀ rl ∈ rules, (env₁.find? rl.ctor).isSome = true := fun rl hrl => by
          obtain ⟨cvj, cnP, cnF, _, h⟩ := hx.facts.recCtors c cv mI rP isK rules hfc rl hrl
          exact res_of_find h
        refine Rel.bind (prepareMajor_rel K d hx mode c isK hrc
          (res_getD hargs res_bvar)) fun major hmaj => ?_
        cases hfm : major.getAppFn with
        | const cj usj =>
          dsimp only
          rw [hx.find_of_isSome (res_head hmaj hfm)]
          cases hfj : env₁.find? cj with
          | none => exact Rel.ok resO_none
          | some cj' =>
            cases cj' with
            | ctorInfo cvj cnP cnF induct =>
              dsimp only
              have hty : Res env₁ cvj.type := hx.facts.type hfj
              have hTs : (env₁.find? induct).isSome = true :=
                let ⟨_, hh⟩ := hx.facts.wf.ctorHead hfj
                res_head (res_piResult hty) hh
              cases hrl : rules.find? (fun r' => r'.ctor == cj) with
              | none => exact Rel.ok resO_none
              | some rl =>
                dsimp only
                have hrm : rl ∈ rules := List.mem_of_find?_eq_some hrl
                have hmargs := res_getAppArgs hmaj
                refine Rel.ite (fun _ => ?_) fun _ => Rel.ok resO_none
                have hcmp := res_recFireComparands (rl := rl) (env₁ := env₁) (cnP := cnP) (rP := rP)
                  (lps := cv.levelParams) (us := us) (cvjLps := cvj.levelParams)
                  (fun lvls pins hfi p hp => by
                    obtain ⟨-, -, hpins, -⟩ := ((hx.facts.wf.consts _ (Env.find?_mem hfc)).2.2.2.2.2
                      cv mI rP isK rules rfl rl hrm).2.2.2.2 lvls pins hfi
                    exact (hpins p hp).2.2.1) hargs
                have hres : Res env₁ (rl.iotaReduct cv.levelParams us rP
                    (e.getAppArgs.take rP ++ major.getAppArgs.drop cnP)) := by
                  rw [RecRule.iotaReduct_eq_instSpine]
                  refine res_instSpine _ (res_inst _ _
                    (Expr.constsResolve_lamBody _ (hx.facts.rhs hfc hrm))) fun a ha => ?_
                  rcases List.mem_append.mp ha with ha | ha
                  · exact res_take hargs _ a ha
                  · exact res_drop hmargs _ a ha
                refine Rel.bind (Q := TT) (Rel.ite (fun _ => ?_) fun _ => Rel.ok trivial) fun v _ =>
                  Rel.iteB v (fun _ => Rel.ok fun x h => (Option.some.inj h) ▸ hres)
                    fun _ => Rel.ok resO_none
                refine Rel.bind (iotaCaseAt_rel K hx isK hTs _) fun c3 _ => ?_
                refine Rel.iteB c3 (fun _ => ?_) fun _ => Rel.ok trivial
                refine Rel.bind Rel.triv fun v₁ _ => ?_
                refine Rel.iteB v₁ (fun _ => ?_) fun _ => Rel.ok trivial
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
theorem recEtaTele_rel (mode : CheckMode) :
    ∀ (k d : Nat) {f T : Expr}, Res env₁ f → Res env₁ T →
      Rel (ResO env₁) (recEtaTele mode r₂ env₂ k d f T) (recEtaTele mode r₁ env₁ k d f T)
  | 0, d, f, T, hf, hT => by
    unfold recEtaTele
    refine Rel.bind (iotaRec_rel K d hx mode hf) fun o ho => ?_
    cases o with
    | none => exact Rel.ok resO_none
    | some e =>
      have he : Res env₁ e := ho e rfl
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
      have hv : Res env₁ (Expr.fvar d dom) := res_fvar.mpr hd
      dsimp only
      refine Rel.bind (recEtaTele_rel mode k (d + 1) (res_app.mpr ⟨hf, hv⟩) (res_open hd hbd))
        fun o ho => ?_
      cases o with
      | none => exact Rel.ok resO_none
      | some e =>
        exact Rel.ok fun _ h => Option.some.inj h ▸
          res_lam.mpr ⟨hd, res_abstract1 d e 0 (ho e rfl)⟩
    | _ => exact Rel.ok resO_none

theorem recEtaCert_rel (mode : CheckMode) {a b : Expr} (ha : Res env₁ a) (hb : Res env₁ b) :
    Rel TT (recEtaCert mode r₂ env₂ d a b) (recEtaCert mode r₁ env₁ d a b) := by
  unfold recEtaCert
  rw [recEtaPartial_ext hx hb]
  refine Rel.ite (fun _ => Rel.ok trivial) fun _ => ?_
  cases recEtaPartial env₁ b with
  | none => exact Rel.ok trivial
  | some k =>
    dsimp only
    refine Rel.bind (K.inferIO d hb) fun tb htb =>
      Rel.bind (recEtaTele_rel K hx mode k d hb htb) fun o ho => ?_
    cases o with
    | none => exact Rel.ok trivial
    | some lam => exact K.defeq d ha (ho lam rfl)

theorem stuckIrrel_rel (mode : CheckMode) {a b : Expr} (ha : Res env₁ a) (hb : Res env₁ b) :
    Rel TT (stuckIrrel mode r₂ env₂ d a b) (stuckIrrel mode r₁ env₁ d a b) := by
  unfold stuckIrrel
  refine Rel.bind (recEtaCert_rel K d hx mode ha hb) fun v₁ _ => ?_
  refine Rel.iteB v₁ (fun _ => Rel.ok trivial) fun _ => ?_
  refine Rel.bind (recEtaCert_rel K d hx mode hb ha) fun v₂ _ => ?_
  refine Rel.iteB v₂ (fun _ => Rel.ok trivial) fun _ => ?_
  refine Rel.bind (structEtaCert_rel K d hx ha hb) fun v _ => ?_
  refine Rel.iteB v (fun _ => Rel.ok trivial) fun _ => ?_
  refine Rel.bind (structEtaCert_rel K d hx hb ha) fun v' _ => ?_
  refine Rel.iteB v' (fun _ => Rel.ok trivial) fun _ => ?_
  refine Rel.bind (structUnitCert_rel K d hx ha hb) fun v'' _ => ?_
  exact Rel.iteB v'' (fun _ => Rel.ok trivial) fun _ => proofIrrel_rel K d ha hb

theorem reduceProjCore_rel (mode : CheckMode) {sn : Name} (i : Nat) {c : Expr}
    (hsn : (env₁.find? sn).isSome = true) (hc : Res env₁ c) :
    Rel (ResO env₁) (reduceProjCore mode r₂ env₂ d sn i c) (reduceProjCore mode r₁ env₁ d sn i c) := by
  unfold reduceProjCore
  refine Rel.bind (projLitToCtor_rel K d hx hc) fun c' hc' => ?_
  rw [hx.findProj hsn]
  cases env₁.findProj? sn i with
  | none => exact Rel.ok resO_none
  | some entry =>
    dsimp only
    cases hfn : c'.getAppFn with
    | const k us =>
      dsimp only
      refine Rel.ite (fun _ => ?_) fun _ => Rel.ok resO_none
      have hcert : projCertAt env₂ mode.verifiedChecks k c'.getAppArgs =
          projCertAt env₁ mode.verifiedChecks k c'.getAppArgs := by
        unfold projCertAt projCert
        rw [hx.find_of_isSome (res_head hc' hfn)]
      rw [hcert]
      exact Rel.ite (fun _ => Rel.ok fun x h =>
        (Option.some.inj h) ▸ res_getD (res_getAppArgs hc') res_bvar) fun _ => Rel.ok resO_none
    | _ => exact Rel.ok resO_none

theorem whnfCoreBody_rel (mode : CheckMode) (c : Bool) {e : Expr} (he : Res env₁ e) :
    Rel (Res env₁) (whnfCoreBody mode r₂ env₂ c d e) (whnfCoreBody mode r₁ env₁ c d e) := by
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
    have hrest : Rel (Res env₁)
        (do match ← iotaRec mode r₂ env₂ d (.app f' a) with
          | some e'' => r₂.whnfCore c d e''
          | none => pure (.app f' a))
        (do match ← iotaRec mode r₁ env₁ d (.app f' a) with
          | some e'' => r₁.whnfCore c d e''
          | none => pure (.app f' a)) := by
      refine Rel.bind (iotaRec_rel K d hx mode (res_app.mpr ⟨hf', ha⟩)) fun o ho => ?_
      cases o with
      | none => exact Rel.ok (res_app.mpr ⟨hf', ha⟩)
      | some e'' => exact K.whnfCore c d (ho _ rfl)
    cases f' with
    | lam t body => exact K.whnfCore c d (res_instantiate1 ha body 0 (res_lam.mp hf').2)
    | _ => exact hrest
  | .proj sn i pe, he =>
    obtain ⟨hsn, hpe⟩ := res_proj.mp he
    have hrest : ∀ c', Res env₁ c' → Rel (Res env₁)
        (do match ← reduceProjCore mode r₂ env₂ d sn i c' with
          | some m' => r₂.whnfCore c d m'
          | none => pure (.proj sn i pe))
        (do match ← reduceProjCore mode r₁ env₁ d sn i c' with
          | some m' => r₁.whnfCore c d m'
          | none => pure (.proj sn i pe)) := by
      intro c' hc'
      refine Rel.bind (reduceProjCore_rel K d hx mode i hsn hc') fun o ho => ?_
      cases o with
      | none => exact Rel.ok he
      | some m' => exact K.whnfCore c d (ho _ rfl)
    cases c with
    | true => exact Rel.bind (K.whnfCore true d hpe) hrest
    | false => exact Rel.bind (K.whnf d hpe) hrest

theorem whnfLoop_rel : ∀ (n : Nat) {e : Expr}, Res env₁ e →
    Rel (Res env₁) (whnfLoop r₂ env₂ d n e) (whnfLoop r₁ env₁ d n e)
  | 0, _, _ => Rel.err _
  | n + 1, e, he => by
    simp only [whnfLoop, whnfStep]
    refine Rel.bind (K.whnfCore false d he) fun e₁ he₁ => ?_
    refine Rel.bind (reduceNat_rel K d hx he₁) fun o ho => ?_
    cases o with
    | some e₂ =>
      dsimp only
      split
      · exact Rel.ok (ho _ rfl)
      · exact whnfLoop_rel n (ho _ rfl)
    | none =>
      dsimp only
      rw [unfoldDefinition_ext hx he₁]
      cases hu : unfoldDefinition env₁ e₁ with
      | none => exact Rel.ok he₁
      | some e₂ => exact whnfLoop_rel n (res_unfoldDefinition hx he₁ hu)

omit hx in
theorem ensureSort_rel {e : Expr} (he : Res env₁ e) :
    Rel TT (ensureSort r₂ env₂ d e) (ensureSort r₁ env₁ d e) := by
  unfold ensureSort
  refine Rel.bind (K.whnf d he) fun w _ => ?_
  cases w <;> first | exact Rel.ok trivial | exact Rel.err _

end Bodies

theorem checkGuardRows_rel (K : KR env₁ r₂ r₁) {inf₂ inf₁ : Nat → Expr → CheckM Expr}
    (hinf : ∀ d {e}, Res env₁ e → Rel (Res env₁) (inf₂ d e) (inf₁ d e)) (guardSort : Level) :
    ∀ (rows : List (Nat × Expr)), (∀ row ∈ rows, Res env₁ row.2) →
      Rel TT (checkGuardRows inf₂ r₂.whnf guardSort rows) (checkGuardRows inf₁ r₁.whnf guardSort rows)
  | [], _ => Rel.ok trivial
  | (d, dom) :: rest, h => by
    simp only [checkGuardRows]
    have hd : Res env₁ dom := h (d, dom) List.mem_cons_self
    refine Rel.bind (hinf d hd) fun t ht => Rel.bind (K.whnf d ht) fun w _ => ?_
    cases w with
    | sort u =>
      dsimp only
      have hr := checkGuardRows_rel K hinf guardSort rest
        (fun row hrow => h row (List.mem_cons_of_mem _ hrow))
      refine Rel.ite (fun _ => hr) fun _ => Rel.err _
    | _ => exact Rel.err _

theorem projGuardSort_rel (K : KR env₁ r₂ r₁) {cvT : ConstantVal} {caps : IndCaps} {us : List Level}
    (hT : Res env₁ cvT.type) :
    Rel TT (projGuardSort r₂.whnf cvT caps us) (projGuardSort r₁.whnf cvT caps us) := by
  unfold projGuardSort
  split
  · exact Rel.ok trivial
  · refine Rel.bind (formerSortLoop_rel K _ 0 (res_inst _ _ hT)) fun w _ => ?_
    cases w with
    | some s => exact Rel.ok trivial
    | none => exact Rel.err _

theorem checkProjGuard_rel (K : KR env₁ r₂ r₁) (hx : EnvExt env₁ env₂)
    {inf₂ inf₁ : Nat → Expr → CheckM Expr}
    (hinf : ∀ d {e}, Res env₁ e → Rel (Res env₁) (inf₂ d e) (inf₁ d e)) {T : Name} {i : Nat}
    {entry : ProjEntry} (hfp : env₁.findProj? T i = some entry) (us : List Level) :
    Rel TT (checkProjGuard inf₂ r₂.whnf env₂ entry us) (checkProjGuard inf₁ r₁.whnf env₁ entry us) := by
  unfold checkProjGuard
  have hst : (env₁.find? entry.structName).isSome = true := by
    obtain ⟨tbl, hT, -, rfl⟩ := Env.findProj?_some hfp
    exact (hx.facts.wf.table hT).1
  rw [hx.find_of_isSome hst, projGuardRows_ext hx (hx.facts.entryCtors hfp)]
  cases hfs : env₁.find? entry.structName with
  | none => exact Rel.err _
  | some ci =>
    cases ci with
    | indInfo cvT caps =>
      dsimp only
      refine Rel.bind (projGuardSort_rel K (hx.facts.type hfs)) fun o _ => ?_
      cases o with
      | none => exact Rel.ok trivial
      | some guardSort =>
        dsimp only
        cases hr : projGuardRows env₁.find? entry us with
        | none => exact Rel.err _
        | some rows => exact checkGuardRows_rel K hinf guardSort rows (res_projGuardRows hx.facts hr)
    | _ => exact Rel.err _

/-- A `.const` node's type. -/
theorem inferConst_rel (hx : EnvExt env₁ env₂) {n : Name} {us : List Level}
    (hn : (env₁.find? n).isSome = true) :
    Rel (Res env₁)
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
  rw [hx.find_of_isSome hn]
  cases hf : env₁.find? n with
  | none => exact Rel.err _
  | some ci =>
    dsimp only
    refine Rel.ite (fun _ => Rel.ok (res_inst _ _ (hx.facts.type hf))) fun _ => ?_
    exact Rel.bind (Q := TT) (Rel.err _) fun _ _ => Rel.ok (res_inst _ _ (hx.facts.type hf))

/-- A `.proj` node's type at its inferred subject type. -/
theorem res_typeAt (hf : StoredFacts env₁) {T : Name} {i : Nat} {entry : ProjEntry}
    (hfp : env₁.findProj? T i = some entry) (us : List Level) {targs : List Expr} {pe : Expr}
    (hlen : targs.length = entry.numParams) (ht : ∀ a ∈ targs, Res env₁ a) (hpe : Res env₁ pe) :
    Res env₁ (entry.typeAt us targs pe) := by
  rw [ProjEntry.typeAt_eq_instSpine entry us hlen pe]
  refine res_instSpine _ (res_inst _ _ (hf.entryBody hfp)) fun a ha => ?_
  rcases List.mem_append.mp ha with ha | ha
  · exact ht a ha
  · rw [List.mem_singleton.mp ha]; exact hpe

section Infer

variable (K : KR env₁ r₂ r₁) (hx : EnvExt env₁ env₂)
include K hx

theorem inferBody_rel (d : Nat) {e : Expr} (he : Res env₁ e) :
    Rel (Res env₁) (inferBody r₂ env₂ d e) (inferBody r₁ env₁ d e) := by
  match e, he with
  | .sort _, _ => exact Rel.ok res_sort
  | .bvar _, _ => exact Rel.err _
  | .fvar idx ty, he =>
    exact Rel.ite (fun _ => Rel.ok (res_fvar.mp he)) fun _ => Rel.err _
  | .const n us, he => exact inferConst_rel hx (res_const.mp he)
  | .lit (.natVal v), he =>
    simp only [inferBody]
    rw [natLit_of_res hx he]
    simp only [Res, Expr.constsResolve, Bool.and_eq_true] at he
    exact Rel.ite (fun _ => Rel.ok (res_const.mpr he.1.1)) fun _ => Rel.err _
  | .lit (.strVal v), he =>
    simp only [inferBody]
    rw [strLit_of_res hx he, strTable_of_res hx he]
    simp only [Res, Expr.constsResolve] at he
    exact Rel.ite (fun _ => Rel.ok (res_const.mpr (strLitStored_iff.mp he).2.1)) fun _ => Rel.err _
  | .lit (.byteArrayVal v), he =>
    simp only [inferBody]
    rw [byteLit_of_res hx he]
    simp only [Res, Expr.constsResolve] at he
    exact Rel.ite (fun _ => Rel.ok (res_const.mpr (byteLitStored_iff.mp he).2.2.2.1))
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
        refine Rel.bind (checkProjGuard_rel K hx K.inferIO hfp us) fun _ _ => ?_
        exact Rel.ok (res_typeAt hx.facts hfp us h.2.1 (res_getAppArgs hte) hpe)
    | _ => exact Rel.err _
  | .letE ty v b, he =>
    obtain ⟨hty, hv, hb⟩ := res_let.mp he
    refine Rel.bind (K.infer d hty) fun s hs => Rel.bind (ensureSort_rel K d hs) fun _ _ => ?_
    refine Rel.bind (K.infer d hv) fun tv htv => Rel.bind (K.defeq d htv hty) fun w _ => ?_
    dsimp only
    cases w
    · exact Rel.err _
    · exact K.infer d (res_instantiate1 hv b 0 hb)

theorem inferBodyIO_rel (d : Nat) {e : Expr} (he : Res env₁ e) :
    Rel (Res env₁) (inferBodyIO r₂.ioView env₂ d e) (inferBodyIO r₁.ioView env₁ d e) := by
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
    simp only [Res, Expr.constsResolve, Bool.and_eq_true] at he
    exact Rel.ite (fun _ => Rel.ok (res_const.mpr he.1.1)) fun _ => Rel.err _
  | .lit (.strVal v), he =>
    simp only [inferBodyIO]
    rw [strLit_of_res hx he, strTable_of_res hx he]
    simp only [Res, Expr.constsResolve] at he
    exact Rel.ite (fun _ => Rel.ok (res_const.mpr (strLitStored_iff.mp he).2.1)) fun _ => Rel.err _
  | .lit (.byteArrayVal v), he =>
    simp only [inferBodyIO]
    rw [byteLit_of_res hx he]
    simp only [Res, Expr.constsResolve] at he
    exact Rel.ite (fun _ => Rel.ok (res_const.mpr (byteLitStored_iff.mp he).2.2.2.1))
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
        refine Rel.bind (checkProjGuard_rel KI hx KI.infer hfp us) fun _ _ => ?_
        exact Rel.ok (res_typeAt hx.facts hfp us h.2.1 (res_getAppArgs hte) hpe)
    | _ => exact Rel.err _
  | .letE ty v b, he =>
    obtain ⟨-, hv, hb⟩ := res_let.mp he
    exact KI.infer d (res_instantiate1 hv b 0 hb)

end Infer

end ConLeche.Verify
