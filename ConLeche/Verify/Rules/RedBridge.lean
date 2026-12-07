module

public import ConLeche.Verify.Rules.Defs
import ConLeche.Verify.Rules.Certs
import ConLeche.Rules.Derived
import ConLeche.Verify.InferLemmas

public section

/-!
# The reduction bridges (task #305, lane B2)

The `whnfCore` and `whnf` bodies over a record whose slots are bridged,
through the reduction helpers: literal acceleration, the literal
expansions, the projection certificate, the stuck-major rescues, the
major's preparation, ι, and the two loops.

Inversions (all over the record): `whnfCoreBody_app_inv` (the `.app`
clause: β, ι, stuck), `whnfCoreBody_proj_inv` (the `.proj` clause),
`whnfCoreBody_letE_inv`, `whnfStep_inv`,
`whnfLoopFuel_succ`, `reduceNat`'s branches (no inversion lemma:
split inline), `litMajorToCtor_inv`, `projLitToCtor_inv`,
`projCertAt_verified_inv`, `majorToCtor_inv`,
`prepareMajor_ind`, `iotaRec_inv`, `iotaIndexOk_inv`.
-/

namespace ConLeche.Rules

variable {μ : CheckMode} {eager : Bool} {env : Env} {r : CoreFns}

/-- `reduceNat` ⇒ `Red.natSucc` / `Red.byteSize` / `Red.natOp` / `Red.byteGet` (the
accelerated shapes). -/
theorem reduceNat_bridge (hw : WhnfBridge env r.whnf)
    {d : Nat} {e e₂ : Expr}
    (h : reduceNat r env d e = .ok (some e₂)) :
    Red env d e e₂ := by
  match e, h with
  | .app (.const c []) a, h =>
    simp only [reduceNat, Bind.bind, Except.bind] at h
    split at h
    · next hcond =>
      obtain ⟨rfl, hnat⟩ := hcond
      cases hwa : r.whnf d a with
      | error err => rw [hwa] at h; exact nomatch h
      | ok a0 =>
      rw [hwa] at h
      dsimp only at h
      cases hra : rawNatLit? a0 with
      | none => rw [hra] at h; simp [pure, Except.pure] at h
      | some n =>
        rw [hra] at h
        simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h
        subst h
        exact .natSucc hnat (hw hwa) hra
    · split at h
      · next hc =>
        subst hc
        cases hwa : r.whnf d a with
        | error err => rw [hwa] at h; exact nomatch h
        | ok a0 =>
        rw [hwa] at h
        dsimp only at h
        cases hra : rawByteLit? a0 with
        | none => rw [hra] at h; simp [pure, Except.pure] at h
        | some b =>
          rw [hra] at h
          by_cases hst : byteLitStored env = true
          · simp only [hst, ↓reduceIte, pure, Except.pure, Except.ok.injEq,
              Option.some.injEq] at h
            subst h
            exact .byteSize hst (hw hwa) hra
          · simp [hst, pure, Except.pure] at h
      · simp [pure, Except.pure] at h
  | .app (.app (.const c []) a) b, h =>
    simp only [reduceNat, Bind.bind, Except.bind] at h
    split at h
    · next hnames =>
      have hmem : c ∈ natBinOpNames := by
        rcases hnames with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      cases hwa : r.whnf d a with
      | error err => rw [hwa] at h; exact nomatch h
      | ok a0 =>
      rw [hwa] at h
      dsimp only at h
      cases hra : rawNatLit? a0 with
      | none => rw [hra] at h; simp [pure, Except.pure] at h
      | some n₁ =>
      rw [hra] at h
      dsimp only at h
      cases hwb : r.whnf d b with
      | error err => rw [hwb] at h; exact nomatch h
      | ok b0 =>
      rw [hwb] at h
      dsimp only at h
      cases hrb : rawNatLit? b0 with
      | none => rw [hrb] at h; simp [pure, Except.pure] at h
      | some n₂ =>
        rw [hrb] at h
        dsimp only at h
        cases hres : natOpResult c n₁ n₂ with
        | none => rw [hres] at h; simp [pure, Except.pure] at h
        | some r =>
          rw [hres] at h
          simp only [pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h
          subst h
          exact .natOp hmem (hw hwa) hra (hw hwb) hrb hres
    · split at h
      · next hc =>
        subst hc
        cases hwa : r.whnf d a with
        | error err => rw [hwa] at h; exact nomatch h
        | ok a0 =>
        rw [hwa] at h
        dsimp only at h
        cases hra : rawByteLit? a0 with
        | none => rw [hra] at h; simp [pure, Except.pure] at h
        | some ba =>
        rw [hra] at h
        dsimp only at h
        cases hwb : r.whnf d b with
        | error err => rw [hwb] at h; exact nomatch h
        | ok b0 =>
        rw [hwb] at h
        dsimp only at h
        cases hrb : rawNatLit? b0 with
        | none => rw [hrb] at h; simp [pure, Except.pure] at h
        | some n =>
          rw [hrb] at h
          by_cases hst : byteLitStored env = true
          · simp only [hst, ↓reduceIte, pure, Except.pure, Except.ok.injEq,
              Option.some.injEq] at h
            subst h
            exact .byteGet hst (hw hwa) hra (hw hwb) hrb
          · simp [hst, pure, Except.pure] at h
      · simp [pure, Except.pure] at h
  | .bvar _, h | .fvar _ _, h | .sort _, h | .lam _ _, h
  | .forallE _ _, h | .letE _ _ _, h | .lit _, h
  | .proj _ _ _, h | .const _ _, h =>
    simp [reduceNat, pure, Except.pure] at h
  | .app (.bvar _) _, h | .app (.fvar _ _) _, h
  | .app (.sort _) _, h | .app (.lam _ _) _, h
  | .app (.forallE _ _) _, h | .app (.letE _ _ _) _, h
  | .app (.lit _) _, h | .app (.proj _ _ _) _, h =>
    simp [reduceNat, pure, Except.pure] at h
  | .app (.const c (_ :: _)) _, h =>
    simp [reduceNat, pure, Except.pure] at h
  | .app (.app (.bvar _) _) _, h | .app (.app (.fvar _ _) _) _, h
  | .app (.app (.sort _) _) _, h | .app (.app (.app _ _) _) _, h
  | .app (.app (.lam _ _) _) _, h
  | .app (.app (.forallE _ _) _) _, h
  | .app (.app (.letE _ _ _) _) _, h
  | .app (.app (.lit _) _) _, h
  | .app (.app (.proj _ _ _) _) _, h =>
    simp [reduceNat, pure, Except.pure] at h
  | .app (.app (.const c (_ :: _)) _) _, h =>
    simp [reduceNat, pure, Except.pure] at h

/-- `litMajorToCtor` ⇒ `Red.litToCtorIfNat` or `Red.strLitWhnf`
(`litMajorToCtor_inv`). -/
theorem litMajorToCtor_bridge (hw : WhnfBridge env r.whnf)
    {d : Nat} {e e₁ : Expr}
    (h : litMajorToCtor r env d e = .ok e₁) :
    Red env d e e₁ := by
  rcases litMajorToCtor_inv h with rfl | ⟨s, rfl, hsup, hwh⟩ | ⟨b, rfl, hsup, rfl⟩
  · exact .litToCtorIfNat e
  · exact .strLitWhnf hsup (hw hwh)
  · exact .byteLit hsup

/-- `projLitToCtor` ⇒ `Red.refl` or `Red.strLitWhnf`
(`projLitToCtor_inv`). -/
theorem projLitToCtor_bridge (hw : WhnfBridge env r.whnf)
    {d : Nat} {e e₁ : Expr}
    (h : projLitToCtor r env d e = .ok e₁) :
    Red env d e e₁ := by
  rcases projLitToCtor_inv h with rfl | ⟨s, rfl, hsup, hwh⟩ | ⟨b, rfl, hsup, rfl⟩
  · exact .refl
  · exact .strLitWhnf hsup (hw hwh)
  · exact .byteLit hsup

/-- `majorToCtor` ⇒ `Red.refl` or one of the three rescues
(`majorToCtor_inv`; the K and `And` rescues' proof-irrelevance
certificate becomes the `DefEq fab major` premise through
`proofIrrel_bridge`).

**`hrec`**: the three `Red.rescue*` rules open with `env.find? recName
= some (.recInfo cv mI rP isK [rl])` — the rule bit `isK` is
honest only at a stored recursor, which is what the soundness lane
reads them from.  `majorToCtor` itself ignores its `_recName` argument
(`Core.lean:556`), so the inversion cannot supply the fact and the
caller must: `iotaRec_inv` hands it over at the one site that runs the
chain (through `prepareMajor_bridge`, which passes it through). -/
theorem majorToCtor_bridge (hw : WhnfBridge env r.whnf)
    (hd : DefEqBridge env r.defeq) (hio : InferIOBridge env r.inferIO)
    {d : Nat} {recName : Name} {isK : Bool} {rules : List RecRule} {major major' : Expr}
    (hrec : ∃ cv mI rP, env.find? recName = some (.recInfo cv mI rP isK rules))
    (h : majorToCtor .verified r env d recName isK rules major = .ok major') :
    Red env d major major' := by
  obtain ⟨cv, mI, rP, hfr⟩ := hrec
  rcases majorToCtor_inv h with rfl | ⟨hsc1, hsc2, hsc3, rl, cvj, cnP, cnF,
    tmaj₀, tmaj, T, ust, cvT, caps, rfl, hfj, hfT, hinf, hwh, hfn, harm⟩
  · exact .refl
  rcases harm with ⟨hk, hlps, hle, rfl, ⟨tf, htf, hdq⟩, hpirr⟩ |
    ⟨tbl, heta, hlen, hlps, rfl⟩ |
    ⟨rfl, hlen, hlps, hslots, rfl, ⟨tf, htf, hdq⟩, hpirr⟩
  · -- the major's half of the `proofIrrel (fab, major)` run: a proof
    obtain ⟨-, -, -, tb, stb, vT, -, -, -, -, htb, hstb, hwstb, hvT⟩ :=
      proofIrrel_inv (hpirr rfl)
    exact .rescueK hfr hk hfj hfT (hio hinf) (hw hwh) hfn
      hlps hle rfl hsc1 hsc2 hsc3
      (hio htf) (hd hdq) (hio htb)
      (hio hstb) (hw hwstb) hvT
  · exact .rescueEta hfr hfj hfT heta (hio hinf) (hw hwh)
      hfn hlen hlps rfl hsc1 hsc2 hsc3
  · obtain ⟨-, -, -, tb, stb, vT, -, -, -, -, htb, hstb, hwstb, hvT⟩ :=
      proofIrrel_inv (hpirr rfl)
    exact .rescueAnd hfr hfj hfT (hio hinf) (hw hwh) hfn
      hlen hlps hslots rfl hsc1 hsc2 hsc3
      (hio htf) (hd hdq) (hio htb)
      (hio hstb) (hw hwstb) hvT

/-- `prepareMajor` ⇒ a `Red` chain (`prepareMajor_ind` with the
motive `Red env d a ·`: each of the three steps is a `Red.trans`).
`hrec` is `majorToCtor_bridge`'s, passed through. -/
theorem prepareMajor_bridge (hw : WhnfBridge env r.whnf)
    (hd : DefEqBridge env r.defeq) (hio : InferIOBridge env r.inferIO)
    {d : Nat} {recName : Name} {isK : Bool} {rules : List RecRule} {a m : Expr}
    (hrec : ∃ cv mI rP, env.find? recName = some (.recInfo cv mI rP isK rules))
    (h : prepareMajor .verified r env d recName isK rules a = .ok m) :
    Red env d a m :=
  prepareMajor_ind h (Red env d a)
    (fun hwh hp => .trans hp (hw hwh))
    (fun hl hp => .trans hp (litMajorToCtor_bridge hw hl))
    (fun hm hp => .trans hp (majorToCtor_bridge hw hd hio hrec hm))
    .refl

/-- Level instantiation keeps a telescope's syntactic arity. -/
theorem peelPis_isSome_instantiateLevelParams (ks : List Name) (us : List Level) :
    ∀ (k : Nat) {e : Expr}, (Expr.peelPis k e).isSome = true →
      (Expr.peelPis k (e.instantiateLevelParams ks us)).isSome = true
  | 0, _, _ => rfl
  | k + 1, .forallE _ b, h => by
    simp only [Expr.instantiateLevelParams, Expr.peelPis] at h ⊢
    exact peelPis_isSome_instantiateLevelParams ks us k h
  | _ + 1, .bvar _, h | _ + 1, .fvar _ _, h | _ + 1, .sort _, h
  | _ + 1, .const _ _, h | _ + 1, .app _ _, h | _ + 1, .lam _ _, h
  | _ + 1, .letE _ _ _, h | _ + 1, .lit _, h | _ + 1, .proj _ _ _, h => by
    simp [Expr.peelPis] at h

/-- The walk to a family's sort is `FormerSort`. -/
theorem formerSortLoop_bridge (hw : WhnfBridge env r.whnf) :
    ∀ {n d : Nat} {e : Expr} {s : Level},
      formerSortLoop r.whnf d n e = .ok (some s) →
      FormerSort env d n e s
  | 0, d, e, s, h => by
    unfold formerSortLoop at h
    cases hr : r.whnf d e with
    | error err => rw [hr] at h; exact nomatch h
    | ok w =>
      rw [hr] at h
      cases w with
      | sort s' =>
        cases Option.some.inj (Except.ok.inj h)
        exact .sort (hw hr)
      | _ => exact nomatch h
  | n + 1, d, e, s, h => by
    unfold formerSortLoop at h
    cases hr : r.whnf d e with
    | error err => rw [hr] at h; exact nomatch h
    | ok w =>
      rw [hr] at h
      cases w with
      | forallE dom b => exact .pi (hw hr) (formerSortLoop_bridge hw h)
      | _ => exact nomatch h

/-- A family's sort reached at a use: never zero, by the type's shape or by the
walk. -/
theorem formerNeverZeroAt_bridge (hw : WhnfBridge env r.whnf)
    {cvT : ConstantVal} {caps : IndCaps} {us : List Level}
    (h : formerNeverZeroAt r.whnf cvT caps us = .ok true) :
    formerNeverZero cvT us = true ∨
      formerResSort cvT.type = none ∧ ∃ s, FormerSort env 0 (caps.nparams + caps.nIdx)
          (cvT.type.instantiateLevelParams cvT.levelParams us) s ∧
        (Level.zeronessOf s).isNever = true := by
  unfold formerNeverZeroAt at h
  split at h
  · exact .inl (Except.ok.inj h)
  · next hnone =>
    cases hr : formerSortLoop r.whnf 0
        (caps.nparams + caps.nIdx) (cvT.type.instantiateLevelParams cvT.levelParams us) with
    | error err => rw [hr] at h; exact nomatch h
    | ok o =>
      rw [hr] at h
      cases o with
      | none => exact nomatch h
      | some s => exact .inr ⟨hnone, s, formerSortLoop_bridge hw hr, Except.ok.inj h⟩

/-- The ι case split's verdict is `IotaCase`. -/
theorem iotaCase3At_bridge (hw : WhnfBridge env r.whnf)
    {isK : Bool} {induct : Name} {us : List Level} {c3 : Bool}
    (h : iotaCase3At r.whnf env.find? isK induct us = .ok c3) :
    IotaCase env isK induct us c3 := by
  cases c3 with
  | true => exact .three
  | false =>
    unfold iotaCase3At at h
    split at h
    · next hk => rw [show isK = true from hk]; exact .k
    · next hk =>
      rw [show isK = false by simpa using hk]
      split at h
      · next cvT caps hfam =>
        split at h
        · next hlen =>
          cases hr : formerNeverZeroAt r.whnf cvT caps us with
          | error err => rw [hr] at h; exact nomatch h
          | ok nz =>
            rw [hr] at h
            have hnz : nz = true := by
              cases nz with
              | true => rfl
              | false => exact nomatch h
            subst hnz
            have hlen' : cvT.levelParams.length = us.length := by simpa using hlen
            rcases formerNeverZeroAt_bridge hw hr with h' | ⟨hnone, s, hs, hn⟩
            · exact .never hfam hlen' h'
            · exact .walk hfam hlen' hnone hs hn
        · exact nomatch h
      · exact nomatch h


/-- The ι case split at the stored facts first is `IotaCaseS`. -/
theorem iotaCaseAt_bridge (hw : WhnfBridge env r.whnf)
    {isK : Bool} {induct : Name} {us : List Level} {c3 : Bool}
    (h : iotaCaseAt r.whnf env.find? isK induct us = .ok c3) :
    IotaCaseS env isK induct us c3 := by
  unfold iotaCaseAt at h
  split at h
  · next hn =>
    cases Except.ok.inj h
    exact .stored hn
  · exact .use (iotaCase3At_bridge hw h)
/-- `iotaRec` ⇒ `Red.iota` (`iotaRec_inv`, `prepareMajor_bridge`,
`defEqList_bridge`, the arity-checked recursor spine, and at a case-3 redex
`iotaCertsFull_bridge` and `iotaIndexOk_inv`). -/
theorem iotaRec_bridge (hw : WhnfBridge env r.whnf)
    (hd : DefEqBridge env r.defeq) (hi : InferBridge env r.infer)
    (hio : InferIOBridge env r.inferIO)
    {d : Nat} {e e'' : Expr}
    (h : iotaRec .verified r env d e = .ok (some e'')) :
    Red env d e e'' := by
  obtain ⟨c, us, cv, mI, rP, isK, rules, major, cj, usj, cvj, cnP, cnF, induct, rl,
    hfn, hfc, hlen, hlvl, hprep, hmfn, hfj, hrule, hml, h3, rfl⟩ := iotaRec_inv h
  have hmaj : Red env d (e.getAppArgs.getD mI (.bvar 0)) major :=
    prepareMajor_bridge hw hd hio ⟨cv, mI, rP, hfc⟩ hprep
  -- the arity-checked recursor spine's arity: the checker's test on the
  -- stored type (task #342 L18)
  have harity : (Expr.peelPis e.getAppArgs.length
      (cv.type.instantiateLevelParams cv.levelParams us)).isSome = true := by
    rw [hlen]
    exact peelPis_isSome_instantiateLevelParams _ _ _ (iotaRec_arity h hfn hfc)
  obtain ⟨c3, hrun, h3⟩ := h3 rfl
  have hcase := iotaCaseAt_bridge hw hrun
  cases c3 with
  | true =>
    obtain ⟨hlev, hpeq, hcerts, hidx⟩ := h3 rfl
    by_cases hne : mI = rP
    · exact .iota (residual := .bvar 0) hfn hfc hlen hlvl hmaj hmfn hfj hrule hml hcase
        (fun _ => hlev) (fun _ => defEqList_bridge hd hpeq)
        harity
        (fun _ => iotaCertsFull_bridge hd hi hcerts)
        (fun _ hc => absurd hne hc) (fun _ hc => absurd hne hc)
    · obtain ⟨residual, hres, hdl⟩ := iotaIndexOk_inv hidx hne
      exact .iota hfn hfc hlen hlvl hmaj hmfn hfj hrule hml hcase
        (fun _ => hlev) (fun _ => defEqList_bridge hd hpeq)
        harity
        (fun _ => iotaCertsFull_bridge hd hi hcerts)
        (fun _ _ => hres) (fun _ _ => defEqList_bridge hd hdl)
  | false =>
    exact .iota (residual := .bvar 0) hfn hfc hlen hlvl hmaj hmfn hfj hrule hml hcase
      (fun hc => nomatch hc) (fun hc => nomatch hc)
      harity
      (fun hc => nomatch hc)
      (fun hc => nomatch hc) (fun hc => nomatch hc)

/-- A firing projection rule (`reduceProjCore`) is a `Red` chain: the
string-literal expansion, then `Red.proj` under its certificate. -/
theorem reduceProjCore_bridge (hw : WhnfBridge env r.whnf)
    {d : Nat} {sn : Name} {i : Nat} {c m : Expr}
    (h : reduceProjCore .verified r env d sn i c = .ok (some m)) :
    Red env d (.proj sn i c) m := by
  obtain ⟨e₃, us, entry, hlit, hfn, hfp, hi, hlen, hus, rfl, hcert⟩ :=
    reduceProjCore_inv h
  obtain ⟨cvC, nP, nF, _, hc, harity⟩ := projCertAt_verified_inv hcert
  exact .trans (.projArg (projLitToCtor_bridge hw hlit))
    (.proj hfp hfn hi hlen hus hc
      (peelPis_isSome_instantiateLevelParams _ _ _ harity))

/-- **The `whnfCore` body is bridged**: the eleven shapes
(`whnfCoreBody_app_inv`, `whnfCoreBody_proj_inv`, the six leaves,
`whnfCoreBody_letE_inv`, the `.bvar` throw). -/
theorem whnfCoreBody_bridge (hwc : WhnfCoreBridge env r.whnfCore)
    (hw : WhnfBridge env r.whnf) (hd : DefEqBridge env r.defeq)
    (hi : InferBridge env r.infer) (hio : InferIOBridge env r.inferIO) :
    WhnfCoreBridge env (whnfCoreBody .verified r env) := by
  intro c d e e' h
  match e, h with
  | .sort _, h | .fvar _ _, h | .forallE _ _, h | .lam _ _, h
  | .const _ _, h | .lit _, h =>
    cases Except.ok.inj h; exact .refl
  | .bvar _, h =>
    simp [whnfCoreBody, throw, throwThe, MonadExceptOf.throw] at h
  | .letE _ _ _, h => exact .trans .zeta (hwc (whnfCoreBody_letE_inv h))
  | .app f a, h =>
    obtain ⟨f', hf, hcase⟩ := whnfCoreBody_app_inv h
    have hRf : Red env d (.app f a) (.app f' a) := .appFn (hwc hf)
    rcases hcase with ⟨ty, body, rfl, hbody⟩ | ⟨e'', hiota, hcont⟩ | rfl
    · refine .trans hRf (.trans ?_ (hwc hbody))
      exact .beta
    · exact .trans hRf (.trans (iotaRec_bridge hw hd hi hio hiota) (hwc hcont))
    · exact hRf
  | .proj sn i pe, h =>
    obtain ⟨e₂, hst, hcase⟩ := whnfCoreBody_proj_inv h
    have hR : Red env d (.proj sn i pe) (.proj sn i e₂) := by
      rcases hst with ⟨-, h2⟩ | ⟨-, h2⟩
      · exact .projArg (hwc h2)
      · exact .projArg (hw h2)
    rcases hcase with rfl | ⟨m, hr, hcont⟩
    · exact .refl
    · exact .trans hR (.trans (reduceProjCore_bridge hw hr) (hwc hcont))

/-- One `whnfStep` under a bridged continuation is a `Red` chain
(`whnfStep_inv`: `whnfCore`, then acceleration (a literal is final) or δ
into `k`, or the fixpoint). -/
theorem whnfStep_bridge (hwc : WhnfCoreBridge env r.whnfCore) (hw : WhnfBridge env r.whnf)
    {d : Nat} {k : Expr → CheckM Expr}
    (hk : ∀ {e e' : Expr}, k e = .ok e' → Red env d e e')
    {e e' : Expr}
    (h : whnfStep r env d k e = .ok e') :
    Red env d e e' := by
  obtain ⟨e₁, hwc₁, hrest⟩ := whnfStep_inv h
  have h₁ : Red env d e e₁ := hwc hwc₁
  rcases hrest with ⟨e₂, hnat, ⟨-, rfl⟩ | hk₂⟩ | ⟨-, e₂, hδ, hk₂⟩ | ⟨-, -, rfl⟩
  · exact .trans h₁ (reduceNat_bridge hw hnat)
  · exact .trans h₁ (.trans (reduceNat_bridge hw hnat) (hk hk₂))
  · exact .trans h₁ (.trans (.delta hδ) (hk hk₂))
  · exact h₁

/-- The loop at every budget. -/
theorem whnfLoop_bridge (hwc : WhnfCoreBridge env r.whnfCore) (hw : WhnfBridge env r.whnf)
    {d : Nat} : ∀ (n : Nat) {e e' : Expr},
      whnfLoop r env d n e = .ok e' →
      Red env d e e'
  | 0, _, _, h => by
    simp [whnfLoop, throw, throwThe, MonadExceptOf.throw] at h
  | n + 1, _, _, h => whnfStep_bridge hwc hw (whnfLoop_bridge hwc hw n) h

/-- **The `whnf` body is bridged**: the loop at its budget. -/
theorem whnfBody_bridge (hwc : WhnfCoreBridge env r.whnfCore) (hw : WhnfBridge env r.whnf) :
    WhnfBridge env (whnfBody r env) := by
  intro d e e' h
  exact whnfLoop_bridge hwc hw _ h

end ConLeche.Rules
