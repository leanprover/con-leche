module

public import ConLeche.Model.Inductives.BlockAccSyn
public import ConLeche.Model.Inductives.ContAcc
public import ConLeche.Model.Capstone
import ConLeche.Model.Inductives.PosDerivShape
import ConLeche.Verify.Inductives.NestCallSyn
import ConLeche.Model.Rules.Sound
import ConLeche.Verify.LooseBVar

public section

/-!
# A uniform block's hole fit is accessible, from its positivity run (task NOTERM, L5 Block
install, lane A)

The value form of `BlockAccRun.lean`/`BlockAccRunCont.lean`: at the run's datum
(`BlockData.ofRun`) the obligation `hfitAcc` of `BlockData.lfpClause`, for flat and nested
blocks, from the positivity stage's derivation of every member constructor
(`checkBlockPositivity_derivS`, `BlockAccSyn.lean`):

* **the walk** (`posD_acc` at the root, the datum's accessibility relation lifted to the hole
  frames, `LfpDatum.holeRelAS_accRel`): every field accessible under the earlier ones
  (`teleAccF_of_piAccThen`), and the walk's outputs reading as its inputs at the frames
  (`OutTele`, what the constructors' lane reads for the fields' sizes);
* **the outputs, not the inputs, are the telescope the producer reads** (`teleAccF_out`,
  `teleEq_out`): an ordinary field's output names no hole, its input may (a hole under a redex the
  walk reduces away), and the producer (`LfpDatum.fitAcc_of_teleAccF`) asks the ordinary domains
  to read no hole at ANY hole list;
* **U4** (`tment_of_ment`): a bound, or an ordinary output, reads only the parameters and the
  ordinary earlier fields — an earlier field the normal form never uses later (`structUsedLater`)
  is not mentioned (`u4_nestOccAt` on the opened normal form, `memberCtorD_open`);
* **the result indices** read no hole (the `ctors` rule's hole-free indices), so they read alike
  at any two tuples' holes;
* **the reduction soundness** the whnf step reads is `Rules.red_sound` at the model
  (`redSoundS_of`).

The crest's readings at the hole frames (the datum's fields, its result indices, the crest a
graded type there, its fields small along the relation) are the constructors' lane's (C): they
are premises here (`RootReads`).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS TeleEq)
open ConLeche (Env Expr Name Level ConstantVal CheckM NestCtx NestHole NestFieldKind BlockShape
  PosD PosJ PosTree pureOps openPisAtFvars ρ₀)

universe w

variable {V : Type w} [SetTheory V]

/-! ## The reduction soundness -/

/-- **The whnf step's reduction soundness** at a model valued as the base off its stored names. -/
theorem redSoundS_of {env : Env} (m : EnvModel V env) (hoff : OffBase env m.M)
    (φ : Name → Nat) : RedSound m.M φ env :=
  fun h => Rules.red_sound m (rulesInputsS_of m hoff φ) h

/-! ## Telescope equality -/

theorem teleEq_trans : ∀ {n : Nat} {T T' T'' : TeleS V n}, TeleEq T T' → TeleEq T' T'' →
    TeleEq T T''
  | _, .nil, .nil, .nil, _, _ => trivial
  | _, .cons _ _, .cons _ _, .cons _ _, h, h' => by
    obtain ⟨rfl, h1⟩ := ConLeche.SetTheory.Tower.TeleEq_cons.mp h
    obtain ⟨rfl, h2⟩ := ConLeche.SetTheory.Tower.TeleEq_cons.mp h'
    exact ConLeche.SetTheory.Tower.TeleEq_cons.mpr ⟨rfl, fun a ha => teleEq_trans (h1 a ha) (h2 a ha)⟩

/-! ## The walk's outputs -/

section Out

variable {M : Name → List Nat → V} {φ : Name → Nat} {ctx : NestCtx} {prog : List NestHole}

/-- **A walked field's output, positionally**: bvar-closed, scoped at its depth, hole-free at an
ordinary kind. -/
theorem OutTele.get :
    ∀ {ks : List NestFieldKind} {nds : List Expr} {d : Nat} {P : (Nat → V) → Prop} {e : Expr},
      OutTele M φ ctx prog ks nds d P e → ∀ (i : Nat) (nd : Expr), nds[i]? = some nd →
        nd.looseBVarsBounded 0 = true ∧ Expr.WScoped (d + i) nd ∧
        (ks[i]? = some .ordinary → nd.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false)
  | [], [], _, _, _, _, i, nd, h => by simp at h
  | k :: ks, nd₀ :: nds, d, P, .forallE A B, ⟨⟨h1, h2, h3, _⟩, hrest⟩, i, nd, h => by
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact ⟨h1, by simpa using h2, fun hk => h3 (by simpa using hk)⟩
    | succ i =>
      simp only [List.getElem?_cons_succ] at h
      obtain ⟨g1, g2, g3⟩ := OutTele.get hrest i nd h
      exact ⟨g1, by rwa [show d + (i + 1) = d + 1 + i by omega], fun hk => g3 (by simpa using hk)⟩
  | [], _ :: _, _, _, _, h, _, _, _ | _ :: _, [], _, _, _, h, _, _, _ => h.elim
  | _ :: _, _ :: _, _, _, .bvar _, h, _, _, _ | _ :: _, _ :: _, _, _, .fvar _ _, h, _, _, _
  | _ :: _, _ :: _, _, _, .sort _, h, _, _, _ | _ :: _, _ :: _, _, _, .const _ _, h, _, _, _
  | _ :: _, _ :: _, _, _, .app _ _, h, _, _, _ | _ :: _, _ :: _, _, _, .lam _ _, h, _, _, _
  | _ :: _, _ :: _, _, _, .letE _ _ _, h, _, _, _ | _ :: _, _ :: _, _, _, .lit _, h, _, _, _
  | _ :: _, _ :: _, _, _, .proj _ _ _, h, _, _, _ => h.elim

/-- The relation one binder down depends on the domain only at the related frames. -/
theorem underBoth_congr {R : FrameRel V} {d : Nat} {A A' : (Nat → V) → V}
    (h : ∀ σ σ', R σ σ' → A σ = A' σ ∧ A σ' = A' σ') : R.underBoth d A = R.underBoth d A' := by
  funext τ τ'
  apply propext
  constructor
  · rintro ⟨x, σ, σ', rfl, rfl, hR, hx, hx'⟩
    exact ⟨x, σ, σ', rfl, rfl, hR, (h σ σ' hR).1 ▸ hx, (h σ σ' hR).2 ▸ hx'⟩
  · rintro ⟨x, σ, σ', rfl, rfl, hR, hx, hx'⟩
    exact ⟨x, σ, σ', rfl, rfl, hR, (h σ σ' hR).1 ▸ hx, (h σ σ' hR).2 ▸ hx'⟩

/-- **A walked telescope's accessibility moves onto its outputs** (see the module docstring):
where the outputs read as the inputs at the frames of the relation (`OutTele`), the
accessibility over the opened inputs is one over the outputs, and the relations under them
coincide. -/
theorem teleAccF_out {w : Nat} {Af : Nat → (Nat → V) → V} {Q : Nat → Nat → Prop}
    (e₀ : Expr) (base : Nat) (ndsA : List Expr) :
    ∀ (n l : Nat) (e : Expr) (ks : List NestFieldKind) (nds : List Expr)
      (P : (Nat → V) → Prop) (R : FrameRel V),
      (∀ m, openDomE e (base + l) m = openDomE e₀ base (l + m)) →
      (∀ m, nds[m]? = ndsA[l + m]?) → ks.length = n →
      (∀ σ σ', R σ σ' → P σ ∧ P σ') →
      OutTele M φ ctx prog ks nds (base + l) P e →
      TeleAccF w Af Q (fun l => evalF M φ (openDomE e₀ base l)) base l n R →
      TeleAccF w Af Q (fun l => evalF M φ (ndsA.getD l default)) base l n R ∧
        underTeleF (fun l => evalF M φ (openDomE e₀ base l)) base l n R =
          underTeleF (fun l => evalF M φ (ndsA.getD l default)) base l n R
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => ⟨trivial, rfl⟩
  | n + 1, l, .forallE A B, k :: ks, nd :: nds, P, R, he, hnd, hlen, hdom,
      ⟨⟨_, _, _, heq⟩, hrest⟩, ⟨hacc, hsz, hsm, htl⟩ => by
    have hA : openDomE e₀ base l = A := by
      have := he 0; simp only [openDomE, Nat.add_zero] at this; exact this.symm
    have hN : ndsA.getD l default = nd := by
      have := hnd 0
      simp only [List.getElem?_cons_zero, Nat.add_zero] at this
      rw [List.getD_eq_getElem?_getD, ← this]; rfl
    have hEq : ∀ σ, P σ → evalF M φ (openDomE e₀ base l) σ =
        evalF M φ (ndsA.getD l default) σ := by
      intro σ hσ; rw [hA, hN]; exact (heq σ hσ).symm
    have hUB : R.underBoth (base + l) (evalF M φ (openDomE e₀ base l)) =
        R.underBoth (base + l) (evalF M φ (ndsA.getD l default)) :=
      underBoth_congr fun σ σ' hR => ⟨hEq σ (hdom σ σ' hR).1, hEq σ' (hdom σ σ' hR).2⟩
    have he' : ∀ m, openDomE (B.instantiate1 (.fvar (base + l) A)) (base + (l + 1)) m =
        openDomE e₀ base (l + 1 + m) := by
      intro m
      have := he (m + 1)
      simp only [openDomE] at this
      rw [show base + (l + 1) = base + l + 1 by omega, this,
        show l + (m + 1) = l + 1 + m by omega]
    have hnd' : ∀ m, nds[m]? = ndsA[l + 1 + m]? := by
      intro m
      have := hnd (m + 1)
      simp only [List.getElem?_cons_succ] at this
      rw [this, show l + (m + 1) = l + 1 + m by omega]
    have hdom' : ∀ σ σ', R.underBoth (base + l) (evalF M φ (openDomE e₀ base l)) σ σ' →
        underDom P (base + l) (evalF M φ A) σ ∧ underDom P (base + l) (evalF M φ A) σ' := by
      rintro _ _ ⟨x, σ, σ', rfl, rfl, hR, hx, hx'⟩
      rw [hA] at hx hx'
      exact ⟨⟨σ, x, rfl, (hdom σ σ' hR).1, hx⟩, ⟨σ', x, rfl, (hdom σ σ' hR).2, hx'⟩⟩
    rw [show base + l + 1 = base + (l + 1) by omega] at hrest
    obtain ⟨h1, h2⟩ := teleAccF_out e₀ base ndsA n (l + 1) _ ks nds _ _ he' hnd'
      (by simpa using hlen) hdom' hrest htl
    refine ⟨⟨AccOnF.of_eqOn hdom (fun σ hσ => (hEq σ hσ).symm) hacc, hsz,
      fun σ σ₀ hR => by
        show SmallAt w (evalF M φ (ndsA.getD l default) σ)
        rw [← hEq σ (hdom σ σ₀ hR).1]; exact hsm σ σ₀ hR, hUB ▸ h1⟩, ?_⟩
    show underTeleF _ base (l + 1) n _ = underTeleF _ base (l + 1) n _
    rw [h2, hUB]
  | _ + 1, _, .forallE _ _, [], _, _, _, _, _, hlen, _, _, _ => by simp at hlen
  | _ + 1, _, .forallE _ _, _ :: _, [], _, _, _, _, _, _, h, _ => h.elim
  | _ + 1, _, .bvar _, _, _, _, _, _, _, hlen, _, h, _
  | _ + 1, _, .fvar _ _, _, _, _, _, _, _, hlen, _, h, _
  | _ + 1, _, .sort _, _, _, _, _, _, _, hlen, _, h, _
  | _ + 1, _, .const _ _, _, _, _, _, _, _, hlen, _, h, _
  | _ + 1, _, .app _ _, _, _, _, _, _, _, hlen, _, h, _
  | _ + 1, _, .lam _ _, _, _, _, _, _, _, hlen, _, h, _
  | _ + 1, _, .letE _ _ _, _, _, _, _, _, _, hlen, _, h, _
  | _ + 1, _, .lit _, _, _, _, _, _, _, hlen, _, h, _
  | _ + 1, _, .proj _ _ _, _, _, _, _, _, _, hlen, _, h, _ => by
    cases ‹List NestFieldKind› <;> cases ‹List Expr› <;> first | exact h.elim | simp at hlen

/-- **The flat telescopes of the inputs and of the outputs are equal at the frames**, along the
walk's `OutTele` (field `l` at level `nP + k + l`). -/
theorem teleEq_out {nP k : Nat} (ps hs : List V) (e₀ : Expr) (ndsA : List Expr) :
    ∀ (n : Nat) (e : Expr) (ks : List NestFieldKind) (nds : List Expr) (pre : List V)
      (P : (Nat → V) → Prop),
      (∀ m, openDomE e (nP + k + pre.length) m = openDomE e₀ (nP + k) (pre.length + m)) →
      (∀ m, nds[m]? = ndsA[pre.length + m]?) → ks.length = n →
      P (blockFrame nP k ps hs pre) →
      OutTele M φ ctx prog ks nds (nP + k + pre.length) P e →
      TeleEq (teleOfDom (fun l pre hs => evalF M φ (openDomE e₀ (nP + k) l)
          (blockFrame nP k ps hs pre)) hs pre.length n pre)
        (teleOfDom (fun l pre hs => evalF M φ (ndsA.getD l default) (blockFrame nP k ps hs pre))
          hs pre.length n pre)
  | 0, _, _, _, _, _, _, _, _, _, _ => trivial
  | n + 1, .forallE A B, kk :: ks, nd :: nds, pre, P, he, hnd, hlen, hP,
      ⟨⟨_, _, _, heq⟩, hrest⟩ => by
    have hA : openDomE e₀ (nP + k) pre.length = A := by
      have := he 0; simp only [openDomE, Nat.add_zero] at this; exact this.symm
    have hN : ndsA.getD pre.length default = nd := by
      have := hnd 0
      simp only [List.getElem?_cons_zero, Nat.add_zero] at this
      rw [List.getD_eq_getElem?_getD, ← this]; rfl
    refine ConLeche.SetTheory.Tower.TeleEq_cons.mpr ⟨?_, fun a ha => ?_⟩
    · show evalF M φ (openDomE e₀ (nP + k) pre.length) _ = evalF M φ (ndsA.getD pre.length default) _
      rw [hA, hN]; exact (heq _ hP).symm
    · have := teleEq_out ps hs e₀ ndsA n (B.instantiate1 (.fvar (nP + k + pre.length) A)) ks nds
        (pre ++ [a]) (underDom P (nP + k + pre.length) (evalF M φ A))
        (fun m => by
          have := he (m + 1)
          simp only [openDomE] at this
          rw [List.length_append, List.length_singleton, ← Nat.add_assoc, this,
            show pre.length + (m + 1) = pre.length + 1 + m by omega])
        (fun m => by
          have := hnd (m + 1)
          simp only [List.getElem?_cons_succ] at this
          rw [this, List.length_append, List.length_singleton,
            show pre.length + (m + 1) = pre.length + 1 + m by omega])
        (by simpa using hlen)
        ⟨_, a, (blockFrame_snoc nP k ps hs pre a).symm, hP, by
          show a ∈ˢ evalF M φ A _
          rw [← hA]; exact ha⟩
        (by rw [List.length_append, List.length_singleton, ← Nat.add_assoc]; exact hrest)
      simpa using this
  | _ + 1, .forallE _ _, [], _, _, _, _, _, hlen, _, _ => by simp at hlen
  | _ + 1, .forallE _ _, _ :: _, [], _, _, _, _, _, _, h => h.elim
  | _ + 1, .bvar _, _, _, _, _, _, _, hlen, _, h | _ + 1, .fvar _ _, _, _, _, _, _, _, hlen, _, h
  | _ + 1, .sort _, _, _, _, _, _, _, hlen, _, h | _ + 1, .const _ _, _, _, _, _, _, _, hlen, _, h
  | _ + 1, .app _ _, _, _, _, _, _, _, hlen, _, h | _ + 1, .lam _ _, _, _, _, _, _, _, hlen, _, h
  | _ + 1, .letE _ _ _, _, _, _, _, _, _, hlen, _, h | _ + 1, .lit _, _, _, _, _, _, _, hlen, _, h
  | _ + 1, .proj _ _ _, _, _, _, _, _, _, hlen, _, h => by
    cases ‹List NestFieldKind› <;> cases ‹List Expr› <;> first | exact h.elim | simp at hlen

end Out

/-! ## U4 -/

/-- **U4, on the opened normal form** (the old `u4_nestOccAt`): a later field's domain does not
mention a field no later binder uses — at any base depth. -/
theorem u4_nestOccAt {b nF j l : Nat} {tyN rest : Expr} {xs : List Expr} {x : Expr}
    (hop : openPisAtFvars nF tyN b = some (xs, rest))
    (hW : Expr.WScoped b tyN) (hU : ConLeche.structUsedLater tyN 0 j = false)
    (hj : j < nF) (hjl : j < l) (hx : xs[l]? = some x) :
    x.fvarTypeD.nestOcc [] (b + j) (b + j + 1) = false := by
  obtain ⟨⟨bs, r⟩, hst⟩ :=
    Option.isSome_iff_exists.mp (AccSyn.stripPis_of_openPis nF hop (j + 1) (by omega))
  have hfree : r.hasLooseBVar 0 = false := by
    unfold ConLeche.structUsedLater at hU
    rw [Nat.zero_add, hst] at hU
    simpa [Expr.hasLooseBVarB_eq] using hU
  obtain ⟨h1, -⟩ := AccSyn.openPisAtFvars_leaf_free nF j hop hj hst hfree fun z hz => by
    have := Expr.fvarLeaves_lt_of_wscoped hW z hz
    omega
  refine nestOcc_nil_of_leaves' _ fun z hz => ?_
  obtain ⟨ty, rfl⟩ := ConLeche.openPisAtFvars_index nF tyN b hop l x hx
  exact h1 l hjl _ hx z (by simp only [Expr.fvarTypeD] at hz; simp [Expr.fvarLeaves, hz])

/-- **The ordinary fields** of a walked telescope, by kind. -/
@[expose] def ordOf (ks : List NestFieldKind) (l : Nat) : Bool := !(ks.getD l .ordinary != .ordinary)

/-- `TeleAccF` reads the bounds of its own fields only. -/
theorem TeleAccF.congrAf' {w : Nat} {Af Af' : Nat → (Nat → V) → V} {Q : Nat → Nat → Prop}
    {Dom : Nat → (Nat → V) → V} {base : Nat} :
    ∀ (l n : Nat) {R : FrameRel V}, (∀ l', l ≤ l' → l' < l + n → Af l' = Af' l') →
      TeleAccF w Af Q Dom base l n R → TeleAccF w Af' Q Dom base l n R
  | _, 0, _, _, _ => trivial
  | l, n + 1, _, h, ⟨h1, h2, h3, h4⟩ => by
    rw [h l (Nat.le_refl _) (by omega)] at h1 h2
    exact ⟨h1, h2, h3, TeleAccF.congrAf' (l + 1) n (fun l' hl' hl'' => h l' (by omega) (by omega)) h4⟩

/-! ## One member constructor -/

set_option maxHeartbeats 400000 in
-- one walk, its two transports and the U4 bookkeeping, in one proof
/-- **A member constructor's walk, read for the producer** (the old `blockCtorAcc_of_walk`): at
a root hole relation at whose frames the crest is a placed, graded type, its fields small along
the relation, the derivation gives the walk's outputs reading as the inputs (`OutTele`), every
field accessible as an OUTPUT telescope with one bound per field, the bounds and the ordinary
outputs reading only the parameters and the ordinary earlier fields (`TMent`, U4), and the result
indices — the opened crest's rest — hole-free. -/
theorem memberCtorAcc {env : Env} (hwf : ConLeche.EnvWF env) {M : Name → List Nat → V}
    {φ : Name → Nat} {w : Nat} {ctx : NestCtx} (K : ContAccKit M φ w ctx env)
    (hred : RedSound M φ env) {nP k nF : Nat} (hhi : ctx.hiAt 0 = nP + k) (hcP : ctx.nP = nP)
    {crest tyN : Expr} {ks : List NestFieldKind} {ts : List PosTree}
    (hd : ConLeche.MemberCtorD (pureOps .verified) env ctx nF crest ks tyN ts)
    (hcov : (∃ k ∈ ks, k.flat = false) → K.ok) (hfr : Frame (nP + k) crest)
    {P : (Nat → V) → Prop} {R : FrameRel V} (hP : FrameDom M φ P crest)
    (hR : HoleRelA w ctx [] P R)
    (hemp : ∀ σ σ', R σ σ' → ∀ l, nP + k ≤ l → σ l = empty)
    (hsm : ∀ m, m < nF → ∀ σ σ₀, underTeleF (fun l => evalF M φ (openDomE crest (nP + k) l))
      (nP + k) 0 m R σ σ₀ → SmallAt w (evalF M φ (openDomE crest (nP + k) m) σ)) :
    ∃ (nds : List Expr) (Af : Nat → (Nat → V) → V),
      nds.length = nF ∧ ks.length = nF ∧
      OutTele M φ ctx [] ks nds (nP + k) P crest ∧
      TeleAccF w Af (HoleQ ctx []) (fun l => evalF M φ (nds.getD l default)) (nP + k) 0 nF R ∧
      (∀ l, InvOnF (TMent nP k (ordOf ks) l) (Af l)) ∧
      (∀ l dep, DefBound dep (Af l)) ∧
      (∀ l, ordOf ks l = true →
        InvOnF (TMent nP k (ordOf ks) l) (evalF M φ (nds.getD l default))) ∧
      (∀ x ∈ (openRestE crest (nP + k) nF).getAppArgs, x.nestOcc ctx.names nP (nP + k) = false) := by
  obtain ⟨nds, cur, htele, htyN, hU4, -, hok⟩ := hd
  have hfr' : Frame (ctx.hiAt 0) crest := by rw [hhi]; exact hfr
  obtain ⟨hPi, hOut⟩ := posD_acc K hred htele hcov (by simp) hfr' hP hR
    (fun σ σ' hr l hl => hemp σ σ' hr l (by rw [← hhi]; simpa using hl))
  rw [Nat.add_zero, hhi] at hPi hOut
  obtain ⟨Af, htA, hinv, hdef, hQf⟩ := teleAccF_of_piAccThen
    (Qf := ResultAt ctx [] (nP + k + nF) cur) crest (nP + k) nF 0 crest nds R
    (fun m => by simp) (fun m hm σ σ₀ hr => by simpa using hsm m hm σ σ₀ hr) (by simpa using hPi)
  obtain ⟨xs, rest, hop, hkl, hnl, hxs⟩ := memberCtorD_open hwf hfr'.2.1 htele htyN
  rw [hhi] at hop hxs
  obtain ⟨htO, hUeq⟩ := teleAccF_out (M := M) (φ := φ) (ctx := ctx) (prog := [])
    (Af := Af) (Q := HoleQ ctx []) (w := w) crest (nP + k) nds nF 0 crest ks nds P R
    (fun m => by simp) (fun m => by simp) hkl hR.dom (by simpa using hOut) htA
  obtain ⟨hcurE, -, hcurW⟩ := hQf
  have hcurE' : openRestE crest (nP + k) nF = cur := by simpa using hcurE
  have hget := OutTele.get hOut
  -- the normal form is scoped at the walk's depth
  have hWN : Expr.WScoped (nP + k) tyN := by
    rw [htyN, hhi]
    refine ConLeche.closeTelescope_wscoped nds (nP + k) cur (fun i nd h => (hget i nd h).2.1) ?_
    rw [hnl]; exact hcurW
  have hxl : xs.length = nF := ConLeche.Verify.openPisAtFvars_length nF hop
  -- U4: a mentioned field level past the holes is an ordinary earlier field
  have htm : ∀ i nd, nds[i]? = some nd → ∀ l, nd.nestOcc [] l (l + 1) = true →
      ¬ (nP ≤ l ∧ l < nP + k) → TMent nP k (ordOf ks) i l := by
    intro i nd hnd l hl hnh
    by_cases hlp : l < nP
    · exact Or.inl hlp
    have hi : i < nF := by rw [← hnl]; exact (List.getElem?_eq_some_iff.mp hnd).1
    obtain ⟨z, hz, rfl⟩ := leaf_of_nestOcc' hl
    have hzl := Expr.fvarLeaves_lt_of_wscoped (hget i nd hnd).2.1 z hz
    refine Or.inr ⟨by omega, hzl, ?_⟩
    cases ho : ordOf ks (z.1 - (nP + k)) with
    | true => rfl
    | false =>
      exfalso
      have hno : (ks.getD (z.1 - (nP + k)) .ordinary != .ordinary) = true := by
        simpa [ordOf] using ho
      have hU : ConLeche.structUsedLater tyN 0 (z.1 - (nP + k)) = false := by
        cases hu : ConLeche.structUsedLater tyN 0 (z.1 - (nP + k))
        · rfl
        · have := List.any_eq_false.mp hU4 (z.1 - (nP + k)) (List.mem_range.mpr (by omega))
          simp [hu, -List.getD_eq_getElem?_getD, hno] at this
      obtain ⟨x, hx⟩ : ∃ x, xs[i]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have hfree := u4_nestOccAt hop hWN hU (by omega) (by omega) hx
      obtain ⟨-, nd', -, hnd', hE, -, -⟩ := hxs i x hx
      rw [hnd] at hnd'
      obtain rfl := Option.some.inj hnd'
      rw [erasedEq_nestOcc _ _ hE, show nP + k + (z.1 - (nP + k)) = z.1 by omega] at hfree
      rw [hfree] at hl
      exact Bool.false_ne_true hl
  classical
  refine ⟨nds, fun l => if l < nF then Af l else fun _ => empty, hnl, hkl, hOut,
    TeleAccF.congrAf' 0 nF (fun l' _ hl' => by simp only [ite_eq_left (show l' < nF by omega)])
      htO, fun l => ?_, fun l dep => ?_, fun l hol => ?_, ?_⟩
  · by_cases hl : l < nF
    · simp only [ite_eq_left hl]
      obtain ⟨nd, hnd⟩ : ∃ nd, nds[l]? = some nd := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have h0 := hinv l nd hl hnd
      rw [Nat.zero_add] at h0
      refine h0.mono fun i hi => ?_
      rcases hi with ⟨hm, hh⟩ | hp
      · exact htm l nd hnd i hm (by rw [hcP, List.length_nil, hhi] at hh; exact hh)
      · exact Or.inl (by rw [hcP] at hp; exact hp)
    · simp only [ite_eq_right hl]; exact InvOnF.const _ _
  · by_cases hl : l < nF
    · simp only [ite_eq_left hl]; exact hdef l dep
    · simp only [ite_eq_right hl]; exact DefBound.const dep empty
  · by_cases hl : l < nF
    · obtain ⟨nd, hnd⟩ : ∃ nd, nds[l]? = some nd := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have hord : ks[l]? = some .ordinary := by
        obtain ⟨kk, hkk⟩ : ∃ kk, ks[l]? = some kk := ⟨_, List.getElem?_eq_getElem (by omega)⟩
        rw [hkk]
        have : (ks.getD l .ordinary != .ordinary) = false := by simpa [ordOf] using hol
        rw [List.getD_eq_getElem?_getD, hkk] at this
        simpa using this
      have hno := (hget l nd hnd).2.2 hord
      rw [List.length_nil, hcP, hhi] at hno
      rw [List.getD_eq_getElem?_getD, hnd, Option.getD_some]
      intro σ σ' hag
      refine eval_congr_ment nd ρ₀ fun l' hl' => hag l' (htm l nd hnd l' hl' fun ⟨h1, h2⟩ => ?_)
      rw [nestOcc_of_ment h1 h2 nd hl'] at hno
      exact Bool.noConfusion hno
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      intro σ σ' _; rfl
  · rw [hcurE']
    intro x hx
    simp only [List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hok
    have := hok x hx
    rwa [hcP, hhi] at this

/-! ## The block -/

/-- **The hole frames of a datum's tuple space** at the parameters `ps`: the parameters, then
every member's hole at a tuple of the space. -/
@[expose] def holeFrames (d : BlockData V) (ψ : Name → Nat) (ps : List V) : (Nat → V) → Prop :=
  fun σ => ∃ X, InTupleSpace (d.w ψ) d.k (d.toLfp.idx ψ ps) X ∧
    σ = blockFrame d.nP d.k ps (d.toLfp.holes ψ ps X) []

/-- **The root crest's readings at the hole frames** — the constructors' lane's outputs (C (3),
(6), and the crest's reading as the datum's fields and result indices), the premise of the
accessibility: the crest a placed, graded type at the hole frames (`dom`); its opened domains at
the frames of every tuple the datum's fields (`fields`, `teleEq_openDomE` +
`crestVal_eq_blockFrame`); its opened rest's arguments, under fitting fields, the datum's result
indices (`res`); its fields small along the datum's accessibility relation (`small`). -/
structure RootReads (M₁ : Name → List Nat → V) (p : BlockShape) (env₁ : Env) (d : BlockData V)
    (ψ : Name → Nat) (ps : List V) (c j : Nat) : Prop where
  dom : FrameDom M₁ ψ (holeFrames d ψ ps) (rootCrest p env₁ c j)
  fields : ∀ X, InTupleSpace (d.w ψ) d.k (d.toLfp.idx ψ ps) X →
    TeleEq (d.fields ψ c j ps (d.toLfp.holes ψ ps X))
      (teleOfDom (fun l pre hs => evalF M₁ ψ (openDomE (rootCrest p env₁ c j) (d.nP + d.k) l)
        (blockFrame d.nP d.k ps hs pre)) (d.toLfp.holes ψ ps X) 0 (d.nF c j) [])
  res : ∀ X, InTupleSpace (d.w ψ) d.k (d.toLfp.idx ψ ps) X →
    ∀ fs, FitsS (d.fields ψ c j ps (d.toLfp.holes ψ ps X)) fs →
      d.resIdx ψ c j ps (d.toLfp.holes ψ ps X) fs =
        (openRestE (rootCrest p env₁ c j) (d.nP + d.k) (d.nF c j)).getAppArgs.map
          (fun x => evalF M₁ ψ x (blockFrame d.nP d.k ps (d.toLfp.holes ψ ps X) fs))
  small : ∀ m, m < d.nF c j → ∀ σ σ₀,
    underTeleF (fun l => evalF M₁ ψ (openDomE (rootCrest p env₁ c j) (d.nP + d.k) l))
      (d.nP + d.k) 0 m (liftRel d.nP d.k ps [] (d.toLfp.accRel ψ ps)) σ σ₀ →
    SmallAt (d.w ψ) (evalF M₁ ψ (openDomE (rootCrest p env₁ c j) (d.nP + d.k) m) σ)

/-- **What the run gives of a block's member constructors** (the syntactic premises of the
accessibility): the stage's run at a well-formed environment, the formers and the constructors'
stored types closed, the constructors at the block's level parameters. -/
structure RootRun (env₁ : Env) (p : BlockShape) (kinds : List (List (List NestFieldKind)))
    (nfs : List (List Expr)) (pos : ConLeche.NestState) : Prop where
  wf : ConLeche.EnvWF env₁
  run : ConLeche.PositivityRun (pureOps .verified) env₁ env₁.find? p kinds nfs pos
  formerFvar : ∀ ms ∈ p.members, ms.cvT.type.hasFvar = false
  formerBVar : ∀ ms ∈ p.members, ms.cvT.type.looseBVarsBounded 0 = true
  ctorFvar : ∀ c, c < p.k → ∀ j, j < (blkMem p c).ctors.length →
    (blkCtor p c j).1.type.hasFvar = false
  ctorBVar : ∀ c, c < p.k → ∀ j, j < (blkMem p c).ctors.length →
    (blkCtor p c j).1.type.looseBVarsBounded 0 = true
  ctorLps : ∀ c, c < p.k → ∀ j, j < (blkMem p c).ctors.length →
    (blkCtor p c j).1.levelParams = p.lps

theorem rootCtx_names_length (p : BlockShape) (env : Env) :
    (rootCtx p env).names.length = p.k := by
  simp [rootCtx, BlockShape.nestCtx, BlockShape.memberNames, BlockShape.k]

set_option maxHeartbeats 800000 in
-- the producer's eight inputs, each from the per-constructor bundle
/-- **THE HOLE FIT IS ACCESSIBLE** (`BlockData.lfpClause`'s `hfitAcc` at the run's datum, the
old `blockAccTuple_of_run`): at every parameter fit, from the positivity stage's derivation of
every member constructor read along the datum's accessibility relation at a model `m₁` of the
formers' environment (its container rules by a kit `K`, read at a non-flat field only), and the
crest's readings at the hole frames (`RootReads`, the constructors' lane's). -/
theorem ofRun_fitAcc {env₁ : Env} (M₀ : Name → List Nat → V) (m₁ : EnvModel V env₁)
    (hoff₁ : OffBase env₁ m₁.M) {p : BlockShape} {kinds : List (List (List NestFieldKind))}
    {nfs : List (List Expr)} {pos : ConLeche.NestState} (isorts : List (List Level))
    (hrun : RootRun env₁ p kinds nfs pos)
    (K : ∀ ψ : Name → Nat, ContAccKit m₁.M ψ (p.resSort.eval ψ) (rootCtx p env₁) env₁)
    (hcov : ∀ ψ c, c < p.k → ∀ j, j < (blkMem p c).ctors.length →
      (∃ k ∈ (kinds.getD c []).getD j [], k.flat = false) → (K ψ).ok)
    (hC : ∀ (ψ : Name → Nat) (ps : List V),
      FitsS ((BlockData.ofRun M₀ p isorts).params ψ) ps →
      ∀ c, c < p.k → ∀ j, j < (blkMem p c).ctors.length →
        RootReads m₁.M p env₁ (BlockData.ofRun M₀ p isorts) ψ ps c j)
    (ψ : Name → Nat) (ps : List V) (hps : FitsS ((BlockData.ofRun M₀ p isorts).params ψ) ps) :
    ∃ A, ((BlockData.ofRun M₀ p isorts).w ψ ≠ 0 →
        A ∈ˢ (tg ((BlockData.ofRun M₀ p isorts).w ψ) : V)) ∧
      (BlockData.ofRun M₀ p isorts).toLfp.FitAcc ψ ps A := by
  generalize hd : BlockData.ofRun M₀ p isorts = d at hC hps ⊢
  have hdk : d.k = p.k := by rw [← hd]; rfl
  have hdP : d.nP = p.nP := by rw [← hd]; rfl
  have hdw : d.w ψ = p.resSort.eval ψ := by rw [← hd]; rfl
  have hdc : ∀ c, d.nctors c = (blkMem p c).ctors.length := by intro c; rw [← hd]; rfl
  have hdF : ∀ c j, d.nF c j = (blkCtor p c j).2 := by intro c j; rw [← hd]; rfl
  have hdI : ∀ t, d.nIdx t = (blkMem p t).nIdx := by intro t; rw [← hd]; rfl
  obtain ⟨hro, hho, hall, -⟩ := checkBlockPositivity_derivS hrun.wf hrun.run hrun.formerFvar
    hrun.ctorFvar hrun.ctorLps
  have hhi := rootCtx_hiAt p env₁
  have hkN : d.toLfp.k ≤ d.toLfp.N := Nat.le_refl _
  have hR := LfpDatum.holeRelAS_accRel (D := d.toLfp) (ψ := ψ) (ps := ps) (ctx := rootCtx p env₁)
    hkN (by rw [rootCtx_nP]; exact hdP.symm) (by rw [rootCtx_names_length]; exact hdk.symm)
    (fun t ht => by rw [rootCtx_nIdx p env₁ (by rw [← hdk]; exact ht)]; exact (hdI t).symm)
  have hhi' : (rootCtx p env₁).hiAt 0 = d.nP + d.k := by rw [hhi, hdP, hdk]
  -- the per-constructor bundle
  have hper : ∀ c j, ∃ b : List Expr × (Nat → (Nat → V) → V) × List NestFieldKind,
      c < d.toLfp.N → j < d.toLfp.nctors c →
        (∀ X, InTupleSpace (d.toLfp.w ψ) d.toLfp.N (d.toLfp.idx ψ ps) X →
          TeleEq (d.toLfp.fields ψ c j ps (d.toLfp.holes ψ ps X))
            (teleOfDom (fun l pre hs => evalF m₁.M ψ (b.1.getD l default)
              (blockFrame d.toLfp.nP d.toLfp.k ps hs pre)) (d.toLfp.holes ψ ps X) 0
              (d.toLfp.nF c j) [])) ∧
        (∀ l, InvOnF (TMent d.toLfp.nP d.toLfp.k (ordOf b.2.2) l) (b.2.1 l)) ∧
        (∀ l dep, DefBound dep (b.2.1 l)) ∧
        (∀ l, ordOf b.2.2 l = true →
          InvOnF (TMent d.toLfp.nP d.toLfp.k (ordOf b.2.2) l) (evalF m₁.M ψ (b.1.getD l default))) ∧
        TeleAccF (d.toLfp.w ψ) b.2.1 (HoleQ (rootCtx p env₁) [])
          (fun l => evalF m₁.M ψ (b.1.getD l default)) (d.toLfp.nP + d.toLfp.k) 0 (d.toLfp.nF c j)
          (liftRel d.toLfp.nP d.toLfp.k ps [] (d.toLfp.accRel ψ ps)) ∧
        (∀ X X', InTupleSpace (d.toLfp.w ψ) d.toLfp.N (d.toLfp.idx ψ ps) X →
          InTupleSpace (d.toLfp.w ψ) d.toLfp.N (d.toLfp.idx ψ ps) X' →
          ∀ fs, FitsS (d.toLfp.fields ψ c j ps (d.toLfp.holes ψ ps X)) fs →
            FitsS (d.toLfp.fields ψ c j ps (d.toLfp.holes ψ ps X')) fs →
            d.toLfp.resIdx ψ c j ps (d.toLfp.holes ψ ps X) fs =
              d.toLfp.resIdx ψ c j ps (d.toLfp.holes ψ ps X') fs) := by
    intro c j
    by_cases hcj : ¬ (c < d.toLfp.N ∧ j < d.toLfp.nctors c)
    · exact ⟨([], fun _ _ => empty, []), fun hc hj => absurd ⟨hc, hj⟩ hcj⟩
    obtain ⟨hc, hj⟩ := Classical.not_not.mp hcj
    have hc' : c < p.k := by rw [← hdk]; exact hc
    have hj' : j < (blkMem p c).ctors.length := by rw [← hdc]; exact hj
    obtain ⟨ts, hcr, hdD, -⟩ := hall c hc' j hj'
    obtain ⟨hW, hB, hLB⟩ := rootCrest_frame hrun.formerFvar hrun.formerBVar hro hho hc'
      (hrun.ctorFvar c hc' j hj') (hrun.ctorBVar c hc' j hj') hcr
    rw [hhi'] at hW
    have hRd := hC ψ ps hps c hc' j hj'
    have hR' : HoleRelA (p.resSort.eval ψ) (rootCtx p env₁) [] (holeFrames d ψ ps)
        (liftRel d.nP d.k ps [] (d.toLfp.accRel ψ ps)) := by
      have : d.toLfp.w ψ = p.resSort.eval ψ := hdw
      rw [← this]; exact hR
    have hsm := hRd.small
    rw [hdw] at hsm
    rw [← hdF] at hdD
    obtain ⟨nds, Af, hnl, hkl, hOut, htA, hAf, hAf_def, hF, hfree⟩ :=
      memberCtorAcc hrun.wf (K ψ) (redSoundS_of m₁ hoff₁ ψ) hhi' (by rw [rootCtx_nP, hdP]) hdD
        (hcov ψ c hc' j hj') ⟨hW, hB, hLB⟩ hRd.dom hR'
        (fun σ σ' hr l hl => liftRel_emptyAbove d.nP d.k ps [] (d.toLfp.accRel ψ ps) σ σ' hr l
          (by simpa using hl))
        hsm
    refine ⟨(nds, Af, (kinds.getD c []).getD j []), fun _ _ => ⟨fun X hX => ?_, hAf, hAf_def, hF, ?_,
      fun X X' hX hX' fs hf hf' => ?_⟩⟩
    · have h1 := hRd.fields X hX
      have h2 := teleEq_out (M := m₁.M) (φ := ψ) (ctx := rootCtx p env₁) (prog := [])
        (nP := d.nP) (k := d.k) ps (d.toLfp.holes ψ ps X) (rootCrest p env₁ c j) nds
        (d.nF c j) (rootCrest p env₁ c j) _ nds [] (holeFrames d ψ ps) (fun m => by simp)
        (fun m => by simp)
        hkl ⟨X, hX, rfl⟩ (by simpa using hOut)
      exact teleEq_trans h1 h2
    · show TeleAccF (d.w ψ) _ _ _ _ _ _ _
      rw [hdw]
      exact htA
    · show d.resIdx ψ c j ps _ fs = d.resIdx ψ c j ps _ fs
      rw [hRd.res X hX fs hf, hRd.res X' hX' fs hf']
      refine List.map_congr_left fun x hx => ?_
      refine invOnF_of_nestOcc (M := m₁.M) (φ := ψ) (hfree x hx) _ _ fun l hl => ?_
      unfold blockFrame
      by_cases h1 : l < d.nP
      · simp only [h1, ↓reduceIte]
      · have h2 : ¬ l < d.nP + d.k := fun h2 => hl ⟨by omega, h2⟩
        simp only [h1, h2, ↓reduceIte]
  classical
  let bb : Nat → Nat → List Expr × (Nat → (Nat → V) → V) × List NestFieldKind :=
    fun c j => Classical.choose (hper c j)
  have hbb : ∀ c j, c < d.toLfp.N → j < d.toLfp.nctors c → _ :=
    fun c j => Classical.choose_spec (hper c j)
  obtain ⟨A, hA, hacc⟩ := LfpDatum.fitAcc_of_teleAccF (D := d.toLfp) (ψ := ψ) (ps := ps) hkN
    (fun c j l => evalF m₁.M ψ ((bb c j).1.getD l default))
    (fun c hc j hj X hX => (hbb c j hc hj).1 X hX)
    (fun c j => ordOf (bb c j).2.2) (fun c j => (bb c j).2.1)
    (fun c hc j hj => (hbb c j hc hj).2.1) (fun c hc j hj => (hbb c j hc hj).2.2.2.1)
    (fun c hc j hj l => (hbb c j hc hj).2.2.1 l _)
    (fun c hc j hj l _ => defBound_evalF _ _)
    (Q := HoleQ (rootCtx p env₁) [])
    (fun i n hq => LfpDatum.holeQS_root (D := d.toLfp) (by rw [rootCtx_nP]; exact hdP.symm)
      (by rw [rootCtx_names_length]; exact hdk.symm)
      (fun t ht => by rw [rootCtx_nIdx p env₁ (by rw [← hdk]; exact ht)]; exact (hdI t).symm) hq)
    (fun c hc j hj => (hbb c j hc hj).2.2.2.2.1) (fun c hc j hj => (hbb c j hc hj).2.2.2.2.2)
  exact ⟨A, hA, hacc⟩

/-- **The hole fit of a flat block is accessible** (`ofRun_fitAcc` at the flat kit: no field is
a container instance). -/
theorem ofRun_fitAcc_flat {env₁ : Env} (M₀ : Name → List Nat → V) (m₁ : EnvModel V env₁)
    (hoff₁ : OffBase env₁ m₁.M) {p : BlockShape} {kinds : List (List (List NestFieldKind))}
    {nfs : List (List Expr)} {pos : ConLeche.NestState} (isorts : List (List Level))
    (hrun : RootRun env₁ p kinds nfs pos)
    (hflat : ∀ c, c < p.k → ∀ j, j < (blkMem p c).ctors.length →
      ∀ k ∈ (kinds.getD c []).getD j [], k.flat = true)
    (hC : ∀ (ψ : Name → Nat) (ps : List V),
      FitsS ((BlockData.ofRun M₀ p isorts).params ψ) ps →
      ∀ c, c < p.k → ∀ j, j < (blkMem p c).ctors.length →
        RootReads m₁.M p env₁ (BlockData.ofRun M₀ p isorts) ψ ps c j)
    (ψ : Name → Nat) (ps : List V) (hps : FitsS ((BlockData.ofRun M₀ p isorts).params ψ) ps) :
    ∃ A, ((BlockData.ofRun M₀ p isorts).w ψ ≠ 0 →
        A ∈ˢ (tg ((BlockData.ofRun M₀ p isorts).w ψ) : V)) ∧
      (BlockData.ofRun M₀ p isorts).toLfp.FitAcc ψ ps A :=
  ofRun_fitAcc M₀ m₁ hoff₁ isorts hrun
    (fun ψ => ContAccKit.flat m₁.M ψ (p.resSort.eval ψ) (rootCtx p env₁) env₁)
    (fun _ c hc j hj ⟨k, hk, hf⟩ => by rw [hflat c hc j hj k hk] at hf; exact Bool.noConfusion hf)
    hC ψ ps hps

/-! ## The walk's outputs, for the constructors' lane -/

/-- The empty relation is a hole relation of any frames. -/
theorem holeRelAS_bot (w : Nat) (ctx : NestCtx) (prog : List NestHole) (P : (Nat → V) → Prop) :
    HoleRelA w ctx prog P (fun _ _ => False) where
  dom _ _ h := h.elim
  agree _ _ h := h.elim
  rrefl _ _ h := h.elim
  ptFree _ _ _ h := h.elim
  lrefl _ _ h := h
  ptHit _ _ h := h.elim
  defRel := ⟨0, ⟨fun _ _ h => h.elim, fun _ =>
    (by fo_def : DefRelCtx fun _ : (Fin 0 → V) × (Fin 0 → V) => False).congr fun _ =>
      ⟨False.elim, False.elim⟩⟩, fun _ _ h => h.elim⟩

/-- **The root walk's outputs read as its inputs** (`posD_acc`'s second conjunct at the root,
what the constructors' lane reads for the fields' sorts, C (5)): every member constructor's
derived telescope, its normal form the outputs closed over the result, and at any frames where
the crest is a placed, graded type, the outputs reading as the opened inputs (`OutTele`). -/
theorem rootWalk_outTele {env₁ : Env} (m₁ : EnvModel V env₁) (hoff₁ : OffBase env₁ m₁.M)
    {p : BlockShape} {kinds : List (List (List NestFieldKind))} {nfs : List (List Expr)}
    {pos : ConLeche.NestState} (hrun : RootRun env₁ p kinds nfs pos) (ψ : Name → Nat)
    (K : ContAccKit m₁.M ψ (p.resSort.eval ψ) (rootCtx p env₁) env₁)
    {c j : Nat} (hc : c < p.k) (hj : j < (blkMem p c).ctors.length)
    (hcov : (∃ k ∈ (kinds.getD c []).getD j [], k.flat = false) → K.ok) :
    ∃ ts nds cur,
      PosD (pureOps .verified) env₁ (rootCtx p env₁)
        (.tele [] ((rootCtx p env₁).hiAt 0) (blkCtor p c j).2 0 (rootCrest p env₁ c j)
          ((kinds.getD c []).getD j []) nds cur) ts ∧
      (nfs.getD c []).getD j default = ConLeche.closeTelescope nds ((rootCtx p env₁).hiAt 0) cur ∧
      ∀ {P : (Nat → V) → Prop}, FrameDom m₁.M ψ P (rootCrest p env₁ c j) →
        OutTele m₁.M ψ (rootCtx p env₁) [] ((kinds.getD c []).getD j []) nds
          ((rootCtx p env₁).hiAt 0) P (rootCrest p env₁ c j) := by
  obtain ⟨hro, hho, hall, -⟩ := checkBlockPositivity_derivS hrun.wf hrun.run hrun.formerFvar
    hrun.ctorFvar hrun.ctorLps
  obtain ⟨ts, hcr, ⟨nds, cur, htele, htyN, -⟩, -⟩ := hall c hc j hj
  obtain ⟨hW, hB, hLB⟩ := rootCrest_frame hrun.formerFvar hrun.formerBVar hro hho hc
    (hrun.ctorFvar c hc j hj) (hrun.ctorBVar c hc j hj) hcr
  refine ⟨ts, nds, cur, htele, htyN, fun {P} hP => ?_⟩
  have h := (posD_acc K (redSoundS_of m₁ hoff₁ ψ) htele hcov (by simp) ⟨hW, hB, hLB⟩ hP
    (holeRelAS_bot _ _ _ P) (fun _ _ h => h.elim)).2
  simpa using h

end ConLeche.Model
