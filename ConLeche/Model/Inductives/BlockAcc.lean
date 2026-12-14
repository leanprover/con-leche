module

public import ConLeche.Model.Inductives.BlockAccSyn
public import ConLeche.Model.Inductives.ContAcc
public import ConLeche.Model.Capstone
import ConLeche.Model.Inductives.NestPosOut
import ConLeche.Verify.Inductives.PosNodes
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
  is not mentioned (`u4_nestOccAt` on the opened normal form, `walkedCtorAcc`);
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
  PosD PosJ PosTree pureOps openPisAtFvars closeTelescope ρ₀)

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

/-- **The frames of the walk under its first `i` fields**: the input frames, extended by each
opened domain in turn (the frames `OutTele` reads its `i`-th output at). -/
inductive chainS (M : Name → List Nat → V) (φ : Name → Nat) :
    Expr → Nat → ((Nat → V) → Prop) → Nat → (Nat → V) → Prop where
  | zero {e d P σ} : P σ → chainS M φ e d P 0 σ
  | succ {A B d P i σ} :
    chainS M φ (B.instantiate1 (.fvar d A)) (d + 1) (underDom P d (evalF M φ A)) i σ →
    chainS M φ (.forallE A B) d P (i + 1) σ

/-- **A constructor frame holding a fit of the opened domains lies under the fields.** -/
theorem chainS_blockFrame {nP k : Nat} {ps hs : List V} :
    ∀ (xs : List V) (n : Nat) (e : Expr) (pre : List V) (P : (Nat → V) → Prop),
      P (blockFrame nP k ps hs pre) → xs.length ≤ n → (e.stripPis n).isSome = true →
      (∀ i, i < xs.length → xs.getD i empty ∈ˢ
        evalF M φ (openDomE e (nP + k + pre.length) i) (blockFrame nP k ps hs (pre ++ xs.take i))) →
      chainS M φ e (nP + k + pre.length) P xs.length (blockFrame nP k ps hs (pre ++ xs)) := by
  intro xs
  induction xs with
  | nil =>
    intro n e pre P hP _ _ _
    apply chainS.zero
    simpa using hP
  | cons x xs ih =>
    intro n e pre P hP hl hst hfit
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp at hl; omega⟩
    obtain ⟨A, B, rfl, hB⟩ := stripPis_succ hst
    have hx : x ∈ˢ evalF M φ A (blockFrame nP k ps hs pre) := by
      simpa [openDomE] using hfit 0 (by simp)
    have hP' : underDom P (nP + k + pre.length) (evalF M φ A)
        (blockFrame nP k ps hs (pre ++ [x])) :=
      ⟨_, x, (blockFrame_snoc nP k ps hs pre x).symm, hP, hx⟩
    have := ih n' (B.instantiate1 (.fvar (nP + k + pre.length) A))
      (pre ++ [x]) _ hP' (by simp at hl; omega) (Expr.stripPis_instantiate1_isSome n' 0 hB)
      (fun i hi => by
        have := hfit (i + 1) (by simp; omega)
        simp only [openDomE, List.take_succ_cons, List.getD_cons_succ] at this
        simpa [Nat.add_assoc] using this)
    apply chainS.succ
    simpa [Nat.add_assoc] using this

theorem FieldTele.get {M : Name → List Nat → V} {φ : Name → Nat}
    {F : NestFieldKind → Nat → ((Nat → V) → Prop) → Expr → Expr → Prop}
    {ks : List NestFieldKind} {nds : List Expr} {d i : Nat} {P : (Nat → V) → Prop} {e : Expr}
    (h : FieldTele M φ F ks nds d P e) (hi : i < nds.length) :
    ∃ k Pi, ks[i]? = some k ∧ F k (d + i) Pi (nds[i]'hi) (openDomE e d i) ∧
      ∀ σ, chainS M φ e d P i σ → Pi σ := by
  induction h generalizing i with
  | nil => simp at hi
  | @cons k ks nd nds d P A B hr _ ih =>
    cases i with
    | zero =>
      refine ⟨k, P, rfl, hr, fun σ hσ => ?_⟩
      cases hσ with | zero h => exact h
    | succ i =>
      have ⟨k', Pi, hk, hR, hP⟩ := ih (i := i) (by simpa using hi)
      refine ⟨k', Pi, hk, ?_, fun σ hσ => ?_⟩
      · simp only [openDomE, List.getElem_cons_succ]
        rw [show d + (i + 1) = d + 1 + i by omega]
        exact hR
      · cases hσ with | succ h => exact hP σ h

/-- **A walked field's output, positionally**: bvar-closed, scoped at its depth, hole-free at an
ordinary kind. -/
theorem OutTele.get :
    ∀ {ks : List NestFieldKind} {nds : List Expr} {d : Nat} {P : (Nat → V) → Prop} {e : Expr},
      OutTele M φ ctx prog ks nds d P e → ∀ (i : Nat) (nd : Expr), nds[i]? = some nd →
        nd.looseBVarsBounded 0 = true ∧ Expr.WScoped (d + i) nd ∧
        (ks[i]? = some .ordinary → nd.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false) ∧
        ∀ σ, chainS M φ e d P i σ → evalF M φ nd σ = evalF M φ (openDomE e d i) σ := by
  intro ks nds d P e h i nd hn
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hn
  have ⟨k, Pi, hk, ⟨hb, hw, ho, he⟩, hp⟩ := FieldTele.get h hi
  exact ⟨hb, hw, fun h' => ho (Option.some.inj (hk.symm.trans h')), fun σ hσ => he σ (hp σ hσ)⟩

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
          underTeleF (fun l => evalF M φ (ndsA.getD l default)) base l n R := by
  intro n
  induction n with
  | zero => intros; exact ⟨trivial, rfl⟩
  | succ n ih =>
    intro l e ks nds P R he hnd hlen hdom hout htele
    cases hout with
    | nil => simp at hlen
    | @cons k ks nd nds _ _ A B hok hrest =>
      have ⟨_, _, _, heq⟩ := hok
      have ⟨hacc, hsz, hsm, htl⟩ := htele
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
      have ⟨h1, h2⟩ := ih (l + 1) _ ks nds _ _ he' hnd' (by simpa using hlen) hdom' hrest htl
      refine ⟨⟨AccOnF.of_eqOn hdom (fun σ hσ => (hEq σ hσ).symm) hacc, hsz,
        fun σ σ₀ hR => by
          show SmallAt w (evalF M φ (ndsA.getD l default) σ)
          rw [← hEq σ (hdom σ σ₀ hR).1]; exact hsm σ σ₀ hR, hUB ▸ h1⟩, ?_⟩
      show underTeleF _ base (l + 1) n _ = underTeleF _ base (l + 1) n _
      rw [h2, hUB]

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
          hs pre.length n pre) := by
  intro n
  induction n with
  | zero => intros; trivial
  | succ n ih =>
    intro e ks nds pre P he hnd hlen hP hout
    cases hout with
    | nil => simp at hlen
    | @cons kk ks nd nds _ _ A B hok hrest =>
      have ⟨_, _, _, heq⟩ := hok
      have hA : openDomE e₀ (nP + k) pre.length = A := by
        have := he 0; simp only [openDomE, Nat.add_zero] at this; exact this.symm
      have hN : ndsA.getD pre.length default = nd := by
        have := hnd 0
        simp only [List.getElem?_cons_zero, Nat.add_zero] at this
        rw [List.getD_eq_getElem?_getD, ← this]; rfl
      refine ConLeche.SetTheory.Tower.TeleEq_cons.mpr ⟨?_, fun a ha => ?_⟩
      · show evalF M φ (openDomE e₀ (nP + k) pre.length) _ = evalF M φ (ndsA.getD pre.length default) _
        rw [hA, hN]; exact (heq _ hP).symm
      · have := ih (B.instantiate1 (.fvar (nP + k + pre.length) A)) ks nds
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

/-! ## A walked frame constructor's telescope, for the producer -/

section Walked

-- one walk's two transports and the U4 bookkeeping, in one proof (as `memberCtorAcc`)
/-- **A walked constructor's telescope, read for the producer** (`memberCtorAcc` at any frames,
from the `ctors` judgment's `CtorWalkedA`): every field accessible as an OUTPUT telescope, the
bounds and the ordinary outputs reading only the parameters and the ordinary earlier fields
(`TMent`, U4), and the opened rest the walk's result. -/
theorem walkedCtorAcc {env : Env} {M : Name → List Nat → V}
    {φ : Name → Nat} {w : Nat} {ctx : NestCtx} {prog : List NestHole} {cnP kk nF : Nat}
    (hhi : ctx.hiAt prog.length = cnP + kk) (hcP : ctx.nP = cnP)
    {crest cur : Expr} {ks : List NestFieldKind} {nds : List Expr} {ts : List PosTree}
    (htele : PosD (pureOps .verified) env ctx
      (.tele prog (ctx.hiAt prog.length) nF 0 crest ks nds cur) ts)
    (hU4 : ((List.range nF).any fun i => ks.getD i .ordinary != .ordinary &&
      ConLeche.structUsedLater (closeTelescope nds (ctx.hiAt prog.length) cur) 0 i) = false)
    (hfr : Frame (cnP + kk) crest) {P : (Nat → V) → Prop} {R : FrameRel V}
    (hdom : ∀ σ σ', R σ σ' → P σ ∧ P σ')
    (hPi : PiAccThen M φ w ctx prog (ResultAt ctx prog (ctx.hiAt prog.length + nF) cur) nF
      (ctx.hiAt prog.length) nds R crest)
    (hOut : OutTele M φ ctx prog ks nds (ctx.hiAt prog.length) P crest)
    (hsm : ∀ m, m < nF → ∀ σ σ₀, underTeleF (fun l => evalF M φ (openDomE crest (cnP + kk) l))
      (cnP + kk) 0 m R σ σ₀ → SmallAt w (evalF M φ (openDomE crest (cnP + kk) m) σ)) :
    ∃ Af : Nat → (Nat → V) → V, nds.length = nF ∧ ks.length = nF ∧
      TeleAccF w Af (HoleQ ctx prog) (fun l => evalF M φ (nds.getD l default)) (cnP + kk) 0 nF
        R ∧
      (∀ l, InvOnF (TMent cnP kk (ordOf ks) l) (Af l)) ∧
      (∀ l, ordOf ks l = true →
        InvOnF (TMent cnP kk (ordOf ks) l) (evalF M φ (nds.getD l default))) ∧
      openRestE crest (cnP + kk) nF = cur := by
  rw [hhi] at hPi hOut
  have ⟨Af, htA, hinv, hQf⟩ := teleAccF_of_piAccThen
    (Qf := ResultAt ctx prog (cnP + kk + nF) cur) crest (cnP + kk) nF 0 crest nds R
    (fun m => by simp) (fun m hm σ σ₀ hr => by simpa using hsm m hm σ σ₀ hr) hPi
  have ⟨hkl, hnl, xs₀, hop₀, _⟩ := ConLeche.posD_tele_open htele
  rw [Nat.add_zero] at hop₀
  have hcurcl := (ConLeche.Verify.openPisAtFvars_bounded nF hop₀ hfr.2.1).1
  have hget := OutTele.get hOut
  have ⟨xs, rest, hop, _, hxs⟩ := open_of_erasedEq_closeTelescope nds (cnP + kk) cur
    (closeTelescope nds (cnP + kk) cur) (fun nd hnd => by
      have ⟨i, hi⟩ := List.getElem?_of_mem hnd
      exact (hget i nd hi).1) hcurcl (Expr.ErasedEq.rfl _)
  rw [hnl] at hop
  rw [hhi] at hU4
  have ⟨htO, _⟩ := teleAccF_out (M := M) (φ := φ) (ctx := ctx) (prog := prog)
    (Af := Af) (Q := HoleQ ctx prog) (w := w) crest (cnP + kk) nds nF 0 crest ks nds P R
    (fun m => by simp) (fun m => by simp) hkl hdom (by simpa using hOut) htA
  have ⟨hcurE, _, hcurW⟩ := hQf
  have hcurE' : openRestE crest (cnP + kk) nF = cur := by simpa using hcurE
  -- the normal form is scoped at the walk's depth
  have hWN : Expr.WScoped (cnP + kk) (closeTelescope nds (cnP + kk) cur) := by
    refine ConLeche.closeTelescope_wscoped nds (cnP + kk) cur (fun i nd h => (hget i nd h).2.1) ?_
    rw [hnl]; exact hcurW
  -- U4: a mentioned field level past the holes is an ordinary earlier field
  have htm : ∀ i nd, nds[i]? = some nd → ∀ l, nd.nestOcc [] l (l + 1) = true →
      ¬ (cnP ≤ l ∧ l < cnP + kk) → TMent cnP kk (ordOf ks) i l := by
    intro i nd hnd l hl hnh
    by_cases hlp : l < cnP
    · exact Or.inl hlp
    have hi : i < nF := by rw [← hnl]; exact (List.getElem?_eq_some_iff.mp hnd).1
    obtain ⟨z, hz, rfl⟩ := leaf_of_nestOcc' hl
    have hzl := Expr.fvarLeaves_lt_of_wscoped (hget i nd hnd).2.1 z hz
    refine Or.inr ⟨by omega, hzl, ?_⟩
    cases ho : ordOf ks (z.1 - (cnP + kk)) with
    | true => rfl
    | false =>
      exfalso
      have hno : (ks.getD (z.1 - (cnP + kk)) .ordinary != .ordinary) = true := by
        simpa [ordOf] using ho
      have hU : ConLeche.structUsedLater (closeTelescope nds (cnP + kk) cur) 0
          (z.1 - (cnP + kk)) = false := by
        cases hu : ConLeche.structUsedLater (closeTelescope nds (cnP + kk) cur) 0
          (z.1 - (cnP + kk))
        · rfl
        · have := List.any_eq_false.mp hU4 (z.1 - (cnP + kk)) (List.mem_range.mpr (by omega))
          simp [hu, -List.getD_eq_getElem?_getD, hno] at this
      obtain ⟨x, hx⟩ : ∃ x, xs[i]? = some x :=
        ⟨_, List.getElem?_eq_getElem (by rw [ConLeche.Verify.openPisAtFvars_length nF hop]; omega)⟩
      have hfree := u4_nestOccAt hop hWN hU (by omega) (by omega) hx
      have hE := hxs i x nd hx hnd
      rw [erasedEq_nestOcc _ _ hE, show cnP + kk + (z.1 - (cnP + kk)) = z.1 by omega] at hfree
      rw [hfree] at hl
      exact Bool.false_ne_true hl
  classical
  refine ⟨fun l => if l < nF then Af l else fun _ => empty, hnl, hkl,
    TeleAccF.congrAf' 0 nF (fun l' _ hl' => by simp only [ite_eq_left (show l' < nF by omega)])
      htO, fun l => ?_, fun l hol => ?_, hcurE'⟩
  · by_cases hl : l < nF
    · simp only [ite_eq_left hl]
      obtain ⟨nd, hnd⟩ : ∃ nd, nds[l]? = some nd := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have h0 := hinv l nd hl hnd
      rw [Nat.zero_add] at h0
      refine h0.mono fun i hi => ?_
      rcases hi with ⟨hm, hh⟩ | hp
      · exact htm l nd hnd i hm (by rw [hcP, hhi] at hh; exact hh)
      · exact Or.inl (by rw [hcP] at hp; exact hp)
    · simp only [ite_eq_right hl]; exact InvOnF.const _ _
  · by_cases hl : l < nF
    · obtain ⟨nd, hnd⟩ : ∃ nd, nds[l]? = some nd := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have hord : ks[l]? = some .ordinary := by
        obtain ⟨kk', hkk⟩ : ∃ kk', ks[l]? = some kk' := ⟨_, List.getElem?_eq_getElem (by omega)⟩
        rw [hkk]
        have : (ks.getD l .ordinary != .ordinary) = false := by simpa [ordOf] using hol
        rw [List.getD_eq_getElem?_getD, hkk] at this
        simpa using this
      have hno := (hget l nd hnd).2.2.1 hord
      rw [hcP, hhi] at hno
      rw [List.getD_eq_getElem?_getD, hnd, Option.getD_some]
      intro σ σ' hag
      refine eval_congr_ment nd ρ₀ fun l' hl' => hag l' (htm l nd hnd l' hl' fun ⟨h1, h2⟩ => ?_)
      rw [nestOcc_of_ment h1 h2 nd hl'] at hno
      exact Bool.noConfusion hno
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      intro σ σ' _; rfl

end Walked

/-! ## One member constructor -/

-- one walk, its two transports and the U4 bookkeeping, in one proof
/-- **A member constructor's walk, read for the producer** (the old `blockCtorAcc_of_walk`): at
a root hole relation at whose frames the crest is a placed, graded type, its fields small along
the relation, the derivation gives the walk's outputs reading as the inputs (`OutTele`), every
field accessible as an OUTPUT telescope with one bound per field, the bounds and the ordinary
outputs reading only the parameters and the ordinary earlier fields (`TMent`, U4), and the result
indices — the opened crest's rest — hole-free. -/
theorem memberCtorAcc {env : Env} {M : Name → List Nat → V}
    {φ : Name → Nat} {w : Nat} {ctx : NestCtx} (K : ContAccKit M φ w ctx env)
    (hred : RedSound M φ env) {nP k nF : Nat} (hhi : ctx.hiAt 0 = nP + k) (hcP : ctx.nP = nP)
    {crest tyN : Expr} {ks : List NestFieldKind} {ts : List PosTree}
    (hd : ConLeche.MemberCtorD (pureOps .verified) env ctx nF crest ks tyN ts)
    (hcov : (∃ k ∈ ks, k.flat = false) → K.ok) (hfr : Frame (nP + k) crest)
    {P : (Nat → V) → Prop} {R : FrameRel V} (hP : FrameDom M φ P crest)
    (hR : HoleRelA w ctx [] P R)
    (hsm : ∀ m, m < nF → ∀ σ σ₀, underTeleF (fun l => evalF M φ (openDomE crest (nP + k) l))
      (nP + k) 0 m R σ σ₀ → SmallAt w (evalF M φ (openDomE crest (nP + k) m) σ)) :
    ∃ (nds : List Expr) (Af : Nat → (Nat → V) → V),
      nds.length = nF ∧ ks.length = nF ∧
      OutTele M φ ctx [] ks nds (nP + k) P crest ∧
      TeleAccF w Af (HoleQ ctx []) (fun l => evalF M φ (nds.getD l default)) (nP + k) 0 nF R ∧
      (∀ l, InvOnF (TMent nP k (ordOf ks) l) (Af l)) ∧
      (∀ l, ordOf ks l = true →
        InvOnF (TMent nP k (ordOf ks) l) (evalF M φ (nds.getD l default))) ∧
      (∀ x ∈ (openRestE crest (nP + k) nF).getAppArgs, x.nestOcc ctx.names nP (nP + k) = false) := by
  have ⟨nds, cur, htele, htyN, hU4, _, hok⟩ := hd
  have hfr' : Frame (ctx.hiAt 0) crest := by rw [hhi]; exact hfr
  have ⟨hPi, hOut⟩ := posD_acc K hred htele hcov (by simp) hfr' hP hR
  rw [htyN] at hU4
  have ⟨Af, hnl, hkl, htA, hAf, hF, hcurE⟩ :=
    walkedCtorAcc hhi hcP htele hU4 hfr hR.dom hPi hOut hsm
  rw [Nat.add_zero, hhi] at hOut
  refine ⟨nds, Af, hnl, hkl, hOut, htA, hAf, hF, ?_⟩
  rw [hcurE]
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
    obtain ⟨nds, Af, hnl, hkl, hOut, htA, hAf, hF, hfree⟩ :=
      memberCtorAcc (K ψ) (redSoundS_of m₁ hoff₁ ψ) hhi' (by rw [rootCtx_nP, hdP]) hdD
        (hcov ψ c hc' j hj') ⟨hW, hB, hLB⟩ hRd.dom hR' hsm
    refine ⟨(nds, Af, (kinds.getD c []).getD j []), fun _ _ => ⟨fun X hX => ?_, hAf, hF, ?_,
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
    (fun c hc j hj => (hbb c j hc hj).2.1) (fun c hc j hj => (hbb c j hc hj).2.2.1)
    (Q := HoleQ (rootCtx p env₁) [])
    (fun i n hq => LfpDatum.holeQS_root (D := d.toLfp) (by rw [rootCtx_nP]; exact hdP.symm)
      (by rw [rootCtx_names_length]; exact hdk.symm)
      (fun t ht => by rw [rootCtx_nIdx p env₁ (by rw [← hdk]; exact ht)]; exact (hdI t).symm) hq)
    (fun c hc j hj => (hbb c j hc hj).2.2.2.1) (fun c hc j hj => (hbb c j hc hj).2.2.2.2)
  exact ⟨A, hA, hacc⟩

/-! ## The walk's outputs, for the constructors' lane -/

/-- The empty relation is a hole relation of any frames. -/
theorem holeRelAS_bot (w : Nat) (ctx : NestCtx) (prog : List NestHole) (P : (Nat → V) → Prop) :
    HoleRelA w ctx prog P (fun _ _ => False) where
  dom _ _ h := h.elim
  agree _ _ h := h.elim
  symm _ _ h := h
  ptFree _ _ _ h := h.elim
  lrefl _ _ h := h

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
    (holeRelAS_bot _ _ _ P)).2
  simpa using h

end ConLeche.Model
