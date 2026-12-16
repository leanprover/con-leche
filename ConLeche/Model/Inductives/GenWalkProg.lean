module

public import ConLeche.Model.Inductives.GenWalkRec

public section

/-!
# A frame-hole field's walk, read at its frames (task NOTERM, Gen bulk X6)

The frame-hole twin of `GenWalkRec.lean` (the in-progress kind, `PosD.frameHole`), by induction
on the positivity derivation, never on the run: an in-progress field's walked normal form is a
closed telescope `closeTelescope bs dep w` of hole-free domains over a frame hole `i` of the
walk's stack applied to its full arity of hole-free indices, and the field's INPUT `e` reads, at
every frame of a set `P` where `e` is a placed, graded type, as `piTele` of the opened domains of
the hole's value applied to the indices' values, the leaf a graded type along every fit
(`ProgRead`, `posD_progRead`).

Along a telescope walk (`ProgTele`, `tele_progTele`) every in-progress field has this reading
under the earlier input domains opened at their levels; `progTele_get` reads field `i` at one
frame set holding every frame of `P` extended by a fit of the earlier domains.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS teleNth)
open ConLeche (Env Expr Name NestCtx NestHole NestFieldKind PosD PosJ PosTree pureOps ρ₀
  closeTelescope)

universe w

variable {V : Type w} [SetTheory V]

/-! ## 1. One in-progress field -/

/-- **What an in-progress field's walk gives at its frames** (see the module docstring): its
walked normal form `nd` a closed telescope of hole-free framed domains over the frame hole `i`
(stack entry `h`) applied to its full arity of hole-free indices, and its input `e` read at every
frame of `P` as `piTele` of the opened domains of the hole applied to the indices, the leaf a
graded type along every fit. -/
@[expose] def ProgRead (M : Name → List Nat → V) (φ : Name → Nat) (ctx : NestCtx)
    (prog : List NestHole) (dep : Nat) (P : (Nat → V) → Prop) (nd e : Expr) : Prop :=
  ∃ (bs : List Expr) (w ty : Expr) (i : Nat) (h : NestHole), nd = closeTelescope bs dep w ∧
    w.getAppFn = .fvar i ty ∧ ctx.hiAt 0 ≤ i ∧ i < ctx.hiAt prog.length ∧
    prog.reverse[i - ctx.hiAt 0]? = some h ∧ w.getAppArgs.length = h.nIdx ∧
    FramesAt dep bs ∧ Frame (dep + bs.length) w ∧ CloseOk closeTelescope dep bs w ∧
    (∀ x ∈ w.getAppArgs, x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false) ∧
    (∀ b ∈ bs, b.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false) ∧
    ∀ σ, P σ →
      evalF M φ e σ = piTele (openTele M φ ρ₀ σ dep bs) (fun as =>
        appList (σ i) (w.getAppArgs.map (eval M φ (setFs σ dep as) ρ₀)))
        (DefTeleS.openTele_apply M φ bs dep DefFrame.ρ₀_const (DefFrame.const σ))
        (hasListFun_walkRec σ bs dep i w) ∧
      ∀ as, FitsS (openTele M φ ρ₀ σ dep bs) as → WellDenotedTy M φ (setFs σ dep as) ρ₀ w

private theorem posD_progReadS_aux {M : Name → List Nat → V} {φ : Name → Nat} {ctx : NestCtx}
    {env : Env} (hred : RedSound M φ env) {J : PosJ} {ts : List PosTree}
    (h : PosD (pureOps .verified) env ctx J ts) :
    ∀ {prog : List NestHole} {dep kb : Nat} {e : Expr} {k : NestFieldKind} {nf : Expr},
      J = .field prog dep kb e k nf → k = .inProgress →
      ctx.hiAt prog.length ≤ dep → Frame dep e → ∀ {P : (Nat → V) → Prop}, FrameDom M φ P e →
      nf.looseBVarsBounded 0 = true ∧ Expr.WScoped dep nf ∧
        ProgRead M φ ctx prog dep P nf e := by
  induction h with
  | const hw hocc =>
    intro prog dep kb e k nf hJ hk
    injection hJ with h1 h2 h3 h4 h5 h6
    subst h5
    exact nomatch hk
  | @pi prog₀ dep₀ kb₀ e₀ a b k₀ nb ts hw hocc ha hb ih =>
    intro prog dep kb e k nf hJ hk hhi hfr P hP
    injection hJ with h1 h2 h3 h4 h5 h6
    subst h1 h2 h3 h4 h5 h6
    obtain ⟨hfw, -, hPw, heq⟩ := whnf_stepS hred hw hfr hP
    obtain ⟨hPb, -⟩ := FrameDom.open hfw hPw
    obtain ⟨hfa, hwb, hbb, hLb, -, -⟩ := Rules.Frame.binder (Or.inr rfl) hfw
    obtain ⟨hnbB, hnbW, bs, w, ty, i, hh, rfl, hfn, hlo, hlt, hhk, hlen, hFs, hFw, hok, hfree,
      hbs, hval⟩ := ih rfl hk (by omega) (Rules.Frame.open hfa hwb hbb hLb) hPb
    refine ⟨?_, ?_, a :: bs, w, ty, i, hh, rfl, hfn, hlo, hlt, hhk, hlen, FramesAt.cons hfa hFs,
      by simpa [Nat.add_assoc, Nat.add_comm 1] using hFw,
      ⟨hnbB, hnbW.fvarsBelow, hok⟩, hfree, ?_, fun σ hσ => ⟨?_, ?_⟩⟩
    · simp only [Expr.looseBVarsBounded, Bool.and_eq_true]
      exact ⟨hfa.2.1, ConLeche.looseBVarsBounded_abstract1 _ 0 hnbB⟩
    · simp only [Expr.WScoped]
      exact ⟨hfa.1, ConLeche.WScoped.abstract1 0 hnbW⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ha
      · exact hbs x hx
    · rw [heq σ hσ]
      simp only [evalF, eval_forallE, openTele, piTele_cons]
      refine piV_congr fun x hx => ?_
      rw [← eval_open hwb.fvarsBelow x ρ₀ (ty := a)]
      have h := (hval (setF σ dep₀ x) ⟨σ, x, rfl, hσ, hx⟩).1
      simp only [evalF] at h
      rw [h]
      exact piTele_congr _ fun as _ => by rw [setF_lt x (by omega)]; rfl
    · intro as hfit
      cases as with
      | nil => exact hfit.elim
      | cons x as =>
        obtain ⟨hx, hfit⟩ := hfit
        rw [setFs_cons]
        exact (hval (setF σ dep₀ x) ⟨σ, x, rfl, hσ, hx⟩).2 as hfit
  | hole =>
    intro prog dep kb e k nf hJ hk
    injection hJ with h1 h2 h3 h4 h5 h6
    subst h5
    split at hk <;> exact nomatch hk
  | @frameHole prog₀ dep₀ kb₀ e₀ w₀ i₀ ty₀ h₀ hw hocc hfn hlo hhi' hk hfree har =>
    intro prog dep kb e k nf hJ _ hhi hfr P hP
    injection hJ with h1 h2 h3 h4 h5 h6
    subst h1 h2 h3 h4 h6
    obtain ⟨hfw, -, hPw, heq⟩ := whnf_stepS hred hw hfr hP
    refine ⟨hfw.2.1, hfw.1, [], w₀, ty₀, i₀, h₀, rfl, hfn, hlo, hhi', hk, har, ?_, ?_, trivial,
      hfree, ?_, ?_⟩
    · intro m hm; exact absurd hm (Nat.not_lt_zero _)
    · simpa using hfw
    · intro b hb; simp at hb
    intro σ hσ
    refine ⟨?_, fun as hfit => ?_⟩
    · rw [heq σ hσ]
      simp only [evalF, openTele, piTele_nil, setFs_nil]
      conv => lhs; rw [← Expr.mkAppN_getApp w₀]
      rw [eval_mkAppN_appList, hfn, eval_fvar]
    · cases as with
      | nil => simpa using (hPw σ hσ).2
      | cons _ _ => exact hfit.elim
  | contNew =>
    intro prog dep kb e k nf hJ hk
    injection hJ with h1 h2 h3 h4 h5 h6
    subst h5
    exact nomatch hk
  | contHit =>
    intro prog dep kb e k nf hJ hk
    injection hJ with h1 h2 h3 h4 h5 h6
    subst h5
    exact nomatch hk
  | frame => intro _ _ _ _ _ _ hJ; exact nomatch hJ
  | ctorsNil => intro _ _ _ _ _ _ hJ; exact nomatch hJ
  | ctorsCons => intro _ _ _ _ _ _ hJ; exact nomatch hJ
  | teleNil => intro _ _ _ _ _ _ hJ; exact nomatch hJ
  | teleCons => intro _ _ _ _ _ _ hJ; exact nomatch hJ
  | seed => intro _ _ _ _ _ _ hJ; exact nomatch hJ

/-- **An in-progress field's walk, read at its frames** (`ProgRead`). -/
theorem posD_progRead {M : Name → List Nat → V} {φ : Name → Nat} {ctx : NestCtx} {env : Env}
    (hred : RedSound M φ env) {prog : List NestHole} {dep kb : Nat} {e : Expr} {nf : Expr}
    {ts : List PosTree}
    (h : PosD (pureOps .verified) env ctx (.field prog dep kb e .inProgress nf) ts)
    (hhi : ctx.hiAt prog.length ≤ dep) (hfr : Frame dep e)
    {P : (Nat → V) → Prop} (hP : FrameDom M φ P e) :
    ProgRead M φ ctx prog dep P nf e :=
  (posD_progReadS_aux hred h rfl rfl hhi hfr hP).2.2

/-! ## 2. Along a telescope -/

/-- **The walked fields' readings, field by field** (`RecTele`'s twin): every in-progress field
has its `ProgRead` under the earlier input domains opened at their levels. -/
@[expose] def ProgTele (M : Name → List Nat → V) (φ : Name → Nat) (ctx : NestCtx)
    (prog : List NestHole) :
    List NestFieldKind → List Expr → Nat → ((Nat → V) → Prop) → Expr → Prop
  | [], [], _, _, _ => True
  | k :: ks, nd :: nds, d, P, .forallE A B =>
    (k = .inProgress → ProgRead M φ ctx prog d P nd A) ∧
      ProgTele M φ ctx prog ks nds (d + 1) (underDom P d (evalF M φ A))
        (B.instantiate1 (.fvar d A))
  | _, _, _, _, _ => False

private theorem tele_progTeleS_aux {M : Name → List Nat → V} {φ : Name → Nat} {ctx : NestCtx}
    {env : Env} (hred : RedSound M φ env) {J : PosJ} {ts : List PosTree}
    (h : PosD (pureOps .verified) env ctx J ts) :
    ∀ {prog : List NestHole} {base nF j : Nat} {cur : Expr} {ks : List NestFieldKind}
      {nds : List Expr} {res : Expr},
      J = .tele prog base nF j cur ks nds res → ctx.hiAt prog.length ≤ base + j →
      Frame (base + j) cur → ∀ {P : (Nat → V) → Prop}, FrameDom M φ P cur →
        ProgTele M φ ctx prog ks nds (base + j) P cur := by
  induction h with
  | teleNil =>
    intro prog base nF j cur ks nds res hJ _ _ P _
    injection hJ with h1 h2 h3 h4 h5 h6 h7 h8
    subst h6 h7
    trivial
  | @teleCons prog₀ base₀ nF₀ j₀ a b k nd ks₀ nds₀ res₀ ts ts' ha hb iha ihb =>
    intro prog base nF j cur ks nds res hJ hhi hfr P hP
    injection hJ with h1 h2 h3 h4 h5 h6 h7 h8
    subst h1 h2 h4 h5 h6 h7
    obtain ⟨hPb, hPa⟩ := FrameDom.open hfr hP
    obtain ⟨hfa, hwb, hbb, hLb, -, -⟩ := Rules.Frame.binder (Or.inr rfl) hfr
    have hfr' := Rules.Frame.open hfa hwb hbb hLb
    rw [show base₀ + j₀ + 1 = base₀ + (j₀ + 1) by omega] at hfr'
    have hT := ihb rfl (by omega) hfr' hPb
    rw [show base₀ + (j₀ + 1) = base₀ + j₀ + 1 by omega] at hT
    exact ⟨fun hk => by subst hk; exact posD_progRead hred ha hhi hfa hPa, hT⟩
  | const => intro _ _ _ _ _ _ _ _ hJ; exact nomatch hJ
  | pi => intro _ _ _ _ _ _ _ _ hJ; exact nomatch hJ
  | hole => intro _ _ _ _ _ _ _ _ hJ; exact nomatch hJ
  | frameHole => intro _ _ _ _ _ _ _ _ hJ; exact nomatch hJ
  | contNew => intro _ _ _ _ _ _ _ _ hJ; exact nomatch hJ
  | contHit => intro _ _ _ _ _ _ _ _ hJ; exact nomatch hJ
  | frame => intro _ _ _ _ _ _ _ _ hJ; exact nomatch hJ
  | ctorsNil => intro _ _ _ _ _ _ _ _ hJ; exact nomatch hJ
  | ctorsCons => intro _ _ _ _ _ _ _ _ hJ; exact nomatch hJ
  | seed => intro _ _ _ _ _ _ _ _ hJ; exact nomatch hJ

/-- **A telescope walk's in-progress fields, read at their frames** (`ProgTele`). -/
theorem tele_progTele {M : Name → List Nat → V} {φ : Name → Nat} {ctx : NestCtx} {env : Env}
    (hred : RedSound M φ env) {prog : List NestHole} {base nF j : Nat} {cur : Expr}
    {ks : List NestFieldKind} {nds : List Expr} {res : Expr} {ts : List PosTree}
    (h : PosD (pureOps .verified) env ctx (.tele prog base nF j cur ks nds res) ts)
    (hhi : ctx.hiAt prog.length ≤ base + j) (hfr : Frame (base + j) cur) {P : (Nat → V) → Prop}
    (hP : FrameDom M φ P cur) :
    ProgTele M φ ctx prog ks nds (base + j) P cur :=
  tele_progTeleS_aux hred h rfl hhi hfr hP

/-- **An in-progress field of a walked telescope, its reading at one frame set**: field `i`'s
reading holds at a set of frames holding every frame of `P` extended by a fit of the earlier
domains. -/
theorem progTele_get {M : Name → List Nat → V} {φ : Name → Nat} {ctx : NestCtx}
    {prog : List NestHole} :
    ∀ (i : Nat) {ks : List NestFieldKind} {nds : List Expr} {d : Nat}
      {P : (Nat → V) → Prop} {e : Expr},
      ProgTele M φ ctx prog ks nds d P e →
      ∀ (hi' : i < nds.length), ks[i]? = some .inProgress →
        ∃ Pi : (Nat → V) → Prop,
          ProgRead M φ ctx prog (d + i) Pi (nds[i]'hi') (openDomE e d i) ∧
          ∀ σ pre, P σ → OpenFits M φ e d σ pre → pre.length = i → Pi (setFs σ d pre)
  | 0, ks, nds, d, P, e, hT, hi', hk => by
    match ks, nds, e, hT with
    | k :: ks', nd :: nds', .forallE A B, ⟨hr, _⟩ =>
      have hk' : k = .inProgress := by simpa using hk
      refine ⟨P, hr hk', fun σ pre hσ _ hl => ?_⟩
      rw [List.length_eq_zero_iff.mp hl]
      simpa using hσ
  | i + 1, ks, nds, d, P, e, hT, hi', hk => by
    match ks, nds, e, hT with
    | k :: ks', nd :: nds', .forallE A B, ⟨_, hT'⟩ =>
      obtain ⟨Pi, hR, hP⟩ := progTele_get i hT' (by simpa using hi') (by simpa using hk)
      refine ⟨Pi, ?_, fun σ pre hσ hF hl => ?_⟩
      · simp only [openDomE, List.getElem_cons_succ]
        rw [show d + (i + 1) = d + 1 + i by omega]
        exact hR
      · match pre, hF with
        | a :: pre', hF =>
          rw [setFs_cons]
          exact hP (setF σ d a) pre' ⟨σ, a, rfl, hσ, hF.1⟩ hF.2 (by simpa using hl)

end ConLeche.Model
