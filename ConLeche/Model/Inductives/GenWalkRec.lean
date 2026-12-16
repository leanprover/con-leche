module

public import ConLeche.Model.Inductives.GenWalkRun

public section

/-!
# A recursive field's walk, read at its frames (task NOTERM, wave B, L5 Gen bulk, phase 4)

The value half of `posD_recShape` (`Verify/Inductives/GenWalkFacts.lean`), by induction on the
positivity derivation, never on the run: a recursive or reflexive field's walked normal form is
a closed telescope `closeTelescope bs dep w` of hole-free domains over the member hole applied
to hole-free indices, and the field's INPUT `e` reads, at every frame of a set `P` where `e` is
a placed, graded type, as `piTele` of the opened domains of the hole's value applied to the
indices' values, the leaf a graded type along every fit of the domains (`RecRead`,
`posD_recRead`; the whnf steps by `whnf_stepS`, the binders by `FrameDom.open`).

Along a telescope walk (`RecTele`, `tele_recTele`) every recursive field has this reading
under the earlier input domains opened at their levels, and `recTele_at` reads field
`pre.length` at a frame extended by a fit `pre` of the earlier domains (`OpenFits`).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS teleNth)
open ConLeche (Env Expr Name NestCtx NestHole NestFieldKind PosD PosJ PosTree pureOps ρ₀
  closeTelescope)

universe w

variable {V : Type w} [SetTheory V]

/-! ## 1. One recursive field -/

/-- The domains `bs` framed at their opening levels `dep, dep + 1, …`. -/
@[expose] def FramesAt (dep : Nat) (bs : List Expr) : Prop :=
  ∀ m (h : m < bs.length), Frame (dep + m) bs[m]

theorem FramesAt.cons {dep : Nat} {a : Expr} {bs : List Expr} (ha : Frame dep a)
    (hbs : FramesAt (dep + 1) bs) : FramesAt dep (a :: bs) := by
  intro m hm
  cases m with
  | zero => simpa using ha
  | succ m =>
    have := hbs m (by simpa using hm)
    rw [show dep + 1 + m = dep + (m + 1) by omega] at this
    simpa using this

/-- **What a recursive field's walk gives at its frames** (see the module docstring): its walked
normal form `nd` a closed telescope of hole-free framed domains over the member hole `nP + t`
applied to its full arity of hole-free indices, and its input `e` read at every frame of `P` as
`piTele` of the opened domains of the hole applied to the indices, the leaf a graded type along
every fit. -/
@[expose] def RecRead (M : Name → List Nat → V) (φ : Name → Nat) (ctx : NestCtx) (hi dep : Nat)
    (P : (Nat → V) → Prop) (t : Nat) (nd e : Expr) : Prop :=
  ∃ (bs : List Expr) (w ty : Expr), nd = closeTelescope bs dep w ∧
    w.getAppFn = .fvar (ctx.nP + t) ty ∧ ctx.nP + t < ctx.hiAt 0 ∧
    w.getAppArgs.length = ctx.nIdxs.getD t 0 ∧
    FramesAt dep bs ∧ Frame (dep + bs.length) w ∧ CloseOk closeTelescope dep bs w ∧
    (∀ x ∈ w.getAppArgs, x.nestOcc ctx.names ctx.nP hi = false) ∧
    (∀ b ∈ bs, b.nestOcc ctx.names ctx.nP hi = false) ∧
    ∀ σ, P σ →
      evalF M φ e σ = piTele (openTele M φ ρ₀ σ dep bs) (fun as =>
        appList (σ (ctx.nP + t)) (w.getAppArgs.map (eval M φ (setFs σ dep as) ρ₀)))
        (DefTeleS.openTele_apply M φ bs dep DefFrame.ρ₀_const (DefFrame.const σ))
        (hasListFun_walkRec σ bs dep (ctx.nP + t) w) ∧
      ∀ as, FitsS (openTele M φ ρ₀ σ dep bs) as → WellDenotedTy M φ (setFs σ dep as) ρ₀ w

private theorem posD_recReadS_aux {M : Name → List Nat → V} {φ : Name → Nat} {ctx : NestCtx}
    {env : Env} (hred : RedSound M φ env) {J : PosJ} {ts : List PosTree}
    (h : PosD (pureOps .verified) env ctx J ts) :
    ∀ {prog : List NestHole} {dep kb : Nat} {e : Expr} {k : NestFieldKind} {nf : Expr},
      J = .field prog dep kb e k nf → ∀ t, (k = .recursive t ∨ k = .reflexive t) →
      ctx.hiAt 0 ≤ dep → Frame dep e → ∀ {P : (Nat → V) → Prop}, FrameDom M φ P e →
      nf.looseBVarsBounded 0 = true ∧ Expr.WScoped dep nf ∧
        RecRead M φ ctx (ctx.hiAt prog.length) dep P t nf e := by
  induction h with
  | const hw hocc =>
    intro prog dep kb e k nf hJ t hk
    injection hJ with h1 h2 h3 h4 h5 h6
    subst h5
    rcases hk with hk | hk <;> exact nomatch hk
  | @pi prog₀ dep₀ kb₀ e₀ a b k₀ nb ts hw hocc ha hb ih =>
    intro prog dep kb e k nf hJ t hk hhi hfr P hP
    injection hJ with h1 h2 h3 h4 h5 h6
    subst h1 h2 h3 h4 h5 h6
    obtain ⟨hfw, -, hPw, heq⟩ := whnf_stepS hred hw hfr hP
    obtain ⟨hPb, -⟩ := FrameDom.open hfw hPw
    obtain ⟨hfa, hwb, hbb, hLb, -, -⟩ := Rules.Frame.binder (Or.inr rfl) hfw
    obtain ⟨hnbB, hnbW, bs, w, ty, rfl, hfn, hlt, hlen, hFs, hFw, hok, hfree, hbs, hval⟩ :=
      ih rfl t hk (by omega) (Rules.Frame.open hfa hwb hbb hLb) hPb
    refine ⟨?_, ?_, a :: bs, w, ty, rfl, hfn, hlt, hlen, FramesAt.cons hfa hFs,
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
  | @hole prog₀ dep₀ kb₀ e₀ w₀ i₀ ty₀ hw hocc hfn hlo hhi' hlen hfree =>
    intro prog dep kb e k nf hJ t hk hhi hfr P hP
    injection hJ with h1 h2 h3 h4 h5 h6
    subst h1 h2 h3 h4 h6
    have ht : i₀ - ctx.nP = t := by
      by_cases hkb : kb₀ = 0
      · simp only [hkb, ↓reduceIte] at h5
        rcases hk with hk | hk
        · rw [hk] at h5; injection h5
        · rw [hk] at h5; exact nomatch h5
      · simp only [hkb, ↓reduceIte] at h5
        rcases hk with hk | hk
        · rw [hk] at h5; exact nomatch h5
        · rw [hk] at h5; injection h5
    subst ht
    have hi : ctx.nP + (i₀ - ctx.nP) = i₀ := by omega
    obtain ⟨hfw, -, hPw, heq⟩ := whnf_stepS hred hw hfr hP
    refine ⟨hfw.2.1, hfw.1, [], w₀, ty₀, rfl, ?_, ?_, hlen, ?_, ?_, trivial, hfree, ?_, ?_⟩
    · rw [hi]; exact hfn
    · omega
    · intro m hm; exact absurd hm (Nat.not_lt_zero _)
    · simpa using hfw
    · intro b hb; simp at hb
    intro σ hσ
    refine ⟨?_, fun as hfit => ?_⟩
    · rw [heq σ hσ]
      simp only [evalF, openTele, piTele_nil, setFs_nil]
      conv => lhs; rw [← Expr.mkAppN_getApp w₀]
      rw [eval_mkAppN_appList, hfn, eval_fvar, hi]
    · cases as with
      | nil => simpa using (hPw σ hσ).2
      | cons _ _ => exact hfit.elim
  | frameHole hw hocc hfn hlo hhi hk hfree har =>
    intro prog dep kb e k nf hJ t hk'
    injection hJ with h1 h2 h3 h4 h5 h6
    subst h5
    rcases hk' with hk' | hk' <;> exact nomatch hk'
  | contNew =>
    intro prog dep kb e k nf hJ t hk
    injection hJ with h1 h2 h3 h4 h5 h6
    subst h5
    rcases hk with hk | hk <;> exact nomatch hk
  | contHit =>
    intro prog dep kb e k nf hJ t hk
    injection hJ with h1 h2 h3 h4 h5 h6
    subst h5
    rcases hk with hk | hk <;> exact nomatch hk
  | frame => intro _ _ _ _ _ _ hJ; exact nomatch hJ
  | ctorsNil => intro _ _ _ _ _ _ hJ; exact nomatch hJ
  | ctorsCons => intro _ _ _ _ _ _ hJ; exact nomatch hJ
  | teleNil => intro _ _ _ _ _ _ hJ; exact nomatch hJ
  | teleCons => intro _ _ _ _ _ _ hJ; exact nomatch hJ
  | seed => intro _ _ _ _ _ _ hJ; exact nomatch hJ

/-- **A recursive or reflexive field's walk, read at its frames** (`RecRead`). -/
theorem posD_recRead {M : Name → List Nat → V} {φ : Name → Nat} {ctx : NestCtx} {env : Env}
    (hred : RedSound M φ env) {prog : List NestHole} {dep kb : Nat} {e : Expr}
    {k : NestFieldKind} {nf : Expr} {ts : List PosTree}
    (h : PosD (pureOps .verified) env ctx (.field prog dep kb e k nf) ts) (t : Nat)
    (hk : k = .recursive t ∨ k = .reflexive t) (hhi : ctx.hiAt 0 ≤ dep) (hfr : Frame dep e)
    {P : (Nat → V) → Prop} (hP : FrameDom M φ P e) :
    RecRead M φ ctx (ctx.hiAt prog.length) dep P t nf e :=
  (posD_recReadS_aux hred h rfl t hk hhi hfr hP).2.2

/-! ## 2. Along a telescope -/

/-- **The walked fields' readings, field by field** (`OutTele`'s twin): every recursive or
reflexive field has its `RecRead` under the earlier input domains opened at their levels. -/
@[expose] def RecTele (M : Name → List Nat → V) (φ : Name → Nat) (ctx : NestCtx) (hi : Nat) :
    List NestFieldKind → List Expr → Nat → ((Nat → V) → Prop) → Expr → Prop
  | [], [], _, _, _ => True
  | k :: ks, nd :: nds, d, P, .forallE A B =>
    (∀ t, (k = .recursive t ∨ k = .reflexive t) → RecRead M φ ctx hi d P t nd A) ∧
      RecTele M φ ctx hi ks nds (d + 1) (underDom P d (evalF M φ A))
        (B.instantiate1 (.fvar d A))
  | _, _, _, _, _ => False

private theorem tele_recTeleS_aux {M : Name → List Nat → V} {φ : Name → Nat} {ctx : NestCtx}
    {env : Env} (hred : RedSound M φ env) {J : PosJ} {ts : List PosTree}
    (h : PosD (pureOps .verified) env ctx J ts) :
    ∀ {prog : List NestHole} {base nF j : Nat} {cur : Expr} {ks : List NestFieldKind}
      {nds : List Expr} {res : Expr},
      J = .tele prog base nF j cur ks nds res → ctx.hiAt 0 ≤ base + j → Frame (base + j) cur →
      ∀ {P : (Nat → V) → Prop}, FrameDom M φ P cur →
        RecTele M φ ctx (ctx.hiAt prog.length) ks nds (base + j) P cur := by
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
    exact ⟨fun t hk => posD_recRead hred ha t hk hhi hfa hPa, hT⟩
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

/-- **A telescope walk's recursive fields, read at their frames** (`RecTele`). -/
theorem tele_recTele {M : Name → List Nat → V} {φ : Name → Nat} {ctx : NestCtx} {env : Env}
    (hred : RedSound M φ env) {prog : List NestHole} {base nF j : Nat} {cur : Expr}
    {ks : List NestFieldKind} {nds : List Expr} {res : Expr} {ts : List PosTree}
    (h : PosD (pureOps .verified) env ctx (.tele prog base nF j cur ks nds res) ts)
    (hhi : ctx.hiAt 0 ≤ base + j) (hfr : Frame (base + j) cur) {P : (Nat → V) → Prop}
    (hP : FrameDom M φ P cur) :
    RecTele M φ ctx (ctx.hiAt prog.length) ks nds (base + j) P cur :=
  tele_recTeleS_aux hred h rfl hhi hfr hP

/-- **A recursive field of a walked telescope, read at a fit of the earlier domains**: field
`pre.length`'s reading holds at the frame `setFs σ d pre` (a frame of `P` extended by a fit of
the earlier opened domains), at its opened input domain. -/
theorem recTele_at {M : Name → List Nat → V} {φ : Name → Nat} {ctx : NestCtx} {hi : Nat} :
    ∀ (pre : List V) {ks : List NestFieldKind} {nds : List Expr} {d : Nat}
      {P : (Nat → V) → Prop} {e : Expr} {σ : Nat → V},
      RecTele M φ ctx hi ks nds d P e → P σ → OpenFits M φ e d σ pre →
      ∀ (t : Nat) (hi' : pre.length < nds.length),
        (ks[pre.length]? = some (.recursive t) ∨ ks[pre.length]? = some (.reflexive t)) →
        RecRead M φ ctx hi (d + pre.length) (fun τ => τ = setFs σ d pre) t (nds[pre.length]'hi')
          (openDomE e d pre.length)
  | [], ks, nds, d, P, e, σ, hT, hP, _, t, hi', hk => by
    match ks, nds, e, hT with
    | k :: ks', nd :: nds', .forallE A B, ⟨hr, _⟩ =>
      have hk' : k = .recursive t ∨ k = .reflexive t := by
        rcases hk with hk | hk <;> simp at hk <;> simp [hk]
      obtain ⟨bs, w, ty, h1, h2, h3, h4, h5, h6, h7, h8, h9, hv⟩ := hr t hk'
      exact ⟨bs, w, ty, h1, h2, h3, h4, h5, h6, h7, h8, h9, fun τ hτ => (by
        rw [hτ]; exact hv _ hP)⟩
  | a :: pre, ks, nds, d, P, e, σ, hT, hP, hF, t, hi', hk => by
    match ks, nds, e, hT, hF with
    | k :: ks', nd :: nds', .forallE A B, ⟨_, hT'⟩, hF =>
      have h := recTele_at pre hT' ⟨σ, a, rfl, hP, hF.1⟩ hF.2 t (by simpa using hi')
        (by simpa using hk)
      simp only [List.length_cons, openDomE, List.getElem_cons_succ]
      rw [show d + (pre.length + 1) = d + 1 + pre.length by omega, setFs_cons]
      exact h

/-- `recTele_at` at a field index `i` named apart. -/
theorem recTele_at' {M : Name → List Nat → V} {φ : Name → Nat} {ctx : NestCtx} {hi : Nat}
    {pre : List V} {ks : List NestFieldKind} {nds : List Expr} {d : Nat}
    {P : (Nat → V) → Prop} {e : Expr} {σ : Nat → V}
    (hT : RecTele M φ ctx hi ks nds d P e) (hP : P σ) (hF : OpenFits M φ e d σ pre)
    {i : Nat} (hl : pre.length = i) (t : Nat) (hi' : i < nds.length)
    (hk : ks[i]? = some (.recursive t) ∨ ks[i]? = some (.reflexive t)) :
    RecRead M φ ctx hi (d + i) (fun τ => τ = setFs σ d pre) t (nds[i]'hi') (openDomE e d i) := by
  subst hl
  exact recTele_at pre hT hP hF t hi' hk

/-! ## 3. At the root crest -/

/-- A block frame is the empty one with the fields set past the holes. -/
theorem blockFrame_eq_setFs (nP k : Nat) (ps hs : List V) :
    ∀ pre : List V, blockFrame nP k ps hs pre = setFs (blockFrame nP k ps hs []) (nP + k) pre := by
  intro pre
  funext l
  by_cases h1 : l < nP + k
  · rw [setFs_lt pre h1]; unfold blockFrame; simp [h1]
  · by_cases h2 : l < nP + k + pre.length
    · obtain ⟨m, rfl⟩ : ∃ m, l = nP + k + m := ⟨l - (nP + k), by omega⟩
      rw [setFs_at pre (by omega)]
      unfold blockFrame; simp [show ¬ nP + k + m < nP by omega, h1]
    · rw [setFs_ge pre (by omega)]
      unfold blockFrame
      simp only [show ¬ l < nP by omega, h1, ↓reduceIte, List.getD_nil]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl

/-- **A recursive field of a member constructor, read at the root crest** (`RootReads` and the
root walk's telescope derivation): at a hole tuple and fitting fields, the datum's `i`-th field
set is `piTele` of the walked field's opened domains of member `t`'s hole applied to its indices,
the walked field's leaf a graded type along every fit. -/
theorem rootField_read {M₁ : Name → List Nat → V} {p : ConLeche.BlockShape} {env₁ : Env}
    {d : BlockData V} {ψ : Name → Nat} {ps : List V} {c j : Nat}
    (h : RootReads M₁ p env₁ d ψ ps c j) (hred : RedSound M₁ ψ env₁)
    (hd : d.nP + d.k = (rootCtx p env₁).hiAt 0)
    {ks : List NestFieldKind} {nds : List Expr} {cur : Expr} {ts : List PosTree}
    (htele : PosD (pureOps .verified) env₁ (rootCtx p env₁)
      (.tele [] ((rootCtx p env₁).hiAt 0) (d.nF c j) 0 (rootCrest p env₁ c j) ks nds cur) ts)
    (hfr : Frame ((rootCtx p env₁).hiAt 0) (rootCrest p env₁ c j))
    (hst : ((rootCrest p env₁ c j).stripPis (d.nF c j)).isSome = true)
    {X : Nat → V} (hX : InTupleSpace (d.w ψ) d.k (d.toLfp.idx ψ ps) X) {fs : List V}
    (hfs : FitsS (d.fields ψ c j ps (d.toLfp.holes ψ ps X)) fs) {i t : Nat}
    (hi : i < d.nF c j) (hin : i < nds.length)
    (hk : ks[i]? = some (.recursive t) ∨ ks[i]? = some (.reflexive t)) :
    ∃ (bs : List Expr) (w ty : Expr), nds[i] = closeTelescope bs (d.nP + d.k + i) w ∧
      w.getAppFn = .fvar ((rootCtx p env₁).nP + t) ty ∧
      (rootCtx p env₁).nP + t < (rootCtx p env₁).hiAt 0 ∧
      w.getAppArgs.length = (rootCtx p env₁).nIdxs.getD t 0 ∧
      FramesAt (d.nP + d.k + i) bs ∧ Frame (d.nP + d.k + i + bs.length) w ∧
      CloseOk closeTelescope (d.nP + d.k + i) bs w ∧
      (∀ x ∈ w.getAppArgs,
        x.nestOcc (rootCtx p env₁).names (rootCtx p env₁).nP ((rootCtx p env₁).hiAt 0) = false) ∧
      (∀ b ∈ bs,
        b.nestOcc (rootCtx p env₁).names (rootCtx p env₁).nP ((rootCtx p env₁).hiAt 0) = false) ∧
      teleNth (d.fields ψ c j ps (d.toLfp.holes ψ ps X)) i (fs.take i) =
        piTele (openTele M₁ ψ ρ₀ (blockFrame d.nP d.k ps (d.toLfp.holes ψ ps X) (fs.take i))
          (d.nP + d.k + i) bs) (fun as =>
          appList (blockFrame d.nP d.k ps (d.toLfp.holes ψ ps X) (fs.take i)
              ((rootCtx p env₁).nP + t))
            (w.getAppArgs.map (eval M₁ ψ
              (setFs (blockFrame d.nP d.k ps (d.toLfp.holes ψ ps X) (fs.take i))
                (d.nP + d.k + i) as) ρ₀)))
          (DefTeleS.openTele_apply M₁ ψ bs (d.nP + d.k + i) DefFrame.ρ₀_const (DefFrame.const _))
          (hasListFun_walkRec _ bs (d.nP + d.k + i) ((rootCtx p env₁).nP + t) w) ∧
      ∀ as, FitsS (openTele M₁ ψ ρ₀
          (blockFrame d.nP d.k ps (d.toLfp.holes ψ ps X) (fs.take i)) (d.nP + d.k + i) bs) as →
        WellDenotedTy M₁ ψ (setFs (blockFrame d.nP d.k ps (d.toLfp.holes ψ ps X) (fs.take i))
          (d.nP + d.k + i) as) ρ₀ w := by
  have hσ0 : holeFrames d ψ ps (blockFrame d.nP d.k ps (d.toLfp.holes ψ ps X) []) := ⟨X, hX, rfl⟩
  have hT := tele_recTele hred htele (by omega) (by simpa using hfr) h.dom
  rw [Nat.add_zero, ← hd] at hT
  have hF := OpenFits.take i (rootReads_openFits h hX hst hfs)
  have hl : (fs.take i).length = i := by
    rw [List.length_take, hfs.length_eq]; omega
  obtain ⟨bs, w, ty, h1, h2, h3, h4, h5, h6, h7, h8, h9, hv⟩ :=
    recTele_at' hT hσ0 hF hl t hin hk
  obtain ⟨hval, hwd⟩ := hv _ rfl
  rw [← blockFrame_eq_setFs] at hval hwd
  refine ⟨bs, w, ty, h1, h2, h3, h4, h5, h6, h7, h8, h9, ?_, hwd⟩
  rw [rootReads_teleNth h hX hfs hi]
  exact hval

end ConLeche.Model
