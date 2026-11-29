module

public import ConLeche.Model.Inductives.GenWalkRecS

public section

/-!
# A container field's walk, read at its frames (task NOTERM, Gen bulk, the container arm)

The container twin of `GenWalkRecS.lean`, by induction on the positivity derivation, never on
the run: a field of kind `nested` has a walked normal form `closeTelescope bs dep w` of hole-free
framed domains over a leaf `w = C.{us} args` headed by a container constant `C` (no member), whose
parameters `args.take nPc` are scoped below the frames' holes and whose indices are hole-free;
the field's derivation lists the container's node (`node prog anc ⟨C, us, args.take nPc⟩ grp _`,
`C` in its group: `contNew`'s group head, `contHit`'s member); and the field's INPUT `e` reads, at
every frame of a set `P` where `e` is a placed, graded type, as `piTele` of the opened domains of
the leaf's value, the leaf placed and a graded type along every fit of the domains
(`NestReadS`, `posD_nestReadS`).

Along a telescope walk (`NestTeleS`, `tele_nestTeleS`) every container field has this reading
under the earlier input domains opened at their levels, its node among the telescope's trees,
and `nestTele_at'` reads field `pre.length` at a frame extended by a fit `pre` of the earlier
domains; `rootFieldNest_read` is the reading at a member constructor's root crest (the datum's
field set at a hole tuple and fitting fields).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS teleNth)
open ConLeche (Env Expr Name Level ConstantVal CheckM NestCtx NestHole NestFieldKind PosD PosJ
  PosTree pureOps ρ₀ closeTelescope)

universe w

variable {V : Type w} [SetTheory V]

/-! ## 1. One container field -/

/-- **What a container field's walk gives at its frames** (see the module docstring), its node
among the trees `T`. -/
@[expose] def NestReadS (M : Name → List Nat → V) (φ : Name → Nat) (env : Env) (ctx : NestCtx)
    (prog : List NestHole) (dep : Nat) (P : (Nat → V) → Prop) (T : List PosTree) (nd e : Expr) :
    Prop :=
  ∃ (bs : List Expr) (w : Expr) (n : Name) (us : List Level) (nPc nI : Nat)
    (L : List (ConstantVal × Nat)) (cty : Expr) (grp : List (Name × Expr))
    (anc : List NestHole) (kids : List PosTree),
    nd = closeTelescope bs dep w ∧ w.getAppFn = .const n us ∧ ctx.names.contains n = false ∧
    ConLeche.nestContainer ctx n = some (nPc, L) ∧ w.getAppArgs.length = nPc + nI ∧
    ConLeche.nestInstType (m := CheckM) ctx (pureOps .verified) env (ctx.hiAt prog.length)
      ⟨n, us, w.getAppArgs.take nPc⟩ = .ok (nI, cty) ∧
    (∀ x ∈ w.getAppArgs.drop nPc, x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false) ∧
    (∀ x ∈ w.getAppArgs.take nPc, x.bvarB = 0 ∧ Expr.WScoped (ctx.hiAt prog.length) x) ∧
    n ∈ grp.map (·.1) ∧ PosTree.node prog anc ⟨n, us, w.getAppArgs.take nPc⟩ grp kids ∈ T ∧
    FramesAt dep bs ∧ Frame (dep + bs.length) w ∧ CloseOk closeTelescope dep bs w ∧
    (∀ b ∈ bs, b.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false) ∧
    ∀ σ, P σ →
      evalF M φ e σ = piTele (openTele M φ ρ₀ σ dep bs) (fun as => eval M φ (setFs σ dep as) ρ₀ w) ∧
      ∀ as, FitsS (openTele M φ ρ₀ σ dep bs) as →
        FvarsOk M φ (setFs σ dep as) w ∧ WellDenotedTy M φ (setFs σ dep as) ρ₀ w

/-- A larger tree list keeps the reading. -/
theorem NestReadS.mono {M : Name → List Nat → V} {φ : Name → Nat} {env : Env} {ctx : NestCtx}
    {prog : List NestHole} {dep : Nat} {P : (Nat → V) → Prop} {T T' : List PosTree}
    {nd e : Expr} (h : NestReadS M φ env ctx prog dep P T nd e) (hT : ∀ t ∈ T, t ∈ T') :
    NestReadS M φ env ctx prog dep P T' nd e := by
  obtain ⟨bs, w, n, us, nPc, nI, L, cty, grp, anc, kids, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    h11⟩ := h
  exact ⟨bs, w, n, us, nPc, nI, L, cty, grp, anc, kids, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    hT _ h10, h11⟩

private theorem posD_nestReadS_aux {M : Name → List Nat → V} {φ : Name → Nat} {ctx : NestCtx}
    {env : Env} (hred : RedSoundS M φ env) {J : PosJ} {ts : List PosTree}
    (h : PosD (pureOps .verified) env ctx J ts) :
    ∀ {prog : List NestHole} {dep kb : Nat} {e : Expr} {k : NestFieldKind} {nf : Expr},
      J = .field prog dep kb e k nf → ∀ b, k = .nested b →
      ctx.hiAt prog.length ≤ dep → Frame dep e → ∀ {P : (Nat → V) → Prop}, FrameDomS M φ P e →
      nf.looseBVarsBounded 0 = true ∧ Expr.WScoped dep nf ∧
        NestReadS M φ env ctx prog dep P ts nf e := by
  induction h with
  | const hw hocc =>
    intro prog dep kb e k nf hJ b hk
    injection hJ with h1 h2 h3 h4 h5 h6
    subst h5
    exact nomatch hk
  | @pi prog₀ dep₀ kb₀ e₀ a b₀ k₀ nb ts hw hocc ha hb ih =>
    intro prog dep kb e k nf hJ b hk hhi hfr P hP
    injection hJ with h1 h2 h3 h4 h5 h6
    subst h1 h2 h3 h4 h5 h6
    obtain ⟨hfw, -, hPw, heq⟩ := whnf_stepS hred hw hfr hP
    obtain ⟨hPb, -⟩ := FrameDomS.open hfw hPw
    obtain ⟨hfa, hwb, hbb, hLb, -, -⟩ := RulesS.Frame.binder (Or.inr rfl) hfw
    obtain ⟨hnbB, hnbW, bs, w, n, us, nPc, nI, L, cty, grp, anc, kids, rfl, hfn, hnm, hC, hlen,
      hnI, hidx, hds, hgrp, hnode, hFs, hFw, hok, hbs, hval⟩ :=
      ih rfl b hk (by omega) (RulesS.Frame.open hfa hwb hbb hLb) hPb
    refine ⟨?_, ?_, a :: bs, w, n, us, nPc, nI, L, cty, grp, anc, kids, rfl, hfn, hnm, hC, hlen,
      hnI, hidx, hds, hgrp, hnode, FramesAt.cons hfa hFs,
      by simpa [Nat.add_assoc, Nat.add_comm 1] using hFw,
      ⟨hnbB, hnbW.fvarsBelow, hok⟩, ?_, fun σ hσ => ⟨?_, ?_⟩⟩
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
      rfl
    · intro as hfit
      cases as with
      | nil => exact hfit.elim
      | cons x as =>
        obtain ⟨hx, hfit⟩ := hfit
        rw [setFs_cons]
        exact (hval (setF σ dep₀ x) ⟨σ, x, rfl, hσ, hx⟩).2 as hfit
  | hole hw hocc hfn hlo hhi hlen hfree =>
    intro prog dep kb e k nf hJ b hk
    injection hJ with h1 h2 h3 h4 h5 h6
    subst h5
    split at hk <;> exact nomatch hk
  | frameHole hw hocc hfn hlo hhi hk hfree har =>
    intro prog dep kb e k nf hJ b hk'
    injection hJ with h1 h2 h3 h4 h5 h6
    subst h5
    exact nomatch hk'
  | @contNew prog₀ dep₀ kb₀ e₀ w n us L nPc nI cty grp ts hw hocc hfn hnm hq hlen hquot hidx hds
      hdsw hnI hhead hsc hfrD ihf =>
    intro prog dep kb e k nf hJ b hk hhi hfr P hP
    injection hJ with h1 h2 h3 h4 h5 h6
    subst h1 h2 h3 h4 h6
    obtain ⟨hfw, -, hPw, heq⟩ := whnf_stepS hred hw hfr hP
    have hgrp : n ∈ grp.map (·.1) := by
      have : (n, cty) ∈ grp := List.mem_of_getElem? (by rw [← List.head?_eq_getElem?]; exact hhead)
      exact List.mem_map_of_mem (f := (·.1)) this
    refine ⟨hfw.2.1, hfw.1, [], w, n, us, nPc, nI, L, cty, grp, prog₀, ts, rfl, hfn, hnm, hq,
      hlen, hnI, hidx, fun x hx => ⟨(hds x hx).1, hdsw x hx⟩, hgrp, List.mem_singleton_self _,
      ?_, ?_, trivial, fun x hx => (nomatch hx), fun σ hσ => ⟨?_, fun as hfit => ?_⟩⟩
    · intro m hm; exact absurd hm (Nat.not_lt_zero _)
    · simpa using hfw
    · rw [heq σ hσ]
      simp only [evalF, openTele, piTele_nil, setFs_nil]
    · cases as with
      | nil => simpa using hPw σ hσ
      | cons _ _ => exact hfit.elim
  | @contHit prog₀ dep₀ kb₀ e₀ w n us L nPc nI cty grp ts hw hocc hfn hnm hq hlen hquot hidx hds
      hdsw hnI hmem hfrD ihf =>
    intro prog dep kb e k nf hJ b hk hhi hfr P hP
    injection hJ with h1 h2 h3 h4 h5 h6
    subst h1 h2 h3 h4 h6
    obtain ⟨hfw, -, hPw, heq⟩ := whnf_stepS hred hw hfr hP
    refine ⟨hfw.2.1, hfw.1, [], w, n, us, nPc, nI, L, cty, grp, [], ts, rfl, hfn, hnm, hq,
      hlen, hnI, hidx, fun x hx => ⟨(hds x hx).1, Expr.WScoped.mono
        (by simp only [NestCtx.hiAt]; omega) (hdsw x hx)⟩, hmem, List.mem_singleton_self _,
      ?_, ?_, trivial, fun x hx => (nomatch hx), fun σ hσ => ⟨?_, fun as hfit => ?_⟩⟩
    · intro m hm; exact absurd hm (Nat.not_lt_zero _)
    · simpa using hfw
    · rw [heq σ hσ]
      simp only [evalF, openTele, piTele_nil, setFs_nil]
    · cases as with
      | nil => simpa using hPw σ hσ
      | cons _ _ => exact hfit.elim
  | frame => intro _ _ _ _ _ _ hJ; exact nomatch hJ
  | ctorsNil => intro _ _ _ _ _ _ hJ; exact nomatch hJ
  | ctorsCons => intro _ _ _ _ _ _ hJ; exact nomatch hJ
  | teleNil => intro _ _ _ _ _ _ hJ; exact nomatch hJ
  | teleCons => intro _ _ _ _ _ _ hJ; exact nomatch hJ
  | seed => intro _ _ _ _ _ _ hJ; exact nomatch hJ

/-- **A container field's walk, read at its frames** (`NestReadS`), its node among the field
derivation's trees. -/
theorem posD_nestReadS {M : Name → List Nat → V} {φ : Name → Nat} {ctx : NestCtx} {env : Env}
    (hred : RedSoundS M φ env) {prog : List NestHole} {dep kb : Nat} {e : Expr}
    {k : NestFieldKind} {nf : Expr} {ts : List PosTree}
    (h : PosD (pureOps .verified) env ctx (.field prog dep kb e k nf) ts) (b : Bool)
    (hk : k = .nested b) (hhi : ctx.hiAt prog.length ≤ dep) (hfr : Frame dep e)
    {P : (Nat → V) → Prop} (hP : FrameDomS M φ P e) :
    NestReadS M φ env ctx prog dep P ts nf e :=
  (posD_nestReadS_aux hred h rfl b hk hhi hfr hP).2.2

/-! ## 2. Along a telescope -/

/-- **The walked container fields' readings, field by field** (`RecTeleS`'s twin), every node
among the trees `T`. -/
@[expose] def NestTeleS (M : Name → List Nat → V) (φ : Name → Nat) (env : Env) (ctx : NestCtx)
    (prog : List NestHole) (T : List PosTree) :
    List NestFieldKind → List Expr → Nat → ((Nat → V) → Prop) → Expr → Prop
  | [], [], _, _, _ => True
  | k :: ks, nd :: nds, d, P, .forallE A B =>
    (∀ b, k = .nested b → NestReadS M φ env ctx prog d P T nd A) ∧
      NestTeleS M φ env ctx prog T ks nds (d + 1) (underDom P d (evalF M φ A))
        (B.instantiate1 (.fvar d A))
  | _, _, _, _, _ => False

theorem NestTeleS.mono {M : Name → List Nat → V} {φ : Name → Nat} {env : Env} {ctx : NestCtx}
    {prog : List NestHole} {T T' : List PosTree} (hT : ∀ t ∈ T, t ∈ T') :
    ∀ {ks : List NestFieldKind} {nds : List Expr} {d : Nat} {P : (Nat → V) → Prop} {e : Expr},
      NestTeleS M φ env ctx prog T ks nds d P e → NestTeleS M φ env ctx prog T' ks nds d P e
  | [], [], _, _, _, h => h
  | _ :: _, _ :: _, _, _, .forallE _ _, ⟨h1, h2⟩ =>
    ⟨fun b hb => (h1 b hb).mono hT, NestTeleS.mono hT h2⟩
  | [], _ :: _, _, _, _, h | _ :: _, [], _, _, _, h => h.elim
  | _ :: _, _ :: _, _, _, .bvar _, h | _ :: _, _ :: _, _, _, .fvar _ _, h
  | _ :: _, _ :: _, _, _, .sort _, h | _ :: _, _ :: _, _, _, .const _ _, h
  | _ :: _, _ :: _, _, _, .app _ _, h | _ :: _, _ :: _, _, _, .lam _ _, h
  | _ :: _, _ :: _, _, _, .letE _ _ _, h | _ :: _, _ :: _, _, _, .lit _, h
  | _ :: _, _ :: _, _, _, .proj _ _ _, h => h.elim

private theorem tele_nestTeleS_aux {M : Name → List Nat → V} {φ : Name → Nat} {ctx : NestCtx}
    {env : Env} (hred : RedSoundS M φ env) {J : PosJ} {ts : List PosTree}
    (h : PosD (pureOps .verified) env ctx J ts) :
    ∀ {prog : List NestHole} {base nF j : Nat} {cur : Expr} {ks : List NestFieldKind}
      {nds : List Expr} {res : Expr},
      J = .tele prog base nF j cur ks nds res → ctx.hiAt prog.length ≤ base + j →
      Frame (base + j) cur → ∀ {P : (Nat → V) → Prop}, FrameDomS M φ P cur →
        NestTeleS M φ env ctx prog ts ks nds (base + j) P cur := by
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
    obtain ⟨hPb, hPa⟩ := FrameDomS.open hfr hP
    obtain ⟨hfa, hwb, hbb, hLb, -, -⟩ := RulesS.Frame.binder (Or.inr rfl) hfr
    have hfr' := RulesS.Frame.open hfa hwb hbb hLb
    rw [show base₀ + j₀ + 1 = base₀ + (j₀ + 1) by omega] at hfr'
    have hT := ihb rfl (by omega) hfr' hPb
    rw [show base₀ + (j₀ + 1) = base₀ + j₀ + 1 by omega] at hT
    exact ⟨fun b' hk => (posD_nestReadS hred ha b' hk hhi hfa hPa).mono
        fun t ht => List.mem_append_left _ ht,
      hT.mono fun t ht => List.mem_append_right _ ht⟩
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

/-- **A telescope walk's container fields, read at their frames** (`NestTeleS`). -/
theorem tele_nestTeleS {M : Name → List Nat → V} {φ : Name → Nat} {ctx : NestCtx} {env : Env}
    (hred : RedSoundS M φ env) {prog : List NestHole} {base nF j : Nat} {cur : Expr}
    {ks : List NestFieldKind} {nds : List Expr} {res : Expr} {ts : List PosTree}
    (h : PosD (pureOps .verified) env ctx (.tele prog base nF j cur ks nds res) ts)
    (hhi : ctx.hiAt prog.length ≤ base + j) (hfr : Frame (base + j) cur) {P : (Nat → V) → Prop}
    (hP : FrameDomS M φ P cur) :
    NestTeleS M φ env ctx prog ts ks nds (base + j) P cur :=
  tele_nestTeleS_aux hred h rfl hhi hfr hP

/-- **A container field of a walked telescope, read at a fit of the earlier domains**. -/
theorem nestTele_at {M : Name → List Nat → V} {φ : Name → Nat} {env : Env} {ctx : NestCtx}
    {prog : List NestHole} {T : List PosTree} :
    ∀ (pre : List V) {ks : List NestFieldKind} {nds : List Expr} {d : Nat}
      {P : (Nat → V) → Prop} {e : Expr} {σ : Nat → V},
      NestTeleS M φ env ctx prog T ks nds d P e → P σ → OpenFits M φ e d σ pre →
      ∀ (b : Bool) (hi' : pre.length < nds.length), ks[pre.length]? = some (.nested b) →
        NestReadS M φ env ctx prog (d + pre.length) (fun τ => τ = setFs σ d pre) T
          (nds[pre.length]'hi') (openDomE e d pre.length)
  | [], ks, nds, d, P, e, σ, hT, hP, _, b, hi', hk => by
    match ks, nds, e, hT with
    | k :: ks', nd :: nds', .forallE A B, ⟨hr, _⟩ =>
      have hk' : k = .nested b := by simpa using hk
      obtain ⟨bs, w, n, us, nPc, nI, L, cty, grp, anc, kids, h1, h2, h3, h4, h5, h6, h7, h8, h9,
        h10, h11, h12, h13, h14, hv⟩ := hr b hk'
      exact ⟨bs, w, n, us, nPc, nI, L, cty, grp, anc, kids, h1, h2, h3, h4, h5, h6, h7, h8, h9,
        h10, h11, h12, h13, h14, fun τ hτ => (by rw [hτ]; exact hv _ hP)⟩
  | a :: pre, ks, nds, d, P, e, σ, hT, hP, hF, b, hi', hk => by
    match ks, nds, e, hT, hF with
    | k :: ks', nd :: nds', .forallE A B, ⟨_, hT'⟩, hF =>
      have h := nestTele_at pre hT' ⟨σ, a, rfl, hP, hF.1⟩ hF.2 b (by simpa using hi')
        (by simpa using hk)
      simp only [List.length_cons, openDomE, List.getElem_cons_succ]
      rw [show d + (pre.length + 1) = d + 1 + pre.length by omega, setFs_cons]
      exact h

/-- `nestTele_at` at a field index `i` named apart. -/
theorem nestTele_at' {M : Name → List Nat → V} {φ : Name → Nat} {env : Env} {ctx : NestCtx}
    {prog : List NestHole} {T : List PosTree} {pre : List V} {ks : List NestFieldKind}
    {nds : List Expr} {d : Nat} {P : (Nat → V) → Prop} {e : Expr} {σ : Nat → V}
    (hT : NestTeleS M φ env ctx prog T ks nds d P e) (hP : P σ) (hF : OpenFits M φ e d σ pre)
    {i : Nat} (hl : pre.length = i) (b : Bool) (hi' : i < nds.length)
    (hk : ks[i]? = some (.nested b)) :
    NestReadS M φ env ctx prog (d + i) (fun τ => τ = setFs σ d pre) T (nds[i]'hi')
      (openDomE e d i) := by
  subst hl
  exact nestTele_at pre hT hP hF b hi' hk

/-- **A container field of a walked telescope, its reading at one frame set**: field `i`'s
reading holds at a set of frames holding every frame of `P` extended by a fit of the earlier
domains (the syntax once, the semantics at every such frame). -/
theorem nestTele_get {M : Name → List Nat → V} {φ : Name → Nat} {env : Env} {ctx : NestCtx}
    {prog : List NestHole} {T : List PosTree} :
    ∀ (i : Nat) {ks : List NestFieldKind} {nds : List Expr} {d : Nat}
      {P : (Nat → V) → Prop} {e : Expr},
      NestTeleS M φ env ctx prog T ks nds d P e →
      ∀ (b : Bool) (hi' : i < nds.length), ks[i]? = some (.nested b) →
        ∃ Pi : (Nat → V) → Prop,
          NestReadS M φ env ctx prog (d + i) Pi T (nds[i]'hi') (openDomE e d i) ∧
          ∀ σ pre, P σ → OpenFits M φ e d σ pre → pre.length = i → Pi (setFs σ d pre)
  | 0, ks, nds, d, P, e, hT, b, hi', hk => by
    match ks, nds, e, hT with
    | k :: ks', nd :: nds', .forallE A B, ⟨hr, _⟩ =>
      have hk' : k = .nested b := by simpa using hk
      refine ⟨P, hr b hk', fun σ pre hσ _ hl => ?_⟩
      rw [List.length_eq_zero_iff.mp hl]
      simpa using hσ
  | i + 1, ks, nds, d, P, e, hT, b, hi', hk => by
    match ks, nds, e, hT with
    | k :: ks', nd :: nds', .forallE A B, ⟨_, hT'⟩ =>
      obtain ⟨Pi, hR, hP⟩ := nestTele_get i hT' b (by simpa using hi') (by simpa using hk)
      refine ⟨Pi, ?_, fun σ pre hσ hF hl => ?_⟩
      · simp only [openDomE, List.getElem_cons_succ]
        rw [show d + (i + 1) = d + 1 + i by omega]
        exact hR
      · match pre, hF with
        | a :: pre', hF =>
          rw [setFs_cons]
          exact hP (setF σ d a) pre' ⟨σ, a, rfl, hσ, hF.1⟩ hF.2 (by simpa using hl)

/-! ## 3. At the root crest -/

/-- **A container field of a member constructor, read at the root crest** (`RootReadsS` and the
root walk's telescope derivation): the walked field's syntax and the container's node among the
walk's trees, and at every hole tuple and fitting fields the datum's `i`-th field set is
`piTele` of the walked field's opened domains of the walked leaf's value, the leaf placed and a
graded type along every fit. -/
theorem rootFieldNest_read {M₁ : Name → List Nat → V} {p : ConLeche.BlockShape} {env₁ : Env}
    {d : BlockDataS V} {ψ : Name → Nat} {ps : List V} {c j : Nat}
    (h : RootReadsS M₁ p env₁ d ψ ps c j) (hred : RedSoundS M₁ ψ env₁)
    (hd : d.nP + d.k = (rootCtx p env₁).hiAt 0)
    {ks : List NestFieldKind} {nds : List Expr} {cur : Expr} {ts : List PosTree}
    (htele : PosD (pureOps .verified) env₁ (rootCtx p env₁)
      (.tele [] ((rootCtx p env₁).hiAt 0) (d.nF c j) 0 (rootCrest p env₁ c j) ks nds cur) ts)
    (hfr : Frame ((rootCtx p env₁).hiAt 0) (rootCrest p env₁ c j))
    (hst : ((rootCrest p env₁ c j).stripPis (d.nF c j)).isSome = true) {i : Nat} {b : Bool}
    (hi : i < d.nF c j) (hin : i < nds.length) (hk : ks[i]? = some (.nested b)) :
    ∃ (bs : List Expr) (w : Expr) (n : Name) (us : List Level) (nPc nI : Nat)
      (L : List (ConstantVal × Nat)) (cty : Expr) (grp : List (Name × Expr))
      (anc : List NestHole) (kids : List PosTree),
      nds[i] = closeTelescope bs (d.nP + d.k + i) w ∧ w.getAppFn = .const n us ∧
      (rootCtx p env₁).names.contains n = false ∧
      ConLeche.nestContainer (rootCtx p env₁) n = some (nPc, L) ∧
      w.getAppArgs.length = nPc + nI ∧
      ConLeche.nestInstType (m := CheckM) (rootCtx p env₁) (pureOps .verified) env₁
        ((rootCtx p env₁).hiAt 0) ⟨n, us, w.getAppArgs.take nPc⟩ = .ok (nI, cty) ∧
      (∀ x ∈ w.getAppArgs.drop nPc,
        x.nestOcc (rootCtx p env₁).names (rootCtx p env₁).nP ((rootCtx p env₁).hiAt 0) = false) ∧
      (∀ x ∈ w.getAppArgs.take nPc, x.bvarB = 0 ∧ Expr.WScoped ((rootCtx p env₁).hiAt 0) x) ∧
      n ∈ grp.map (·.1) ∧ PosTree.node [] anc ⟨n, us, w.getAppArgs.take nPc⟩ grp kids ∈ ts ∧
      FramesAt (d.nP + d.k + i) bs ∧ Frame (d.nP + d.k + i + bs.length) w ∧
      CloseOk closeTelescope (d.nP + d.k + i) bs w ∧
      (∀ x ∈ bs,
        x.nestOcc (rootCtx p env₁).names (rootCtx p env₁).nP ((rootCtx p env₁).hiAt 0) = false) ∧
      ∀ (X : Nat → V), InTupleSpace (d.w ψ) d.k (d.toLfp.idx ψ ps) X → ∀ (fs : List V),
        FitsS (d.fields ψ c j ps (d.toLfp.holes ψ ps X)) fs →
      teleNth (d.fields ψ c j ps (d.toLfp.holes ψ ps X)) i (fs.take i) =
        piTele (openTele M₁ ψ ρ₀ (blockFrame d.nP d.k ps (d.toLfp.holes ψ ps X) (fs.take i))
          (d.nP + d.k + i) bs) (fun as =>
          eval M₁ ψ (setFs (blockFrame d.nP d.k ps (d.toLfp.holes ψ ps X) (fs.take i))
            (d.nP + d.k + i) as) ρ₀ w) ∧
      ∀ as, FitsS (openTele M₁ ψ ρ₀
          (blockFrame d.nP d.k ps (d.toLfp.holes ψ ps X) (fs.take i)) (d.nP + d.k + i) bs) as →
        FvarsOk M₁ ψ (setFs (blockFrame d.nP d.k ps (d.toLfp.holes ψ ps X) (fs.take i))
            (d.nP + d.k + i) as) w ∧
          WellDenotedTy M₁ ψ (setFs (blockFrame d.nP d.k ps (d.toLfp.holes ψ ps X) (fs.take i))
            (d.nP + d.k + i) as) ρ₀ w := by
  have hT := tele_nestTeleS hred htele (by simp) (by simpa using hfr) h.dom
  rw [Nat.add_zero, ← hd] at hT
  obtain ⟨Pi, ⟨bs, w, n, us, nPc, nI, L, cty, grp, anc, kids, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    h10, h11, h12, h13, h14, hv⟩, hPi⟩ := nestTele_get i hT b hin hk
  refine ⟨bs, w, n, us, nPc, nI, L, cty, grp, anc, kids, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    h11, h12, h13, h14, fun X hX fs hfs => ?_⟩
  have hσ0 : holeFramesS d ψ ps (blockFrame d.nP d.k ps (d.toLfp.holes ψ ps X) []) := ⟨X, hX, rfl⟩
  have hF := OpenFits.take i (rootReads_openFits h hX hst hfs)
  have hl : (fs.take i).length = i := by
    rw [List.length_take, hfs.length_eq]; omega
  obtain ⟨hval, hwd⟩ := hv _ (hPi _ _ hσ0 hF hl)
  rw [← blockFrame_eq_setFs] at hval hwd
  refine ⟨?_, hwd⟩
  rw [rootReads_teleNth h hX hfs hi]
  exact hval

end ConLeche.Model
