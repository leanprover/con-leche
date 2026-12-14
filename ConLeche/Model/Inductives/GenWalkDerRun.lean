module

public import ConLeche.Model.Inductives.GenWalkDerSyn
import ConLeche.Model.Inductives.GenRulesRun
import ConLeche.Model.Inductives.GenParamsLive
import ConLeche.Model.Inductives.GenRecPreRun
import ConLeche.Model.Inductives.BlockRecs
import ConLeche.Model.Inductives.GenNodeList
import ConLeche.Model.Inductives.NodeMonoTyRun
import ConLeche.Model.Inductives.GenWalkDerRes
import ConLeche.Model.Inductives.GenWalkDerOwn
import ConLeche.Verify.EnvBound
import ConLeche.Semantics.Inductives.BlockConsFind
import ConLeche.Verify.Inductives.GenRecScoped
import ConLeche.Verify.Inductives.NestNfScope
import ConLeche.Model.Inductives.BlockFormers
import ConLeche.Model.Inductives.BlockOff
import ConLeche.Model.Inductives.ContCover
import ConLeche.Model.Inductives.NodePlacedRun
import ConLeche.Model.Inductives.GenOutLive
import ConLeche.Model.Inductives.BlockInstall
import ConLeche.Model.Inductives.GenWalkSynRun
import ConLeche.Model.Inductives.BlockAccSyn
import ConLeche.Model.Inductives.NodeMonoRun
import ConLeche.Model.Inductives.GenCallCrestRun
import ConLeche.Model.Inductives.GenIndRun
import ConLeche.Model.Inductives.GenNodeGrpHolesRun
import ConLeche.Model.Inductives.GenNodeListOpenRun
public import ConLeche.Model.Inductives.BlockStep
public import ConLeche.Model.Inductives.GenNodeLandDer
public import ConLeche.Model.Inductives.GenWalkDomOutRun
import ConLeche.Model.Inductives.GenOpenRun

public section

/-!
# The derived nodes' walked fields at the run (task NOTERM, Gen bulk X9)

`genWalkDerS_of` — `GenWalkDer` (`GenNodeLandDer.lean`), the derived-node arm's walk reading:
at a node `b > 0` matching an outside class `c`, a generated `ih` of a decoding of `c` at the
true carrier lands. The model-free reading of the call (`GenWalkDerSyn`, `GenWalkDerSyn.lean`)
gives the field's shape; its value is read at every admissible valuation `σ` of the node's frame
stack and hole tuple `Y` (`derRead`: `FrameAt.crestOpen` at the frame's frame and the telescope
readings `RecRead`/`ProgRead`/`NestRead`), the generator's pieces being the walked ones moved
(`walkPieces_readL`; the two decompositions of the walked normal form agree up to annotations,
`closeTelescope_erasedEq_inv`, and exactly below the binders, `closeTelescope_eraseAbove_inv`):

* **a member hole** — the callee is the member's class (`genCi_member_idx`), owned by node `0`:
  the index fit at the true frame from the leaf's grading at the true valuation (the hole's
  true value its hole value at the carrier, `htrue`);
* **an enclosing frame's hole** — owned along the parent pointers (`holeOwner_chain`): the
  hole reads back as the owner's group member at the owner's key (`derStk_grpImg`), so the callee
  is an outside class (the formers' model records no member, `hnm₁`) matching the owner, at the
  owner's parameter count (the X8 caveat, from the owner's recorded block: `ContBlockOk.nP`);
  the fit and the true value at the owner's true frame by the kid seeing the hole as the owner's
  group hole (`nlValS_kidGrp`);
* **one of the node's own group holes** — the callee matches the node itself; the applied field
  lies in `Y` at the group member's component, the fit at the key read at `σ` by the leaf's
  grading;
* **a kid** — the container instance's node, a kid `b'` of `b` (the parent pointers); at the
  kid's valuation (`kidVal`, the frame's frame below the node's constructors' stack) the
  instance is graded, so its key is placed and fits the kid's block and the applied field lies in
  the kid's carrier (`contLeaf`), at the true index sets (N2, `FrameAt.n2_idx`).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory SetTheory
open ConLeche.SetTheory (InTupleSpace TupleLe)
open ConLeche.SetTheory.Tower (TeleS FitsS teleNth ptAt mkTower ptAt_mkTower_mem)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal NestFieldKind NestCtx NestHole PosD
  PosTree PosNodeOk pureOps ρ₀ σ₀ BlockShape TargetMajor ClassGen ClassCtor ClassRead GenRecRun
  NestState mkFEnv closeTelescope openPisAtFvars ErasedEqs)

universe w

/-! ## Syntax: a closed telescope's decomposition, up to annotations -/

/-- **A closed telescope over a non-binder leaf decomposes uniquely up to annotations.** -/
theorem closeTelescope_erasedEq_inv :
    ∀ (bs bs' : List Expr) (d : Nat) (w w' : Expr),
      (∀ x ∈ bs, x.looseBVarsBounded 0 = true) → w.looseBVarsBounded 0 = true →
      (∀ x ∈ bs', x.looseBVarsBounded 0 = true) → w'.looseBVarsBounded 0 = true →
      (∀ a b, w ≠ .forallE a b) → (∀ a b, w' ≠ .forallE a b) →
      Expr.ErasedEq (closeTelescope bs d w) (closeTelescope bs' d w') →
      ErasedEqs bs bs' ∧ Expr.ErasedEq w w'
  | [], [], _, _, _, _, _, _, _, _, _, h => ⟨trivial, h⟩
  | [], _ :: _, _, w, _, _, _, _, _, hw, _, h => by
    exfalso
    simp only [closeTelescope] at h
    cases w <;> simp [Expr.ErasedEq] at h
    exact hw _ _ rfl
  | _ :: _, [], _, _, w', _, _, _, _, _, hw', h => by
    exfalso
    simp only [closeTelescope] at h
    cases w' <;> simp [Expr.ErasedEq] at h
    exact hw' _ _ rfl
  | a :: bs, a' :: bs', d, w, w', hb, hw, hb', hw', hnw, hnw', h => by
    simp only [closeTelescope, Expr.ErasedEq] at h
    obtain ⟨ha, hX⟩ := h
    have hC := ConLeche.closeTelescope_bounded bs (d + 1) w
      (fun x hx => hb x (List.mem_cons_of_mem _ hx)) hw
    have hC' := ConLeche.closeTelescope_bounded bs' (d + 1) w'
      (fun x hx => hb' x (List.mem_cons_of_mem _ hx)) hw'
    have hi := Expr.ErasedEq.instantiate1 (v := .fvar d a) (v' := .fvar d a) (k := 0) hX
      (Expr.ErasedEq.rfl _)
    have h1 := erasedEq_abstract1_instantiate1 (d := d) (ty := a) _ 0 hC
    have h2 := erasedEq_abstract1_instantiate1 (d := d) (ty := a) _ 0 hC'
    have hCC := (h1.symm.trans hi).trans h2
    obtain ⟨h3, h4⟩ := closeTelescope_erasedEq_inv bs bs' (d + 1) w w'
      (fun x hx => hb x (List.mem_cons_of_mem _ hx)) hw
      (fun x hx => hb' x (List.mem_cons_of_mem _ hx)) hw' hnw hnw' hCC
    exact ⟨⟨ha, h3⟩, h4⟩

/-- A leaf headed by a variable or a constant is no binder. -/
theorem ne_forallE_of_getAppFn {w f : Expr} (h : w.getAppFn = f)
    (hf : ∀ a b, f ≠ .forallE a b) : ∀ a b, w ≠ .forallE a b := by
  intro a b hw
  subst hw
  exact hf a b (by rw [← h]; rfl)

theorem erasedEqs_map₂ {f : Expr → Expr} (hf : ∀ {x y}, Expr.ErasedEq x y → Expr.ErasedEq (f x) (f y)) :
    ∀ {as bs : List Expr}, ErasedEqs as bs → ErasedEqs (as.map f) (bs.map f)
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h1, h2⟩ => ⟨hf h1, erasedEqs_map₂ hf h2⟩

theorem erasedEqs_len : ∀ {as bs : List Expr}, ErasedEqs as bs → as.length = bs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, h⟩ => by simp [erasedEqs_len h]

/-! ### Exactly, below the binders -/

/-- The variables at or above `d` with their annotations forgotten (the others untouched). -/
@[expose] def eraseAbove (d : Nat) : Expr → Expr
  | .fvar i ty => if d ≤ i then .fvar i (.sort .zero) else .fvar i ty
  | .app f a => .app (eraseAbove d f) (eraseAbove d a)
  | .lam t b => .lam (eraseAbove d t) (eraseAbove d b)
  | .forallE t b => .forallE (eraseAbove d t) (eraseAbove d b)
  | .letE t v b => .letE (eraseAbove d t) (eraseAbove d v) (eraseAbove d b)
  | .proj s i e => .proj s i (eraseAbove d e)
  | e => e

theorem eraseAbove_abstract1 (d j : Nat) :
    ∀ (X : Expr) (k : Nat), eraseAbove d (X.abstract1 j k) = (eraseAbove d X).abstract1 j k := by
  intro X
  induction X with
  | fvar i ty _ =>
    intro k
    by_cases hij : i = j
    · subst hij; by_cases h : d ≤ i <;> simp [Expr.abstract1, eraseAbove, h]
    · by_cases h : d ≤ i <;> simp [Expr.abstract1, eraseAbove, h, hij]
  | app f a ihf iha => intro k; simp only [Expr.abstract1, eraseAbove, ihf, iha]
  | lam t b iht ihb => intro k; simp only [Expr.abstract1, eraseAbove, iht, ihb]
  | forallE t b iht ihb => intro k; simp only [Expr.abstract1, eraseAbove, iht, ihb]
  | letE t v b iht ihv ihb => intro k; simp only [Expr.abstract1, eraseAbove, iht, ihv, ihb]
  | proj s i e ih => intro k; simp only [Expr.abstract1, eraseAbove, ih]
  | bvar => intro k; rfl
  | sort => intro k; rfl
  | const => intro k; rfl
  | lit => intro k; rfl

theorem eraseAbove_closeTelescope (d₀ : Nat) :
    ∀ (bs : List Expr) (d : Nat) (w : Expr),
      eraseAbove d₀ (closeTelescope bs d w) = closeTelescope (bs.map (eraseAbove d₀)) d
        (eraseAbove d₀ w)
  | [], _, _ => rfl
  | a :: bs, d, w => by
    simp only [closeTelescope, eraseAbove, List.map_cons, eraseAbove_abstract1,
      eraseAbove_closeTelescope d₀ bs (d + 1) w]

theorem eraseAbove_consistent {d₀ j : Nat} (hj : d₀ ≤ j) :
    ∀ X : Expr, Expr.fvarConsistent j (.sort .zero) (eraseAbove d₀ X) := by
  intro X
  induction X with
  | fvar i ty _ =>
    by_cases h : d₀ ≤ i
    · simp [eraseAbove, h, Expr.fvarConsistent]
    · simp only [eraseAbove, h, ite_false, Expr.fvarConsistent]; omega
  | app f a ihf iha => exact ⟨ihf, iha⟩
  | lam t b iht ihb => exact ⟨iht, ihb⟩
  | forallE t b iht ihb => exact ⟨iht, ihb⟩
  | letE t v b iht ihv ihb => exact ⟨iht, ihv, ihb⟩
  | proj s i e ih => exact ih
  | bvar => trivial
  | sort => trivial
  | const => trivial
  | lit => trivial

theorem eraseAbove_bounded (d₀ : Nat) :
    ∀ (X : Expr) (k : Nat), (eraseAbove d₀ X).looseBVarsBounded k = X.looseBVarsBounded k := by
  intro X
  induction X with
  | fvar i ty _ => intro k; by_cases h : d₀ ≤ i <;> simp [eraseAbove, h, Expr.looseBVarsBounded]
  | app f a ihf iha => intro k; simp only [eraseAbove, Expr.looseBVarsBounded, ihf, iha]
  | lam t b iht ihb => intro k; simp only [eraseAbove, Expr.looseBVarsBounded, iht, ihb]
  | forallE t b iht ihb => intro k; simp only [eraseAbove, Expr.looseBVarsBounded, iht, ihb]
  | letE t v b iht ihv ihb =>
    intro k; simp only [eraseAbove, Expr.looseBVarsBounded, iht, ihv, ihb]
  | proj s i e ih => intro k; simp only [eraseAbove, Expr.looseBVarsBounded, ih]
  | bvar => intro k; rfl
  | sort => intro k; rfl
  | const => intro k; rfl
  | lit => intro k; rfl

theorem eraseAbove_of_fvarsBelow {d₀ : Nat} :
    ∀ {X : Expr}, X.fvarsBelow d₀ → eraseAbove d₀ X = X := by
  intro X
  induction X with
  | fvar i ty _ => intro h; simp only [Expr.fvarsBelow] at h; simp [eraseAbove]; omega
  | app f a ihf iha => intro h; simp only [eraseAbove, ihf h.1, iha h.2]
  | lam t b iht ihb => intro h; simp only [eraseAbove, iht h.1, ihb h.2]
  | forallE t b iht ihb => intro h; simp only [eraseAbove, iht h.1, ihb h.2]
  | letE t v b iht ihv ihb => intro h; simp only [eraseAbove, iht h.1, ihv h.2.1, ihb h.2.2]
  | proj s i e ih => intro h; simp only [eraseAbove, ih h]
  | bvar => intro _; rfl
  | sort => intro _; rfl
  | const => intro _; rfl
  | lit => intro _; rfl

theorem eraseAbove_getAppArgs (d₀ : Nat) :
    ∀ (w : Expr), (eraseAbove d₀ w).getAppArgs = w.getAppArgs.map (eraseAbove d₀)
  | .app f a => by
    simp only [eraseAbove, Expr.getAppArgs, eraseAbove_getAppArgs d₀ f, List.map_append,
      List.map_cons, List.map_nil]
  | .fvar i ty => by by_cases h : d₀ ≤ i <;> simp [eraseAbove, h, Expr.getAppArgs]
  | .bvar _ | .sort _ | .const _ _ | .lam _ _ | .forallE _ _ | .letE _ _ _ | .lit _
  | .proj _ _ _ => rfl

theorem eraseAbove_forallE_inv {d₀ : Nat} {w a b : Expr} (h : eraseAbove d₀ w = .forallE a b) :
    ∃ a' b', w = .forallE a' b' := by
  cases w with
  | forallE a' b' => exact ⟨a', b', rfl⟩
  | fvar i ty => by_cases hi : d₀ ≤ i <;> simp [eraseAbove, hi] at h
  | _ => simp [eraseAbove] at h

/-- **A closed telescope over a non-binder leaf decomposes uniquely, exactly below its
binders** (the annotations of the variables at or above `d₀` forgotten). -/
theorem closeTelescope_eraseAbove_inv {d₀ : Nat} :
    ∀ (bs bs' : List Expr) (d : Nat) (w w' : Expr), d₀ ≤ d →
      (∀ x ∈ bs, x.looseBVarsBounded 0 = true) → w.looseBVarsBounded 0 = true →
      (∀ x ∈ bs', x.looseBVarsBounded 0 = true) → w'.looseBVarsBounded 0 = true →
      (∀ a b, w ≠ .forallE a b) → (∀ a b, w' ≠ .forallE a b) →
      closeTelescope (bs.map (eraseAbove d₀)) d (eraseAbove d₀ w) =
        closeTelescope (bs'.map (eraseAbove d₀)) d (eraseAbove d₀ w') →
      eraseAbove d₀ w = eraseAbove d₀ w'
  | [], [], _, _, _, _, _, _, _, _, _, _, h => h
  | [], _ :: _, _, w, _, _, _, _, _, _, hw, _, h => by
    exfalso
    simp only [closeTelescope, List.map_nil, List.map_cons] at h
    obtain ⟨a', b', rfl⟩ := eraseAbove_forallE_inv h
    exact hw _ _ rfl
  | _ :: _, [], _, _, w', _, _, _, _, _, _, hw', h => by
    exfalso
    simp only [closeTelescope, List.map_nil, List.map_cons] at h
    obtain ⟨a', b', rfl⟩ := eraseAbove_forallE_inv h.symm
    exact hw' _ _ rfl
  | a :: bs, a' :: bs', d, w, w', hd, hb, hw, hb', hw', hnw, hnw', h => by
    simp only [closeTelescope, List.map_cons, Expr.forallE.injEq] at h
    obtain ⟨-, hX⟩ := h
    have hC : ∀ (bs : List Expr) (w : Expr), (∀ x ∈ bs, x.looseBVarsBounded 0 = true) →
        w.looseBVarsBounded 0 = true →
        Expr.instantiate1 (Expr.abstract1
          (closeTelescope (bs.map (eraseAbove d₀)) (d + 1) (eraseAbove d₀ w)) d 0)
          (.fvar d (.sort .zero)) 0 =
          closeTelescope (bs.map (eraseAbove d₀)) (d + 1) (eraseAbove d₀ w) := by
      intro bs w hb hw
      rw [← eraseAbove_closeTelescope]
      exact abstract1_instantiate1 _ 0 (eraseAbove_consistent hd _) (by
        rw [eraseAbove_bounded]; exact ConLeche.closeTelescope_bounded bs (d + 1) w hb hw)
    have hCC := congrArg (fun X => Expr.instantiate1 X (.fvar d (.sort .zero)) 0) hX
    rw [hC bs w (fun x hx => hb x (List.mem_cons_of_mem _ hx)) hw,
      hC bs' w' (fun x hx => hb' x (List.mem_cons_of_mem _ hx)) hw'] at hCC
    exact closeTelescope_eraseAbove_inv bs bs' (d + 1) w w' (by omega)
      (fun x hx => hb x (List.mem_cons_of_mem _ hx)) hw
      (fun x hx => hb' x (List.mem_cons_of_mem _ hx)) hw' hnw hnw' hCC

/-! ## A derived node's walked field, read at one valuation and hole tuple -/

section Read

variable {V : Type w} [SetTheory V]

/-- **A frame constructor's walked field at one enclosing valuation `σ` and tuple `Y`**
(`FrameAt.crestOpen` and the telescope readings at the crest's frame): the field value lies in
the crest's opened domain at the frame holding the earlier fields, and per kind the walked
normal form's reading holds there. -/
theorem derRead {env₁ : Env} {m₁ : EnvModel V env₁} (hoff₁ : OffBase env₁ m₁.M) {ctx : NestCtx}
    {u : PosTree} {D : LfpDatum V}
    (F : FrameAt m₁ ctx u.anc u.key.lvls u.key.ds u.grp D) (ψ : Name → Nat) {g j : Nat}
    (hg : g < D.k) (hj : j < D.nctors g) {cv : ConstantVal} {nF : Nat} {iT : Name}
    (hfc : env₁.find? (D.ctorName g j) = some (.ctorInfo cv D.nP nF iT)) {crest ty : Expr}
    {sv : Level} (hcl : (cv.type.instantiateLevelParams cv.levelParams u.key.lvls).hasFvar = false)
    (hbcl : (cv.type.instantiateLevelParams cv.levelParams u.key.lvls).looseBVarsBounded 0 = true)
    (hcr : ConLeche.nestCrest (u.grp.map (·.1)) u.key.lvls u.key.ds
      (ConLeche.grpHoles (ctx.hiAt u.anc.length) u.grp)
      (cv.type.instantiateLevelParams cv.levelParams u.key.lvls) = some crest)
    (hty : (pureOps .verified).inferType env₁ (derHi ctx u) crest = .ok ty)
    (hsort : (pureOps .verified).ensureSort env₁ (derHi ctx u) ty = .ok sv)
    {ks : List NestFieldKind} {nds : List Expr} {cur : Expr} {ts : List PosTree}
    (htele : PosD (pureOps .verified) env₁ ctx
      (.tele (derStk ctx u) (derHi ctx u) nF 0 crest ks nds cur) ts)
    {σ Y : Nat → V} (hgr : ∀ x ∈ u.key.ds, FvarsOk m₁.M ψ σ x ∧ WellDenoted m₁.M ψ σ ρ₀ x)
    (hfit : FitsS (D.params (keyLv D ψ u.key.lvls)) (keyVals m₁.M ψ u.key.ds σ))
    (hY : InTupleSpace (D.w (keyLv D ψ u.key.lvls)) D.N
      (D.idx (keyLv D ψ u.key.lvls) (keyVals m₁.M ψ u.key.ds σ)) Y)
    {fs : List V} (hfs : FitsS (D.fields (keyLv D ψ u.key.lvls) g j
      (keyVals m₁.M ψ u.key.ds σ) (D.holes (keyLv D ψ u.key.lvls) (keyVals m₁.M ψ u.key.ds σ) Y))
      fs) {r1 : Nat} (hr1 : r1 < nF) (hin : r1 < nds.length) :
    nF = D.nF g j ∧
    fs.getD r1 empty ∈ˢ evalF m₁.M ψ (openDomE crest (derHi ctx u) r1)
      (setFs (frFrame m₁ ψ u.key.lvls u.key.ds u.grp D (ctx.hiAt u.anc.length) σ Y) (derHi ctx u)
        (fs.take r1)) ∧
    (∀ t, (ks[r1]? = some (.recursive t) ∨ ks[r1]? = some (.reflexive t)) →
      RecRead m₁.M ψ ctx (ctx.hiAt (derStk ctx u).length) (derHi ctx u + r1)
        (fun τ => τ = setFs (frFrame m₁ ψ u.key.lvls u.key.ds u.grp D (ctx.hiAt u.anc.length) σ Y)
          (derHi ctx u) (fs.take r1)) t (nds[r1]'hin) (openDomE crest (derHi ctx u) r1)) ∧
    (ks[r1]? = some .inProgress → ∃ Pi : (Nat → V) → Prop,
      ProgRead m₁.M ψ ctx (derStk ctx u) (derHi ctx u + r1) Pi (nds[r1]'hin)
        (openDomE crest (derHi ctx u) r1) ∧
      Pi (setFs (frFrame m₁ ψ u.key.lvls u.key.ds u.grp D (ctx.hiAt u.anc.length) σ Y)
        (derHi ctx u) (fs.take r1))) ∧
    (∀ b, ks[r1]? = some (.nested b) → ∃ Pi : (Nat → V) → Prop,
      NestRead m₁.M ψ env₁ ctx (derStk ctx u) (derHi ctx u + r1) Pi ts (nds[r1]'hin)
        (openDomE crest (derHi ctx u) r1) ∧
      Pi (setFs (frFrame m₁ ψ u.key.lvls u.key.ds u.grp D (ctx.hiAt u.anc.length) σ Y)
        (derHi ctx u) (fs.take r1))) := by
  obtain ⟨hnF, hfr, P, hP, hdom, hO, hN⟩ := F.crestOpen hoff₁ ψ hg hj hfc hcl hbcl hcr hty hsort
    hgr hfit hY hfs
  subst hnF
  have hred : RedSound m₁.M ψ env₁ := redSoundS_of m₁ hoff₁ ψ
  have hSl : (derStk ctx u).length = u.grp.length + u.anc.length := by
    simp [derStk, ConLeche.grpNews]
  have hSTK : ctx.hiAt (derStk ctx u).length = derHi ctx u := by
    simp only [derHi, NestCtx.hiAt, hSl]; omega
  have hfr0 : Frame (derHi ctx u + 0) crest := by simpa [derHi] using hfr
  have hO' := OpenFits.take r1 hO
  have hlt : (fs.take r1).length = r1 := by
    simp only [List.length_take]; have := hfs.length_eq; omega
  refine ⟨rfl, ?_, fun t hk => ?_, fun hk => ?_, fun b hk => ?_⟩
  · have hm := hfs.getD_mem hr1 empty
    rw [hN r1 hr1] at hm
    simpa [derHi] using hm
  · have hT := tele_recTele hred htele (by simp only [derHi, NestCtx.hiAt]; omega) hfr0 hdom
    have h := recTele_at' hT hP (by simpa [derHi] using hO') hlt t hin hk
    simpa [derHi] using h
  · have hT := tele_progTele hred htele (by rw [hSTK]; simp) hfr0 hdom
    obtain ⟨Pi, hR, hcl'⟩ := progTele_get r1 hT hin hk
    exact ⟨Pi, by simpa [derHi] using hR, by
      simpa [derHi] using hcl' _ _ hP (by simpa [derHi] using hO') hlt⟩
  · have hT := tele_nestTele hred htele (by rw [hSTK]; simp) hfr0 hdom
    obtain ⟨Pi, hR, hcl'⟩ := nestTele_get r1 hT b hin hk
    exact ⟨Pi, by simpa [derHi] using hR, by
      simpa [derHi] using hcl' _ _ hP (by simpa [derHi] using hO') hlt⟩

end Read

/-! ## Small facts -/

section Facts

variable {V : Type w} [SetTheory V]

/-- **A class's member status is its inductive's membership** (the class majors' two arms). -/
theorem genCi_member_iff {env₁ envC : Env} {p : BlockShape} {nb : Bool} {pos : NestState}
    {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}
    (R : GenRecRun .verified (mkFEnv env₁) env₁ (mkFEnv envC) p nb pos block out) {c : Nat}
    (hc : c < out.length) :
    (genCi R.g R.rd c).member = none ↔ (genCi R.g R.rd c).ind ∉ p.memberNames := by
  obtain ⟨-, cls, -, -, M₀, nfs₀, -, hcl, -, -, hMs, -, -, ⟨CM⟩, -⟩ := genOut_cls R hc
  have hci : genCi R.g R.rd c = { M₀ with nfs := nfs₀ } := by
    simp only [genCi, genClsOf, GenRecRun.g, ConLeche.genRecGen, List.getD_eq_getElem?_getD,
      hcl, Option.getD_some, hMs]
  rw [hci]
  show M₀.member = none ↔ M₀.ind ∉ p.memberNames
  cases hmt : M₀.member with
  | none =>
    obtain ⟨-, hfi, -⟩ := CM.outside_of hmt
    refine ⟨fun _ hmem => ?_, fun _ => rfl⟩
    have := List.findIdx?_eq_none_iff.mp hfi _ hmem
    simp at this
  | some t =>
    obtain ⟨hfi, -⟩ := CM.member_of hmt
    obtain ⟨hlt', hget, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hfi
    refine ⟨fun h => (nomatch h), fun h => absurd ?_ h⟩
    have := beq_iff_eq.mp hget
    rw [← this]; exact List.getElem_mem _

/-- **An outside class's container, at the walk's context** (`targetCtorsOf` at the
constructors' environment read at the formers'). -/
theorem genRun_cont {env₁ : Env} {p₁ : BlockShape} {nb : Bool} {pos : NestState}
    {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}
    {sortsss : List (List (List Level))}
    (hCtors : ConLeche.BlockCtorsRun .verified env₁ env₁ p₁ p₁.members sortsss)
    (R : GenRecRun .verified (mkFEnv env₁) env₁
      (mkFEnv (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁)) p₁ nb pos block out)
    (hfind : ∀ n, R.ctx.find? n = env₁.find? n) {c : Nat} (hc : c < out.length)
    (hm : (genCi R.g R.rd c).member = none) :
    ConLeche.nestContainer R.ctx (genCi R.g R.rd c).ind =
      some ((genCi R.g R.rd c).nPc, (genCi R.g R.rd c).ctors) := by
  have hnm := (genCi_member_iff R hc).mp hm
  obtain ⟨-, cls, -, -, M₀, nfs₀, -, hcl, -, -, hMs, -, -, ⟨CM⟩, -⟩ := genOut_cls R hc
  have hci : genCi R.g R.rd c = { M₀ with nfs := nfs₀ } := by
    simp only [genCi, genClsOf, GenRecRun.g, ConLeche.genRecGen, List.getD_eq_getElem?_getD,
      hcl, Option.getD_some, hMs]
  rw [hci] at hm hnm ⊢
  obtain ⟨_, -, -, hct, -, -, hinst, -⟩ := CM.outside_of hm
  obtain ⟨cvI, capsI, hfI⟩ := targetOutsideInst_find hinst
  rw [ConLeche.mkFEnv_find?] at hfI
  have hfI₁ := ConLeche.Semantics.consBlockCtors_find?_indInfo hfI
  rw [targetCtorsOf_mkFEnv, nestContainer_blockCtors hCtors hnm (by rw [hfI₁]; rfl),
    ← nestContainer_ctx hfind] at hct
  exact hct

/-- Below the parameters a node's true valuation is the prefix's. -/
theorem nlValS_lt_nP {envC : Env} (mC : EnvModel V envC) (ctx : NestCtx) (ns : List PosTree)
    (ψ : Name → Nat) (xs : List V) (b : Nat) {v : Nat} (hv : v < ctx.nP) :
    nlVal mC ctx ns ψ xs b v = xs.getD v empty := by
  unfold nlVal nodeVal replVal
  rw [ConLeche.nestHoleImg_lt_nP hv]
  rfl

/-- Two stacks reading a level back alike give it one true value. -/
theorem nlValS_eq_of_img {envC : Env} (mC : EnvModel V envC) (ctx : NestCtx)
    (ns : List PosTree) (ψ : Name → Nat) (xs : List V) {b b' l : Nat}
    (h : ConLeche.nestHoleImg ctx (ns.getD (b - 1) default).occ l =
      ConLeche.nestHoleImg ctx (ns.getD (b' - 1) default).occ l) :
    nlVal mC ctx ns ψ xs b l = nlVal mC ctx ns ψ xs b' l := by
  unfold nlVal nodeVal replVal
  rw [h]

theorem mkAppN_const_inj {N N' : Name} {lv lv' : List Level} {P P' : List Expr}
    (h : Expr.mkAppN (.const N lv) P = Expr.mkAppN (.const N' lv') P') :
    N = N' ∧ lv = lv' ∧ P = P' := by
  have h1 := congrArg Expr.getAppFn h
  have h2 := congrArg Expr.getAppArgs h
  rw [ConLeche.Expr.getAppFn_mkAppN, ConLeche.Expr.getAppFn_mkAppN] at h1
  rw [ConLeche.Expr.getAppArgs_mkAppN, ConLeche.Expr.getAppArgs_mkAppN] at h2
  simp only [Expr.getAppFn, Expr.const.injEq] at h1
  simp only [Expr.getAppArgs, List.nil_append] at h2
  exact ⟨h1.1, h1.2, h2⟩

/-- A node's constructors' stack read from the bottom at its own group: the group's new hole. -/
theorem derStk_rev_grp {ctx : NestCtx} {u : PosTree} {k : Nat} (hk : k < u.grp.length) :
    (derStk ctx u).reverse[u.anc.length + k]? = some
      { key := ⟨u.grp[k].1, u.key.lvls, u.key.ds⟩, base := ctx.hiAt u.anc.length,
        nIdx := u.grp[k].2.piBinders.1.length } := by
  have hrev : (derStk ctx u).reverse = u.anc.reverse ++
      ConLeche.grpNews u.key.lvls u.key.ds (ctx.hiAt u.anc.length) u.grp := by
    simp [derStk]
  rw [hrev, List.getElem?_append_right (by simp), List.length_reverse,
    Nat.add_sub_cancel_left]
  simp [ConLeche.grpNews, hk]

/-- **A node's own group hole reads back as the group member at the key** (the frame's
constructors' stack). -/
theorem derStk_grpImg {ops : ConLeche.CheckerOps ConLeche.CheckM} {env : Env} {ctx : NestCtx}
    {u : PosTree} (hok : PosNodeOk ops env ctx u) {k : Nat} (hk : k < u.grp.length) :
    ConLeche.nestHoleImg ctx (derStk ctx u) (ctx.hiAt u.anc.length + k) =
      some (Expr.mkAppN (.const u.grp[k].1 u.key.lvls) (u.key.ds.map (nodeRb ctx u.occ))) := by
  have hSl : (derStk ctx u).length = u.grp.length + u.anc.length := by
    simp [derStk, ConLeche.grpNews]
  have hrev : (derStk ctx u).reverse = u.anc.reverse ++
      ConLeche.grpNews u.key.lvls u.key.ds (ctx.hiAt u.anc.length) u.grp := by
    simp [derStk]
  have hh : (derStk ctx u).reverse[u.anc.length + k]? = some
      { key := ⟨u.grp[k].1, u.key.lvls, u.key.ds⟩, base := ctx.hiAt u.anc.length,
        nIdx := u.grp[k].2.piBinders.1.length } := by
    rw [hrev, List.getElem?_append_right (by simp), List.length_reverse,
      Nat.add_sub_cancel_left]
    simp [ConLeche.grpNews, hk]
  have himg := ConLeche.nestHoleImg_frame (ctx := ctx) hh
  have hiE : ctx.hiAt (u.anc.length + k) = ctx.hiAt u.anc.length + k := by
    simp only [NestCtx.hiAt]; omega
  rw [hiE] at himg
  rw [himg]
  have hdrop : (derStk ctx u).drop ((derStk ctx u).length - (u.anc.length + k)) =
      (ConLeche.grpNews u.key.lvls u.key.ds (ctx.hiAt u.anc.length) u.grp).reverse.drop
        (u.grp.length - k) ++ u.anc := by
    rw [hSl, show u.grp.length + u.anc.length - (u.anc.length + k) = u.grp.length - k by omega]
    simp only [derStk]
    exact List.drop_append_of_le_length (by simp [ConLeche.grpNews])
  rw [hdrop]
  simp only
  rw [entryDs_readback hok _]

/-- **A class whose inductive is the `t`-th member is that member's class.** -/
theorem genCi_member_idx {env₁ envC : Env} {p : BlockShape} {nb : Bool} {pos : NestState}
    {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}
    (R : GenRecRun .verified (mkFEnv env₁) env₁ (mkFEnv envC) p nb pos block out) {c : Nat}
    (hc : c < out.length) (hnd : p.memberNames.Nodup) {t : Nat} (ht : t < p.memberNames.length)
    (hind : (genCi R.g R.rd c).ind = p.memberNames[t]) :
    (genCi R.g R.rd c).member = some t := by
  obtain ⟨-, cls, -, -, M₀, nfs₀, -, hcl, -, -, hMs, -, -, ⟨CM⟩, -⟩ := genOut_cls R hc
  have hci : genCi R.g R.rd c = { M₀ with nfs := nfs₀ } := by
    simp only [genCi, genClsOf, GenRecRun.g, ConLeche.genRecGen, List.getD_eq_getElem?_getD,
      hcl, Option.getD_some, hMs]
  rw [hci] at hind ⊢
  show M₀.member = some t
  cases hmt : M₀.member with
  | none =>
    obtain ⟨-, hfi, -⟩ := CM.outside_of hmt
    have := List.findIdx?_eq_none_iff.mp hfi _ (List.getElem_mem ht)
    rw [hind] at this
    simp at this
  | some t' =>
    obtain ⟨hfi, -⟩ := CM.member_of hmt
    obtain ⟨hlt', hget, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hfi
    have he : p.memberNames[t'] = p.memberNames[t] := by
      rw [← hind]; exact beq_iff_eq.mp hget
    rw [(List.Nodup.getElem_inj hnd).mp he]

/-- A recorded block's member names its own component. -/
theorem blk_idxOf_member {env : Env} {m : EnvModel V env} {ctx : NestCtx}
    (hcov : ContCover m ctx) {D : LfpDatum V} (hD : D ∈ m.lfpBlocks) {mm : Nat}
    (hmm : mm < D.k) : D.names.idxOf (D.member mm) = mm := by
  have hkN : D.names.length = D.k := (m.lfp_ok D hD).2.2.2.1.1
  unfold LfpDatum.member
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hkN]; exact hmm),
    Option.getD_some]
  exact (hcov.block D hD).nodup.idxOf_getElem mm (by rw [hkN]; exact hmm)

theorem erasedEqs_drop : ∀ (n : Nat) {as bs : List Expr}, ErasedEqs as bs →
    ErasedEqs (as.drop n) (bs.drop n)
  | 0, _, _, h => h
  | _ + 1, [], [], _ => trivial
  | n + 1, _ :: _, _ :: _, ⟨_, h⟩ => erasedEqs_drop n h

theorem list_eq_of_map_eq {f : Expr → Expr} : ∀ {as bs : List Expr}, as.map f = bs.map f →
    (∀ x ∈ as, f x = x) → (∀ x ∈ bs, f x = x) → as = bs
  | [], [], _, _, _ => rfl
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => by simp at h
  | a :: as, b :: bs, h, ha, hb => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [← ha a List.mem_cons_self, ← hb b List.mem_cons_self, h.1,
      list_eq_of_map_eq h.2 (fun x hx => ha x (List.mem_cons_of_mem _ hx))
        (fun x hx => hb x (List.mem_cons_of_mem _ hx))]

end Facts

/-! ## The derived nodes' walked fields -/

section Main

variable {V : Type w} [SetTheory V]

set_option maxHeartbeats 4000000 in
-- one call at a derived node: the class tie, the syntax, the frame's reading at every admissible
-- valuation and the three landings, in one proof (as `genWalkDomOutS_of` at the root)
/-- **THE DERIVED NODES' WALKED FIELDS** (`GenWalkDer`, see the module docstring), from the
model-free reading of the calls (`GenWalkDerSyn` at every listed node), the nodes' resolution
(`hres`), the node bridges and the true valuations' placement, the outside classes' records and
containers, and the members' true values. -/
theorem genWalkDerS_of {env₁ : Env} {p₁ : BlockShape} {nb : Bool} {pos : NestState}
    {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}
    (hnd₁ : p₁.memberNames.Nodup)
    (m₁ : EnvModel V env₁) (hoff₁ : OffBase env₁ m₁.M)
    (mC : EnvModel V (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁))
    (hcovC : LfpCover mC []) (hM : AgreeOff env₁ p₁.memberNames m₁.M mC.M)
    {DB : LfpDatum V} (hDB : DB ∈ mC.lfpBlocks) (hkN : p₁.memberNames.length ≤ DB.N)
    (R : GenRecRun .verified (mkFEnv env₁) env₁
      (mkFEnv (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁)) p₁ nb pos block out)
    (hg : ConLeche.ClassGenScoped R.g) (hctxnP : R.ctx.nP = p₁.nP)
    (hnames : R.ctx.names = p₁.memberNames) (hcovS : ContCover m₁ R.ctx)
    (hnm₁ : ∀ D ∈ m₁.lfpBlocks, ∀ n ∈ D.names, n ∉ p₁.memberNames)
    (hcont : ∀ c, c < out.length → (genCi R.g R.rd c).member = none →
      ConLeche.nestContainer R.ctx (genCi R.g R.rd c).ind =
        some ((genCi R.g R.rd c).nPc, (genCi R.g R.rd c).ctors))
    {Dc : Nat → LfpDatum V} {mc : Nat → Nat} {cvc : Nat → ConstantVal}
    (hcls : ∀ c, c < out.length → (genCi R.g R.rd c).member = none →
      TgtOutCls mC (genCi R.g R.rd c) (Dc c) (mc c) (cvc c))
    (hsel : ∀ c, c < out.length → (genCi R.g R.rd c).member = none →
      Dc c = lfpSel mC DB (genCi R.g R.rd c).ind)
    {ns : List PosTree} {par : Nat → Nat}
    (hok : ∀ t ∈ ns, PosNodeOk (pureOps .verified) env₁ R.ctx t)
    (hsyn : ∀ t ∈ ns, GenWalkDerSyn R t)
    (hres : ∀ t ∈ ns, ∀ (ctors : List (ConstantVal × Nat)),
      ConLeche.groupCtors R.ctx t.key.ds.length (t.grp.map (·.1)) = some ctors →
      ∀ x ∈ ctors, ∀ (crest : Expr) (ks : List NestFieldKind) (nds : List Expr) (cur : Expr)
        (ts' : List PosTree),
        ConLeche.nestCrest (t.grp.map (·.1)) t.key.lvls t.key.ds
          (ConLeche.grpHoles (R.ctx.hiAt t.anc.length) t.grp)
          (x.1.type.instantiateLevelParams x.1.levelParams t.key.lvls) = some crest →
        PosD (pureOps .verified) env₁ R.ctx
          (.tele (derStk R.ctx t) (derHi R.ctx t) x.2 0 crest ks nds cur) ts' →
        ∀ nd ∈ nds, RNF env₁ nd)
    (hF : NodeListFacts mC R.ctx ns) (hPP : ParentPtrs ns par)
    (hanc : ∀ t ∈ ns, t.anc = t.occ ∨ t.anc = [])
    (hokid : ∀ t ∈ ns, ∀ k ∈ t.kids,
      k.occ = (ConLeche.grpNews t.key.lvls t.key.ds (R.ctx.hiAt t.anc.length) t.grp).reverse
        ++ t.anc)
    {ψ : Name → Nat} {xs : List V} (hxs : FitsS (openTele mC.M ψ ρ₀ σ₀ 0 R.g.pre) xs)
    (hfrT : NodeFrameTie (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) mC R.ctx p₁
      (p₁.formers.map (·.type)) (genCls mC.M ψ R.g R.rd DB Dc mc cvc)
      (fun c => R.g.cls.getD (genClsOf R.rd c) default) ns ψ xs out.length)
    (hbr : ∀ b, 0 < b → b ≤ ns.length → NodeBridge m₁ mC R.ctx DB ns ψ b)
    (hnIdx : ∀ t, t < R.ctx.names.length → R.ctx.nIdxs.getD t 0 = DB.nIdx t)
    (htrue : ∀ m', m' < R.ctx.names.length →
      nodeVal mC.M ψ R.ctx [] xs (R.ctx.nP + m')
        = DB.holeVal ψ (xs.take R.g.nP) (DB.carrier ψ (xs.take R.g.nP)) m')
    (htv : ∀ b, 0 < b → b < ns.length + 1 → nlLive mC R.ctx DB R.g.nP ns ψ xs b →
      NodeKeyPlaced mC.M ψ (ns.getD (b - 1) default) (nlVal mC R.ctx ns ψ xs b)) :
    GenWalkDer mC R.g R.rd out.length DB Dc mc cvc R.ctx p₁ (p₁.formers.map (·.type)) ns
      (nlOwn mC DB R.ctx ns par) par ψ xs := by
  intro c b hc hb0 hR t₀ j fs ht hf q hq bs₀ hbs₀ hlq hIs
  obtain ⟨hl, hRb⟩ := hR
  obtain ⟨-, hbl, hNM⟩ : 0 < b ∧ b ≤ ns.length ∧ NodeMajor
      (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) p₁ (p₁.formers.map (·.type)) R.ctx
      (R.g.cls.getD (genClsOf R.rd c) default) (ns.getD (b - 1) default) := by
    rcases hRb with ⟨-, h⟩ | h
    · omega
    · exact h
  have hu := getD_mem_of_lt hb0 hbl
  have hB := hbr b hb0 hbl
  -- the class `c`, an outside class at node `b`
  have htieC := nlRelS_tie (memTgt := fun c =>
    ((R.g.cls.getD (genClsOf R.rd c) default).member).getD 0) (G := fun _ _ => True) hcovC hF
    hcls hsel hfrT hc ⟨hl, hRb⟩
  have hmo : (genCi R.g R.rd c).member = none := hNM.1
  obtain ⟨hDc, hψc, hmc, -⟩ := genClsS_out (M := mC.M) (ψ := ψ) (DB := DB) (Dc := Dc) (mc := mc)
    (cvc := cvc) (g := R.g) (rd := R.rd) (c := c) hmo
  have hDcb : Dc c = nlDb mC DB ns b := hDc.symm.trans htieC.1
  have T := hcls c hc hmo
  rw [hmc] at ht hf
  -- the generator's `ih`
  obtain ⟨l, hql⟩ := List.mem_iff_getElem?.mp hq
  have hql0 := hql
  unfold genIhd at hql0
  rw [List.getElem?_map] at hql0
  cases hr : (genCtorAt R.g R.rd c j).recs[l]? with
  | none => rw [hr] at hql0; exact nomatch hql0
  | some r =>
  rw [hr, Option.map_some, Option.some.injEq] at hql0
  have hqt : q.t = genRecIdx R.rd r.2.1 := by rw [← hql0]
  rw [hqt] at hlq hIs ⊢
  -- the model-free reading
  obtain ⟨ctor, ctors, crest, ks, nds, cur, ts, ty, sv, fvs, res, xsO, leaf', hctorC, hnF, hgc,
    hctorIn, hcr, hty, hsort, htele, hts, hr1, hin, hqK, hcl', hop, hgF, hopW, hsFB, hsP, hsI,
    hsImg, hshape⟩ := hsyn _ hu c hc hNM j l r hr
  -- the node's frame
  obtain ⟨hfrN, -, hkidsN, -, -, hancN⟩ := hok _ hu
  cases hfrN with
  | frame hne hhd hhdC hnd' hinst hblk hgrp' hctors hkty hwalk =>
  have F : FrameAt m₁ R.ctx (ns.getD (b - 1) default).anc (ns.getD (b - 1) default).key.lvls
      (ns.getD (b - 1) default).key.ds (ns.getD (b - 1) default).grp (nlDb mC DB ns b) :=
    ⟨hcovS, hB.hD, hB.head, hB.hul, hB.hlenP, hB.key, hnd', hinst, hgrp', hkty⟩
  have hBlk := hcovS.block _ hB.hD
  -- the class's constructor is the frame's
  have hmm : mc c < (nlDb mC DB ns b).k := hDcb ▸ T.hmm
  have hmemC : (nlDb mC DB ns b).member (mc c) = (genCi R.g R.rd c).ind := hDcb ▸ T.hmem
  have hj : j < (nlDb mC DB ns b).nctors (mc c) := hf.1
  obtain ⟨nP', L, hL, hLl, hLj⟩ := hBlk.ctors _ hmm
  rw [hmemC, hcont c hc hmo] at hL
  obtain ⟨rfl, rfl⟩ : (genCi R.g R.rd c).nPc = nP' ∧ (genCi R.g R.rd c).ctors = L := by
    simpa using hL
  have hnP' := hBlk.nP _ hmm _ _ (by rw [hmemC]; exact hcont c hc hmo)
  have hjL : j < (genCi R.g R.rd c).ctors.length := by rw [hLl]; exact hj
  obtain ⟨iT, hfc⟩ := hLj j hjL
  have hctorE : (genCi R.g R.rd c).ctors[j] = ctor := by
    rw [List.getElem?_eq_getElem hjL] at hctorC; exact Option.some.inj hctorC
  rw [hctorE, hnP'] at hfc
  have hwc := m₁.wf.consts _ (ConLeche.Env.find?_mem hfc)
  have hcl : (ctor.1.type.instantiateLevelParams ctor.1.levelParams
      (ns.getD (b - 1) default).key.lvls).hasFvar = false := by
    rw [Expr.hasFvar_instantiateLevelParams]; exact hwc.1
  have hbcl : (ctor.1.type.instantiateLevelParams ctor.1.levelParams
      (ns.getD (b - 1) default).key.lvls).looseBVarsBounded 0 = true := by
    rw [Expr.looseBVarsBounded_instantiateLevelParams]; exact hwc.2.2.2.1
  have hnFD : ctor.2 = (nlDb mC DB ns b).nF (mc c) j := (F.crestRead ψ hmm hj hfc hcr).1
  -- the generator's pieces
  have hxl : xs.length = R.g.pre.length := by simpa using hxs.length_eq
  have hnPx : R.ctx.nP ≤ xs.length := by
    rw [hxl, show R.g.pre.length = R.pre.length from rfl, genRun_pre_length R hg, hctxnP]; omega
  have hfl : fs.length = (genCtorAt R.g R.rd c j).nF := by rw [hf.2.1.length_eq, ← hnFD, hnF]
  have hqx := genIhdS_x rfl hop hxl hfl hr hql
  have hip : R.g.ihParts r.2.1 r.2.2 (genW R.g (genCtorAt R.g R.rd c j) r.1)
      (R.g.pre.length + (genCtorAt R.g R.rd c j).nF) =
      some (xsO, leaf'.getAppArgs.drop (R.g.cls.getD r.2.1 default).nPc) := by
    unfold ConLeche.ClassGen.ihParts; rw [hopW]; rfl
  simp only [genW, genFvs] at hip
  have hnPcC : (R.g.cls.getD r.2.1 default).nPc = (genCi R.g R.rd (genRecIdx R.rd r.2.1)).nPc := by
    simp only [genCi]; rw [hcl']
  have hqtele : FitsS (openTele mC.M ψ ρ₀ (setFs σ₀ 0 (xs ++ fs))
      (R.g.pre.length + (genCtorAt R.g R.rd c j).nF) (xsO.map Expr.fvarTypeD)) bs₀ := by
    subst hql0; dsimp only at hbs₀; rw [hip] at hbs₀; exact hbs₀
  have hqis : ∀ as, q.is as = (leaf'.getAppArgs.drop (genCi R.g R.rd (genRecIdx R.rd r.2.1)).nPc).map
      (eval mC.M ψ (setFs (setFs σ₀ 0 (xs ++ fs)) (R.g.pre.length + (genCtorAt R.g R.rd c j).nF) as)
        ρ₀) := by
    intro as; subst hql0; dsimp only; rw [hip]; simp only [Option.getD_some]; rw [hnPcC]
  -- the rule's frame is the crest's off the holes
  have hHi0 : R.ctx.hiAt 0 ≤ R.ctx.hiAt (ns.getD (b - 1) default).anc.length := by
    simp only [NestCtx.hiAt]; omega
  have hHi1 : R.ctx.hiAt (ns.getD (b - 1) default).anc.length ≤ derHi R.ctx (ns.getD (b - 1) default) := by
    simp only [derHi]; omega
  have hNP0 : R.ctx.nP ≤ R.ctx.hiAt 0 := by simp only [NestCtx.hiAt]; omega
  have hσR : ∀ (σ Y : Nat → V), (∀ v, v < R.ctx.nP → σ v = xs.getD v empty) →
      ∀ v, v < derHi R.ctx (ns.getD (b - 1) default) + r.1 →
      ¬ (R.ctx.nP ≤ v ∧ v < derHi R.ctx (ns.getD (b - 1) default)) →
      eval mC.M ψ (setFs σ₀ 0 (xs ++ fs)) ρ₀ (derSubst R (ns.getD (b - 1) default) c j v) =
        setFs (frFrame m₁ ψ (ns.getD (b - 1) default).key.lvls (ns.getD (b - 1) default).key.ds
          (ns.getD (b - 1) default).grp (nlDb mC DB ns b)
          (R.ctx.hiAt (ns.getD (b - 1) default).anc.length) σ Y)
          (derHi R.ctx (ns.getD (b - 1) default)) (fs.take r.1) v := by
    intro σ Y hσP v hv hnh
    have hsetAt : ∀ k, k < (xs ++ fs).length → setFs σ₀ 0 (xs ++ fs) k = (xs ++ fs).getD k empty :=
      fun k hk => by have := setFs_at (xs ++ fs) (σ := (σ₀ : Nat → V)) (i := 0) (k := k) hk
                     rwa [Nat.zero_add] at this
    by_cases hvP : v < R.ctx.nP
    · obtain ⟨ty, hty⟩ := hsP v hvP
      rw [hty, eval_fvar, hsetAt v (by simp; omega), setFs_lt _ (by omega), frFrame_lt (by omega),
        hσP v hvP, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega)]
    · obtain ⟨i', rfl⟩ : ∃ i', v = derHi R.ctx (ns.getD (b - 1) default) + i' :=
        ⟨v - derHi R.ctx (ns.getD (b - 1) default), by omega⟩
      have hi' : i' < r.1 := by omega
      obtain ⟨ty, hty⟩ := hsI i' hi'
      have hfl' : r.1 ≤ fs.length := by rw [hfl, hnF]; omega
      rw [hty, eval_fvar, hsetAt _ (by simp; omega), setFs_at _ (by simp; omega),
        List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right
        (by omega), List.getElem?_take_of_lt hi', show R.g.pre.length + i' - xs.length = i' by omega]
  have hSl : (derStk R.ctx (ns.getD (b - 1) default)).length =
      (ns.getD (b - 1) default).grp.length + (ns.getD (b - 1) default).anc.length := by
    simp [derStk, ConLeche.grpNews]
  have hSTK : R.ctx.hiAt (derStk R.ctx (ns.getD (b - 1) default)).length =
      derHi R.ctx (ns.getD (b - 1) default) := by
    simp only [derHi, NestCtx.hiAt, hSl]; omega
  have hM' : AgreeOff env₁ R.ctx.names m₁.M mC.M := hnames ▸ hM
  have hndR : RNF env₁ (nds[r.1]'hin) :=
    hres _ hu ctors hgc ctor hctorIn crest ks nds cur ts hcr htele _ (List.getElem_mem hin)
  -- the reading's inputs at an admissible valuation, and at the true one
  have hadm : ∀ (G : Nat → Nat → V → V → Prop) (σ : Nat → V),
      AdmVal mC R.ctx DB R.g.nP ns ψ xs (nlOwn mC DB R.ctx ns par) b G σ →
      FitsS ((nlDb mC DB ns b).params (nlψ (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) ns ψ b)) (nlKey mC ns ψ b σ) →
      (∀ c', c' < (nlDb mC DB ns b).N →
        (nlDb mC DB ns b).idx (nlψ (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) ns ψ b) (nlKey mC ns ψ b σ) c'
          = (nlDb mC DB ns b).idx (nlψ (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) ns ψ b) (nlFr mC R.ctx R.g.nP ns ψ xs b) c') →
      ∀ Y, InTupleSpace ((nlDb mC DB ns b).w (nlψ (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) ns ψ b)) (nlDb mC DB ns b).N
        ((nlDb mC DB ns b).idx (nlψ (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) ns ψ b) (nlFr mC R.ctx R.g.nP ns ψ xs b)) Y →
      (nlDb mC DB ns b).HFits (nlψ (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) ns ψ b) (nlKey mC ns ψ b σ) Y t₀ (mc c) j fs →
      (∀ v, v < R.ctx.nP → σ v = xs.getD v empty) ∧
      (∀ x ∈ (ns.getD (b - 1) default).key.ds, FvarsOk m₁.M ψ σ x ∧ WellDenoted m₁.M ψ σ ρ₀ x) ∧
      FitsS ((nlDb mC DB ns b).params (keyLv (nlDb mC DB ns b) ψ (ns.getD (b - 1) default).key.lvls))
        (keyVals m₁.M ψ (ns.getD (b - 1) default).key.ds σ) ∧
      InTupleSpace ((nlDb mC DB ns b).w (keyLv (nlDb mC DB ns b) ψ (ns.getD (b - 1) default).key.lvls))
        (nlDb mC DB ns b).N
        ((nlDb mC DB ns b).idx (keyLv (nlDb mC DB ns b) ψ (ns.getD (b - 1) default).key.lvls)
          (keyVals m₁.M ψ (ns.getD (b - 1) default).key.ds σ)) Y ∧
      FitsS ((nlDb mC DB ns b).fields (keyLv (nlDb mC DB ns b) ψ (ns.getD (b - 1) default).key.lvls) (mc c) j
        (keyVals m₁.M ψ (ns.getD (b - 1) default).key.ds σ)
        ((nlDb mC DB ns b).holes (keyLv (nlDb mC DB ns b) ψ (ns.getD (b - 1) default).key.lvls)
          (keyVals m₁.M ψ (ns.getD (b - 1) default).key.ds σ) Y)) fs := by
    intro G σ hσ hfit hidx Y hY hfY
    have h := (hB.hann σ).mp hσ.ty
    refine ⟨fun v hv => (hσ.agree v fun h' => absurd h'.1 (by omega)).trans
        (nlValS_lt_nP mC R.ctx ns ψ xs b hv),
      fun x hx => ⟨h x hx, F.keyArgsWD hoff₁ hne h x hx⟩, by rw [hB.hψ, hB.hkp]; exact hfit,
      by rw [hB.hψ, hB.hkp]; exact fun c' hc' => by rw [hidx c' hc']; exact hY c' hc',
      by rw [hB.hψ, hB.hkp]; exact hfY.2.1⟩
  have hliveB : nlLive mC R.ctx DB R.g.nP ns ψ xs b := by
    have h := hl.2; unfold nlLive; rw [← htieC.1, ← htieC.2.1, ← htieC.2.2]; exact h
  have hkT : nlKey mC ns ψ b (nlVal mC R.ctx ns ψ xs b) = nlFr mC R.ctx R.g.nP ns ψ xs b :=
    nlKeyS_val mC R.ctx R.g.nP ns ψ xs (by omega)
  have hT := hadm (fun _ _ _ _ => True) _ (admValS_true (fun _ _ _ _ _ _ _ _ _ _ => trivial)
      (htv b hb0 (by omega) hliveB)) (by rw [hkT]; exact hliveB) (fun _ _ => by rw [hkT])
    _ (lfpTuple_mem _ _ _ _) (by rw [hkT]; exact hf)
  rcases hshape with ⟨bs, w, ty', i, N, lv, P, hnd, hfn, hiP, hiD, hHF, hargsN, hsi, hN, hmemK,
      hprogK, hgrpK, hcond⟩ |
    ⟨bk, bs, w, n, us, nI, anc, grp, ts', hk, hnd, hfn, hnInd, hmoq, hnm, hCq, hlenA, hdsW, hidxW,
      hHF, hkid, hlenB, hxE, hidx, hCM⟩
  · -- a hole leaf
    have hkind : (∃ t, i = R.ctx.nP + t ∧
        (ks[r.1]? = some (.recursive t) ∨ ks[r.1]? = some (.reflexive t))) ∨
        ks[r.1]? = some .inProgress := by
      by_cases h0 : i < R.ctx.hiAt 0
      · obtain ⟨t, h1, h2, -⟩ := hmemK h0
        exact Or.inl ⟨t, h1, h2⟩
      · exact Or.inr (hprogK (Nat.le_of_not_lt h0)).1
    have hnd' : nds[r.1]'hin = closeTelescope bs (derHi R.ctx (ns.getD (b - 1) default) + r.1) w := by
      rw [List.getElem?_eq_getElem hin] at hnd; exact Option.some.inj hnd
    -- the reading at one valuation, given the class's parameter count
    have hread : ∀ (hPl : P.length = (genCi R.g R.rd (genRecIdx R.rd r.2.1)).nPc) (σ Y : Nat → V),
        (∀ v, v < R.ctx.nP → σ v = xs.getD v empty) →
        (∀ x ∈ (ns.getD (b - 1) default).key.ds, FvarsOk m₁.M ψ σ x ∧ WellDenoted m₁.M ψ σ ρ₀ x) →
        FitsS ((nlDb mC DB ns b).params (keyLv (nlDb mC DB ns b) ψ
          (ns.getD (b - 1) default).key.lvls))
          (keyVals m₁.M ψ (ns.getD (b - 1) default).key.ds σ) →
        InTupleSpace ((nlDb mC DB ns b).w (keyLv (nlDb mC DB ns b) ψ
          (ns.getD (b - 1) default).key.lvls)) (nlDb mC DB ns b).N
          ((nlDb mC DB ns b).idx (keyLv (nlDb mC DB ns b) ψ (ns.getD (b - 1) default).key.lvls)
            (keyVals m₁.M ψ (ns.getD (b - 1) default).key.ds σ)) Y →
        FitsS ((nlDb mC DB ns b).fields (keyLv (nlDb mC DB ns b) ψ
          (ns.getD (b - 1) default).key.lvls) (mc c) j
          (keyVals m₁.M ψ (ns.getD (b - 1) default).key.ds σ)
          ((nlDb mC DB ns b).holes (keyLv (nlDb mC DB ns b) ψ (ns.getD (b - 1) default).key.lvls)
            (keyVals m₁.M ψ (ns.getD (b - 1) default).key.ds σ) Y)) fs →
        q.x bs₀ ∈ˢ appList (frFrame m₁ ψ (ns.getD (b - 1) default).key.lvls
            (ns.getD (b - 1) default).key.ds (ns.getD (b - 1) default).grp (nlDb mC DB ns b)
            (R.ctx.hiAt (ns.getD (b - 1) default).anc.length) σ Y i) (q.is bs₀) ∧
          SpineOk (frFrame m₁ ψ (ns.getD (b - 1) default).key.lvls
            (ns.getD (b - 1) default).key.ds (ns.getD (b - 1) default).grp (nlDb mC DB ns b)
            (R.ctx.hiAt (ns.getD (b - 1) default).anc.length) σ Y i) (q.is bs₀) ∧
          appList (frFrame m₁ ψ (ns.getD (b - 1) default).key.lvls
            (ns.getD (b - 1) default).key.ds (ns.getD (b - 1) default).grp (nlDb mC DB ns b)
            (R.ctx.hiAt (ns.getD (b - 1) default).anc.length) σ Y i) (q.is bs₀) ≠ pt ∧
          (q.is bs₀).length = w.getAppArgs.length ∧
          (i < R.ctx.hiAt 0 → ∃ t, i = R.ctx.nP + t ∧ (q.is bs₀).length = R.ctx.nIdxs.getD t 0) := by
      intro hPl σ Y hσP hgr hfit hY hfs
      obtain ⟨hlenB, hxE, hidx, -⟩ := hcond hPl
      obtain ⟨-, hmemF, hrec, hprog, -⟩ := derRead hoff₁ F ψ hmm hj hfc hcl hbcl hcr hty hsort htele
        hgr hfit hY hfs hr1 hin
      -- the reading's decomposition
      obtain ⟨bs', w', i'', ty'', hnd'', hfn', hmemA, hFs', hFw', hargsO, hbsO, hval, hwd⟩ :
          ∃ (bs' : List Expr) (w' : Expr) (i'' : Nat) (ty'' : Expr),
            nds[r.1]'hin = closeTelescope bs' (derHi R.ctx (ns.getD (b - 1) default) + r.1) w' ∧
            w'.getAppFn = .fvar i'' ty'' ∧
            (i'' < R.ctx.hiAt 0 → ∃ t, i'' = R.ctx.nP + t ∧
              w'.getAppArgs.length = R.ctx.nIdxs.getD t 0) ∧
            FramesAt (derHi R.ctx (ns.getD (b - 1) default) + r.1) bs' ∧
            Frame (derHi R.ctx (ns.getD (b - 1) default) + r.1 + bs'.length) w' ∧
            (∀ x ∈ w'.getAppArgs, x.nestOcc R.ctx.names R.ctx.nP
              (derHi R.ctx (ns.getD (b - 1) default)) = false) ∧
            (∀ x ∈ bs', x.nestOcc R.ctx.names R.ctx.nP
              (derHi R.ctx (ns.getD (b - 1) default)) = false) ∧
            evalF m₁.M ψ (openDomE crest (derHi R.ctx (ns.getD (b - 1) default)) r.1)
              (setFs (frFrame m₁ ψ (ns.getD (b - 1) default).key.lvls
                (ns.getD (b - 1) default).key.ds (ns.getD (b - 1) default).grp (nlDb mC DB ns b)
                (R.ctx.hiAt (ns.getD (b - 1) default).anc.length) σ Y)
                (derHi R.ctx (ns.getD (b - 1) default)) (fs.take r.1)) =
              piTele (openTele m₁.M ψ ρ₀ (setFs (frFrame m₁ ψ (ns.getD (b - 1) default).key.lvls
                (ns.getD (b - 1) default).key.ds (ns.getD (b - 1) default).grp (nlDb mC DB ns b)
                (R.ctx.hiAt (ns.getD (b - 1) default).anc.length) σ Y)
                (derHi R.ctx (ns.getD (b - 1) default)) (fs.take r.1))
                (derHi R.ctx (ns.getD (b - 1) default) + r.1) bs') (fun as =>
                  appList ((setFs (frFrame m₁ ψ (ns.getD (b - 1) default).key.lvls
                    (ns.getD (b - 1) default).key.ds (ns.getD (b - 1) default).grp
                    (nlDb mC DB ns b) (R.ctx.hiAt (ns.getD (b - 1) default).anc.length) σ Y)
                    (derHi R.ctx (ns.getD (b - 1) default)) (fs.take r.1)) i'')
                  (w'.getAppArgs.map (eval m₁.M ψ (setFs (setFs (frFrame m₁ ψ
                    (ns.getD (b - 1) default).key.lvls (ns.getD (b - 1) default).key.ds
                    (ns.getD (b - 1) default).grp (nlDb mC DB ns b)
                    (R.ctx.hiAt (ns.getD (b - 1) default).anc.length) σ Y)
                    (derHi R.ctx (ns.getD (b - 1) default)) (fs.take r.1))
                    (derHi R.ctx (ns.getD (b - 1) default) + r.1) as) ρ₀))) ∧
            ∀ as, FitsS (openTele m₁.M ψ ρ₀ (setFs (frFrame m₁ ψ (ns.getD (b - 1) default).key.lvls
                (ns.getD (b - 1) default).key.ds (ns.getD (b - 1) default).grp (nlDb mC DB ns b)
                (R.ctx.hiAt (ns.getD (b - 1) default).anc.length) σ Y)
                (derHi R.ctx (ns.getD (b - 1) default)) (fs.take r.1))
                (derHi R.ctx (ns.getD (b - 1) default) + r.1) bs') as →
              WellDenotedTy m₁.M ψ (setFs (setFs (frFrame m₁ ψ (ns.getD (b - 1) default).key.lvls
                (ns.getD (b - 1) default).key.ds (ns.getD (b - 1) default).grp (nlDb mC DB ns b)
                (R.ctx.hiAt (ns.getD (b - 1) default).anc.length) σ Y)
                (derHi R.ctx (ns.getD (b - 1) default)) (fs.take r.1))
                (derHi R.ctx (ns.getD (b - 1) default) + r.1) as) ρ₀ w' := by
        rcases hkind with ⟨t, -, hk⟩ | hk
        · obtain ⟨bs', w', ty'', h1, h2, -, h4, h5, h6, -, h8, h9, hv⟩ := hrec t hk
          obtain ⟨hv1, hv2⟩ := hv _ rfl
          exact ⟨bs', w', _, ty'', h1, h2, fun _ => ⟨t, rfl, h4⟩, h5, h6,
            fun x hx => by rw [← hSTK]; exact h8 x hx,
            fun x hx => by rw [← hSTK]; exact h9 x hx, hv1, hv2⟩
        · obtain ⟨Pi, hR, hPi⟩ := hprog hk
          obtain ⟨bs', w', ty'', i'', h, h1, h2, h3, -, -, -, h7, h8, -, h10, h11, hv⟩ := hR
          obtain ⟨hv1, hv2⟩ := hv _ hPi
          exact ⟨bs', w', i'', ty'', h1, h2, fun h' => absurd h3 (by omega), h7, h8, fun x hx => by rw [← hSTK]; exact h10 x hx,
            fun x hx => by rw [← hSTK]; exact h11 x hx, hv1, hv2⟩
      -- the two decompositions agree up to annotations
      have hbsB' : ∀ x ∈ bs', x.looseBVarsBounded 0 = true := by
        intro x hx
        obtain ⟨m', hm', rfl⟩ := List.getElem_of_mem hx
        exact (hFs' m' hm').2.1
      obtain ⟨hbb, hww⟩ := closeTelescope_erasedEq_inv bs bs' _ w w'
        (fun x hx => (hHF.1 x hx).1) hHF.2 hbsB' hFw'.2.1
        (ne_forallE_of_getAppFn hfn (by intro a b h; cases h))
        (ne_forallE_of_getAppFn hfn' (by intro a b h; cases h))
        (by rw [← hnd', hnd'']; exact Expr.ErasedEq.rfl _)
      have hii : i = i'' := by
        have h := (erasedEq_getApp w w' hww).1
        rw [hfn, hfn'] at h; exact h
      subst hii
      -- the generator's pieces are the walked ones moved
      have hxl' : xsO.length = bs'.length := by
        rw [ConLeche.Verify.openPisAtFvars_length _ hopW, ← hlenB, erasedEqs_len hbb]
      have hxE' := erasedEqs_trans hxE (erasedEqs_map₂ (fun h => h.substFvars) hbb)
      have hidx' := erasedEqs_trans hidx
        (erasedEqs_map₂ (fun h => h.substFvars) (erasedEqs_of_getApp hww))
      rw [hnd''] at hndR
      obtain ⟨hbsR, hargsR⟩ := walkedPieces_rnf hndR
      obtain ⟨hT, hI⟩ := walkPieces_readL hM' (fun v hv => (hsFB v hv).1)
        (fun v hv => (hsFB v hv).2) (lo := R.ctx.nP)
        (hi := derHi R.ctx (ns.getD (b - 1) default)) (hσR σ Y hσP) hFs'
        (fun x hx => Expr.fvarsBelow_getAppArgs w' hFw'.1.fvarsBelow _ hx)
        (fun x hx => ⟨hbsO x hx, hbsR x hx⟩) (fun x hx => ⟨hargsO x hx, hargsR x hx⟩) hxl' hxE'
        hidx'
      have hfit' := (FitsS_of_heq (by simp [hxl']) hT bs₀).mp hqtele
      rw [hval] at hmemF
      have hmx := appList_mem _ hmemF hfit'
      rw [← hqx bs₀ hbs₀.length_eq] at hmx
      have hqi : q.is bs₀ = w'.getAppArgs.map (eval m₁.M ψ (setFs (setFs (frFrame m₁ ψ
          (ns.getD (b - 1) default).key.lvls (ns.getD (b - 1) default).key.ds
          (ns.getD (b - 1) default).grp (nlDb mC DB ns b)
          (R.ctx.hiAt (ns.getD (b - 1) default).anc.length) σ Y)
          (derHi R.ctx (ns.getD (b - 1) default)) (fs.take r.1))
          (derHi R.ctx (ns.getD (b - 1) default) + r.1) bs₀) ρ₀) := by
        rw [hqis]; exact hI bs₀ hfit'.length_eq
      have hτi : setFs (frFrame m₁ ψ (ns.getD (b - 1) default).key.lvls
          (ns.getD (b - 1) default).key.ds (ns.getD (b - 1) default).grp (nlDb mC DB ns b)
          (R.ctx.hiAt (ns.getD (b - 1) default).anc.length) σ Y)
          (derHi R.ctx (ns.getD (b - 1) default)) (fs.take r.1) i =
        frFrame m₁ ψ (ns.getD (b - 1) default).key.lvls
          (ns.getD (b - 1) default).key.ds (ns.getD (b - 1) default).grp (nlDb mC DB ns b)
          (R.ctx.hiAt (ns.getD (b - 1) default).anc.length) σ Y i := setFs_lt _ hiD
      rw [← hqi, hτi] at hmx
      have hw := hwd bs₀ hfit'
      rw [← Expr.mkAppN_getApp w', hfn'] at hw
      obtain ⟨hwd', hty'⟩ := hw
      obtain ⟨-, -, hsp⟩ := (WD_mkAppN_iff _ _).mp hwd'
      rw [eval_mkAppN_appList] at hty'
      rw [eval_fvar, setFs_lt _ (by omega), hτi, ← hqi] at hsp hty'
      refine ⟨hmx, hsp, hty'.ne_pt, by rw [hqi, List.length_map, (erasedEq_getApp w w' hww).2.1],
        fun h0 => ?_⟩
      obtain ⟨t, ht, hlen⟩ := hmemA h0
      exact ⟨t, ht, by rw [hqi, List.length_map, hlen]⟩
    -- the visit at an admissible valuation: below the node's derivation stack, the hole's value
    have hvisit : ∀ (hPl : P.length = (genCi R.g R.rd (genRecIdx R.rd r.2.1)).nPc),
        i < R.ctx.hiAt (ns.getD (b - 1) default).anc.length →
        DerVisit mC R.ctx DB R.g.nP ns ψ xs (nlOwn mC DB R.ctx ns par) b t₀
          ((genCls mC.M ψ R.g R.rd DB Dc mc cvc).m c) j fs fun σ _ =>
            q.x bs₀ ∈ˢ appList (σ i) (q.is bs₀) := by
      intro hPl hia G σ hσ hfit hidx Y hY hfY
      rw [hmc] at hfY
      obtain ⟨a1, a2, a3, a4, a5⟩ := hadm G σ hσ hfit hidx Y hY hfY
      have h := (hread hPl σ Y a1 a2 a3 a4 a5).1
      rwa [frFrame_lt hia] at h
    by_cases h0 : i < R.ctx.hiAt 0
    · -- a member hole: the callee is the member's class, owned by node `0`
      obtain ⟨t, rfl, -, hNt, -, -, hPl⟩ := hmemK h0
      have htl : t < R.ctx.names.length := by simp only [NestCtx.hiAt] at h0; omega
      have htl' : t < p₁.memberNames.length := by rw [← hnames]; exact htl
      have hmqt : (genCi R.g R.rd (genRecIdx R.rd r.2.1)).member = some t :=
        genCi_member_idx R hqK hnd₁ htl' (by
          rw [← hN, hNt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htl,
            Option.getD_some]; simp only [hnames])
      have hmqS : (R.g.cls.getD (genClsOf R.rd (genRecIdx R.rd r.2.1)) default).member.isSome
          = true := by simp only [genCi] at hmqt; rw [hmqt]; rfl
      obtain ⟨hDq, hψq, hmq', hpq⟩ := genClsS_member (M := mC.M) (ψ := ψ) (DB := DB) (Dc := Dc)
        (mc := mc) (cvc := cvc) hmqS
      have hmqv : (genCls mC.M ψ R.g R.rd DB Dc mc cvc).m (genRecIdx R.rd r.2.1) = t := by
        rw [hmq']; simp only [genCi] at hmqt; rw [hmqt]; rfl
      -- the hole's true value: the member's hole value at the carrier
      have hTV : nlVal mC R.ctx ns ψ xs b (R.ctx.nP + t) =
          DB.holeVal ψ (xs.take R.g.nP) (DB.carrier ψ (xs.take R.g.nP)) t := by
        unfold nlVal
        rw [nodeValS_below _ _ _ _ _ h0]; exact htrue t htl
      obtain ⟨-, hspT, hneT, -, hlenT⟩ := hread hPl _ _ hT.1 hT.2.1 hT.2.2.1 hT.2.2.2.1 hT.2.2.2.2
      obtain ⟨t', ht', hlenT⟩ := hlenT h0
      rw [show t' = t by omega] at hlenT
      rw [frFrame_lt (by omega), hTV] at hspT hneT
      have hfitT : FitsS (DB.ids t ψ (xs.take R.g.nP)) (q.is bs₀) := by
        unfold LfpDatum.holeVal at hspT hneT
        exact fitsS_of_appList_lamTele _ _ _ (by rw [hlenT, hnIdx t htl]) hspT hneT
      refine ⟨0, hqK, ⟨hlq, Or.inl ⟨hmqS, rfl⟩⟩, Or.inr (Or.inl ⟨R.ctx.nP + t,
        ⟨by omega, Nat.lt_of_lt_of_le h0 (hiAt_le_hiAt (Nat.zero_le _))⟩, ?_, ?_,
        hvisit hPl (Nat.lt_of_lt_of_le h0 hHi0)⟩)⟩
      · rw [hlenT]; unfold nlArity; rw [ite_eq_left h0, Nat.add_sub_cancel_left]
      · refine ⟨by rw [nlOwnS_member h0, hmqv, Nat.add_sub_cancel_left], Nat.succ_pos _,
          nlDp_zero_lt hb0 hbl, ?_, ?_, ?_, ?_⟩
        · unfold nlLive; rw [nlDbS_zero, nlψS_zero, nlFrS_zero]
          have h := hlq.2; rwa [hDq, hψq, hpq] at h
        · rw [nlDbS_zero, hmqv]; rw [hnames] at htl; omega
        · rw [nlDbS_zero, nlψS_zero, nlFrS_zero, hmqv]; exact hfitT
        · rw [nlDbS_zero, nlψS_zero, nlFrS_zero, hmqv, hTV, LfpDatum.holeVal_app hfitT]
    have hiA0 : R.ctx.hiAt 0 ≤ i := Nat.le_of_not_lt h0
    obtain ⟨-, h, hh, hlenH, hNh, hlvh⟩ := hprogK hiA0
    by_cases hia : i < R.ctx.hiAt (ns.getD (b - 1) default).anc.length
    · -- an enclosing frame's hole: its owner along the parent pointers
      have hancO : (ns.getD (b - 1) default).anc = (ns.getD (b - 1) default).occ := by
        rcases hanc _ hu with h' | h'
        · exact h'
        · rw [h'] at hia; simp only [NestCtx.hiAt, List.length_nil] at hia hiA0; omega
      obtain ⟨i', rfl⟩ : ∃ i', i = R.ctx.hiAt 0 + i' := ⟨i - R.ctx.hiAt 0, by omega⟩
      have hi'a : i' < (ns.getD (b - 1) default).anc.length := by simp only [NestCtx.hiAt] at hia; omega
      have hi'o : i' < (ns.getD (b - 1) default).occ.length := by rw [← hancO]; exact hi'a
      obtain ⟨b'', h0'', hb'', -, -, ho0, hkid'', hnotanc, hi''o, himgE, hentE⟩ :=
        holeOwner_chain hPP hanc hokid b hb0 hbl i' hi'o
      obtain ⟨-, hol, hdpo⟩ := holeOwnerS_lt hPP hanc b hb0 hbl i' hi'o
      have huo := getD_mem_of_lt ho0 hol
      have hBo := hbr _ ho0 hol
      have hokidO := hokid _ huo _ hkid''
      obtain ⟨k, hk_eq⟩ : ∃ k, i' = (ns.getD (holeOwner ns par b i' - 1) default).anc.length + k := ⟨i' - (ns.getD (holeOwner ns par b i' - 1) default).anc.length, by omega⟩
      have hk : k < (ns.getD (holeOwner ns par b i' - 1) default).grp.length := by
        have hl := congrArg List.length hokidO
        simp only [List.length_append, List.length_reverse, grpNews_length'] at hl; omega
      have hiO : R.ctx.hiAt 0 + i' = R.ctx.hiAt (ns.getD (holeOwner ns par b i' - 1) default).anc.length + k := by
        simp only [NestCtx.hiAt]; omega
      -- the owner's frame
      obtain ⟨hfrO, -, -, -, -, -⟩ := hok _ huo
      cases hfrO with
      | frame hneO hhdO hhdCO hndO hinstO hblkO hgrpO hctorsO hktyO hwalkO =>
      have FO : FrameAt m₁ R.ctx (ns.getD (holeOwner ns par b i' - 1) default).anc (ns.getD (holeOwner ns par b i' - 1) default).key.lvls (ns.getD (holeOwner ns par b i' - 1) default).key.ds (ns.getD (holeOwner ns par b i' - 1) default).grp
          (nlDb mC DB ns (holeOwner ns par b i')) :=
        ⟨hcovS, hBo.hD, hBo.head, hBo.hul, hBo.hlenP, hBo.key, hndO, hinstO, hgrpO, hktyO⟩
      have hBlkO := hcovS.block _ hBo.hD
      obtain ⟨hgk, hgm⟩ := FO.grp_member hk
      obtain ⟨-, -, -, hnI, -⟩ := FO.keyInst hoff₁ hk
      -- the hole reads back as the owner's group member at the owner's key
      have himg : ConLeche.nestHoleImg R.ctx (derStk R.ctx (ns.getD (b - 1) default)) (R.ctx.hiAt 0 + i') =
          some (Expr.mkAppN (.const (ns.getD (holeOwner ns par b i' - 1) default).grp[k].1 (ns.getD (holeOwner ns par b i' - 1) default).key.lvls)
            ((ns.getD (holeOwner ns par b i' - 1) default).key.ds.map (nodeRb R.ctx (ns.getD (holeOwner ns par b i' - 1) default).occ))) := by
        have e1 : ConLeche.nestHoleImg R.ctx (derStk R.ctx (ns.getD (b - 1) default)) (R.ctx.hiAt 0 + i') =
            ConLeche.nestHoleImg R.ctx (ns.getD (b - 1) default).occ (R.ctx.hiAt 0 + i') := by
          rw [← hancO]; exact nestHoleImg_append _ _ hia
        rw [e1, himgE, hokidO, hiO]
        exact derStk_grpImg (hok _ huo) hk
      rw [hsImg _ hiP hiD, hsi] at himg
      obtain ⟨hNk, hlvk, hPk⟩ := mkAppN_const_inj (Option.some.inj himg)
      have hmoq : (genCi R.g R.rd (genRecIdx R.rd r.2.1)).member = none := by
        rw [genCi_member_iff R hqK, ← hN, hNk]
        exact hnm₁ _ hBo.hD _ (hgm ▸ FO.member_mem hgk)
      have hcq := hcont _ hqK hmoq
      have hnPq : (genCi R.g R.rd (genRecIdx R.rd r.2.1)).nPc =
          (nlDb mC DB ns (holeOwner ns par b i')).nP :=
        hBlkO.nP _ hgk _ _ (by rw [hgm, ← hNk, hN]; exact hcq)
      have hPl : P.length = (genCi R.g R.rd (genRecIdx R.rd r.2.1)).nPc := by
        rw [hPk, List.length_map, hBo.hlenP, hnPq]
      obtain ⟨-, -, -, hCMq⟩ := hcond hPl
      have hRq : nlRel (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) R.ctx p₁ (p₁.formers.map (·.type))
          (genCls mC.M ψ R.g R.rd DB Dc mc cvc) (fun c => R.g.cls.getD (genClsOf R.rd c) default)
          ns xs (genRecIdx R.rd r.2.1) (holeOwner ns par b i') :=
        ⟨hlq, Or.inr ⟨ho0, hol, hmoq, by
          show (genCi R.g R.rd (genRecIdx R.rd r.2.1)).ind ∈ _
          rw [← hN, hNk]; exact List.mem_map_of_mem (List.getElem_mem hk), by
          rw [hlvk, hPk] at hCMq; exact hCMq⟩⟩
      have htieQ := nlRelS_tie (memTgt := fun c =>
        ((R.g.cls.getD (genClsOf R.rd c) default).member).getD 0) (G := fun _ _ => True) hcovC hF
        hcls hsel hfrT hqK hRq
      obtain ⟨hDq, -, hmq, -⟩ := genClsS_out (M := mC.M) (ψ := ψ) (DB := DB) (Dc := Dc) (mc := mc)
        (cvc := cvc) (g := R.g) (rd := R.rd) (c := genRecIdx R.rd r.2.1) hmoq
      have Tq := hcls _ hqK hmoq
      have hDqb : Dc (genRecIdx R.rd r.2.1) = nlDb mC DB ns (holeOwner ns par b i') :=
        hDq.symm.trans htieQ.1
      have hmqv : (genCls mC.M ψ R.g R.rd DB Dc mc cvc).m (genRecIdx R.rd r.2.1) =
          (nlDb mC DB ns (holeOwner ns par b i')).names.idxOf (ns.getD (holeOwner ns par b i' - 1) default).grp[k].1 := by
        have h1 : (nlDb mC DB ns (holeOwner ns par b i')).names.idxOf
            ((nlDb mC DB ns (holeOwner ns par b i')).member (mc (genRecIdx R.rd r.2.1))) =
            mc (genRecIdx R.rd r.2.1) :=
          blk_idxOf_member hcovS hBo.hD (by rw [← hDqb]; exact Tq.hmm)
        rw [hmq, ← h1]
        congr 1
        rw [← hDqb, Tq.hmem, ← hN, hNk]
      have hliveO : nlLive mC R.ctx DB R.g.nP ns ψ xs (holeOwner ns par b i') := by
        have h' := hlq.2; unfold nlLive; rw [← htieQ.1, ← htieQ.2.1, ← htieQ.2.2]; exact h'
      -- the hole's true value: the owner's group member's hole value at its true carrier
      have hTV : nlVal mC R.ctx ns ψ xs b (R.ctx.hiAt 0 + i') =
          (nlDb mC DB ns (holeOwner ns par b i')).holeVal (nlψ (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) ns ψ (holeOwner ns par b i'))
            (nlFr mC R.ctx R.g.nP ns ψ xs (holeOwner ns par b i'))
            ((nlDb mC DB ns (holeOwner ns par b i')).carrier
              (nlψ (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) ns ψ (holeOwner ns par b i'))
              (nlFr mC R.ctx R.g.nP ns ψ xs (holeOwner ns par b i')))
            ((nlDb mC DB ns (holeOwner ns par b i')).names.idxOf (ns.getD (holeOwner ns par b i' - 1) default).grp[k].1) := by
        rw [nlValS_eq_of_img mC R.ctx ns ψ xs himgE, hiO]
        exact nlValS_kidGrp hcovS hDB hF hok hanc ho0 hol hBo hliveO h0'' hb'' hkid'' hk
      -- the hole's entry and arity
      have hent : (ns.getD (b - 1) default).occ.reverse.getD i' default =
          { key := ⟨(ns.getD (holeOwner ns par b i' - 1) default).grp[k].1, (ns.getD (holeOwner ns par b i' - 1) default).key.lvls, (ns.getD (holeOwner ns par b i' - 1) default).key.ds⟩, base := R.ctx.hiAt (ns.getD (holeOwner ns par b i' - 1) default).anc.length,
            nIdx := (ns.getD (holeOwner ns par b i' - 1) default).grp[k].2.piBinders.1.length } := by
        rw [hentE, hokidO]
        have h' := kid_occ_grp (anc := (ns.getD (holeOwner ns par b i' - 1) default).anc) (us := (ns.getD (holeOwner ns par b i' - 1) default).key.lvls) (ds := (ns.getD (holeOwner ns par b i' - 1) default).key.ds)
          (hi := R.ctx.hiAt (ns.getD (holeOwner ns par b i' - 1) default).anc.length) hk
        rw [← hk_eq] at h'
        exact h'
      have hhE : h = (ns.getD (b - 1) default).occ.reverse.getD i' default := by
        rw [Nat.add_sub_cancel_left] at hh
        have hrev : (derStk R.ctx (ns.getD (b - 1) default)).reverse[i']? = (ns.getD (b - 1) default).occ.reverse[i']? := by
          simp only [derStk, List.reverse_append, List.reverse_reverse]
          rw [List.getElem?_append_left (by simpa using hi'a), hancO]
        rw [hrev] at hh
        rw [List.getD_eq_getElem?_getD, hh, Option.getD_some]
      rw [hhE, hent] at hlenH
      obtain ⟨-, hspT, hneT, hlenT, -⟩ := hread hPl _ _ hT.1 hT.2.1 hT.2.2.1 hT.2.2.2.1 hT.2.2.2.2
      rw [frFrame_lt hia, hTV] at hspT hneT
      have hfitT : FitsS ((nlDb mC DB ns (holeOwner ns par b i')).ids
          ((nlDb mC DB ns (holeOwner ns par b i')).names.idxOf (ns.getD (holeOwner ns par b i' - 1) default).grp[k].1)
          (nlψ (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) ns ψ (holeOwner ns par b i'))
          (nlFr mC R.ctx R.g.nP ns ψ xs (holeOwner ns par b i'))) (q.is bs₀) := by
        unfold LfpDatum.holeVal at hspT hneT
        exact fitsS_of_appList_lamTele _ _ _ (by rw [hlenT, hlenH]; exact hnI) hspT hneT
      have hkNo : (nlDb mC DB ns (holeOwner ns par b i')).k ≤
          (nlDb mC DB ns (holeOwner ns par b i')).N := (m₁.lfp_ok _ hBo.hD).1.kN
      have hn0 : ¬ R.ctx.hiAt 0 + i' < R.ctx.hiAt 0 := by omega
      refine ⟨holeOwner ns par b i', hqK, hRq, Or.inr (Or.inl ⟨R.ctx.hiAt 0 + i',
        ⟨by omega, by rw [← hancO]; exact hia⟩, ?_, ?_, hvisit hPl hia⟩)⟩
      · rw [hlenT, hlenH]; unfold nlArity; rw [ite_eq_right hn0, Nat.add_sub_cancel_left, hent]
      · refine ⟨?_, Nat.lt_succ_of_le hol, hdpo, hliveO, by rw [hmqv]; omega, by
          rw [hmqv]; exact hfitT, by rw [hmqv, hTV, LfpDatum.holeVal_app hfitT]⟩
        simp only [nlOwn, hn0, ite_false, Nat.add_sub_cancel_left]
        rw [hmqv, hent]
    · -- one of the node's own group holes: the node's own group
      have hia' : R.ctx.hiAt (ns.getD (b - 1) default).anc.length ≤ i := Nat.le_of_not_lt hia
      obtain ⟨hNg, hlvg, hPg⟩ := hgrpK hia'
      obtain ⟨k, rfl⟩ : ∃ k, i = R.ctx.hiAt (ns.getD (b - 1) default).anc.length + k :=
        ⟨i - R.ctx.hiAt (ns.getD (b - 1) default).anc.length, by omega⟩
      have hk : k < (ns.getD (b - 1) default).grp.length := by have := hiD; simp only [derHi] at this; omega
      rw [Nat.add_sub_cancel_left] at hNg
      have hNk : N = (ns.getD (b - 1) default).grp[k].1 := by
        rw [hNg, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
      obtain ⟨hgk, hgm⟩ := F.grp_member hk
      have hmoq : (genCi R.g R.rd (genRecIdx R.rd r.2.1)).member = none := by
        rw [genCi_member_iff R hqK, ← hN, hNk]
        exact hnm₁ _ hB.hD _ (hgm ▸ F.member_mem hgk)
      have hcq := hcont _ hqK hmoq
      have hnPq : (genCi R.g R.rd (genRecIdx R.rd r.2.1)).nPc = (nlDb mC DB ns b).nP :=
        hBlk.nP _ hgk _ _ (by rw [hgm, ← hNk, hN]; exact hcq)
      have hPl : P.length = (genCi R.g R.rd (genRecIdx R.rd r.2.1)).nPc := by
        rw [hPg, List.length_map, hB.hlenP, hnPq]
      obtain ⟨-, -, -, hCMq⟩ := hcond hPl
      have hRq : nlRel (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) R.ctx p₁ (p₁.formers.map (·.type))
          (genCls mC.M ψ R.g R.rd DB Dc mc cvc) (fun c => R.g.cls.getD (genClsOf R.rd c) default)
          ns xs (genRecIdx R.rd r.2.1) b :=
        ⟨hlq, Or.inr ⟨hb0, hbl, hmoq, by
          show (genCi R.g R.rd (genRecIdx R.rd r.2.1)).ind ∈ _
          rw [← hN, hNk]; exact List.mem_map_of_mem (List.getElem_mem hk), by
          rw [← hlvg, ← hPg]; exact hCMq⟩⟩
      have htieQ := nlRelS_tie (memTgt := fun c =>
        ((R.g.cls.getD (genClsOf R.rd c) default).member).getD 0) (G := fun _ _ => True) hcovC hF
        hcls hsel hfrT hqK hRq
      obtain ⟨hDq, -, hmq, -⟩ := genClsS_out (M := mC.M) (ψ := ψ) (DB := DB) (Dc := Dc) (mc := mc)
        (cvc := cvc) (g := R.g) (rd := R.rd) (c := genRecIdx R.rd r.2.1) hmoq
      have Tq := hcls _ hqK hmoq
      have hDqb : Dc (genRecIdx R.rd r.2.1) = nlDb mC DB ns b := hDq.symm.trans htieQ.1
      have hmqv : (genCls mC.M ψ R.g R.rd DB Dc mc cvc).m (genRecIdx R.rd r.2.1) =
          (nlDb mC DB ns b).names.idxOf (ns.getD (b - 1) default).grp[k].1 := by
        have h1 : (nlDb mC DB ns b).names.idxOf ((nlDb mC DB ns b).member
            (mc (genRecIdx R.rd r.2.1))) = mc (genRecIdx R.rd r.2.1) :=
          blk_idxOf_member hcovS hB.hD (by rw [← hDqb]; exact Tq.hmm)
        rw [hmq, ← h1]
        congr 1
        rw [← hDqb, Tq.hmem, ← hN, hNk]
      -- the hole's arity
      rw [show R.ctx.hiAt (ns.getD (b - 1) default).anc.length + k - R.ctx.hiAt 0 =
        (ns.getD (b - 1) default).anc.length + k by simp only [NestCtx.hiAt]; omega,
        derStk_rev_grp hk] at hh
      have hhk := Option.some.inj hh
      subst hhk
      obtain ⟨-, -, -, hnI, -⟩ := F.keyInst hoff₁ hk
      refine ⟨b, hqK, hRq, Or.inl ⟨rfl, fun G σ hσ hfit hidx Y hY hfY => ?_⟩⟩
      rw [hmc] at hfY
      obtain ⟨a1, a2, a3, a4, a5⟩ := hadm G σ hσ hfit hidx Y hY hfY
      obtain ⟨hx, hsp, hne, hlen, -⟩ := hread hPl σ Y a1 a2 a3 a4 a5
      rw [frFrame_hole hk] at hx hsp hne
      have hfitσ : FitsS ((nlDb mC DB ns b).ids ((nlDb mC DB ns b).names.idxOf (ns.getD (b - 1) default).grp[k].1)
          (keyLv (nlDb mC DB ns b) ψ (ns.getD (b - 1) default).key.lvls) (keyVals m₁.M ψ (ns.getD (b - 1) default).key.ds σ)) (q.is bs₀) := by
        unfold LfpDatum.holeVal at hsp hne
        exact fitsS_of_appList_lamTele _ _ _ (by rw [hlen, hlenH]; exact hnI) hsp hne
      rw [LfpDatum.holeVal_app hfitσ] at hx
      have hDqN : (genCls mC.M ψ R.g R.rd DB Dc mc cvc).D (genRecIdx R.rd r.2.1) =
          nlDb mC DB ns b := htieQ.1
      have hψqN : (genCls mC.M ψ R.g R.rd DB Dc mc cvc).ψ (genRecIdx R.rd r.2.1) =
          nlψ (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) ns ψ b := htieQ.2.1
      rw [TgtCls.tupOf, TgtCls.u, hDqN, hψqN, hmqv, ← hB.hψ]
      exact hx
  · -- a kid: the container instance's node, below the node
    have hnd' : nds[r.1]'hin = closeTelescope bs (derHi R.ctx (ns.getD (b - 1) default) + r.1) w := by
      rw [List.getElem?_eq_getElem hin] at hnd; exact Option.some.inj hnd
    obtain ⟨b', h0', hb', hK, hp'⟩ := hPP.2 b hb0 hbl _ hkid
    have hKocc : (ns.getD (b' - 1) default).occ = derStk R.ctx (ns.getD (b - 1) default) := by rw [hK]; rfl
    have hne' : (ns.getD (b' - 1) default).occ ≠ [] := by
      rw [hKocc]; intro h; have h2 := hSl; rw [h] at h2
      simp only [List.length_nil] at h2
      exact hne (List.eq_nil_of_length_eq_zero (by omega))
    obtain ⟨-, hlt', -⟩ := hPP.1 b' h0' hb' hne'
    rw [hp'] at hlt'
    have hkid' : (ns.getD (b' - 1) default) ∈ (ns.getD (b - 1) default).kids := by rw [hK]; exact hkid
    have huk := getD_mem_of_lt h0' hb'
    have hBk := hbr b' h0' hb'
    have hKds : (ns.getD (b' - 1) default).key.ds = w.getAppArgs.take (genCi R.g R.rd (genRecIdx R.rd r.2.1)).nPc := by
      rw [hK]; rfl
    have hKlv : (ns.getD (b' - 1) default).key.lvls = us := by rw [hK]; rfl
    have hKn : (ns.getD (b' - 1) default).key.cname = n := by rw [hK]; rfl
    -- the callee class at the kid
    have hRq : nlRel (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) R.ctx p₁ (p₁.formers.map (·.type))
        (genCls mC.M ψ R.g R.rd DB Dc mc cvc) (fun c => R.g.cls.getD (genClsOf R.rd c) default)
        ns xs (genRecIdx R.rd r.2.1) b' :=
      ⟨hlq, Or.inr ⟨h0', hb', hmoq, by
        show (genCi R.g R.rd (genRecIdx R.rd r.2.1)).ind ∈ _
        rw [← hnInd, ← hKn]; exact (hok _ huk).2.1, by
        rw [hKlv, hKds, hKocc]; exact hCM⟩⟩
    have htieQ := nlRelS_tie (memTgt := fun c =>
      ((R.g.cls.getD (genClsOf R.rd c) default).member).getD 0) (G := fun _ _ => True) hcovC hF
      hcls hsel hfrT hqK hRq
    obtain ⟨hDq, -, hmq, -⟩ := genClsS_out (M := mC.M) (ψ := ψ) (DB := DB) (Dc := Dc) (mc := mc)
      (cvc := cvc) (g := R.g) (rd := R.rd) (c := genRecIdx R.rd r.2.1) hmoq
    have Tq := hcls _ hqK hmoq
    have hDqk : Dc (genRecIdx R.rd r.2.1) = nlDb mC DB ns b' := hDq.symm.trans htieQ.1
    have hmmk : mc (genRecIdx R.rd r.2.1) < (nlDb mC DB ns b').k := hDqk ▸ Tq.hmm
    have hmemk : (nlDb mC DB ns b').member (mc (genRecIdx R.rd r.2.1)) = n := by
      rw [← hDqk, Tq.hmem, ← hnInd]
    have hliveK : nlLive mC R.ctx DB R.g.nP ns ψ xs b' := by
      have h' := hlq.2; unfold nlLive; rw [← htieQ.1, ← htieQ.2.1, ← htieQ.2.2]; exact h'
    have hplK := htv b' h0' (by omega) hliveK
    have hBlkK := hcovS.block _ hBk.hD
    -- the kid's frame
    obtain ⟨hfrK, -, -, -, -, -⟩ := hok _ huk
    cases hfrK with
    | frame hneK hhdK hhdCK hndK hinstK hblkK hgrpK' hctorsK hktyK hwalkK =>
    have FK : FrameAt m₁ R.ctx (ns.getD (b' - 1) default).anc (ns.getD (b' - 1) default).key.lvls (ns.getD (b' - 1) default).key.ds (ns.getD (b' - 1) default).grp (nlDb mC DB ns b') :=
      ⟨hcovS, hBk.hD, hBk.head, hBk.hul, hBk.hlenP, hBk.key, hndK, hinstK, hgrpK', hktyK⟩
    have hKsc : ∀ x ∈ (ns.getD (b' - 1) default).key.ds, Expr.WScoped (derHi R.ctx (ns.getD (b - 1) default)) x := by
      intro x hx; rw [hKds] at hx; rw [← hSTK]; exact hdsW x hx
    -- the frame's frame is the kid's valuation below the node's constructors' stack
    have hagK : ∀ (σ Y : Nat → V), ∀ l, l < derHi R.ctx (ns.getD (b - 1) default) →
        frFrame m₁ ψ (ns.getD (b - 1) default).key.lvls (ns.getD (b - 1) default).key.ds (ns.getD (b - 1) default).grp (nlDb mC DB ns b)
          (R.ctx.hiAt (ns.getD (b - 1) default).anc.length) σ Y l = kidVal mC R.ctx DB ns ψ xs b b' σ Y l := by
      intro σ Y l hl
      unfold kidVal
      by_cases h1 : l < R.ctx.hiAt (ns.getD (b - 1) default).anc.length
      · rw [frFrame_lt h1, ite_eq_left h1]
      · rw [ite_eq_right h1, ite_eq_left (by rw [hKocc, hSTK]; exact hl)]
        obtain ⟨k', rfl⟩ : ∃ k', l = R.ctx.hiAt (ns.getD (b - 1) default).anc.length + k' :=
          ⟨l - R.ctx.hiAt (ns.getD (b - 1) default).anc.length, by omega⟩
        have hk' : k' < (ns.getD (b - 1) default).grp.length := by simp only [derHi] at hl; omega
        have hent : ((ns.getD (b' - 1) default).occ.reverse.getD (R.ctx.hiAt (ns.getD (b - 1) default).anc.length + k' - R.ctx.hiAt 0)
            default).key.cname = (ns.getD (b - 1) default).grp[k'].1 := by
          simp only [hKocc]
          rw [show R.ctx.hiAt (ns.getD (b - 1) default).anc.length + k' - R.ctx.hiAt 0 = (ns.getD (b - 1) default).anc.length + k' by
            simp only [NestCtx.hiAt]; omega,
            List.getD_eq_getElem?_getD, derStk_rev_grp hk', Option.getD_some]
        rw [frFrame_hole hk', hent, hB.hψ, hB.hkp]
    -- the reading at one valuation
    have hreadK : ∀ (σ Y : Nat → V),
        (∀ v, v < R.ctx.nP → σ v = xs.getD v empty) →
        (∀ x ∈ (ns.getD (b - 1) default).key.ds, FvarsOk m₁.M ψ σ x ∧ WellDenoted m₁.M ψ σ ρ₀ x) →
        FitsS ((nlDb mC DB ns b).params (keyLv (nlDb mC DB ns b) ψ (ns.getD (b - 1) default).key.lvls))
          (keyVals m₁.M ψ (ns.getD (b - 1) default).key.ds σ) →
        InTupleSpace ((nlDb mC DB ns b).w (keyLv (nlDb mC DB ns b) ψ (ns.getD (b - 1) default).key.lvls))
          (nlDb mC DB ns b).N
          ((nlDb mC DB ns b).idx (keyLv (nlDb mC DB ns b) ψ (ns.getD (b - 1) default).key.lvls)
            (keyVals m₁.M ψ (ns.getD (b - 1) default).key.ds σ)) Y →
        FitsS ((nlDb mC DB ns b).fields (keyLv (nlDb mC DB ns b) ψ (ns.getD (b - 1) default).key.lvls) (mc c) j
          (keyVals m₁.M ψ (ns.getD (b - 1) default).key.ds σ)
          ((nlDb mC DB ns b).holes (keyLv (nlDb mC DB ns b) ψ (ns.getD (b - 1) default).key.lvls)
            (keyVals m₁.M ψ (ns.getD (b - 1) default).key.ds σ) Y)) fs →
        q.x bs₀ ∈ˢ SetTheory.app ((nlDb mC DB ns b').carrier
            (keyLv (nlDb mC DB ns b') ψ us)
            (keyVals m₁.M ψ (ns.getD (b' - 1) default).key.ds (kidVal mC R.ctx DB ns ψ xs b b' σ Y))
            (mc (genRecIdx R.rd r.2.1)))
          (ptAt ((nlDb mC DB ns b').u (mc (genRecIdx R.rd r.2.1))
            (keyLv (nlDb mC DB ns b') ψ us)) (mkTower (q.is bs₀))) ∧
        (∀ x ∈ (ns.getD (b' - 1) default).key.ds, FvarsOk m₁.M ψ (kidVal mC R.ctx DB ns ψ xs b b' σ Y) x) ∧
        FitsS ((nlDb mC DB ns b').params (keyLv (nlDb mC DB ns b') ψ us))
          (keyVals m₁.M ψ (ns.getD (b' - 1) default).key.ds (kidVal mC R.ctx DB ns ψ xs b b' σ Y)) := by
      intro σ Y hσP hgr hfit hY hfs
      obtain ⟨-, hmemF, -, -, hnest⟩ := derRead hoff₁ F ψ hmm hj hfc hcl hbcl hcr hty hsort htele
        hgr hfit hY hfs hr1 hin
      obtain ⟨Pi, hR, hPi⟩ := hnest bk hk
      obtain ⟨bs'', w'', n'', us'', nPc'', nI'', L'', cty'', grp'', anc'', kids'', hnd'', hfn'',
        -, hC'', hlen'', hinst'', hidxO, hdsO, -, -, hFs'', hFw'', -, hbsO, hv⟩ := hR
      obtain ⟨hval, hwd⟩ := hv _ hPi
      have hbsB'' : ∀ x ∈ bs'', x.looseBVarsBounded 0 = true := by
        intro x hx
        obtain ⟨m', hm', rfl⟩ := List.getElem_of_mem hx
        exact (hFs'' m' hm').2.1
      have hnf : ∀ a b, Expr.const n us ≠ .forallE a b := by intro a b h; cases h
      have hnf'' : ∀ a b, Expr.const n'' us'' ≠ .forallE a b := by intro a b h; cases h
      obtain ⟨hbb, hww⟩ := closeTelescope_erasedEq_inv bs bs'' _ w w''
        (fun x hx => (hHF.1 x hx).1) hHF.2 hbsB'' hFw''.2.1
        (ne_forallE_of_getAppFn hfn hnf) (ne_forallE_of_getAppFn hfn'' hnf'')
        (by rw [← hnd', hnd'']; exact Expr.ErasedEq.rfl _)
      have hhd := (erasedEq_getApp w w'' hww).1
      rw [hfn, hfn''] at hhd
      obtain ⟨rfl, rfl⟩ := hhd
      rw [hCq] at hC''
      obtain ⟨rfl, rfl⟩ : (genCi R.g R.rd (genRecIdx R.rd r.2.1)).nPc = nPc'' ∧
          (genCi R.g R.rd (genRecIdx R.rd r.2.1)).ctors = L'' := by simpa using hC''
      -- the parameters, exactly
      have hE := closeTelescope_eraseAbove_inv (d₀ := derHi R.ctx (ns.getD (b - 1) default)) bs bs'' _ w w''
        (Nat.le_add_right _ _) (fun x hx => (hHF.1 x hx).1) hHF.2 hbsB'' hFw''.2.1
        (ne_forallE_of_getAppFn hfn hnf) (ne_forallE_of_getAppFn hfn'' hnf'')
        (by rw [← eraseAbove_closeTelescope, ← eraseAbove_closeTelescope, ← hnd', hnd''])
      have htake : w''.getAppArgs.take (genCi R.g R.rd (genRecIdx R.rd r.2.1)).nPc =
          w.getAppArgs.take (genCi R.g R.rd (genRecIdx R.rd r.2.1)).nPc := by
        have h2 := congrArg (fun e => (Expr.getAppArgs e).take
          (genCi R.g R.rd (genRecIdx R.rd r.2.1)).nPc) hE
        simp only [eraseAbove_getAppArgs, ← List.map_take] at h2
        refine list_eq_of_map_eq h2.symm (fun x hx => eraseAbove_of_fvarsBelow ?_)
          (fun x hx => eraseAbove_of_fvarsBelow ?_)
        · rw [← hSTK]; exact (hdsO x hx).2.fvarsBelow
        · rw [← hSTK]; exact (hdsW x hx).fvarsBelow
      -- the generator's pieces are the walked ones moved
      have hxl' : xsO.length = bs''.length := by
        rw [ConLeche.Verify.openPisAtFvars_length _ hopW, ← hlenB, erasedEqs_len hbb]
      have hxE' := erasedEqs_trans hxE (erasedEqs_map₂ (fun h => h.substFvars) hbb)
      have hidx' := erasedEqs_trans hidx (erasedEqs_map₂ (fun h => h.substFvars)
        (erasedEqs_drop (genCi R.g R.rd (genRecIdx R.rd r.2.1)).nPc (erasedEqs_of_getApp hww)))
      rw [hnd''] at hndR
      obtain ⟨hbsR, hargsR⟩ := walkedPieces_rnf hndR
      obtain ⟨hT, hI⟩ := walkPieces_readL hM' (fun v hv => (hsFB v hv).1)
        (fun v hv => (hsFB v hv).2) (lo := R.ctx.nP)
        (hi := derHi R.ctx (ns.getD (b - 1) default)) (hσR σ Y hσP) hFs''
        (fun x hx => Expr.fvarsBelow_getAppArgs w'' hFw''.1.fvarsBelow _ (List.mem_of_mem_drop hx))
        (fun x hx => ⟨by rw [← hSTK]; exact hbsO x hx, hbsR x hx⟩)
        (fun x hx => ⟨by rw [← hSTK]; exact hidxO x hx, hargsR x (List.mem_of_mem_drop hx)⟩)
        hxl' hxE' hidx'
      have hfit' := (FitsS_of_heq (by simp [hxl']) hT bs₀).mp hqtele
      rw [hval] at hmemF
      have hmx := appList_mem _ hmemF hfit'
      rw [← hqx bs₀ hbs₀.length_eq] at hmx
      have hqi := (hqis bs₀).trans (hI bs₀ hfit'.length_eq)
      obtain ⟨hFv, hWD⟩ := hwd bs₀ hfit'
      have hw : w'' = Expr.mkAppN (.const ((nlDb mC DB ns b').member (mc (genRecIdx R.rd r.2.1)))
          us) ((ns.getD (b' - 1) default).key.ds ++ w''.getAppArgs.drop (genCi R.g R.rd (genRecIdx R.rd r.2.1)).nPc) := by
        rw [hmemk, hKds, ← htake, List.take_append_drop, ← hfn'', Expr.mkAppN_getApp]
      rw [hw] at hWD hmx hFv
      have hlenI : (w''.getAppArgs.drop (genCi R.g R.rd (genRecIdx R.rd r.2.1)).nPc).length =
          (nlDb mC DB ns b').nIdx (mc (genRecIdx R.rd r.2.1)) := by
        have hnI := hBlkK.nIdx _ hmmk _ us
          (w.getAppArgs.take (genCi R.g R.rd (genRecIdx R.rd r.2.1)).nPc) nI'' cty''
          (by rw [← hKds]; exact hBk.hlenP) (by rw [hmemk, ← htake]; exact hinst'')
        rw [List.length_drop, hlen'', ← hnI]; omega
      obtain ⟨hk1, -, hk3⟩ := contLeaf m₁ hBk.hD hmmk (hBlkK.lpsNodup _ hmmk)
        (by rw [← hKlv]; exact hBk.hul) hBk.hlenP hlenI hWD
      rw [hk3] at hmx
      -- the parameters read at the frame's frame, the kid's valuation
      have hτ : ∀ l, l < derHi R.ctx (ns.getD (b - 1) default) →
          setFs (setFs (frFrame m₁ ψ (ns.getD (b - 1) default).key.lvls (ns.getD (b - 1) default).key.ds (ns.getD (b - 1) default).grp (nlDb mC DB ns b)
            (R.ctx.hiAt (ns.getD (b - 1) default).anc.length) σ Y) (derHi R.ctx (ns.getD (b - 1) default)) (fs.take r.1))
            (derHi R.ctx (ns.getD (b - 1) default) + r.1) bs₀ l = kidVal mC R.ctx DB ns ψ xs b b' σ Y l := by
        intro l hl
        rw [setFs_lt _ (by omega), setFs_lt _ hl, hagK σ Y l hl]
      have hkv : keyVals m₁.M ψ (ns.getD (b' - 1) default).key.ds (setFs (setFs (frFrame m₁ ψ (ns.getD (b - 1) default).key.lvls (ns.getD (b - 1) default).key.ds
          (ns.getD (b - 1) default).grp (nlDb mC DB ns b) (R.ctx.hiAt (ns.getD (b - 1) default).anc.length) σ Y) (derHi R.ctx (ns.getD (b - 1) default))
          (fs.take r.1)) (derHi R.ctx (ns.getD (b - 1) default) + r.1) bs₀) =
          keyVals m₁.M ψ (ns.getD (b' - 1) default).key.ds (kidVal mC R.ctx DB ns ψ xs b b' σ Y) :=
        List.map_congr_left fun x hx => eval_congr_σ hτ ρ₀ (hKsc x hx).fvarsBelow
      rw [hkv, show keyVals m₁.M ψ (w''.getAppArgs.drop
        (genCi R.g R.rd (genRecIdx R.rd r.2.1)).nPc) _ = q.is bs₀ from hqi.symm] at hmx
      refine ⟨hmx, fun x hx => ?_, by rw [← hkv]; exact hk1⟩
      have hx' := hFv.of_subset (fun l hl => leaves_mkAppN_argS (List.mem_append_left _ hx) hl)
      exact FvarsOk.congr_σ hτ (hKsc x hx) hx'
    have hmqv : (genCls mC.M ψ R.g R.rd DB Dc mc cvc).m (genRecIdx R.rd r.2.1) =
        mc (genRecIdx R.rd r.2.1) := hmq
    have hDqN : (genCls mC.M ψ R.g R.rd DB Dc mc cvc).D (genRecIdx R.rd r.2.1) =
        nlDb mC DB ns b' := htieQ.1
    have hψqN : (genCls mC.M ψ R.g R.rd DB Dc mc cvc).ψ (genRecIdx R.rd r.2.1) =
        nlψ (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) ns ψ b' := htieQ.2.1
    have hψK : keyLv (nlDb mC DB ns b') ψ us = nlψ (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) ns ψ b' := by
      rw [← hKlv]; exact hBk.hψ
    refine ⟨b', hqK, hRq, Or.inr (Or.inr ⟨h0', hb', hp', hlt', hkid',
      fun G σ hσ hfit hidx Y hY hfY => ?_⟩)⟩
    rw [hmc] at hfY
    obtain ⟨a1, a2, a3, a4, a5⟩ := hadm G σ hσ hfit hidx Y hY hfY
    obtain ⟨hx, hFvK, hfK⟩ := hreadK σ Y a1 a2 a3 a4 a5
    -- N2 at the kid, at the kid's valuation cut to its frame stack and the true one
    have hag0 : ∀ l, l < R.ctx.hiAt (ns.getD (b' - 1) default).anc.length → (kidVal mC R.ctx DB ns ψ xs b b' σ Y) l = (fun l => if l < R.ctx.hiAt (ns.getD (b' - 1) default).anc.length then kidVal mC R.ctx DB ns ψ xs b b' σ Y l else nlVal mC R.ctx ns ψ xs b' l) l :=
      fun l hl => by simp only [ite_eq_left hl]
    have hkσ : keyVals m₁.M ψ (ns.getD (b' - 1) default).key.ds (fun l => if l < R.ctx.hiAt (ns.getD (b' - 1) default).anc.length then kidVal mC R.ctx DB ns ψ xs b b' σ Y l else nlVal mC R.ctx ns ψ xs b' l) = keyVals m₁.M ψ (ns.getD (b' - 1) default).key.ds (kidVal mC R.ctx DB ns ψ xs b b' σ Y) :=
      List.map_congr_left fun x hx => (eval_congr_σ hag0 ρ₀ (FK.key x hx).2.1.fvarsBelow).symm
    have hag : ∀ l, ¬ (R.ctx.nP ≤ l ∧ l < R.ctx.hiAt (ns.getD (b' - 1) default).anc.length) →
        (fun l => if l < R.ctx.hiAt (ns.getD (b' - 1) default).anc.length then kidVal mC R.ctx DB ns ψ xs b b' σ Y l else nlVal mC R.ctx ns ψ xs b' l) l = nlVal mC R.ctx ns ψ xs b' l := by
      intro l hl
      by_cases h : l < R.ctx.hiAt (ns.getD (b' - 1) default).anc.length
      · simp only [ite_eq_left h]
        have hlP : l < R.ctx.nP := Nat.lt_of_not_le fun h' => hl ⟨h', h⟩
        unfold kidVal
        rw [ite_eq_left (show l < R.ctx.hiAt (ns.getD (b - 1) default).anc.length by simp only [NestCtx.hiAt]; omega),
          a1 l hlP, nlValS_lt_nP mC R.ctx ns ψ xs b' hlP]
      · simp only [ite_eq_right h]
    have hpl : ∀ x ∈ (ns.getD (b' - 1) default).key.ds, FvarsOk m₁.M ψ (fun l => if l < R.ctx.hiAt (ns.getD (b' - 1) default).anc.length then kidVal mC R.ctx DB ns ψ xs b b' σ Y l else nlVal mC R.ctx ns ψ xs b' l) x :=
      fun x hx => FvarsOk.congr_σ hag0 (FK.key x hx).2.1 (hFvK x hx)
    have hplT : ∀ x ∈ (ns.getD (b' - 1) default).key.ds, FvarsOk m₁.M ψ (nlVal mC R.ctx ns ψ xs b') x :=
      (hBk.hann _).mp hplK
    have hk : FitsS ((nlDb mC DB ns b').params (keyLv (nlDb mC DB ns b') ψ (ns.getD (b' - 1) default).key.lvls))
        (keyVals m₁.M ψ (ns.getD (b' - 1) default).key.ds (fun l => if l < R.ctx.hiAt (ns.getD (b' - 1) default).anc.length then kidVal mC R.ctx DB ns ψ xs b b' σ Y l else nlVal mC R.ctx ns ψ xs b' l)) := by rw [hkσ, hKlv]; exact hfK
    have hk' : FitsS ((nlDb mC DB ns b').params (keyLv (nlDb mC DB ns b') ψ (ns.getD (b' - 1) default).key.lvls))
        (keyVals m₁.M ψ (ns.getD (b' - 1) default).key.ds (nlVal mC R.ctx ns ψ xs b')) := by
      rw [hBk.hψ, hBk.hkp, nlKeyS_val mC R.ctx R.g.nP ns ψ xs (by omega)]; exact hliveK
    have hidxK : ∀ c', c' < (nlDb mC DB ns b').N →
        (nlDb mC DB ns b').idx (nlψ (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) ns ψ b') (nlKey mC ns ψ b' (kidVal mC R.ctx DB ns ψ xs b b' σ Y)) c' =
          (nlDb mC DB ns b').idx (nlψ (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) ns ψ b') (nlFr mC R.ctx R.g.nP ns ψ xs b') c' := by
      intro c' hc'
      have h := FK.n2_idx hoff₁ hag (fun x hx => ⟨hpl x hx, FK.keyArgsWD hoff₁ hneK hpl x hx⟩)
        (fun x hx => ⟨hplT x hx, FK.keyArgsWD hoff₁ hneK hplT x hx⟩) hk hk'
        (show c' < (nlDb mC DB ns b').k by rw [← hBlkK.wid]; exact hc')
      rw [hkσ, hBk.hψ, hBk.hkp, hBk.hkp, nlKeyS_val mC R.ctx R.g.nP ns ψ xs (by omega)] at h
      exact h
    refine ⟨(hBk.hann _).mpr hFvK, by rw [← hBk.hψ, ← hBk.hkp, hKlv]; exact hfK, hidxK, ?_⟩
    rw [hmqv, TgtCls.tupOf, TgtCls.u, hDqN, hψqN, hmqv, ← hψK, ← hBk.hkp]
    exact hx

/-! ## At the run -/

theorem genOpenS_of : GenOpen V := by
  intro env env₁ block p p₁ isRec sortsss kinds nfs pos isorts nb out m hoff hcov hN hInd hAt
    hlps hClps hresM hresC hnd hndC hCtors hPos hsorts mC hagC hformC hctorC hLC hoffC hcovC R
  have hDB : (BlockData.ofRun m.M p₁ isorts).toLfp ∈ mC.lfpBlocks := by
    rw [hLC]; exact List.mem_cons_self
  obtain ⟨m₁, hag₁, hL₁, hoff₁, hcov₁⟩ :=
    blockFormers_agreeC m hoff hcov hInd hAt hlps hresM hnd isorts mC hagC hformC
  have hg := blockGenScoped m₁.wf mC.wf hInd hAt hlps hCtors hPos R
  have L := blockGenLink m hInd hAt hlps mC hagC hLC R hg
  have hC := genClsS_ok_run R mC hcovC hDB (fun c hc t hm => (L.mem c hc t hm).1)
  have hfindI : ∀ n cv caps,
      (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁).find? n = some (.indInfo cv caps) →
      env₁.find? n = some (.indInfo cv caps) :=
    fun _ _ _ h => ConLeche.Semantics.consBlockCtors_find?_indInfo h
  have O := genRun_outLink R mC hoffC hcovC (BlockData.ofRun m.M p₁ isorts).toLfp hfindI
  have hwOut := genRun_wOut R mC hoffC hcovC (BlockData.ofRun m.M p₁ isorts).toLfp hfindI
  have hfields := blockFields_run m hoff hcov hInd hAt hlps hClps hresM hresC hnd hndC hCtors
    hPos hsorts
  have hprop := blockPropFields_run m hoff hcov hInd hAt hlps hClps hresM hresC hnd hndC hCtors
    hPos hsorts
  have hmaj := genRun_majNames hInd hndC mC hcovC R
  have hwf := genRun_recsWF mC.wf R
  have B := blockGenRecords m hInd hAt hlps hndC mC hagC hcovC hLC R hg O hwf hwOut hfields hprop
  refine ⟨genOutDc mC _ R.g R.rd, genOutMc mC _ R.g R.rd, genOutCvc mC _ R.g R.rd, hC, ?_⟩
  have hdeclR := genRun_declRnf R mC B.memCtors O
  have h0 : 0 < p₁.k := R.hk
  have hF := blockFormer_facts hInd hAt hlps h0
  have hpl := genParamsLive_of R hg mC m.M hagC hF.1 hF.2.1 isorts
    (Dc := genOutDc mC (BlockData.ofRun m.M p₁ isorts).toLfp R.g R.rd)
    (mc := genOutMc mC (BlockData.ofRun m.M p₁ isorts).toLfp R.g R.rd)
    (cvc := genOutCvc mC (BlockData.ofRun m.M p₁ isorts).toLfp R.g R.rd)
  suffices hind : GenClassInd mC.M R.g R.rd out.length (genRunTys out)
      (BlockData.ofRun m.M p₁ isorts).toLfp _ _ _ hC from
      { rows :=
          { outLink := O
            majNames := hmaj
            pres := hind
            declRnf := hdeclR
            rules := genRun_rules R mC hC hoffC hg L B.memCtors B.licIn hwf B.own O hmaj hdeclR
              (genLpsSubS_ofRun m.M p₁ isorts) hpl hind }
        wOut := hwOut
        fields := hfields
        propFields := hprop }
  intro ψ xs hxs Q step u hu
  have ⟨i, hi, _⟩ := ConLeche.SetTheory.mem_unionSet.mp hu
  have hex := Nat.zero_lt_of_lt hi
  have hcls : ∀ c, c < out.length → (R.g.cls.getD (genClsOf R.rd c) default).member = none →
      TgtOutCls mC (R.g.cls.getD (genClsOf R.rd c) default)
        (genOutDc mC (BlockData.ofRun m.M p₁ isorts).toLfp R.g R.rd c)
        (genOutMc mC (BlockData.ofRun m.M p₁ isorts).toLfp R.g R.rd c)
        (genOutCvc mC (BlockData.ofRun m.M p₁ isorts).toLfp R.g R.rd c) :=
    fun c hc hm => (O c hc hm).1
  obtain ⟨ns, par, hok, hleaf, hF, hPP, hanc, hforest, hcoverR, hrec⟩ :=
    genNodeList_forest m₁.wf hInd hAt hlps hClps hCtors hPos mC hcovC R hg
  have hctx := (genRun_rootCtx R).1
  have hplace := genRun_nodePlaced_fit m hoff hcov hN hInd hAt hlps hresM hnd hCtors hPos isorts
    mC hagC hDB hoffC R ψ hxs hok hleaf hF
  have htv : ∀ b, 0 < b → b < ns.length + 1 →
      nlLive mC R.ctx (BlockData.ofRun m.M p₁ isorts).toLfp R.g.nP ns ψ xs b →
      NodeKeyPlaced mC.M ψ (ns.getD (b - 1) default) (nlVal mC R.ctx ns ψ xs b) :=
    fun b hb0 hbl _ => hplace _ (getD_mem_of_lt hb0 (by omega))
  have hfrT := genRun_nodeFrameTie_placed m hoff hcov hN hInd hAt hlps hresM hnd hCtors hPos mC
    hagC hoffC hcovC (BlockData.ofRun m.M p₁ isorts).toLfp
    (Dc := genOutDc mC (BlockData.ofRun m.M p₁ isorts).toLfp R.g R.rd)
    (mc := genOutMc mC (BlockData.ofRun m.M p₁ isorts).toLfp R.g R.rd)
    (cvc := genOutCvc mC (BlockData.ofRun m.M p₁ isorts).toLfp R.g R.rd) R
    hex ψ hxs hF hok hleaf hplace
  have hbr := nodeBridgeS_run m hN hInd hAt hlps hresM hnd hCtors hPos mC hLC hcovC m₁ hag₁ hL₁
    hcov₁ R ψ hok hleaf
  obtain ⟨-, -, hfind, hnames, -, -⟩ :=
    genRun_walkFacts hN hInd hAt hlps hresM hnd hCtors hPos mC m₁ R
  have hcovS : ContCover m₁ R.ctx := contCoverS_of (hnames ▸ hcov₁) hfind fun n hn hm => by
    have : R.ctx.names.contains n = true := List.elem_eq_true_of_mem hm
    rw [this] at hn; exact Bool.noConfusion hn
  have hmono := nodeMonoTyS_run m hoff hN hInd hAt hlps hresM hnd hCtors hPos mC hagC hLC hcovC
    m₁ hag₁ hL₁ hoff₁ hcov₁ R ψ hxs hok hleaf hF
  have henv₁ : ∀ n, (env.find? n).isSome = true → (env₁.find? n).isSome = true := by
    obtain ⟨-, -, -, -, -, he⟩ := blockInds_keeps hInd
    intro n hn
    rw [he, ConLeche.Semantics.consBlockInds_find?_of_ne fun cv hcv hcn => ?_]
    · exact hn
    obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp hcv
    have hfr := ConLeche.Semantics.checkBlockInds_fresh hInd ms.cvT (List.mem_map_of_mem hms)
    rw [(hAt ms hms).name, hcn] at hfr
    rw [hfr] at hn; exact nomatch hn
  have hagE : AgreeOn env m.M m₁.M := fun n hn => (hagC n hn).trans (hag₁ n (henv₁ n hn)).symm
  have hroot := genNodeLandRootOutS_run (par := par) m hoff hInd hAt hlps hClps hnd hCtors hPos m₁
    hagE hoff₁ hcov₁ mC hagC hDB R
    (genWalkSynOutS_run m hoff hcov hN hInd hAt hlps hClps hresM hnd hCtors hPos mC R) hcls
    (fun _ _ _ => rfl) (hctx ▸ hforest) (hctx ▸ hok) hxs (hctx ▸ hbr)
    (genRun_memberTrue m hInd hAt hlps mC hagC hDB R hg ψ hxs) (hctx ▸ htv)
  rw [← hctx] at hroot
  obtain ⟨-, -, -, hnm, -, he⟩ := blockInds_keeps hInd
  have hnd₁ : p₁.memberNames.Nodup := by rw [hnm]; exact hnd
  have hO1 := agreeOff_of_run hInd hAt hnd₁ m.wf m₁.wf m₁.laws.basis_pinned.natKinds hagE
  have hO2 := agreeOff_of_run hInd hAt hnd₁ m.wf m₁.wf m₁.laws.basis_pinned.natKinds hagC
  have hM : AgreeOff env₁ p₁.memberNames m₁.M mC.M := hO1.symm.trans hO2
  have hnm₁ : ∀ D ∈ m₁.lfpBlocks, ∀ n ∈ D.names, n ∉ p₁.memberNames := by
    intro D hD n hn hmn
    rw [hL₁] at hD
    obtain ⟨mm, hmm, rfl⟩ := lfp_mem_names hcov hD hn
    obtain ⟨cv, caps, hf⟩ := LfpCover.member_find hD hmm
    rw [hnm] at hmn
    obtain ⟨ms, hms, hmsn⟩ := List.mem_map.mp hmn
    have hfr := ConLeche.Semantics.checkBlockInds_fresh hInd ms.cvT (List.mem_map_of_mem hms)
    have hfr' : env.find? ms.cvT.name = none := hfr
    rw [hmsn, hf] at hfr'; exact nomatch hfr'
  obtain ⟨-, -, -, -, hctx, -⟩ := ConLeche.genRun_ctx R
  have hctxnP : R.ctx.nP = p₁.nP := by rw [hctx]; rfl
  have hctxR := (genRun_rootCtx R).1
  have hkN : p₁.memberNames.length ≤ (BlockData.ofRun m.M p₁ isorts).toLfp.N := by
    have h := (mC.lfp_ok _ hDB).1.kN
    have hk : (BlockData.ofRun m.M p₁ isorts).toLfp.k = p₁.k := rfl
    simpa [BlockShape.memberNames, hk, BlockShape.k] using h
  have hmemS : ∀ ms ∈ p₁.members, ∃ c, c < p₁.k ∧ blkMem p₁ c = ms := by
    intro ms hms
    obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hms
    exact ⟨c, hc, Option.some.inj ((blkMem_getElem? hc).symm.trans (List.getElem?_eq_getElem hc))⟩
  have hMc : ∀ ms ∈ p₁.members, ms.cvT.type.hasFvar = false := fun ms hms => by
    obtain ⟨c, hc, rfl⟩ := hmemS ms hms
    exact (blockFormer_facts hInd hAt hlps hc).2.1
  have hT : ∀ cv ∈ p₁.formers, ConLeche.ScB 0 cv.type := fun cv hcv => by
    obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp hcv
    obtain ⟨c, hc, rfl⟩ := hmemS ms hms
    exact ConLeche.ScB.of_closed (blockFormer_facts hInd hAt hlps hc).2.1
      (blockFormer_facts hInd hAt hlps hc).2.2.1 0
  have hct : ∀ ctorList ∈ p₁.memberCtors, ∀ c ∈ ctorList, ConLeche.ScB 0 c.1.type :=
    fun ctorList hL ct hct => by
      obtain ⟨c, j, hc, hj, rfl⟩ := memberCtors_blkCtor hL hct
      have h := ConLeche.checkConstantVal_typeWF (ctorRun_at hCtors hc hj).1
      exact ConLeche.ScB.of_closed h.1 h.2.2.2 0
  have hTbl := ConLeche.genRun_tbl_scoped R m₁.wf mC.wf hMc hT hct
    (ConLeche.checkBlockPositivity_nfScoped m₁.wf hMc hT hct hPos)
  have hcB : ConLeche.NestCtxOk R.ctx ∧ ConLeche.NestCtxB R.ctx := by
    rw [hctx]; exact ConLeche.nestCtx_ok_of_envWF m₁.wf p₁ R.ctx.params hMc
  have hcont : ∀ c, c < out.length → (genCi R.g R.rd c).member = none →
      ConLeche.nestContainer R.ctx (genCi R.g R.rd c).ind =
        some ((genCi R.g R.rd c).nPc, (genCi R.g R.rd c).ctors) :=
    fun c hc hm => genRun_cont hCtors R hfind hc hm
  have hsyn : ∀ t ∈ ns, GenWalkDerSyn R t := fun t ht =>
    genWalkDerSynS_of m₁.wf R hg hTbl hcB.1 hcB.2 hF.par hcont (hok t ht) (hF.sc t ht) (hrec t ht)
  have hres := genRun_nodeRes hN hInd hAt hlps hresM hnd hCtors hPos mC m₁ R hok hleaf
  have hnIdx : ∀ t, t < R.ctx.names.length →
      R.ctx.nIdxs.getD t 0 = (BlockData.ofRun m.M p₁ isorts).toLfp.nIdx t := by
    intro t ht
    rw [hnames] at ht
    have htk : t < p₁.k := by simpa [BlockShape.memberNames, BlockShape.k] using ht
    rw [hctxR, rootCtx_nIdx p₁ env₁ htk]
    rfl
  have htrue : ∀ m', m' < R.ctx.names.length →
      nodeVal mC.M ψ R.ctx [] xs (R.ctx.nP + m')
        = (BlockData.ofRun m.M p₁ isorts).toLfp.holeVal ψ (xs.take R.g.nP)
          ((BlockData.ofRun m.M p₁ isorts).toLfp.carrier ψ (xs.take R.g.nP)) m' := by
    rw [hctxR]; exact genRun_memberTrue m hInd hAt hlps mC hagC hDB R hg ψ hxs
  have hwalk := genWalkDerS_of hnd₁ m₁ hoff₁ mC hcovC hM hDB hkN R hg hctxnP hnames hcovS hnm₁ hcont
    hcls (fun _ _ _ => rfl) hok hsyn
    (fun t ht ctors hc x hx crest ks nds cur ts' hcr htele nd hnd =>
      (((hres t ht).2 ctors hc x hx crest ks nds cur ts' hcr htele).2.2 nd hnd).2)
    hF hPP hanc (fun t ht k hk => (hok t ht).2.2.1 k hk) hxs hfrT hbr hnIdx htrue
    (fun b hb0 hbl _ => hplace _ (getD_mem_of_lt hb0 (by omega)))
  have hder := genNodeLandDerS_of hcovC hF hcls (fun _ _ _ => rfl) hfrT hPP hanc
    (fun t ht k hk => (hok t ht).2.2.1 k hk)
    (fun b h0 hb => nodeGrpHolesS_of hoff₁ hcovS hDB hF hok hanc h0 hb (hbr b h0 hb)
      (htv b h0 (by omega)) _)
    hwalk
  have hland := genNodeFieldLandS_run m hoff hcov hN hInd hAt hlps hClps hresM hnd hCtors hPos mC hagC R hC
    hg L O B.memCtors hmaj hxs (genNodeFieldLandRestS_of hroot hder)
  let own := nlOwn mC (BlockData.ofRun m.M p₁ isorts).toLfp R.ctx ns par
  let call := (genFamOf mC.M R.g R.rd out.length (genRunTys out) ψ _ (hC ψ)).call xs
  have ⟨P, hp⟩ := tgtNodePresS_of_list (call := call) hcovC hDB hF (hC ψ) hcls
    (fun _ _ _ => rfl)
    (tgtNodeDynS_of_calls own hDB hmono htv fun c b hc hr t j fs ht hf _ _ _ _ ht' _ h => by
      have ⟨q, hq, bs, hbs, hv⟩ := h
      obtain ⟨rfl, rfl, rfl⟩ := ConLeche.SetTheory.tagged_inj hv
      exact hland c b hc hr t j fs ht hf q hq bs hbs (TgtCls.live_of_mem_Is ht') ht')
    hfrT (nodeListCoverS_of_reached hcoverR)
  exact classInd_of_pres P hp Q step u hu

end Main

end ConLeche.Model
