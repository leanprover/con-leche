module

public import ConLeche.Verify.Inductives.PositivityInv
public import ConLeche.Verify.Inductives.PosDerivInv
import ConLeche.Verify.Inductives.DirectInv
public import ConLeche.Verify.Inductives.BlockIx
import ConLeche.Verify.Inductives.NestNfScope
import ConLeche.Verify.Inductives.NestScope
import ConLeche.Verify.Inductives.ReplaceApps
public import ConLeche.Verify.IndFrame
public import ConLeche.Verify.InferLeaves
import ConLeche.Verify.Inductives.BlockRunView
public import ConLeche.Verify.Inductives.BlockInv
import ConLeche.Verify.BridgeWfImp

public section

/-!
# The positivity run's root walk, syntactically (task NOTERM, L5 Block install, lane A)

The model-free half of the block install's accessibility (`BlockAcc.lean`): what the positivity
stage's run (`PositivityRun`, `DeclBlockRun` conjunct 4) leaves of every member constructor, as
syntax.

* **the root walk's pieces as functions of the shape** (`rootFvs`, `rootCtx`, `rootHoles`,
  `rootCrest`): the head former's telescope opened at the canonical variables, the walk's
  context, the member holes and each constructor's walked crest — so the other lanes' facts about
  the crest name it;
* **the run, derived** (`checkBlockPositivity_derivS`, the old `checkBlockPositivity_derivM`):
  every stored constructor's crest is the root crest and is derived (`MemberCtorD`), with the
  run's kinds and normal form and the stage's other checks;
* **the crest is framed** at the walk's depth (`rootCrest_frame`);
* **U4 on the opened normal form** (`u4_nestOccAt`, from `BlockAccRun.lean`), with the opening
  lemmas it reads (`openPisAtFvars_leaf_free` and its helpers, moved here verbatim from the old
  `StructEntryKit.lean`/`DeclaredShapes.lean`, which go in L7).
-/

namespace ConLeche.Model
open ConLeche.Verify

open ConLeche (Env Expr Name Level ConstantInfo ConstantVal CheckM NestCtx NestState
  NestFieldKind BlockShape instPisWith nestHoles openPisAtFvars pureOps)

namespace AccSyn

/-! ## Opening an unused binder (verbatim from `StructEntryKit.lean`) -/

/-- Instantiating a variable-free term above an index leaves the
lower indices' occurrences alone. -/
theorem hasLooseBVar_instantiate1_lt {v : Expr} (hv : ∀ i, v.hasLooseBVar i = false) :
    ∀ (e : Expr) (i k : Nat), i < k →
      (e.instantiate1 v k).hasLooseBVar i = e.hasLooseBVar i := by
  intro e
  induction e with
  | bvar j =>
    intro i k hik
    simp only [Expr.instantiate1]
    split
    · next hj =>
      subst hj
      rw [hv]
      simp only [Expr.hasLooseBVar]
      exact (beq_eq_false_iff_ne.mpr (by omega)).symm
    · split
      · next hj hj' =>
        simp only [Expr.hasLooseBVar]
        rw [beq_eq_false_iff_ne.mpr (show i ≠ j - 1 from by omega),
          beq_eq_false_iff_ne.mpr (show i ≠ j from by omega)]
      · rfl
  | fvar _ _ => intros; rfl
  | sort _ => intros; rfl
  | const _ _ => intros; rfl
  | lit _ => intros; rfl
  | app f a ihf iha =>
    intro i k hik
    simp only [Expr.instantiate1, Expr.hasLooseBVar, ihf i k hik, iha i k hik]
  | lam ty b ihty ihb =>
    intro i k hik
    simp only [Expr.instantiate1, Expr.hasLooseBVar, ihty i k hik, ihb (i + 1) (k + 1) (by omega)]
  | forallE ty b ihty ihb =>
    intro i k hik
    simp only [Expr.instantiate1, Expr.hasLooseBVar, ihty i k hik, ihb (i + 1) (k + 1) (by omega)]
  | letE t v' b iht ihv ihb =>
    intro i k hik
    simp only [Expr.instantiate1, Expr.hasLooseBVar, iht i k hik, ihv i k hik,
      ihb (i + 1) (k + 1) (by omega)]
  | proj _ _ e ihe =>
    intro i k hik
    simp only [Expr.instantiate1, Expr.hasLooseBVar, ihe i k hik]

/-- Instantiating an absent variable introduces no leaf. -/
theorem fvarLeaves_instantiate1_of_not_hasLooseBVar :
    ∀ (e v : Expr) (k : Nat), e.hasLooseBVar k = false →
      ∀ l, l ∈ (e.instantiate1 v k).fvarLeaves → l ∈ e.fvarLeaves := by
  intro e
  induction e with
  | bvar j =>
    intro v k hk l hl
    simp only [Expr.hasLooseBVar, beq_eq_false_iff_ne, ne_eq] at hk
    simp only [Expr.instantiate1] at hl
    rw [ite_eq_right (Ne.symm hk)] at hl
    split at hl <;> simp [Expr.fvarLeaves] at hl
  | fvar _ _ => intro v k _ l hl; exact hl
  | sort _ => intro v k _ l hl; exact hl
  | const _ _ => intro v k _ l hl; exact hl
  | lit _ => intro v k _ l hl; exact hl
  | app f a ihf iha =>
    intro v k hk l hl
    simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at hk
    simp only [Expr.instantiate1, Expr.fvarLeaves, List.mem_append] at hl ⊢
    rcases hl with hl | hl
    · exact Or.inl (ihf v k hk.1 l hl)
    · exact Or.inr (iha v k hk.2 l hl)
  | lam ty b ihty ihb =>
    intro v k hk l hl
    simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at hk
    simp only [Expr.instantiate1, Expr.fvarLeaves, List.mem_append] at hl ⊢
    rcases hl with hl | hl
    · exact Or.inl (ihty v k hk.1 l hl)
    · exact Or.inr (ihb v (k + 1) hk.2 l hl)
  | forallE ty b ihty ihb =>
    intro v k hk l hl
    simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at hk
    simp only [Expr.instantiate1, Expr.fvarLeaves, List.mem_append] at hl ⊢
    rcases hl with hl | hl
    · exact Or.inl (ihty v k hk.1 l hl)
    · exact Or.inr (ihb v (k + 1) hk.2 l hl)
  | letE t v' b iht ihv ihb =>
    intro v k hk l hl
    simp only [Expr.hasLooseBVar, Bool.or_eq_false_iff] at hk
    simp only [Expr.instantiate1, Expr.fvarLeaves, List.mem_append] at hl ⊢
    rcases hl with (hl | hl) | hl
    · exact Or.inl (Or.inl (iht v k hk.1.1 l hl))
    · exact Or.inl (Or.inr (ihv v k hk.1.2 l hl))
    · exact Or.inr (ihb v (k + 1) hk.2 l hl)
  | proj _ _ e ihe =>
    intro v k hk l hl
    simp only [Expr.hasLooseBVar] at hk
    simp only [Expr.instantiate1, Expr.fvarLeaves] at hl ⊢
    exact ihe v k hk l hl

theorem fvar_hasLooseBVar (idx : Nat) (ty : Expr) (i : Nat) :
    (Expr.fvar idx ty).hasLooseBVar i = false := rfl

/-- **An unused binder is absent from the opening.**  If the telescope
after binder `m` does not mention it, no later opener's annotation and
not the opened body carries the `m`-th opener as a leaf. -/
theorem openPisAtFvars_leaf_free :
    ∀ (n : Nat) {e : Expr} {d : Nat} {fvs : List Expr} {o : Expr} (m : Nat)
      {bs : List Expr} {rest : Expr},
      openPisAtFvars n e d = some (fvs, o) → m < n →
      e.stripPis (m + 1) = some (bs, rest) → rest.hasLooseBVar 0 = false →
      (∀ l ∈ e.fvarLeaves, l.1 ≠ d + m) →
      (∀ k, m < k → ∀ x, fvs[k]? = some x → ∀ l ∈ x.fvarLeaves, l.1 ≠ d + m) ∧
      (∀ l ∈ o.fvarLeaves, l.1 ≠ d + m)
  | 0, _, _, _, _, m, _, _, _, hm, _, _, _ => absurd hm (Nat.not_lt_zero m)
  | n + 1, e, d, fvs, o, m, bs, rest, hop, hm, hst, hfree, hleaves => by
    match e, hop, hst with
    | .forallE dom body, hop, hst =>
      simp only [openPisAtFvars] at hop
      split at hop
      · next fvs' o' hop' =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hop
        obtain ⟨rfl, rfl⟩ := hop
        -- the openers' leaves are the term's or openers
        have hopen := openPisAtFvars_leaves n hop'
        have hidx := openPisAtFvars_index n _ (d + 1) hop'
        cases m with
        | zero =>
          -- `rest` is the body: the opener at `d` is never substituted
          simp only [Expr.stripPis, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hst
          obtain ⟨-, rfl⟩ := hst
          have hsub : ∀ l, l ∈ (body.instantiate1 (.fvar d dom)).fvarLeaves →
              l ∈ body.fvarLeaves :=
            fun l hl => fvarLeaves_instantiate1_of_not_hasLooseBVar body _ 0 hfree l hl
          have hbody : ∀ l ∈ body.fvarLeaves, l.1 ≠ d + 0 := by
            intro l hl
            exact hleaves l (by simp only [Expr.fvarLeaves, List.mem_append]; exact Or.inr hl)
          have key : ∀ l, (l ∈ o'.fvarLeaves ∨ ∃ x ∈ fvs', l ∈ x.fvarLeaves) → l.1 ≠ d + 0 := by
            intro l hl
            rcases hopen l hl with h | h
            · exact hbody l (hsub l h)
            · obtain ⟨q, hq⟩ := List.getElem?_of_mem h
              obtain ⟨ty', heq⟩ := hidx q _ hq
              have : l.1 = d + 1 + q := by
                have := congrArg (fun e => match e with | .fvar i _ => i | _ => 0) heq
                simpa using this
              omega
          refine ⟨?_, fun l hl => key l (Or.inl hl)⟩
          intro k hk x hx l hl
          cases k with
          | zero => exact absurd hk (Nat.lt_irrefl _)
          | succ k =>
            simp only [List.getElem?_cons_succ] at hx
            exact key l (Or.inr ⟨x, List.mem_of_getElem? hx, hl⟩)
        | succ m =>
          -- `rest` is below the head binder: strip it off the instantiated body
          simp only [Expr.stripPis, Option.map_eq_some_iff] at hst
          obtain ⟨⟨bs', rest'⟩, hst', heq⟩ := hst
          simp only [Prod.mk.injEq] at heq
          obtain ⟨-, rfl⟩ := heq
          have hsome := Expr.stripPis_instantiate1_isSome (v := .fvar d dom) (m + 1) (e := body) 0
            (by rw [hst']; rfl)
          obtain ⟨⟨bs'', rest''⟩, hst''⟩ := Option.isSome_iff_exists.mp hsome
          obtain ⟨hr, -⟩ := Expr.stripPis_instantiate1_eq (v := .fvar d dom) (m + 1) 0 hst' hst''
          rw [Nat.zero_add] at hr
          have hfree' : rest''.hasLooseBVar 0 = false := by
            rw [hr, hasLooseBVar_instantiate1_lt (fvar_hasLooseBVar d dom) rest' 0 (m + 1)
              (by omega)]
            exact hfree
          have hleaves' : ∀ l ∈ (body.instantiate1 (.fvar d dom)).fvarLeaves,
              l.1 ≠ d + 1 + m := by
            intro l hl
            rcases Expr.fvarLeaves_instantiate1 body 0 hl with hl | hl
            · exact fun h => hleaves l (by simp only [Expr.fvarLeaves, List.mem_append]; exact Or.inr hl)
                (by rw [h]; omega)
            · simp only [Expr.fvarLeaves, List.mem_cons] at hl
              rcases hl with rfl | hl
              · omega
              · exact fun h => hleaves l
                  (by simp only [Expr.fvarLeaves, List.mem_append]; exact Or.inl hl) (by rw [h]; omega)
          obtain ⟨h1, h2⟩ := openPisAtFvars_leaf_free n m hop' (by omega) hst'' hfree' hleaves'
          refine ⟨?_, fun l hl => by have := h2 l hl; omega⟩
          intro k hk x hx l hl
          cases k with
          | zero => exact absurd hk (Nat.not_lt_zero _)
          | succ k =>
            simp only [List.getElem?_cons_succ] at hx
            have := h1 k (by omega) x hx l hl
            omega
      · exact nomatch hop
    | .bvar _, hop, _ | .fvar _ _, hop, _ | .sort _, hop, _ | .const _ _, hop, _
    | .app _ _, hop, _ | .lam _ _, hop, _ | .letE _ _ _, hop, _ | .lit _, hop, _
    | .proj _ _ _, hop, _ =>
      simp [openPisAtFvars] at hop

/-- A telescope opening `n` binders strips every shorter prefix (verbatim from
`DeclaredShapes.lean`). -/
theorem stripPis_of_openPis :
    ∀ (n : Nat) {e : Expr} {d : Nat} {fvs : List Expr} {body : Expr},
      openPisAtFvars n e d = some (fvs, body) → ∀ j, j ≤ n → (e.stripPis j).isSome = true
  | _, e, _, _, _, _, 0, _ => by simp [Expr.stripPis]
  | 0, _, _, _, _, _, _ + 1, hj => absurd hj (by omega)
  | n + 1, e, d, fvs, body, h, j + 1, hj => by
    cases e with
    | forallE t b =>
      simp only [openPisAtFvars] at h
      split at h
      · rename_i fvs' o hop
        simp only [Expr.stripPis, Option.isSome_map]
        exact Verify.stripPis_instantiate1_fvar_isSome_rev (e := b) j 0 (stripPis_of_openPis n hop j (by omega))
      · exact nomatch h
    | _ => simp [openPisAtFvars] at h

/-- A crest at a key of variables is bvar-closed when the stored type is (verbatim from
`BlockPosRun.lean`). -/
theorem looseBVarsBounded_nestCrest {names : List Name} {us : List Level}
    {ds holes : List Expr} {cty crest : Expr} (hb : cty.looseBVarsBounded 0 = true)
    (hds : ∀ x ∈ ds ++ holes, ∃ i ty, x = .fvar i ty)
    (h : ConLeche.nestCrest names us ds holes cty = some crest) :
    crest.looseBVarsBounded 0 = true := by
  unfold ConLeche.nestCrest at h
  obtain ⟨A, hA, rfl⟩ := Option.map_eq_some_iff.mp h
  unfold ConLeche.nestCanonCrest at hA
  obtain ⟨e0, he, rfl⟩ := Option.map_eq_some_iff.mp hA
  refine looseBVarsBounded_replaceFVars (fun i r hr => ?_) _ 0
    (Expr.looseBVarsBounded_replaceApps (fun c us' r hr => ?_) _ 0
      (looseBVarsBounded_instPisWith (fun x hx => ?_) hb he))
  · unfold ConLeche.nestKeyMap at hr
    have hmem : r ∈ ds ++ holes := by
      split at hr
      · exact List.mem_append_left _ (List.mem_of_getElem? hr)
      · exact List.mem_append_right _ (List.mem_of_getElem? hr)
    obtain ⟨i, ty, rfl⟩ := hds r hmem
    rfl
  · obtain ⟨m, -, -, -, rfl⟩ := ConLeche.nestCanonSub_some hr
    rfl
  · simp only [ConLeche.nestPhs, List.mem_map, List.mem_range] at hx
    obtain ⟨i, -, rfl⟩ := hx
    rfl

end AccSyn

/-! ## The root walk's pieces -/

/-- **The head former's telescope opened at the canonical variables** `0 ..< nP`. -/
@[expose] def rootOpen (p : BlockShape) : Option (List Expr × Expr) :=
  openPisAtFvars p.nP (blkMem p 0).cvT.type 0

/-- The canonical parameter variables. -/
@[expose] def rootFvs (p : BlockShape) : List Expr := ((rootOpen p).map (·.1)).getD []

/-- **The walk's context** at an environment's lookups. -/
@[expose] def rootCtx (p : BlockShape) (env : Env) : NestCtx := p.nestCtx (rootFvs p) env.find?

/-- The member holes. -/
@[expose] def rootHoles (p : BlockShape) (env : Env) : List Expr :=
  (nestHoles (rootCtx p env)).getD []

/-- **The root walk's crest** of constructor `j` of member `c`: its stored type at the block's
levels, the parameters at the canonical variables, every member application at its hole. -/
@[expose] def rootCrest (p : BlockShape) (env : Env) (c j : Nat) : Expr :=
  (ConLeche.nestCrest (rootCtx p env).names (p.lps.map .param) (rootFvs p) (rootHoles p env)
    (blkCtor p c j).1.type).getD default

theorem rootCtx_names (p : BlockShape) (env : Env) : (rootCtx p env).names = p.memberNames := rfl
theorem rootCtx_nP (p : BlockShape) (env : Env) : (rootCtx p env).nP = p.nP := rfl
theorem rootCtx_nIdxs (p : BlockShape) (env : Env) : (rootCtx p env).nIdxs = p.nIdxs := rfl
theorem rootCtx_sort (p : BlockShape) (env : Env) : (rootCtx p env).sort = p.resSort := rfl
theorem rootCtx_find (p : BlockShape) (env : Env) : (rootCtx p env).find? = env.find? := rfl

/-- **The walk's first hole-free level** is past the parameters and the member holes. -/
theorem rootCtx_hiAt (p : BlockShape) (env : Env) : (rootCtx p env).hiAt 0 = p.nP + p.k := by
  simp [NestCtx.hiAt, rootCtx, BlockShape.nestCtx, BlockShape.memberNames, BlockShape.k]

/-- A member's index count in the walk's context. -/
theorem rootCtx_nIdx (p : BlockShape) (env : Env) {t : Nat} (ht : t < p.k) :
    (rootCtx p env).nIdxs.getD t 0 = (blkMem p t).nIdx := by
  simp only [rootCtx, BlockShape.nestCtx, BlockShape.nIdxs, blkMem, List.getD_eq_getElem?_getD,
    List.getElem?_map]
  rw [List.getElem?_eq_getElem ht]
  rfl

/-- The member constructors, positionally. -/
theorem memberCtors_getElem? {p : BlockShape} {c : Nat} {cs : List (ConstantVal × Nat)}
    (h : p.memberCtors[c]? = some cs) : c < p.k ∧ cs = (blkMem p c).ctors := by
  simp only [BlockShape.memberCtors, List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨ms, hms, rfl⟩ := h
  have hc := (List.getElem?_eq_some_iff.mp hms).1
  refine ⟨hc, ?_⟩
  simp only [blkMem, List.getD_eq_getElem?_getD, hms, Option.getD_some]

/-! ## The run, derived -/

/-- **The positivity stage, derived, at the formers' environment** (the old
`checkBlockPositivity_derivM`, positionally at the root walk's pieces): every stored
constructor's crest is the root crest and is derived, with the run's kinds and normal form, and
the stage's other checks (`checkBlockPositivity_inv_gen`: the crest typed, the normal form's
level parameters and fields' sorts, the canonical crest member-free, the node table). -/
theorem checkBlockPositivity_derivS {env : Env} (hwf : ConLeche.EnvWF env)
    {p : BlockShape}
    {kinds : List (List (List NestFieldKind))} {nfs : List (List Expr)}
    {pos : ConLeche.NestState}
    (hrun : ConLeche.PositivityRun (pureOps .verified) env env.find? p kinds nfs pos)
    (hT : ∀ ms ∈ p.members, ms.cvT.type.hasFvar = false)
    (hcl : ∀ c, c < p.k → ∀ j, j < (blkMem p c).ctors.length →
      (blkCtor p c j).1.type.hasFvar = false)
    (hlpsC : ∀ c, c < p.k → ∀ j, j < (blkMem p c).ctors.length →
      (blkCtor p c j).1.levelParams = p.lps) :
    (∃ rest, rootOpen p = some (rootFvs p, rest)) ∧
      nestHoles (rootCtx p env) = some (rootHoles p env) ∧
      (∀ c, c < p.k → ∀ j, j < (blkMem p c).ctors.length → ∃ ts,
        ConLeche.nestCrest (rootCtx p env).names (p.lps.map .param) (rootFvs p) (rootHoles p env)
            (blkCtor p c j).1.type = some (rootCrest p env c j) ∧
          ConLeche.MemberCtorD (pureOps .verified) env (rootCtx p env)
            (blkCtor p c j).2 (rootCrest p env c j) ((kinds.getD c []).getD j [])
            ((nfs.getD c []).getD j default) ts ∧
          (∃ ty u, (pureOps .verified).inferType env ((rootCtx p env).hiAt 0)
              (rootCrest p env c j) = .ok ty ∧
            (pureOps .verified).ensureSort env ((rootCtx p env).hiAt 0) ty = .ok u) ∧
          ((nfs.getD c []).getD j default).allLevelParamsDefined p.lps = true ∧
          (∃ xq sorts, openPisAtFvars (blkCtor p c j).2 ((nfs.getD c []).getD j default)
              ((rootCtx p env).hiAt 0) = some xq ∧
            ConLeche.FieldSorts .verified env
              (Level.isEquiv p.resSort .zero == some true) false p.resSort
              ((rootCtx p env).hiAt 0) xq.1 [] (blkCtor p c j).2 sorts) ∧
          (∃ A, ConLeche.nestCanonCrest (rootCtx p env).names (p.lps.map .param) p.nP
              (blkCtor p c j).1.type = some A ∧ A.nestOcc (rootCtx p env).names 0 0 = false) ∧
          ConLeche.TreeRec (pureOps .verified) env (rootCtx p env) pos.ctorNfs.toList ts) ∧
      ConLeche.CtorsRecRoot (pureOps .verified) env (rootCtx p env) (rootHoles p env)
        pos.ctorNfs.toList p.memberCtors := by
  have hcl' : ∀ (c : Nat) (cs : List (ConstantVal × Nat)), p.memberCtors[c]? = some cs →
      ∀ (j : Nat) (ctor : ConstantVal × Nat), cs[j]? = some ctor → ctor.1.type.hasFvar = false := by
    intro c cs hc j ctor hj
    obtain ⟨hck, rfl⟩ := memberCtors_getElem? hc
    have hjl := (List.getElem?_eq_some_iff.mp hj).1
    rw [blkCtor_getElem? hjl] at hj
    obtain rfl := Option.some.inj hj
    exact hcl c hck j hjl
  have hlps' : ∀ (c : Nat) (cs : List (ConstantVal × Nat)), p.memberCtors[c]? = some cs →
      ∀ ctor ∈ cs, ctor.1.levelParams = p.lps := by
    intro c cs hc ctor hmem
    obtain ⟨hck, rfl⟩ := memberCtors_getElem? hc
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hmem
    have hjl := (List.getElem?_eq_some_iff.mp hj).1
    rw [blkCtor_getElem? hjl] at hj
    obtain rfl := Option.some.inj hj
    exact hlpsC c hck j hjl
  obtain ⟨cvTa0, fvsP, rest, holes, h1, h2, h3, h⟩ :=
    ConLeche.checkBlockPositivity_deriv (fun dep e w hw hws => ConLeche.whnf_WScoped hwf hw hws)
      hrun
  obtain ⟨cvTa0', fvsP', rest', holes', h1', h2', h3', hall⟩ :=
    ConLeche.checkBlockPositivity_inv_gen hrun hlps'
  rw [h1] at h1'
  obtain rfl := Option.some.inj h1'
  rw [h2] at h2'
  obtain ⟨rfl, rfl⟩ : fvsP = fvsP' ∧ rest = rest' := by simpa using h2'
  rw [h3] at h3'
  obtain rfl := Option.some.inj h3'
  -- the head former is member 0's
  have hcv0 : cvTa0 = (blkMem p 0).cvT := by
    simp only [BlockShape.formers, List.head?_map, Option.map_eq_some_iff] at h1
    obtain ⟨ms, hms, rfl⟩ := h1
    simp only [blkMem, List.getD_eq_getElem?_getD, ← List.head?_eq_getElem?, hms,
      Option.getD_some]
  subst hcv0
  have hro : rootOpen p = some (fvsP, rest) := h2
  have hfv : rootFvs p = fvsP := by simp [rootFvs, hro]
  have hctx : rootCtx p env = p.nestCtx fvsP env.find? := by rw [rootCtx, hfv]
  have hho : rootHoles p env = holes := by simp [rootHoles, hctx, h3]
  have hpar : ∀ x ∈ fvsP, Expr.WScoped ((p.nestCtx fvsP env.find?).hiAt 0) x := by
    intro x hx
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hx
    have hw := (ConLeche.openPisAtFvars_WScoped p.nP (blkMem p 0).cvT.type 0 h2
      (Expr.WScoped.of_not_hasFvar (by
        have : (blkMem p 0) ∈ p.members := by
          simp only [BlockShape.formers, List.head?_map, Option.map_eq_some_iff] at h1
          obtain ⟨ms, hms, -⟩ := h1
          simp only [blkMem, List.getD_eq_getElem?_getD, ← List.head?_eq_getElem?, hms,
            Option.getD_some]
          exact List.mem_of_mem_head? hms
        exact hT _ this))).1 x hx
    obtain ⟨ty, rfl⟩ := ConLeche.openPisAtFvars_index _ _ _ h2 i _ hi
    have hilt : i < p.nP := by
      rw [← ConLeche.Verify.openPisAtFvars_length _ h2]; exact (List.getElem?_eq_some_iff.mp hi).1
    simp only [Expr.WScoped] at hw ⊢
    exact ⟨by simp only [NestCtx.hiAt, BlockShape.nestCtx]; omega, hw.2⟩
  obtain ⟨hmem, hroot, -⟩ := h
    (ConLeche.nestCtx_ok_of_envWF hwf p fvsP hT).1 hpar hcl' hlps'
  refine ⟨⟨rest, by rw [hfv]; exact hro⟩, by rw [hho, hctx]; exact h3, fun c hc j hj => ?_,
    by rw [hctx, hho]; exact hroot⟩
  obtain ⟨crest, ks, ts, hcr, hd, hks, htr⟩ := hmem c _ (memberCtors_blk hc) j _ (blkCtor_getElem? hj)
  obtain ⟨crest', tyN, hcr', hnf, hty, hlp, hsorts, hocc⟩ :=
    hall c _ (memberCtors_blk hc) j _ (blkCtor_getElem? hj)
  rw [hcr] at hcr'
  obtain rfl := Option.some.inj hcr'
  subst hnf
  obtain ⟨xq, hxq, hS⟩ := hsorts
  obtain ⟨sorts, hS⟩ := ConLeche.checkStructFieldSortsI_inv hS
  have hrc : rootCrest p env c j = crest := by
    simp only [rootCrest, hctx, hfv, hho]; rw [hcr]; rfl
  rw [hrc, hctx, hfv, hho, hks]
  exact ⟨ts, hcr, hd, hty, hlp, ⟨xq, sorts, hxq, hS⟩, hocc, htr⟩

/-! ## The crest is framed -/

/-- **The root crest is framed at the walk's depth**: scoped past the member holes, bvar-closed,
its leaves' annotations bvar-closed (the leaves are the canonical parameters' and the holes'). -/
theorem rootCrest_frame {env : Env} {p : BlockShape}
    (hT : ∀ ms ∈ p.members, ms.cvT.type.hasFvar = false)
    (hTb : ∀ ms ∈ p.members, ms.cvT.type.looseBVarsBounded 0 = true)
    (hro : ∃ rest, rootOpen p = some (rootFvs p, rest))
    (hho : nestHoles (rootCtx p env) = some (rootHoles p env))
    {c j : Nat} (hc : c < p.k) (hcl : (blkCtor p c j).1.type.hasFvar = false)
    (hcb : (blkCtor p c j).1.type.looseBVarsBounded 0 = true)
    (hcr : ConLeche.nestCrest (rootCtx p env).names (p.lps.map .param) (rootFvs p)
      (rootHoles p env) (blkCtor p c j).1.type = some (rootCrest p env c j)) :
    Expr.WScoped ((rootCtx p env).hiAt 0) (rootCrest p env c j) ∧
      (rootCrest p env c j).looseBVarsBounded 0 = true ∧
      Expr.LeavesBounded (rootCrest p env c j) := by
  obtain ⟨rest, hop⟩ := hro
  have hmem : ∀ t, t < p.k → blkMem p t ∈ p.members := by
    intro t ht
    simp only [blkMem, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem ht]
    exact List.getElem_mem ht
  have h0 := hmem 0 (by omega)
  have hF0 := hT _ h0
  have hfvW : ∀ x ∈ rootFvs p, Expr.WScoped p.nP x := by
    have := (ConLeche.openPisAtFvars_WScoped _ _ 0 hop (Expr.WScoped.of_not_hasFvar hF0)).1
    simpa using this
  have hfvB := (ConLeche.Verify.openPisAtFvars_bounded _ hop (hTb _ h0)).2
  have hfvL : ∀ x ∈ rootFvs p, ∀ l ∈ x.fvarLeaves, Expr.fvar l.1 l.2 ∈ rootFvs p := by
    intro x hx l hl
    refine (ConLeche.Verify.openPisAtFvars_leaves _ hop l (Or.inr ⟨x, hx, hl⟩)).resolve_left ?_
    rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar hF0]; simp
  have hfvI : ∀ x ∈ rootFvs p, ∃ i ty, x = .fvar i ty := by
    intro x hx
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hx
    obtain ⟨ty, rfl⟩ := ConLeche.openPisAtFvars_index _ _ _ hop i x hi
    exact ⟨_, _, rfl⟩
  -- a canonical parameter's leaves are bvar-closed
  have hkeyF : ∀ x ∈ rootFvs p, ∀ l ∈ x.fvarLeaves, l.2.looseBVarsBounded 0 = true := by
    intro x hx l hl
    exact hfvB _ (hfvL x hx l hl)
  -- the holes
  have hhole : ∀ x ∈ rootHoles p env, ∃ i ty, x = .fvar (p.nP + i) ty ∧ i < p.k ∧
      Expr.WScoped (p.nP + i) ty ∧ ty.looseBVarsBounded 0 = true ∧
      ∀ l ∈ ty.fvarLeaves, ∃ a ∈ rootFvs p, l ∈ a.fvarLeaves := by
    intro x hx
    obtain ⟨i, cv, ty, hcv, hty, rfl⟩ := ConLeche.nestHoles_mem hho x hx
    simp only [rootCtx, BlockShape.nestCtx, List.getElem?_map, Option.map_eq_some_iff] at hcv
    obtain ⟨ms, hms, rfl⟩ := hcv
    have hi : i < p.k := (List.getElem?_eq_some_iff.mp hms).1
    have hmsm : ms ∈ p.members := List.mem_of_getElem? hms
    refine ⟨i, ty, rfl, hi, ?_, ?_, fun l hl => ?_⟩
    · exact ConLeche.wscoped_instPisWith (fun a ha => (hfvW a ha).mono (by omega))
        (Expr.WScoped.of_not_hasFvar (hT ms hmsm)) hty
    · exact ConLeche.looseBVarsBounded_instPisWith (fun a ha => by
        obtain ⟨i, ty, rfl⟩ := hfvI a ha; rfl) (hTb ms hmsm) hty
    · rcases ConLeche.fvarLeaves_instPisWith hty l hl with h | h
      · rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar (hT ms hmsm)] at h; cases h
      · exact h
  have hhi : (rootCtx p env).hiAt 0 = p.nP + p.k := rootCtx_hiAt p env
  have hlen : (rootCtx p env).names.length ≤ (rootHoles p env).length := by
    exact Nat.le_of_eq (ConLeche.nestHoles_length hho).symm
  refine ⟨?_, ?_, fun l hl => ?_⟩
  · rw [hhi]
    refine ConLeche.WScoped_nestCrest hcl hlen (fun x hx => ?_) hcr
    rcases List.mem_append.mp hx with hx | hx
    · exact (hfvW x hx).mono (by omega)
    · obtain ⟨i, ty, rfl, hi, hw, -, -⟩ := hhole x hx
      simp only [Expr.WScoped]
      exact ⟨by omega, hw⟩
  · refine AccSyn.looseBVarsBounded_nestCrest hcb (fun x hx => ?_) hcr
    rcases List.mem_append.mp hx with hx | hx
    · exact hfvI x hx
    · obtain ⟨i, ty, rfl, -⟩ := hhole x hx
      exact ⟨_, _, rfl⟩
  · obtain ⟨a, ha, hl'⟩ := ConLeche.fvarLeaves_nestCrest hcl hlen hcr l hl
    rcases List.mem_append.mp ha with ha | ha
    · exact hkeyF a ha l hl'
    · obtain ⟨i, ty, rfl, -, -, hb, hlv⟩ := hhole a ha
      simp only [Expr.fvarLeaves, List.mem_cons] at hl'
      rcases hl' with rfl | hl'
      · exact hb
      · obtain ⟨a', ha', hl''⟩ := hlv l hl'
        exact hkeyF a' ha' l hl''

/-! ## The run's root premises -/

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

/-- **What the run gives of the member constructors' syntax** (`RootRun`), at the formers'
environment. -/
theorem rootRunS_of {env env₁ : Env} {p p₁ : BlockShape} {isRec : Bool}
    {sortsss : List (List (List Level))} {kinds : List (List (List NestFieldKind))}
    {nfs : List (List Expr)} {pos : ConLeche.NestState} (hwf₁ : ConLeche.EnvWF env₁)
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms)
    (hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps)
    (hClps : ∀ c ∈ p.allCtors, c.1.levelParams = p.lps)
    (hCtors : ConLeche.BlockCtorsRun .verified env₁ env₁ p₁ p₁.members sortsss)
    (hPos : ConLeche.PositivityRun (pureOps .verified) env₁ env₁.find? p₁ kinds nfs pos) :
    RootRun env₁ p₁ kinds nfs pos := by
  obtain ⟨hm, -, hlpsEq, -, -, -⟩ := blockInds_keeps hInd
  have hallC : p₁.allCtors = p.allCtors := by unfold BlockShape.allCtors; rw [hm]
  have hmem : ∀ ms ∈ p₁.members, ∃ c, c < p₁.k ∧ blkMem p₁ c = ms := by
    intro ms hms
    obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hms
    exact ⟨c, hc, Option.some.inj ((blkMem_getElem? hc).symm.trans (List.getElem?_eq_getElem hc))⟩
  refine ⟨hwf₁, hPos, fun ms hms => ?_, fun ms hms => ?_, fun c hc j hj => ?_, fun c hc j hj => ?_,
    fun c hc j hj => ?_⟩
  · obtain ⟨c, hc, rfl⟩ := hmem ms hms
    exact (blockFormer_facts hInd hAt hlps hc).2.1
  · obtain ⟨c, hc, rfl⟩ := hmem ms hms
    exact (blockFormer_facts hInd hAt hlps hc).2.2.1
  · exact (ConLeche.checkConstantVal_typeWF (ctorRun_at hCtors hc hj).1).1
  · exact (ConLeche.checkConstantVal_typeWF (ctorRun_at hCtors hc hj).1).2.2.2
  · rw [hlpsEq]; exact hClps _ (hallC ▸ blkCtor_mem_allCtors hc hj)

end ConLeche.Model
