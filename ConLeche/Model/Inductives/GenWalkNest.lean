module

public import ConLeche.Model.Inductives.GenWalkRec

public section

/-!
# A container field's walk, read at its frames (task NOTERM, Gen bulk, the container arm)

The container twin of `GenWalkRec.lean`, by induction on the positivity derivation, never on
the run: a field of kind `nested` has a walked normal form `closeTelescope bs dep w` of hole-free
framed domains over a leaf `w = C.{us} args` headed by a container constant `C` (no member), whose
parameters `args.take nPc` are scoped below the frames' holes and whose indices are hole-free;
the field's derivation lists the container's node (`node prog anc ⟨C, us, args.take nPc⟩ grp _`,
`C` in its group: `contNew`'s group head, `contHit`'s member); and the field's INPUT `e` reads, at
every frame of a set `P` where `e` is a placed, graded type, as `piTele` of the opened domains of
the leaf's value, the leaf placed and a graded type along every fit of the domains
(`FieldRead`, `posD_fieldRead`).

Along a telescope walk (`FieldTele`, `FieldTele.of_walk`) every container field has this reading
under the earlier input domains opened at their levels, its node among the telescope's trees,
and `readField` reads field `pre.length` at a frame extended by a fit `pre` of the earlier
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

/-! ## 3. At the root crest -/

/-- **A container field of a member constructor, read at the root crest** (`RootReads` and the
root walk's telescope derivation): the walked field's syntax and the container's node among the
walk's trees, and at every hole tuple and fitting fields the datum's `i`-th field set is
`piTele` of the walked field's opened domains of the walked leaf's value, the leaf placed and a
graded type along every fit. -/
theorem rootFieldNest_read {M₁ : Name → List Nat → V} {p : ConLeche.BlockShape} {env₁ : Env}
    {d : BlockData V} {ψ : Name → Nat} {ps : List V} {c j : Nat}
    (h : RootReads M₁ p env₁ d ψ ps c j) (hred : RedSound M₁ ψ env₁)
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
  have ht := readField hred htele (by simpa using hfr) h.dom hin
  rw [Nat.add_zero, ← hd] at ht
  have ⟨k, Q, heq, hQ, hr⟩ := ht
  obtain rfl := Option.some.inj (hk.symm.trans heq)
  have ⟨trees, nf, hs, hnd, hread⟩ := hr (by simp)
  cases hread with
  | @mk bs w _ _ hl hFs hFw hok hbs hv =>
    cases hl with
    | member hk => simp at hk
    | @nested _ n us nPc nI L cty grp anc kids hfn hnm hC hlen hnI hidx hds hgrp hnode =>
      refine ⟨bs, w, n, us, nPc, nI, L, cty, grp, anc, kids, hnd, hfn, hnm, hC, hlen, hnI,
        hidx, hds, hgrp, hs _ hnode, hFs, hFw, hok, hbs, fun X hX fs hfs => ?_⟩
      rw [rootReads_teleNth h hX hfs hi]
      exact hv _ (hQ _ (rootReads_openFits h hX hst hfs hi))

end ConLeche.Model
