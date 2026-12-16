module

public import ConLeche.Model.Inductives.ContLeaf
public import ConLeche.Model.Inductives.PosDerivAcc
import ConLeche.Model.Env.BlockLfpMono
import ConLeche.SetModel.DefTactic

public section

/-!
# A container frame's carriers are accessible, on values (task NOTERM, L5 Cont)

The value form of `ContAccFrame.lean`'s `FrameAccOut`/`FrameCtorAcc`/`frameAccOut_of` and of
`ContAcc.lean`'s leaf (`accConcl_of_frameAccOut`), cache-hit transport (`frameAccOut_unextend`)
and of `BlockLfpMono`'s container growth (`carrier_le_on_group'`):

* **the key's parameters are read at the enclosing frame** (`kp σ`, e.g. `keyVals M φ ds`); a
  frame of the relation FITS the recorded block when they fit its parameter telescope
  (`KeyFitS`, `fitRel`).  No depth, no `dropV`, no `keyFrame`: the frames are level-indexed;
* **a frame's accessibility** (`FrameAccOut`): a bound of the level reading only the
  parameters, and every group member's carrier at the key's values accessible along the
  enclosing relation, with admissible enclosing items;
* **one constructor's accessibility** (`FrameCtorAcc`): every fit of a group constructor at a
  group tuple mixed into the carrier, at an index tuple of its component, has a support — enclosing items or occurrences in the group
  tuple (`SetModel/Access.lean`'s `ItemIn`) — carrying it to every related frame and tuple;
* **the frame from its constructors** (`frameAccOutS_of`): `lfpP_acc_group` (the least tuple of
  the group operator is accessible in the parameter) at the parameter = the enclosing frame;
* **the leaf** (`accConclS_of_frameAccOut`): a container instance graded at the frames of a hole
  relation is accessible there (`AccConcl`), with the frame's bound;
* **transport** (`FrameAccOut.comap`): along a frame map preserving the relation, the key's
  values and the held items (a cache hit's truncation of the frame holes, `truncS`);
* **monotonicity from accessibility** (`FrameAccOut.famLe`, `hwalk_of_frameCtorAcc`): where
  every admissible item held at one frame is held at the other, the carrier grows, and the
  container constructors' hole fits move along (`LfpClause.carrier_le_on_group'`'s `hwalk`) —
  no separate monotone induction (`posD_mono` is not ported, Overnight decision 1).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS TeleEq towerSet mkTower ptAt ptAt_mkTower_mem)
open ConLeche (Env Expr Name Level NestCtx NestHole ρ₀)

universe w

variable {V : Type w} [SetTheory V]

/-! ## The vocabulary -/

section Defs

variable (D : LfpDatum V) (ψ : Name → Nat) (kp : (Nat → V) → List V)

/-- **A frame fits the recorded block**: the key's parameter values fit its telescope. -/
@[expose] def KeyFitS (σ : Nat → V) : Prop := FitsS (D.params ψ) (kp σ)

/-- **A relation at the pairs fitting the block.** -/
@[expose] def fitRel (R : FrameRel V) : FrameRel V :=
  fun σ σ' => R σ σ' ∧ KeyFitS D ψ kp σ ∧ KeyFitS D ψ kp σ'

/-- **A frame's accessibility** (see the module docstring). -/
@[expose] def FrameAccOut (w : Nat) (Q : Nat → Nat → Prop) (nP : Nat) (R₀ : FrameRel V)
    (G : Nat → Prop) : Prop :=
  ∃ A : (Nat → V) → V, (∀ σ, SmallAt w (A σ)) ∧ InvOnF (fun l => l < nP) A ∧
    (∀ dep, DefBound dep A) ∧
    ∀ c, G c → ∀ σ σ₀, R₀ σ σ₀ → ∀ t, t ∈ˢ D.idx ψ (kp σ) c →
      ∀ x, x ∈ˢ SetTheory.app (D.carrier ψ (kp σ) c) t →
        ∃ (B g : V), B ⊆ˢ A σ ∧
          (∃ S : V, g ∈ˢ piSet B (fun _ => S)) ∧
          (∀ b, b ∈ˢ B → ∃ i vs y, app g b = occEncItem i vs y ∧ Q i vs.length ∧
            y ∈ˢ appList (σ i) vs ∧ NoPtPrefix (σ i) vs) ∧
          ∀ σ', R₀ σ σ' → (∀ b, b ∈ˢ B → HoldsEncF σ' (app g b)) →
            x ∈ˢ SetTheory.app (D.carrier ψ (kp σ') c) t

/-- **A source support item of a frame constructor**: an admissible non-`pt` item held at the
enclosing frame, or an occurrence in the group tuple. -/
@[expose] def GrpItem (Q : Nat → Nat → Prop) (G : Nat → Prop) (σ Y : Nat → V) (item : V) :
    Prop :=
  ItemIn D.N G (fun o => AdmItem Q o ∧ HoldsNonPtF σ o) (D.idx ψ (kp σ)) Y item

/-- **A target support item of a frame constructor**: an admissible item held at the enclosing
frame, or an occurrence in the group tuple. -/
@[expose] def GrpItemEnc (Q : Nat → Nat → Prop) (G : Nat → Prop) (σ' Y' : Nat → V)
    (item : V) : Prop :=
  ItemIn D.N G (fun o => AdmItem Q o ∧ HoldsEncF σ' o) (D.idx ψ (kp σ')) Y' item

/-- **One frame constructor's accessibility** (see the module docstring). -/
@[expose] def FrameCtorAcc (w : Nat) (Q : Nat → Nat → Prop) (nP : Nat) (R₀ : FrameRel V)
    (G : Nat → Prop) (g j : Nat) : Prop :=
  ∃ TB : (Nat → V) → V, (∀ σ, SmallAt w (TB σ)) ∧ InvOnF (fun l => l < nP) TB ∧
    (∀ dep, DefBound dep TB) ∧
    ∀ σ σ₀ Y, R₀ σ σ₀ → InTupleSpace (D.w ψ) D.N (D.idx ψ (kp σ)) Y →
      ∀ t, t ∈ˢ D.idx ψ (kp σ) g →
        ∀ fs, D.HFits ψ (kp σ) (mixT G (D.carrier ψ (kp σ)) Y) t g j fs →
          ∃ (B g' : V), B ⊆ˢ TB σ ∧
            (∃ S : V, g' ∈ˢ piSet B (fun _ => S)) ∧
            (∀ b, b ∈ˢ B → GrpItem D ψ kp Q G σ Y (app g' b)) ∧
            ∀ σ' Y', R₀ σ σ' → InTupleSpace (D.w ψ) D.N (D.idx ψ (kp σ')) Y' →
              (∀ b, b ∈ˢ B → GrpItemEnc D ψ kp Q G σ' Y' (app g' b)) →
              D.HFits ψ (kp σ') (mixT G (D.carrier ψ (kp σ')) Y') t g j fs

/-- **One frame constructor's accessibility, at every index tuple** (`FrameCtorAcc` without
the index tuple's membership: the walked constructor's support does not read it, and the
node kit's `trans` has none). -/
@[expose] def FrameCtorAccT (w : Nat) (Q : Nat → Nat → Prop) (nP : Nat) (R₀ : FrameRel V)
    (G : Nat → Prop) (g j : Nat) : Prop :=
  ∃ TB : (Nat → V) → V, (∀ σ, SmallAt w (TB σ)) ∧ InvOnF (fun l => l < nP) TB ∧
    (∀ dep, DefBound dep TB) ∧
    ∀ σ σ₀ Y, R₀ σ σ₀ → InTupleSpace (D.w ψ) D.N (D.idx ψ (kp σ)) Y →
      ∀ t fs, D.HFits ψ (kp σ) (mixT G (D.carrier ψ (kp σ)) Y) t g j fs →
        ∃ (B g' : V), B ⊆ˢ TB σ ∧
          (∃ S : V, g' ∈ˢ piSet B (fun _ => S)) ∧
          (∀ b, b ∈ˢ B → GrpItem D ψ kp Q G σ Y (app g' b)) ∧
          ∀ σ' Y', R₀ σ σ' → InTupleSpace (D.w ψ) D.N (D.idx ψ (kp σ')) Y' →
            (∀ b, b ∈ˢ B → GrpItemEnc D ψ kp Q G σ' Y' (app g' b)) →
            D.HFits ψ (kp σ') (mixT G (D.carrier ψ (kp σ')) Y') t g j fs

end Defs

variable {D : LfpDatum V} {ψ : Name → Nat} {kp : (Nat → V) → List V}

theorem FrameCtorAccT.toS {w : Nat} {Q : Nat → Nat → Prop} {nP : Nat} {R₀ : FrameRel V}
    {G : Nat → Prop} {g j : Nat} (h : FrameCtorAccT D ψ kp w Q nP R₀ G g j) :
    FrameCtorAcc D ψ kp w Q nP R₀ G g j :=
  let ⟨TB, h1, h2, h3, h4⟩ := h
  ⟨TB, h1, h2, h3, fun σ σ₀ Y hr hY t _ fs hf => h4 σ σ₀ Y hr hY t fs hf⟩

/-! ## The frame from its constructors -/

private noncomputable def finUnionF (f : Nat → V) : Nat → V
  | 0 => empty
  | n + 1 => binUnion (finUnionF f n) (f n)

private theorem subset_finUnionF {f : Nat → V} : ∀ {n i : Nat}, i < n → f i ⊆ˢ finUnionF f n
  | 0, _, h => absurd h (by omega)
  | n + 1, i, h => by
    intro x hx
    show x ∈ˢ binUnion (finUnionF f n) (f n)
    by_cases hin : i = n
    · subst hin; exact mem_binUnion.mpr (Or.inr hx)
    · exact mem_binUnion.mpr (Or.inl (subset_finUnionF (by omega) x hx))

private theorem finUnionF_mem {w' : Nat} (hw : w' ≠ 0) {f : Nat → V} :
    ∀ {n : Nat}, (∀ i, i < n → f i ∈ˢ (tg w' : V)) → finUnionF f n ∈ˢ (tg w' : V)
  | 0, _ => empty_mem_tg w'
  | n + 1, h => (tg_isGrothendieck hw).binUnion_mem
      (finUnionF_mem hw fun i hi => h i (by omega)) (h n (by omega))

private theorem DefFun.finUnionF_apply {k : Nat} :
    ∀ (n : Nat) {f : Nat → (Fin k → V) → V}, (∀ i, i < n → DefFun k (f i)) →
      DefFun k fun env => finUnionF (fun i => f i env) n
  | 0, _, _ => by unfold finUnionF; exact DefFun.empty
  | n + 1, f, hf => by
    unfold finUnionF
    exact DefFun.binUnion_apply (DefFun.finUnionF_apply n fun i hi => hf i (by omega))
      (hf n (by omega))

set_option maxHeartbeats 800000 in
-- one `lfpP_acc_group` at the enclosing frame, its five obligations unfolded
/-- **The frame's accessibility from its constructors'** (the old `frameAccOut_of`): the group
operator mixed into the carrier (`mixT`) is jointly accessible in the enclosing frame and the
group's components (`AccJointG`, from the constructors' supports through the clause's `fibre`),
so its least tuple — the carrier on the group (`lfpTuple_mixT`) — is accessible in the enclosing
frame (`lfpP_acc_group`); the bound is the paths over the constructors' bounds. -/
theorem frameAccOutS_of {M : Name → List Nat → V} (h : LfpClause M D) {w : Nat}
    {Q : Nat → Nat → Prop} {nP : Nat} {R₀ : FrameRel V} {G : Nat → Prop}
    (hQfin : FinQ Q) (hRdef : ∃ dep, R₀.Def dep)
    (hkp : ∀ {m : Nat} {σs : (Fin m → V) → Nat → V},
      DefFrame m σs → DefList m D.nP fun env => kp (σs env))
    (hGk : ∀ c, G c → c < D.N) (hfit : ∀ σ σ', R₀ σ σ' → KeyFitS D ψ kp σ)
    (hrrefl : ∀ σ σ', R₀ σ σ' → R₀ σ' σ')
    (hIs : ∀ σ σ', R₀ σ σ' → ∀ m, G m → D.idx ψ (kp σ) m = D.idx ψ (kp σ') m)
    (hper : ∀ g j, G g → j < D.nctors g → FrameCtorAcc D ψ kp w Q nP R₀ G g j) :
    FrameAccOut D ψ kp w Q nP R₀ G := by
  classical
  obtain ⟨qs, hqs⟩ := hQfin
  obtain ⟨dep, hR₀_def⟩ := hRdef
  -- the constructors' bounds, as functions
  let TBt : Nat → Nat → (Nat → V) → V := fun g j =>
    if hgj : G g ∧ j < D.nctors g then Classical.choose (hper g j hgj.1 hgj.2) else fun _ => empty
  have hTB : ∀ g j (hG : G g) (hj : j < D.nctors g),
      (∀ σ, SmallAt w (TBt g j σ)) ∧ InvOnF (fun l => l < nP) (TBt g j) ∧
      (∀ dep', DefBound dep' (TBt g j)) ∧
      ∀ σ σ₀ Y, R₀ σ σ₀ → InTupleSpace (D.w ψ) D.N (D.idx ψ (kp σ)) Y →
        ∀ t, t ∈ˢ D.idx ψ (kp σ) g → ∀ fs,
          D.HFits ψ (kp σ) (mixT G (D.carrier ψ (kp σ)) Y) t g j fs →
          ∃ (B g' : V), B ⊆ˢ TBt g j σ ∧
            (∃ S : V, g' ∈ˢ piSet B (fun _ => S)) ∧
            (∀ b, b ∈ˢ B → GrpItem D ψ kp Q G σ Y (app g' b)) ∧
            ∀ σ' Y', R₀ σ σ' → InTupleSpace (D.w ψ) D.N (D.idx ψ (kp σ')) Y' →
              (∀ b, b ∈ˢ B → GrpItemEnc D ψ kp Q G σ' Y' (app g' b)) →
              D.HFits ψ (kp σ') (mixT G (D.carrier ψ (kp σ')) Y') t g j fs := by
    intro g j hG hj
    have e : TBt g j = Classical.choose (hper g j hG hj) := by
      simp only [TBt, dite_eq_left (show G g ∧ j < D.nctors g from ⟨hG, hj⟩)]
    rw [e]
    exact Classical.choose_spec (hper g j hG hj)
  have hTBsz : ∀ g j σ, SmallAt w (TBt g j σ) := by
    intro g j σ hw
    by_cases hgj : G g ∧ j < D.nctors g
    · exact (hTB g j hgj.1 hgj.2).1 σ hw
    · simp only [TBt, dite_eq_right hgj]; exact empty_mem_tg w
  have hTBinv : ∀ g j, InvOnF (fun l => l < nP) (TBt g j) := by
    intro g j
    by_cases hgj : G g ∧ j < D.nctors g
    · exact (hTB g j hgj.1 hgj.2).2.1
    · simp only [TBt, dite_eq_right hgj]; exact InvOnF.const _ _
  have hTBdef : ∀ g j dep', DefBound dep' (TBt g j) := by
    intro g j dep'
    by_cases hgj : G g ∧ j < D.nctors g
    · exact (hTB g j hgj.1 hgj.2).2.2.1 dep'
    · simp only [TBt, dite_eq_right hgj]; exact DefBound.const dep' empty
  -- the bound of the joint accessibility
  let A0 : (Nat → V) → V := fun σ =>
    finUnionF (fun c => finUnionF (fun j => TBt c j σ) (D.nctors c)) D.N
  have hA0 : ∀ σ, SmallAt w (A0 σ) := fun σ hw =>
    finUnionF_mem hw fun c _ => finUnionF_mem hw fun j _ => hTBsz c j σ hw
  have hA_def : ∀ dep', DefBound dep' fun σ => accPaths (A0 σ) := fun dep' tail => by
    refine DefFun.accPaths_apply (DefFun.finUnionF_apply D.N fun c _ =>
      DefFun.finUnionF_apply (D.nctors c) fun j _ => hTBdef c j dep' tail)
  -- the carrier on the group is the mixed operator's least tuple
  have hcarr : ∀ σ σ₀, R₀ σ σ₀ → ∀ c, G c →
      lfpTuple (D.w ψ) D.N (D.idx ψ (kp σ))
          (fun Y => D.Φ ψ (kp σ) (mixT G (D.carrier ψ (kp σ)) Y))
          (mixT_defTupleOp G (D.carrier ψ (kp σ)) (D.Φ_def_at ψ (kp σ))) c =
        D.carrier ψ (kp σ) c :=
    fun σ σ₀ hr c hc => lfpTuple_mixT (h.closed (hfit σ σ₀ hr)) (h.mono (hfit σ σ₀ hr))
      (h.maps ψ (kp σ) (hfit σ σ₀ hr)) c (hGk c hc) hc
  refine ⟨fun σ => accPaths (A0 σ), fun σ hw => accPaths_mem hw (hA0 σ hw), fun σ σ' hag => ?_,
    hA_def, fun c hc σ σ₀ hr t ht x hx => ?_⟩
  · show accPaths (A0 σ) = accPaths (A0 σ')
    have : A0 σ = A0 σ' := by
      show finUnionF _ _ = finUnionF _ _
      congr 1; funext c; congr 1; funext j
      exact hTBinv c j σ σ' hag
    rw [this]
  · -- run `lfpP_acc_group` at `tail := σ`, depth `dep`
    let σ_of : (Fin dep → V) → Nat → V := fun p => patch dep p σ
    have hσ_of_def : DefFrame dep σ_of := DefFrame.patch_apply (fun i => DefFun.proj i) σ
    let IsY : (Fin dep → V) → Nat → V := fun p => D.idx ψ (kp (σ_of p))
    let Sp : (Fin dep → V) → Prop := fun p => ∃ q₀ : Fin dep → V, R₀ (σ_of p) (σ_of q₀)
    let Rp : (Fin dep → V) → (Fin dep → V) → Prop := fun p p' => R₀ (σ_of p) (σ_of p')
    let HasP : (Fin dep → V) → V → Prop := fun p o => HoldsQ (σ_of p) qs o
    let O_sp : (Fin dep → V) → V := fun p => occSpaceQ (σ_of p) qs
    let Θ : (Fin dep → V) → (Nat → V) → Nat → V := fun p Y =>
      D.Φ ψ (kp (σ_of p)) (mixT G (D.carrier ψ (kp (σ_of p))) Y)
    let A : (Fin dep → V) → V := fun p => A0 (σ_of p)
    have hRp : DefRel (dep + dep) fun v => Rp (ftake v) (fdrop v) :=
      (hR₀_def.2 σ).congr fun _ => Iff.rfl
    have hSp : DefRel dep Sp := DefRel.exists_fin_curry (R := fun q p => Rp p q)
      (hRp.comp (Gs := fun i v => if h : i.val < dep then (fdrop v) ⟨i.val, h⟩
        else (ftake v) ⟨i.val - dep, by omega⟩) (fun i => by
        split <;> fo_def) |>.congr fun v => by
        have ht : ftake (fun i : Fin (dep + dep) =>
            if h : i.val < dep then (fdrop v) ⟨i.val, h⟩ else (ftake v) ⟨i.val - dep, by omega⟩) =
            fdrop v := by funext j; simp [ftake, j.isLt]
        have hd : fdrop (fun i : Fin (dep + dep) =>
            if h : i.val < dep then (fdrop v) ⟨i.val, h⟩ else (ftake v) ⟨i.val - dep, by omega⟩) =
            ftake v := by funext j; simp [fdrop, show ¬ dep + j.val < dep by omega]
        show Rp _ _ ↔ Rp (fdrop v) (ftake v)
        rw [ht, hd])
    have hHasP : DefRel (dep + 1) fun v => HasP (ftail v) (v 0) :=
      DefRel.holdsQ_frame (DefFrame.patch_apply (fun i => DefFun.proj i.succ) σ) (DefFun.proj 0) qs
    have hKp : DefList dep D.nP fun p => kp (σ_of p) := hkp hσ_of_def
    have hIsY_def : ∀ m, m < D.N → DefFun dep fun p => IsY p m := fun m _ =>
      DefFun.lfpDatum_idx D ψ hKp m
    have hΘ : ∀ p, DefTupleOp D.N (Θ p) := fun p =>
      mixT_defTupleOp G (D.carrier ψ (kp (σ_of p))) (D.Φ_def_at ψ (kp (σ_of p)))
    have hKp_drop : DefList (D.N + dep) D.nP fun v => kp (σ_of (fdrop v)) :=
      ⟨fun v => hKp.length (fdrop v),
       fun i hi => (hKp.getD i hi).comp fun j => DefFun.fdrop_proj j⟩
    have hΘ_def : ∀ m, m < D.N → DefFun (D.N + dep) fun v => Θ (fdrop v) (padTuple (ftake v)) m := by
      intro m hm
      have hCarr : ∀ i : Fin D.N, DefFun (D.N + dep) fun v =>
          D.carrier ψ (kp (σ_of (fdrop v))) i.val := fun i =>
        DefFun.lfpDatum_carrier D ψ hKp_drop i.isLt
      let Y_mix : (Fin (D.N + dep) → V) → (Fin D.N → V) := fun v i =>
        if G i.val then (ftake v) i else D.carrier ψ (kp (σ_of (fdrop v))) i.val
      have hY_mix : ∀ i : Fin D.N, DefFun (D.N + dep) fun v => Y_mix v i := fun i => by
        dsimp only [Y_mix]
        split
        · exact DefFun.ftake_proj i
        · exact hCarr i
      have hComp := DefFun.comp_tuple (D.Φ_def ψ m hm)
        (DefFun.fappend_apply hY_mix fun i => hKp_drop.getD i.val i.isLt)
      refine hComp.congr fun v => ?_
      rw [ftake_fappend, fdrop_fappend]
      have hlist : (List.ofFn fun i : Fin D.nP => (kp (σ_of (fdrop v))).getD i.val empty) =
          kp (σ_of (fdrop v)) := by
        apply List.ext_getElem (by simp [hKp_drop.length v])
        intro i hi1 hi2
        simp only [List.getElem_ofFn, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hi2, Option.getD_some]
      rw [hlist]
      refine (D.Φ_def_at ψ (kp (σ_of (fdrop v)))).1 _ _ (fun j hj => ?_) m hm
      rw [padTuple_lt _ hj]
      unfold mixT
      split
      · rw [padTuple_lt _ hj]; dsimp only [Y_mix]; simp [*]
      · dsimp only [Y_mix]; simp [*]
    have hacc : AccJointG (D.w ψ) D.N IsY Sp Rp HasP G Θ A O_sp := by
      rintro p Y ⟨q₀, hp⟩ hY m hm hGm i hiI y hy
      have hs := hfit _ _ hp
      have hmix := mixT_mem (G := G) (C := D.carrier ψ (kp (σ_of p))) (lfpTuple_mem _ _ _ _) hY
      obtain ⟨j, fs, hf, rfl⟩ := (h.fibre ψ (kp (σ_of p)) hs _ hmix m hm i hiI y).mp hy
      obtain ⟨B, g', hB, ⟨S, hg'⟩, hitems, htr⟩ := (hTB m j hGm hf.1).2.2.2 _ _ Y hp hY i hiI fs hf
      refine ⟨B, g', fun b hb => ?_, ?_, fun b hb => ?_, fun p' Y' hR' ⟨q₀', hp'⟩ hY' hitems' => ?_⟩
      · exact subset_finUnionF (f := fun c => finUnionF (fun j => TBt c j (σ_of p)) (D.nctors c)) hm _
          (subset_finUnionF (f := fun j => TBt m j (σ_of p)) hf.1 _ (hB b hb))
      · rw [← eq_graph_app_of_mem_piSet hg']
        refine graph_mem_piSet fun b hb => ?_
        rcases hitems b hb with ⟨o, hkp_o, hAdm, hHnp⟩ | ⟨m', hm', hGm', i', y', hi', hy', hkp_o⟩
        · refine mem_binUnion.mpr (Or.inl (mem_image.mpr ⟨o, ?_, hkp_o⟩))
          obtain ⟨ti, vs, z, heq, hnp, hz⟩ := hHnp
          subst heq
          obtain ⟨ti', vs', z', heq', hq'⟩ := hAdm
          obtain ⟨rfl, rfl, rfl⟩ := occEncItem_inj heq'
          exact mem_occSpaceQ_iff.mpr ⟨(ti, vs.length), (hqs ti vs.length).mp hq',
            occEncItem_mem_graphOccs hnp hz⟩
        · refine mem_binUnion.mpr (Or.inr (mem_image.mpr ⟨occEnc m' i' y', ?_, hkp_o⟩))
          exact occEnc_mem_occSpace.mpr ⟨hm', hi', hy'⟩
      · rcases hitems b hb with ⟨o, hkp_o, hAdm, hHnp⟩ | ⟨m', hm', hGm', i', y', hi', hy', hkp_o⟩
        · refine Or.inl ⟨o, hkp_o, ?_⟩
          obtain ⟨ti, vs, z, heq, -, hz⟩ := hHnp
          subst heq
          obtain ⟨ti', vs', z', heq', hq'⟩ := hAdm
          obtain ⟨rfl, rfl, rfl⟩ := occEncItem_inj heq'
          exact holdsQ_iff.mpr ⟨⟨ti, vs, z, rfl, (hqs ti vs.length).mp hq'⟩, ⟨ti, vs, z, rfl, hz⟩⟩
        · exact Or.inr ⟨m', hm', hGm', i', y', hi', hy', hkp_o⟩
      · have hf' := htr (σ_of p') Y' hR' hY' fun b hb => by
          rcases hitems' b hb with ⟨o, hkp_o, hHp⟩ | ⟨m', hm', hGm', i', y', hi', hy', hkp_o⟩
          · refine Or.inl ⟨o, hkp_o, ?_⟩
            obtain ⟨⟨ti, vs, z, rfl, hmem⟩, ⟨ti', vs', z', heq', hz'⟩⟩ := holdsQ_iff.mp hHp
            obtain ⟨rfl, rfl, rfl⟩ := occEncItem_inj heq'
            exact ⟨⟨ti, vs, z, rfl, (hqs ti vs.length).mpr hmem⟩, ⟨ti, vs, z, rfl, hz'⟩⟩
          · exact Or.inr ⟨m', hm', hGm', i', y', hi', hy', hkp_o⟩
        have hmix' := mixT_mem (G := G) (C := D.carrier ψ (kp (σ_of p')))
          (lfpTuple_mem _ _ _ _) hY'
        exact (h.fibre ψ (kp (σ_of p')) (hfit _ _ hp') _ hmix' m hm i
          (by rw [← hIs _ _ hR' m hGm]; exact hiI) _).mpr ⟨j, fs, hf', rfl⟩
    have hmain := lfpP_acc_group (w := D.w ψ) (kY := D.N) (IsY := IsY) (Sp := Sp) (Rp := Rp)
      (HasP := HasP) (G := G) (Θ := Θ) (A := A) (O_sp := O_sp)
      hSp hRp hHasP hIsY_def hΘ hΘ_def
      (fun p p' hr' m hm => hIs _ _ hr' m hm)
      (fun p ⟨q₀, hp⟩ => ⟨_, mixT_isClosed (G := G) (h.closed (hfit _ _ hp))
        (h.mono (hfit _ _ hp)) (h.maps ψ (kp (σ_of p)) (hfit _ _ hp))⟩)
      (fun p ⟨q₀, hp⟩ => mixT_mapsTuple (h.maps ψ (kp (σ_of p)) (hfit _ _ hp))
        (lfpTuple_mem _ _ _ _))
      (fun p ⟨q₀, hp⟩ => (h.acc ψ (kp (σ_of p)) (hfit _ _ hp)).elim fun A' hA' =>
        ⟨A', accTuple_mixT (G := G) hA'.2 (lfpTuple_mem _ _ _ _)⟩) hacc
    let p₀ : Fin dep → V := fun i => σ i.val
    have hp₀_eq : σ_of p₀ = σ := patch_self dep σ
    have hq₀_eq : σ_of (fun i => σ₀ i.val) = σ₀ := by
      funext l
      by_cases hl : l < dep
      · simp [σ_of, patch, hl]
      · simp [σ_of, patch, hl, hR₀_def.1 σ σ₀ hr l (Nat.le_of_not_lt hl)]
    rw [← hcarr σ σ₀ hr c hc] at hx
    have hx_p : x ∈ˢ SetTheory.app (lfpTuple (D.w ψ) D.N (IsY p₀) (Θ p₀) (hΘ p₀) c) t := by
      simpa [IsY, Θ, hp₀_eq] using hx
    have ht_p : t ∈ˢ IsY p₀ c := by simpa [IsY, hp₀_eq] using ht
    obtain ⟨B, g, hB, hg, hitems, htr⟩ :=
      hmain p₀ ⟨fun i => σ₀ i.val, by simpa [Rp, hp₀_eq, hq₀_eq] using hr⟩ c (hGk c hc) hc t ht_p x hx_p
    have hB' : B ⊆ˢ accPaths (A0 σ) := by simpa [A, hp₀_eq] using hB
    have hg' : g ∈ˢ piSet B (fun _ => occSpaceQ σ qs) := by simpa [O_sp, hp₀_eq] using hg
    refine ⟨B, g, hB', ⟨occSpaceQ σ qs, hg'⟩, fun b hb => ?_, fun σ' hr' hheld => ?_⟩
    · have hmem_occ : app g b ∈ˢ occSpaceQ σ qs := app_mem_of_mem_piSet hg' hb
      obtain ⟨⟨i, n⟩, hin, hgo⟩ := mem_occSpaceQ_iff.mp hmem_occ
      obtain ⟨vs, y, hlen, heq, hnp, hy⟩ := mem_graphOccs_iff.mp hgo
      exact ⟨i, vs, y, heq, (hqs i vs.length).mpr (hlen ▸ hin), hy, hnp⟩
    · let p' : Fin dep → V := fun i => σ' i.val
      have hp'_eq : σ_of p' = σ' := by
        funext l
        by_cases hl : l < dep
        · simp [σ_of, patch, hl, p']
        · simp [σ_of, patch, hl, hR₀_def.1 σ σ' hr' l (Nat.le_of_not_lt hl)]
      have hRp' : Rp p₀ p' := by simpa [Rp, hp₀_eq, hp'_eq] using hr'
      have hSp' : Sp p' := ⟨p', by simpa [Rp, hp'_eq] using hrrefl σ σ' hr'⟩
      have hx' := htr p' hRp' hSp' fun b hb => by
        obtain ⟨i, vs, y, heq, hy'⟩ := hheld b hb
        have hmem_occ : app g b ∈ˢ occSpaceQ σ qs := app_mem_of_mem_piSet hg' hb
        obtain ⟨⟨i₀, n₀⟩, hin, hgo⟩ := mem_occSpaceQ_iff.mp hmem_occ
        obtain ⟨vs₀, y₀, hlen, heq₀, -, -⟩ := mem_graphOccs_iff.mp hgo
        obtain ⟨rfl, rfl, rfl⟩ := occEncItem_inj (heq₀.symm.trans heq)
        dsimp only [HasP]
        rw [hp'_eq, heq₀]
        exact holdsQ_iff.mpr ⟨⟨i₀, vs₀, y₀, rfl, hlen ▸ hin⟩, ⟨i₀, vs₀, y₀, rfl, hy'⟩⟩
      have hx'' : x ∈ˢ SetTheory.app (lfpTuple (D.w ψ) D.N (D.idx ψ (kp σ'))
          (fun Y => D.Φ ψ (kp σ') (mixT G (D.carrier ψ (kp σ')) Y))
          (mixT_defTupleOp G (D.carrier ψ (kp σ')) (D.Φ_def_at ψ (kp σ'))) c) t := by
        simpa [IsY, Θ, hp'_eq] using hx'
      rwa [hcarr σ' σ' (hrrefl σ σ' hr') c hc] at hx''

/-! ## Moving a frame's accessibility -/

/-- A frame's accessibility on a smaller group. -/
theorem FrameAccOut.mono {w : Nat} {Q : Nat → Nat → Prop} {nP : Nat} {R₀ : FrameRel V}
    {G G' : Nat → Prop} (h : FrameAccOut D ψ kp w Q nP R₀ G) (hG : ∀ c, G' c → G c) :
    FrameAccOut D ψ kp w Q nP R₀ G' := by
  obtain ⟨A, hA, hinv, hAdef, hacc⟩ := h
  exact ⟨A, hA, hinv, hAdef, fun c hc => hacc c (hG c hc)⟩

/-- **Transport along a frame map** (a cache hit's truncation, the old `frameAccOut_unextend`):
a map carrying the relation into the relation, keeping the key's values, the parameters, the
admissible hole slots, and definability, carries the accessibility back, at any wider
admissibility. -/
theorem FrameAccOut.comap {w : Nat} {Q Q' : Nat → Nat → Prop} {nP : Nat}
    {R₀ R : FrameRel V} {G : Nat → Prop} (h : FrameAccOut D ψ kp w Q nP R₀ G)
    (f : (Nat → V) → Nat → V) (hR : ∀ σ σ', R σ σ' → R₀ (f σ) (f σ'))
    (hkp : ∀ σ, kp (f σ) = kp σ) (hpar : ∀ σ l, l < nP → f σ l = σ l)
    (hQ : ∀ i n, Q i n → Q' i n)
    (hf_hole : ∀ σ i n, Q i n → f σ i = σ i)
    (hf_def : ∀ dep : Nat, ∀ tail : Nat → V, ∃ d₀ : Nat, ∃ tail' : Nat → V,
      DefFrame dep (fun xs => f (patch dep xs tail)) ∧
      ∀ (xs : Fin dep → V) l, d₀ ≤ l → f (patch dep xs tail) l = tail' l) :
    FrameAccOut D ψ kp w Q' nP R G := by
  obtain ⟨A, hA, hinv, hAdef, hacc⟩ := h
  refine ⟨fun σ => A (f σ), fun σ => hA _, fun σ σ' hag => hinv _ _ fun l hl => ?_,
    fun dep tail => ?_, fun c hc σ σ₀ hr t ht x hx => ?_⟩
  · rw [hpar σ l hl, hpar σ' l hl]; exact hag l hl
  · obtain ⟨d₀, tail', hfr, htail'⟩ := hf_def dep tail
    exact (hAdef d₀).comp_frame hfr fun xs l hl => htail' xs l hl
  · rw [← hkp σ] at ht hx
    obtain ⟨B, g, hB, hg, hitems, hs⟩ := hacc c hc (f σ) (f σ₀) (hR σ σ₀ hr) t ht x hx
    refine ⟨B, g, hB, hg, fun b hb => ?_, fun σ' hr' hheld => ?_⟩
    · obtain ⟨i, vs, y, heq, hq, hy, hnp⟩ := hitems b hb
      rw [hf_hole σ i vs.length hq] at hy hnp
      exact ⟨i, vs, y, heq, hQ _ _ hq, hy, hnp⟩
    · rw [← hkp σ']
      refine hs (f σ') (hR σ σ' hr') fun b hb => ?_
      obtain ⟨i, vs, y, heq, hq, -, -⟩ := hitems b hb
      obtain ⟨i', vs', y', heq', hy'⟩ := hheld b hb
      obtain ⟨rfl, rfl, rfl⟩ := occEncItem_inj (heq.symm.trans heq')
      refine ⟨i, vs, y, heq, ?_⟩
      rwa [hf_hole σ' i vs.length hq]

/-! ## Monotonicity from accessibility -/

/-- **The carrier grows where the held items grow** (the old `carrier_le_on_group'`, now a
corollary of accessibility): at related frames where every admissible item held at the first is
held at the second, the group's carrier at the first's key values lies below the second's. -/
theorem FrameAccOut.famLe {w : Nat} {Q : Nat → Nat → Prop} {nP : Nat} {R₀ : FrameRel V}
    {G : Nat → Prop} (h : FrameAccOut D ψ kp w Q nP R₀ G) {σ σ' : Nat → V} (hR : R₀ σ σ')
    (hgrow : ∀ o, AdmS Q o → HoldsF σ o → HoldsF σ' o) {c : Nat} (hc : G c) :
    FamLe (D.idx ψ (kp σ) c) (D.carrier ψ (kp σ) c) (D.carrier ψ (kp σ') c) := by
  obtain ⟨_, -, -, -, hacc⟩ := h
  intro t ht x hx
  obtain ⟨B, g, -, -, hitems, hs⟩ := hacc c hc σ σ' hR t ht x hx
  refine hs σ' hR fun b hb => ?_
  obtain ⟨i, vs, y, heq, hq, hy, _⟩ := hitems b hb
  exact ⟨i, vs, y, heq, hgrow (i, vs, y) hq hy⟩

open Classical in
/-- **A container constructor's hole fits move to the larger carrier** (`LfpClause.
carrier_le_on_group'`'s `hwalk`, from one constructor's accessibility — the old `ctor_transfer`
from `posD_mono` is not needed): at related frames whose key values are `ps` and `ps'`, the
group's index sets agreeing, where every admissible enclosing item held at the first frame is
held at the second, a fit at the tuple that is the larger carrier on the group (the smaller off
it) is a fit at the larger carrier. -/
theorem hwalk_of_frameCtorAcc {w : Nat}
    {Q : Nat → Nat → Prop} {nP : Nat} {R₀ : FrameRel V} {G : Nat → Prop}
    {σ σ' : Nat → V} (hR : R₀ σ σ')
    (hidx : ∀ g, g < D.N → G g → D.idx ψ (kp σ) g = D.idx ψ (kp σ') g)
    (hgrow : ∀ o, AdmS Q o → HoldsF σ o → HoldsF σ' o) {g j : Nat}
    (hacc : FrameCtorAcc D ψ kp w Q nP R₀ G g j) {t : V} (ht : t ∈ˢ D.idx ψ (kp σ) g)
    {fs : List V}
    (hf : D.HFits ψ (kp σ)
      (fun x => if G x then D.carrier ψ (kp σ') x else D.carrier ψ (kp σ) x) t g j fs) :
    D.HFits ψ (kp σ') (D.carrier ψ (kp σ')) t g j fs := by
  classical
  -- the smaller carrier with the larger one on the group, as a group tuple
  have hY : InTupleSpace (D.w ψ) D.N (D.idx ψ (kp σ))
      (mixT G (D.carrier ψ (kp σ)) (D.carrier ψ (kp σ'))) := by
    intro m hm
    unfold mixT
    split
    · rename_i hGm; rw [hidx m hm hGm]; exact lfpTuple_mem _ _ _ _ m hm
    · exact lfpTuple_mem _ _ _ _ m hm
  have hmm : mixT G (D.carrier ψ (kp σ)) (mixT G (D.carrier ψ (kp σ)) (D.carrier ψ (kp σ'))) =
      fun x => if G x then D.carrier ψ (kp σ') x else D.carrier ψ (kp σ) x := by
    funext x; unfold mixT; by_cases hx : G x <;> simp [hx]
  obtain ⟨_, -, -, -, hsup⟩ := hacc
  obtain ⟨B, g', -, -, hgi, htr⟩ := hsup σ σ' _ hR hY t ht fs (by rw [hmm]; exact hf)
  have := htr σ' (D.carrier ψ (kp σ')) hR (lfpTuple_mem _ _ _ _) fun b hb => by
    rcases hgi b hb with ⟨o, hkp, hAdm, hHnp⟩ | ⟨m, hm, hGm, i, y, hi, hy, hkp⟩
    · refine Or.inl ⟨o, hkp, hAdm, ?_⟩
      obtain ⟨ti, vs, z, heq, -, hz⟩ := hHnp
      subst heq
      obtain ⟨ti', vs', z', heq', hqt⟩ := hAdm
      obtain ⟨rfl, rfl, rfl⟩ := occEncItem_inj heq'
      exact ⟨ti, vs, z, rfl, hgrow (ti, vs, z) hqt hz⟩
    · refine Or.inr ⟨m, hm, hGm, i, y, by rw [← hidx m hm hGm]; exact hi, ?_, hkp⟩
      have e : mixT G (D.carrier ψ (kp σ)) (D.carrier ψ (kp σ')) m = D.carrier ψ (kp σ') m := by
        unfold mixT; rw [ite_eq_left hGm]
      rw [← e]; exact hy
  rwa [mixT_self] at this

open Classical in
/-- **`hwalk_of_frameCtorAcc` at every index tuple** (from `FrameCtorAccT`). -/
theorem hwalk_of_frameCtorAccT {w : Nat}
    {Q : Nat → Nat → Prop} {nP : Nat} {R₀ : FrameRel V} {G : Nat → Prop}
    {σ σ' : Nat → V} (hR : R₀ σ σ')
    (hidx : ∀ g, g < D.N → G g → D.idx ψ (kp σ) g = D.idx ψ (kp σ') g)
    (hgrow : ∀ o, AdmS Q o → HoldsF σ o → HoldsF σ' o) {g j : Nat}
    (hacc : FrameCtorAccT D ψ kp w Q nP R₀ G g j) {t : V} {fs : List V}
    (hf : D.HFits ψ (kp σ)
      (fun x => if G x then D.carrier ψ (kp σ') x else D.carrier ψ (kp σ) x) t g j fs) :
    D.HFits ψ (kp σ') (D.carrier ψ (kp σ')) t g j fs := by
  classical
  have hY : InTupleSpace (D.w ψ) D.N (D.idx ψ (kp σ))
      (mixT G (D.carrier ψ (kp σ)) (D.carrier ψ (kp σ'))) := by
    intro m hm
    unfold mixT
    split
    · rename_i hGm; rw [hidx m hm hGm]; exact lfpTuple_mem _ _ _ _ m hm
    · exact lfpTuple_mem _ _ _ _ m hm
  have hmm : mixT G (D.carrier ψ (kp σ)) (mixT G (D.carrier ψ (kp σ)) (D.carrier ψ (kp σ'))) =
      fun x => if G x then D.carrier ψ (kp σ') x else D.carrier ψ (kp σ) x := by
    funext x; unfold mixT; by_cases hx : G x <;> simp [hx]
  obtain ⟨_, -, -, -, hsup⟩ := hacc
  obtain ⟨B, g', -, -, hgi, htr⟩ := hsup σ σ' _ hR hY t fs (by rw [hmm]; exact hf)
  have := htr σ' (D.carrier ψ (kp σ')) hR (lfpTuple_mem _ _ _ _) fun b hb => by
    rcases hgi b hb with ⟨o, hkp, hAdm, hHnp⟩ | ⟨m, hm, hGm, i, y, hi, hy, hkp⟩
    · refine Or.inl ⟨o, hkp, hAdm, ?_⟩
      obtain ⟨ti, vs, z, heq, -, hz⟩ := hHnp
      subst heq
      obtain ⟨ti', vs', z', heq', hqt⟩ := hAdm
      obtain ⟨rfl, rfl, rfl⟩ := occEncItem_inj heq'
      exact ⟨ti, vs, z, rfl, hgrow (ti, vs, z) hqt hz⟩
    · refine Or.inr ⟨m, hm, hGm, i, y, by rw [← hidx m hm hGm]; exact hi, ?_, hkp⟩
      have e : mixT G (D.carrier ψ (kp σ)) (D.carrier ψ (kp σ')) m = D.carrier ψ (kp σ') m := by
        unfold mixT; rw [ite_eq_left hGm]
      rw [← e]; exact hy
  rwa [mixT_self] at this

open Classical in
/-- **The container case of the carrier's growth, closed by accessibility**
(`LfpClause.carrier_le_on_group'` with its `hwalk` from `hwalk_of_frameCtorAcc`): the group's
constructors accessible along the relation, the group's index sets agreeing, the held items
growing, the group's carrier at the first frame's key values lies below the second's. -/
theorem carrier_le_on_group_of_acc {M : Name → List Nat → V} (h : LfpClause M D) {w : Nat}
    {Q : Nat → Nat → Prop} {nP : Nat} {R₀ : FrameRel V} {G : Nat → Prop}
    {σ σ' : Nat → V} (hR : R₀ σ σ') (hs : KeyFitS D ψ kp σ) (hs' : KeyFitS D ψ kp σ')
    (hidx : ∀ g, g < D.N → G g → D.idx ψ (kp σ) g = D.idx ψ (kp σ') g)
    (hgrow : ∀ o, AdmS Q o → HoldsF σ o → HoldsF σ' o)
    (hacc : ∀ g j, G g → j < D.nctors g → FrameCtorAcc D ψ kp w Q nP R₀ G g j) :
    ∀ g, g < D.N → G g → FamLe (D.idx ψ (kp σ) g) (D.carrier ψ (kp σ) g) (D.carrier ψ (kp σ') g) :=
  h.carrier_le_on_group' hs hs' G hidx fun g _ hG _ ht j _ hf =>
    hwalk_of_frameCtorAcc hR hidx hgrow (hacc g j hG hf.1) ht hf

/-! ## The leaf -/

/-- **A container instance is accessible along a hole relation at whose frames it is a graded
type** (the old `accConcl_of_frameAccOut`): its reading is the carrier's component at the key's
values and the index tuple (`contLeaf`), the indices hole-free; at a `Type`-valued block no
element of a carrier is the point (`injNePt`), so the point's stability is vacuous; accessibility
is the frame's, along the relation at its fitting pairs, with the frame's bound (it reads the
parameters only). -/
theorem accConclS_of_frameAccOut {env : Env} (m : EnvModel V env) (hD : D ∈ m.lfpBlocks)
    {mm : Nat} (hmm : mm < D.k) (hnd : D.lps.Nodup) {us : List Level}
    (hul : us.length = D.lps.length) {ds is : List Expr} (hlenP : ds.length = D.nP)
    (hlenI : is.length = D.nIdx mm) {φ : Name → Nat} {w : Nat} {ctx : NestCtx}
    {prog : List NestHole} {P : (Nat → V) → Prop} {R : FrameRel V}
    (hR : HoleRelA w ctx prog P R)
    (hP : FrameDom m.M φ P (Expr.mkAppN (.const (D.member mm) us) (ds ++ is)))
    (hisC : ∀ x ∈ is, ConstOnF R (evalF m.M φ x))
    (hwD : ∀ σ σ', fitRel D (keyLv D φ us) (keyVals m.M φ ds) R σ σ' →
      ∀ is, FitsS (D.ids mm (keyLv D φ us) (keyVals m.M φ ds σ)) is → D.w (keyLv D φ us) = w)
    (hacc : FrameAccOut D (keyLv D φ us) (keyVals m.M φ ds) w (HoleQ ctx prog) ctx.nP
      (fitRel D (keyLv D φ us) (keyVals m.M φ ds) R) (· = mm)) :
    AccConcl w ctx prog (Expr.mkAppN (.const (D.member mm) us) (ds ++ is)) R
      (evalF m.M φ (Expr.mkAppN (.const (D.member mm) us) (ds ++ is))) := by
  obtain ⟨hC, -⟩ := m.lfp_ok D hD
  have hmN : mm < D.N := Nat.lt_of_lt_of_le hmm hC.kN
  have hleaf := fun σ (hσ : P σ) => contLeaf m hD hmm hnd hul hlenP hlenI (hP σ hσ).2
  have hisv : ∀ σ σ', R σ σ' → keyVals m.M φ is σ = keyVals m.M φ is σ' := fun σ σ' hr =>
    List.map_congr_left fun x hx => hisC x hx σ σ' hr
  have hfr : ∀ σ σ', R σ σ' → fitRel D (keyLv D φ us) (keyVals m.M φ ds) R σ σ' :=
    fun σ σ' hr => ⟨hr, (hleaf σ (hR.dom σ σ' hr).1).1, (hleaf σ' (hR.dom σ σ' hr).2).1⟩
  obtain ⟨A, hA, hinv, hAdef, hacc⟩ := hacc
  refine ⟨fun hw σ σ' hr hpt => ?_, A, fun σ σ₀ hr x _ hx => ?_, fun σ _ _ => hA σ,
    hinv.mono fun l hl => Or.inr hl, hAdef⟩
  · exfalso
    obtain ⟨hfp, hfi, he⟩ := hleaf σ (hR.dom σ σ' hr).1
    change (pt : V) ∈ˢ eval m.M φ σ ρ₀ _ at hpt
    rw [he] at hpt
    obtain ⟨j, fs, -, hj⟩ := hC.carrier_case hfp hmN (ptAt_mkTower_mem hfi) hpt
    exact hC.injNePt _ (by rw [hwD σ σ' (hfr σ σ' hr) _ hfi]; exact hw) mm j fs hj.symm
  · obtain ⟨hfp, hfi, he⟩ := hleaf σ (hR.dom σ σ₀ hr).1
    change x ∈ˢ eval m.M φ σ ρ₀ _ at hx
    rw [he] at hx
    obtain ⟨B, g, hB, hg, hitems, hs⟩ :=
      hacc mm rfl σ σ₀ (hfr σ σ₀ hr) _ (ptAt_mkTower_mem hfi) x hx
    refine ⟨B, g, hB, hg, hitems, fun σ' hr' hh => ?_⟩
    obtain ⟨-, -, he'⟩ := hleaf σ' (hR.dom σ σ' hr').2
    change x ∈ˢ eval m.M φ σ' ρ₀ _
    rw [he', ← hisv σ σ' hr']
    exact hs σ' (hfr σ σ' hr') hh

end ConLeche.Model
