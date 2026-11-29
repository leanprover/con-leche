module

public import ConLeche.Model.Inductives.ContLeafS
public import ConLeche.Model.Inductives.PosDerivAccS
public import ConLeche.Model.Env.BlockLfpMonoS

public section

/-!
# A container frame's carriers are accessible, on values (task NOTERM, L5 Cont)

The value form of `ContAccFrame.lean`'s `FrameAccOut`/`FrameCtorAcc`/`frameAccOut_of` and of
`ContAcc.lean`'s leaf (`accConcl_of_frameAccOut`), cache-hit transport (`frameAccOut_unextend`)
and of `BlockLfpMono`'s container growth (`carrier_le_on_group'`):

* **the key's parameters are read at the enclosing frame** (`kp σ`, e.g. `keyValsS M φ ds`); a
  frame of the relation FITS the recorded block when they fit its parameter telescope
  (`KeyFitS`, `fitRelS`).  No depth, no `dropV`, no `keyFrame`: the frames are level-indexed;
* **a frame's accessibility** (`FrameAccOutS`): a bound of the level reading only the
  parameters, and every group member's carrier at the key's values accessible along the
  enclosing relation, with admissible enclosing items;
* **one constructor's accessibility** (`FrameCtorAccS`): every fit of a group constructor at a
  group tuple mixed into the carrier, at an index tuple of its component, has a support — enclosing items or occurrences in the group
  tuple (`SetModel/Access.lean`'s `ItemIn`) — carrying it to every related frame and tuple;
* **the frame from its constructors** (`frameAccOutS_of`): `lfpP_acc_group` (the least tuple of
  the group operator is accessible in the parameter) at the parameter = the enclosing frame;
* **the leaf** (`accConclS_of_frameAccOutS`): a container instance graded at the frames of a hole
  relation is accessible there (`AccConclS`), with the frame's bound;
* **transport** (`FrameAccOutS.comap`): along a frame map preserving the relation, the key's
  values and the held items (a cache hit's truncation of the frame holes, `truncS`);
* **monotonicity from accessibility** (`FrameAccOutS.famLe`, `hwalk_of_frameCtorAccS`): where
  every admissible item held at one frame is held at the other, the carrier grows, and the
  container constructors' hole fits move along (`LfpClauseS.carrier_le_on_group'`'s `hwalk`) —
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

variable (D : LfpDatumS V) (ψ : Name → Nat) (kp : (Nat → V) → List V)

/-- **A frame fits the recorded block**: the key's parameter values fit its telescope. -/
@[expose] def KeyFitS (σ : Nat → V) : Prop := FitsS (D.params ψ) (kp σ)

/-- **A relation at the pairs fitting the block.** -/
@[expose] def fitRelS (R : FrameRelS V) : FrameRelS V :=
  fun σ σ' => R σ σ' ∧ KeyFitS D ψ kp σ ∧ KeyFitS D ψ kp σ'

/-- **A frame's accessibility** (see the module docstring). -/
@[expose] def FrameAccOutS (w : Nat) (Q : Nat → Nat → Prop) (nP : Nat) (R₀ : FrameRelS V)
    (G : Nat → Prop) : Prop :=
  ∃ A : (Nat → V) → V, (∀ σ, SmallAtS w (A σ)) ∧ InvOnF (fun l => l < nP) A ∧
    ∀ c, G c → ∀ σ σ₀, R₀ σ σ₀ → ∀ t, t ∈ˢ D.idx ψ (kp σ) c →
      ∀ x, x ∈ˢ SetTheory.app (D.carrier ψ (kp σ) c) t →
        ∃ (B : V) (g : V → OccS V), B ⊆ˢ A σ ∧
          (∀ b, b ∈ˢ B → AdmS Q (g b) ∧ HoldsF σ (g b)) ∧
          ∀ σ', R₀ σ σ' → (∀ b, b ∈ˢ B → HoldsF σ' (g b)) →
            x ∈ˢ SetTheory.app (D.carrier ψ (kp σ') c) t

/-- **A support item of a frame constructor**: an admissible item held at the enclosing frame, or
an occurrence in the group tuple. -/
@[expose] def GrpItemS (Q : Nat → Nat → Prop) (G : Nat → Prop) (σ Y : Nat → V) :
    OccS V ⊕ (Nat × V × V) → Prop :=
  ItemIn D.N G (fun σ o => AdmS Q o ∧ HoldsF σ o) (D.idx ψ (kp σ)) σ Y

/-- **One frame constructor's accessibility** (see the module docstring). -/
@[expose] def FrameCtorAccS (w : Nat) (Q : Nat → Nat → Prop) (nP : Nat) (R₀ : FrameRelS V)
    (G : Nat → Prop) (g j : Nat) : Prop :=
  ∃ TB : (Nat → V) → V, (∀ σ, SmallAtS w (TB σ)) ∧ InvOnF (fun l => l < nP) TB ∧
    ∀ σ σ₀ Y, R₀ σ σ₀ → InTupleSpace (D.w ψ) D.N (D.idx ψ (kp σ)) Y →
      ∀ t, t ∈ˢ D.idx ψ (kp σ) g → ∀ fs, D.HFits ψ (kp σ) (mixT G (D.carrier ψ (kp σ)) Y) t g j fs →
        ∃ (B : V) (gi : V → OccS V ⊕ (Nat × V × V)), B ⊆ˢ TB σ ∧
          (∀ b, b ∈ˢ B → GrpItemS D ψ kp Q G σ Y (gi b)) ∧
          ∀ σ' Y', R₀ σ σ' → InTupleSpace (D.w ψ) D.N (D.idx ψ (kp σ')) Y' →
            (∀ b, b ∈ˢ B → GrpItemS D ψ kp Q G σ' Y' (gi b)) →
            D.HFits ψ (kp σ') (mixT G (D.carrier ψ (kp σ')) Y') t g j fs

/-- **One frame constructor's accessibility, at every index tuple** (`FrameCtorAccS` without
the index tuple's membership: the walked constructor's support does not read it, and the
node kit's `trans` has none). -/
@[expose] def FrameCtorAccTS (w : Nat) (Q : Nat → Nat → Prop) (nP : Nat) (R₀ : FrameRelS V)
    (G : Nat → Prop) (g j : Nat) : Prop :=
  ∃ TB : (Nat → V) → V, (∀ σ, SmallAtS w (TB σ)) ∧ InvOnF (fun l => l < nP) TB ∧
    ∀ σ σ₀ Y, R₀ σ σ₀ → InTupleSpace (D.w ψ) D.N (D.idx ψ (kp σ)) Y →
      ∀ t fs, D.HFits ψ (kp σ) (mixT G (D.carrier ψ (kp σ)) Y) t g j fs →
        ∃ (B : V) (gi : V → OccS V ⊕ (Nat × V × V)), B ⊆ˢ TB σ ∧
          (∀ b, b ∈ˢ B → GrpItemS D ψ kp Q G σ Y (gi b)) ∧
          ∀ σ' Y', R₀ σ σ' → InTupleSpace (D.w ψ) D.N (D.idx ψ (kp σ')) Y' →
            (∀ b, b ∈ˢ B → GrpItemS D ψ kp Q G σ' Y' (gi b)) →
            D.HFits ψ (kp σ') (mixT G (D.carrier ψ (kp σ')) Y') t g j fs

end Defs

variable {D : LfpDatumS V} {ψ : Name → Nat} {kp : (Nat → V) → List V}

theorem FrameCtorAccTS.toS {w : Nat} {Q : Nat → Nat → Prop} {nP : Nat} {R₀ : FrameRelS V}
    {G : Nat → Prop} {g j : Nat} (h : FrameCtorAccTS D ψ kp w Q nP R₀ G g j) :
    FrameCtorAccS D ψ kp w Q nP R₀ G g j :=
  let ⟨TB, h1, h2, h3⟩ := h
  ⟨TB, h1, h2, fun σ σ₀ Y hr hY t _ fs hf => h3 σ σ₀ Y hr hY t fs hf⟩

/-! ## The frame from its constructors -/

set_option maxHeartbeats 800000 in
-- one `lfpP_acc_group` at the enclosing frame, its five obligations unfolded
/-- **The frame's accessibility from its constructors'** (the old `frameAccOut_of`): the group
operator mixed into the carrier (`mixT`) is jointly accessible in the enclosing frame and the
group's components (`AccJointG`, from the constructors' supports through the clause's `fibre`),
so its least tuple — the carrier on the group (`lfpTuple_mixT`) — is accessible in the enclosing
frame (`lfpP_acc_group`); the bound is the paths over the constructors' bounds. -/
theorem frameAccOutS_of {M : Name → List Nat → V} (h : LfpClauseS M D) {w : Nat}
    {Q : Nat → Nat → Prop} {nP : Nat} {R₀ : FrameRelS V} {G : Nat → Prop}
    (hGk : ∀ c, G c → c < D.N) (hfit : ∀ σ σ', R₀ σ σ' → KeyFitS D ψ kp σ)
    (hsymm : R₀.Symm)
    (hIs : ∀ σ σ', R₀ σ σ' → ∀ m, G m → D.idx ψ (kp σ) m = D.idx ψ (kp σ') m)
    (hper : ∀ g j, G g → j < D.nctors g → FrameCtorAccS D ψ kp w Q nP R₀ G g j) :
    FrameAccOutS D ψ kp w Q nP R₀ G := by
  classical
  haveI : Nonempty (OccS V) := ⟨(0, [], empty)⟩
  -- the constructors' bounds, as functions
  let TBt : Nat → Nat → (Nat → V) → V := fun g j =>
    if hgj : G g ∧ j < D.nctors g then Classical.choose (hper g j hgj.1 hgj.2) else fun _ => empty
  have hTB : ∀ g j (hG : G g) (hj : j < D.nctors g),
      (∀ σ, SmallAtS w (TBt g j σ)) ∧ InvOnF (fun l => l < nP) (TBt g j) ∧
      ∀ σ σ₀ Y, R₀ σ σ₀ → InTupleSpace (D.w ψ) D.N (D.idx ψ (kp σ)) Y →
        ∀ t, t ∈ˢ D.idx ψ (kp σ) g → ∀ fs,
          D.HFits ψ (kp σ) (mixT G (D.carrier ψ (kp σ)) Y) t g j fs →
          ∃ (B : V) (gi : V → OccS V ⊕ (Nat × V × V)), B ⊆ˢ TBt g j σ ∧
            (∀ b, b ∈ˢ B → GrpItemS D ψ kp Q G σ Y (gi b)) ∧
            ∀ σ' Y', R₀ σ σ' → InTupleSpace (D.w ψ) D.N (D.idx ψ (kp σ')) Y' →
              (∀ b, b ∈ˢ B → GrpItemS D ψ kp Q G σ' Y' (gi b)) →
              D.HFits ψ (kp σ') (mixT G (D.carrier ψ (kp σ')) Y') t g j fs := by
    intro g j hG hj
    have e : TBt g j = Classical.choose (hper g j hG hj) := by
      simp only [TBt, dite_eq_left (show G g ∧ j < D.nctors g from ⟨hG, hj⟩)]
    rw [e]
    exact Classical.choose_spec (hper g j hG hj)
  have hTBsz : ∀ g j σ, SmallAtS w (TBt g j σ) := by
    intro g j σ hw
    by_cases hgj : G g ∧ j < D.nctors g
    · exact (hTB g j hgj.1 hgj.2).1 σ hw
    · simp only [TBt, dite_eq_right hgj]; exact empty_mem_tg w
  have hTBinv : ∀ g j, InvOnF (fun l => l < nP) (TBt g j) := by
    intro g j
    by_cases hgj : G g ∧ j < D.nctors g
    · exact (hTB g j hgj.1 hgj.2).2.1
    · simp only [TBt, dite_eq_right hgj]; exact InvOnF.const _ _
  -- the bound of the joint accessibility
  let A0 : (Nat → V) → V := fun σ =>
    finUnionS (fun c => finUnionS (fun j => TBt c j σ) (D.nctors c)) D.N
  have hA0 : ∀ σ, SmallAtS w (A0 σ) := fun σ hw =>
    finUnionS_mem hw fun c _ => finUnionS_mem hw fun j _ => hTBsz c j σ hw
  -- the joint accessibility of the group operator
  have hacc : AccJointG (D.w ψ) D.N (fun p => D.idx ψ (kp p)) (fun p => ∃ p₀, R₀ p p₀) R₀
      (fun p o => AdmS Q o ∧ HoldsF p o) G
      (fun p Y => D.Φ ψ (kp p) (mixT G (D.carrier ψ (kp p)) Y)) A0 := by
    rintro p Y ⟨p₀, hp⟩ hY m hm hGm i hiI x hx
    have hs := hfit p p₀ hp
    have hmix := mixT_mem (G := G) (C := D.carrier ψ (kp p)) (lfpTuple_mem _ _ _ _) hY
    obtain ⟨j, fs, hf, rfl⟩ := (h.fibre ψ (kp p) hs _ hmix m hm i hiI x).mp hx
    obtain ⟨B, gi, hB, hgi, htr⟩ := (hTB m j hGm hf.1).2.2 p p₀ Y hp hY i hiI fs hf
    refine ⟨B, gi, fun b hb => ?_, hgi, fun p' Y' hR' ⟨p₀', hp'⟩ hY' hitems => ?_⟩
    · exact subset_finUnionS (f := fun c => finUnionS (fun j => TBt c j p) (D.nctors c)) hm _
        (subset_finUnionS (f := fun j => TBt m j p) hf.1 _ (hB b hb))
    · have hf' := htr p' Y' hR' hY' hitems
      have hmix' := mixT_mem (G := G) (C := D.carrier ψ (kp p')) (lfpTuple_mem _ _ _ _) hY'
      exact (h.fibre ψ (kp p') (hfit p' p₀' hp') _ hmix' m hm i
        (by rw [← hIs p p' hR' m hGm]; exact hiI) _).mpr ⟨j, fs, hf', rfl⟩
  have hmain := lfpP_acc_group (O := OccS V) (w := D.w ψ) (kY := D.N)
    (IsY := fun p => D.idx ψ (kp p)) (Sp := fun p => ∃ p₀, R₀ p p₀) (Rp := R₀)
    (HasP := fun p o => AdmS Q o ∧ HoldsF p o) (G := G)
    (Θ := fun p Y => D.Φ ψ (kp p) (mixT G (D.carrier ψ (kp p)) Y)) (A := A0)
    hIs
    (fun p ⟨p₀, hp⟩ => ⟨_, mixT_isClosed (G := G) (h.closed (hfit p p₀ hp)) (h.mono (hfit p p₀ hp))
      (h.maps ψ (kp p) (hfit p p₀ hp))⟩)
    (fun p ⟨p₀, hp⟩ => mixT_mapsTuple (h.maps ψ (kp p) (hfit p p₀ hp)) (lfpTuple_mem _ _ _ _))
    (fun p ⟨p₀, hp⟩ => (h.acc ψ (kp p) (hfit p p₀ hp)).elim fun A' hA' =>
      ⟨A', accTuple_mixT (G := G) hA'.2 (lfpTuple_mem _ _ _ _)⟩) hacc
  -- the carrier on the group is the mixed operator's least tuple
  have hcarr : ∀ σ σ₀, R₀ σ σ₀ → ∀ c, G c →
      lfpTuple (D.w ψ) D.N (D.idx ψ (kp σ))
          (fun Y => D.Φ ψ (kp σ) (mixT G (D.carrier ψ (kp σ)) Y)) c = D.carrier ψ (kp σ) c :=
    fun σ σ₀ hr c hc => lfpTuple_mixT (h.closed (hfit σ σ₀ hr)) (h.mono (hfit σ σ₀ hr))
      (h.maps ψ (kp σ) (hfit σ σ₀ hr)) c (hGk c hc) hc
  refine ⟨fun σ => accPaths (A0 σ), fun σ hw => accPaths_mem hw (hA0 σ hw), fun σ σ' hag => ?_,
    fun c hc σ σ₀ hr t ht x hx => ?_⟩
  · show accPaths (A0 σ) = accPaths (A0 σ')
    have : A0 σ = A0 σ' := by
      show finUnionS _ _ = finUnionS _ _
      congr 1; funext c; congr 1; funext j
      exact hTBinv c j σ σ' hag
    rw [this]
  · rw [← hcarr σ σ₀ hr c hc] at hx
    obtain ⟨B, g, hB, hg', htr⟩ := hmain σ ⟨σ₀, hr⟩ c (hGk c hc) hc t ht x hx
    refine ⟨B, g, hB, hg', fun σ' hr' hheld => ?_⟩
    have hx' := htr σ' hr' ⟨σ, hsymm σ σ' hr'⟩ fun b hb => ⟨(hg' b hb).1, hheld b hb⟩
    rwa [hcarr σ' σ (hsymm σ σ' hr') c hc] at hx'

/-! ## Moving a frame's accessibility -/

/-- A frame's accessibility on a smaller group. -/
theorem FrameAccOutS.mono {w : Nat} {Q : Nat → Nat → Prop} {nP : Nat} {R₀ : FrameRelS V}
    {G G' : Nat → Prop} (h : FrameAccOutS D ψ kp w Q nP R₀ G) (hG : ∀ c, G' c → G c) :
    FrameAccOutS D ψ kp w Q nP R₀ G' := by
  obtain ⟨A, hA, hinv, hacc⟩ := h
  exact ⟨A, hA, hinv, fun c hc => hacc c (hG c hc)⟩

/-- **Transport along a frame map** (a cache hit's truncation, the old `frameAccOut_unextend`):
a map carrying the relation into the relation, keeping the key's values, the parameters and the
held admissible items, carries the accessibility back, at any wider admissibility. -/
theorem FrameAccOutS.comap {w : Nat} {Q Q' : Nat → Nat → Prop} {nP : Nat}
    {R₀ R : FrameRelS V} {G : Nat → Prop} (h : FrameAccOutS D ψ kp w Q nP R₀ G)
    (f : (Nat → V) → Nat → V) (hR : ∀ σ σ', R σ σ' → R₀ (f σ) (f σ'))
    (hkp : ∀ σ, kp (f σ) = kp σ) (hpar : ∀ σ l, l < nP → f σ l = σ l)
    (hQ : ∀ i n, Q i n → Q' i n) (hH : ∀ σ o, AdmS Q o → (HoldsF (f σ) o ↔ HoldsF σ o)) :
    FrameAccOutS D ψ kp w Q' nP R G := by
  obtain ⟨A, hA, hinv, hacc⟩ := h
  refine ⟨fun σ => A (f σ), fun σ => hA _, fun σ σ' hag => hinv _ _ fun l hl => ?_,
    fun c hc σ σ₀ hr t ht x hx => ?_⟩
  · rw [hpar σ l hl, hpar σ' l hl]; exact hag l hl
  · rw [← hkp σ] at ht hx
    obtain ⟨B, g, hB, hg, hs⟩ := hacc c hc (f σ) (f σ₀) (hR σ σ₀ hr) t ht x hx
    refine ⟨B, g, hB, fun b hb => ⟨hQ _ _ (hg b hb).1, (hH σ _ (hg b hb).1).mp (hg b hb).2⟩,
      fun σ' hr' hheld => ?_⟩
    rw [← hkp σ']
    exact hs (f σ') (hR σ σ' hr') fun b hb => (hH σ' _ (hg b hb).1).mpr (hheld b hb)

/-! ## Monotonicity from accessibility -/

/-- **The carrier grows where the held items grow** (the old `carrier_le_on_group'`, now a
corollary of accessibility): at related frames where every admissible item held at the first is
held at the second, the group's carrier at the first's key values lies below the second's. -/
theorem FrameAccOutS.famLe {w : Nat} {Q : Nat → Nat → Prop} {nP : Nat} {R₀ : FrameRelS V}
    {G : Nat → Prop} (h : FrameAccOutS D ψ kp w Q nP R₀ G) {σ σ' : Nat → V} (hR : R₀ σ σ')
    (hgrow : ∀ o, AdmS Q o → HoldsF σ o → HoldsF σ' o) {c : Nat} (hc : G c) :
    FamLe (D.idx ψ (kp σ) c) (D.carrier ψ (kp σ) c) (D.carrier ψ (kp σ') c) := by
  obtain ⟨_, -, -, hacc⟩ := h
  intro t ht x hx
  obtain ⟨B, g, -, hg, hs⟩ := hacc c hc σ σ' hR t ht x hx
  exact hs σ' hR fun b hb => hgrow _ (hg b hb).1 (hg b hb).2

open Classical in
/-- **A container constructor's hole fits move to the larger carrier** (`LfpClauseS.
carrier_le_on_group'`'s `hwalk`, from one constructor's accessibility — the old `ctor_transfer`
from `posD_mono` is not needed): at related frames whose key values are `ps` and `ps'`, the
group's index sets agreeing, where every admissible enclosing item held at the first frame is
held at the second, a fit at the tuple that is the larger carrier on the group (the smaller off
it) is a fit at the larger carrier. -/
theorem hwalk_of_frameCtorAccS {w : Nat}
    {Q : Nat → Nat → Prop} {nP : Nat} {R₀ : FrameRelS V} {G : Nat → Prop}
    {σ σ' : Nat → V} (hR : R₀ σ σ')
    (hidx : ∀ g, g < D.N → G g → D.idx ψ (kp σ) g = D.idx ψ (kp σ') g)
    (hgrow : ∀ o, AdmS Q o → HoldsF σ o → HoldsF σ' o) {g j : Nat}
    (hacc : FrameCtorAccS D ψ kp w Q nP R₀ G g j) {t : V} (ht : t ∈ˢ D.idx ψ (kp σ) g)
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
  obtain ⟨_, -, -, hsup⟩ := hacc
  obtain ⟨B, gi, -, hgi, htr⟩ := hsup σ σ' _ hR hY t ht fs (by rw [hmm]; exact hf)
  have := htr σ' (D.carrier ψ (kp σ')) hR (lfpTuple_mem _ _ _ _) fun b hb => by
    have hb' := hgi b hb
    revert hb'
    unfold GrpItemS
    cases gi b with
    | inl o => exact fun ⟨hQ, hH⟩ => ⟨hQ, hgrow o hQ hH⟩
    | inr o =>
      rintro ⟨hG, h1, h2, h3⟩
      refine ⟨hG, h1, by rw [← hidx o.1 h1 hG]; exact h2, ?_⟩
      have e : mixT G (D.carrier ψ (kp σ)) (D.carrier ψ (kp σ')) o.1 = D.carrier ψ (kp σ') o.1 := by
        unfold mixT; rw [ite_eq_left hG]
      rw [← e]; exact h3
  rwa [mixT_self] at this

open Classical in
/-- **`hwalk_of_frameCtorAccS` at every index tuple** (from `FrameCtorAccTS`). -/
theorem hwalk_of_frameCtorAccTS {w : Nat}
    {Q : Nat → Nat → Prop} {nP : Nat} {R₀ : FrameRelS V} {G : Nat → Prop}
    {σ σ' : Nat → V} (hR : R₀ σ σ')
    (hidx : ∀ g, g < D.N → G g → D.idx ψ (kp σ) g = D.idx ψ (kp σ') g)
    (hgrow : ∀ o, AdmS Q o → HoldsF σ o → HoldsF σ' o) {g j : Nat}
    (hacc : FrameCtorAccTS D ψ kp w Q nP R₀ G g j) {t : V} {fs : List V}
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
  obtain ⟨_, -, -, hsup⟩ := hacc
  obtain ⟨B, gi, -, hgi, htr⟩ := hsup σ σ' _ hR hY t fs (by rw [hmm]; exact hf)
  have := htr σ' (D.carrier ψ (kp σ')) hR (lfpTuple_mem _ _ _ _) fun b hb => by
    have hb' := hgi b hb
    revert hb'
    unfold GrpItemS
    cases gi b with
    | inl o => exact fun ⟨hQ, hH⟩ => ⟨hQ, hgrow o hQ hH⟩
    | inr o =>
      rintro ⟨hG, h1, h2, h3⟩
      refine ⟨hG, h1, by rw [← hidx o.1 h1 hG]; exact h2, ?_⟩
      have e : mixT G (D.carrier ψ (kp σ)) (D.carrier ψ (kp σ')) o.1 = D.carrier ψ (kp σ') o.1 := by
        unfold mixT; rw [ite_eq_left hG]
      rw [← e]; exact h3
  rwa [mixT_self] at this

open Classical in
/-- **The container case of the carrier's growth, closed by accessibility**
(`LfpClauseS.carrier_le_on_group'` with its `hwalk` from `hwalk_of_frameCtorAccS`): the group's
constructors accessible along the relation, the group's index sets agreeing, the held items
growing, the group's carrier at the first frame's key values lies below the second's. -/
theorem carrier_le_on_group_of_acc {M : Name → List Nat → V} (h : LfpClauseS M D) {w : Nat}
    {Q : Nat → Nat → Prop} {nP : Nat} {R₀ : FrameRelS V} {G : Nat → Prop}
    {σ σ' : Nat → V} (hR : R₀ σ σ') (hs : KeyFitS D ψ kp σ) (hs' : KeyFitS D ψ kp σ')
    (hidx : ∀ g, g < D.N → G g → D.idx ψ (kp σ) g = D.idx ψ (kp σ') g)
    (hgrow : ∀ o, AdmS Q o → HoldsF σ o → HoldsF σ' o)
    (hacc : ∀ g j, G g → j < D.nctors g → FrameCtorAccS D ψ kp w Q nP R₀ G g j) :
    ∀ g, g < D.N → G g → FamLe (D.idx ψ (kp σ) g) (D.carrier ψ (kp σ) g) (D.carrier ψ (kp σ') g) :=
  h.carrier_le_on_group' hs hs' G hidx fun g _ hG _ ht j _ hf =>
    hwalk_of_frameCtorAccS hR hidx hgrow (hacc g j hG hf.1) ht hf

/-! ## The leaf -/

/-- **A container instance is accessible along a hole relation at whose frames it is a graded
type** (the old `accConcl_of_frameAccOut`): its reading is the carrier's component at the key's
values and the index tuple (`contLeafS`), the indices hole-free; at a `Type`-valued block no
element of a carrier is the point (`injNePt`), so the point's stability is vacuous; accessibility
is the frame's, along the relation at its fitting pairs, with the frame's bound (it reads the
parameters only). -/
theorem accConclS_of_frameAccOutS {env : Env} (m : EnvModelS V env) (hD : D ∈ m.lfpBlocks)
    {mm : Nat} (hmm : mm < D.k) (hnd : D.lps.Nodup) {us : List Level}
    (hul : us.length = D.lps.length) {ds is : List Expr} (hlenP : ds.length = D.nP)
    (hlenI : is.length = D.nIdx mm) {φ : Name → Nat} {w : Nat} {ctx : NestCtx}
    {prog : List NestHole} {P : (Nat → V) → Prop} {R : FrameRelS V}
    (hR : HoleRelAS w ctx prog P R)
    (hP : FrameDomS m.M φ P (Expr.mkAppN (.const (D.member mm) us) (ds ++ is)))
    (hisC : ∀ x ∈ is, ConstOnF R (evalF m.M φ x))
    (hwD : ∀ σ σ', fitRelS D (keyLvS D φ us) (keyValsS m.M φ ds) R σ σ' →
      ∀ is, FitsS (D.ids mm (keyLvS D φ us) (keyValsS m.M φ ds σ)) is → D.w (keyLvS D φ us) = w)
    (hacc : FrameAccOutS D (keyLvS D φ us) (keyValsS m.M φ ds) w (HoleQS ctx prog) ctx.nP
      (fitRelS D (keyLvS D φ us) (keyValsS m.M φ ds) R) (· = mm)) :
    AccConclS w ctx prog (Expr.mkAppN (.const (D.member mm) us) (ds ++ is)) R
      (evalF m.M φ (Expr.mkAppN (.const (D.member mm) us) (ds ++ is))) := by
  obtain ⟨hC, -⟩ := m.lfp_ok D hD
  have hmN : mm < D.N := Nat.lt_of_lt_of_le hmm hC.kN
  have hleaf := fun σ (hσ : P σ) => contLeafS m hD hmm hnd hul hlenP hlenI (hP σ hσ).2
  have hisv : ∀ σ σ', R σ σ' → keyValsS m.M φ is σ = keyValsS m.M φ is σ' := fun σ σ' hr =>
    List.map_congr_left fun x hx => hisC x hx σ σ' hr
  have hfr : ∀ σ σ', R σ σ' → fitRelS D (keyLvS D φ us) (keyValsS m.M φ ds) R σ σ' :=
    fun σ σ' hr => ⟨hr, (hleaf σ (hR.dom σ σ' hr).1).1, (hleaf σ' (hR.dom σ σ' hr).2).1⟩
  obtain ⟨A, hA, hinv, hacc⟩ := hacc
  refine ⟨fun hw σ σ' hr hpt => ?_, A, fun σ σ₀ hr x _ hx => ?_, fun σ _ _ => hA σ,
    hinv.mono fun l hl => Or.inr hl⟩
  · exfalso
    obtain ⟨hfp, hfi, he⟩ := hleaf σ (hR.dom σ σ' hr).1
    change (pt : V) ∈ˢ eval m.M φ σ ρ₀ _ at hpt
    rw [he] at hpt
    obtain ⟨j, fs, -, hj⟩ := hC.carrier_case hfp hmN (ptAt_mkTower_mem hfi) hpt
    exact hC.injNePt _ (by rw [hwD σ σ' (hfr σ σ' hr) _ hfi]; exact hw) mm j fs hj.symm
  · obtain ⟨hfp, hfi, he⟩ := hleaf σ (hR.dom σ σ₀ hr).1
    change x ∈ˢ eval m.M φ σ ρ₀ _ at hx
    rw [he] at hx
    obtain ⟨B, g, hB, hg, hs⟩ := hacc mm rfl σ σ₀ (hfr σ σ₀ hr) _ (ptAt_mkTower_mem hfi) x hx
    refine ⟨B, g, hB, hg, fun σ' hr' hh => ?_⟩
    obtain ⟨-, -, he'⟩ := hleaf σ' (hR.dom σ σ' hr').2
    change x ∈ˢ eval m.M φ σ' ρ₀ _
    rw [he', ← hisv σ σ' hr']
    exact hs σ' (hfr σ σ' hr') hh

end ConLeche.Model
