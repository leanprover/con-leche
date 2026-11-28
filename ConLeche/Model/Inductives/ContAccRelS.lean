module

public import ConLeche.Model.Inductives.NestPosAccS

public section

/-!
# A container frame's accessibility relation, on values (task NOTERM, L5 Cont/Pos)

The value form of `ContAccRel.lean`'s `frameRelA`/`frameRelA_holeRelA` and of
`ContFrame.lean`'s truncation (`HoleRel.drop`) and extension (`HoleRel.extend`): the top-level
bridge for a container frame's holes.

A container frame at the walk context's hole bound `hi = ctx.hiAt prog.length` walks its
constructors under the frames `news.reverse ++ prog` (one new frame per reached group-mate,
`grpNews`), its holes at the LEVELS `hi ..< hi + g` (`grpHoles`).  Over level-indexed frames:

* **truncation and extension are one map** (`frameExt hi σ₀ vs`): the enclosing frame below
  `hi`, the new holes' values from `hi`, `∅` past them.  Nothing shifts (the old
  `consList`/`FrameRel.drop`/`liftN` bookkeeping goes): the key's parameters are scoped below
  `hi`, the frame's walk opens its binders from `hi + g`;
* **the relation** (`frameRelAS R₀ hi Hv`): the enclosing relation `R₀`, each side extended by
  hole values `Hv` admits at its own enclosing frame (comparable frames, no order); at a
  recorded container block `Hv` is `grpHvS`: the group's hole values at ANY tuple of the
  container's space at the key's parameter values (`frameRelA`'s `InTupleSpace … Y`);
* **the bridge** (`frameRelAS_holeRelAS`): it is a hole relation of the frame's walk
  (`HoleRelAS w ctx (news.reverse ++ prog)`), given that the new holes at their full arity never
  hold the point (`grpHvS_ptFree`, from `LfpDatumS.accRel_ptFree`: a hole value at full arity is
  a fibre of the tuple, a strict set, or `∅`).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory (InTupleSpace)
open ConLeche (Name NestCtx NestHole)

universe w

variable {V : Type w} [SetTheory V]

/-! ## The frame map -/

/-- **A container frame's frame**: the enclosing frame below `hi`, the new holes `vs` from `hi`,
`∅` past them. -/
@[expose] noncomputable def frameExt (hi : Nat) (σ₀ : Nat → V) (vs : List V) : Nat → V :=
  fun l => if l < hi then σ₀ l else vs.getD (l - hi) empty

theorem frameExt_lt {hi : Nat} {σ₀ : Nat → V} {vs : List V} {l : Nat} (h : l < hi) :
    frameExt hi σ₀ vs l = σ₀ l := by
  unfold frameExt; rw [ite_eq_left h]

theorem frameExt_ge {hi : Nat} {σ₀ : Nat → V} {vs : List V} {l : Nat} (h : hi ≤ l) :
    frameExt hi σ₀ vs l = vs.getD (l - hi) empty := by
  unfold frameExt; rw [ite_eq_right (show ¬ l < hi by omega)]

/-- **The frame relation** (see the module docstring). -/
@[expose] def frameRelAS (R₀ : FrameRelS V) (hi : Nat) (Hv : (Nat → V) → List V → Prop) :
    FrameRelS V :=
  fun σ σ' => ∃ σ₀ σ₀' vs vs', R₀ σ₀ σ₀' ∧ Hv σ₀ vs ∧ Hv σ₀' vs' ∧
    σ = frameExt hi σ₀ vs ∧ σ' = frameExt hi σ₀' vs'

/-- **The frames of a container frame's walk**: an enclosing frame of the relation, extended by
admitted hole values. -/
@[expose] def frameDomS (R₀ : FrameRelS V) (hi : Nat) (Hv : (Nat → V) → List V → Prop) :
    (Nat → V) → Prop :=
  fun σ => ∃ σ₀ σ₀' vs, R₀ σ₀ σ₀' ∧ Hv σ₀ vs ∧ σ = frameExt hi σ₀ vs

/-- The new frames' holes lie past the enclosing ones. -/
theorem hiAt_frame (ctx : NestCtx) (prog news : List NestHole) :
    ctx.hiAt (news.reverse ++ prog).length = ctx.hiAt prog.length + news.length := by
  simp only [NestCtx.hiAt, List.length_append, List.length_reverse]; omega

/-! ## The bridge -/

/-- **The frame relation is an accessibility hole relation of the frame's walk** (the old
`frameRelA_holeRelA`): the hole values admitted are as many as the new frames (`hlen`), and at a
`Type`-valued block a new hole at its full arity never holds the point (`hpt`). -/
theorem frameRelAS_holeRelAS {w : Nat} {ctx : NestCtx} {prog news : List NestHole}
    {P₀ : (Nat → V) → Prop} {R₀ : FrameRelS V} (hR₀ : HoleRelAS w ctx prog P₀ R₀)
    {Hv : (Nat → V) → List V → Prop}
    (hlen : ∀ σ₀ vs, Hv σ₀ vs → vs.length = news.length)
    (hpt : w ≠ 0 → ∀ σ₀ σ₀', R₀ σ₀ σ₀' → ∀ vs, Hv σ₀ vs → ∀ (t : Nat) (hk : NestHole),
      news[t]? = some hk → ∀ as : List V, as.length = hk.nIdx →
        ¬ (pt : V) ∈ˢ appList (vs.getD t empty) as) :
    HoleRelAS w ctx (news.reverse ++ prog) (frameDomS R₀ (ctx.hiAt prog.length) Hv)
      (frameRelAS R₀ (ctx.hiAt prog.length) Hv) where
  dom := by
    rintro _ _ ⟨σ₀, σ₀', vs, vs', hr, hv, hv', rfl, rfl⟩
    exact ⟨⟨σ₀, σ₀', vs, hr, hv, rfl⟩, ⟨σ₀', σ₀, vs', hR₀.symm _ _ hr, hv', rfl⟩⟩
  agree := by
    rintro _ _ ⟨σ₀, σ₀', vs, vs', hr, hv, hv', rfl, rfl⟩ l hl
    rw [hiAt_frame] at hl
    by_cases hlt : l < ctx.hiAt prog.length
    · rw [frameExt_lt hlt, frameExt_lt hlt]
      exact hR₀.agree σ₀ σ₀' hr l fun ⟨h1, h2⟩ => hl ⟨h1, by omega⟩
    · have hge : ctx.hiAt prog.length + news.length ≤ l := by
        refine Nat.le_of_not_lt fun h2 => hl ⟨?_, h2⟩
        simp only [NestCtx.hiAt] at hlt ⊢; omega
      rw [frameExt_ge (by omega), frameExt_ge (by omega), List.getD_eq_getElem?_getD,
        List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hlen _ _ hv]; omega),
        List.getElem?_eq_none (by rw [hlen _ _ hv']; omega)]
  symm := by
    rintro _ _ ⟨σ₀, σ₀', vs, vs', hr, hv, hv', rfl, rfl⟩
    exact ⟨σ₀', σ₀, vs', vs, hR₀.symm _ _ hr, hv', hv, rfl, rfl⟩
  ptFree hw := by
    rintro _ _ ⟨σ₀, σ₀', vs, vs', hr, hv, hv', rfl, rfl⟩ i as hq
    have hhi0 : ctx.hiAt 0 ≤ ctx.hiAt prog.length := by simp only [NestCtx.hiAt]; omega
    rcases hq with ⟨t, ht, rfl, hn⟩ | ⟨j, hk, hj, rfl, hn⟩
    · have hlt : ctx.nP + t < ctx.hiAt prog.length := by simp only [NestCtx.hiAt]; omega
      rw [frameExt_lt hlt]
      exact (hR₀.ptFree hw) σ₀ σ₀' hr _ as (Or.inl ⟨t, ht, rfl, hn⟩)
    · rw [List.reverse_append, List.reverse_reverse] at hj
      by_cases hjp : j < prog.length
      · rw [List.getElem?_append_left (by simpa using hjp)] at hj
        have hlt : ctx.hiAt 0 + j < ctx.hiAt prog.length := by simp only [NestCtx.hiAt]; omega
        rw [frameExt_lt hlt]
        exact (hR₀.ptFree hw) σ₀ σ₀' hr _ as (Or.inr ⟨j, hk, hj, rfl, hn⟩)
      · rw [List.getElem?_append_right (by simpa using hjp), List.length_reverse] at hj
        rw [frameExt_ge (by simp only [NestCtx.hiAt]; omega),
          show ctx.hiAt 0 + j - ctx.hiAt prog.length = j - prog.length by
            simp only [NestCtx.hiAt]; omega]
        exact hpt hw σ₀ σ₀' hr vs hv _ hk hj as hn
  lrefl := by
    rintro _ _ ⟨σ₀, σ₀', vs, vs', hr, hv, -, rfl, -⟩
    exact ⟨σ₀, σ₀, vs, vs, hR₀.lrefl _ _ hr, hv, hv, rfl, rfl⟩

/-! ## The group's hole values at a recorded container block -/

/-- **The group's hole values** at a recorded block `D`: at the key's parameter values
`kp σ₀` (the key's parameters read at the enclosing frame), the hole values of the reached
members `mms` at a tuple of the container's space. -/
@[expose] def grpHvS (D : LfpDatumS V) (ψ : Name → Nat) (kp : (Nat → V) → List V)
    (mms : List Nat) : (Nat → V) → List V → Prop :=
  fun σ₀ vs => ∃ Y, InTupleSpace (D.w ψ) D.N (D.idx ψ (kp σ₀)) Y ∧
    vs = mms.map (D.holeVal ψ (kp σ₀) Y)

theorem grpHvS_length {D : LfpDatumS V} {ψ : Name → Nat} {kp : (Nat → V) → List V}
    {mms : List Nat} {news : List NestHole} (hl : mms.length = news.length) :
    ∀ σ₀ vs, grpHvS D ψ kp mms σ₀ vs → vs.length = news.length := by
  rintro σ₀ vs ⟨Y, -, rfl⟩
  rw [List.length_map, hl]

/-- **A new hole at its member's full arity never holds the point** (`frameRelAS_holeRelAS`'s
`hpt`; the old `grp_hole_full` with `accRel_ptFree`): the new frames are the reached members at
their index counts (`har`), the block `Type`-valued at the walk's level (`hwD`). -/
theorem grpHvS_ptFree {D : LfpDatumS V} (hkN : D.k ≤ D.N) {ψ : Name → Nat}
    {kp : (Nat → V) → List V} {mms : List Nat} {news : List NestHole} {w : Nat}
    {R₀ : FrameRelS V} (hwD : ∀ σ₀ σ₀', R₀ σ₀ σ₀' → D.w ψ = w)
    (har : ∀ (t : Nat) (hk : NestHole), news[t]? = some hk →
      t < mms.length ∧ mms.getD t 0 < D.k ∧ hk.nIdx = D.nIdx (mms.getD t 0)) :
    w ≠ 0 → ∀ σ₀ σ₀', R₀ σ₀ σ₀' → ∀ vs, grpHvS D ψ kp mms σ₀ vs → ∀ (t : Nat) (hk : NestHole),
      news[t]? = some hk → ∀ as : List V, as.length = hk.nIdx →
        ¬ (pt : V) ∈ˢ appList (vs.getD t empty) as := by
  rintro hw σ₀ σ₀' hr _ ⟨Y, hY, rfl⟩ t hk hj as has
  obtain ⟨ht, hmm, hn⟩ := har t hk hj
  have hw' : D.w ψ ≠ 0 := by rw [hwD σ₀ σ₀' hr]; exact hw
  have hget : (mms.map (D.holeVal ψ (kp σ₀) Y)).getD t empty =
      (D.holes ψ (kp σ₀) Y).getD (mms.getD t 0) empty := by
    rw [LfpDatumS.holes_getD hmm, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem ht, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
    rfl
  rw [hget]
  exact LfpDatumS.accRel_ptFree hkN hw' _ _ (LfpDatumS.accRel_refl hY) _ as ⟨hmm, by rw [has, hn]⟩

/-! ## Monotonicity from accessibility, over frames -/

/-- **An accessible reading grows where the holes grow** (`SetModel/TeleAccMonoS.lean` over
frames): at two related frames where every admissible item the first holds is held at the
second, a small member at the first is a member at the second — no separate monotonicity
induction (task #327). -/
theorem AccOnF.mem_of_holds {w : Nat} {Q : Nat → Nat → Prop} {R : FrameRelS V}
    {A a : (Nat → V) → V} (h : AccOnF w Q R A a) {σ σ' : Nat → V} (hRs : R σ σ)
    (hR' : R σ σ') (hgrow : ∀ o, AdmS Q o → HoldsF σ o → HoldsF σ' o) {x : V}
    (hxw : SmallAtS w x) (hx : x ∈ˢ a σ) : x ∈ˢ a σ' := by
  obtain ⟨B, g, -, hg, ht⟩ := h σ σ hRs x hxw hx
  exact ht σ' hR' fun b hb => hgrow _ (hg b hb).1 (hg b hb).2

end ConLeche.Model
