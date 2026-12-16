module

public import ConLeche.Model.Inductives.NestPosAcc
import ConLeche.SetModel.PiTeleSort
import ConLeche.SetModel.DefTactic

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
* **the relation** (`frameRelA R₀ hi Hv`): the enclosing relation `R₀`, each side extended by
  hole values `Hv` admits at its own enclosing frame (comparable frames, no order); at a
  recorded container block `Hv` is `grpHv`: the group's hole values at ANY tuple of the
  container's space at the key's parameter values (`frameRelA`'s `InTupleSpace … Y`);
* **the bridge** (`frameRelAS_holeRelA`): it is a hole relation of the frame's walk
  (`HoleRelA w ctx (news.reverse ++ prog)`), given that the new holes at their full arity never
  hold the point (`grpHvS_ptFree`, from `LfpDatum.accRel_ptFree`: a hole value at full arity is
  a fibre of the tuple, a strict set, or `∅`).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory (InTupleSpace)
open ConLeche.SetTheory.Tower (FitsS)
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

@[fo_def] theorem _root_.ConLeche.Sem.DefFrame.frameExt_apply {m nV : Nat} (hi : Nat)
    {σ₀ : (Fin m → V) → Nat → V} {vs : (Fin m → V) → List V}
    (hσ : DefFrame m σ₀) (hvs : DefList m nV vs) :
    DefFrame m fun env => frameExt hi (σ₀ env) (vs env) :=
  ⟨fun l => by
    by_cases hl : l < hi
    · exact (hσ.slot l).congr fun env => by simp [frameExt, hl]
    · exact (DefFun.list_getD_apply (l - hi) hvs DefFun.empty).congr fun env => by
        simp [frameExt, hl]⟩

/-- **The frame relation** (see the module docstring). -/
@[expose] def frameRelA (R₀ : FrameRel V) (hi : Nat) (Hv : (Nat → V) → List V → Prop) :
    FrameRel V :=
  fun σ σ' => ∃ σ₀ σ₀' vs vs', R₀ σ₀ σ₀' ∧ Hv σ₀ vs ∧ Hv σ₀' vs' ∧
    σ = frameExt hi σ₀ vs ∧ σ' = frameExt hi σ₀' vs'

/-- **The frames of a container frame's walk**: an enclosing frame of the relation, extended by
admitted hole values. -/
@[expose] def frameDom (R₀ : FrameRel V) (hi : Nat) (Hv : (Nat → V) → List V → Prop) :
    (Nat → V) → Prop :=
  fun σ => ∃ σ₀ σ₀' vs, R₀ σ₀ σ₀' ∧ Hv σ₀ vs ∧ σ = frameExt hi σ₀ vs

/-- The new frames' holes lie past the enclosing ones. -/
theorem hiAt_frame (ctx : NestCtx) (prog news : List NestHole) :
    ctx.hiAt (news.reverse ++ prog).length = ctx.hiAt prog.length + news.length := by
  simp only [NestCtx.hiAt, List.length_append, List.length_reverse]; omega

/-! ## The bridge -/

/-- **The frame relation is an accessibility hole relation of the frame's walk** (the old
`frameRelA_holeRelA`): the hole values admitted are as many as the new frames (`hlen`), at a
`Type`-valued block a new hole at its full arity never holds the point (`hpt`), `pt`-hitting
spines are stable (`hptHit`), and `Hv` is definable (`hHv_def`). -/
theorem frameRelAS_holeRelA {w : Nat} {ctx : NestCtx} {prog news : List NestHole}
    {P₀ : (Nat → V) → Prop} {R₀ : FrameRel V} (hR₀ : HoleRelA w ctx prog P₀ R₀)
    {Hv : (Nat → V) → List V → Prop}
    (hlen : ∀ σ₀ vs, Hv σ₀ vs → vs.length = news.length)
    (hpt : w ≠ 0 → ∀ σ₀ σ₀', R₀ σ₀ σ₀' → ∀ vs, Hv σ₀ vs → ∀ (t : Nat) (hk : NestHole),
      news[t]? = some hk → ∀ as : List V, as.length = hk.nIdx →
        ¬ (pt : V) ∈ˢ appList (vs.getD t empty) as)
    (hptHit : ∀ σ₀ σ₀', R₀ σ₀ σ₀' → ∀ vs vs', Hv σ₀ vs → Hv σ₀' vs' →
      ∀ (t : Nat) (hk : NestHole), news[t]? = some hk → ∀ as : List V, as.length = hk.nIdx →
        ¬ NoPtPrefix (vs.getD t empty) as → (pt : V) ⊆ˢ appList (vs'.getD t empty) as)
    (hHv_def : ∀ {m : Nat} {σ₀ : (Fin m → V) → Nat → V} {vs : (Fin m → V) → List V},
      DefFrame m σ₀ → DefList m news.length vs → DefRel m fun env => Hv (σ₀ env) (vs env)) :
    HoleRelA w ctx (news.reverse ++ prog) (frameDom R₀ (ctx.hiAt prog.length) Hv)
      (frameRelA R₀ (ctx.hiAt prog.length) Hv) where
  dom := by
    rintro _ _ ⟨σ₀, σ₀', vs, vs', hr, hv, hv', rfl, rfl⟩
    exact ⟨⟨σ₀, σ₀', vs, hr, hv, rfl⟩, ⟨σ₀', σ₀', vs', hR₀.rrefl _ _ hr, hv', rfl⟩⟩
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
  rrefl := by
    rintro _ _ ⟨σ₀, σ₀', vs, vs', hr, hv, hv', rfl, rfl⟩
    exact ⟨σ₀', σ₀', vs', vs', hR₀.rrefl _ _ hr, hv', hv', rfl, rfl⟩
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
  ptHit := by
    rintro _ _ ⟨σ₀, σ₀', vs, vs', hr, hv, hv', rfl, rfl⟩ i as hq hnp
    have hhi0 : ctx.hiAt 0 ≤ ctx.hiAt prog.length := by simp only [NestCtx.hiAt]; omega
    rcases hq with ⟨t, ht, rfl, hn⟩ | ⟨j, hk, hj, rfl, hn⟩
    · have hlt : ctx.nP + t < ctx.hiAt prog.length := by simp only [NestCtx.hiAt]; omega
      rw [frameExt_lt hlt] at hnp ⊢
      exact hR₀.ptHit σ₀ σ₀' hr _ as (Or.inl ⟨t, ht, rfl, hn⟩) hnp
    · rw [List.reverse_append, List.reverse_reverse] at hj
      by_cases hjp : j < prog.length
      · rw [List.getElem?_append_left (by simpa using hjp)] at hj
        have hlt : ctx.hiAt 0 + j < ctx.hiAt prog.length := by simp only [NestCtx.hiAt]; omega
        rw [frameExt_lt hlt] at hnp ⊢
        exact hR₀.ptHit σ₀ σ₀' hr _ as (Or.inr ⟨j, hk, hj, rfl, hn⟩) hnp
      · rw [List.getElem?_append_right (by simpa using hjp), List.length_reverse] at hj
        have hge : ctx.hiAt prog.length ≤ ctx.hiAt 0 + j := by simp only [NestCtx.hiAt]; omega
        rw [frameExt_ge hge] at hnp ⊢
        rw [show ctx.hiAt 0 + j - ctx.hiAt prog.length = j - prog.length by
          simp only [NestCtx.hiAt]; omega] at hnp ⊢
        exact hptHit σ₀ σ₀' hr vs vs' hv hv' _ hk hj as hn hnp
  defRel := by
    let hi := ctx.hiAt prog.length
    let D := hi + news.length
    have hemp : ∀ σ σ', frameRelA R₀ hi Hv σ σ' → ∀ j, D ≤ j → σ j = empty := by
      rintro _ _ ⟨σ₀, σ₀', vs, vs', -, hv, -, rfl, -⟩ j hj
      rw [frameExt_ge (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by rw [hlen _ _ hv]; omega)]
      rfl
    have hag : (frameRelA R₀ hi Hv).AgreesAbove D := by
      rintro _ _ ⟨σ₀, σ₀', vs, vs', -, hv, hv', rfl, rfl⟩ j hj
      rw [frameExt_ge (by omega), frameExt_ge (by omega), List.getD_eq_getElem?_getD,
        List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hlen _ _ hv]; omega),
        List.getElem?_eq_none (by rw [hlen _ _ hv']; omega)]
    refine ⟨D, ⟨hag, fun tail => ?_⟩, hemp⟩
    obtain ⟨dep₀, hR₀_def, hR₀_emp⟩ := hR₀.defRel
    let M₀ := max dep₀ hi
    obtain ⟨hR₀_defM, hR₀_empM⟩ := def_lift_emptyAbove (Nat.le_max_left dep₀ hi) hR₀_def hR₀_emp
    let K := M₀ - hi
    let emptyTail : Nat → V := fun _ => empty
    by_cases htail : ∀ j, D ≤ j → tail j = empty
    · let mkFrame : (Fin D → V) → (Fin K → V) → Nat → V := fun xs a =>
        patch M₀ (fun i : Fin M₀ =>
          if h : i.val < hi then xs ⟨i.val, by omega⟩ else a ⟨i.val - hi, by omega⟩) emptyTail
      let mkVs : (Fin D → V) → List V := fun xs =>
        List.ofFn fun t : Fin news.length => xs ⟨hi + t.val, by omega⟩
      have hMkF1 : DefFrame (K + (K + (D + D))) fun w =>
          mkFrame (ftake (fdrop (fdrop w))) (ftake w) :=
        DefFrame.patch_apply (fun i => by
          split
          · exact ((DefFun.ftake_proj ⟨i.val, by omega⟩).comp fun j =>
              (DefFun.fdrop_proj j).comp fun l => DefFun.fdrop_proj l)
          · exact DefFun.ftake_proj ⟨i.val - hi, by omega⟩)
          emptyTail
      have hMkF2 : DefFrame (K + (K + (D + D))) fun w =>
          mkFrame (fdrop (fdrop (fdrop w))) (ftake (fdrop w)) :=
        DefFrame.patch_apply (fun i => by
          split
          · exact ((DefFun.fdrop_proj ⟨i.val, by omega⟩).comp fun j =>
              (DefFun.fdrop_proj j).comp fun l => DefFun.fdrop_proj l)
          · exact (DefFun.ftake_proj ⟨i.val - hi, by omega⟩).comp fun j => DefFun.fdrop_proj j)
          emptyTail
      have hMkVs1 : DefList (K + (K + (D + D))) news.length fun w =>
          mkVs (ftake (fdrop (fdrop w))) :=
        DefList.ofFn fun t =>
          (DefFun.ftake_proj ⟨hi + t.val, by omega⟩).comp fun j =>
            (DefFun.fdrop_proj j).comp fun l => DefFun.fdrop_proj l
      have hMkVs2 : DefList (K + (K + (D + D))) news.length fun w =>
          mkVs (fdrop (fdrop (fdrop w))) :=
        DefList.ofFn fun t =>
          (DefFun.fdrop_proj ⟨hi + t.val, by omega⟩).comp fun j =>
            (DefFun.fdrop_proj j).comp fun l => DefFun.fdrop_proj l
      let T1 : (Fin (K + (K + (D + D))) → V) → (Fin M₀ → V) := fun w i =>
        if h : i.val < hi then (ftake (fdrop (fdrop w))) ⟨i.val, by omega⟩
        else (ftake w) ⟨i.val - hi, by omega⟩
      let T2 : (Fin (K + (K + (D + D))) → V) → (Fin M₀ → V) := fun w i =>
        if h : i.val < hi then (fdrop (fdrop (fdrop w))) ⟨i.val, by omega⟩
        else (ftake (fdrop w)) ⟨i.val - hi, by omega⟩
      have hT1 : ∀ i : Fin M₀, DefFun (K + (K + (D + D))) fun w => T1 w i := fun i => by
        dsimp only [T1]; split <;> fo_def
      have hT2 : ∀ i : Fin M₀, DefFun (K + (K + (D + D))) fun w => T2 w i := fun i => by
        dsimp only [T2]; split <;> fo_def
      have hR₀_comp : DefRel (K + (K + (D + D))) fun w =>
          R₀ (mkFrame (ftake (fdrop (fdrop w))) (ftake w))
            (mkFrame (fdrop (fdrop (fdrop w))) (ftake (fdrop w))) :=
        DefRelCtx.comp (α := (Fin M₀ → V) × (Fin M₀ → V)) (hR₀_defM.2 emptyTail)
          (T := fun w => (T1 w, T2 w)) (fun idx => by fo_def [hT1, hT2])
      have hHv1 : DefRel (K + (K + (D + D))) fun w =>
          Hv (mkFrame (ftake (fdrop (fdrop w))) (ftake w))
            (mkVs (ftake (fdrop (fdrop w)))) :=
        hHv_def hMkF1 hMkVs1
      have hHv2 : DefRel (K + (K + (D + D))) fun w =>
          Hv (mkFrame (fdrop (fdrop (fdrop w))) (ftake (fdrop w)))
            (mkVs (fdrop (fdrop (fdrop w)))) :=
        hHv_def hMkF2 hMkVs2
      have hEx : DefRelCtx fun p : (Fin D → V) × (Fin D → V) =>
          ∃ (a' : Fin K → V) (a : Fin K → V),
            R₀ (mkFrame p.1 a) (mkFrame p.2 a') ∧
            Hv (mkFrame p.1 a) (mkVs p.1) ∧
            Hv (mkFrame p.2 a') (mkVs p.2) := by
        unfold DefRelCtx; dsimp only [DefCtx.arity, DefCtx.decode]
        exact DefRel.exists_fin_curry (DefRel.exists_fin_curry (hR₀_comp.and (hHv1.and hHv2)))
      refine hEx.congr fun p => ?_
      have hframe_eq : ∀ (xs : Fin D → V) (a : Fin K → V),
          patch D xs tail = frameExt hi (mkFrame xs a) (mkVs xs) := by
        intro xs a; funext l
        by_cases hl1 : l < hi
        · simp [patch, frameExt, mkFrame, hl1, show l < D by omega, show l < M₀ by omega]
        · by_cases hl2 : l < D
          · simp only [patch, hl2, ↓reduceDIte, frameExt, hl1, mkVs,
              List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem (by simp; omega : l - hi < (List.ofFn fun t : Fin news.length => xs ⟨hi + t.val, by omega⟩).length),
              Option.getD_some, List.getElem_ofFn]
            exact congrArg xs (Fin.ext (by dsimp; omega))
          · rw [show patch D xs tail l = tail l by simp [patch, hl2]]
            rw [htail l (Nat.le_of_not_lt hl2), frameExt_ge (Nat.le_of_not_lt hl1),
              List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [mkVs]; omega)]
            rfl
      constructor
      · rintro ⟨a', a, hr, hv1, hv2⟩
        exact ⟨_, _, _, _, hr, hv1, hv2, hframe_eq p.1 a, hframe_eq p.2 a'⟩
      · rintro ⟨σ₀, σ₀', vs, vs', hr, hv1, hv2, h1, h2⟩
        change patch D p.1 tail = frameExt hi σ₀ vs at h1
        change patch D p.2 tail = frameExt hi σ₀' vs' at h2
        refine ⟨fun i => σ₀' (hi + i.val), fun i => σ₀ (hi + i.val), ?_⟩
        have hσ₀ : σ₀ = mkFrame p.1 (fun i => σ₀ (hi + i.val)) := by
          funext l
          by_cases hl1 : l < hi
          · have := congrFun h1 l
            simp only [patch, show l < D by omega, ↓reduceDIte, frameExt, hl1] at this
            simp [mkFrame, patch, hl1, show l < M₀ by omega, this]
          · by_cases hl2 : l < M₀
            · simp [mkFrame, patch, hl1, hl2, show hi + (l - hi) = l by omega]
            · simp [mkFrame, patch, hl2, emptyTail, hR₀_empM σ₀ σ₀' hr l (Nat.le_of_not_lt hl2)]
        have hσ₀' : σ₀' = mkFrame p.2 (fun i => σ₀' (hi + i.val)) := by
          funext l
          by_cases hl1 : l < hi
          · have := congrFun h2 l
            simp only [patch, show l < D by omega, ↓reduceDIte, frameExt, hl1] at this
            simp [mkFrame, patch, hl1, show l < M₀ by omega, this]
          · by_cases hl2 : l < M₀
            · simp [mkFrame, patch, hl1, hl2, show hi + (l - hi) = l by omega]
            · have he := hR₀_empM σ₀ σ₀' hr l (Nat.le_of_not_lt hl2)
              rw [hR₀_defM.1 σ₀ σ₀' hr l (Nat.le_of_not_lt hl2)] at he
              simp [mkFrame, patch, hl2, emptyTail, he]
        have hvs₁ : vs = mkVs p.1 := by
          apply List.ext_getElem (by simp [mkVs, hlen _ _ hv1])
          intro t ht1 ht2
          have := congrFun h1 (hi + t)
          simp only [mkVs, List.length_ofFn] at ht2
          rw [show patch D p.1 tail (hi + t) = p.1 ⟨hi + t, by omega⟩ by
                simp [patch, show hi + t < D by omega],
              frameExt_ge (by omega), Nat.add_sub_cancel_left,
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht1, Option.getD_some] at this
          simpa [mkVs] using this.symm
        have hvs₂ : vs' = mkVs p.2 := by
          apply List.ext_getElem (by simp [mkVs, hlen _ _ hv2])
          intro t ht1 ht2
          have := congrFun h2 (hi + t)
          simp only [mkVs, List.length_ofFn] at ht2
          rw [show patch D p.2 tail (hi + t) = p.2 ⟨hi + t, by omega⟩ by
                simp [patch, show hi + t < D by omega],
              frameExt_ge (by omega), Nat.add_sub_cancel_left,
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht1, Option.getD_some] at this
          simpa [mkVs] using this.symm
        rw [← hσ₀, ← hσ₀', ← hvs₁, ← hvs₂]
        exact ⟨hr, hv1, hv2⟩
    · refine (by fo_def : DefRelCtx fun _ : (Fin D → V) × (Fin D → V) => False).congr fun p =>
        ⟨False.elim, fun hR => htail fun j hj => ?_⟩
      have := hemp _ _ hR j hj
      simpa [patch, Nat.not_lt_of_ge hj] using this

/-! ## The group's hole values at a recorded container block -/

/-- **The group's hole values** at a recorded block `D`: at the key's parameter values
`kp σ₀` (the key's parameters read at the enclosing frame), the hole values of the reached
members `mms` at a tuple of the container's space. -/
@[expose] def grpHv (D : LfpDatum V) (ψ : Name → Nat) (kp : (Nat → V) → List V)
    (mms : List Nat) : (Nat → V) → List V → Prop :=
  fun σ₀ vs => ∃ Y, InTupleSpace (D.w ψ) D.N (D.idx ψ (kp σ₀)) Y ∧
    vs = mms.map (D.holeVal ψ (kp σ₀) Y)

theorem grpHvS_length {D : LfpDatum V} {ψ : Name → Nat} {kp : (Nat → V) → List V}
    {mms : List Nat} {news : List NestHole} (hl : mms.length = news.length) :
    ∀ σ₀ vs, grpHv D ψ kp mms σ₀ vs → vs.length = news.length := by
  rintro σ₀ vs ⟨Y, -, rfl⟩
  rw [List.length_map, hl]

/-- **A new hole at its member's full arity never holds the point** (`frameRelAS_holeRelA`'s
`hpt`; the old `grp_hole_full` with `accRel_ptFree`): the new frames are the reached members at
their index counts (`har`), the block `Type`-valued at the walk's level (`hwD`). -/
theorem grpHvS_ptFree {D : LfpDatum V} (hkN : D.k ≤ D.N) {ψ : Name → Nat}
    {kp : (Nat → V) → List V} {mms : List Nat} {news : List NestHole} {w : Nat}
    {R₀ : FrameRel V} (hwD : ∀ σ₀ σ₀', R₀ σ₀ σ₀' → D.w ψ = w)
    (har : ∀ (t : Nat) (hk : NestHole), news[t]? = some hk →
      t < mms.length ∧ mms.getD t 0 < D.k ∧ hk.nIdx = D.nIdx (mms.getD t 0)) :
    w ≠ 0 → ∀ σ₀ σ₀', R₀ σ₀ σ₀' → ∀ vs, grpHv D ψ kp mms σ₀ vs → ∀ (t : Nat) (hk : NestHole),
      news[t]? = some hk → ∀ as : List V, as.length = hk.nIdx →
        ¬ (pt : V) ∈ˢ appList (vs.getD t empty) as := by
  rintro hw σ₀ σ₀' hr _ ⟨Y, hY, rfl⟩ t hk hj as has
  obtain ⟨ht, hmm, hn⟩ := har t hk hj
  have hw' : D.w ψ ≠ 0 := by rw [hwD σ₀ σ₀' hr]; exact hw
  have hget : (mms.map (D.holeVal ψ (kp σ₀) Y)).getD t empty =
      (D.holes ψ (kp σ₀) Y).getD (mms.getD t 0) empty := by
    rw [LfpDatum.holes_getD hmm, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem ht, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
    rfl
  rw [hget]
  exact LfpDatum.accRel_ptFree hkN hw' _ _ (LfpDatum.accRel_refl hY) _ as ⟨hmm, by rw [has, hn]⟩

/-- **`pt`-stability along the group's hole values** (`frameRelAS_holeRelA`'s `hptHit`). -/
theorem grpHvS_ptHit {D : LfpDatum V} (hkN : D.k ≤ D.N) {ψ : Name → Nat}
    {kp : (Nat → V) → List V} {mms : List Nat} {news : List NestHole} {R₀ : FrameRel V}
    (hPi : ∀ σ₀ σ₀', R₀ σ₀ σ₀' → ∀ t < D.k,
      piTele (D.ids t ψ (kp σ₀)) (fun _ => (univ (D.w ψ) : V))
        (D.ids_def_at t ψ (kp σ₀)) (ConLeche.SetTheory.Tower.DefListFun.constV _) =
      piTele (D.ids t ψ (kp σ₀')) (fun _ => (univ (D.w ψ) : V))
        (D.ids_def_at t ψ (kp σ₀')) (ConLeche.SetTheory.Tower.DefListFun.constV _))
    (har : ∀ (t : Nat) (hk : NestHole), news[t]? = some hk →
      t < mms.length ∧ mms.getD t 0 < D.k ∧ hk.nIdx = D.nIdx (mms.getD t 0)) :
    ∀ σ₀ σ₀', R₀ σ₀ σ₀' → ∀ vs vs', grpHv D ψ kp mms σ₀ vs → grpHv D ψ kp mms σ₀' vs' →
      ∀ (t : Nat) (hk : NestHole), news[t]? = some hk → ∀ as : List V, as.length = hk.nIdx →
        ¬ NoPtPrefix (vs.getD t empty) as → (pt : V) ⊆ˢ appList (vs'.getD t empty) as := by
  rintro σ₀ σ₀' hr _ _ ⟨Y, hY, rfl⟩ ⟨Y', hY', rfl⟩ t hk hj as has hnp
  obtain ⟨ht, hmm, hn⟩ := har t hk hj
  have htN : mms.getD t 0 < D.N := Nat.lt_of_lt_of_le hmm hkN
  have hget : ∀ Z : Nat → V, ∀ ks : List V, (mms.map (D.holeVal ψ ks Z)).getD t empty =
      (D.holes ψ ks Z).getD (mms.getD t 0) empty := fun Z ks => by
    rw [LfpDatum.holes_getD hmm, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem ht, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
    rfl
  rw [hget Y (kp σ₀)] at hnp
  rw [hget Y' (kp σ₀'), LfpDatum.holes_getD hmm]
  rw [LfpDatum.holes_getD hmm] at hnp
  have hptX : appList (D.holeVal ψ (kp σ₀) Y (mms.getD t 0)) as = pt :=
    appList_eq_pt_of_not_noPtPrefix hnp
  have hne : ∀ (ks : List V) (Z : Nat → V), InTupleSpace (D.w ψ) D.N (D.idx ψ ks) Z →
      ∀ ws, FitsS (D.ids (mms.getD t 0) ψ ks) ws →
        SetTheory.app (Z (mms.getD t 0)) (ConLeche.SetTheory.Tower.ptAt (D.u (mms.getD t 0) ψ)
          (ConLeche.SetTheory.Tower.mkTower ws)) ≠ pt :=
    fun ks Z hZ ws hws =>
      (IsTy_of_mem_strictU (famSpace_app (hZ _ htN)
        (ConLeche.SetTheory.Tower.ptAt_mkTower_mem hws))).ne_pt
  have hnfit : ¬ FitsS (D.ids (mms.getD t 0) ψ (kp σ₀)) as := by
    intro hfit
    rw [LfpDatum.holeVal_app hfit] at hptX
    exact hne (kp σ₀) Y hY as hfit hptX
  unfold LfpDatum.holeVal at hptX ⊢
  rw [← appList_lamTele_nofit_tele
    (hg := ConLeche.SetTheory.Tower.DefListFun.of_defList fun _ _ _ _ _ => by fo_def)
    (hg' := ConLeche.SetTheory.Tower.DefListFun.of_defList fun _ _ _ _ _ => by fo_def)
    (hPi σ₀ σ₀' hr (mms.getD t 0) hmm)
    (hne (kp σ₀) Y hY) (hne (kp σ₀') Y' hY') (by rw [has, hn]) hnfit, hptX]
  exact Subset.refl _

/-- **First-order definability of `grpHv`** over definable frame and hole-list families. -/
theorem grpHv_def {D : LfpDatum V} (hkN : D.k ≤ D.N) {ψ : Name → Nat}
    {kp : (Nat → V) → List V} {mms : List Nat} (hmms : ∀ m ∈ mms, m < D.k)
    (hkp : ∀ {m : Nat} {σs : (Fin m → V) → Nat → V},
      DefFrame m σs → DefList m D.nP fun env => kp (σs env))
    {m : Nat} {σs : (Fin m → V) → Nat → V} {vs : (Fin m → V) → List V}
    (hσ : DefFrame m σs) (hvs : DefList m mms.length vs) :
    DefRel m fun env => grpHv D ψ kp mms (σs env) (vs env) := by
  have hkp' := hkp hσ
  have hIdx : ∀ c, c < D.N → DefFun (D.N + m) fun w =>
      D.idx ψ (kp (σs (fdrop w))) c := fun c _ =>
    DefFun.lfpDatum_idx D ψ
      ⟨fun w => hkp'.length (fdrop w),
       fun i hi => (hkp'.getD i hi).comp fun j => DefFun.fdrop_proj j⟩ c
  have hY : ∀ c, c < D.N → DefFun (V := V) (D.N + m) fun w => padTuple (ftake w) c :=
    fun c _ => DefFun.padTuple_apply (V := V) (k := D.N + m) (N := D.N) c fun i =>
      DefFun.ftake_proj i
  have hKp_drop : DefList (D.N + m) D.nP fun w => kp (σs (fdrop w)) :=
    ⟨fun w => hkp'.length (fdrop w),
     fun i hi => (hkp'.getD i hi).comp fun j => DefFun.fdrop_proj j⟩
  have hHoles : ∀ c, c < D.k → DefFun (D.N + m) fun w =>
      D.holeVal ψ (kp (σs (fdrop w))) (padTuple (ftake w)) c := fun c hc =>
    DefFun.lfpDatum_holeVal D ψ hKp_drop (hY c (Nat.lt_of_lt_of_le hc hkN))
  have hBody : DefRel (D.N + m) fun w =>
      InTupleSpace (D.w ψ) D.N (D.idx ψ (kp (σs (fdrop w)))) (padTuple (ftake w)) ∧
      ∀ t : Fin mms.length, (vs (fdrop w)).getD t.val empty =
        D.holeVal ψ (kp (σs (fdrop w))) (padTuple (ftake w)) (mms.getD t.val 0) := by
    refine DefRel.and (DefRel.inTupleSpace_apply hIdx hY) (DefRel.finForall fun t => ?_)
    have ht : mms.getD t.val 0 < D.k := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem t.isLt, Option.getD_some]
      exact hmms _ (List.getElem_mem t.isLt)
    exact DefRel.eq_apply ((hvs.getD t.val t.isLt).comp fun j => DefFun.fdrop_proj j)
      (hHoles (mms.getD t.val 0) ht)
  refine (DefRel.exists_fin_curry (k := D.N) (p := m) (R := fun xs env =>
    InTupleSpace (D.w ψ) D.N (D.idx ψ (kp (σs env))) (padTuple xs) ∧
    ∀ t : Fin mms.length, (vs env).getD t.val empty =
      D.holeVal ψ (kp (σs env)) (padTuple xs) (mms.getD t.val 0)) hBody).congr fun env => ?_
  constructor
  · rintro ⟨xs, hIn, hEq⟩
    refine ⟨padTuple xs, hIn, List.ext_getElem (by rw [hvs.length env, List.length_map])
        fun t ht1 ht2 => ?_⟩
    have := hEq ⟨t, by simpa [hvs.length env] using ht1⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht1, Option.getD_some] at this
    rw [this, List.getElem_map, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simpa [hvs.length env] using ht1), Option.getD_some]
  · rintro ⟨Y, hIn, hEq⟩
    refine ⟨fun i : Fin D.N => Y i.val, ?_, fun t => ?_⟩
    · intro c hc
      rw [padTuple_lt _ hc]
      exact hIn c hc
    · have ht : mms.getD t.val 0 < D.k := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem t.isLt, Option.getD_some]
        exact hmms _ (List.getElem_mem t.isLt)
      have hpad : D.holeVal ψ (kp (σs env)) (padTuple fun i : Fin D.N => Y i.val) (mms.getD t.val 0) =
          D.holeVal ψ (kp (σs env)) Y (mms.getD t.val 0) := by
        unfold LfpDatum.holeVal
        refine lamTele_congr _ fun is _ => ?_
        rw [padTuple_lt _ (Nat.lt_of_lt_of_le ht hkN)]
      rw [hpad, hEq, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem t.isLt, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem t.isLt]
      rfl

/-! ## Monotonicity from accessibility, over frames -/

/-- **An accessible reading grows where the holes grow** (`SetModel/TeleAccMonoS.lean` over
frames): at two related frames where every admissible item the first holds is held at the
second, a small member at the first is a member at the second — no separate monotonicity
induction (task #327). -/
theorem AccOnF.mem_of_holds {w : Nat} {Q : Nat → Nat → Prop} {R : FrameRel V}
    {A a : (Nat → V) → V} (h : AccOnF w Q R A a) {σ σ' : Nat → V} (hRs : R σ σ)
    (hR' : R σ σ') (hgrow : ∀ o, AdmS Q o → HoldsF σ o → HoldsF σ' o) {x : V}
    (hxw : SmallAt w x) (hx : x ∈ˢ a σ) : x ∈ˢ a σ' := by
  obtain ⟨B, g, -, -, hitems, ht⟩ := h σ σ hRs x hxw hx
  refine ht σ' hR' fun b hb => ?_
  obtain ⟨i, vs, y, heq, hq, hy, _⟩ := hitems b hb
  exact ⟨i, vs, y, heq, hgrow (i, vs, y) hq hy⟩

end ConLeche.Model
