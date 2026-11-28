module

public import ConLeche.Model.Env.BlockLfpTupS
public import ConLeche.SetModel.TeleAccS
import ConLeche.SetModel.Access

public section

/-!
# The hole fit is ACCESSIBLE, from its constructors' telescopes (task NOTERM, L5 Block)

`Model/Env/LfpAcc.lean` on the value datum.  The hole fit of an lfp datum is accessible
(`LfpDatumS.FitAcc`) with ONE set of the level as soon as every constructor's field telescope —
a flat family of domains over the holes (`teleOfDom`, `SetModel/TeleAccS.lean`), agreeing with
the datum's `fields` at the holes of every tuple of the space — is accessible along the
ACCESSIBILITY RELATION (`accRel`: the hole lists of any two tuples of the space), with own
bounds and ordinary domains that read no hole (`fitAcc_holes`).

* **The relation** relates the hole lists of any two tuples; it is symmetric, reflexive on the
  space, and at a `Type`-valued block its holes at their full arity never hold the point
  (`accRel_ptFree`).
* **Items are occurrences**: a held member item at a fitting index list is an occurrence of the
  tuple (`occOf`, `inTup_occOf`), and an occurrence held by another tuple holds the item at its
  holes (`holds_of_inTup`); off a fit an item is held alike at every tuple's holes
  (`holds_of_nofit`, `appList_lamTele_nofit`).

An item names its member directly (the old ones named a frame position, `k - 1 - t`), so the
position arithmetic of the old module goes.
-/

namespace ConLeche.Model
open ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS TeleEq towerSet mkTower ptAt ptAt_mkTower_mem)
open ConLeche (Name)

universe w

variable {V : Type w} [SetTheory V]

/-! ## A finite union -/

/-- A finite union. -/
noncomputable def finUnionS (f : Nat → V) : Nat → V
  | 0 => empty
  | n + 1 => binUnion (finUnionS f n) (f n)

theorem subset_finUnionS {f : Nat → V} : ∀ {n i : Nat}, i < n → f i ⊆ˢ finUnionS f n
  | 0, _, h => absurd h (by omega)
  | n + 1, i, h => by
    intro x hx
    show x ∈ˢ binUnion (finUnionS f n) (f n)
    by_cases hin : i = n
    · subst hin; exact mem_binUnion.mpr (Or.inr hx)
    · exact mem_binUnion.mpr (Or.inl (subset_finUnionS (by omega) x hx))

theorem finUnionS_mem {w' : Nat} (hw : w' ≠ 0) {f : Nat → V} :
    ∀ {n : Nat}, (∀ i, i < n → f i ∈ˢ (tg w' : V)) → finUnionS f n ∈ˢ (tg w' : V)
  | 0, _ => empty_mem_tg w'
  | n + 1, h => (tg_isTGUniverse hw).binUnion_mem (empty_mem_tg w')
      (finUnionS_mem hw fun i hi => h i (by omega)) (h n (by omega))

namespace LfpDatumS

variable {D : LfpDatumS V}

/-! ## The accessibility relation on hole lists -/

variable (D) in
/-- **The accessibility relation** at the parameters: the hole lists of any two tuples of the
space. -/
@[expose] def accRel (ψ : Name → Nat) (ps : List V) : HoleRel V :=
  fun hs hs' => ∃ X Y, InTupleSpace (D.w ψ) D.N (D.idx ψ ps) X ∧
    InTupleSpace (D.w ψ) D.N (D.idx ψ ps) Y ∧ hs = D.holes ψ ps X ∧ hs' = D.holes ψ ps Y

variable (D) in
/-- **The member holes at their full arity.** -/
@[expose] def MemberQ : Nat → Nat → Prop := fun t n => t < D.k ∧ n = D.nIdx t

theorem accRel_symm {ψ : Name → Nat} {ps : List V} {hs hs' : List V}
    (h : D.accRel ψ ps hs hs') : D.accRel ψ ps hs' hs := by
  obtain ⟨X, Y, hX, hY, rfl, rfl⟩ := h
  exact ⟨Y, X, hY, hX, rfl, rfl⟩

theorem accRel_refl {ψ : Name → Nat} {ps : List V} {X : Nat → V}
    (hX : InTupleSpace (D.w ψ) D.N (D.idx ψ ps) X) :
    D.accRel ψ ps (D.holes ψ ps X) (D.holes ψ ps X) :=
  ⟨X, X, hX, hX, rfl, rfl⟩

/-! ## Items and occurrences -/

variable (D) in
/-- **The occurrence of a member item**: the member, the index tuple, the value. -/
@[expose] noncomputable def occOf (ψ : Name → Nat) (o : OccS V) : Nat × V × V :=
  (o.1, ptAt (D.u o.1 ψ) (mkTower o.2.1), o.2.2)

/-- **A held item at a fitting index list is an occurrence.** -/
theorem inTup_occOf (hkN : D.k ≤ D.N) {ψ : Name → Nat} {ps : List V} {X : Nat → V}
    {o : OccS V} (hQ : AdmS D.MemberQ o) (hfit : FitsS (D.ids o.1 ψ ps) o.2.1)
    (hH : HoldsS (D.holes ψ ps X) o) : InTup D.N (D.idx ψ ps) X (D.occOf ψ o) := by
  obtain ⟨t, vs, y⟩ := o
  obtain ⟨ht, -⟩ := hQ
  unfold HoldsS at hH
  simp only at hH hfit ⊢
  rw [holes_getD ht, holeVal_app hfit] at hH
  exact ⟨show t < D.N by omega, ptAt_mkTower_mem hfit, hH⟩

/-- **An occurrence held by another tuple holds the item at its holes** (at a fitting list). -/
theorem holds_of_inTup {ψ : Name → Nat} {ps : List V} {X' : Nat → V} {o : OccS V}
    (hQ : AdmS D.MemberQ o) (hfit : FitsS (D.ids o.1 ψ ps) o.2.1)
    (hin : InTup D.N (D.idx ψ ps) X' (D.occOf ψ o)) : HoldsS (D.holes ψ ps X') o := by
  obtain ⟨t, vs, y⟩ := o
  obtain ⟨ht, -⟩ := hQ
  unfold HoldsS
  simp only at hfit ⊢
  rw [holes_getD ht, holeVal_app hfit]
  exact hin.2.2

/-- **Off a fitting list an item is held alike at every tuple's holes**: the hole's value there
does not read the tuple (its fibres are strict sets or truth values, never the point). -/
theorem holds_of_nofit {ψ : Name → Nat} {ps : List V} {X X' : Nat → V}
    (hX : InTupleSpace (D.w ψ) D.N (D.idx ψ ps) X)
    (hX' : InTupleSpace (D.w ψ) D.N (D.idx ψ ps) X') (hkN : D.k ≤ D.N) {o : OccS V}
    (hQ : AdmS D.MemberQ o) (hn : ¬ FitsS (D.ids o.1 ψ ps) o.2.1)
    (hH : HoldsS (D.holes ψ ps X) o) : HoldsS (D.holes ψ ps X') o := by
  obtain ⟨t, vs, y⟩ := o
  obtain ⟨ht, hlen⟩ := hQ
  unfold HoldsS at hH ⊢
  simp only at hlen hn hH ⊢
  rw [holes_getD ht] at hH ⊢
  have htN : t < D.N := by omega
  have hne : ∀ (Y : Nat → V), InTupleSpace (D.w ψ) D.N (D.idx ψ ps) Y →
      ∀ ws, FitsS (D.ids t ψ ps) ws →
        SetTheory.app (Y t) (ptAt (D.u t ψ) (mkTower ws)) ≠ pt :=
    fun Y hY ws hws =>
      (IsTy_of_mem_strictU (famSpace_app (hY t htN) (ptAt_mkTower_mem hws))).ne_pt
  unfold holeVal at hH ⊢
  rw [appList_lamTele_nofit _ (hne X' hX') (hne X hX) hlen hn]
  exact hH

/-! ## Point-free holes -/

/-- **The member holes never hold the point** along the accessibility relation (at a positive
level). -/
theorem accRel_ptFree (hkN : D.k ≤ D.N) {ψ : Name → Nat} {ps : List V} (hw : D.w ψ ≠ 0) :
    PtFreeOnS D.MemberQ (D.accRel ψ ps) := by
  rintro _ _ ⟨X, Y, hX, -, rfl, -⟩ t vs ⟨ht, hlen⟩ hpt
  have htN : t < D.N := by omega
  rw [holes_getD ht] at hpt
  unfold holeVal at hpt
  rcases appList_lamTele_full (D.ids t ψ ps)
      (fun is => SetTheory.app (X t) (ptAt (D.u t ψ) (mkTower is))) hlen with
    ⟨hf, he⟩ | ⟨-, he | he⟩
  · rw [he] at hpt
    have hs := famSpace_app (hX t htN) (ptAt_mkTower_mem (w := D.u t ψ) hf)
    exact (((mem_strictU_pos hw).mp hs).2).2 hpt
  · rw [he] at hpt
    exact not_mem_empty _ hpt
  · rw [he] at hpt
    exact not_mem_self _ hpt

/-! ## The assembly -/

/-- **The hole fit is accessible with ONE bound**, a set of the level at a `Type`-valued block
(the old `fitAcc_holeOp`): every constructor's fields with holes are, at the holes of every tuple
of the space, the flat telescope `Dom c j` (`hT`), accessible along the accessibility relation at
the member holes (`htele`); its own bounds and ordinary domains read no hole and no
non-ordinary field (`hAf`, `hF`); the result indices read alike at two tuples' holes under a list
fitting both (`hres`). -/
theorem fitAcc_holes {ψ : Name → Nat} {ps : List V} (hkN : D.k ≤ D.N)
    (Dom : Nat → Nat → Nat → List V → List V → V)
    (hT : ∀ c, c < D.N → ∀ j, j < D.nctors c → ∀ X, InTupleSpace (D.w ψ) D.N (D.idx ψ ps) X →
      TeleEq (D.fields ψ c j ps (D.holes ψ ps X))
        (teleOfDom (Dom c j) (D.holes ψ ps X) 0 (D.nF c j) []))
    (ord : Nat → Nat → Nat → Bool) (Af : Nat → Nat → Nat → List V → List V → V)
    (hAf : ∀ c, c < D.N → ∀ j, j < D.nctors c → ∀ l pre pre' hs hs', pre.length = l →
      TAgrS (ord c j) pre pre' → Af c j l pre hs = Af c j l pre' hs')
    (hF : ∀ c, c < D.N → ∀ j, j < D.nctors c → ∀ l, ord c j l = true →
      ∀ pre pre' hs hs', pre.length = l → TAgrS (ord c j) pre pre' →
        Dom c j l pre hs = Dom c j l pre' hs')
    (htele : ∀ c, c < D.N → ∀ j, j < D.nctors c →
      TeleAccS (D.w ψ) (Af c j) D.MemberQ (Dom c j) 0 (D.nF c j) [] (D.accRel ψ ps))
    (hres : ∀ c, c < D.N → ∀ j, j < D.nctors c → ∀ X X',
      InTupleSpace (D.w ψ) D.N (D.idx ψ ps) X → InTupleSpace (D.w ψ) D.N (D.idx ψ ps) X' →
      ∀ fs, FitsS (D.fields ψ c j ps (D.holes ψ ps X)) fs →
        FitsS (D.fields ψ c j ps (D.holes ψ ps X')) fs →
        D.resIdx ψ c j ps (D.holes ψ ps X) fs = D.resIdx ψ c j ps (D.holes ψ ps X') fs) :
    ∃ A, SmallAtS (D.w ψ) A ∧ D.FitAcc ψ ps A := by
  let X₀ : Nat → V := AccIter.emptyTup (D.idx ψ ps)
  let TB : Nat → Nat → V := fun c j =>
    teleBoundS (D.w ψ) (ord c j) (Af c j) (Dom c j) (D.holes ψ ps X₀) 0 (D.nF c j) []
  refine ⟨finUnionS (fun c => finUnionS (TB c) (D.nctors c)) D.N,
    fun hw => finUnionS_mem hw fun c _ => finUnionS_mem hw fun j _ =>
      teleBoundS_mem hw _ _ _ _ _ _ _, ?_⟩
  rintro X hX m hm t j fs ⟨hj, hsp, hlen, hidx⟩
  have hsp' := ((hT m hm j hj X hX).fitsS_iff).mp hsp
  obtain ⟨B, g, hB, hg, hs⟩ := teleBoundS_support (hAf m hm j hj) (hF m hm j hj) 0 (D.nF m j) []
    (D.accRel ψ ps) rfl (htele m hm j hj) (D.holes ψ ps X) (accRel_refl hX) fs hsp'
  have hTB : teleBoundS (D.w ψ) (ord m j) (Af m j) (Dom m j) (D.holes ψ ps X) 0 (D.nF m j) []
      = TB m j :=
    teleBoundS_agr (hAf m hm j hj) (hF m hm j hj) 0 _ [] [] _ _ rfl ⟨rfl, fun _ _ _ => rfl⟩
  classical
  let P : V → Prop := fun b => FitsS (D.ids (g b).1 ψ ps) (g b).2.1
  refine ⟨sep B P, fun b => D.occOf ψ (g b), fun b hb => ?_, fun b hb => ?_,
    fun X' hX' hheld => ?_⟩
  · have := hB b (sep_subset b hb)
    rw [hTB] at this
    exact subset_finUnionS (f := fun c => finUnionS (TB c) (D.nctors c)) hm _
      (subset_finUnionS hj _ this)
  · obtain ⟨hbB, hP⟩ := mem_sep.mp hb
    exact inTup_occOf hkN (hg b hbB).1 hP (hg b hbB).2
  · have hfit' := hs (D.holes ψ ps X') ⟨X, X', hX, hX', rfl, rfl⟩ fun b hb => by
      by_cases hP : P b
      · exact holds_of_inTup (hg b hb).1 hP (hheld b (mem_sep.mpr ⟨hb, hP⟩))
      · exact holds_of_nofit hX hX' hkN (hg b hb).1 hP (hg b hb).2
    have hsp'' := ((hT m hm j hj X' hX').fitsS_iff).mpr hfit'
    have hre := hres m hm j hj X X' hX hX' fs hsp hsp''
    exact ⟨hj, hsp'', by rw [← hre]; exact hlen, fun l hl => by rw [← hre]; exact hidx l hl⟩

end LfpDatumS

end ConLeche.Model
