module

public import ConLeche.Model.Env.BlockLfpTup
public import ConLeche.SetModel.TeleAcc
import ConLeche.SetModel.Access
import ConLeche.SetModel.DefTactic

public section

/-!
# The hole fit is ACCESSIBLE, from its constructors' telescopes (task NOTERM, L5 Block)

`Model/Env/LfpAcc.lean` on the value datum.  The hole fit of an lfp datum is accessible
(`LfpDatum.FitAcc`) with ONE set of the level as soon as every constructor's field telescope —
a flat family of domains over the holes (`teleOfDom`, `SetModel/TeleAcc.lean`), agreeing with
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
open ConLeche.SetTheory.Tower (TeleS FitsS TeleEq towerSet mkTower ptAt ptAt_mkTower_mem
  projList DefTeleS DefListFun)
open ConLeche (Name)

universe w

variable {V : Type w} [SetTheory V]

/-! ## A finite union -/

/-- A finite union. -/
noncomputable def finUnion (f : Nat → V) : Nat → V
  | 0 => empty
  | n + 1 => binUnion (finUnion f n) (f n)

theorem subset_finUnion {f : Nat → V} : ∀ {n i : Nat}, i < n → f i ⊆ˢ finUnion f n
  | 0, _, h => absurd h (by omega)
  | n + 1, i, h => by
    intro x hx
    show x ∈ˢ binUnion (finUnion f n) (f n)
    by_cases hin : i = n
    · subst hin; exact mem_binUnion.mpr (Or.inr hx)
    · exact mem_binUnion.mpr (Or.inl (subset_finUnion (by omega) x hx))

theorem finUnionS_mem {w' : Nat} (hw : w' ≠ 0) {f : Nat → V} :
    ∀ {n : Nat}, (∀ i, i < n → f i ∈ˢ (tg w' : V)) → finUnion f n ∈ˢ (tg w' : V)
  | 0, _ => empty_mem_tg w'
  | n + 1, h => (tg_isGrothendieck hw).binUnion_mem
      (finUnionS_mem hw fun i hi => h i (by omega)) (h n (by omega))

namespace LfpDatum

variable {D : LfpDatum V}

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

/-- **The admissible member holes have a finite listing witness** (`FinQ`). -/
theorem finQ_memberQ : FinQ D.MemberQ := by
  refine ⟨(List.range D.k).map fun t => (t, D.nIdx t), fun i n => ?_⟩
  simp only [MemberQ, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨hi, rfl⟩; exact ⟨i, hi, rfl⟩
  · rintro ⟨t, ht, heq⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact ⟨ht, rfl⟩

theorem accRel_symm {ψ : Name → Nat} {ps : List V} {hs hs' : List V}
    (h : D.accRel ψ ps hs hs') : D.accRel ψ ps hs' hs := by
  obtain ⟨X, Y, hX, hY, rfl, rfl⟩ := h
  exact ⟨Y, X, hY, hX, rfl, rfl⟩

theorem accRel_refl {ψ : Name → Nat} {ps : List V} {X : Nat → V}
    (hX : InTupleSpace (D.w ψ) D.N (D.idx ψ ps) X) :
    D.accRel ψ ps (D.holes ψ ps X) (D.holes ψ ps X) :=
  ⟨X, X, hX, hX, rfl, rfl⟩

theorem accRel_length {ψ : Name → Nat} {ps hs hs' : List V} (h : D.accRel ψ ps hs hs') :
    hs.length = D.k ∧ hs'.length = D.k := by
  obtain ⟨X, Y, _, _, rfl, rfl⟩ := h
  exact ⟨holes_length _ _ _, holes_length _ _ _⟩

/-! ## Items and occurrences -/

variable (D) in
/-- **The occurrence of a member item** (encoded in `V` via `occEnc`): member, index tuple,
value. -/
@[expose] noncomputable def occOf (ψ : Name → Nat) (o : Occ V) : V :=
  occEnc o.1 (ptAt (D.u o.1 ψ) (mkTower o.2.1)) o.2.2

/-- **A held item at a fitting index list is an occurrence.** -/
theorem inTup_occOf (hkN : D.k ≤ D.N) {ψ : Name → Nat} {ps : List V} {X : Nat → V}
    {o : Occ V} (hQ : AdmS D.MemberQ o) (hfit : FitsS (D.ids o.1 ψ ps) o.2.1)
    (hH : HoldsS (D.holes ψ ps X) o) : D.occOf ψ o ∈ˢ occSpace D.N (D.idx ψ ps) X := by
  obtain ⟨t, vs, y⟩ := o
  obtain ⟨ht, -⟩ := hQ
  unfold HoldsS at hH
  simp only at hH hfit ⊢
  rw [holes_getD ht, holeVal_app hfit] at hH
  exact occEnc_mem_occSpace.mpr ⟨by omega, ptAt_mkTower_mem hfit, hH⟩

/-- **An occurrence held by another tuple holds the item at its holes** (at a fitting list). -/
theorem holds_of_inTup {ψ : Name → Nat} {ps : List V} {X' : Nat → V} {o : Occ V}
    (hQ : AdmS D.MemberQ o) (hfit : FitsS (D.ids o.1 ψ ps) o.2.1)
    (hin : D.occOf ψ o ∈ˢ occSpace D.N (D.idx ψ ps) X') : HoldsS (D.holes ψ ps X') o := by
  obtain ⟨t, vs, y⟩ := o
  obtain ⟨ht, -⟩ := hQ
  unfold HoldsS
  simp only at hfit ⊢
  rw [holes_getD ht, holeVal_app hfit]
  exact (occEnc_mem_occSpace.mp hin).2.2

/-- **Off a fitting list an item is held alike at every tuple's holes**: the hole's value there
does not read the tuple (its fibres are strict sets or truth values, never the point). -/
theorem holds_of_nofit {ψ : Name → Nat} {ps : List V} {X X' : Nat → V}
    (hX : InTupleSpace (D.w ψ) D.N (D.idx ψ ps) X)
    (hX' : InTupleSpace (D.w ψ) D.N (D.idx ψ ps) X') (hkN : D.k ≤ D.N) {o : Occ V}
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

/-! ## Point-free holes, `pt`-stability, and first-order definability of `accRel` -/

/-- **The member holes never hold the point** along the accessibility relation (at a positive
level). -/
theorem accRel_ptFree (hkN : D.k ≤ D.N) {ψ : Name → Nat} {ps : List V} (hw : D.w ψ ≠ 0) :
    PtFreeOn D.MemberQ (D.accRel ψ ps) := by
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

/-- **`pt`-stability along `D.accRel`**: when an `appList` spine hits `pt` at `hs`, `hs'` holds
every member of `pt`. -/
theorem accRel_ptHitStable (hkN : D.k ≤ D.N) {ψ : Name → Nat} {ps : List V} :
    HoleRel.PtHitStable D.MemberQ (D.accRel ψ ps) := by
  rintro _ _ ⟨X, Y, hX, hY, rfl, rfl⟩ t vs ⟨ht, hlen⟩ hnp y hy
  have htN : t < D.N := by omega
  have hptX : appList ((D.holes ψ ps X).getD t empty) vs = pt :=
    appList_eq_pt_of_not_noPtPrefix hnp
  rw [holes_getD ht] at hptX ⊢
  have hne : ∀ (Z : Nat → V), InTupleSpace (D.w ψ) D.N (D.idx ψ ps) Z →
      ∀ ws, FitsS (D.ids t ψ ps) ws →
        SetTheory.app (Z t) (ptAt (D.u t ψ) (mkTower ws)) ≠ pt :=
    fun Z hZ ws hws =>
      (IsTy_of_mem_strictU (famSpace_app (hZ t htN) (ptAt_mkTower_mem hws))).ne_pt
  have hnfit : ¬ FitsS (D.ids t ψ ps) vs := by
    intro hfit
    rw [holeVal_app hfit] at hptX
    exact hne X hX vs hfit hptX
  unfold holeVal at hptX ⊢
  rw [appList_lamTele_nofit _
    (hg' := DefListFun.of_defList fun _ _ _ _ _ => by fo_def)
    (hne Y hY) (hne X hX) hlen hnfit, hptX]
  exact hy

/-- **First-order definability of `D.accRel ψ ps`** on `Fin D.k → V` hole-list pairs. -/
theorem accRel_def {ψ : Name → Nat} {ps : List V} :
    DefRel (D.k + D.k) fun v => D.accRel ψ ps (List.ofFn (ftake v)) (List.ofFn (fdrop v)) := by
  let W := max D.N D.k
  let R : (Fin W → V) → (Fin W → V) → (Fin (D.k + D.k) → V) → Prop := fun xs ys v =>
    InTupleSpace (D.w ψ) D.N (D.idx ψ ps) (padTuple xs) ∧
    InTupleSpace (D.w ψ) D.N (D.idx ψ ps) (padTuple ys) ∧
    (∀ i : Fin D.k, ftake v i = (D.holes ψ ps (padTuple xs)).getD i.val empty) ∧
    (∀ i : Fin D.k, fdrop v i = (D.holes ψ ps (padTuple ys)).getD i.val empty)
  have hR_def : DefRel (W + (W + (D.k + D.k))) fun w =>
      R (ftake w) (ftake (fdrop w)) (fdrop (fdrop w)) := by
    dsimp only [R]
    have hX : ∀ m, m < D.N → DefFun (W + (W + (D.k + D.k))) fun w => padTuple (ftake w) m :=
      fun m _ => DefFun.padTuple_apply (V := V) (k := W + (W + (D.k + D.k))) (N := W) m
        fun i => DefFun.ftake_proj i
    have hY : ∀ m, m < D.N → DefFun (W + (W + (D.k + D.k))) fun w => padTuple (ftake (fdrop w)) m :=
      fun m _ => DefFun.padTuple_apply (V := V) (k := W + (W + (D.k + D.k))) (N := W) m
        fun i => (DefFun.ftake_proj i).comp fun j => DefFun.fdrop_proj j
    have hHX : DefList (W + (W + (D.k + D.k))) D.k fun w => D.holes ψ ps (padTuple (ftake w)) :=
      DefList.lfpDatum_holes_constPs D ψ ps fun m _ =>
        DefFun.padTuple_apply (V := V) (k := W + (W + (D.k + D.k))) (N := W) m
          fun i => DefFun.ftake_proj i
    have hHY : DefList (W + (W + (D.k + D.k))) D.k fun w =>
        D.holes ψ ps (padTuple (ftake (fdrop w))) :=
      DefList.lfpDatum_holes_constPs D ψ ps fun m _ =>
        DefFun.padTuple_apply (V := V) (k := W + (W + (D.k + D.k))) (N := W) m
          fun i => (DefFun.ftake_proj i).comp fun j => DefFun.fdrop_proj j
    have hIs : ∀ m, m < D.N → DefFun (W + (W + (D.k + D.k))) fun _ => D.idx ψ ps m :=
      fun m _ => DefFun.lfpDatum_idx_const D ψ ps m
    refine DefRel.and (DefRel.inTupleSpace_apply hIs hX)
      (DefRel.and (DefRel.inTupleSpace_apply hIs hY)
        (DefRel.and (DefRel.finForall fun i => DefRel.eq_apply
            ((DefFun.ftake_proj i).comp fun j => (DefFun.fdrop_proj j).comp fun l => DefFun.fdrop_proj l)
            (hHX.getD i.val i.isLt))
          (DefRel.finForall fun i => DefRel.eq_apply
            ((DefFun.fdrop_proj i).comp fun j => (DefFun.fdrop_proj j).comp fun l => DefFun.fdrop_proj l)
            (hHY.getD i.val i.isLt))))
  have h1 : DefRel (W + (D.k + D.k)) fun u =>
      ∃ xs : Fin W → V, R xs (ftake u) (fdrop u) :=
    DefRel.exists_fin_curry (k := W) (p := W + (D.k + D.k))
      (R := fun xs u => R xs (ftake u) (fdrop u)) hR_def
  have h2 : DefRel (D.k + D.k) fun v =>
      ∃ ys : Fin W → V, ∃ xs : Fin W → V, R xs ys v :=
    DefRel.exists_fin_curry (k := W) (p := D.k + D.k)
      (R := fun ys v => ∃ xs : Fin W → V, R xs ys v) h1
  refine h2.congr fun v => ?_
  constructor
  · rintro ⟨ys, xs, hX, hY, h1, h2⟩
    refine ⟨padTuple xs, padTuple ys, hX, hY, ?_, ?_⟩
    · refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2] using h1 ⟨i, by simp at hi1; exact hi1⟩
    · refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2] using h2 ⟨i, by simp at hi1; exact hi1⟩
  · rintro ⟨X, Y, hX, hY, h1, h2⟩
    refine ⟨fun i : Fin W => Y i.val, fun i : Fin W => X i.val, ?_, ?_, fun i => ?_, fun i => ?_⟩
    · intro m hm
      rw [padTuple_lt _ (Nat.lt_of_lt_of_le hm (Nat.le_max_left _ _))]
      exact hX m hm
    · intro m hm
      rw [padTuple_lt _ (Nat.lt_of_lt_of_le hm (Nat.le_max_left _ _))]
      exact hY m hm
    · have hhc : D.holes ψ ps (padTuple fun j : Fin W => X j.val) = D.holes ψ ps X :=
        holes_congr fun m hm => padTuple_lt _ (Nat.lt_of_lt_of_le hm (Nat.le_max_right _ _))
      rw [hhc, ← h1]
      simp [List.getD_eq_getElem?_getD]
    · have hhc : D.holes ψ ps (padTuple fun j : Fin W => Y j.val) = D.holes ψ ps Y :=
        holes_congr fun m hm => padTuple_lt _ (Nat.lt_of_lt_of_le hm (Nat.le_max_right _ _))
      rw [hhc, ← h2]
      simp [List.getD_eq_getElem?_getD]

/-! ## First-order item decoding (`occEncOf`) -/

private theorem projList_vpairChain : ∀ (vs : List V) (b : V),
    projList vs.length (vpairChain vs b) = vs
  | [], _ => rfl
  | v :: vs, b => by
    show sfst (kpair v (vpairChain vs b)) :: projList vs.length (ssnd (kpair v (vpairChain vs b))) =
      v :: vs
    rw [sfst_kpair, ssnd_kpair, projList_vpairChain vs b]

@[expose] noncomputable def occEncOfAux (D : LfpDatum V) (ψ : Name → Nat) : Nat → V → V
  | 0, _ => empty
  | t + 1, u =>
    open Classical in
    if sfst u = vnat t then
      occEnc t (ptAt (D.u t ψ) (mkTower (projList (D.nIdx t) (ssnd (ssnd u)))))
        (lastVal (ssnd (ssnd u)) (D.nIdx t))
    else occEncOfAux D ψ t u

@[fo_def] private theorem defFun_occEncOfAux (D : LfpDatum V) (ψ : Name → Nat) :
    ∀ k' : Nat, DefFun 1 fun v => occEncOfAux D ψ k' (v 0)
  | 0 => by unfold occEncOfAux; fo_def
  | t + 1 => by
    unfold occEncOfAux
    have ih := defFun_occEncOfAux D ψ t
    fo_def

variable (D) in
/-- **First-order decoding of an encoded member-hole item `occEncItem t vs y`** (`t < D.k`)
to a tuple occurrence `occEnc t (ptAt (D.u t ψ) (mkTower vs)) y`. -/
@[expose] noncomputable def occEncOf (ψ : Name → Nat) (u : V) : V :=
  occEncOfAux D ψ D.k u

@[fo_def] theorem _root_.ConLeche.SetTheory.DefFun.lfpDatum_occEncOf_apply {m : Nat}
    (D : LfpDatum V) (ψ : Name → Nat) {U : (Fin m → V) → V} (hU : DefFun m U) :
    DefFun m fun env => D.occEncOf ψ (U env) := by
  unfold occEncOf
  exact (defFun_occEncOfAux D ψ D.k).comp (Gs := fun _ => U) fun _ => hU

theorem occEncOf_occEncItem {ψ : Name → Nat} :
    ∀ (k' : Nat), k' ≤ D.k → ∀ {t : Nat}, t < k' →
      ∀ {vs : List V}, vs.length = D.nIdx t → ∀ (y : V),
      occEncOfAux D ψ k' (occEncItem t vs y) = occEnc t (ptAt (D.u t ψ) (mkTower vs)) y
  | 0, _, _, ht, _, _, _ => absurd ht (Nat.not_lt_zero _)
  | t' + 1, hk', t, ht, vs, hlen, y => by
    unfold occEncOfAux
    by_cases heq : t = t'
    · subst heq
      rw [ite_eq_left (by unfold occEncItem; rw [sfst_kpair])]
      unfold occEncItem
      rw [ssnd_kpair, ssnd_kpair]
      have hproj : projList (D.nIdx t) (encSpineY vs y) = vs := by
        rw [← hlen]; exact projList_vpairChain vs (kpair empty y)
      have hlast : lastVal (encSpineY vs y) (D.nIdx t) = y := by
        rw [← hlen]; exact lastVal_encSpineY vs y
      rw [hproj, hlast]
    · have hne : sfst (occEncItem t vs y) ≠ vnat t' := by
        unfold occEncItem
        rw [sfst_kpair]
        intro hv
        exact heq (vnat_inj hv)
      rw [ite_eq_right hne]
      exact occEncOf_occEncItem t' (by omega) (by omega) hlen y

theorem occEncOf_eq {ψ : Name → Nat} {t : Nat} (ht : t < D.k)
    {vs : List V} (hlen : vs.length = D.nIdx t) (y : V) :
    D.occEncOf ψ (occEncItem t vs y) = occEnc t (ptAt (D.u t ψ) (mkTower vs)) y :=
  occEncOf_occEncItem D.k (Nat.le_refl _) ht hlen y

/-! ## The assembly -/

/-- **The hole fit is accessible with ONE bound**, a set of the level at a `Type`-valued block
(the old `fitAcc_holeOp`): every constructor's fields with holes are, at the holes of every tuple
of the space, the flat telescope `Dom c j` (`hT`), accessible along the accessibility relation at
the member holes (`htele`); its own bounds and ordinary domains are definable (`hAf_def`,
`hDom_def`) and read no hole and no non-ordinary field (`hAf`, `hF`); the result indices read
alike at two tuples' holes under a list fitting both (`hres`). -/
theorem fitAcc_holes {ψ : Name → Nat} {ps : List V} (hkN : D.k ≤ D.N)
    (Dom : Nat → Nat → Nat → List V → List V → V)
    (hT : ∀ c, c < D.N → ∀ j, j < D.nctors c → ∀ X, InTupleSpace (D.w ψ) D.N (D.idx ψ ps) X →
      TeleEq (D.fields ψ c j ps (D.holes ψ ps X))
        (teleOfDom (Dom c j) (D.holes ψ ps X) 0 (D.nF c j) []))
    (ord : Nat → Nat → Nat → Bool) (Af : Nat → Nat → Nat → List V → List V → V)
    (hAf : ∀ c, c < D.N → ∀ j, j < D.nctors c → ∀ l pre pre' hs hs', pre.length = l →
      TAgr (ord c j) pre pre' → Af c j l pre hs = Af c j l pre' hs')
    (hF : ∀ c, c < D.N → ∀ j, j < D.nctors c → ∀ l, ord c j l = true →
      ∀ pre pre' hs hs', pre.length = l → TAgr (ord c j) pre pre' →
        Dom c j l pre hs = Dom c j l pre' hs')
    (hAf_def : ∀ c, c < D.N → ∀ j, j < D.nctors c → ∀ l hs' (m : Nat) (Pre : (Fin m → V) → List V),
      DefList m l Pre → DefFun m fun env => Af c j l (Pre env) hs')
    (hDom_def : ∀ c, c < D.N → ∀ j, j < D.nctors c → ∀ l, ord c j l = true →
      ∀ hs' (m : Nat) (Pre : (Fin m → V) → List V),
        DefList m l Pre → DefFun m fun env => Dom c j l (Pre env) hs')
    (htele : ∀ c, c < D.N → ∀ j, j < D.nctors c →
      TeleAcc (D.w ψ) (Af c j) D.MemberQ (Dom c j) 0 (D.nF c j) [] (D.accRel ψ ps))
    (hres : ∀ c, c < D.N → ∀ j, j < D.nctors c → ∀ X X',
      InTupleSpace (D.w ψ) D.N (D.idx ψ ps) X → InTupleSpace (D.w ψ) D.N (D.idx ψ ps) X' →
      ∀ fs, FitsS (D.fields ψ c j ps (D.holes ψ ps X)) fs →
        FitsS (D.fields ψ c j ps (D.holes ψ ps X')) fs →
        D.resIdx ψ c j ps (D.holes ψ ps X) fs = D.resIdx ψ c j ps (D.holes ψ ps X') fs) :
    ∃ A, SmallAt (D.w ψ) A ∧ D.FitAcc ψ ps A := by
  let X₀ : Nat → V := AccIter.emptyTup (D.idx ψ ps)
  let TB : Nat → Nat → V := fun c j =>
    teleBound (D.w ψ) (ord c j) (Af c j) (Dom c j) (D.holes ψ ps X₀) 0 (D.nF c j) []
  refine ⟨finUnion (fun c => finUnion (TB c) (D.nctors c)) D.N,
    fun hw => finUnionS_mem hw fun c _ => finUnionS_mem hw fun j _ =>
      teleBoundS_mem hw _ _ _ _ _ _ _, ?_⟩
  rintro X hX m hm t j fs ⟨hj, hsp, hlen, hidx⟩
  have hsp' := ((hT m hm j hj X hX).fitsS_iff).mp hsp
  obtain ⟨B, g, hB, hgitems, _, hs⟩ := teleBoundS_support (hAf m hm j hj) (hF m hm j hj)
    (hAf_def m hm j hj) (hDom_def m hm j hj) 0 (D.nF m j) [] (D.accRel ψ ps) rfl
    (htele m hm j hj) (D.holes ψ ps X) (accRel_refl hX) fs hsp'
  have hTB : teleBound (D.w ψ) (ord m j) (Af m j) (Dom m j) (D.holes ψ ps X) 0 (D.nF m j) []
      = TB m j :=
    teleBoundS_agr (hAf m hm j hj) (hF m hm j hj) 0 _ [] [] _ _ rfl ⟨rfl, fun _ _ _ => rfl⟩
  let P' : V → Prop := fun b =>
    ∃ ti, ∃ (_ : ti < D.k), ∃ s,
      app g b = kpair (vnat ti) (kpair (vnat (D.nIdx ti)) s) ∧
      FitsS (D.ids ti ψ ps) (projList (D.nIdx ti) s)
  have hP' : DefPred P' := by
    dsimp only [P']
    refine DefRel.depFinExists_lt D.k fun ti _ => DefRel.exists_curry ?_
    refine DefRel.and (DefRel.eq_apply (DefFun.app_apply (DefFun.const g) (DefFun.proj 1))
        (DefFun.kpair_apply (DefFun.const (vnat ti))
          (DefFun.kpair_apply (DefFun.const (vnat (D.nIdx ti))) (DefFun.proj 0)))) ?_
    exact ConLeche.SetTheory.Tower.DefRel.fitsS_apply
      (DefTeleS.lfpDatum_ids_const D ti ψ ps)
      (ConLeche.SetTheory.Tower.DefList.projList_apply (D.nIdx ti) (DefFun.proj 0))
  let B' := sep B P' (hasSep_of_defPred hP')
  let g' := graph (fun b => D.occEncOf ψ (app g b)) B'
  refine ⟨B', g', fun b hb => ?_, graph_mem_piSet fun b hb => ?_, fun X' hX' hheld => ?_⟩
  · have := hB b (sep_subset b hb)
    rw [hTB] at this
    exact subset_finUnion (f := fun c => finUnion (TB c) (D.nctors c)) hm _
      (subset_finUnion hj _ this)
  · obtain ⟨hbB, ti, hti, s, heq_o, hsp_enc⟩ := mem_sep.mp hb
    obtain ⟨i, vs, y, heq1, ⟨hi, hlen_i⟩, hy, -⟩ := hgitems b hbB
    have heq_p : occEncItem i vs y = kpair (vnat ti) (kpair (vnat (D.nIdx ti)) s) :=
      heq1.symm.trans heq_o
    unfold occEncItem at heq_p
    obtain ⟨hv_i, hrest⟩ := kpair_inj heq_p
    obtain ⟨_, rfl⟩ := kpair_inj hrest
    have hti_eq : ti = i := (vnat_inj hv_i).symm
    subst hti_eq
    have hfit : FitsS (D.ids ti ψ ps) vs := by
      have hproj : projList (D.nIdx ti) (encSpineY vs y) = vs := by
        rw [← hlen_i]; exact projList_vpairChain vs (kpair empty y)
      rwa [hproj] at hsp_enc
    rw [heq1, occEncOf_eq hi hlen_i]
    exact inTup_occOf hkN (o := (ti, vs, y)) ⟨hi, hlen_i⟩ hfit hy
  · have hfit' : FitsS (teleOfDom (Dom m j) (D.holes ψ ps X') 0 (D.nF m j) []) fs := by
      refine hs (D.holes ψ ps X') ⟨X, X', hX, hX', rfl, rfl⟩ fun b hb => ?_
      obtain ⟨i, vs, y, heq1, ⟨hi, hlen_i⟩, hy, -⟩ := hgitems b hb
      by_cases hfit : FitsS (D.ids i ψ ps) vs
      · have hb' : b ∈ˢ B' := by
          refine mem_sep.mpr ⟨hb, i, hi, encSpineY vs y, ?_, ?_⟩
          · rw [heq1, ← hlen_i]; rfl
          · have hproj : projList (D.nIdx i) (encSpineY vs y) = vs := by
              rw [← hlen_i]; exact projList_vpairChain vs (kpair empty y)
            rwa [hproj]
        have hheld' := hheld b hb'
        dsimp only [g'] at hheld'
        rw [app_graph hb', heq1, occEncOf_eq hi hlen_i] at hheld'
        have hholds : HoldsS (D.holes ψ ps X') (i, vs, y) :=
          holds_of_inTup ⟨hi, hlen_i⟩ hfit hheld'
        exact ⟨i, vs, y, heq1, hholds⟩
      · have hholdsX : HoldsS (D.holes ψ ps X) (i, vs, y) := hy
        have hholdsX' : HoldsS (D.holes ψ ps X') (i, vs, y) :=
          holds_of_nofit hX hX' hkN ⟨hi, hlen_i⟩ hfit hholdsX
        exact ⟨i, vs, y, heq1, hholdsX'⟩
    have hsp'' := ((hT m hm j hj X' hX').fitsS_iff).mpr hfit'
    have hre := hres m hm j hj X X' hX hX' fs hsp hsp''
    exact ⟨hj, hsp'', by rw [← hre]; exact hlen, fun l hl => by rw [← hre]; exact hidx l hl⟩

end LfpDatum

end ConLeche.Model
