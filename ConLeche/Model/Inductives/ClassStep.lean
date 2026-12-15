module

public import ConLeche.Model.Inductives.GenClassNodes

public section

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory SetTheory
open ConLeche.SetTheory.Tower (FitsS ptAt mkTower ptAt_mkTower_mem)
open ConLeche (Name)

universe w

variable {V : Type w} [SetTheory V]

structure ClassStep (C : TgtCls V) (K : Nat) (ihd : Nat → Nat → List V → List (GenIh V))
    (xs : List V) (P : Nat → V → V → Prop) : Prop where
  intro : ∀ c, c < K → ∀ i, i ∈ˢ C.Is xs c → ∀ j fs, C.fit xs c i j fs →
    (∀ q ∈ ihd c j fs, ∀ bs, FitsS q.tele bs →
      InTup K (C.Is xs) (C.Cr xs) (q.t, C.tupOf q.t (q.is bs), q.x bs) →
      P q.t (C.tupOf q.t (q.is bs)) (q.x bs)) →
    P c i (C.injX c j fs)

namespace ClassStep

variable {C : TgtCls V} {K : Nat} {ihd : Nat → Nat → List V → List (GenIh V)}
  {xs : List V} {P : Nat → V → V → Prop} {M : Name → List Nat → V}
  {D : LfpDatum V} {φ : Name → Nat} {ps ds : List V}

structure Instance (C : TgtCls V) (K : Nat) (xs : List V) (D : LfpDatum V)
    (φ : Name → Nat) (ps : List V) (atClass : Nat → Prop) : Prop where
  identify : ∀ c, c < K → C.Live xs c → atClass c →
    C.D c = D ∧ C.ψ c = φ ∧ C.ps c xs = ps

@[expose] def Holds (C : TgtCls V) (K : Nat) (xs : List V) (P : Nat → V → V → Prop)
    (atClass : Nat → Prop) (X : Nat → V) : Prop :=
  ∀ c, c < K → C.Live xs c → atClass c → ∀ i, i ∈ˢ C.Is xs c →
    ∀ x, x ∈ˢ app (X (C.m c)) i → P c i x

structure Restriction (D : LfpDatum V) (φ : Name → Nat) (ps ds : List V) : Prop where
  fit : FitsS (D.params φ) ds
  full : FitsS (D.params φ) ps
  idx : ∀ m, m < D.N → D.idx φ ds m = D.idx φ ps m
  lift : ∀ X, InTupleSpace (D.w φ) D.N (D.idx φ ds) X →
    TupleLe D.N (D.idx φ ds) X (D.carrier φ ps) →
    ∀ m, m < D.N → ∀ i, i ∈ˢ D.idx φ ds m → ∀ j fs, D.HFits φ ds X i m j fs →
      D.HFits φ ps (D.carrier φ ps) i m j fs

theorem Restriction.self (cl : LfpClause M D) (hp : FitsS (D.params φ) ps) :
    Restriction D φ ps ps where
  fit := hp
  full := hp
  idx := fun _ _ => rfl
  lift X hX hle m hm i _ := cl.fitsMono φ ps hp X _ hX (lfpTuple_mem _ _ _ _) hle m hm i

variable {atClass : Nat → Prop}

theorem induce (step : ClassStep C K ihd xs P) (cl : LfpClause M D)
    (I : Instance C K xs D φ ps atClass) (R : Restriction D φ ps ds)
    (fields : ∀ Y, InTupleSpace (D.w φ) D.N (D.idx φ ds) Y →
      TupleLe D.N (D.idx φ ds) Y (D.carrier φ ps) →
      Holds C K xs P atClass Y →
      ∀ c, c < K → C.Live xs c → atClass c → ∀ i, i ∈ˢ C.Is xs c →
      ∀ j fs, D.HFits φ ds Y i (C.m c) j fs → C.fit xs c i j fs →
      ∀ q ∈ ihd c j fs, ∀ bs, FitsS q.tele bs →
        InTup K (C.Is xs) (C.Cr xs) (q.t, C.tupOf q.t (q.is bs), q.x bs) →
        P q.t (C.tupOf q.t (q.is bs)) (q.x bs)) (ok : C.Ok M K) :
    Holds C K xs P atClass (D.carrier φ ds) := by
  have idx : ∀ c, c < K → C.Live xs c → atClass c →
      C.m c < D.N ∧ C.Is xs c = D.idx φ ds (C.m c) := by
    intro c hc hl ha
    have ⟨hd, hv, he⟩ := I.identify c hc hl ha
    have hm := ok.lt_N hc
    rw [hd] at hm
    refine ⟨hm, ?_⟩
    rw [TgtCls.Is_of hl, hd, hv, he, R.idx _ hm]
  have all := cl.induction R.fit
    (fun m i x => x ∈ˢ app (D.carrier φ ps m) i ∧
      ∀ c, c < K → C.Live xs c → atClass c → C.m c = m → P c i x)
  refine fun c hc hl ha i hi x hx => (all ?_ _ (idx c hc hl ha).1 _
    ((idx c hc hl ha).2 ▸ hi) _ hx).2 c hc hl ha rfl
  intro Y hY _ ih m hm t ht j fs hf
  have le : TupleLe D.N (D.idx φ ds) Y (D.carrier φ ps) :=
    fun b hb r hr y hy => (ih b hb r hr y hy).1
  have hfull := R.lift Y hY le m hm t ht j fs hf
  refine ⟨cl.inj_mem R.full hm (by rw [← R.idx m hm]; exact ht) hfull, ?_⟩
  intro a hka live hit eq
  subst m
  have ⟨hd, hv, he⟩ := I.identify a hka live hit
  have hi' : t ∈ˢ C.Is xs a := by rw [(idx a hka live hit).2]; exact ht
  have hfit : C.fit xs a t j fs := by
    rw [TgtCls.fit, hd, hv, he]
    exact hfull
  have hY' : Holds C K xs P atClass Y := by
    intro b hb hlb hab r hr y hy
    have ⟨hmb, hidx⟩ := idx b hb hlb hab
    rw [hidx] at hr
    exact (ih _ hmb _ hr _ hy).2 b hb hlb hab rfl
  have h := step.intro a hka t hi' j fs hfit
    (fields Y hY le hY' a hka live hit t hi' j fs hf hfit)
  rw [TgtCls.injX, hd, hv] at h
  exact h

theorem Holds.hole {X : Nat → V} (h : Holds C K xs P atClass X)
    (I : Instance C K xs D φ ps atClass) {c : Nat} (hc : c < K) (hl : C.Live xs c)
    (hit : atClass c) {as : List V} (fit : FitsS (D.ids (C.m c) φ ds) as)
    (hi : C.tupOf c as ∈ˢ C.Is xs c) {y : V}
    (hy : y ∈ˢ appList (D.holeVal φ ds X (C.m c)) as) :
    P c (C.tupOf c as) y := by
  have ⟨hd, hv, _⟩ := I.identify c hc hl hit
  apply h c hc hl hit _ hi
  rw [LfpDatum.holeVal_app fit] at hy
  rw [TgtCls.tupOf, TgtCls.u, hd, hv]
  exact hy

end ClassStep
end ConLeche.Model
