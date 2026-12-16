module

public import ConLeche.SetModel.NestRec
public import ConLeche.Model.Env.Lfp

public section

/-!
# The nested recursor's classes as LFP CLAUSES, on values (task NOTERM, wave B, L5 Target)

`TargetNestKit.lean` over the recorded clauses on values (`LfpDatum`/`LfpClause`,
`Model/Env/Lfp.lean`): a frame is a parameter list `ps : List V` (the class presentation is
`SClause V (List V)`); a frame satisfies the parameters when `FitsS (D.params ψ) ps` (the old
`Sat V (D.params ψ).reverse ρp`).

* `lfpSClause D ψ Is` — the clause of `D` at `ψ` as a class presentation, its index sets
  pinned at `Is`; `lfpSClauseS_okAt` — the kit's `ok`; `lfpSClauseS_carrier` — its carrier
  is the datum's.
* `pinIdx` — a class's index sets, pinned at its true frame where it is live.
* `lfpNestKit` — the kit over clause classes, `ok` proved; `trans`, `calls` and `top` (the
  premises that read the run) are the kit's own.
-/

namespace ConLeche.Model
open ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower (FitsS)

open ConLeche (Name)

universe w

variable {V : Type w} [SetTheory V]

/-! ## A clause as a class presentation -/

/-- Convert a parameter list `l : List V` to a fixed-length tuple `Fin n → V`. -/
@[expose] noncomputable def frOf (n : Nat) (l : List V) : Fin n → V :=
  fun i => l.getD i.val empty

theorem list_ofFn_frOf {n : Nat} {l : List V} (hl : l.length = n) :
    List.ofFn (frOf n l) = l := by
  apply List.ext_getElem (by simp [hl])
  intro i _ h2
  simp only [List.getElem_ofFn, frOf, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h2, Option.getD_some]

/-- **The lfp clause of `D` at `ψ` as a class presentation** over
finite parameter frames (`Fin D.nP → V`), its index sets pinned at `Is`. -/
@[expose] noncomputable def lfpSClause (D : LfpDatum V) (ψ : Name → Nat) (Is : Nat → V) :
    SClause V D.nP where
  w := D.w ψ
  N := D.N
  Is := Is
  Φ := fun ρ => D.Φ ψ (List.ofFn ρ)
  hΦ := fun ρ => D.Φ_def_at ψ (List.ofFn ρ)
  Fits := fun ρ X t c j fs => D.HFits ψ (List.ofFn ρ) X t c j fs
  inj := D.inj ψ

variable {D : LfpDatum V} {ψ : Name → Nat}
  {Is : Nat → V}

/-- The class's carrier at a frame whose index sets are `Is` is the
datum's carrier there. -/
theorem lfpSClauseS_carrier {ρ : Fin D.nP → V} (hIs : D.idx ψ (List.ofFn ρ) = Is) :
    (lfpSClause D ψ Is).carrier ρ = D.carrier ψ (List.ofFn ρ) := by
  subst hIs; rfl

theorem lfpSClauseS_carrier_list {fr : List V} (hfr : fr.length = D.nP) (hIs : D.idx ψ fr = Is) :
    (lfpSClause D ψ Is).carrier (frOf D.nP fr) = D.carrier ψ fr := by
  have heq : List.ofFn (frOf D.nP fr) = fr := list_ofFn_frOf hfr
  exact (lfpSClauseS_carrier (heq.symm ▸ hIs)).trans (congrArg (D.carrier ψ) heq)

/-- **The kit's `ok`, from the clause**: at a frame satisfying the
parameter telescope whose index sets are `Is`, the class is a clause —
monotone (`LfpClause.mono`), mapping the tuple space into itself
(`LfpClause.maps`), with a closed tuple (`LfpClause.closed`) and its fibre the fitting
constructors' injections (`fibre`). -/
theorem lfpSClauseS_okAt {M : Name → List Nat → V} (h : LfpClause M D) {ρ : Fin D.nP → V}
    (hsat : FitsS (D.params ψ) (List.ofFn ρ))
    (hIs : ∀ c, c < D.N → D.idx ψ (List.ofFn ρ) c = Is c) :
    (lfpSClause D ψ Is).OkAt ρ := by
  have hmono := h.mono hsat
  have hmaps := h.maps ψ (List.ofFn ρ) hsat
  obtain ⟨L, hL⟩ := h.closed hsat
  have hsp : ∀ X, InTupleSpace (D.w ψ) D.N Is X ↔
      InTupleSpace (D.w ψ) D.N (D.idx ψ (List.ofFn ρ)) X :=
    fun X => ⟨fun hX m hm => by rw [hIs m hm]; exact hX m hm,
      fun hX m hm => by rw [← hIs m hm]; exact hX m hm⟩
  have hle : ∀ X Y, TupleLe D.N Is X Y ↔ TupleLe D.N (D.idx ψ (List.ofFn ρ)) X Y :=
    fun X Y => ⟨fun hXY m hm => by rw [hIs m hm]; exact hXY m hm,
      fun hXY m hm => by rw [← hIs m hm]; exact hXY m hm⟩
  refine ⟨fun X Y hX hY hXY => (hle _ _).mpr (hmono X Y ((hsp X).mp hX) ((hsp Y).mp hY)
      ((hle X Y).mp hXY)), fun X hX => (hsp _).mpr (hmaps X ((hsp X).mp hX)),
    ⟨L, (hsp L).mpr hL.1, (hle _ _).mpr hL.2⟩,
    fun X hX c hc t ht x => ?_⟩
  have ht' : t ∈ˢ D.idx ψ (List.ofFn ρ) c := by rw [hIs c hc]; exact ht
  exact h.fibre ψ (List.ofFn ρ) hsat X ((hsp X).mp hX) c hc t ht' x

/-! ## The kit over clause classes -/

/-- **A class's index sets, pinned**: its clause's at its true frame if it
is live, empty otherwise (a class whose true frame does not fit its block
has no element, and the clause tells nothing there). -/
@[expose] noncomputable def pinIdx (D : LfpDatum V) (ψ : Name → Nat) (fr : List V)
    (live : Prop) : Nat → V :=
  open Classical in fun c => if live then D.idx ψ fr c else empty

theorem pinIdxS_of {fr : List V} {live : Prop} (h : live) : pinIdx D ψ fr live = D.idx ψ fr := by
  classical
  funext c; exact ite_eq_left h

theorem live_of_mem_pinIdx {fr : List V} {live : Prop} {c : Nat} {t : V}
    (h : t ∈ˢ pinIdx D ψ fr live c) : live := by
  classical
  by_cases hl : live
  · exact hl
  · simp only [pinIdx, ite_eq_right hl] at h; exact absurd h (not_mem_empty t)

/-- **The nested kit over clause classes**: class `b < nC` is the
clause of `Db b` at `ψb b`, its index sets pinned at its TRUE frame `frb b`
where it is live (`pinIdx`); it is visited at admissible parameter frames
(`Adm`, only at a live class: they satisfy the telescope and read the true
frame's index sets, `hAdm`).  `ok` is the clause's (`lfpSClauseS_okAt`);
`trans`, `calls` and `top` are the run's. -/
@[expose] noncomputable def lfpNestKit (nC : Nat) (Db : Nat → LfpDatum V)
    (ψb : Nat → Name → Nat) (frb : Nat → List V) (live : Nat → Prop) (dp : Nat → Nat) (Dd : Nat)
    (hD : ∀ b, b < nC → dp b < Dd)
    (hfr : ∀ b, b < nC → live b → (frb b).length = (Db b).nP)
    (Adm : Nat → V → List V → Prop)
    (pred : NDec V → V)
    {M : Name → List Nat → V} (hcl : ∀ b, b < nC → LfpClause M (Db b))
    (hAdm : ∀ b, b < nC → ∀ G : V, ∀ ρ : List V, Adm b G ρ → live b ∧
      FitsS ((Db b).params (ψb b)) ρ ∧
        ∀ c, c < (Db b).N → (Db b).idx (ψb b) ρ c = (Db b).idx (ψb b) (frb b) c)
    (trans : ∀ b, b < nC → ∀ G : V,
      (∀ b' c t y, nenc b' c t y ∈ˢ G →
        y ∈ˢ app ((lfpSClause (Db b') (ψb b') (pinIdx (Db b') (ψb b') (frb b') (live b'))).carrier
          (frOf (Db b').nP (frb b')) c) t) →
      ∀ ρ, Adm b G ρ → ∀ Y,
      InTupleSpace ((Db b).w (ψb b)) (Db b).N ((Db b).idx (ψb b) (frb b)) Y →
      TupleLe (Db b).N ((Db b).idx (ψb b) (frb b)) Y ((Db b).carrier (ψb b) (frb b)) →
      ∀ t c j fs, c < (Db b).N → (Db b).HFits (ψb b) ρ Y t c j fs →
        (Db b).HFits (ψb b) (frb b) ((Db b).carrier (ψb b) (frb b)) t c j fs)
    (calls : ∀ b, b < nC → ∀ G : V, ∀ ρ, Adm b G ρ → ∀ Y,
      InTupleSpace ((Db b).w (ψb b)) (Db b).N ((Db b).idx (ψb b) (frb b)) Y →
      ∀ c t j fs, c < (Db b).N → t ∈ˢ (Db b).idx (ψb b) (frb b) c →
      (Db b).HFits (ψb b) ρ Y t c j fs →
      ∀ u, u ∈ˢ pred ⟨b, c, t, j, fs⟩ → ∃ b' c' t' y, b' < nC ∧ c' < (Db b').N ∧ live b' ∧
        t' ∈ˢ (Db b').idx (ψb b') (frb b') c' ∧ u = nenc b' c' t' y ∧
        ((b' = b ∧ y ∈ˢ app (Y c') t') ∨ nenc b' c' t' y ∈ˢ G ∨
          (dp b < dp b' ∧ ∃ ρ', Adm b' (addOwn G b (Db b).N ((Db b).idx (ψb b) (frb b)) Y) ρ' ∧
            y ∈ˢ app ((lfpSClause (Db b') (ψb b') ((Db b').idx (ψb b') (frb b'))).carrier
              (frOf (Db b').nP ρ') c') t')))
    (top : ∀ b, b < nC → live b → ∀ G : V, (∀ b' c t y, b' < nC → dp b' < dp b → c < (Db b').N →
        live b' → t ∈ˢ (Db b').idx (ψb b') (frb b') c →
        y ∈ˢ app ((Db b').carrier (ψb b') (frb b') c) t → nenc b' c t y ∈ˢ G) →
      Adm b G (frb b)) :
    NestKit V where
  nC := nC
  frLen := fun b => (Db b).nP
  cl := fun b => lfpSClause (Db b) (ψb b) (pinIdx (Db b) (ψb b) (frb b) (live b))
  fr := fun b => frOf (Db b).nP (frb b)
  dp := dp
  D := Dd
  hD := hD
  Adm := fun b G ρ => Adm b G (List.ofFn ρ)
  pred := pred
  ok := fun b hb G ρ hρ => by
    obtain ⟨hl, hsat, hidx⟩ := hAdm b hb G (List.ofFn ρ) hρ
    refine lfpSClauseS_okAt (hcl b hb) hsat fun c hc => ?_
    rw [pinIdxS_of hl]; exact hidx c hc
  trans := fun b hb G hG ρ hρ Y hY hle t c j fs hc hf => by
    have hl := (hAdm b hb G (List.ofFn ρ) hρ).1
    have hfrb : (frb b).length = (Db b).nP := hfr b hb hl
    show (Db b).HFits (ψb b) (List.ofFn (frOf (Db b).nP (frb b)))
      ((lfpSClause (Db b) (ψb b) (pinIdx (Db b) (ψb b) (frb b) (live b))).carrier
        (frOf (Db b).nP (frb b))) t c j fs
    rw [list_ofFn_frOf hfrb, pinIdxS_of hl, lfpSClauseS_carrier_list hfrb rfl]
    have hY' : InTupleSpace ((Db b).w (ψb b)) (Db b).N ((Db b).idx (ψb b) (frb b)) Y := by
      have := hY; simp only [lfpSClause] at this; rw [pinIdxS_of hl] at this; exact this
    have hle' : TupleLe (Db b).N ((Db b).idx (ψb b) (frb b)) Y
        ((Db b).carrier (ψb b) (frb b)) := by
      have := hle
      change TupleLe (Db b).N (pinIdx (Db b) (ψb b) (frb b) (live b)) Y
        ((lfpSClause (Db b) (ψb b) (pinIdx (Db b) (ψb b) (frb b) (live b))).carrier
          (frOf (Db b).nP (frb b))) at this
      rw [pinIdxS_of hl, lfpSClauseS_carrier_list hfrb rfl] at this
      exact this
    exact trans b hb G hG (List.ofFn ρ) hρ Y hY' hle' t c j fs hc hf
  calls := fun b hb G ρ hρ Y hY c t j fs hc ht hf u hu => by
    have hl := (hAdm b hb G (List.ofFn ρ) hρ).1
    have hY' : InTupleSpace ((Db b).w (ψb b)) (Db b).N ((Db b).idx (ψb b) (frb b)) Y := by
      have := hY; simp only [lfpSClause] at this; rw [pinIdxS_of hl] at this; exact this
    have ht' : t ∈ˢ (Db b).idx (ψb b) (frb b) c := by
      have := ht; simp only [lfpSClause] at this; rw [pinIdxS_of hl] at this; exact this
    obtain ⟨b', c', t', y, hb', hc', hl', ht'', rfl, hcase⟩ :=
      calls b hb G (List.ofFn ρ) hρ Y hY' c t j fs hc ht' hf u hu
    refine ⟨b', c', t', y, hb', hc', ?_, rfl, ?_⟩
    · show t' ∈ˢ pinIdx (Db b') (ψb b') (frb b') (live b') c'
      rw [pinIdxS_of hl']; exact ht''
    · show (b' = b ∧ _) ∨ nenc b' c' t' y ∈ˢ G ∨ (dp b < dp b' ∧ ∃ ρ' : Fin (Db b').nP → V,
        Adm b' (addOwn G b (Db b).N (pinIdx (Db b) (ψb b) (frb b) (live b)) Y) (List.ofFn ρ') ∧
        y ∈ˢ app ((lfpSClause (Db b') (ψb b') (pinIdx (Db b') (ψb b') (frb b') (live b'))).carrier
          ρ' c') t')
      rw [pinIdxS_of hl]
      rcases hcase with h | h | ⟨hlt, ρ', hρ', hy⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · have hρ'len : ρ'.length = (Db b').nP := (hAdm b' hb' _ ρ' hρ').2.1.length_eq
        refine Or.inr (Or.inr ⟨hlt, frOf (Db b').nP ρ', ?_, ?_⟩)
        · rwa [list_ofFn_frOf hρ'len]
        · rw [pinIdxS_of hl']; exact hy
  top := fun b hb hne G hG => by
    obtain ⟨c, -, t, ht⟩ := hne
    have hl : live b := live_of_mem_pinIdx ht
    have hfrb : (frb b).length = (Db b).nP := hfr b hb hl
    show Adm b G (List.ofFn (frOf (Db b).nP (frb b)))
    rw [list_ofFn_frOf hfrb]
    refine top b hb hl G fun b' c t y hb' hdp hc hl' ht' hy => hG b' c t y hb' hdp hc ?_ ?_
    · show t ∈ˢ pinIdx (Db b') (ψb b') (frb b') (live b') c
      rw [pinIdxS_of hl']; exact ht'
    · show y ∈ˢ app ((lfpSClause (Db b') (ψb b') (pinIdx (Db b') (ψb b') (frb b') (live b'))).carrier
        (frOf (Db b').nP (frb b')) c) t
      rw [pinIdxS_of hl', lfpSClauseS_carrier_list (hfr b' hb' hl') rfl]; exact hy

end ConLeche.Model
