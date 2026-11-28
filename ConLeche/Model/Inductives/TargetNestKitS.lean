module

public import ConLeche.SetModel.NestRec
public import ConLeche.Model.Env.LfpS

public section

/-!
# The nested recursor's classes as LFP CLAUSES, on values (task NOTERM, wave B, L5 Target)

`TargetNestKit.lean` over the recorded clauses on values (`LfpDatumS`/`LfpClauseS`,
`Model/Env/LfpS.lean`): a frame is a parameter list `ps : List V` (the class presentation is
`SClause V (List V)`); a frame satisfies the parameters when `FitsS (D.params ψ) ps` (the old
`Sat V (D.params ψ).reverse ρp`).

* `lfpSClauseS D ψ Is` — the clause of `D` at `ψ` as a class presentation, its index sets
  pinned at `Is`; `lfpSClauseS_okAt` — the kit's `ok`; `lfpSClauseS_carrier` — its carrier
  is the datum's.
* `pinIdxS` — a class's index sets, pinned at its true frame where it is live.
* `lfpNestKitS` — the kit over clause classes, `ok` proved; `trans`, `calls` and `top` (the
  premises that read the run) are the kit's own.
-/

namespace ConLeche.Model
open ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower (FitsS)

open ConLeche (Name)

universe w

variable {V : Type w} [SetTheory V]

/-! ## A clause as a class presentation -/

/-- **The lfp clause of `D` at `ψ` as a class presentation** over
parameter frames, its index sets pinned at `Is`. -/
@[expose] noncomputable def lfpSClauseS (D : LfpDatumS V) (ψ : Name → Nat) (Is : Nat → V) :
    SClause V (List V) where
  w := D.w ψ
  N := D.N
  Is := Is
  Φ := D.Φ ψ
  Fits := fun ρp X t c j fs => D.HFits ψ ρp X t c j fs
  inj := D.inj ψ

variable {D : LfpDatumS V} {ψ : Name → Nat}
  {Is : Nat → V} {ρp : List V}

/-- The class's carrier at a frame whose index sets are `Is` is the
datum's carrier there. -/
theorem lfpSClauseS_carrier (hIs : D.idx ψ ρp = Is) :
    (lfpSClauseS D ψ Is).carrier ρp = D.carrier ψ ρp := by
  subst hIs; rfl

/-- **The kit's `ok`, from the clause**: at a frame satisfying the
parameter telescope whose index sets are `Is`, the class is a clause —
monotone (`LfpClause.mono`), mapping the tuple space into itself
(`LfpClause.maps`), with a closed tuple (`LfpClause.closed`) and its fibre the fitting
constructors' injections (`fibre`). -/
theorem lfpSClauseS_okAt {M : Name → List Nat → V} (h : LfpClauseS M D) (hsat : FitsS (D.params ψ) ρp)
    (hIs : ∀ c, c < D.N → D.idx ψ ρp c = Is c) : (lfpSClauseS D ψ Is).OkAt ρp := by
  have hmono := h.mono hsat
  have hmaps := h.maps ψ ρp hsat
  obtain ⟨L, hL⟩ := h.closed hsat
  have hsp : ∀ X, InTupleSpace (D.w ψ) D.N Is X ↔ InTupleSpace (D.w ψ) D.N (D.idx ψ ρp) X :=
    fun X => ⟨fun hX m hm => by rw [hIs m hm]; exact hX m hm,
      fun hX m hm => by rw [← hIs m hm]; exact hX m hm⟩
  have hle : ∀ X Y, TupleLe D.N Is X Y ↔ TupleLe D.N (D.idx ψ ρp) X Y :=
    fun X Y => ⟨fun hXY m hm => by rw [hIs m hm]; exact hXY m hm,
      fun hXY m hm => by rw [← hIs m hm]; exact hXY m hm⟩
  refine ⟨fun X Y hX hY hXY => (hle _ _).mpr (hmono X Y ((hsp X).mp hX) ((hsp Y).mp hY)
      ((hle X Y).mp hXY)), fun X hX => (hsp _).mpr (hmaps X ((hsp X).mp hX)),
    ⟨L, (hsp L).mpr hL.1, (hle _ _).mpr hL.2⟩,
    fun X hX c hc t ht x => ?_⟩
  have ht' : t ∈ˢ D.idx ψ ρp c := by rw [hIs c hc]; exact ht
  exact h.fibre ψ ρp hsat X ((hsp X).mp hX) c hc t ht' x

/-! ## The kit over clause classes -/

/-- **A class's index sets, pinned**: its clause's at its true frame if it
is live, empty otherwise (a class whose true frame does not fit its block
has no element, and the clause tells nothing there). -/
@[expose] noncomputable def pinIdxS (D : LfpDatumS V) (ψ : Name → Nat) (fr : List V)
    (live : Prop) : Nat → V :=
  open Classical in fun c => if live then D.idx ψ fr c else empty

theorem pinIdxS_of {fr : List V} {live : Prop} (h : live) : pinIdxS D ψ fr live = D.idx ψ fr := by
  classical
  funext c; exact ite_eq_left h

theorem live_of_mem_pinIdxS {fr : List V} {live : Prop} {c : Nat} {t : V}
    (h : t ∈ˢ pinIdxS D ψ fr live c) : live := by
  classical
  by_cases hl : live
  · exact hl
  · simp only [pinIdxS, ite_eq_right hl] at h; exact absurd h (not_mem_empty t)

/-- **The nested kit over clause classes**: class `b < nC` is the
clause of `Db b` at `ψb b`, its index sets pinned at its TRUE frame `frb b`
where it is live (`pinIdxS`); it is visited at admissible parameter frames
(`Adm`, only at a live class: they satisfy the telescope and read the true
frame's index sets, `hAdm`).  `ok` is the clause's (`lfpSClauseS_okAt`);
`trans`, `calls` and `top` are the run's. -/
@[expose] noncomputable def lfpNestKitS (nC : Nat) (Db : Nat → LfpDatumS V)
    (ψb : Nat → Name → Nat) (frb : Nat → List V) (live : Nat → Prop) (dp : Nat → Nat) (Dd : Nat)
    (hD : ∀ b, b < nC → dp b < Dd)
    (Adm : Nat → (Nat → Nat → V → V → Prop) → List V → Prop)
    (pred : NDec V → V)
    {M : Name → List Nat → V} (hcl : ∀ b, b < nC → LfpClauseS M (Db b))
    (hAdm : ∀ b, b < nC → ∀ G ρ, Adm b G ρ → live b ∧
      FitsS ((Db b).params (ψb b)) ρ ∧
        ∀ c, c < (Db b).N → (Db b).idx (ψb b) ρ c = (Db b).idx (ψb b) (frb b) c)
    (trans : ∀ b, b < nC → ∀ G,
      (∀ b' c t y, G b' c t y →
        y ∈ˢ app ((lfpSClauseS (Db b') (ψb b') (pinIdxS (Db b') (ψb b') (frb b') (live b'))).carrier
          (frb b') c) t) →
      ∀ ρ, Adm b G ρ → ∀ Y,
      InTupleSpace ((Db b).w (ψb b)) (Db b).N ((Db b).idx (ψb b) (frb b)) Y →
      TupleLe (Db b).N ((Db b).idx (ψb b) (frb b)) Y ((Db b).carrier (ψb b) (frb b)) →
      ∀ t c j fs, c < (Db b).N → (Db b).HFits (ψb b) ρ Y t c j fs →
        (Db b).HFits (ψb b) (frb b) ((Db b).carrier (ψb b) (frb b)) t c j fs)
    (calls : ∀ b, b < nC → ∀ G ρ, Adm b G ρ → ∀ Y,
      InTupleSpace ((Db b).w (ψb b)) (Db b).N ((Db b).idx (ψb b) (frb b)) Y →
      ∀ c t j fs, c < (Db b).N → t ∈ˢ (Db b).idx (ψb b) (frb b) c →
      (Db b).HFits (ψb b) ρ Y t c j fs →
      ∀ u, u ∈ˢ pred ⟨b, c, t, j, fs⟩ → ∃ b' c' t' y, b' < nC ∧ c' < (Db b').N ∧ live b' ∧
        t' ∈ˢ (Db b').idx (ψb b') (frb b') c' ∧ u = nenc b' c' t' y ∧
        ((b' = b ∧ y ∈ˢ app (Y c') t') ∨ G b' c' t' y ∨
          (dp b < dp b' ∧ ∃ ρ', Adm b' (addOwn G b (Db b).N ((Db b).idx (ψb b) (frb b)) Y) ρ' ∧
            y ∈ˢ app ((lfpSClauseS (Db b') (ψb b') ((Db b').idx (ψb b') (frb b'))).carrier
              ρ' c') t')))
    (top : ∀ b, b < nC → live b → ∀ G, (∀ b' c t y, b' < nC → dp b' < dp b → c < (Db b').N →
        live b' → t ∈ˢ (Db b').idx (ψb b') (frb b') c →
        y ∈ˢ app ((Db b').carrier (ψb b') (frb b') c) t → G b' c t y) →
      Adm b G (frb b)) :
    NestKit V (List V) where
  nC := nC
  cl := fun b => lfpSClauseS (Db b) (ψb b) (pinIdxS (Db b) (ψb b) (frb b) (live b))
  fr := frb
  dp := dp
  D := Dd
  hD := hD
  Adm := Adm
  pred := pred
  ok := fun b hb G ρ hρ => by
    obtain ⟨hl, hsat, hidx⟩ := hAdm b hb G ρ hρ
    refine lfpSClauseS_okAt (hcl b hb) hsat fun c hc => ?_
    rw [pinIdxS_of hl]; exact hidx c hc
  trans := fun b hb G hG ρ hρ Y hY hle t c j fs hc hf => by
    have hl := (hAdm b hb G ρ hρ).1
    show (Db b).HFits (ψb b) (frb b)
      ((lfpSClauseS (Db b) (ψb b) (pinIdxS (Db b) (ψb b) (frb b) (live b))).carrier (frb b)) t c j fs
    rw [pinIdxS_of hl, lfpSClauseS_carrier rfl]
    have hY' : InTupleSpace ((Db b).w (ψb b)) (Db b).N ((Db b).idx (ψb b) (frb b)) Y := by
      have := hY; simp only [lfpSClauseS] at this; rw [pinIdxS_of hl] at this; exact this
    have hle' : TupleLe (Db b).N ((Db b).idx (ψb b) (frb b)) Y
        ((Db b).carrier (ψb b) (frb b)) := by
      have := hle
      simp only [SClause.carrier, lfpSClauseS] at this
      rw [pinIdxS_of hl] at this
      exact this
    exact trans b hb G hG ρ hρ Y hY' hle' t c j fs hc hf
  calls := fun b hb G ρ hρ Y hY c t j fs hc ht hf u hu => by
    have hl := (hAdm b hb G ρ hρ).1
    have hY' : InTupleSpace ((Db b).w (ψb b)) (Db b).N ((Db b).idx (ψb b) (frb b)) Y := by
      have := hY; simp only [lfpSClauseS] at this; rw [pinIdxS_of hl] at this; exact this
    have ht' : t ∈ˢ (Db b).idx (ψb b) (frb b) c := by
      have := ht; simp only [lfpSClauseS] at this; rw [pinIdxS_of hl] at this; exact this
    obtain ⟨b', c', t', y, hb', hc', hl', ht'', rfl, hcase⟩ :=
      calls b hb G ρ hρ Y hY' c t j fs hc ht' hf u hu
    refine ⟨b', c', t', y, hb', hc', ?_, rfl, ?_⟩
    · show t' ∈ˢ pinIdxS (Db b') (ψb b') (frb b') (live b') c'
      rw [pinIdxS_of hl']; exact ht''
    · show (b' = b ∧ _) ∨ G b' c' t' y ∨ (dp b < dp b' ∧ ∃ ρ', Adm b'
        (addOwn G b (Db b).N (pinIdxS (Db b) (ψb b) (frb b) (live b)) Y) ρ' ∧
        y ∈ˢ app ((lfpSClauseS (Db b') (ψb b') (pinIdxS (Db b') (ψb b') (frb b') (live b'))).carrier
          ρ' c') t')
      rw [pinIdxS_of hl]
      rcases hcase with h | h | ⟨hlt, ρ', hρ', hy⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · refine Or.inr (Or.inr ⟨hlt, ρ', hρ', ?_⟩)
        rw [pinIdxS_of hl']; exact hy
  top := fun b hb hne G hG => by
    obtain ⟨c, -, t, ht⟩ := hne
    have hl : live b := live_of_mem_pinIdxS ht
    refine top b hb hl G fun b' c t y hb' hdp hc hl' ht' hy => hG b' c t y hb' hdp hc ?_ ?_
    · show t ∈ˢ pinIdxS (Db b') (ψb b') (frb b') (live b') c
      rw [pinIdxS_of hl']; exact ht'
    · show y ∈ˢ app ((lfpSClauseS (Db b') (ψb b') (pinIdxS (Db b') (ψb b') (frb b') (live b'))).carrier
        (frb b') c) t
      rw [pinIdxS_of hl', lfpSClauseS_carrier rfl]; exact hy

end ConLeche.Model
