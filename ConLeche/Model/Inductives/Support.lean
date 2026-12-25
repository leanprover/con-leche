module

public import ConLeche.Model.Inductives.RootRead
public import ConLeche.Model.Inductives.WalkLift
public import ConLeche.Model.Env.LfpAcc
import ConLeche.Model.Inductives.SupportNested
import ConLeche.Model.Inductives.Fields
import ConLeche.Model.Inductives.PrefixCheck
import ConLeche.SetModel.Access

public section

/-!
# The hole fit is accessible

`Stored.support` proves the `support` field of `Positive` (Positive.lean): at fitting
parameters, the hole fit (`LfpDatum.HFits`) is accessible with a bound in the block's universe
(`LfpDatum.FitAcc`), the closure witness of `SetModel/Access.lean`.  For each constructor,
`walkLift` (WalkLift.lean) along the root relation `RootRel` gives supports made of hole
items, with each field's support from `supportField` (SupportNested.lean).  `rootTransfer`
turns hole items into occurrences in the tuple (`InTup`), and the bound is the union over all
constructors.  `blockInstall` uses `Stored.support`.
-/

namespace ConLeche.Model.IndSig

variable {lim : Nat}
open Sem SetModel SetTheory Tower

universe w
variable {V : Type w} [SetTheory V] {env env₂ : Env} {block : List ConstantInfo}
  {raw : BlockShape} (I : IndSig lim env block raw env₂) {M : Name → List Nat → V}
  {ψ : Name → Nat} {ps : List V} {X : Nat → V}

/-- **The root relation**: the valuations `rootVal ψ ps X` and `rootVal ψ ps Y` at two tuples
`X`, `Y` of the tuple space, with the parameters `ps` below `nP` and the tuple's member holes
above. -/
inductive RootRel (M : Name → List Nat → V) (ψ : Name → Nat) (ps : List V) : SupportFrames V where
  | intro {X Y} :
    InTupleSpace ((I.datum M).w ψ) (I.datum M).N ((I.datum M).idx ψ ps) X →
    InTupleSpace ((I.datum M).w ψ) (I.datum M).N ((I.datum M).idx ψ ps) Y →
    RootRel M ψ ps (I.rootVal (M := M) ψ ps X) (I.rootVal (M := M) ψ ps Y)

/-- A hole item of the walk as an item of the block's holes: its level less the parameter
count. -/
@[expose] def rootItem (o : Occ V) : Occ V := (o.1 - I.p.nP, o.2)

theorem rootN : I.gen.ctx.nP = I.p.nP := by rw [I.rootCtx.1]; rfl

/-- An admissible item of the root walk is an admissible member item, held at `rootVal` exactly
when the tuple's holes hold it. -/
theorem rootAdm {o : Occ V} (adm : SupportAdm I.gen.ctx [] o) :
    AdmS (I.datum M).MemberQ (I.rootItem o) ∧
    (supportHolds (I.rootVal (M := M) ψ ps X) o ↔
      HoldsS ((I.datum M).holes ψ ps X) (I.rootItem o)) := by
  cases adm with
  | intro atH len =>
    have ⟨lo, hi⟩ := nestHoleAt_some atH
    rw [nestHoleAt_root atH hi] at len
    rw [I.rootN] at lo
    change o.1 < I.gen.ctx.hiAt 0 at hi
    rw [I.rootHi] at hi
    have lt : o.1 - I.p.nP < I.p.k := by omega
    refine ⟨⟨lt, ?_⟩, ?_⟩
    · change o.2.1.length = I.gen.ctx.nIdxs.getD (o.1 - I.gen.ctx.nP) 0 at len
      rw [I.rootN, I.rootCtx.1] at len
      have hc : o.1 - I.p.nP < I.p.members.length := lt
      change o.2.1.length = I.p.nIdxs.getD _ _ at len
      change o.2.1.length = (I.member (o.1 - I.p.nP)).nIdx
      simpa [BlockShape.nIdxs, member, List.getD_eq_getElem?_getD, List.getElem?_map, hc] using len
    have lenH : o.1 - I.p.nP < ((I.datum M).holes ψ ps X).length := by
      rw [LfpDatum.holes_length]; exact lt
    have atSlot := setFs_at (σ := setFs σ₀ 0 ps) (i := I.p.nP) _ lenH
    rw [Nat.add_sub_of_le lo] at atSlot
    unfold supportHolds rootVal HoldsS rootItem
    rw [atSlot]

/-- **`RootRel` is a support relation** of the walk's root context. -/
theorem rootRel (M : Name → List Nat → V) (ψ : Name → Nat) (ps : List V) :
    SupportRel ((I.datum M).w ψ) I.gen.ctx [] (I.RootRel M ψ ps) := by
  constructor
  · intro _ _ h l hl
    cases h with
    | intro x y =>
      rw [I.rootN, List.length_nil, I.rootHi] at hl
      unfold rootVal
      by_cases lo : l < I.p.nP
      · rw [setFs_lt _ lo, setFs_lt _ lo]
      rw [setFs_ge _ (by rw [LfpDatum.holes_length]; change I.p.nP + I.p.k ≤ l; omega),
        setFs_ge (i := I.p.nP) _ (by rw [LfpDatum.holes_length]; change I.p.nP + I.p.k ≤ l; omega)]
  · intro _ _ h; cases h with | intro x y => exact .intro y x
  · intro _ _ h; cases h with | intro x _ => exact .intro x x
  intro hw _ _ h o adm
  cases h with
  | @intro X Y x y =>
    have point : SupportAdm I.gen.ctx [] (o.1, o.2.1, (pt : V)) := by
      cases adm with | intro a b => exact .intro a b
    have ⟨q, eq⟩ := I.rootAdm (M := M) (ψ := ψ) (ps := ps) (X := X) point
    exact fun held => LfpDatum.holes_ptFree (Nat.le_refl _) hw x (I.rootItem o).1 o.2.1
      q (eq.mp held)

/-- **From hole items to occurrences in the tuple**: a support of a constructor's hole fit made
of root items held at `X` gives one made of occurrences in `X` (`InTup`), under the same
bound.  An item whose indices do not fit the index telescope is held alike at every tuple and
is dropped. -/
theorem rootTransfer {D : LfpDatum V} {c j : Nat} {t : V} {fs : List V} {A : V}
    (same : I.datum M = D) (hX : InTupleSpace (D.w ψ) D.N (D.idx ψ ps) X)
    (hf : D.HFits ψ ps X t c j fs) {B : V} {g : V → Occ V} (sub : B ⊆ˢ A)
    (ok : ∀ b, b ∈ˢ B → SupportAdm I.gen.ctx [] (g b) ∧
      supportHolds (I.rootVal (M := M) ψ ps X) (g b))
    (lift : ∀ Y, InTupleSpace (D.w ψ) D.N (D.idx ψ ps) Y →
      (∀ b, b ∈ˢ B → supportHolds (I.rootVal (M := M) ψ ps Y) (g b)) →
      FitsS (D.fields ψ c j ps (D.holes ψ ps Y)) fs ∧
      D.resIdx ψ c j ps (D.holes ψ ps X) fs = D.resIdx ψ c j ps (D.holes ψ ps Y) fs) :
    ∃ (C : V) (f : V → Nat × V × V), C ⊆ˢ A ∧
      (∀ b, b ∈ˢ C → InTup D.N (D.idx ψ ps) X (f b)) ∧
      ∀ Y, InTupleSpace (D.w ψ) D.N (D.idx ψ ps) Y →
        (∀ b, b ∈ˢ C → InTup D.N (D.idx ψ ps) Y (f b)) → D.HFits ψ ps Y t c j fs := by
  classical
  subst D
  let D := I.datum M
  let item := fun b => I.rootItem (g b)
  let P := fun b => FitsS (D.ids (item b).1 ψ ps) (item b).2.1
  have atX := fun b hb => I.rootAdm (M := M) (ψ := ψ) (ps := ps) (X := X) (ok b hb).1
  refine ⟨sep B P, fun b => D.occOf ψ (item b), fun b hb => sub _ (sep_subset _ hb),
    fun b hb => ?_, fun Y hY held => ?_⟩
  · have ⟨mem, fit⟩ := mem_sep.mp hb
    exact LfpDatum.inTup_occOf (Nat.le_refl _) (atX b mem).1 fit ((atX b mem).2.mp (ok b mem).2)
  have ⟨fit, eq⟩ := lift Y hY fun b hb => by
    apply (I.rootAdm (ok b hb).1).2.mpr
    by_cases p : P b
    · exact LfpDatum.holds_of_inTup (atX b hb).1 p (held b (mem_sep.mpr ⟨hb, p⟩))
    exact LfpDatum.holds_of_nofit hX hY (Nat.le_refl _) (atX b hb).1 p
      ((atX b hb).2.mp (ok b hb).2)
  exact ⟨hf.1, fit, eq ▸ hf.2.2⟩

variable {I}

/-- **The hole fit is accessible** (the `support` field of `Positive`): at fitting parameters
there is a bound, small at the block's universe, with which `LfpDatum.FitAcc` holds. -/
theorem Stored.support (S : I.Stored) (m : EnvModel V env) (off : OffBase env m.M)
    (a : EnvModel V I.E) (ha : a.M = I.heads m.M) (ag : AgreeOn env m.M a.M)
    (cover : LfpCover a I.gen.ctx.names) (ψ : Name → Nat) (ps : List V) (hp : FitsS ((I.datum m.M).params ψ) ps) :
    ∃ A, SmallAt ((I.datum m.M).w ψ) A ∧ (I.datum m.M).FitAcc ψ ps A := by
  classical
  let D := I.datum m.M
  let space := InTupleSpace (D.w ψ) D.N (D.idx ψ ps)
  have inputs := S.headInputs m off (S.formersExt m.wf) a ha
  have claims := harvestClaims_of_inputs (lim := lim) (inputs ψ)
  have lookup : ∀ n, I.gen.ctx.find? n = I.E.find? n := by rw [I.rootCtx.1]; exact fun _ => rfl
  have height : D.w ψ = I.gen.ctx.sort.eval ψ := by
    rw [I.rootCtx.1]; exact I.height_eq ⟨0, I.gen.hk⟩ ψ
  have placed : ∀ σ τ, I.RootRel m.M ψ ps σ τ →
      ∃ X, space X ∧ σ = I.rootVal (M := m.M) ψ ps X := by
    intro _ _ h
    cases h with | intro x _ => exact ⟨_, x, rfl⟩
  have each : ∀ c j, ∃ A : V, SmallAt (D.w ψ) A ∧ ∀ X, space X → c < D.N →
      ∀ t fs, D.HFits ψ ps X t c j fs →
        ∃ (B : V) (g : V → Nat × V × V), B ⊆ˢ A ∧
          (∀ b, b ∈ˢ B → InTup D.N (D.idx ψ ps) X (g b)) ∧
          ∀ Y, space Y → (∀ b, b ∈ˢ B → InTup D.N (D.idx ψ ps) Y (g b)) →
            D.HFits ψ ps Y t c j fs := by
    intro c j
    by_cases hc : c < D.N
    case neg => exact ⟨empty, fun _ => empty_mem_tg _, fun _ _ h => (hc h).elim⟩
    by_cases hj : j < D.nctors c
    case neg => exact ⟨empty, fun _ => empty_mem_tg _, fun _ _ _ _ _ h => (hj h.1).elim⟩
    let i : Fin I.p.members.length := ⟨c, hc⟩
    rw [I.ctorCount m.M i] at hj
    let k : Fin I.p.members[i.val].ctors.length := ⟨j, hj⟩
    have ⟨ts, ⟨nds, res, tele, norm, u4, _, free⟩, _⟩ := I.walkData.1 i k
    rw [norm] at u4
    rw [← congrArg Prod.snd (I.entry_eq i k)] at tele u4
    have h0 : space (AccIter.emptyTup (D.idx ψ ps)) := AccIter.emptyTup_mem
    have fr := (I.rootTyped m off a claims ag hp h0 i k).1
    have read := I.rootRead m a ag hp i k
    have safe : WalkSafe (D.w ψ) (I.RootRel m.M ψ ps) a.M ψ (I.entry i k).2 (I.ctor i k).opened := by
      constructor
      · intro σ h
        obtain ⟨X, hX, rfl⟩ := placed σ σ h
        exact (I.rootTyped m off a claims ag hp hX i k).2
      intro σ h hw
      obtain ⟨X, hX, rfl⟩ := placed σ σ h
      rw [(read X).1]
      exact S.fieldBound m off hp hX (I.dataSort hw) i k
    have ⟨A, inv, small, transfer⟩ := walkLift a.wf claims
      (I.rootRel m.M ψ ps) tele fr safe u4 free fun l _ e kind nd us _ field rel ok _ =>
        supportField inputs cover lookup height field rel (Nat.le_add_right _ _) ok
    refine ⟨A (setFs σ₀ 0 ps), small _, ?_⟩
    intro X hX _ t fs hf
    have fit : FitsS (D.fields ψ i k ps (D.holes ψ ps X)) fs := hf.2.1
    rw [← (read X).1] at fit
    have ⟨B, g, sub, ok, lift⟩ := transfer _ (.intro hX hX) fs fit
    rw [inv _ (setFs σ₀ 0 ps) (fun l lt => setFs_lt _ (I.rootN ▸ lt))] at sub
    refine I.rootTransfer (M := m.M) rfl hX hf sub ok fun Y hY held => ?_
    have ⟨hy, eq⟩ := lift _ (.intro hX hY) held
    rw [(read Y).1] at hy
    exact ⟨hy, ((read X).2 fs).trans (eq.trans ((read Y).2 fs).symm)⟩
  let A := fun c j => (each c j).choose
  let U := fun c => finUnion (A c) (D.nctors c)
  refine ⟨finUnion U D.N, fun hw => finUnionS_mem hw fun c _ =>
    finUnionS_mem hw fun j _ => (each c j).choose_spec.1 hw, ?_⟩
  intro X hX c hc t j fs hf
  have ⟨B, g, sub, ok, lift⟩ := (each c j).choose_spec.2 X hX hc t fs hf
  exact ⟨B, g, fun b hb => subset_finUnion (f := U) hc _
    (subset_finUnion (f := A c) hf.1 _ (sub b hb)), ok, lift⟩

end ConLeche.Model.IndSig
