module

import ConLeche.Model.Inductives.SupportJoint
public import ConLeche.Model.Inductives.SupportNested
public import ConLeche.Model.Inductives.ClassDatum
import ConLeche.Model.Env.LfpAcc
import ConLeche.SetModel.Access

public section

/-!
# Growing from the induction hypothesis to the carriers

The induction descends the walk's nested frames with two valuations of their holes: `σ`, built
from the induction hypothesis's tuple, and `τ`, built from the carriers.  `Growth` says that
they agree off the holes and that every occurrence in a hole at `σ` is one at `τ`.
`FrameAt.grow` keeps it when a frame is pushed, and `FrameAt.restriction` turns it into an
`InductPair` of the frame's parameter values, which the frame's own lfp induction needs
(`VisitData.visit`, `Visit.lean`).
-/

namespace ConLeche.Model

variable {lim : Nat}
open Sem SetModel SetTheory Tower FrameAt lim IndSig lim

universe w
variable {V : Type w} [SetTheory V] {u : Nat} {ctx : NestCtx} {prog : List NestHole}
  {σ τ : Nat → V} {E : Env} {m : EnvModel V E} {D : LfpDatum V}
  {us : List Level} {ds : List Expr} {grp : List (Name × Expr)} {φ : Name → Nat}

/-- The relation between any two of `σ` and `τ`. -/
def ends (σ τ : Nat → V) : SupportFrames V := fun a b =>
  (a = σ ∨ a = τ) ∧ (b = σ ∨ b = τ)

/-- A support relation that relates `σ` and `τ` restricts to `ends σ τ`. -/
theorem atEnds {R : SupportFrames V} (rel : SupportRel u ctx prog R) (h : R σ τ) :
    SupportRel u ctx prog (ends σ τ) := by
  have sub : ∀ a b, ends σ τ a b → R a b := by
    intro a b hab
    rcases hab with ⟨rfl | rfl, rfl | rfl⟩
    · exact rel.refl _ _ h
    · exact h
    · exact rel.symm _ _ h
    exact rel.refl _ _ (rel.symm _ _ h)
  exact ⟨fun _ _ h => rel.agree _ _ (sub _ _ h), fun _ _ h => h.symm,
    fun _ _ h => ⟨h.1, h.1⟩, fun nz _ _ h => rel.free nz _ _ (sub _ _ h)⟩

/-- **`σ` grows to `τ`** below the frames `prog`: they are related as support valuations
(`SupportRel`: they agree off the holes, and at a positive universe level no hole contains the
point), and every admissible occurrence in a hole at `σ` is one at `τ`. -/
structure Growth (u : Nat) (ctx : NestCtx) (prog : List NestHole) (σ τ : Nat → V) : Prop where
  rel : SupportRel u ctx prog (ends σ τ)
  lift : ∀ o, SupportAdm ctx prog o → supportHolds σ o → supportHolds τ o

/-- Growing valuations agree off the holes. -/
theorem Growth.edge (h : Growth u ctx prog σ τ) :
    ∀ i, ¬ (ctx.nP ≤ i ∧ i < ctx.hiAt prog.length) → σ i = τ i :=
  h.rel.agree _ _ ⟨.inl rfl, .inr rfl⟩

/-- Cut to an ancestor's depth, the growth holds below the ancestor's frames. -/
theorem Growth.trim {anc : List NestHole} (h : Growth u ctx prog σ τ) (ha : anc = prog ∨ anc = []) :
    Growth u ctx anc (paramPart (ctx.hiAt anc.length) σ) (paramPart (ctx.hiAt anc.length) τ) := by
  refine ⟨atEnds (IndSig.trimmedRel ha h.rel) (.intro ⟨.inl rfl, .inr rfl⟩), ?_⟩
  intro o ad
  unfold supportHolds paramPart
  rw [ite_eq_left ad.bounds.2, ite_eq_left ad.bounds.2]
  exact h.lift o (supportAdm_trim ha ad)

namespace FrameAt lim
variable (F : FrameAt lim m ctx prog us ds grp D) (inputs : ∀ ψ, Rules.RulesInputs m ψ)
  (growth : Growth u ctx prog σ τ) (height : D.w (assign D φ us) = u)
  (args : ∀ e ∈ ds, Frame (ctx.hiAt prog.length) e)
  (left : ∀ e ∈ ds, FvarsOk m.M φ σ e) (right : ∀ e ∈ ds, FvarsOk m.M φ τ e)
  (ps : FitsS (D.params (assign D φ us)) (values m.M φ ds σ))
  (qs : FitsS (D.params (assign D φ us)) (values m.M φ ds τ))

include F inputs growth height args left right ps qs

/-- **Pushing a frame keeps the growth**: `σ` with the frame's holes at a tuple `Y` (below the
carriers at `τ`'s parameter values) grows to `τ` with the frame's holes at those carriers. -/
theorem grow {Y : Nat → V}
    (space : InTupleSpace (D.w (assign D φ us)) D.N (D.idx (assign D φ us) (values m.M φ ds σ)) Y)
    (le : TupleLe D.N (D.idx (assign D φ us) (values m.M φ ds σ)) Y
      (D.carrier (assign D φ us) (values m.M φ ds τ))) :
    Growth u ctx (more ctx prog us ds grp) (extend D m.M φ ctx prog us ds grp σ Y)
      (extend D m.M φ ctx prog us ds grp τ (D.carrier (assign D φ us) (values m.M φ ds τ))) := by
  have count := fun i (hi : i < grp.length) =>
    (F.keyRead inputs (List.getElem_mem hi) args left).2.2.2.1
  refine ⟨atEnds (F.moveRel growth.rel height count)
    (.intro ⟨.inl rfl, .inr rfl⟩ ps qs space (lfpTuple_mem _ _ _ _)), ?_⟩
  intro o adm mem
  rcases moreAdm adm with ⟨lo, old⟩ | ⟨i, hi, eq, len⟩
  · exact (holdsOld (m := m) lo).mpr (growth.lift o old ((holdsOld (m := m) lo).mp mem))
  have hc : D.names.idxOf grp[i].1 < D.N := F.width.symm ▸ (F.member_index (List.getElem_mem hi)).1
  exact (holdsNew (m := m) hi eq).mpr (transferHole hc
    (F.sameHole inputs args left right growth.edge ps qs _ hc) space (lfpTuple_mem _ _ _ _)
    (len.trans (count i hi)) ((holdsNew (m := m) hi eq).mp mem)
    (fun fit => le _ hc _ (ptAt_mkTower_mem fit) _))

/-- **The frame's parameter values form an `InductPair`**: those at `σ` and those at `τ`, by the
growth and the walk's derivation at the frame. -/
theorem restriction (cover : LfpCover m ctx.names) (eq : u = ctx.sort.eval φ)
    {ts : List PosTree} (walk : PosD (pureOps (.verified lim)) E ctx (.frame prog us ds grp) ts) :
    InductPair D (assign D φ us) (values m.M φ ds σ) (values m.M φ ds τ) := by
  constructor
  · exact ps
  · exact qs
  · exact fun i hi => LfpDatum.idx_eq_of_holeTy
      (F.sameHole inputs args left right growth.edge ps qs i hi)
  intro Y space le c hc v _ j fs hf
  have raised := F.grow inputs growth height args left right ps qs space le
  cases walk with
  | frame _ _ _ _ _ _ _ run _ deriv =>
    have place : ∀ a, ends σ τ a a → ∀ e ∈ ds, FvarsOk m.M φ a e := by
      intro a ha
      rcases ha.1 with rfl | rfl
      · exact left
      exact right
    have ⟨_, _, _, read⟩ := F.constructorSupport run deriv growth.rel inputs args place height
      ⟨σ, ⟨.inl rfl, .inl rfl⟩, ps⟩
      (fun _ field hi rel ok => supportField inputs cover F.lookup eq field rel hi ok) c j hc hf.1
    have ⟨_, _, _, held, lift⟩ := read σ ⟨.inl rfl, .inl rfl⟩ ps Y space fs v hf
    exact lift τ ⟨.inl rfl, .inr rfl⟩ qs _ (lfpTuple_mem _ _ _ _)
      fun b hb => raised.lift _ (held b hb).1 (held b hb).2

end FrameAt lim
end ConLeche.Model
