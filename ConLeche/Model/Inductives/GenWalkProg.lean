module

public import ConLeche.Model.Inductives.GenWalkRec

public section

/-!
# A frame-hole field's walk, read at its frames (task NOTERM, Gen bulk X6)

The frame-hole twin of `GenWalkRec.lean` (the in-progress kind, `PosD.frameHole`), by induction
on the positivity derivation, never on the run: an in-progress field's walked normal form is a
closed telescope `closeTelescope bs dep w` of hole-free domains over a frame hole `i` of the
walk's stack applied to its full arity of hole-free indices, and the field's INPUT `e` reads, at
every frame of a set `P` where `e` is a placed, graded type, as `piTele` of the opened domains of
the hole's value applied to the indices' values, the leaf a graded type along every fit
(`FieldRead`, `posD_fieldRead`).

Along a telescope walk (`FieldTele`) every in-progress field has this reading
under the earlier input domains opened at their levels; `readField` reads field `i` at one
frame set holding every frame of `P` extended by a fit of the earlier domains.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS teleNth)
open ConLeche (Env Expr Name NestCtx NestHole NestFieldKind PosD PosJ PosTree pureOps ρ₀
  closeTelescope)

universe w

variable {V : Type w} [SetTheory V]

theorem FieldPath.readAt {M : Name → List Nat → V} {φ : Name → Nat} {env : Env}
    {ctx : NestCtx} {prog : List NestHole} {ts : List PosTree} {d n i : Nat}
    {ks : List NestFieldKind} {nds : List Expr} {e res w : Expr} {bs : List Expr}
    {P : (Nat → V) → Prop} {σ : Nat → V}
    (hp : FieldPath env (d + i) (openDomE e d i) bs w)
    (hred : RedSound M φ env)
    (ht : PosD (pureOps .verified) env ctx (.tele prog d n 0 e ks nds res) ts)
    (hfr : Frame d e) (hdom : FrameDom M φ P e) (hi : i < nds.length)
    (hσ : chainS M φ e d P i σ) :
    FramesAt (d + i) bs ∧ Frame (d + i + bs.length) w ∧
    evalF M φ (openDomE e d i) σ = piTele (openTele M φ ρ₀ σ (d + i) bs)
      (fun as => eval M φ (setFs σ (d + i) as) ρ₀ w) ∧
    ∀ as, FitsS (openTele M φ ρ₀ σ (d + i) bs) as →
      FvarsOk M φ (setFs σ (d + i) as) w ∧ WellDenotedTy M φ (setFs σ (d + i) as) ρ₀ w := by
  have hT := FieldTele.of_walk (F := fun _ dep Q _ A => Frame dep A ∧ FrameDom M φ Q A)
    ht (Nat.zero_le _) hfr hdom fun _ _ _ hf hd => ⟨hf, hd⟩
  have ⟨_, Q, _, ⟨hf, hd⟩, hQ⟩ := hT.get hi
  have ⟨_, _, hFs, hFw, _, hv⟩ := hp.read hred hf hd
  exact ⟨hFs, hFw, hv _ (hQ _ hσ)⟩

end ConLeche.Model
