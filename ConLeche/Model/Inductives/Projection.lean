module

public import ConLeche.Model.Inductives.Rows
import ConLeche.SetModel.PiTeleSort
import ConLeche.Semantics.EvalGen
import ConLeche.Verify.InstLevels
import ConLeche.Verify.Inductives.BlockInv
import ConLeche.SetModel.IdxTuple
import ConLeche.Model.Rules.Kit

public section

/-!
# The new projection tables' laws

`Stored.tableLaws` proves, for each table the block pushes, the tower laws `TowerTableLaw` and
`TowerEntryLaw` in the final model `R.values m.M` with the block's lfp clause: η for the
structure, the typing law of each projection (`Stored.projectType`) and its ι law.  Where the
structure's universe is 0, its value is the point, and so must be every field the projection's
body uses: at a block not in `Prop` the field telescope lies in universe 0, and at a block in
`Prop` the typing law's guard says that those fields' types are propositions
(`Stored.guarded`).  `blockInstall` passes the result to `Stored.tower`.
-/

namespace ConLeche.Model

variable {lim : Nat}
open Sem SetModel SetTheory Tower

universe w

section
variable {V : Type w} {M : Name → List Nat → V} {φ : Name → Nat} [SetTheory V]

/-- A fit of a telescope: its first `j` values fit the first `j` binders, and value `j` lies in
domain `j`. -/
theorem fitsS_evalTele_at {n : Nat} {xs : List V} {ρ : Nat → V} {e : Expr}
    (strip : (e.stripPis n).isSome = true) (fit : FitsS (evalTele M φ σ₀ n ρ e) xs)
    (j : Nat) (hj : j < n) :
    FitsS (evalTele M φ σ₀ j ρ e) (xs.take j) ∧
    xs[j]'(by rw [fit.length_eq]; exact hj) ∈ˢ eval M φ σ₀ (pushList (xs.take j) ρ) (piDom j e) := by
  induction n generalizing ρ e j xs with
  | zero => omega
  | succ n ih =>
    obtain ⟨A, B, rfl, hs⟩ := stripPis_succ strip
    cases xs with
    | nil => exact nomatch fit
    | cons x xs =>
      have ⟨hx, rest⟩ := FitsS_cons.mp fit
      cases j with
      | zero => exact ⟨trivial, hx⟩
      | succ j =>
        have ⟨pre, mem⟩ := ih hs rest j (Nat.lt_of_succ_lt_succ hj)
        exact ⟨FitsS_cons.mpr ⟨hx, pre⟩, mem⟩

end

section
variable {V : Type w} {M : Name → List Nat → V} {φ : Name → Nat} {us : List Level} [SetTheory V]

/-- Under `RowsAt` at universe 0, a used field of a fitting constructor spine is the point. -/
theorem rowsAt_used_eq_pt {entry : ProjEntry} {cv : ConstantVal} {p n i : Nat} {ps fs : List V}
    (pEq : entry.numParams = p) (iEq : entry.idx = i)
    (strip : (cv.type.stripPis (p + n)).isSome = true) (len : ps.length = p)
    (fit : FitsS (teleS M (Level.substFn φ cv.levelParams us) (p + n) cv.type) (ps ++ fs))
    (rows : RowsAt M φ entry us cv 0) (hi : i < n)
    (j : Nat) (hj : j ≤ i) (used : j = i ∨ structUsedLater cv.type p j = true) :
    fs[j]'(by have h := fit.length_eq; rw [List.length_append] at h; omega) = pt := by
  let C := cv.type.instantiateLevelParams cv.levelParams us
  have sh : (C.stripPis (p + n)).isSome = true :=
    Expr.stripPis_instantiateLevelParams_isSome _ _ _ strip
  have hf : FitsS (evalTele M φ σ₀ (p + n) ρ₀ C) (ps ++ fs) := by
    unfold C
    rw [evalTele_instLevels]
    exact fit
  have ⟨pre, mem⟩ := fitsS_evalTele_at sh hf (p + j) (by omega)
  unfold RowsAt at rows
  rw [pEq, iEq] at rows
  have hm := mem_univ_zero (rows (stripPis_isSome_le (by omega) sh) j hj used _ pre) mem
  rw [List.getElem_append_right (by omega)] at hm
  rw [← hm]
  congr 1
  omega

end

end ConLeche.Model

namespace ConLeche.Model.IndSig lim
open Sem SetModel SetTheory Tower

universe w
variable {V : Type w} [SetTheory V] {env env₂ : Env} {block : List ConstantInfo}

section

variable {raw : BlockShape} {I : IndSig lim env block raw env₂} {M : Name → List Nat → V}
  {φ : Name → Nat} {us : List Level}

theorem emptyIndices {n : Nat} (T : TeleS V n) (h : n = 0) (u : Nat) :
    (piTele T fun _ => univ u) = (univ u : V) := by
  subst n
  cases T
  rfl

/-- **The typing law's guard at universe 0**: either the block is not in `Prop`, or the
structure's used fields have types in universe 0 (`RowsAt` at 0). -/
theorem Stored.guarded (S : I.Stored) {i : Fin I.p.members.length} {entry : ProjEntry} {cv : ConstantVal}
    {N : Name → List Nat → V} {ps : List V}
    (r : LfpReads env₂ N (I.datum M)) (clause : LfpClause N (I.datum M))
    (name : entry.structName = (I.datum M).member i) (idx : (I.datum M).nIdx i = 0)
    (hp : FitsS ((I.datum M).params (Level.substFn φ I.p.lps us)) ps)
    (hw : (I.datum M).w (Level.substFn φ I.p.lps us) = 0)
    (guard : TowerGuardAt env₂ N φ entry us cv) :
    I.p.isProp = false ∨ RowsAt N φ entry us cv 0 := by
  have ⟨v, caps, find, levels, size, _, eq, _⟩ := r i i.isLt
  rw [← name] at find
  rcases guard with ⟨v', c', s, h, hs, nz⟩ | rows | ⟨v', c', u, h, tower, bound⟩
  · left
    obtain ⟨rfl, rfl⟩ := ConstantInfo.indInfo.inj (Option.some.inj (h.symm.trans find))
    by_cases data : I.p.isProp = false
    · exact data
    have all : ∀ ψ, I.p.resSort.eval ψ = 0 := by
      have ⟨_, _, _, _, _, _, shape, _⟩ := checkBlockInds_shape I.inds
      rw [shape, BlockShape.withSort_isProp] at data
      rw [shape, BlockShape.withSort_resSort]
      exact Level.isEquiv_sound (by simpa using data)
    rw [name] at h
    have stored : env₂.find? ((I.datum M).member i) = some (I.indInfo i) := by
      rw [I.memberName M i]
      exact S.former i
    have ev := (ConstantInfo.indInfo.inj (Option.some.inj (h.symm.trans stored))).1
    change _ = I.p.members[i.val].declared at ev
    rw [ev] at hs
    rcases (I.memberAt i).how with ⟨_, he⟩ | ⟨hh, _⟩
    · have ⟨_, _, sh, sort⟩ := I.memberSort i
      rw [← he, (stripPis_sort sh).2, Option.some.injEq] at hs
      subst s
      rw [Level.isAlwaysZero_of_eval (fun ψ => (sort ψ).trans (all ψ))] at nz
      contradiction
    change (formerResSort I.p.members[i.val].declared.type).isNone = true at hh
    rw [hs] at hh
    contradiction
  · exact .inr rows
  · obtain ⟨rfl, rfl⟩ := ConstantInfo.indInfo.inj (Option.some.inj (h.symm.trans find))
    change v'.levelParams = I.p.lps at levels
    have path := towerPath_of_fits 0 ((clause.parsFit i i.isLt _ _).mpr hp)
    rw [← size, idx, Nat.add_zero, levels, evalS, eval_instLevels] at tower
    have read := eq (Level.substFn φ I.p.lps us)
    rw [hw] at read
    have same := fun ps => emptyIndices ((I.datum M).ids i (Level.substFn φ I.p.lps us) ps) idx 0
    unfold evalS at read
    simp only [read, same] at tower
    have zero := path.eq_zero tower
    subst u
    exact .inr (bound.resolve_left (fun ne => ne rfl))

end

section

variable {raw : BlockShape} {I : IndSig lim env block raw env₂}
  (S : I.Stored) (m : EnvModel V env) (off : OffBase env m.M)
  (R : I.Elimination V) (clause : LfpClause (R.values m.M) (I.datum m.M))
include S off clause

/-- **The typing law of a projection**: projection `t + 1` of a member `x` of the structure's
family is well-formed and lies in the table's body for field `t`, read under the parameters and
`x`. -/
theorem Stored.projectType {i : Fin I.p.members.length} (first : 0 < I.p.members[i.val].ctors.length)
    (one : (I.datum m.M).nctors i = 1) (idx : (I.datum m.M).nIdx i = 0)
    {bs : Array Expr} (bodies : structProjBodies ((I.datum m.M).member i) I.p.nP
      (I.entry i 0).2 (I.entry i 0).1.type = some bs)
    {φ : Name → Nat} {us : List Level} {ps : List V} {x : V}
    (len : ps.length = I.p.nP) (t : Nat) (ht : t < (I.entry i 0).2)
    (fit : FamFit (R.values m.M ((I.datum m.M).member i)
      (I.p.lps.map (Level.substFn φ I.p.lps us))) ps)
    (hx : x ∈ˢ appList (R.values m.M ((I.datum m.M).member i)
      (I.p.lps.map (Level.substFn φ I.p.lps us))) ps)
    (guard : TowerGuardAt env₂ (R.values m.M) φ
      ⟨(I.datum m.M).member i, t, I.p.lps, I.p.nP, (I.entry i 0).1.name, (I.entry i 0).2,
        bs.getD t default⟩ us (I.entry i 0).1 ∨ x ≠ pt) :
    let body := (bs.getD t default).instantiateLevelParams I.p.lps us
    FieldOk (t + 1) x ∧ WellDenotedTy (R.values m.M) φ σ₀ (pushList (ps ++ [x]) ρ₀) body ∧
      field (t + 1) x ∈ˢ eval (R.values m.M) φ σ₀ (pushList (ps ++ [x]) ρ₀) body := by
  let k : Fin I.p.members[i.val].ctors.length := ⟨0, first⟩
  let ψ := Level.substFn φ I.p.lps us
  let D := I.datum m.M
  have r := R.realizes m.M S
  have ⟨hp, fs, hf, eq⟩ := recordCase r clause i.isLt one idx len fit hx
  subst x
  have fl : fs.length = (I.entry i 0).2 := hf.length_eq
  have lt : t < fs.length := fl.symm ▸ ht
  have ok := fun j (hj : j ≤ t) => fieldsOk (u := D.w ψ)
    (fun hw => clause.fieldsOk ψ ps hp hw _ (lfpTuple_mem _ _ _ _) i i.isLt 0
      (by rw [one]; decide)) hf j (Nat.lt_of_le_of_lt hj lt)
  have ⟨wd, pars⟩ := S.domains m off (S.formersAgree m.M R) i k ψ
  have ⟨a, _, _⟩ := S.context m off
  have fields := (decode m a (R.agree m.M) (r.applied hp) i k hp).1
  have ⟨_, _, strip, _⟩ := (I.ctor i k).run.2.1
  have cl := (checkConstantVal_typeWF (I.ctor i k).run.1.2).2.2.2
  have lev := (I.ctor i k).levels
  rw [← I.entry_eq i k] at strip cl lev
  have sh := Option.isSome_iff_exists.mpr ⟨_, strip⟩
  refine ⟨ok t (Nat.le_refl _), ?_⟩
  simp only [WellDenotedTy, WD_instLevels, eval_instLevels]
  refine projectionBody bodies sh cl wd (pars.fitsS_iff.mpr hp) (fields.symm ▸ hf) lt ok ?_
  intro j hj used
  have lj := Nat.lt_of_le_of_lt hj lt
  by_cases hw : D.w ψ = 0
  · have point : blockInj (D.w ψ) 0 fs = pt := by rw [hw, blockInj_zero]
    have g := guard.resolve_right (fun ne => ne point)
    rw [point, field_pt]
    symm
    rcases S.guarded (i := i) (S.reads m off (R.agree m.M)) clause rfl idx hp hw g with data | rows
    · have small := S.fieldBound m off hp (X := D.carrier ψ ps) (lfpTuple_mem _ _ _ _) data i k
      rw [show (I.datum m.M).w ψ = 0 from hw] at small
      have e := FitsS.getD_pt_of_teleIn0 small hf j lj
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lj] at e
      exact e
    have all := S.etaFit m off R i k hp hf
    rw [List.length_append, len, fl] at all
    exact rowsAt_used_eq_pt (p := I.p.nP) (i := t) rfl rfl sh len
        (by rw [lev]; exact all) rows ht j hj used
  rw [Rules.field_eq_projS]
  exact projS_blockInj hw lj

/-- **The laws of a new table** in the final model: its table law (η) and each entry's law
(typing and ι). -/
theorem Stored.tableLaws (φ : Name → Nat) (t : ProjTable) (ht : t ∈ I.tables) :
    TowerTableLaw env₂ (R.values m.M) φ t.structName t ∧
      ∀ i, i < t.numFields →
        TowerEntryLaw env₂ (R.values m.M) φ t.structName i (t.entry i) := by
  have ⟨i, c, hc, idx, bodies, table⟩ := I.projected ht
  have first : 0 < I.p.members[i.val].ctors.length := by simp [hc]
  let k : Fin I.p.members[i.val].ctors.length := ⟨0, first⟩
  have ec : I.entry i 0 = c := by
    rw [I.entry_eq i k]
    simp [k, hc]
  have one : (I.datum m.M).nctors i = 1 := by rw [I.ctorCount m.M i, hc]; rfl
  have zero : (I.datum m.M).nIdx i = 0 := by
    change (I.member i).nIdx = 0
    rw [I.member_eq i, idx]
  have name := (I.memberName m.M i).trans (I.memberAt i).name
  rw [← name, ← ec] at bodies table
  have former : env₂.find? ((I.datum m.M).member i) = some (I.indInfo i) := by
    rw [I.memberName m.M i]; exact S.former i
  have ctor : env₂.find? (I.entry i 0).1.name =
      some (.ctorInfo (I.entry i 0).1 I.p.nP (I.entry i 0).2 I.p.members[i.val].cvT.name) :=
    S.ctorAt (M := m.M) i k
  have lev : (I.entry i 0).1.levelParams = I.p.lps := by
    rw [I.entry_eq i k]; exact (I.ctor i k).levels
  rw [table]
  refine ⟨⟨⟨_, I.caps i, former, I.declaredLevels i⟩, ?_⟩, fun j hj =>
    ⟨rfl, rfl, hj, ⟨_, I.caps i, former, I.declaredLevels i⟩,
      _, _, ctor, lev, fun us hu => ?_⟩⟩
  · intro cv caps _ us hu
    dsimp only at hu ⊢
    rw [← I.levelsAt φ hu]
    refine ⟨fun ps x len fit hx =>
      (recordEta (R.realizes m.M S) clause i.isLt one zero len fit hx).1, ?_⟩
    intro _ v np nf n find ps x len fit hx ne
    rw [← I.levelsAt φ hu] at fit hx
    obtain ⟨rfl, rfl, rfl, rfl⟩ := ConstantInfo.ctorInfo.inj (Option.some.inj (find.symm.trans ctor))
    have ⟨fs, eq, hp, hf⟩ := (recordEta (R.realizes m.M S) clause i.isLt one zero len fit hx).2 ne
    rw [eq, lev, teleS, evalTele_instLevels]
    exact S.etaFit m off R i k hp hf
  · simp only [ProjTable.entry] at hu hj ⊢
    rw [← I.levelsAt φ hu]
    refine ⟨fun ps x len sp ne hx g => S.projectType m off R clause first one zero bodies
      len j hj ⟨sp, ne⟩ hx g, fun ys hl sp _ ne => ?_⟩
    exact projectIota (R.realizes m.M S) clause i.isLt (by rw [one]; decide) hj hl sp ne

end

end ConLeche.Model.IndSig lim
