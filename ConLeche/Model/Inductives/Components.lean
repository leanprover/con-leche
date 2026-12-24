module

public import ConLeche.Model.Inductives.Fields
public import ConLeche.Model.Inductives.Tables
import ConLeche.Model.Rules.Kit
import ConLeche.Semantics.EvalGen
import ConLeche.SetModel.IdxTuple
import ConLeche.Semantics.EvalLift
import ConLeche.Semantics.EvalKit
import ConLeche.Verify.LooseBVar

public section

/-!
# A structure's values and their fields

The facts about the values of a structure-like member (one constructor, no indices) that the
projection tables' laws need.  A member of its family is the constructor's encoding of fitting
fields (`recordCase`), hence the constructor applied to its η spine (`recordEta`); a
projection of an encoded value is the field (`projS_blockInj`, `projectIota`); the encoding's pair
chain is well-formed (`fieldsOk`); and the η spine fits the constructor's stored type
(`Stored.etaFit`).  `Model/Inductives/Projection.lean` assembles them into the tables' laws.
-/

namespace ConLeche.Model

variable {lim : Nat}
open Sem SetModel SetTheory Tower

universe w

section
variable {V : Type w} {j : Nat} {fs : List V} [SetTheory V]

/-- Projection `j + 1` of constructor 0's encoding at a nonzero universe is field `j`. -/
theorem projS_blockInj {w : Nat} (hw : w ≠ 0) (hi : j < fs.length) :
    projS (j + 1) (blockInj w 0 fs) = fs[j] := by
  rw [blockInj, ptAt_pos hw, projS, ssnd_inj, projS_mkTower j _ (by simp; omega),
    List.getElem_append_left hi]

end

section
variable {V : Type w} {j : Nat} {fs : List V} [SetTheory V]

/-- The projections of an encoded value are its fields. -/
theorem projS_blockInj_fields {w : Nat} (hw : w ≠ 0) :
    (List.range fs.length).map (fun j => projS (j + 1) (blockInj w 0 fs)) = fs := by
  apply List.ext_getElem
  · simp
  intro i _ hi
  rw [List.getElem_map, List.getElem_range, projS_blockInj hw hi]

end

section
variable {V : Type w} {u : Nat} {x : V} {y : V} [SetTheory V]

theorem sigmaOk_spair (hu : u ≠ 0) {A B : V} (ha : A ∈ˢ univ u) (hb : B ∈ˢ univ u)
    (hx : x ∈ˢ A) (hy : y ∈ˢ B) : SigmaOk (spair x y) :=
  ⟨u, u, A, fun _ => B, spair_mem (by rw [show u.max u = u from Nat.max_self u]; exact hu)
    hx hy, ha, fun _ _ => hb⟩

end

section
variable {V : Type w} {M : Name → List Nat → V} {ψ : Name → Nat} {ρ : BVarIdx → V} {x : V} {y : V}
  [SetTheory V]

/-- An expression in which bound variable `i` does not occur has the same value, and is well
denoted alike, whatever value `i` takes. -/
theorem eval_instE_unused {e : Expr} {i : Nat} (h : e.hasLooseBVar i = false) (x y : V)
    (ρ : BVarIdx → V) :
    eval M ψ σ₀ (instE i x ρ) e = eval M ψ σ₀ (instE i y ρ) e ∧
    (WellDenoted M ψ σ₀ (instE i x ρ) e ↔ WellDenoted M ψ σ₀ (instE i y ρ) e) := by
  induction e generalizing i ρ with
  | sort | const | fvar => exact ⟨rfl, Iff.rfl⟩
  | lit l => cases l <;> exact ⟨rfl, Iff.rfl⟩
  | bvar j =>
    simp only [Expr.hasLooseBVar, beq_eq_false_iff_ne] at h
    simp [instE, Ne.symm h]
  | app f a ih ia =>
    have ⟨hf, ha⟩ := Bool.or_eq_false_iff.mp h
    rw [eval_app, eval_app, WD_app, WD_app, (ih hf ρ).1, (ia ha ρ).1, (ih hf ρ).2, (ia ha ρ).2]
    exact ⟨rfl, Iff.rfl⟩
  | proj s k e ih =>
    rw [eval_proj, eval_proj, WD_proj, WD_proj, (ih h ρ).1, (ih h ρ).2]
    exact ⟨rfl, Iff.rfl⟩
  | lam A B da db | forallE A B da db =>
    have ⟨ha, hb⟩ := Bool.or_eq_false_iff.mp h
    have agree := fun z => db hb (push z ρ)
    simp only [eval_lam, eval_forallE, WD_lam, WD_forallE, (da ha ρ).1, (da ha ρ).2,
      push_instE, fun z => (agree z).1, fun z => (agree z).2, iff_self, and_self]
  | letE t v b _ iv ib =>
    have ⟨ht, hb⟩ := Bool.or_eq_false_iff.mp h
    have hv := (Bool.or_eq_false_iff.mp ht).2
    simp only [eval_letE, WD_letE, (iv hv ρ).1, (iv hv ρ).2, push_instE,
      (ib hb (push _ ρ)).1, (ib hb (push _ ρ)).2, iff_self, and_self]

end

end ConLeche.Model

namespace ConLeche.Model.IndSig lim
open Sem SetModel SetTheory Tower

universe w

section

variable {V : Type w} [SetTheory V] {env env₂ : Env} {block : List ConstantInfo}
  {raw : BlockShape} {I : IndSig lim env block raw env₂} {M N : Name → List Nat → V}
  {ψ : Name → Nat} {c j : Nat} {ps fs : List V} {x : V}

/-- The block's level parameters, substituted by `us` and evaluated at `φ`, are `lv φ us`. -/
theorem levelsAt (I : IndSig lim env block raw env₂) (φ : Name → Nat) {us : List Level}
    (hl : us.length = I.p.lps.length) :
    I.p.lps.map (Level.substFn φ I.p.lps us) = lv φ us := by
  refine Eq.trans (List.map_congr_left fun p hp => (assign_map_eval φ _ us hl p hp).symm) ?_
  exact map_assign_self I.lpsNodup ((List.length_map _).trans hl)

/-- **A structure's value is an encoding**: a member `x` of a structure-like member's family at
the parameters `ps` is constructor 0's encoding of fields fitting the field telescope at the
carrier, and `ps` fit the parameters. -/
theorem recordCase (r : I.Realizes M N) (clause : LfpClause N (I.datum M))
    (hc : c < I.p.k) (one : (I.datum M).nctors c = 1) (idx : (I.datum M).nIdx c = 0)
    (len : ps.length = I.p.nP)
    (fit : FamFit (N ((I.datum M).member c) (I.p.lps.map ψ)) ps)
    (hx : x ∈ˢ appList (N ((I.datum M).member c) (I.p.lps.map ψ)) ps) :
    FitsS ((I.datum M).params ψ) ps ∧
      ∃ fs, FitsS ((I.datum M).fields ψ c 0 ps
        ((I.datum M).holes ψ ps ((I.datum M).carrier ψ ps))) fs ∧
        x = blockInj ((I.datum M).w ψ) 0 fs := by
  let D := I.datum M
  have former := r.former c hc (I.p.lps.map ψ) (List.length_map _)
  rw [former] at fit
  have hp := fitsS_of_spineOk (I.former_mem M _ hc) fit.1 fit.2 len
  have hi := FitsS_nil_of_len_zero (D.ids c ψ ps) idx
  have eq := clause.leaf c hc ψ ps [] hp hi
  rw [List.append_nil] at eq
  change x ∈ˢ appList (N (D.member c) (D.lps.map ψ)) ps at hx
  rw [eq] at hx
  have ⟨j, fs, hf, h⟩ := clause.carrier_case hp hc (ptAt_mkTower_mem hi) hx
  have lt := hf.1
  rw [one] at lt
  have hj := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ lt)
  subst j
  exact ⟨hp, fs, hf.2.1, h⟩

/-- **The projection ι law**: projection `j + 1` of the structure's constructor applied to
`ys`, where it is not the point, is argument `nP + j`. -/
theorem projectIota (r : I.Realizes M N) (clause : LfpClause N (I.datum M))
    (hc : c < I.p.k) (hj : 0 < (I.datum M).nctors c)
    (hi : j < (I.entry c 0).2) {ys : List V}
    (hl : ys.length = I.p.nP + (I.entry c 0).2)
    (sp : SpineOk (N (I.entry c 0).1.name (I.p.lps.map ψ)) ys)
    (ne : field (j + 1) (appList (N (I.entry c 0).1.name (I.p.lps.map ψ)) ys) ≠ pt) :
    field (j + 1) (appList (N (I.entry c 0).1.name (I.p.lps.map ψ)) ys) =
      ys.getD (I.p.nP + j) empty := by
  let D := I.datum M
  let ps := ys.take I.p.nP
  let fs := ys.drop I.p.nP
  have lp : ps.length = I.p.nP := by simp [ps, hl]
  have lf : fs.length = (I.entry c 0).2 := by simp [fs, hl]
  have eq : ys = ps ++ fs := (List.take_append_drop _ _).symm
  have mem : N (I.entry c 0).1.name (I.p.lps.map ψ) ∈ˢ D.introType ψ c 0 := by
    rw [r.constructor c hc 0 hj _ (List.length_map _)]
    exact clause.introType ψ hc hj
  rw [eq, SpineOk_append] at sp
  rw [eq, appList_append] at ne ⊢
  have ne' : appList (appList (N (I.entry c 0).1.name (I.p.lps.map ψ)) ps) fs ≠ pt :=
    fun e => ne (by rw [e, field_pt])
  unfold LfpDatum.introType at mem
  have hp := fitsS_of_spineOk mem sp.1 (fun e => ne' (by rw [e, appList_pt])) lp
  have hf := fitsS_of_spineOk (appList_mem _ mem hp) sp.2 ne' lf
  have beta : appList (appList (N (I.entry c 0).1.name (I.p.lps.map ψ)) ps) fs =
      blockInj (D.w ψ) 0 fs := by
    rw [← appList_append, r.constructor c hc 0 hj _ (List.length_map _)]
    exact I.constructor_app M _ hp hf
  rw [beta] at ne' ⊢
  have hw : D.w ψ ≠ 0 := fun e => ne' (by rw [e, blockInj_zero])
  have lt := lf.symm ▸ hi
  rw [Rules.field_eq_projS, projS_blockInj hw lt, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega), lp, Nat.add_sub_cancel_left,
    List.getElem?_eq_getElem lt]
  rfl

/-- **η for a structure**: a member `x` of the family is the constructor applied to its η
spine, which, where `x` is not the point, is the parameters followed by fitting fields. -/
theorem recordEta (r : I.Realizes M N) (clause : LfpClause N (I.datum M))
    (hc : c < I.p.k) (one : (I.datum M).nctors c = 1) (idx : (I.datum M).nIdx c = 0)
    (len : ps.length = I.p.nP)
    (fit : FamFit (N ((I.datum M).member c) (I.p.lps.map ψ)) ps)
    (hx : x ∈ˢ appList (N ((I.datum M).member c) (I.p.lps.map ψ)) ps) :
    x = appList (N (I.entry c 0).1.name (I.p.lps.map ψ)) (etaSpine (I.entry c 0).2 ps x) ∧
    (x ≠ pt → ∃ fs, etaSpine (I.entry c 0).2 ps x = ps ++ fs ∧
      FitsS ((I.datum M).params ψ) ps ∧
      FitsS ((I.datum M).fields ψ c 0 ps
        ((I.datum M).holes ψ ps ((I.datum M).carrier ψ ps))) fs) := by
  have ⟨hp, fs, hf, hx⟩ := recordCase r clause hc one idx len fit hx
  subst x
  have hj : 0 < (I.datum M).nctors c := by rw [one]; decide
  rw [r.constructor c hc 0 hj _ (List.length_map _)]
  by_cases hw : (I.datum M).w ψ = 0
  · have e : I.constructor M (I.p.lps.map ψ) c 0 = pt := by
      refine lamTele_eq_pt_of _ fun _ _ => lamTele_eq_pt_of _ fun _ _ => ?_
      change blockInj ((I.datum M).w ψ) 0 _ = pt
      rw [hw, blockInj_zero]
    rw [e, appList_pt, hw, blockInj_zero]
    exact ⟨rfl, fun h => absurd rfl h⟩
  have fl : fs.length = (I.entry c 0).2 := hf.length_eq
  rw [etaSpine, ← fl, projS_blockInj_fields hw]
  exact ⟨(I.constructor_app M _ hp hf).symm, fun _ => ⟨fs, rfl, hp, hf⟩⟩

/-- The parameters followed by fitting fields fit the constructor's stored type, in the final
model. -/
theorem Stored.etaFit (S : I.Stored) (m : EnvModel V env) (off : OffBase env m.M)
    (R : I.Elimination V) (i : Fin I.p.members.length)
    (k : Fin I.p.members[i.val].ctors.length) (hp : FitsS ((I.datum m.M).params ψ) ps)
    (hf : FitsS ((I.datum m.M).fields ψ i k ps
      ((I.datum m.M).holes ψ ps ((I.datum m.M).carrier ψ ps))) fs) :
    FitsS (teleS (R.values m.M) ψ (ps ++ fs).length (I.entry i k).1.type) (ps ++ fs) := by
  have ⟨a, _, _⟩ := S.context m off
  have pars := (S.domains m off (S.formersAgree m.M R) i k ψ).2
  have fields := (decode m a (R.agree m.M) ((R.realizes m.M S).applied hp) i k hp).1
  have ⟨_, _, strip, _⟩ := (I.ctor i k).run.2.1
  rw [← I.entry_eq i k] at strip
  have sh := stripPis_isSome_le (Nat.le_add_right _ _) (Option.isSome_iff_exists.mpr ⟨_, strip⟩)
  rw [List.length_append, hp.length_eq, hf.length_eq]
  exact fitsS_evalTele_append sh (pars.fitsS_iff.mpr hp) (fields.symm ▸ hf)

end

section

variable {V : Type w} [SetTheory V] {M : Name → List Nat → V} {ψ : Name → Nat}
  {ρ : BVarIdx → V} {u : Nat} {x y : V}

theorem tailOk (hu : u ≠ 0) {n : Nat} {T : TeleS V n} {fs : List V}
    (small : TeleIn u T) (hf : FitsS T fs) :
    (∃ B, B ∈ˢ univ u ∧ mkTower (fs ++ [pt]) ∈ˢ B) ∧
    ∀ j, j < fs.length → FieldOk j (mkTower (fs ++ [pt])) := by
  induction T generalizing fs with
  | nil =>
    have eq := List.length_eq_zero_iff.mp hf.length_eq
    subst fs
    let T : TeleS V 1 := .cons unitSet fun _ => .nil
    exact ⟨⟨towerSet u T, towerSet_mem_univ T ⟨unitSet_mem_univ _, fun _ _ => trivial⟩,
      mkTower_mem hu (T := T) ⟨pt_mem_unitSet, trivial⟩⟩, fun j h => absurd h (Nat.not_lt_zero _)⟩
  | cons A B ih =>
    cases fs with
    | nil => exact nomatch hf
    | cons x xs =>
      have ⟨ha, hb⟩ := TeleIn_cons.mp small
      have ⟨hx, tail⟩ := FitsS_cons.mp hf
      have ⟨⟨Y, hY, hy⟩, rest⟩ := ih x (hb x hx) tail
      have head := sigmaOk_spair hu ha hY hx hy
      have hs := sigma_mem_univ ha (fun _ _ => hY)
      rw [show u.max u = u from Nat.max_self u] at hs
      refine ⟨⟨_, hs, spair_mem hu hx hy⟩, fun j hj => ?_⟩
      cases j with
      | zero => exact head
      | succ j =>
        refine ⟨head, ?_⟩
        change FieldOk j (ssnd (spair x (mkTower (xs ++ [pt]))))
        rw [ssnd_spair]
        exact rest j (Nat.lt_of_succ_lt_succ hj)

/-- **The encoding's pair chain is well-formed** (`FieldOk`) up to each field, given the field
telescope lies in the universe wherever that is nonzero. -/
theorem fieldsOk {n : Nat} {T : TeleS V n} {fs : List V}
    (small : u ≠ 0 → TeleIn u T) (hf : FitsS T fs) (j : Nat) (hj : j < fs.length) :
    FieldOk (j + 1) (blockInj u 0 fs) := by
  by_cases hu : u = 0
  · rw [hu, blockInj_zero]
    have ok : SigmaOk (pt : V) :=
      ⟨0, 0, unitSet, fun _ => unitSet, pt_mem_sigma pt_mem_unitSet pt_mem_unitSet,
        unitSet_mem_univ _, fun _ _ => unitSet_mem_univ _⟩
    suffices ∀ i, FieldOk i (pt : V) from this _
    intro i
    induction i with
    | zero => exact ok
    | succ i ih => rw [FieldOk, ssnd_pt]; exact ⟨ok, ih⟩
  have ⟨⟨B, hb, hy⟩, rest⟩ := tailOk hu (small hu) hf
  rw [blockInj, ptAt_pos hu, FieldOk, ssnd_inj]
  exact ⟨sigmaOk_spair hu (omega_mem_univ_of_ne_zero hu) hb (vnat_mem_omega _) hy, rest j hj⟩

end

end ConLeche.Model.IndSig lim
