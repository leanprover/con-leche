module

public import ConLeche.Model.Inductives.SupportFrame
import ConLeche.Verify.SubstFvars
import ConLeche.Semantics.EvalKit
import ConLeche.Semantics.EvalGen
import ConLeche.Verify.Inductives.ReplaceApps
import ConLeche.Semantics.BasisTypesEq

public section

/-!
# A container frame's crest, read

At a container frame (`FrameAt`), the walk substitutes the frame's levels, parameters and holes
into each group constructor's stored type (`nestCrest`).  `crest` reads the result: at the
valuation `insert`, which places the holes of a tuple `Y` above the frame's ancestor holes, its
field telescope is `D`'s at the parameter values and the tuple's holes, and its result is the
member's frame hole applied to arguments that read as `D`'s result indices.  `assign` (the
level assignment at the frame's levels), `values` (the frame's parameter values), `insert` and
`substitute` (into `D`'s canonical crest) are the vocabulary of SupportMove.lean and
SupportConstructors.lean.
-/

namespace ConLeche.Model

variable {lim : Nat}
open Sem SetTheory SetModel Tower

universe w

section
variable {V : Type w} {φ : Name → Nat} {σ : Nat → V} {τ : Nat → V} [SetTheory V]

/-- Placement moves to a valuation that agrees below the term's scope. -/
theorem fvarsOk_of_agree_below {d : Nat} {φ : Name → Nat} {e : Expr} {M : Name → List Nat → V}
    (sc : Expr.WScoped d e) (ag : ∀ i, i < d → σ i = τ i) (h : FvarsOk M φ σ e) :
    FvarsOk M φ τ e := by
  intro l hl
  have ⟨lt, wt⟩ := Expr.WScoped_leaves e sc l hl
  have same := fun i hi => ag i (Nat.lt_trans hi lt)
  have ⟨mem, wd⟩ := h _ hl
  have eq := eval_congr_σ (M := M) (φ := φ) same ρ₀ wt.fvarsBelow
  rw [← ag l.1 lt, ← eq]
  exact ⟨mem, (WD_congr_σ same _ wt.fvarsBelow).mp wd.1, eq ▸ wd.2⟩

end

end ConLeche.Model

namespace ConLeche.Model
open Sem SetTheory SetModel Tower

universe w
variable {V : Type w} [SetTheory V] {E : Env} {m : EnvModel V E} {D : LfpDatum V}
  {ctx : NestCtx} {prog : List NestHole} {us : List Level} {ds : List Expr} {grp : List (Name × Expr)}
  {φ : Name → Nat} {σ : Nat → V}

/-- Substituting distinct level parameters by `us` sends the parameters themselves to `us`. -/
theorem substLevelsSelf {lps : List Name} {us : List Level} (nd : lps.Nodup)
    (len : us.length = lps.length) : (lps.map Level.param).map (Level.subst lps us) = us := by
  induction lps generalizing us with
  | nil => simp_all
  | cons p ps ih =>
    cases us with
    | nil => simp at len
    | cons u us =>
      have ⟨np, np'⟩ := List.nodup_cons.mp nd
      simp only [List.map_cons, List.cons.injEq]
      refine ⟨by simp [Level.subst, Level.subst.go], ?_⟩
      refine Eq.trans ?_ (ih np' (Nat.succ.inj len))
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun p' h => ?_
      have hne : p ≠ p' := fun e => np (e ▸ h)
      simp [Function.comp_apply, Level.subst, Level.subst.go, hne]

/-- A substitution of free variables reads as the valuation of the substituted terms, binder by
binder. -/
theorem teleSubstitution {b : Nat} {s : Nat → Expr} {n : Nat} {A : Expr}
    (closed : ∀ i, i < b → (s i).looseBVarsBounded 0 = true)
    (ρ : BVarIdx → V) (sh : (A.stripPis n).isSome = true) :
    evalTele m.M φ σ n ρ (A.substFvars b b s) =
      evalTele m.M φ (substFvarsVal m.M φ b b s σ) n ρ A := by
  induction n generalizing A ρ with
  | zero => rfl
  | succ n ih =>
    obtain ⟨X, Y, rfl, tail⟩ := stripPis_succ sh
    simp only [Expr.substFvars, evalTele, eval_substFvars closed, TeleS.cons.injEq, true_and]
    funext x
    exact ih _ tail

/-- A substitution keeps the binder count and commutes with taking the body. -/
theorem bodySubstitution {b : Nat} (s : Nat → Expr) {n : Nat} {A : Expr}
    (sh : (A.stripPis n).isSome = true) :
    ((A.substFvars b b s).stripPis n).isSome = true ∧
      piBody n (A.substFvars b b s) = (piBody n A).substFvars b b s := by
  induction n generalizing A with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    obtain ⟨X, Y, rfl, tail⟩ := stripPis_succ sh
    simp only [Expr.substFvars, Expr.stripPis, Option.isSome_map, piBody]
    exact ih tail

namespace FrameAt lim

section
variable (F : FrameAt lim m ctx prog us ds grp D)

/-- The level assignment of `D`'s level parameters at the frame's levels `us`. -/
@[expose] def assign (D : LfpDatum V) (φ : Name → Nat) (us : List Level) := Level.substFn φ D.lps us

/-- The values of the terms `ds` at the valuation `σ`: the frame's parameter values. -/
@[expose] noncomputable def values (M : Name → List Nat → V) (φ : Name → Nat) (ds : List Expr) (σ : Nat → V) :=
  ds.map (eval M φ σ ρ₀)

/-- The valuation `σ` with the frame's holes at the levels `hi ..`: group member `p`'s hole value
at the tuple `Y`. -/
@[expose] noncomputable def insert (M : Name → List Nat → V) (φ : Name → Nat) (D : LfpDatum V) (us : List Level)
    (ds : List Expr) (grp : List (Name × Expr)) (hi : Nat) (σ : Nat → V) (Y : Nat → V) :=
  setFs σ hi (grp.map (fun p => D.holeVal (assign D φ us) (values M φ ds σ) Y (D.names.idxOf p.1)))

/-- The substitution into `D`'s canonical crest: parameter `l` by `ds[l]`, member `c`'s variable
by its frame hole. -/
def substitute (D : LfpDatum V) (ds : List Expr) (grp : List (Name × Expr)) (hi l : Nat) :=
  if l < D.nP then ds.getD l default else (grpHoles hi grp).getD (index grp D (l - D.nP)) default

include F

/-- Member `c`'s variable goes to its frame hole. -/
theorem substituteHole {c : Nat} (hc : c < D.k) :
    substitute D ds grp (ctx.hiAt prog.length) (D.nP + c) =
      .fvar (ctx.hiAt prog.length + index grp D c) (grp[index grp D c]'(F.index_lt hc)).2 := by
  have lt := F.index_lt hc
  simp [substitute, grpHoles, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt,
    show ¬ D.nP + c < D.nP by omega]

theorem substituteBound (args : ∀ e ∈ ds, Frame (ctx.hiAt prog.length) e) :
    ∀ i, i < D.nP + D.k → (substitute D ds grp (ctx.hiAt prog.length) i).looseBVarsBounded 0 = true := by
  intro i hi
  by_cases h : i < D.nP
  · rw [substitute, ite_eq_left h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (F.params.symm ▸ h)]
    exact (args _ (List.getElem_mem _)).2.1
  have eq : i = D.nP + (i - D.nP) := by omega
  rw [eq, F.substituteHole (by omega)]
  rfl

/-- At `insert`, the substitution reads as `D`'s crest valuation (`crestVal`) at the parameter
values and the tuple's holes. -/
theorem substituteValue (args : ∀ e ∈ ds, Frame (ctx.hiAt prog.length) e) (Y : Nat → V) :
    ∀ i, i < D.nP + D.k →
      substFvarsVal m.M φ (D.nP + D.k) (D.nP + D.k) (substitute D ds grp (ctx.hiAt prog.length))
        (insert m.M φ D us ds grp (ctx.hiAt prog.length) σ Y) i =
      crestVal (values m.M φ ds σ) (D.holes (assign D φ us) (values m.M φ ds σ) Y) i := by
  intro i hi
  rw [substFvarsVal, ite_eq_left hi]
  have len : (values m.M φ ds σ).length = D.nP := by simp [values, F.params]
  by_cases h : i < D.nP
  · have lt := F.params.symm ▸ h
    rw [substitute, ite_eq_left h, crestVal, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (len.symm ▸ h)]
    simp only [values, List.getElem?_map, List.getElem?_eq_getElem lt, Option.map_some,
      Option.getD_some]
    exact eval_congr_σ (fun _ hk => setFs_lt _ hk) _ (args _ (List.getElem_mem lt)).1.fvarsBelow
  let c := i - D.nP
  have eq : i = D.nP + c := by dsimp [c]; omega
  have hc : c < D.k := by dsimp [c]; omega
  have j := F.index_lt hc
  rw [eq, F.substituteHole hc, eval_fvar, insert, setFs_at _ (by simpa using j), crestVal,
    List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega), len, Nat.add_sub_cancel_left]
  rw [show ((D.holes (assign D φ us) (values m.M φ ds σ) Y)[c]?).getD empty =
    (D.holes (assign D φ us) (values m.M φ ds σ) Y).getD c empty from (List.getD_eq_getElem?_getD ..).symm,
    LfpDatum.holes_getD hc]
  simp only [List.getElem?_map, List.getElem?_eq_getElem j, Option.map_some, Option.getD_some]
  rw [F.index_member hc]

end

section

variable {V : Type w} [SetTheory V] {E : Env} {m : EnvModel V E} {D : LfpDatum V}
  {ctx : NestCtx} {prog : List NestHole} {us : List Level} {ds : List Expr} {grp : List (Name × Expr)}
  (F : FrameAt lim m ctx prog us ds grp D)

theorem subApp (b : Nat) (s : Nat → Expr) (ps : List Name) (ls : List Level) (f : Expr) :
    ∀ (args : List Expr),
      ((f.mkAppN args).instantiateLevelParams ps ls).substFvars b b s =
      ((f.instantiateLevelParams ps ls).substFvars b b s).mkAppN
        (args.map fun a => (a.instantiateLevelParams ps ls).substFvars b b s)
  | [] => rfl
  | a :: args => subApp b s ps ls (.app f a) args

/-- **A group constructor's walked crest, read**: it has `D.nF c j` binders, its body is member
`c`'s frame hole applied to `bs`, and at fitting parameter values and a tuple `Y` of the tuple
space, at `insert`, its fields read as `D`'s fields and `bs` as `D`'s result indices. -/
theorem crest (args : ∀ e ∈ ds, Frame (ctx.hiAt prog.length) e)
    {c j : Nat} (hc : c < D.k) (hj : j < D.nctors c) {cv : ConstantVal} {dest : Name}
    (found : E.find? (D.ctorName c j) = some (.ctorInfo cv D.nP (D.nF c j) dest))
    {T : Expr} (walk : nestCrest (grp.map (·.1)) us ds (grpHoles (ctx.hiAt prog.length) grp)
      (cv.type.instantiateLevelParams cv.levelParams us) = some T) :
    (T.stripPis (D.nF c j)).isSome = true ∧
    ∃ bs,
      piBody (D.nF c j) T =
        Expr.mkAppN (.fvar (ctx.hiAt prog.length + index grp D c) (grp[index grp D c]'(F.index_lt hc)).2) bs ∧
      ∀ (φ : Name → Nat) (σ Y : Nat → V),
        let ps := values m.M φ ds σ
        let q := assign D φ us
        let τ := insert m.M φ D us ds grp (ctx.hiAt prog.length) σ Y
        FitsS (D.params q) ps → InTupleSpace (D.w q) D.N (D.idx q ps) Y →
        TeleEq (evalTele m.M φ τ (D.nF c j) ρ₀ T) (D.fields q c j ps (D.holes q ps Y)) ∧
        ∀ fs, D.resIdx q c j ps (D.holes q ps Y) fs = bs.map (eval m.M φ τ (pushList fs ρ₀)) := by
  have ⟨cv', _, h, free, levels, _, A, canon, occ, sh, ⟨ty, es, body, indices⟩, fields⟩ :=
    (m.lfp_ok D F.stored).2.2.2.1.2 c hc j hj
  have same := (ConstantInfo.ctorInfo.inj (Option.some.inj (found.symm.trans h))).1
  subst cv'
  have ⟨_, _, lookup, nd⟩ := F.own.lvlNodup c hc
  have ⟨_, _, hf, ls, _⟩ := (m.lfp_ok D F.stored).2.2.1 c hc
  rw [hf, Option.some.injEq, ConstantInfo.indInfo.injEq] at lookup
  rw [← lookup.1, ls] at nd
  rw [levels] at canon walk
  let s := substitute D ds grp (ctx.hiAt prog.length)
  let B := A.instantiateLevelParams D.lps us
  have eq := Expr.frameCrest_eq (s := s) (b := D.nP + D.k) (D := D.nP + D.k)
    (holes := grpHoles (ctx.hiAt prog.length) grp)
    (by rw [F.count]) (substLevelsSelf nd F.levels) F.params F.members
    (fun i hi => ite_eq_left hi)
    (fun i _ => by simp [s, substitute, index, LfpDatum.member, Nat.add_sub_cancel_left,
      show ¬ D.nP + i < D.nP by omega])
    (by simp [grpHoles]) free occ canon
  obtain rfl := Option.some.inj (walk.symm.trans eq)
  have shB : (B.stripPis (D.nF c j)).isSome = true :=
    Expr.stripPis_instantiateLevelParams_isSome _ _ _ sh
  have lim := F.substituteBound args
  have below : A.fvarsBelow (D.nP + D.k) := by
    refine (Expr.WScoped_of_leaves A fun l hl => ?_).fvarsBelow
    obtain ⟨i, hi, rfl⟩ := fvarLeaves_nestCanonCrest free canon l hl
    rw [F.count] at hi
    exact ⟨hi, by simp [Expr.WScoped]⟩
  refine ⟨(bodySubstitution s shB).1,
    es.map (fun e => (e.instantiateLevelParams D.lps us).substFvars (D.nP + D.k) (D.nP + D.k) s), ?_, ?_⟩
  · rw [(bodySubstitution s shB).2, piBody_instLevels, body]
    rw [subApp]
    simp only [Expr.instantiateLevelParams]
    rw [Expr.substFvars_fvar_lt (by omega)]
    exact congrArg (fun f => f.mkAppN
      (es.map fun a => (a.instantiateLevelParams D.lps us).substFvars (D.nP + D.k) (D.nP + D.k) s))
      (F.substituteHole hc)
  intro φ σ Y ps q τ hp hY
  have hs := LfpDatum.holes_mem (Nat.le_of_eq F.width.symm) hY.toU
  have eq := F.substituteValue (φ := φ) (σ := σ) args Y
  refine ⟨?_, fun fs => ?_⟩
  · rw [teleSubstitution lim _ shB, evalTele_instLevels, evalTele_congr_σ eq _ _ below]
    exact (fields q ps _ hp (by simp [LfpDatum.holes]) hs).1
  rw [indices q ps _ fs hp, List.map_map]
  refine List.map_congr_left fun a ha => ?_
  have b := fvarsBelow_piBodyE (D.nF c j) below
  rw [body] at b
  unfold Function.comp
  rw [eval_substFvars lim, eval_instLevels]
  exact (eval_congr_σ eq _ (Expr.fvarsBelow_getAppArgs _ b _
    (by rwa [Expr.getAppArgs_mkAppN]))).symm

end
end FrameAt lim

namespace IndSig lim
variable {σ τ : Nat → V}

end IndSig lim

end ConLeche.Model
