module

public import ConLeche.Model.Solution.Shared
import ConLeche.Model.Fold
import ConLeche.Model.Modular.Proofs
import ConLeche.Verify.Driver.Reach
import ConLeche.Verify.Cached.DeclNames
import ConLeche.Model.Modular.Valid

public section

/-!
# A justified axiom's step

A justified axiom `cv` of the input is installed with the renamed solution model's value at its
name, read at the input's level parameters: the solution's constant is `cv` up to those names, and
everything `cv`'s type reads is shared, where the input's model and the solution's agree, so the
type reads alike on both sides (`eval_congr_M`) and the solution's value inhabits it
(`harvestAxiom`).
-/

namespace ConLeche.Model.Solution

open ConLeche ConLeche.Cached ConLeche.Model ConLeche.Model.Modular ConLeche.Verify
open ConLeche.Semantics ConLeche.Sem SetTheory

universe w

variable {V : Type w} [SetTheory V]

/-- **The solution's constant at the input's statement**: the renamed solution's constant of a
justified statement's name reads, at the input's level values, as the statement's type. -/
theorem justified_type {Ef : Env} {cv : ConstantVal} {cS : ConstantInfo}
    (hEf : Ef.find? cv.name = some (.axiomInfo cv)) (hn : cS.name = cv.name)
    (hs : sameCvUpToLevels cv cS.toConstantVal = true)
    (hdef : (renS Ef cS).toConstantVal.type.allLevelParamsDefined
      (renS Ef cS).toConstantVal.levelParams = true) :
    (renS Ef cS).toConstantVal.levelParams.length = cv.levelParams.length ∧
    (∀ (M : Name → List Nat → V) (vals : List Nat),
      eval M (Level.assign cv.levelParams vals) σ₀ ρ₀ cv.type =
        eval M (Level.assign (renS Ef cS).toConstantVal.levelParams vals) σ₀ ρ₀
          (renS Ef cS).toConstantVal.type) ∧
    (Refines (.axiomInfo cv) (renS Ef cS) → (renS Ef cS).toConstantVal = cv) := by
  have hren : renS Ef cS = (if cS.isStmtKind && !reservedBasisNames.contains cS.name &&
        cv.levelParams != cS.toConstantVal.levelParams &&
        levelsRenaming cS.toConstantVal.levelParams cv.levelParams
      then cS.atLps cv.levelParams else cS) := by
    unfold renS; rw [hn, hEf]; rfl
  unfold sameCvUpToLevels at hs
  split at hs
  · next he =>
    have hcv := ConstantVal.eq_of_beqP hs
    have hl : cv.levelParams = cS.toConstantVal.levelParams := by simpa using he
    have hr : renS Ef cS = cS := by rw [hren]; simp [hl]
    rw [hr, ← hcv]
    exact ⟨rfl, fun _ _ => rfl, fun _ => rfl⟩
  · next he =>
    simp only [Bool.and_eq_true] at hs
    obtain ⟨hlr, hb⟩ := hs
    obtain ⟨hlen, hnd, -⟩ := levelsRenaming_spec hlr
    rw [← ConLeche.Cached.ConstantVal.atLps_eq_atLpsC] at hb
    have hcv : cS.toConstantVal.atLps cv.levelParams = cv := ConstantVal.eq_of_beqP hb
    have hne : cv.levelParams ≠ cS.toConstantVal.levelParams := by simpa using he
    have hlr' : levelsRenaming cS.toConstantVal.levelParams cv.levelParams = true := by
      obtain ⟨a, b, c⟩ := levelsRenaming_spec hlr
      simp [levelsRenaming, a, b, c]
    by_cases hc : (cS.isStmtKind && !reservedBasisNames.contains cS.name) = true
    · have hr : renS Ef cS = cS.atLps cv.levelParams := by
        have hcond : (cS.isStmtKind && !reservedBasisNames.contains cS.name &&
            cv.levelParams != cS.toConstantVal.levelParams &&
            levelsRenaming cS.toConstantVal.levelParams cv.levelParams) = true := by
          rw [hc, hlr']; simp [hne]
        rw [hren, ite_eq_left hcond]
      have hcv' : (renS Ef cS).toConstantVal = cv := by rw [hr, atLps_cv, hcv]
      exact ⟨by rw [hcv'], fun _ _ => by rw [hcv'], fun _ => hcv'⟩
    · have hr : renS Ef cS = cS := by
        rw [hren, ite_eq_right]
        intro h
        apply hc
        simp only [Bool.and_eq_true] at h ⊢
        exact h.1.1
      rw [hr] at hdef ⊢
      refine ⟨hlen.symm, fun M vals => ?_, fun hR => ?_⟩
      · rw [← hcv]
        exact eval_instLevels_rename hnd hlen.symm hdef vals ρ₀
      · rcases hR with h | ⟨h, hk⟩
        · rw [← h]; rfl
        · have := congrArg ConstantInfo.toConstantVal h
          exact this.symm.trans rfl


/-- The names a needs walk from scratch lists are all of an expression's names. -/
private theorem needs_mem {e : Expr} {n : Name} (h : n ∈ e.needs) : n ∈ (needsGo {} #[] e).2 := by
  have h0 : Driver.NeedsInv (({} : Std.HashSet Expr), (#[] : Array Name)) := fun k hk => by
    simp at hk
  exact (NeedsSt.expr_spec h0 e).2.2 n h

/-- **A justified axiom's step** (see the module docstring). -/
theorem justStep {JS : Solution} {Ef envS E : Env} (hJ : JS.idx = mkFEnv envS)
    (mp : EnvModel V E) (hcov : LfpCover mp []) (hN : NatFacts E)
    (mS : EnvModel V (renEnv Ef envS)) (hPL : ProofLeaves (renEnv Ef envS) mS.M)
    (hagree : ∀ x, (E.find? x).isSome = true → Shared JS Ef x → mp.M x = mS.M x)
    (hEF : ∀ x ci, E.find? x = some ci → Ef.find? x = some ci)
    (hEFt : ∀ x, (E.find? x).isSome = true → Ef.findTable? x = E.findTable? x)
    {pd : Declaration} {cv : ConstantVal} (hj : justifiable pd = some cv)
    (hwhy : justifyWhy JS (mkFEnv E) cv = none) (hb : basisNamesOk pd = true)
    (hrun : ConstantValRun E cv cv.type)
    (hwf₂ : EnvWF ⟨.axiomInfo cv :: E.consts, E.tables⟩)
    (hEf : Ef.find? cv.name = some (.axiomInfo cv)) :
    ∃ mp' : EnvModel V ⟨.axiomInfo cv :: E.consts, E.tables⟩, AgreeOn E mp.M mp'.M ∧
      LfpCover mp' [] ∧ NatFacts ⟨.axiomInfo cv :: E.consts, E.tables⟩ ∧
      (Shared JS Ef cv.name → mp'.M cv.name = mS.M cv.name) := by
  classical
  -- the record
  have hpd : pd = .axiomDecl cv ∧ builtinAxiomName cv.name = false ∧ natOpName cv.name = false ∧
      reduceOpNames.contains cv.name = false := by
    cases pd with
    | axiomDecl c =>
      simp only [justifiable] at hj
      split at hj
      · exact nomatch hj
      · next hc =>
        obtain rfl := Option.some.inj hj
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
        exact ⟨rfl, hc.1.1.1, hc.1.1.2, hc.1.2⟩
    | _ => simp [justifiable] at hj
  obtain ⟨rfl, hbi, hopn, hro⟩ := hpd
  have hnres : reservedBasisNames.contains cv.name = false := by
    simp only [basisNamesOk, Bool.or_eq_true, beq_iff_eq] at hb
    rcases hb with h | h
    · exfalso; simp [builtinAxiomName, h] at hbi
    · simpa using h
  have hnotreduce : cv.name ∉ reduceOpNames := fun h => by
    have h' : reduceOpNames.contains cv.name = true := List.elem_iff.mpr h
    rw [h'] at hro; exact nomatch hro
  have hfresh : E.find? cv.name = none := Option.isNone_iff_eq_none.mp hrun.1
  -- the justification
  obtain ⟨cS, hfS, hs, T, hT, hTn⟩ := justifyWhy_cone hwhy
  have hfE : (mkFEnv E).find? = E.find? := funext (mkFEnv_find? E)
  have hfEt : (mkFEnv E).findTable? = E.findTable? := funext (mkFEnv_findTable? E)
  rw [hfE, hfEt] at hT
  have hTsh : ∀ n, T n → Shared JS Ef n := fun n hn => ⟨T, coneClosed_lift hEF hEFt hT, hn⟩
  rw [hJ, mkFEnv_find?] at hfS
  have hnS : cS.name = cv.name := Env.find?_name hfS
  let S' := renEnv Ef envS
  let c₀ := renS Ef cS
  have hf₀ : S'.find? cv.name = some c₀ := by
    show (renEnv Ef envS).find? cv.name = _
    rw [renEnv_find, hfS]; rfl
  obtain ⟨hlen, hty, hstmt⟩ := justified_type (V := V) (Ef := Ef) hEf hnS hs
    (mS.wf.consts _ (Env.find?_mem hf₀)).2.1
  -- the input's model, re-valued off the stored names
  have hcov₀ : LfpCover mp.normalize [] := hcov.ofLfpBlocks mp.normalize_lfpBlocks
  have hoff := mp.normalize_offBase
  have hag0 : AgreeOn E mp.M mp.normalize.M := mp.normalize_agree
  generalize mp.normalize = m₀ at hcov₀ hoff hag0
  -- the shared part stored before the record, where the two models agree
  let R := sharedPart (Shared JS Ef) E S'
  have hfS' : ∀ x, Shared JS Ef x → ∃ ci ci', Ef.find? x = some ci ∧ S'.find? x = some ci' ∧
      Refines ci ci' ∧ (reduceOpNames.contains x = true → ci' = ci) :=
    fun x hx => refines_ren hJ ((shared_closed JS Ef x hx).1)
  have hR : ∀ {x}, (R.find? x).isSome = true → Shared JS Ef x ∧ (E.find? x).isSome = true := by
    intro x h
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp h
    exact (sharedPart_find_some hc).2
  have hres : cv.type.constsResolve R = true := by
    obtain ⟨-, -, -, -, -, -, htr, -, -⟩ := hrun
    have h1 : Expr.constsAll (Shared JS Ef) cv.type :=
      constsAll_of_needs fun n hn => hTsh n (hTn n (needs_mem hn))
    have h2 := (Modular.Expr.constsResolve_iff E).mp htr
    refine (Modular.Expr.constsResolve_iff R).mpr (Modular.Expr.constsAll_mono (fun n hn => ?_)
      (Modular.Expr.constsAll_and h1 h2))
    rw [sharedPart_find_of hn.1 hn.2]
    obtain ⟨_, _, -, h3, -⟩ := hfS' n hn.1
    rw [h3]; rfl
  have hagR : AgreeOn R mS.M m₀.M := fun x hx =>
    (hagree x (hR hx).2 (hR hx).1).symm.trans (hag0 x (hR hx).2)
  have heval : ∀ φ, eval mS.M φ σ₀ ρ₀ cv.type = eval m₀.M φ σ₀ ρ₀ cv.type :=
    fun φ => eval_congr_M hagR ρ₀ hres
  -- the leaf: the solution's value
  have hmemA : LeafMem m₀.M cv (mS.M cv.name) := by
    intro vals hl
    have h := (mS.const_ty cv.name c₀ hf₀ vals (by rw [hlen]; exact hl)).2
    rwa [← hty, heval] at h
  obtain ⟨hop1, hop2, hop3⟩ := not_mem_natOpNames_of hopn
  obtain ⟨mp', hM', hL, hpt, hnpt⟩ := harvestAxiom m₀ (type' := cv.type) hrun hwf₂ hnres
    (harvestClaims m₀ hoff) hmemA hnotreduce
    (ownedLawsS_fresh m₀ (c₀ := axiomC cv cv.type) hfresh hwf₂ hop1 hop2 hop3
      (fun _ _ _ _ _ h => nomatch h) fun _ _ _ h => nomatch h)
    (consTransport.lfp m₀ hfresh hwf₂ (agreeOn_MWith _ hfresh))
  have hag' : AgreeOn E m₀.M mp'.M := by rw [hM']; exact agreeOn_MWith _ hfresh
  have hnat : NatFacts (⟨.axiomInfo cv :: E.consts, E.tables⟩ : Env) := by
    refine hN.append (new := [.axiomInfo cv]) rfl fun c hc => ?_
    obtain rfl := List.mem_singleton.mp hc
    have hne : ∀ m, reservedBasisNames.contains m = true → cv.name ≠ m := fun m hm h => by
      rw [h, hm] at hnres; exact nomatch hnres
    exact ⟨hne _ (by decide), hne _ (by decide), hne _ (by decide)⟩
  refine ⟨mp', fun x hx => (hag0 x hx).trans (hag' x hx),
    hcov₀.consValue hfresh hL (fun _ _ h => nomatch h) (fun _ _ _ _ h => nomatch h), hnat,
    fun hsh => ?_⟩
  -- a shared justified name: the solution's statement is the input's
  obtain ⟨ci, ci', g1, g2, g3, -⟩ := hfS' cv.name hsh
  rw [hEf] at g1
  obtain rfl := Option.some.inj g1
  rw [hf₀] at g2
  obtain rfl := Option.some.inj g2
  have hcv₀ : c₀.toConstantVal = cv := hstmt g3
  have hk₀ : c₀.isStmtKind = true := by
    rcases g3 with h | ⟨-, h⟩
    · rw [← h]; rfl
    · exact h
  by_cases hp : SemPropType m₀.M cv.levelParams cv.type
  · have hpS : SemPropType mS.M c₀.toConstantVal.levelParams c₀.toConstantVal.type := by
      rw [hcv₀]
      intro vals hl
      rw [heval]; exact hp vals hl
    funext vals
    rw [hpt hp vals, hPL.prf cv.name c₀ trivial hf₀ hk₀ hpS]
  · rw [hnpt hp]

end ConLeche.Model.Solution
