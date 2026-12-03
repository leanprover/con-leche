module

public import ConLeche.Model.Inductives.StoredRecs

public section

/-!
# The rule-less recursors valued by another model (task #643)

The stream's recursor rules are compared with the generated ones at the constructors'
environment with the generated recursors consed WITHOUT rules (`consBlockRecsBare`,
`streamRecsCheck`).  To read that comparison in a model `M'` of the block, the uniqueness proof
needs an `EnvModel` of that environment whose recursors are `M'`'s: `bareRecs_leaves` builds it
from a model of the constructors' environment and any recursor values in their (generated)
types — no ι contract is owed, the recursors being rule-less.  It is `bareRecs_model` with the
recursors' values given instead of read off the generated install.
-/

namespace ConLeche.Unique
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.Model
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal BlockShape TargetMajor σ₀ ρ₀)

universe w

variable {V : Type w} [SetTheory V]

/-- The model `MC` with the generated recursors' names valued by `L`. -/
@[expose] noncomputable def withRecs (MC L : Name → List Nat → V)
    (out : List (ConstantVal × TargetMajor × List Expr)) : Name → List Nat → V :=
  fun n => if n ∈ out.map (·.1.name) then L n else MC n

/-- **`blockRecStagedS_of`, keeping the model's valuation**: the new model is `M'` itself. -/
theorem stagedModel_of {envC env₃ : Env} (mC : EnvModel V envC) (hwf : ConLeche.EnvWF env₃)
    (hfind : ∀ (n : Name) (c : ConstantInfo), envC.find? n = some c → env₃.find? n = some c)
    {M' : Name → List Nat → V} (hag : AgreeOn envC mC.M M')
    (hnew : ∀ n ci, env₃.find? n = some ci → envC.find? n = none →
      (∃ cv mI rP isK rules, ci = .recInfo cv mI rP isK rules) ∧
      ∀ vals : List Nat, vals.length = ci.toConstantVal.levelParams.length →
        WellDenotedTy M' (Level.assign ci.toConstantVal.levelParams vals) σ₀ ρ₀
            ci.toConstantVal.type ∧
          M' n vals ∈ˢ eval M' (Level.assign ci.toConstantVal.levelParams vals) σ₀ ρ₀
            ci.toConstantVal.type)
    (hlaws : EnvLaws V env₃ M') (hlfp : ∀ D ∈ mC.lfpBlocks, LfpOk env₃ M' D) :
    ∃ m' : EnvModel V env₃, m'.M = M' := by
  refine ⟨⟨hwf, M', ?_, ?_, ?_, hlaws, mC.lfpBlocks, hlfp⟩, rfl⟩
  · intro n ci hf vals hlen
    cases hC : envC.find? n with
    | none => exact (hnew n ci hf hC).2 vals hlen
    | some ci' =>
      obtain rfl : ci' = ci := Option.some.inj ((hfind n ci' hC).symm.trans hf)
      obtain ⟨-, -, hcr, -, -⟩ := mC.wf.consts _ (ConLeche.Env.find?_mem hC)
      obtain ⟨⟨hwd, hty⟩, hmem⟩ := mC.const_ty n ci' hC vals hlen
      have hn : (envC.find? n).isSome = true := by rw [hC]; rfl
      refine ⟨⟨(WD_congr_M hag ρ₀ hcr).mp hwd, ?_⟩, ?_⟩
      · rw [← eval_congr_M hag ρ₀ hcr]; exact hty
      · rw [← eval_congr_M hag ρ₀ hcr, ← hag n hn]; exact hmem
  · intro n cv value hint hf vals
    cases hC : envC.find? n with
    | none =>
      obtain ⟨cv', mI, rP, isK, rules, h⟩ := (hnew n _ hf hC).1
      exact nomatch h
    | some ci' =>
      obtain rfl : ci' = .defnInfo cv value hint := Option.some.inj ((hfind n ci' hC).symm.trans hf)
      obtain ⟨-, -, -, -, hd, -⟩ := mC.wf.consts _ (ConLeche.Env.find?_mem hC)
      obtain ⟨-, -, hcr, -⟩ := hd cv value hint rfl
      obtain ⟨heq, hwd⟩ := mC.defn n cv value hint hC vals
      have hn : (envC.find? n).isSome = true := by rw [hC]; rfl
      exact ⟨by rw [← hag n hn, heq, eval_congr_M hag ρ₀ hcr], (WD_congr_M hag ρ₀ hcr).mp hwd⟩
  · intro n cv nP nF T hf vals hlen
    cases hC : envC.find? n with
    | none =>
      obtain ⟨cv', mI, rP, isK, rules, h⟩ := (hnew n _ hf hC).1
      exact nomatch h
    | some ci' =>
      obtain rfl : ci' = .ctorInfo cv nP nF T := Option.some.inj ((hfind n ci' hC).symm.trans hf)
      have hn : (envC.find? n).isSome = true := by rw [hC]; rfl
      rw [← hag n hn]
      exact mC.ctor_arity n cv nP nF T hC vals hlen

/-- **The comparison environment valued by given recursors** (see the module docstring). -/
theorem bareRecs_leaves {envC : Env} {q : BlockShape}
    {out : List (ConstantVal × TargetMajor × List Expr)} (mC : EnvModel V envC)
    (hoffC : OffBase envC mC.M)
    (hfr : ∀ g ∈ out, envC.find? g.1.name = none)
    (hnd : (out.map (·.1.name)).Nodup)
    (hnres : ∀ g ∈ out, ConLeche.reservedRecName g.1.name = false)
    (hresB : ∀ g ∈ out, ConLeche.reservedBasisNames.contains g.1.name = false)
    (hwfB : ConLeche.EnvWF
      (ConLeche.consBlockRecsBare q 0 (out.map fun t => (t.1, t.2.1.nIdx)) envC))
    (hcrG : ∀ g ∈ out, g.1.type.constsResolve envC = true) (L : Name → List Nat → V)
    (hrow : ∀ g ∈ out, ∀ vals : List Nat, vals.length = g.1.levelParams.length →
      WellDenotedTy mC.M (Level.assign g.1.levelParams vals) σ₀ ρ₀ g.1.type ∧
        L g.1.name vals ∈ˢ eval mC.M (Level.assign g.1.levelParams vals) σ₀ ρ₀ g.1.type) :
    ∃ mB : EnvModel V (ConLeche.consBlockRecsBare q 0 (out.map fun t => (t.1, t.2.1.nIdx)) envC),
      mB.M = withRecs mC.M L out ∧ AgreeOn envC mC.M mB.M ∧
        OffBase (ConLeche.consBlockRecsBare q 0 (out.map fun t => (t.1, t.2.1.nIdx)) envC)
          mB.M := by
  have hfrE : ∀ c ∈ (bareEntries q 0 out).reverse, envC.find? c.name = none := by
    intro c hc
    obtain ⟨j, t, hj, rfl⟩ := bareEntries_mem (List.mem_reverse.mp hc)
    exact hfr t (List.mem_of_getElem? hj)
  have hextB : ∀ n ci, envC.find? n = some ci →
      (ConLeche.consBlockRecsBare q 0 (out.map fun t => (t.1, t.2.1.nIdx)) envC).find? n =
        some ci := by
    intro n ci hf
    rw [consBlockRecsBare_eq_list]
    exact find?_append_of_fresh' hf hfrE
  have hcases : ∀ n ci,
      (ConLeche.consBlockRecsBare q 0 (out.map fun t => (t.1, t.2.1.nIdx)) envC).find? n =
        some ci → envC.find? n = some ci ∨ ∃ j g, out[j]? = some g ∧ g.1.name = n ∧
          ci = bareEntryAt q j g := by
    intro n ci hf
    rcases find?_consBlockRecsBare_pos hf with h | ⟨j, t, hj, hn, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨j, t, hj, hn, by rw [Nat.zero_add]⟩
  -- the new model agrees with `mC` below
  have hag : AgreeOn envC mC.M (withRecs mC.M L out) := by
    intro n hn
    have hno : n ∉ out.map (·.1.name) := fun hm => by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hm
      rw [hfr g hg] at hn; exact nomatch hn
    simp only [withRecs, hno, ↓reduceIte]
  have hfresh : FreshRecs envC (bareEntries q 0 out).reverse := by
    refine ⟨hfrE, ?_, fun c hc => ?_, fun c hc => ?_⟩
    · rw [List.map_reverse, (List.reverse_perm _).nodup_iff, bareEntries_names]; exact hnd
    · obtain ⟨j, t, hj, rfl⟩ := bareEntries_mem (List.mem_reverse.mp hc)
      exact ⟨_, _, _, _, _, rfl, fun r hr => nomatch hr⟩
    · obtain ⟨j, t, hj, rfl⟩ := bareEntries_mem (List.mem_reverse.mp hc)
      exact ⟨hnres t (List.mem_of_getElem? hj), hresB t (List.mem_of_getElem? hj)⟩
  have hxB : EnvExtS envC
      (ConLeche.consBlockRecsBare q 0 (out.map fun t => (t.1, t.2.1.nIdx)) envC) := by
    rw [consBlockRecsBare_eq_list]; exact envExtS_recsCons mC.wf hfresh.1
  have hrec : RecRules
      (ConLeche.consBlockRecsBare q 0 (out.map fun t => (t.1, t.2.1.nIdx)) envC)
      (withRecs mC.M L out) := by
    intro φ n cv mI rP isK rules hf rl hrl
    rcases hcases _ _ hf with hC | ⟨j, g, -, -, he⟩
    · exact recRuleLawS_ext hxB mC.wf mC.laws.rec_ctors hag hC hrl
        (mC.laws.rec_rules φ n cv mI rP isK rules hC rl hrl)
    · simp only [bareEntryAt, ConstantInfo.recInfo.injEq] at he
      obtain ⟨-, -, -, -, rfl⟩ := he
      exact nomatch hrl
  have hlaws : EnvLaws V
      (ConLeche.consBlockRecsBare q 0 (out.map fun t => (t.1, t.2.1.nIdx)) envC)
      (withRecs mC.M L out) := by
    rw [consBlockRecsBare_eq_list] at hrec ⊢
    exact envLawsS_recsCons mC.wf (mC.laws.agree mC.wf hag) hfresh hrec
  obtain ⟨mB, hMB⟩ := stagedModel_of mC hwfB hextB (M' := withRecs mC.M L out) hag
    (fun n ci hf hn => by
      rcases hcases _ _ hf with hC | ⟨j, g, hg, rfl, rfl⟩
      · rw [hn] at hC; exact nomatch hC
      refine ⟨⟨_, _, _, _, _, rfl⟩, fun vals hvl => ?_⟩
      have hgm : g ∈ out := List.mem_of_getElem? hg
      obtain ⟨hW, hmem⟩ := hrow g hgm vals hvl
      have hcr := hcrG g hgm
      have hL : withRecs mC.M L out g.1.name = L g.1.name := by
        simp only [withRecs, List.mem_map_of_mem (f := fun x => x.1.name) hgm, ↓reduceIte]
      show WellDenotedTy _ (Level.assign g.1.levelParams vals) σ₀ ρ₀ g.1.type ∧
        withRecs mC.M L out g.1.name vals ∈ˢ
          eval _ (Level.assign g.1.levelParams vals) σ₀ ρ₀ g.1.type
      refine ⟨⟨(WD_congr_M hag ρ₀ hcr).mp hW.1, ?_⟩, ?_⟩
      · rw [← eval_congr_M hag ρ₀ hcr]; exact hW.2
      · rw [← eval_congr_M hag ρ₀ hcr, hL]; exact hmem)
    hlaws (fun D hD => LfpOk.transport mC.wf hag (fun n ci hf _ => hextB n ci hf) (mC.lfp_ok D hD))
  refine ⟨mB, hMB, hMB ▸ hag, fun n hn => ?_⟩
  rw [hMB]
  have hno : n ∉ out.map (·.1.name) := fun hm => by
    obtain ⟨j, g, hg, rfl⟩ : ∃ (j : Nat) (g : ConstantVal × TargetMajor × List Expr),
        out[j]? = some g ∧ g.1.name = n := by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hm
      obtain ⟨j, hj⟩ := List.getElem?_of_mem hg
      exact ⟨j, g, hj, rfl⟩
    have := find?_consBlockRecsBare_at (q := q) (m := 0) (env := envC) hnd hg
    rw [hn] at this; exact nomatch this
  have hC : envC.find? n = none := by
    cases h : envC.find? n with
    | none => rfl
    | some ci => rw [hextB n ci h] at hn; exact nomatch hn
  simp only [withRecs, hno, ↓reduceIte]
  exact hoffC n hC

/-- **A stream rule's right-hand side is the generated one's on values**, at any model of the
comparison environment (`streamRecsCheck`: equal, or `ruleAgree`, read by `storedRhs_sem`). -/
theorem streamRhs_eval {envB : Env} (mB : EnvModel V envB) (hoffB : OffBase envB mB.M)
    {recs : List ConLeche.RecShape} {out : List (ConstantVal × TargetMajor × List Expr)}
    (hS : ConLeche.streamRecsCheck (m := ConLeche.CheckM) (ConLeche.pureOps .verified)
      (ConLeche.mkFEnv envB) recs out = .ok ())
    {j : Nat} {rc : ConLeche.RecShape} {g : ConstantVal × TargetMajor × List Expr}
    (hr : recs[j]? = some rc) (hg : out[j]? = some g)
    {i : Nat} {r : ConLeche.RecRule} {gi : Expr} (hri : rc.rules[i]? = some r)
    (hgi : g.2.2[i]? = some gi) (hgb : gi.looseBVarsBounded 0 = true) (φ : Name → Nat) :
    eval mB.M φ σ₀ ρ₀ r.rhs = eval mB.M φ σ₀ ρ₀ gi := by
  obtain ⟨-, hall⟩ := ConLeche.streamRecsCheck_inv hS
  obtain ⟨-, -, hcmp⟩ := ConLeche.streamRecCheck_inv (hall j rc g hr hg)
  obtain ⟨-, hrules⟩ := ConLeche.streamRecCompare_inv hcmp
  obtain ⟨-, hallr⟩ := ConLeche.streamRulesCheck_inv hrules
  rcases (hallr i r gi hri hgi).2 with heq | hag
  · rw [heq]
  · exact (storedRhs_sem mB hoffB hag hgb φ).2

end ConLeche.Unique
