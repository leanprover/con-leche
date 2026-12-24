module

public import ConLeche.Model.Inductives.Generation
public import ConLeche.Model.Inductives.Laws
import ConLeche.Verify.Inductives.NestScope
import ConLeche.Verify.Inductives.StreamRecsInv
import ConLeche.Verify.Inductives.RunInversions

public section

/-!
# The recursor rules at the installed environment

The recursor laws of `EnvLaws` at `env₂`.  Every rule of a stored recursor names a stored
constructor (`Stored.recCtors`): a block recursor's rule names a constructor of its class's
major, a block member's constructor or, at a nested occurrence, one of the container's
(`Stored.branch`).  The ι contract `RecRules` holds at `env₂` once every rule of the block's
recursors satisfies it; the prefix's recursors keep theirs (`Stored.rules`).  `blockInstall`
passes both to `Stored.laws`.
-/

namespace ConLeche.Model.IndSig lim

variable {lim : Nat}
open Sem SetTheory

universe w
variable {V : Type w} [SetTheory V] {env env₂ : Env} {block : List ConstantInfo}
  {raw : BlockShape} {I : IndSig lim env block raw env₂}

variable (S : I.Stored)
include S

/-- Every constructor of a recursor class is stored at `env₂`. -/
theorem Stored.branch (c : Fin I.gen.Ms.length) (x : ConstantVal × Nat)
    (hx : x ∈ (I.row c).ctors) :
    ∃ np t, env₂.find? x.1.name = some (.ctorInfo x.1 np x.2 t) := by
  have ⟨a, _, _, eq, ⟨run⟩⟩ := I.rowRun c
  rw [eq] at hx
  change x ∈ a.ctors at hx
  cases run.major with
  | member _ i ms _ _ hm =>
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hm
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    exact ⟨_, _, S.constructor ⟨i, hi⟩ ⟨j, hj⟩⟩
  | outside _ _ _ _ _ _ _ _ _ ctors =>
    have ⟨n, np, t, found⟩ := nestContainer_mem ctors x hx
    change (mkFEnv I.E).find? n = _ at found
    rw [mkFEnv_find?] at found
    have eq : x.1.name = n := Env.find?_name found
    have ⟨_, _, _, _, _, _, _, hE, _⟩ := checkBlockInds_shape I.inds
    rw [hE] at found
    rw [eq]
    exact ⟨np, t, S.keep _ _ (consBlockInds_ctorInfo found)⟩

/-- Every rule of a block recursor names a constructor stored at `env₂`. -/
theorem Stored.rule {rc : RecShape} (hr : rc ∈ I.p.recs) {rl : RecRule} (hl : rl ∈ rc.rules) :
    ∃ cv np nf t, env₂.find? rl.ctor = some (.ctorInfo cv np nf t) := by
  have ⟨i, hi⟩ := List.getElem?_of_mem hr
  have ⟨c, cv, hc, hcv, _⟩ := (classRecTysOk_run I.gen.hcvGs).2 _ _ hi
  have ⟨rhs, out, _⟩ := (classRecsRulesOk_run I.gen.hrules).2 i cv c hcv hc
  have h := (streamRecsCheck_inv I.stream).2 i rc _ hi (by rw [ruleOut_getElem?, out]; rfl)
  rcases (streamRecCheck_of_ruleOut (p := I.p) (g := (cv, I.gen.g.cls.getD c default, rhs)) h).2
      with nil | chk
  · rw [nil] at hl; exact nomatch hl
  have names := streamRulesShape_names (streamRecCheck_inv chk).1
  have mem := List.mem_map_of_mem (f := RecRule.ctor) hl
  rw [names] at mem
  have lt : c < I.gen.Ms.length := by
    rw [(classesNfs_run I.gen.hMs).1, (classMajors_run I.gen.hMs₀).1, mapM_ok_length I.gen.hkeys]
    exact classRead_recCls_lt I.gen.hrd c (List.mem_of_getElem? hc)
  change rl.ctor ∈ (I.gen.Ms.getD c default).ctors.map (·.1.name) at mem
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt] at mem
  have ⟨x, hx, eq⟩ := List.mem_map.mp mem
  have ⟨np, t, he⟩ := S.branch ⟨c, lt⟩ x hx
  rw [← eq]
  exact ⟨_, np, _, t, he⟩

/-- **Every stored recursor's rules name stored constructors** (`RecCtorsStored`) at
`env₂`. -/
theorem Stored.recCtors (old : RecCtorsStored env) : RecCtorsStored env₂ := by
  intro n cv mi rp k rs hf r hr
  rcases S.lookup hf with h | h
  · have ⟨_, _, _, _, found⟩ := old _ _ _ _ _ _ h _ hr
    exact ⟨_, _, _, _, S.keep _ _ found⟩
  cases h with
  | recursor hrc =>
    obtain ⟨rl, hl, rfl⟩ := List.mem_map.mp hr
    exact S.rule (rl := rl) hrc hl

/-- `env₂`, with `env`'s tables, extends `env`. -/
theorem Stored.constants (wf : EnvWF env) : EnvExtS env {env₂ with tables := env.tables} := by
  refine ⟨S.keep, wf.findTable?_extend (fun n hn => ?_) rfl⟩
  have ⟨ci, hf⟩ := Option.isSome_iff_exists.mp hn
  change (env₂.find? n).isSome = true
  rw [S.keep _ _ hf]
  rfl

/-- **The ι contract at `env₂`** (`RecRules`), given the law of every rule of the block's
recursors. -/
theorem Stored.rules (m : EnvModel V env) {N : Name → List Nat → V} (ag : AgreeOn env m.M N)
    (new : ∀ ψ rc, rc ∈ I.p.recs → ∀ rl ∈ rc.rules,
      RecRuleLaw env₂ N ψ rc.cvR.name rc.cvR rc.mI rc.rP rc.isK {rl with fire := recFire I.p rc}) :
    RecRules env₂ N := by
  let E := {env₂ with tables := env.tables}
  suffices RecRules E N from this
  refine recRulesS_ext (S.constants m.wf) m.wf m.laws.rec_ctors ag m.laws.rec_rules ?_
  intro ψ n cv mi rp k rs hf none rl hr
  rcases S.lookup hf with old | h
  · rw [none] at old; exact nomatch old
  rw [← Env.find?_name hf]
  cases h with
  | recursor hrc =>
    obtain ⟨r, hl, rfl⟩ := List.mem_map.mp hr
    exact new ψ _ hrc _ hl

end ConLeche.Model.IndSig lim
