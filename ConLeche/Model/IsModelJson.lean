module

import ConLeche.Model.PureChecker
import ConLeche.Model.GoodPart
import ConLeche.Verify.AxiomRule
import ConLeche.Verify.Cached.PureRun
import ConLeche.Semantics.DeclWF
public import ConLeche.Driver.Cli
public import ConLeche.IsModel
public import ConLeche.IsModelWithAxioms
public import ConLeche.Cached.Decls
public import ConLeche.Accepts
import ConLeche.Verify.FalseRuns
import ConLeche.Semantics.NoFalse
import ConLeche.Verify.IsModelRecords
import ConLeche.Verify.Frontend.Prepare
import ConLeche.Verify.Driver.Main

public section

/-!
# A lean4export file's records have a model

The proofs `ConLeche/MainTheorem.lean` cites for its theorems about lean4export files:

* `json_isModel`: a run that accepts a file checked the parsed records prepared with the
  built-in prelude (`Driver.runArgs_accept`); they have a model (`model_exists`), so the file's
  own records do;
* `json_no_False`: a run that accepts a `jsonWithTheoremFalse` file accepted a stream with a
  constant of type `False` (`Driver.runArgs_json_false`), whose model makes `False` empty;

`compare_json_isModel` is in `Model/IsModelCompare.lean`.
-/

namespace ConLeche

open SetTheory Frontend

universe w

/-- The records of `ds` are among those of `ds` prepared with the built-in prelude. -/
theorem constantsOf_preparePrelude {pre : PreludeIx} {ds : Array Declaration} {c : ConstantInfo}
    (hc : c ∈ constantsOf ds.toList) : c ∈ constantsOf (preparePrelude pre ds).toList := by
  obtain ⟨d, hd, hc⟩ := mem_constantsOf.1 hc
  exact mem_constantsOf.2 ⟨d, Array.mem_toList_iff.2
    (Frontend.mem_preparePrelude (pre := pre) (Array.mem_toList_iff.1 hd)), hc⟩

/-- **An accepted file's records have a model.** -/
theorem json_isModel (V : Type w) [SetTheory V]
    {file : String} {fs : FS}
    (h : ModelIO.CanGive (Driver.runArgs ["--", file]) fs 0) :
    ∃ b r, fs.file file = some b ∧ parseChunks [b] = .ok r ∧
      ∃ model, IsModel V model (· ∈ constantsOf r.decls.toList) := by
  obtain ⟨_, _, h⟩ := h
  obtain ⟨pre, b, r, env, -, hb, hp, hc⟩ := Driver.runArgs_accept h
  obtain ⟨model, hm⟩ := model_exists V _ rfl rfl _ _ (by rw [hc]; rfl)
  exact ⟨b, r, hb, hp, model, hm.anti fun _ => constantsOf_preparePrelude⟩

/-- **A model as far as the axioms allow is one of fewer declarations**, where no declaration left
out depends on an axiom. -/
theorem IsModelWithAxioms.anti {V : Type w} [SetTheory V] {model : Name → List Nat → V}
    {D D' : Declaration → Prop} (h : IsModelWithAxioms V model D') (hsub : ∀ d, D d → D' d)
    (hout : ∀ d, D' d → ¬ D d → ∀ a, ¬ AxiomOf D' d a) : IsModelWithAxioms V model D := by
  have key : ∀ d a, AxiomOf D' d a → D d → AxiomOf D d a := by
    intro d a ha
    induction ha with
    | self ha => exact fun _ => .self ha
    | @mention d d' a hd' hm ha ih =>
      intro _
      by_cases hD : D d'
      · exact .mention hD hm (ih hD)
      · exact absurd ha (hout d' hd' hD a)
  exact fun d hd hs => h d (hsub d hd) fun a ha => hs a (key d a ha hd)

/-- **Nothing a built-in constant's declaration depends on is a non-standard axiom**, in what the
checker accepts with axioms allowed. -/
theorem checkDecls_builtin {cfg : Cached.Config} (hv : cfg.mode = .verified)
    (ha : cfg.allowAxioms = true) {pins : List NatOpPinSet} {ds : Array Declaration} {env : Env}
    (h : Cached.checkDecls cfg pins ds = .ok env) {d : Declaration} (hd : d ∈ ds.toList)
    (hb : ∃ n ∈ d.names, n ∈ builtinNames) : ∀ a, ¬ AxiomOf (· ∈ ds.toList) d a := by
  obtain ⟨n, fe, r, hrule, -⟩ := Cached.checkDecls_run cfg h
  have run := (Cached.DeclsRun.pureRun hv r rfl Semantics.EnvWF.empty).1
  rw [ha] at run
  obtain ⟨n, hn, hb⟩ := hb
  exact Verify.axiomRule_sound ha hrule (Model.declared_once run)
    (List.mem_flatMap.mpr ⟨n, hb, List.mem_append_left _ List.mem_cons_self⟩) hd hn

/-- **An accepted file, axioms allowed, has a model as far as its axioms allow.**  The prelude's
declarations, which are checked with the file's, depend on none. -/
theorem json_isModelWithAxioms (V : Type w) [SetTheory V] {file : String} {fs : FS}
    (h : ModelIO.CanGive (Driver.runArgs ["--allow-axioms", "--", file]) fs 0) :
    ∃ b r, fs.file file = some b ∧ parseChunks [b] = .ok r ∧
      ∃ model, IsModelWithAxioms V model (· ∈ r.decls.toList) := by
  obtain ⟨_, _, h⟩ := h
  obtain ⟨pre, b, r, env, hpre, hb, hp, hc⟩ := Driver.runArgs_allow_accept h
  obtain ⟨model, hm⟩ := isModelWithAxioms_exists V _ rfl _ _ (by rw [hc]; rfl)
  refine ⟨b, r, hb, hp, model, hm.anti (fun d hd => Array.mem_toList_iff.2
    (Frontend.mem_preparePrelude (pre := pre) (Array.mem_toList_iff.1 hd))) fun d hd hnd => ?_⟩
  obtain ⟨extra, hex, hperm⟩ := Frontend.preparePrelude_perm pre r.decls
  have hd' := (List.mem_append.mp (hperm.mem_iff.mp hd)).resolve_left hnd
  exact checkDecls_builtin rfl rfl hc hd (builtinPreludeE_names hpre d (hex d hd'))

/-- **No exit 0 of `-- <file>` reads a `jsonWithTheoremFalse` file.** -/
theorem json_no_False (V : Type w) [SetTheory V]
    {file : String} {fs : FS} {b : ByteArray}
    (h : ModelIO.CanGive (Driver.runArgs ["--", file]) fs 0) (hb : fs.file file = some b)
    (hF : jsonWithTheoremFalse [b]) : False := by
  obtain ⟨ds, ha, c, hc, hty⟩ := Driver.runArgs_json_false h hb hF
  exact IsModel.no_False_constant (model_exists V _ rfl rfl _ ds ha)
    (checkDecls_declaresFalse_of_constant rfl ha hc hty) hc hty

end ConLeche
