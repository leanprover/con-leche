module

public import ConLeche.Model.IndTier
public import ConLeche.Model.Fold
import ConLeche.Model.PureChecker
public import ConLeche.Driver.Cli
import ConLeche.IsModel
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

`compare_json_isModel` is in `Model/IsModelCompare.lean`.  **Task NOTERM (temporary)**: the
theorems carry the Gen lane's two open premises (`hdef hnodes`, through `Model.indTier`,
`Model/IndTier.lean`).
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
theorem json_isModel (V : Type w) [SetTheory V] (hdef : Model.FamParsDefLawS V)
    (hnodes : Model.GenNodeListOpenS V) {file : String} {fs : FS} {b : ByteArray}
    (h : ModelIO.CanGive (Driver.runArgs ["--", file]) fs 0) (hb : fs.file file = some b) :
    ∃ r, parseChunks [b] = .ok r ∧ ∃ model, IsModel V model (· ∈ constantsOf r.decls.toList) := by
  obtain ⟨_, _, h⟩ := h
  obtain ⟨pre, b', r, env, -, hb', hp, hc⟩ := Driver.runArgs_accept h
  obtain rfl : b = b' := Option.some.inj (hb.symm.trans hb')
  obtain ⟨model, hm⟩ := model_exists V hdef hnodes _ _ _ (by rw [hc]; rfl)
  exact ⟨r, hp, model, hm.anti fun _ => constantsOf_preparePrelude⟩

/-- **No exit 0 of `-- <file>` reads a `jsonWithTheoremFalse` file.** -/
theorem json_no_False (V : Type w) [SetTheory V] (hdef : Model.FamParsDefLawS V)
    (hnodes : Model.GenNodeListOpenS V) {file : String} {fs : FS} {b : ByteArray}
    (h : ModelIO.CanGive (Driver.runArgs ["--", file]) fs 0) (hb : fs.file file = some b)
    (hF : jsonWithTheoremFalse [b]) : False := by
  obtain ⟨ds, ha, c, hc, hty⟩ := Driver.runArgs_json_false h hb hF
  exact IsModel.no_False_constant (model_exists V hdef hnodes _ _ ds ha)
    (checkDecls_declaresFalse_of_constant ha hc hty) hc hty

end ConLeche
