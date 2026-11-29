module

public import ConLeche.Model.Inductives.GenOutLive
import ConLeche.Model.IndTier
public import ConLeche.Model.Modular.Main
public import ConLeche.Model.IsModelBridge
import ConLeche.Verify.Cached.PureRun
import ConLeche.Verify.Driver.Reach
import ConLeche.Verify.Driver.Copies
import ConLeche.Verify.IsModelRecords

public section

/-!
# The modular theorem over `IsModel` (task #618)

A development every module of which passes the local checks has, for every module, a model of
its own records (`IsModel`, over the input: `constantsOf (dev j).decls`), and every name a module
reads from another module is interpreted as that module interprets it.

The models are the compatible family's (`modularModels`), each valued as the base off its own
environment's stored names (`MMod.envModel`): a module's own records are stored in its own
environment as they say (`PureRun.blockRead`, `PureRun.reads`: the pure fold's accepting run from
the context), so the bridge (`isModel_of_envModelS`) applies; a context name is stored by the
module it is read from (`agree_alike`), and the family gives it one value.  **Task NOTERM
(temporary)**: `hdef hnodes`, the Gen lane's two open premises (`Model.indTier`,
`Model/IndTier.lean`).
-/

namespace ConLeche.Model.Modular

open ConLeche ConLeche.Modular ConLeche.Cached SetTheory

universe w

/-- **A module's own records are stored in its own environment**, as they say. -/
theorem own_recordsStored {pins : List NatOpPinSet}
    {dev : Nat → Module} {j : Nat} (h : ImportOk pins dev j) :
    RecordsStored (· ∈ constantsOf (dev j).decls) (dev j).own := by
  obtain ⟨E, hq⟩ := h.accepted
  have hnd := (ImportOk.chain h).1
  have hb := hq.blockRead
  have hr := hq.reads
  have henv : E = (dev j).own := by rw [hq.env]; rfl
  intro c hc
  obtain ⟨d, hd, hc⟩ := mem_constantsOf.1 hc
  obtain ⟨ci, hci, hst⟩ := records_stored (hb d hd) c hc
  have hmem : ci ∈ (dev j).own.consts :=
    (Driver.mem_streamEnv_consts (dev j).decls _).2 (.inl ⟨d, hd, hci⟩)
  have hn : c.name = ci.name := by
    show c.toConstantVal.name = ci.toConstantVal.name
    rw [hst.1]
  refine ⟨ci, hn ▸ Driver.find?_of_nodup hnd hmem, hst, fun _ _ _ _ _ _ => ?_⟩
  have := hr d hd ci hci
  rwa [henv] at this

/-- **A model of the instance, valued as the base off the stored names, is an environment
model**: its own environment model, carried to its values (`EnvModelS.agree`) and re-valued off
the stored names (`EnvModelS.normalize`). -/
theorem MMod.envModel {V : Type w} [SetTheory V] {E : XEnv} (m : MMod V E) :
    ∃ mp : EnvModelS V E.1, mp.M = Model.normM E.1 m.1 ∧ Model.OffBase E.1 mp.M := by
  obtain ⟨-, mp, -, -, hag⟩ := m.2
  have hM : Sem.AgreeOn E.1 mp.M m.1 := hag
  let m' := mp.agree hM (mp.laws.agree mp.wf hM) fun D hD =>
    LfpOkS.transport mp.wf hM (fun _ _ hf _ => hf) (mp.lfp_ok D hD)
  exact ⟨m'.normalize, rfl, m'.normalize_offBase⟩

/-- **The modular theorem, over the input** (see the module docstring). -/
theorem modular_isModel (V : Type w) [SetTheory V] (hdef : FamParsDefLawS V)
    (hnodes : GenNodeListOpenS V)
    (pins : List NatOpPinSet) (dev : Nat → Module) (i : Nat)
    (hok : ∀ j ≤ i, LocalOk pins dev j) :
    ∃ model : Nat → Name → List Nat → V,
      (∀ j ≤ i, IsModel V (model j) (· ∈ constantsOf (dev j).decls)) ∧
      ∀ j ≤ i, ∀ n, ((dev j).context.find? n).isSome = true →
        (dev j).src n ≤ i ∧ model j n = model ((dev j).src n) n := by
  classical
  obtain ⟨mm, hc⟩ := modularModels (V := V) (pins := pins) (ConLeche.Model.indTier hdef hnodes) hok
  let model : Nat → Name → List Nat → V := fun j =>
    if hj : j ≤ i then Model.normM (dev j).own (mm j (by omega)).1 else fun _ _ => empty
  have hmodel : ∀ j (hj : j ≤ i), model j = Model.normM (dev j).own (mm j (by omega)).1 := by
    intro j hj; simp only [model, hj, ↓reduceDIte]
  refine ⟨model, fun j hj => ?_, fun j hj n hn => ?_⟩
  · obtain ⟨mp, hmp, hoff⟩ := (mm j (by omega)).envModel
    rw [hmodel j hj, ← hmp]
    exact isModel_of_envModelS mp hoff (own_recordsStored (hok j hj).importOk)
  · obtain ⟨hs, he, -⟩ := hc j (by omega) n ⟨hn, trivial⟩
    have hs' : (dev j).src n < i + 1 := hs
    have hsi : (dev j).src n ≤ i := by omega
    refine ⟨hsi, ?_⟩
    rw [hmodel j hj, hmodel _ hsi]
    obtain ⟨ciC, hC⟩ := Option.isSome_iff_exists.mp hn
    obtain ⟨ciB, hB, -, -⟩ := agree_alike hok (Agree.same rfl) hj hsi hC
    have hJ : (dev j).own.find? n = some ciC :=
      own_find?_of_context (ImportOk.chain (hok j hj).importOk).1 hC
    simp only [Model.normM, hJ, hB, Option.isSome_some, ↓reduceIte]
    exact he

end ConLeche.Model.Modular
