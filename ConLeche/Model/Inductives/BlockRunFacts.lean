module

import ConLeche.Verify.Inductives.BlockShapeInv
public import ConLeche.Model.Cover
public import ConLeche.Semantics.Inductives.DeclBlock
import ConLeche.Verify.Cached.PushChain

public section

/-!
# What a block's install adds to the environment

Read off the run alone: the constants it adds lie under its records' names, all of them fresh, and
its tables under its members' names. The fold's two environment facts (`NatFacts`, the tables on
old names) cross the install by these.  (The model part, the old `declBlock`, is `blockInstall`
(`BlockStep.lean`).)
-/

namespace ConLeche.Model

open ConLeche ConLeche.Semantics ConLeche.SetModel ConLeche.Verify SetTheory

universe w
variable {V : Type w} [SetTheory V]

omit [SetTheory V] in
/-- **The block's constants are under its records' names.** -/
theorem blockConstants_names_mem {nPd : Nat} {block : List ConstantInfo} {p₀ : BlockShape}
    (hdp : ConLeche.readBlock nPd block = .ok p₀) :
    ∀ n ∈ (ConLeche.blockConstants p₀).map (·.name), ∃ b ∈ block, b.name = n := by
  intro n hn
  rw [ConLeche.Cached.blockConstants_names] at hn
  obtain ⟨hM, hC, hR⟩ := ConLeche.readBlock_names hdp
  rcases List.mem_append.mp hn with hn | hn
  · rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp hn
      exact hM ms hms
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hn
      exact hC c hc
  · obtain ⟨rc, hrc, rfl⟩ := List.mem_map.mp hn
    exact hR rc hrc

omit [SetTheory V] in
/-- **`Nat`'s block is stored at once across an unreserved block's install.** -/
theorem natFacts_block {env env₂ : Env} {block : List ConstantInfo} {nPd : Nat}
    {p₀ : BlockShape} (hN : NatFacts env) (hdp : ConLeche.readBlock nPd block = .ok p₀)
    (hres : ∀ c ∈ block, ConLeche.reservedBasisNames.contains c.name = false)
    (hrun : ConLeche.Semantics.BlockRun env block p₀ env₂) : NatFacts env₂ := by
  have henv := ConLeche.Semantics.blockRun_env (ConLeche.readBlock_declared hdp) hrun
  refine hN.append (new := (ConLeche.blockConstants p₀).reverse) (by rw [henv]; rfl) fun c hc => ?_
  obtain ⟨b, hb, hn⟩ :=
    blockConstants_names_mem hdp c.name (List.mem_map_of_mem (List.mem_reverse.mp hc))
  exact nat_names_of_unreserved (hn ▸ hres b hb)

end ConLeche.Model
