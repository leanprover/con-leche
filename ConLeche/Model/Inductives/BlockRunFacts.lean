module

import ConLeche.Verify.Inductives.BlockShapeInv
public import ConLeche.Model.Cover
public import ConLeche.Semantics.Inductives.DeclBlock
import ConLeche.Model.Inductives.BlockInstallS
import ConLeche.Verify.Cached.PushChain
import ConLeche.Verify.Cached.GenRecC
import ConLeche.Verify.Cached.BlockPushes
import ConLeche.Semantics.Inductives.BlockConsFind

public section

/-!
# What a block's install adds to the environment

Read off the run alone: the constants it adds lie under its records' names, all of them fresh, and
its tables under its members' names. The fold's two environment facts (`NatFacts`, the tables on
old names) cross the install by these.  (The model part, the old `declBlock`, is gone: the model
at the constructors' environment is `blockCtors_model` (`BlockInstallS.lean`), the tables'
`blockTables_towerOk` (`BlockTablesS.lean`); the coordinator assembles `IndTierS.install`.)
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
/-- What a list of constants consed onto an environment leaves unbound was unbound before. -/
theorem find?_none_of_append {env env' : Env} {new : List ConstantInfo}
    (h : env'.consts = new ++ env.consts) {n : Name} (hn : env'.find? n = none) :
    env.find? n = none := by
  show env.consts.find? (·.name == n) = none
  have : env'.consts.find? (·.name == n) = none := hn
  rw [h, List.find?_append] at this
  cases hx : new.find? (·.name == n) with
  | some x => rw [hx] at this; exact nomatch this
  | none => rw [hx] at this; exact this

omit [SetTheory V] in
/-- **A block's install pushes fresh names**: no name of `blockConstants` is bound before the
block (the formers' and the constructors' constant checks, the recursor stage's freshness). -/
theorem blockRun_fresh {env env₂ : Env} {block : List ConstantInfo} {p₀ : BlockShape}
    (hd : ∀ m ∈ p₀.members, m.declared = m.cvT)
    (hrun : ConLeche.Semantics.BlockRun env block p₀ env₂) :
    ∀ n ∈ (ConLeche.blockConstants p₀).map (·.name), env.find? n = none := by
  obtain ⟨ms, hms, -, -, hR⟩ := hrun
  obtain ⟨-, -, -, isRec, env₁, p₁, sortsss, ctx, holes, rd, Ms, kinds,
    nfs, nodes, st, isorts, outR, -, hInd, hCtors, -, -, -, -, -, -, hRec, -, -, -, -, -⟩ := hR
  obtain ⟨ms0, mrest, cvTa0, s0, cvs, -, hq, hcons, -, -, -⟩ :=
    ConLeche.checkBlockInds_shape hInd
  obtain ⟨-, -, hname, -, hctors⟩ := ConLeche.reduceMembers_inv hd hms
  have hext₁ : ∀ n, env₁.find? n = none → env.find? n = none := fun n hn => by
    rw [hcons, ConLeche.consBlockInds_consts'] at hn
    exact find?_none_of_append rfl hn
  have hext₂ : ∀ n, (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁).find? n = none →
      env₁.find? n = none := fun n hn =>
    find?_none_of_append (consBlockCtors_consts p₁.nP p₁.ctorGroups env₁) hn
  have hRec' : ConLeche.genRecCheck (ConLeche.pureOps .verified)
      (mkFEnv (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁)) p₁
      (ConLeche.blockNestedBit p₁ kinds) ctx.params st.ctorNfs.toList
      rd Ms block = .ok outR := hRec
  intro n hn
  rw [ConLeche.Cached.blockConstants_names] at hn
  rcases List.mem_append.mp hn with hn | hn
  · rcases List.mem_append.mp hn with hn | hn
    · -- a former: its constant check, at the block's environment
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hn
      have hmn : m.cvT.name ∈ ms.map (·.cvT.name) := by
        rw [hname]; exact List.mem_map_of_mem hm
      obtain ⟨m', hm', he⟩ := List.mem_map.mp hmn
      rw [hd m hm, ← he]
      exact ConLeche.Semantics.checkBlockInds_fresh hInd m'.cvT (List.mem_map_of_mem hm')
    · -- a constructor: its constant check, at the formers' environment
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hn
      obtain ⟨L, hL, hcL⟩ := List.mem_flatten.mp hc
      have hL₁ : L ∈ p₁.members.map (·.ctors) := by
        rw [hq]
        show L ∈ ms.map (·.ctors)
        rw [hctors]
        exact hL
      exact hext₁ _ (ConLeche.checkBlockCtors_fresh hCtors L hL₁ c hcL)
  · -- a recursor: the recursor stage's, at the constructors' environment
    obtain ⟨rc, hrc, rfl⟩ := List.mem_map.mp hn
    have hrc₁ : rc ∈ p₁.recs := by rw [hq]; exact hrc
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hrc₁
    obtain ⟨hlen, hcv⟩ := ConLeche.Cached.genRecCheck_outCv hRec'
    have hil : i < outR.length := by
      have := (List.getElem?_eq_some_iff.mp hi).1; omega
    have ho : outR[i]? = some outR[i] := List.getElem?_eq_getElem hil
    have hn' : outR[i].1.name = rc.cvR.name := by rw [hcv i rc _ hi ho]
    rw [← hn']
    exact hext₁ _ (hext₂ _ (ConLeche.genRecCheck_out_fresh hRec' _ (List.getElem_mem hil)))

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
