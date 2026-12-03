module

public import ConLeche.Unique.View
import ConLeche.Model.Inductives.BlockRunFacts
import ConLeche.Verify.Inductives.BlockShapeInv

public section

/-!
# An accepted block's run with its positivity stage (task #643)

`RunView` keeps the stages the recursor reads; the walked telescopes (`ClassCtor.tyN`) are the
positivity stage's normal forms, read against the declared ones by the walk's soundness
(`OutTele`).  `PosView v` adds that stage at `v`'s pieces: the root walk's run (`PositivityRun`,
field kinds `v.kinds`, normal forms `nfs`, state `pos`), the outside classes' seeds walked from
`pos` to `v.st`, and the members' index sorts.  `blockRun_viewP` is `blockRun_view` with it.
-/

namespace ConLeche.Unique
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.Model
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal BlockShape MemberShape TargetMajor
  pureOps mkFEnv)

/-- **The positivity stage of a `RunView`** (see the module docstring). -/
structure PosView {env : Env} {block : List ConstantInfo} {p₀ : BlockShape} {env₂ : Env}
    (v : RunView env block p₀ env₂) where
  nfs : List (List Expr)
  pos : ConLeche.NestState
  isorts : List (List Level)
  hPos : ConLeche.PositivityRun (pureOps .verified) v.env₁ v.env₁.find? v.p₁ v.kinds nfs pos
  hst : ConLeche.nestSeeds (pureOps .verified) v.env₁ v.ctx
    (ConLeche.classSeeds v.ctx v.holes v.Ms) pos = .ok v.st
  hsorts : ConLeche.BlockIdxSortsRun .verified v.env₁ v.p₁ v.p₁.members isorts

/-- **`blockRun_view` with the positivity stage** (`PosView`). -/
theorem blockRun_viewP {env env₂ : Env} {block : List ConstantInfo} {nPd : Nat}
    {p₀ : BlockShape} (hdp : ConLeche.readBlock nPd block = .ok p₀)
    (hres : ∀ c ∈ block, ConLeche.reservedBasisNames.contains c.name = false)
    (hrun : ConLeche.Semantics.BlockRun env block p₀ env₂) :
    Nonempty ((v : RunView env block p₀ env₂) × PosView v) := by
  obtain ⟨ms, hms, hAt, -, hR⟩ := hrun
  obtain ⟨-, -, -, hmembersOk, hClps₀, -, -, -⟩ := ConLeche.readBlock_inv hdp
  have hd := ConLeche.readBlock_declared hdp
  obtain ⟨hM, hCn, hRc⟩ := ConLeche.readBlock_names hdp
  obtain ⟨-, hdc, hnm, -, hct⟩ := ConLeche.reduceMembers_inv hd hms
  have hlps' : ∀ m ∈ ms, m.cvT.levelParams = p₀.lps := by
    intro m hm
    have hm' : m.declared ∈ p₀.members.map (·.declared) := by
      rw [← hdc]; exact List.mem_map_of_mem hm
    obtain ⟨m₀, hm₀, he⟩ := List.mem_map.mp hm'
    rw [(hAt m hm).lps, ← he, hd m₀ hm₀]
    exact hmembersOk m₀ hm₀
  have hlpsEq : ({ p₀ with members := ms } : BlockShape).lps = p₀.lps := by
    show (ms.head?.map (·.cvT.levelParams)).getD [] = _
    cases hh : ms with
    | nil =>
      have hl : p₀.members = [] := by
        have := congrArg List.length hdc
        rw [hh] at this
        simpa using this.symm
      show _ = (p₀.members.head?.map (·.cvT.levelParams)).getD []
      rw [hl]
    | cons m rest =>
      show m.cvT.levelParams = _
      exact hlps' m (by rw [hh]; exact List.mem_cons_self)
  have hallC₀ : ({ p₀ with members := ms } : BlockShape).allCtors = p₀.allCtors := by
    show (ms.map (·.ctors)).flatten = (p₀.members.map (·.ctors)).flatten
    rw [hct]
  generalize hp : ({ p₀ with members := ms } : BlockShape) = p at hR hlpsEq hallC₀
  have hpm : p.members = ms := by rw [← hp]
  have hpnP : p.nP = p₀.nP := by rw [← hp]
  rw [← hpm] at hAt hlps' hdc
  rw [← hpnP] at hAt
  have hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps :=
    fun m hm => (hlps' m hm).trans hlpsEq.symm
  have hClps : ∀ c ∈ p.allCtors, c.1.levelParams = p.lps := fun c hc => by
    rw [hlpsEq]; exact hClps₀ c (hallC₀ ▸ hc)
  have hresC : ∀ c ∈ p.allCtors, ConLeche.reservedBasisNames.contains c.1.name = false :=
    fun c hc => by obtain ⟨b, hb, hn⟩ := hCn c (hallC₀ ▸ hc); exact hn ▸ hres b hb
  have hresM : ∀ m ∈ p.members, ConLeche.reservedBasisNames.contains m.cvT.name = false := by
    intro m hm
    have hmn : m.cvT.name ∈ p₀.members.map (·.cvT.name) := by
      rw [← hnm, ← hpm]; exact List.mem_map_of_mem hm
    obtain ⟨m₀, hm₀, he⟩ := List.mem_map.mp hmn
    obtain ⟨b, hb, hn⟩ := hM m₀ hm₀
    rw [← he, ← hd m₀ hm₀, ← hn]
    exact hres b hb
  have hrecs : p.recs = p₀.recs := by rw [← hp]
  have hresR : ∀ rc ∈ p.recs, ConLeche.reservedBasisNames.contains rc.cvR.name = false :=
    fun rc hrc => by obtain ⟨b, hb, hn⟩ := hRc rc (hrecs ▸ hrc); exact hn ▸ hres b hb
  obtain ⟨hndC, hnd, -, isRec, env₁, p₁, sortsss, ctx, holes, rd, Ms, kinds, nfs, pos, st,
    isorts, out, Q, hInd, hCtors, hctx, hcls, hPos, hst, -, hsorts, hRec, -, hS, hQ, -,
    hfin⟩ := hR
  have hrecs₁ : p₁.recs = p.recs := by
    obtain ⟨_, _, _, _, _, -, hq, -⟩ := ConLeche.checkBlockInds_shape hInd
    rw [hq]; rfl
  exact ⟨⟨p, isRec, env₁, p₁, sortsss, ctx, holes, rd, Ms, kinds, st, out, Q, hpnP, hdc,
    hallC₀, hrecs, hAt, hlps, hClps, hresM, hresC, hrecs₁ ▸ hresR, hnd, hndC, hInd, hCtors,
    hctx, hcls, hrecs₁, hRec, hS, hfin⟩, nfs, pos, isorts, hPos, hst, hsorts⟩

end ConLeche.Unique
