module

public import ConLeche.Model.Inductives.BlockStep
import ConLeche.Model.Inductives.BlockRunFacts
import ConLeche.Verify.Inductives.BlockShapeInv
import ConLeche.Verify.Cached.GenRecC

public section

/-!
# An accepted block's run, taken apart (task #643)

`blockRun_view` destructures `Semantics.BlockRun` into the stages the uniqueness proof reads
(`RunView`): the formers' and constructors' checks, the class read, the generated recursors and
the stream's comparison, with the facts `blockInstall` derives from the recogniser on the way
(level parameters, names distinct and unreserved).  The members at their telescopes are `p`,
the formers' stage returns `p₁` (the same members, parameters and level parameters).
-/

namespace ConLeche.Unique
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.Model
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal BlockShape MemberShape TargetMajor
  pureOps mkFEnv)

/-- **An accepted block's run, taken apart** (see the module docstring). -/
structure RunView (env : Env) (block : List ConstantInfo) (p₀ : BlockShape) (env₂ : Env) where
  p : BlockShape
  isRec : Bool
  env₁ : Env
  p₁ : BlockShape
  sortsss : List (List (List Level))
  ctx : ConLeche.NestCtx
  holes : List Expr
  rd : ConLeche.ClassRead
  Ms : List TargetMajor
  kinds : List (List (List ConLeche.NestFieldKind))
  st : ConLeche.NestState
  out : List (ConstantVal × TargetMajor × List Expr)
  Q : List ConLeche.ProjTable
  hpnP : p.nP = p₀.nP
  hpdecl : p.members.map (·.declared) = p₀.members.map (·.declared)
  hpall : p.allCtors = p₀.allCtors
  hprecs : p.recs = p₀.recs
  hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms
  hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps
  hClps : ∀ c ∈ p.allCtors, c.1.levelParams = p.lps
  hresM : ∀ ms ∈ p.members, ConLeche.reservedBasisNames.contains ms.cvT.name = false
  hresC : ∀ c ∈ p.allCtors, ConLeche.reservedBasisNames.contains c.1.name = false
  hresR : ∀ rc ∈ p₁.recs, ConLeche.reservedBasisNames.contains rc.cvR.name = false
  hnd : p.memberNames.Nodup
  hndC : (p.allCtors.map (·.1.name)).Nodup
  hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁)
  hCtors : ConLeche.BlockCtorsRun .verified env₁ env₁ p₁ p₁.members sortsss
  hctx : ConLeche.blockNestCtx (m := ConLeche.CheckM) p₁ env₁.find? = .ok (ctx, holes)
  hcls : ConLeche.checkBlockClasses (pureOps .verified) (mkFEnv env₁) p₁ ctx.params = .ok (rd, Ms)
  hrecs₁ : p₁.recs = p.recs
  hRec : ConLeche.genRecCheck (pureOps .verified)
    (mkFEnv (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁)) p₁
    (ConLeche.blockNestedBit p₁ kinds) ctx.params st.ctorNfs.toList rd Ms block = .ok out
  hS : ConLeche.streamRecsCheck (m := ConLeche.CheckM) (pureOps .verified)
    (mkFEnv (ConLeche.consBlockRecsBare p₁ 0 (out.map fun t => (t.1, t.2.1.nIdx))
      (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁))) p₁.recs out = .ok ()
  hfin : env₂ = (ConLeche.consBlockRecsT p₁ 0 (ConLeche.streamRecs p₁.recs out)
    (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁)).pushDelta [] Q

/-- **`blockInstall`'s prologue**: an accepted block's run as a `RunView`. -/
theorem blockRun_view {env env₂ : Env} {block : List ConstantInfo} {nPd : Nat}
    {p₀ : BlockShape} (hdp : ConLeche.readBlock nPd block = .ok p₀)
    (hres : ∀ c ∈ block, ConLeche.reservedBasisNames.contains c.name = false)
    (hrun : ConLeche.Semantics.BlockRun env block p₀ env₂) :
    Nonempty (RunView env block p₀ env₂) := by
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
    hctx, hcls, hrecs₁, hRec, hS, hfin⟩⟩

end ConLeche.Unique
