module

public import ConLeche.Model.Inductives.NodeMonoRun
public import ConLeche.Verify.Inductives.PosKeyLeaves
import ConLeche.Model.Inductives.ContHoleTyS
import ConLeche.Model.Inductives.ContKeyS
import ConLeche.Model.Inductives.ContLeafS
import ConLeche.Model.Env.LfpFormerS
import ConLeche.Model.Env.CanonCrestS
import ConLeche.Model.Inductives.TargetClass

public section

/-!
# A frame hole's value never holds the point (task NOTERM, Gen bulk X4)

The frame-hole half of `nodeMonoTyS_of_walk`'s `hptT`: a frame hole of a checked stack
(`StackHoleOk`: its instance type at its own index count, its container in the recorded block of
the pushing frame's head) stands for its container applied to its key; applied further to an
index list of the hole's arity, the value never holds the point above `Prop`.  No fit of the key
to the container's recorded parameters is assumed: the container inhabits its block's telescope
(`EnvModelS.member_mem_tower`), so along a FULL fit (parameters and indices) the value is the
hole value at the carrier (`EnvModelS.former_app_eq`), a carrier at the walk's level (N3,
`keyInst_sort`) whose items are pairs (`holeVal_carrier_ptFree`); off a full fit the application
leaves the function space and is junk (`appList_junk_of_no_fit`: the empty set or the point),
which holds no point.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory ConLeche.SetTheory
open ConLeche.SetTheory.Tower (FitsS TeleS)
open ConLeche (Env Expr Name Level NestCtx NestHole NestKey CheckM pureOps ρ₀)

universe w

variable {V : Type w} [SetTheory V]

/-! ## Junk off a fit -/

/-- **Junk**: the empty set or the point (what an application off its domain gives). -/
@[expose] def JunkS (x : V) : Prop := x = empty ∨ x = pt

theorem JunkS.app {x : V} (h : JunkS x) (a : V) : JunkS (SetTheory.app x a) := by
  rcases h with rfl | rfl
  · exact Or.inl (app_empty a)
  · exact Or.inr (app_pt a)

theorem JunkS.appList {x : V} (h : JunkS x) : ∀ as : List V, JunkS (appList x as)
  | [] => h
  | a :: as => by rw [appList_cons]; exact (h.app a).appList as

/-- Junk holds no point. -/
theorem JunkS.not_pt {x : V} (h : JunkS x) : ¬ (pt : V) ∈ˢ x := by
  rcases h with rfl | rfl
  · exact not_mem_empty _
  · exact not_mem_self _

/-- **A function applied off its domain is junk**: the point (truth-value regime) or a graph,
which off its domain applies to the empty set. -/
theorem app_junk_of_not_mem {A f a : V} {B : V → V} (hf : f ∈ˢ piV A B) (ha : ¬ a ∈ˢ A) :
    JunkS (SetTheory.app f a) := by
  by_cases hp : f = pt
  · subst hp; exact Or.inr (app_pt a)
  · have hs := (mem_piSet.mp (mem_piSet_of_mem_piV hf hp)).1
    refine Or.inl (app_eq_empty_of_not_mem hp fun y hy => ?_)
    obtain ⟨x, hx, y', -, he⟩ := mem_sigmaPairs.mp (hs _ hy)
    obtain ⟨rfl, -⟩ := kpair_inj he
    exact ha hx

/-- **An application off a fit of its function space's telescope is junk.** -/
theorem appList_junk_of_no_fit : ∀ {n : Nat} (T : TeleS V n) {B : List V → V} {f : V}
    {as : List V}, f ∈ˢ piTele T B → as.length = n → ¬ FitsS T as → JunkS (appList f as)
  | _, .nil, _, _, [], _, _, h => absurd trivial h
  | _, .nil, _, _, _ :: _, _, hl, _ => by simp at hl
  | _, .cons _ _, _, _, [], _, hl, _ => by simp at hl
  | _, .cons A T, B, f, a :: as, hf, hl, hn => by
    rw [piTele_cons] at hf
    rw [appList_cons]
    by_cases ha : a ∈ˢ A
    · exact appList_junk_of_no_fit (T a) (app_mem_piV hf ha) (by simpa using hl)
        fun h => hn (FitsS_cons.mpr ⟨ha, h⟩)
    · exact (app_junk_of_not_mem hf ha).appList as

/-! ## A stack hole's value -/

/-- **A checked stack hole's container is a recorded member** at a ContCoverS model: the pushing
frame's head is covered, the hole's container is in the head's block, the key's parameter
count is the block's and the hole's index count the member's. -/
theorem stackHole_block {env : Env} {m : EnvModelS V env} {ctx : NestCtx}
    (hcov : ContCoverS m ctx) {hk : NestHole}
    (hS : ConLeche.StackHoleOk (pureOps .verified) env ctx hk) :
    ∃ D ∈ m.lfpBlocks, ∃ mm, mm < D.k ∧ D.member mm = hk.key.cname ∧
      hk.key.lvls.length = D.lps.length ∧ hk.key.ds.length = D.nP ∧ hk.nIdx = D.nIdx mm := by
  obtain ⟨⟨cty, hnI⟩, h, L, hnm, hq, hC, hin⟩ := hS
  obtain ⟨cvh, capsh, hfh⟩ := nestContainer_findS hC
  have hfh' := hfh
  rw [hcov.find] at hfh'
  obtain ⟨D, hD, mm₀, hmm₀, hn₀⟩ := hcov.cover h cvh capsh hfh' hnm hq
  have hblk := hcov.block D hD
  have hdl : hk.key.ds.length = D.nP := hblk.nP mm₀ hmm₀ _ _ (by rw [hn₀]; exact hC)
  -- the hole's container is a member of the head's block
  obtain ⟨mm, hmm, hmn⟩ : ∃ mm, mm < D.k ∧ D.member mm = hk.key.cname := by
    rcases hin with he | hin
    · exact ⟨mm₀, hmm₀, hn₀.trans he.symm⟩
    · have hall := hblk.all mm₀ hmm₀ cvh capsh (by rw [hn₀]; exact hfh')
      have hb : ConLeche.nestBlockOf ctx h = capsh.all := by
        unfold ConLeche.nestBlockOf; rw [hfh]
      rw [hb, hall] at hin
      obtain ⟨i, hi, he⟩ := List.getElem_of_mem (List.elem_iff.mp hin)
      have hlen : D.names.length = D.k := (m.lfp_ok D hD).2.2.2.1.1
      refine ⟨i, by rw [← hlen]; exact hi, ?_⟩
      unfold LfpDatumS.member
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, he]
  have hkey : hk.key = ⟨D.member mm, hk.key.lvls, hk.key.ds⟩ := by rw [hmn]
  rw [hkey] at hnI
  have hnIdx := hblk.nIdx mm hmm hk.base hk.key.lvls hk.key.ds hk.nIdx cty hdl hnI
  obtain ⟨cvC, capsC, tyC, hfC, -, hF⟩ := ConLeche.nestInstType_inv hnI
  obtain ⟨-, -, hRd, -, -⟩ := m.lfp_ok D hD
  obtain ⟨cv', caps', hf', hlps, -⟩ := hRd mm hmm
  rw [hcov.find, hf'] at hfC
  obtain ⟨rfl, rfl⟩ : cv' = cvC ∧ caps' = capsC := by simpa using hfC
  exact ⟨D, hD, mm, hmm, hmn, by rw [← hlps]; exact hF.lvls, hdl, hnIdx⟩

end ConLeche.Model
