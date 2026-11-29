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

/-- **A checked stack hole's value never holds the point above `Prop`** (see the module
docstring): the hole's container applied to its key's values at a valuation placing them, then
to any index list of the hole's arity. -/
theorem stackHole_ptFree {env : Env} (m : EnvModelS V env) (hoff : OffBase env m.M)
    {ctx : NestCtx} (hcov : ContCoverS m ctx) {hk : NestHole}
    (hS : ConLeche.StackHoleOk (pureOps .verified) env ctx hk)
    (hkty : ConLeche.familyKeyCheck (pureOps .verified) env ctx.find? hk.base hk.key.cname
      hk.key.lvls hk.key.ds = .ok ())
    (hds : KeyArgsOkS hk.key.ds hk.base) {φ : Name → Nat} {σ : Nat → V}
    (hσ : ∀ x ∈ hk.key.ds, FvarsOk m.M φ σ x) (hw : ctx.sort.eval φ ≠ 0) {vs : List V}
    (hlen : vs.length = hk.nIdx) :
    ¬ (pt : V) ∈ˢ appList (appList (m.M hk.key.cname (hk.key.lvls.map (Level.eval φ)))
      (hk.key.ds.map (eval m.M φ σ ρ₀))) vs := by
  obtain ⟨D, hD, mm, hmm, hmn, hul, hdl, hnI⟩ := stackHole_block hcov hS
  obtain ⟨cty, hnIt⟩ := hS.1
  obtain ⟨⟨cn, us, ds⟩, base, nI⟩ := hk
  simp only at hmn hul hdl hkty hds hσ hnIt hnI hlen ⊢
  subst hmn
  have hfr : ∀ x ∈ ds, Frame base x := fun x hx => ⟨(hds x hx).2.1, (hds x hx).1, (hds x hx).2.2⟩
  have hwd := (frameHole_mem m hoff hcov.find hnIt hkty hfr hσ).2.2
  obtain ⟨-, -, -, -, hSTc, hsort, -, hsem⟩ :=
    keyInstS m hoff hcov.find hD hmm hnIt hkty hul hdl hds
  obtain ⟨-, hfeq⟩ := hsem φ σ fun x hx => ⟨hσ x hx, hwd x hx⟩
  have hf := m.member_mem_tower hD hmm (keyLvS D φ us)
  rw [show (piTele (D.pars mm (keyLvS D φ us)) fun ps =>
      piTele (D.ids mm (keyLvS D φ us) ps) fun _ => (univ (D.w (keyLvS D φ us)) : V)) =
      piTele ((D.pars mm (keyLvS D φ us)).append (D.ids mm (keyLvS D φ us)))
        fun _ => (univ (D.w (keyLvS D φ us)) : V) from
      (piTele_append _ _ fun _ => (univ (D.w (keyLvS D φ us)) : V)).symm] at hf
  have hmap : D.lps.map (keyLvS D φ us) = us.map (Level.eval φ) :=
    map_assign_selfL ((hcov.block D hD).lpsNodup mm hmm) (by simpa using hul)
  rw [hmap] at hf
  have hkl : (ds.map (eval m.M φ σ ρ₀)).length = D.nP := by simpa using hdl
  rw [← appList_append]
  by_cases hfull : FitsS ((D.pars mm (keyLvS D φ us)).append (D.ids mm (keyLvS D φ us)))
      (ds.map (eval m.M φ σ ρ₀) ++ vs)
  · obtain ⟨hfp, hfi⟩ := (ConLeche.SetTheory.Tower.FitsS_append _ _ hkl).mp hfull
    have hpar : FitsS (D.params (keyLvS D φ us)) (keyValsS m.M φ ds σ) :=
      ((m.lfp_ok D hD).1.parsFit mm hmm _ _).mp hfp
    have hwD := keyInst_sort m hSTc hsort (hfeq hpar) hfi
    have heq := m.former_app_eq hD hmm hpar
    rw [hmap] at heq
    rw [appList_append]
    change ¬ (pt : V) ∈ˢ appList (appList (m.M (D.member mm) (us.map (Level.eval φ)))
      (keyValsS m.M φ ds σ)) vs
    rw [heq]
    exact holeVal_carrier_ptFree (m.lfp_ok D hD).1.kN (by rw [hwD]; exact hw) hmm
      (hlen.trans hnI)
  · exact (appList_junk_of_no_fit _ hf (by simp only [List.length_append, hkl]; omega) hfull).not_pt

end ConLeche.Model
