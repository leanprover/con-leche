module

public import ConLeche.Model.RulesS.Kit
import ConLeche.Model.RulesS.OpenKit
import ConLeche.Verify.ProjGuard
import ConLeche.Verify.PropWhen

public section

/-!
# The projection guard's rows over `eval` (task NOTERM, wave B)

`Model/Rules/GuardSound.lean` on values: a `.proj` use on a `Prop`-declared structure checked
each guard row — a domain of the constructor's telescope, opened at its own variables — to be
a proposition (`GuardRows`).  At every fit of the telescope's prefix the domain's value lies in
`univ 0` (`RowsAtS`): the row's opening places the fit's values at the variables
(`openPisAtFvars_sem`), where the row's io claim is a membership in its type's sort.
-/

namespace ConLeche.Model.RulesS
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal ProjEntry ρ₀ σ₀ openPisAtFvars)
open ConLeche.SetTheory.Tower (TeleS FitsS)
open ConLeche.Rules

universe w

variable {V : Type w} [SetTheory V] {env : Env} {M : Name → List Nat → V} {φ : Name → Nat}

/-- The rows' relation's motive, its empty list. -/
theorem GuardRows.nil_sound {guardSort : Level} : GuardRowsSem (env := env) M φ guardSort [] :=
  fun _ h => nomatch h

/-- The rows' relation's motive, one more row. -/
theorem GuardRows.row_sound {guardSort : Level} {d : Nat} {dom t : Expr} {u : Level}
    {rest : List (Nat × Expr)}
    (hi : InferSemIO M φ d dom t) (hr : RedSem M φ d t (.sort u)) (hrr : Red env d t (.sort u))
    (hz : Level.zeroWhereZero guardSort u = true)
    (hrest : GuardRowsSem (env := env) M φ guardSort rest) :
    GuardRowsSem (env := env) M φ guardSort ((d, dom) :: rest) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ⟨t, u, hi, hr, hrr, hz⟩
  · exact hrest p hp

/-- **The rows of the typing law's premise, from the use's derivations.** -/
theorem rowsAt_of_rows (m : EnvModelS V env) {entry : ProjEntry} {us : List Level}
    {rows : List (Nat × Expr)} {cvC : ConstantVal} {nP nF : Nat} {cT : Name} {guardSort : Level}
    (hfC : env.find? entry.ctor = some (.ctorInfo cvC nP nF cT))
    (hus : us.length = cvC.levelParams.length)
    (hrows : ConLeche.projGuardRows env.find? entry us = some rows)
    (hg : GuardRowsSem (env := env) m.M φ guardSort rows) (hzero : guardSort.eval φ = 0) :
    RowsAtS m.M φ entry us cvC 0 := by
  intro hstrip j hj hrow zs hfit
  obtain ⟨hcl, hbd⟩ := storedType_closed m.wf hfC us
  simp only [ConstantInfo.toConstantVal] at hcl hbd
  unfold ConLeche.projGuardRows at hrows
  rw [hfC] at hrows
  simp only [ConstantInfo.toConstantVal] at hrows
  split at hrows
  case h_2 => exact nomatch hrows
  rename_i fvsP r hp
  obtain ⟨fvs, o, hop, hcomplete⟩ := ConLeche.projGuardRows_complete hbd hp hrows
  obtain ⟨x, hx, hmem⟩ := hcomplete j hj hrow
  obtain ⟨t, u, hsem, hred, hrr, hz⟩ := hg _ hmem
  have hk : entry.numParams + j < entry.numParams + entry.idx + 1 := by omega
  obtain ⟨fvsk, D, B, hopk, hxk⟩ := openPisAtFvars_dom _ hop _ hk
  rw [hx, Nat.zero_add] at hxk
  obtain rfl := Option.some.inj hxk
  have hzl : zs.length = entry.numParams + j := hfit.length_eq
  obtain ⟨hfC0, -, hσC⟩ := frame_closed (d := 0) (M := m.M) (φ := φ) (σ := σ₀) hcl hbd
  have hwC := (m.const_at hfC hus φ σ₀ ρ₀).1
  simp only [ConstantInfo.toConstantVal] at hwC
  have hs1 : ((cvC.type.instantiateLevelParams cvC.levelParams us).stripPis
      (entry.numParams + j + 1)).isSome = true := stripPis_mono hstrip (by omega)
  obtain ⟨hfr, hσr, -, -, -, hdom⟩ := openPisAtFvars_sem (entry.numParams + j) zs σ₀ hopk hfC0
    (stripPis_mono hstrip (by omega)) hzl hσC hwC.1 hfit
  obtain ⟨hevD, hwdD⟩ := hdom hs1 D B rfl
  obtain ⟨hfD, -, -, -, hsD, -⟩ := Frame.binder (Or.inr rfl) hfr
  rw [Nat.zero_add] at hfD
  have hσD := hσr.of_subset hsD
  have hTyD := WD_piDom_of_fit (entry.numParams + j) hs1 hwC.1 hfit
  have hwD : WellDenoted m.M φ (setFList σ₀ 0 zs) ρ₀ D := (hwdD ρ₀).mpr hTyD.1
  have hneD : eval m.M φ (setFList σ₀ 0 zs) ρ₀ D ≠ pt := by rw [hevD]; exact hTyD.2.ne_pt
  obtain ⟨hft, hsub, hrowI⟩ := hsem hfD
  obtain ⟨⟨hgt, hIt⟩, hm⟩ :=
    IORel.mem_of_red (hrowI _ hσD hwD).1 hneD hrr (fun _ _ h => nomatch h)
  obtain ⟨-, -, hr⟩ := hred hft
  obtain ⟨-, heq⟩ := hr _ (hσD.of_subset hsub) hgt hIt.ne_pt
  rw [heq, eval_sort, ConLeche.Level.zeroWhereZero_sound hz φ hzero] at hm
  simp only [Expr.fvarTypeD] at hm
  rw [hevD] at hm
  exact hm

end ConLeche.Model.RulesS
