module

import ConLeche.Model.Inductives.GenSplitRun
public import ConLeche.Model.Inductives.GenRunRows
import ConLeche.Model.Inductives.GenRecRules

public section

/-!
# The generated calls fit their callees, on values (task NOTERM, wave B, L5 Gen bulk)

The `ih` call row of a generated rule (`GenRuleCall`, `GenRecRules.lean`) from the split's
premises (`GenSplitHyps`):

* `genFam_back` — the converse of the split at the family itself: a fitting prefix, a live class,
  indices fitting its index telescope and a major in its former fit the family's telescope
  (`genBackLS_of`'s core, at the constructors' model);
* `genFam_callBack` — at a decoding of a fitting prefix every `ih` call's spine fits its
  callee's telescope (the call typing `callTy` puts the applied field in the callee's major
  domain, which is graded, so the callee is live — `genFam_hcall`'s chain — and `genFam_back`).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal RecRule ClassGen ClassRead ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]

variable {env : Env} {m : EnvModel V env} {g : ClassGen} {rd : ClassRead} {K : Nat}
  {tys : Nat → Expr} {ψ : Name → Nat} {C : TgtCls V} {hC : C.Ok m.M K}
  {hCdef : C.Def g.pre.length K}

/-- **The converse of the split at the family**: a fitting prefix, class `c` live, indices
fitting its index telescope and a major in its former fit the family's telescope. -/
theorem genFam_back (H : GenSplitHyps m g rd K tys ψ C (genFamOf m.M g rd K tys ψ C hC hCdef))
    {c : Nat} (hc : c < K) {xs is : List V} {x : V}
    (hxs : FitsS (openTele m.M ψ ρ₀ σ₀ 0 g.pre) xs) (hlive : C.Live xs c)
    (hids : FitsS (C.ids xs c) is)
    (hx : x ∈ˢ appList (m.M ((C.D c).member (C.m c)) ((C.D c).lps.map (C.ψ c)))
      (C.ps c xs ++ is)) :
    FitsS ((genFamOf m.M g rd K tys ψ C hC hCdef).T c) (xs ++ is ++ [x]) := by
  have hg := H.hg
  have hR := H.read c hc
  have hxl' : xs.length = g.pre.length := FitsS.length_eq (T := openTele m.M ψ ρ₀ σ₀ 0 g.pre) hxs
  show FitsS (evalTele m.M ψ σ₀ (genNT g rd c + 1) ρ₀ (tys c)) _
  obtain ⟨ifs, maj, hmaj, hlen, -, hheq, -⟩ :=
    evalTele_classGenRecTy (M := m.M) (φ := ψ) hg (H.htys c hc) (H.motPos c hc) σ₀ ρ₀
  have hisl : is.length = (g.cls.getD (genClsOf rd c) default).nIdx := by
    rw [hids.length_eq]; exact hR.hidx.symm
  rw [genNT]
  have hL : g.pre.length + genNIdx g rd c + 1 =
      (g.pre ++ List.map g.binder ifs ++ [maj]).length := by
    simp only [List.length_append, List.length_map, List.length_singleton, hlen]; rfl
  refine (FitsS_of_heq hL hheq _).mpr ?_
  rw [List.append_assoc, List.append_assoc]
  refine (FitsS_openTele_append ρ₀ g.pre (ifs.map g.binder ++ [maj]) σ₀ 0 hxl').mpr ⟨hxs, ?_⟩
  have hnP : g.nP ≤ g.pre.length := by
    rw [(ConLeche.ClassGen.prefixBinders_scoped hg hg.pre).1]; omega
  obtain ⟨ty, hty', -, hlenI, hheqI, hmajV⟩ :=
    eval_classMajor (M := m.M) (φ := ψ) hg (H.cls_lt c hc) hnP hmaj (setFs σ₀ 0 xs) ρ₀
  refine (FitsS_openTele_append ρ₀ (ifs.map g.binder) [maj] (setFs σ₀ 0 xs) (0 + g.pre.length)
    (by rw [List.length_map, hlenI, hisl])).mpr ⟨?_, ?_⟩
  · rw [Nat.zero_add]
    refine (FitsS_of_heq (by rw [List.length_map, hlenI]) hheqI _).mpr ?_
    exact hR.ids xs hxl' hlive ty hty' is hids
  · refine ⟨?_, trivial⟩
    rw [Nat.zero_add, hmajV is hisl, show g.cls.getD (genClsOf rd c) default = genCi g rd c from rfl,
      hR.former_eq, ← hR.ps_eq xs hxl']
    exact hx

/-- **Every `ih` call of a decoding fits its callee's telescope** (the `hih` row): the call
typing (`callTy`) at a fitting prefix puts the applied field in the callee's graded major
domain, so the callee is live, its indices fit and the field lies in its former
(`genFam_hcall`'s chain); `genFam_back` closes. -/
theorem genFam_callBack (H : GenSplitHyps m g rd K tys ψ C (genFamOf m.M g rd K tys ψ C hC hCdef))
    {xs : List V} (hxs : FitsS (openTele m.M ψ ρ₀ σ₀ 0 g.pre) xs) {c j : Nat} (hc : c < K)
    (hj : j < C.nCt c) {i : V} {fs : List V} (hi : i ∈ˢ C.Is xs c) (hf : C.fit xs c i j fs) :
    ∀ q ∈ (genFamOf m.M g rd K tys ψ C hC hCdef).ihd xs c j fs, q.t < K ∧
      ∀ bs, FitsS q.tele bs →
        FitsS ((genFamOf m.M g rd K tys ψ C hC hCdef).T q.t) (xs ++ q.is bs ++ [q.x bs]) := by
  intro q hq
  obtain ⟨ht, hcall⟩ := H.callTy xs hxs c hc j hj i fs hi hf q hq
  refine ⟨ht, fun bs hbs => ?_⟩
  obtain ⟨hisl, hsp, hne⟩ := hcall bs hbs
  have hxl : xs.length = g.pre.length := FitsS.length_eq (T := openTele m.M ψ ρ₀ σ₀ 0 g.pre) hxs
  obtain ⟨ty, hty⟩ := genTyD (rd := rd) H.hg (H.htys q.t ht)
  obtain ⟨T, hT, hpre⟩ := H.motTy q.t ht
  have hm := genMot_mem H.hg (H.cls_lt q.t ht) hT hpre hxs hty
  obtain ⟨hfit, hmaj⟩ := fitsS_of_mem_piTele_piV hm hsp hne hisl
  obtain ⟨hty', hsp'⟩ := genMajor_graded H.hg (H.htys q.t ht) (H.cls_lt q.t ht)
    (H.motPos q.t ht) (H.wd q.t ht) hxs hty hfit
  obtain ⟨hl, hids, heq⟩ := genCls_live (H.read q.t ht) hxl (H.guard q.t xs) hfit.length_eq
    hty' hsp'
  simp only [genCi] at heq
  rw [heq] at hmaj
  exact genFam_back H ht hxs hl hids hmaj

/-- **A fitting recursor spine's prefix fits the shared prefix.** -/
theorem genFam_prefixFit (H : GenSplitHyps m g rd K tys ψ C (genFamOf m.M g rd K tys ψ C hC hCdef))
    {c : Nat} (hc : c < K) {xs rest : List V} (hxl : xs.length = g.pre.length)
    (hfit : FitsS ((genFamOf m.M g rd K tys ψ C hC hCdef).T c) (xs ++ rest)) :
    FitsS (openTele m.M ψ ρ₀ σ₀ 0 g.pre) xs := by
  change FitsS (evalTele m.M ψ σ₀ (genNT g rd c + 1) ρ₀ (tys c)) _ at hfit
  obtain ⟨ifs, maj, -, hlen, -, hheq, -⟩ :=
    evalTele_classGenRecTy (M := m.M) (φ := ψ) H.hg (H.htys c hc) (H.motPos c hc) σ₀ ρ₀
  have hL : genNT g rd c + 1 = (g.pre ++ List.map g.binder ifs ++ [maj]).length := by
    simp only [genNT, List.length_append, List.length_map, List.length_singleton, hlen]; rfl
  have h := (FitsS_of_heq hL hheq _).mp hfit
  rw [List.append_assoc] at h
  exact ((FitsS_openTele_append ρ₀ g.pre _ σ₀ 0 hxl).mp h).1

end ConLeche.Model
