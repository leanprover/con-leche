module

public import ConLeche.Model.RulesS.Kit
import ConLeche.Verify.EnvGuards

public section

/-!
# The string literal's inference over `eval` (task NOTERM, wave B)

`Model/Rules/InferSoundKit.lean`'s `strLitFacts`/`charList_facts` on values: the stored types
of `String`, `Char`, `List`, `List.nil`, `List.cons`, `Char.ofNat` and `String.ofList` are pinned
(`strLitSupported_inv`), so their positional type laws (`EnvModelS.const_ty` at the levels
`[]`/`[0]`) are memberships in explicit function spaces; the character list and its
application clauses follow by induction on the characters.  No reading is built.
-/

namespace ConLeche.Model.RulesS
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (Env Expr Name Level ConstantInfo ρ₀ σ₀ push)
open ConLeche.Rules

universe w

variable {V : Type w} [SetTheory V] {φ : Name → Nat}

/-- **The character list over the pinned leaves.** -/
theorem charList_factsS {M : Name → List Nat → V} {L Ch N : V}
    (hCh : Ch ∈ˢ (univ 1 : V))
    (hLm : L ∈ˢ piV (univ 1) fun _ => univ 1)
    (hN : M ConLeche.listNilName [0] ∈ˢ piV (univ 1) fun x => SetTheory.app L x)
    (hC : M ConLeche.listConsName [0] ∈ˢ piV (univ 1) fun x =>
      piV x fun _ => piV (SetTheory.app L x) fun _ => SetTheory.app L x)
    (hF : M ConLeche.charOfNatName [] ∈ˢ piV N fun _ => Ch) (hNty : IsTy N)
    (hlit : ∀ n, NatLitOk M n ∧ natLitVal M n ∈ˢ N) (hCh' : M ConLeche.charName [] = Ch) :
    ∀ cs : List Char, CharListOk M cs ∧ charListVal M cs ∈ˢ SetTheory.app L Ch := by
  have hU1 : IsTy (univ 1 : V) := IsTy_univ 1
  have hChTy : IsTy Ch := IsTy_of_mem_univ hCh
  have hLChTy : IsTy (SetTheory.app L Ch) := IsTy_of_mem_univ (app_mem_piV hLm hCh)
  intro cs
  induction cs with
  | nil =>
    refine ⟨?_, ?_⟩
    · show AppliesTo (M ConLeche.listNilName [0]) (M ConLeche.charName [])
      rw [hCh']; exact appliesTo_of_mem_piV hN hU1 hCh
    · show SetTheory.app (M ConLeche.listNilName [0]) (M ConLeche.charName []) ∈ˢ _
      rw [hCh']; exact app_mem_piV hN hCh
  | cons c cs ih =>
    obtain ⟨hok, hm⟩ := hlit c.toNat
    have hk : SetTheory.app (M ConLeche.charOfNatName []) (natLitVal M c.toNat) ∈ˢ Ch :=
      app_mem_piV hF hm
    have h1 := app_mem_piV hC hCh
    have h2 := app_mem_piV h1 hk
    refine ⟨?_, ?_⟩
    · show (AppliesTo (M ConLeche.listConsName [0]) (M ConLeche.charName []) ∧ _ ∧ _) ∧ _ ∧ _
      rw [hCh']
      exact ⟨⟨appliesTo_of_mem_piV hC hU1 hCh, ⟨hok, appliesTo_of_mem_piV hF hNty hm⟩,
        appliesTo_of_mem_piV h1 hChTy hk⟩, ih.1, appliesTo_of_mem_piV h2 hLChTy ih.2⟩
    · rw [charListVal_cons, hCh']
      exact app_mem_piV h2 ih.2

/-- **A string literal is graded and lies in `String`, a type.** -/
theorem strLit_factsS {env : Env} (m : EnvModelS V env)
    (h : ConLeche.strLitSupported env = true) (s : String) :
    StrLitOk m.M s ∧ strLitVal m.M s ∈ˢ m.M ConLeche.stringName [] ∧
      IsTy (m.M ConLeche.stringName []) := by
  obtain ⟨hs, ciS, ciO, ciL, ciN, ciC, ciH, ciF, pL, pN, pC, hfS, hfO,
    hfL, hfN, hfC, hfH, hfF, hlpS, hlpO, hlpL, hlpN, hlpC, hlpH, hlpF,
    hTS, hTH, hTO, hTL, hTN, hTC, hTF⟩ := ConLeche.strLitSupported_inv h
  obtain ⟨hz, hsc, hNty⟩ := m.laws.nat_heads hs
  have law := fun n ci (hf : env.find? n = some ci) vals hlen =>
    (m.const_ty n ci hf vals hlen).2
  have hSm := law _ _ hfS [] (by simp [hlpS])
  have hHm := law _ _ hfH [] (by simp [hlpH])
  have hLm := law _ _ hfL [0] (by simp [hlpL])
  have hNm := law _ _ hfN [0] (by simp [hlpN])
  have hCm := law _ _ hfC [0] (by simp [hlpC])
  have hFm := law _ _ hfF [] (by simp [hlpF])
  have hOm := law _ _ hfO [] (by simp [hlpO])
  rw [hTS] at hSm
  rw [hTH] at hHm
  rw [hTL] at hLm
  rw [hTN] at hNm
  rw [hTC] at hCm
  rw [hTF] at hFm
  rw [hTO] at hOm
  simp only [eval_sort, eval_forallE, eval_app, eval_const, eval_bvar, Level.eval, hlpL, hlpN,
    hlpC, hlpS, hlpH, hlpF, hlpO, ConLeche.Level.assign, ↓reduceIte, List.map_cons, List.map_nil,
    push] at hSm hHm hLm hNm hCm hFm hOm
  obtain ⟨hcl, hclm⟩ := charList_factsS (M := m.M) hHm hLm hNm hCm hFm hNty
    (natLit_facts hz hsc hNty) rfl s.toList
  have hStr : IsTy (m.M ConLeche.stringName []) := IsTy_of_mem_univ hSm
  have hLCh : IsTy (SetTheory.app (m.M ConLeche.listName [0]) (m.M ConLeche.charName [])) :=
    IsTy_of_mem_univ (app_mem_piV hLm hHm)
  refine ⟨⟨hcl, appliesTo_of_mem_piV hOm hLCh hclm⟩, ?_, hStr⟩
  rw [strLitVal_eq]
  exact app_mem_piV hOm hclm

/-- A string literal: its constructor chain, over the pinned leaves. -/
theorem Infer.strLit_sound {env : Env} (m : EnvModelS V env) {d : Nat} {s : String}
    (h : ConLeche.strLitSupported env = true) :
    InferSemFull m.M φ d (.lit (.strVal s)) (.const ConLeche.stringName []) := by
  intro _
  obtain ⟨hfr, hsub⟩ := frame_atom (d := d) (e := .const ConLeche.stringName [])
    (by simp [Expr.fvarLeaves]) (by simp [Expr.WScoped]) (by simp [Expr.looseBVarsBounded])
  obtain ⟨hok, hm, hty⟩ := strLit_factsS m h s
  exact ⟨hfr, hsub _, fun σ _ => ⟨by simpa using hok, ⟨by simp, by simpa using hty⟩,
    by simpa using hm⟩⟩

end ConLeche.Model.RulesS
