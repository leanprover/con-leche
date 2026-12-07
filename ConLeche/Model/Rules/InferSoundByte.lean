module

public import ConLeche.Model.Rules.Kit
import ConLeche.Verify.EnvGuards

public section

/-!
# The byte array literal's inference over `eval` (lean4#16917)

The stored types of `ByteArray`, `ByteArray.mk`, `Array`, `Array.mk`, `UInt8`, `UInt8.ofNat`,
`List`, `List.nil` and `List.cons` are pinned (`byteLitSupported_inv`), so their positional type
laws (`EnvModel.const_ty` at the levels `[]`/`[0]`) are memberships in explicit function spaces;
the byte list and its application clauses follow by induction on the bytes, as the string
literal's character list does (`Model/Rules/InferSoundStr.lean`).
-/

namespace ConLeche.Model.Rules
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (Env Expr Name Level ConstantInfo ρ₀ σ₀ push)
open ConLeche.Rules

universe w

variable {V : Type w} [SetTheory V] {φ : Name → Nat}

/-- **The byte list over the pinned leaves.** -/
theorem byteList_facts {M : Name → List Nat → V} {L U N : V}
    (hU : U ∈ˢ (univ 1 : V))
    (hLm : L ∈ˢ piV (univ 1) fun _ => univ 1)
    (hN : M ConLeche.listNilName [0] ∈ˢ piV (univ 1) fun x => SetTheory.app L x)
    (hC : M ConLeche.listConsName [0] ∈ˢ piV (univ 1) fun x =>
      piV x fun _ => piV (SetTheory.app L x) fun _ => SetTheory.app L x)
    (hF : M ConLeche.uint8OfNatName [] ∈ˢ piV N fun _ => U) (hNty : IsTy N)
    (hlit : ∀ n, NatLitOk M n ∧ natLitVal M n ∈ˢ N) (hU' : M ConLeche.uint8Name [] = U) :
    ∀ xs : List UInt8, ByteListOk M xs ∧ byteListVal M xs ∈ˢ SetTheory.app L U := by
  have hU1 : IsTy (univ 1 : V) := IsTy_univ 1
  have hUTy : IsTy U := IsTy_of_mem_univ hU
  have hLUTy : IsTy (SetTheory.app L U) := IsTy_of_mem_univ (app_mem_piV hLm hU)
  intro xs
  induction xs with
  | nil =>
    refine ⟨?_, ?_⟩
    · show AppliesTo (M ConLeche.listNilName [0]) (M ConLeche.uint8Name [])
      rw [hU']; exact appliesTo_of_mem_piV hN hU1 hU
    · show SetTheory.app (M ConLeche.listNilName [0]) (M ConLeche.uint8Name []) ∈ˢ _
      rw [hU']; exact app_mem_piV hN hU
  | cons x xs ih =>
    obtain ⟨hok, hm⟩ := hlit x.toNat
    have hk : SetTheory.app (M ConLeche.uint8OfNatName []) (natLitVal M x.toNat) ∈ˢ U :=
      app_mem_piV hF hm
    have h1 := app_mem_piV hC hU
    have h2 := app_mem_piV h1 hk
    refine ⟨?_, ?_⟩
    · show (AppliesTo (M ConLeche.listConsName [0]) (M ConLeche.uint8Name []) ∧ _ ∧ _) ∧ _ ∧ _
      rw [hU']
      exact ⟨⟨appliesTo_of_mem_piV hC hU1 hU, ⟨hok, appliesTo_of_mem_piV hF hNty hm⟩,
        appliesTo_of_mem_piV h1 hUTy hk⟩, ih.1, appliesTo_of_mem_piV h2 hLUTy ih.2⟩
    · rw [byteListVal_cons, hU']
      exact app_mem_piV h2 ih.2

/-- **A byte array literal is graded and lies in `ByteArray`, a type.** -/
theorem byteLit_facts {env : Env} (m : EnvModel V env)
    (h : ConLeche.byteLitSupported env = true) (b : ByteArray) :
    ByteLitOk m.M b ∧ byteLitVal m.M b ∈ˢ m.M ConLeche.byteArrayName [] ∧
      IsTy (m.M ConLeche.byteArrayName []) := by
  obtain ⟨hs, ciB, ciBM, ciA, ciAM, ciU, ciUO, ciL, ciN, ciC, hfB, gB, hfBM, gBM, hfA, gA,
    hfAM, gAM, hfU, gU, hfUO, gUO, hfL, gL, hfN, gN, hfC, gC⟩ := ConLeche.byteLitSupported_inv h
  obtain ⟨hlpB, hTB⟩ := ConLeche.byteArrayTyOk_inv gB
  obtain ⟨hlpBM, hTBM⟩ := ConLeche.byteArrayMkTyOk_inv gBM
  obtain ⟨pA, hlpA, hTA⟩ := ConLeche.arrayTyOk_inv gA
  obtain ⟨pAM, hlpAM, hTAM⟩ := ConLeche.arrayMkTyOk_inv gAM
  obtain ⟨hlpU, hTU⟩ := ConLeche.uint8TyOk_inv gU
  obtain ⟨hlpUO, hTUO⟩ := ConLeche.uint8OfNatTyOk_inv gUO
  obtain ⟨pL, hlpL, hTL⟩ := ConLeche.listTyOk_inv gL
  obtain ⟨pN, hlpN, hTN⟩ := ConLeche.listNilTyOk_inv gN
  obtain ⟨pC, hlpC, hTC⟩ := ConLeche.listConsTyOk_inv gC
  obtain ⟨hz, hsc, hNty⟩ := m.laws.nat_heads hs
  have law := fun n ci (hf : env.find? n = some ci) vals hlen =>
    (m.const_ty n ci hf vals hlen).2
  have hBm := law _ _ hfB [] (by simp [hlpB])
  have hBMm := law _ _ hfBM [] (by simp [hlpBM])
  have hAm := law _ _ hfA [0] (by simp [hlpA])
  have hAMm := law _ _ hfAM [0] (by simp [hlpAM])
  have hUm := law _ _ hfU [] (by simp [hlpU])
  have hUOm := law _ _ hfUO [] (by simp [hlpUO])
  have hLm := law _ _ hfL [0] (by simp [hlpL])
  have hNm := law _ _ hfN [0] (by simp [hlpN])
  have hCm := law _ _ hfC [0] (by simp [hlpC])
  rw [hTB] at hBm
  rw [hTBM] at hBMm
  rw [hTA] at hAm
  rw [hTAM] at hAMm
  rw [hTU] at hUm
  rw [hTUO] at hUOm
  rw [hTL] at hLm
  rw [hTN] at hNm
  rw [hTC] at hCm
  simp only [eval_sort, eval_forallE, eval_app, eval_const, eval_bvar, Level.eval, hlpB, hlpBM,
    hlpA, hlpAM, hlpU, hlpUO, hlpL, hlpN, hlpC, ConLeche.Level.assign, ↓reduceIte, List.map_cons,
    List.map_nil, push] at hBm hBMm hAm hAMm hUm hUOm hLm hNm hCm
  obtain ⟨hbl, hblm⟩ := byteList_facts (M := m.M) hUm hLm hNm hCm hUOm hNty
    (natLit_facts hz hsc hNty) rfl b.data.toList
  have hBA : IsTy (m.M ConLeche.byteArrayName []) := IsTy_of_mem_univ hBm
  have hU1 : IsTy (univ 1 : V) := IsTy_univ 1
  have hLU : IsTy (SetTheory.app (m.M ConLeche.listName [0]) (m.M ConLeche.uint8Name [])) :=
    IsTy_of_mem_univ (app_mem_piV hLm hUm)
  have hAU : IsTy (SetTheory.app (m.M ConLeche.arrayName [0]) (m.M ConLeche.uint8Name [])) :=
    IsTy_of_mem_univ (app_mem_piV hAm hUm)
  have h1 := app_mem_piV hAMm hUm
  have h2 := app_mem_piV h1 hblm
  refine ⟨⟨⟨appliesTo_of_mem_piV hAMm hU1 hUm, hbl, appliesTo_of_mem_piV h1 hLU hblm⟩,
    appliesTo_of_mem_piV hBMm hAU h2⟩, ?_, hBA⟩
  rw [byteLitVal_eq]
  exact app_mem_piV hBMm h2

/-- A byte array literal: its constructor chain, over the pinned leaves. -/
theorem Infer.byteLit_sound {env : Env} (m : EnvModel V env) {d : Nat} {b : ByteArray}
    (h : ConLeche.byteLitSupported env = true) :
    InferSemFull m.M φ d (.lit (.byteArrayVal b)) (.const ConLeche.byteArrayName []) := by
  intro _
  obtain ⟨hfr, hsub⟩ := frame_atom (d := d) (e := .const ConLeche.byteArrayName [])
    (by simp [Expr.fvarLeaves]) (by simp [Expr.WScoped]) (by simp [Expr.looseBVarsBounded])
  obtain ⟨hok, hm, hty⟩ := byteLit_facts m h b
  exact ⟨hfr, hsub _, fun σ _ => ⟨by simpa using hok, ⟨by simp, by simpa using hty⟩,
    by simpa using hm⟩⟩

end ConLeche.Model.Rules
