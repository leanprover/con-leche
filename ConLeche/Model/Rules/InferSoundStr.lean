module

public import ConLeche.Model.Rules.Kit
import ConLeche.Model.Rules.InferSoundByte
import ConLeche.Verify.EnvGuards

public section

/-!
# The string literal's inference over `eval` (task #657, lean4#16917)

A string literal means `String.ofByteArray` of its UTF-8 bytes' byte array literal and the point
(`strLitVal`).  The stored types of `String`, `String.ofByteArray` and `ByteArray.IsValidUTF8` are
pinned (`strLitSupported_inv`, the string literal's law `StrLaw`), so their positional type laws
are memberships in explicit function spaces; the byte array literal is a `ByteArray`
(`byteLit_facts`), and the point lies in `ByteArray.IsValidUTF8` of it (the law's UTF-8 clause).
No reading is built.
-/

namespace ConLeche.Model.Rules
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (Env Expr Name Level ConstantInfo ρ₀ σ₀)
open ConLeche.Rules

universe w

variable {V : Type w} [SetTheory V] {φ : Name → Nat}

/-- **A string literal is graded and lies in `String`, a type**, where the literal's shapes are
supported and the string literal's law holds. -/
theorem strLit_facts {env : Env} (m : EnvModel V env)
    (h : ConLeche.strLitSupported env = true)
    (hV : ConLeche.isValidUTF8TyOk (env.find? ConLeche.byteArrayIsValidUTF8Name) = true)
    (hval : ∀ s : String, pt ∈ˢ SetTheory.app (m.M ConLeche.byteArrayIsValidUTF8Name [])
      (ConLeche.byteLitVal m.M s.toUTF8))
    (s : String) :
    StrLitOk m.M s ∧ strLitVal m.M s ∈ˢ m.M ConLeche.stringName [] ∧
      IsTy (m.M ConLeche.stringName []) := by
  obtain ⟨hbyte, ciS, ciO, hfS, gS, hfO, gO⟩ := ConLeche.strLitSupported_inv h
  obtain ⟨hlpS, hTS⟩ := ConLeche.stringTyOk_inv gS
  obtain ⟨hlpO, hTO⟩ := ConLeche.stringOfByteArrayTyOk_inv gO
  obtain ⟨ciV, hfV⟩ : ∃ ci, env.find? ConLeche.byteArrayIsValidUTF8Name = some ci := by
    revert hV
    cases env.find? ConLeche.byteArrayIsValidUTF8Name with
    | none => intro hV; simp [ConLeche.isValidUTF8TyOk] at hV
    | some ci => intro _; exact ⟨ci, rfl⟩
  rw [hfV] at hV
  obtain ⟨hlpV, hTV⟩ := ConLeche.isValidUTF8TyOk_inv hV
  have law := fun n ci (hf : env.find? n = some ci) vals hlen =>
    (m.const_ty n ci hf vals hlen).2
  have hSm := law _ _ hfS [] (by simp [hlpS])
  have hOm := law _ _ hfO [] (by simp [hlpO])
  have hVm := law _ _ hfV [] (by simp [hlpV])
  rw [hTS] at hSm
  rw [hTO] at hOm
  rw [hTV] at hVm
  simp only [eval_sort, eval_forallE, eval_app, eval_const, eval_bvar, Level.eval, hlpS, hlpO,
    hlpV, ConLeche.Level.assign, List.map_nil, push] at hSm hOm hVm
  obtain ⟨hbok, hbm, hBA⟩ := byteLit_facts m hbyte s.toUTF8
  have hStr : IsTy (m.M ConLeche.stringName []) := IsTy_of_mem_univ hSm
  have hVb : IsTy (SetTheory.app (m.M ConLeche.byteArrayIsValidUTF8Name [])
      (ConLeche.byteLitVal m.M s.toUTF8)) := IsTy_of_mem_univ (app_mem_piV hVm hbm)
  have h1 := app_mem_piV hOm hbm
  refine ⟨⟨hbok, appliesTo_of_mem_piV hOm hBA hbm, appliesTo_of_mem_piV h1 hVb (hval s)⟩, ?_,
    hStr⟩
  rw [strLitVal_eq]
  exact app_mem_piV h1 (hval s)

/-- A string literal: `String.ofByteArray` of its bytes and the point, over the pinned leaves and
the string literal's law. -/
theorem Infer.strLit_sound {env : Env} (m : EnvModel V env) {d : Nat} {s : String}
    (h : ConLeche.strLitSupported env = true)
    (hV : ConLeche.isValidUTF8TyOk (env.find? ConLeche.byteArrayIsValidUTF8Name) = true)
    (hval : ∀ s : String, pt ∈ˢ SetTheory.app (m.M ConLeche.byteArrayIsValidUTF8Name [])
      (ConLeche.byteLitVal m.M s.toUTF8)) :
    InferSemFull m.M φ d (.lit (.strVal s)) (.const ConLeche.stringName []) := by
  intro _
  obtain ⟨hfr, hsub⟩ := frame_atom (d := d) (e := .const ConLeche.stringName [])
    (by simp [Expr.fvarLeaves]) (by simp [Expr.WScoped]) (by simp [Expr.looseBVarsBounded])
  obtain ⟨hok, hm, hty⟩ := strLit_facts m h hV hval s
  exact ⟨hfr, hsub _, fun σ _ => ⟨by simpa using hok, ⟨by simp, by simpa using hty⟩,
    by simpa using hm⟩⟩

end ConLeche.Model.Rules
