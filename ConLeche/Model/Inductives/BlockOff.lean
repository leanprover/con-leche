module

public import ConLeche.Model.Inductives.BlockFormers
import ConLeche.Verify.Inductives.NfMemberFree
import ConLeche.Verify.Inductives.BlockFind

public section

/-!
# A uniform block's models read alike off its members (task NOTERM, L5 Block install, lane G)

The datum `BlockData.ofRun m.M p isorts` is read at the pre-block model `m.M`; its records are
read at models of environments that also store the block (the formers' dummy model `m₁` at
`env₁`, the final model at the constructors' environment).  Every model agreeing with `m.M` on
the pre-block environment `env` agrees with it OFF THE MEMBERS at the formers' environment `env₁`
(`AgreeOff env₁ p.memberNames`, `agreeOff_of_run`), so the stored terms that resolve at `env₁`
and name no member read alike there (`eval_congr_off`, `BlockRead.lean`):

* a name `env₁` stores that is no member is stored in `env` (the formers are consed on top);
* the literal names a literal's value reads are stored in `env` wherever `env₁` stores what a
  literal needs: `Nat.zero`/`Nat.succ` hold constructors (`NatKinds env₁`), so no member (an
  inductive) carries them; `String.ofList`, `List.nil`, `List.cons`, `Char.ofNat` have types
  ending in no sort (`strLitSupported env₁`'s shapes), so a member carrying one is
  definition-headed, and those names are declined at a definition (`declinedAtDefinition`,
  `MemberAt`); `Char` is named by `String.ofList`'s stored type, so `env` stores it.

The lookups themselves are syntactic (`Verify/Inductives/BlockFind.lean`).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal IndCaps BlockShape MemberShape pureOps)

universe w

variable {V : Type w} [SetTheory V]

section Run

variable {env env₁ : Env} {p₀ p : BlockShape} {isRec : Bool}

omit [SetTheory V] in
/-- **Every model agreeing with the pre-block model agrees with it off the members at the
formers' environment** (see the module docstring): what `BlockData.ofStored_lfpOk`'s `hM` and
the crests' readings ask (`eval_congr_off`). -/
theorem agreeOff_of_run
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p₀ isRec = .ok (env₁, p))
    (hAt : ∀ ms ∈ p₀.members, ConLeche.MemberAt env p₀.nP ms) (hnd : p.memberNames.Nodup)
    (hwf : ConLeche.EnvWF env) (hwf₁ : ConLeche.EnvWF env₁) (hk : ConLeche.NatKinds env₁)
    {M M' : Name → List Nat → V} (hM : AgreeOn env M M') :
    AgreeOff env₁ p.memberNames M M' := by
  have hoff : ∀ n, (env₁.find? n).isSome = true → p.memberNames.contains n = false →
      M n = M' n := fun n h ho => hM n (by rw [← blockInds_find_off hInd hAt ho]; exact h)
  -- the `Nat` constructors hold constructors, so no member carries them
  have hctor : ∀ n, (∀ c, env₁.find? n = some c → ∃ cv nP nF T, c = .ctorInfo cv nP nF T) →
      p.memberNames.contains n = false := by
    intro n hkn
    cases hc : p.memberNames.contains n with
    | false => rfl
    | true =>
      obtain ⟨c, -, hf, -⟩ := blockInds_find_member hInd hAt hnd hc
      obtain ⟨_, _, _, _, h⟩ := hkn _ hf
      exact nomatch h
  refine ⟨hoff, fun hs => ?_, fun hs => ?_⟩
  · simp only [ConLeche.natLitStored, Bool.and_eq_true] at hs
    exact ⟨hoff _ hs.1.2 (hctor _ hk.2.1), hoff _ hs.2 (hctor _ hk.2.2)⟩
  · have hsup := ConLeche.strLitSupported_of_stored hwf₁ hk hs
    simp only [ConLeche.strLitSupported, Bool.and_eq_true] at hsup
    obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, hSoL⟩, -⟩, hNil⟩, hCons⟩, -⟩, hCoN⟩ := hsup
    have hshape : ∀ {n : Name} (tyOk : Option ConstantInfo → Bool),
        tyOk (env₁.find? n) = true →
        (∀ ci, tyOk (some ci) = true → ∀ s, ci.toConstantVal.type.piResult ≠ .sort s) →
        ∀ ci, env₁.find? n = some ci → ∀ s, ci.toConstantVal.type.piResult ≠ .sort s := by
      intro n tyOk hok hinv ci hci
      rw [hci] at hok
      exact hinv ci hok
    have hSoLm := strName_not_member hInd hAt hnd (by simp [ConLeche.declinedAtDefinition])
      (hshape _ hSoL fun ci h s => by
        obtain ⟨l1, us1, hty⟩ := ConLeche.stringOfListTyOk_inv h
        rw [hty]; simp [Expr.piResult])
    have hNilm := strName_not_member hInd hAt hnd (by simp [ConLeche.declinedAtDefinition])
      (hshape _ hNil fun ci h => ConLeche.listNilTyOk_piResult h)
    have hConsm := strName_not_member hInd hAt hnd (by simp [ConLeche.declinedAtDefinition])
      (hshape _ hCons fun ci h => ConLeche.listConsTyOk_piResult h)
    have hCoNm := strName_not_member hInd hAt hnd (by simp [ConLeche.declinedAtDefinition])
      (hshape _ hCoN fun ci h s => by
        rw [ConLeche.charOfNatTyOk_inv h]; simp [Expr.piResult])
    simp only [ConLeche.strLitStored, Bool.and_eq_true] at hs
    -- `Char` is named by `String.ofList`'s type, stored before the block
    have hChar : M ConLeche.charName = M' ConLeche.charName := by
      rw [blockInds_find_off hInd hAt hSoLm] at hSoL
      cases hf : env.find? ConLeche.stringOfListName with
      | none => rw [hf] at hSoL; exact nomatch hSoL
      | some ci =>
        rw [hf] at hSoL
        obtain ⟨l1, us1, hty⟩ := ConLeche.stringOfListTyOk_inv hSoL
        have hr := (hwf.consts _ (ConLeche.Env.find?_mem hf)).2.2.1
        rw [hty] at hr
        simp only [Expr.constsResolve, Bool.and_eq_true] at hr
        exact hM _ hr.1.2
    exact ⟨hoff _ hs.1.1.1.1.1.2 hSoLm, hoff _ hs.1.1.1.2 hNilm, hoff _ hs.1.1.2 hConsm, hChar,
      hoff _ hs.2 hCoNm⟩

end Run

end ConLeche.Model
