module

public import ConLeche.Model.Inductives.BlockFormers
import ConLeche.Semantics.Inductives.BlockConsFind
import ConLeche.Verify.EnvGuards
import ConLeche.Verify.Inductives.NfMemberFree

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
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal IndCaps BlockShape MemberShape pureOps)

universe w

variable {V : Type w} [SetTheory V]

section Run

variable {env env₁ : Env} {p₀ p : BlockShape} {isRec : Bool}

omit [SetTheory V] in
/-- A name no member carries is found in the formers' environment as before the block. -/
theorem blockInds_find_off
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p₀ isRec = .ok (env₁, p))
    (hAt : ∀ ms ∈ p₀.members, ConLeche.MemberAt env p₀.nP ms) {n : Name}
    (hn : p.memberNames.contains n = false) : env₁.find? n = env.find? n := by
  obtain ⟨-, -, -, -, -, he⟩ := blockInds_keeps hInd
  rw [he]
  refine ConLeche.Semantics.consBlockInds_find?_of_ne fun cv hcv heq => ?_
  have hm : n ∈ (p₀.members.map (·.declared)).map (·.name) := by
    rw [← heq]; exact List.mem_map_of_mem hcv
  rw [declared_names hInd hAt] at hm
  simp [hm] at hn

omit [SetTheory V] in
/-- A member's name is found in the formers' environment at its declared former. -/
theorem blockInds_find_member
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p₀ isRec = .ok (env₁, p))
    (hAt : ∀ ms ∈ p₀.members, ConLeche.MemberAt env p₀.nP ms) (hnd : p.memberNames.Nodup)
    {n : Name} (hn : p.memberNames.contains n = true) :
    ∃ c, c < p.k ∧ env₁.find? n =
        some (.indInfo (blkMem p c).declared (ConLeche.blockCapsAt p c isRec)) ∧
      (blkMem p c).declared.name = n ∧ ConLeche.MemberAt env p.nP (blkMem p c) := by
  obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem (List.elem_iff.mp hn)
  have hck : c < p.k := by simpa [BlockShape.memberNames, BlockShape.k] using hc
  have hget : p.memberNames[c] = p.memberNames.getD c .anonymous := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]; rfl
  have hA := blockMemberAt hInd hAt hck
  have hnd₀ : p₀.memberNames.Nodup := by rw [← (blockInds_keeps hInd).2.2.2.1]; exact hnd
  refine ⟨c, hck, by rw [hget]; exact blockFormers_find hInd hAt hnd₀ hck, ?_, hA⟩
  rw [hget, memberNames_getD hck, hA.name]

omit [SetTheory V] in
/-- A former whose type ends in no sort is definition-headed. -/
theorem formerDefHeaded_of_piResult {cv : ConstantVal}
    (h : ∀ s, cv.type.piResult ≠ .sort s) : ConLeche.formerDefHeaded cv = true := by
  unfold ConLeche.formerDefHeaded ConLeche.formerResSort
  split
  · rename_i s hs; exact absurd hs (h s)
  · rfl

omit [SetTheory V] in
/-- **No member carries a name declined at a definition whose shape ends in no sort.** -/
theorem member_not_declined {nP : Nat} {ms : MemberShape} (hA : ConLeche.MemberAt env nP ms)
    (hn : ConLeche.declinedAtDefinition.contains ms.declared.name = true)
    (hd : ∀ s, ms.declared.type.piResult ≠ .sort s) : False := by
  have hdh := formerDefHeaded_of_piResult hd
  rcases hA.how with ⟨h, -⟩ | ⟨-, h, -⟩
  · rw [hdh] at h; exact nomatch h
  · rw [hn] at h; exact nomatch h

omit [SetTheory V] in
/-- A string-support name with a sort-free shape is no member. -/
theorem strName_not_member
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p₀ isRec = .ok (env₁, p))
    (hAt : ∀ ms ∈ p₀.members, ConLeche.MemberAt env p₀.nP ms) (hnd : p.memberNames.Nodup)
    {n : Name} (hdecl : ConLeche.declinedAtDefinition.contains n = true)
    (hshape : ∀ ci, env₁.find? n = some ci → ∀ s, ci.toConstantVal.type.piResult ≠ .sort s) :
    p.memberNames.contains n = false := by
  cases hc : p.memberNames.contains n with
  | false => rfl
  | true =>
    obtain ⟨c, -, hf, hname, hA⟩ := blockInds_find_member hInd hAt hnd hc
    exact (member_not_declined hA (by rw [hname]; exact hdecl) (hshape _ hf)).elim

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
  refine ⟨hoff, fun hs => ?_, fun hs => ?_, fun hs => ?_⟩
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
  · -- the byte-array-support names: `ByteArray.mk`, `Array.mk`, `UInt8.ofNat`, `List.nil`,
    -- `List.cons` have types ending in no sort; `UInt8` is named by `ByteArray.mk`'s type
    obtain ⟨-, ciB, ciBM, ciA, ciAM, ciU, ciUO, ciL, ciN, ciC, -, -, hfBM, gBM, -, -, hfAM, gAM,
      -, -, hfUO, gUO, -, -, hfN, gN, hfC, gC⟩ :=
      ConLeche.byteLitSupported_inv (ConLeche.byteLitSupported_of_stored hwf₁ hk hs)
    have hsh : ∀ {n : Name} {ci : ConstantInfo}, env₁.find? n = some ci →
        (∀ s, ci.toConstantVal.type.piResult ≠ .sort s) →
        ∀ ci', env₁.find? n = some ci' → ∀ s, ci'.toConstantVal.type.piResult ≠ .sort s := by
      intro n ci hf h ci' hf'
      rw [hf] at hf'; cases hf'; exact h
    have hBMty := (ConLeche.byteArrayMkTyOk_inv gBM).2
    obtain ⟨_, -, hAMty⟩ := ConLeche.arrayMkTyOk_inv gAM
    have hUOty := (ConLeche.uint8OfNatTyOk_inv gUO).2
    have hBMm := strName_not_member hInd hAt hnd (by simp [ConLeche.declinedAtDefinition])
      (hsh hfBM fun s => by rw [hBMty]; simp [Expr.piResult])
    have hAMm := strName_not_member hInd hAt hnd (by simp [ConLeche.declinedAtDefinition])
      (hsh hfAM fun s => by rw [hAMty]; simp [Expr.piResult])
    have hUOm := strName_not_member hInd hAt hnd (by simp [ConLeche.declinedAtDefinition])
      (hsh hfUO fun s => by rw [hUOty]; simp [Expr.piResult])
    have hNilm := strName_not_member hInd hAt hnd (by simp [ConLeche.declinedAtDefinition])
      (hsh hfN (ConLeche.listNilTyOk_piResult gN))
    have hConsm := strName_not_member hInd hAt hnd (by simp [ConLeche.declinedAtDefinition])
      (hsh hfC (ConLeche.listConsTyOk_piResult gC))
    -- `UInt8` is named by `ByteArray.mk`'s type, stored before the block
    have hU8 : M ConLeche.uint8Name = M' ConLeche.uint8Name := by
      have hf := hfBM
      rw [blockInds_find_off hInd hAt hBMm] at hf
      have hr := (hwf.consts _ (ConLeche.Env.find?_mem hf)).2.2.1
      rw [hBMty] at hr
      simp only [Expr.constsResolve, Bool.and_eq_true] at hr
      exact hM _ hr.1.2
    have hs' := hs
    simp only [ConLeche.byteLitStored, ConLeche.natLitStored, Bool.and_eq_true] at hs'
    exact ⟨hoff _ (by simp [hfBM]) hBMm, hoff _ (by simp [hfAM]) hAMm, hU8,
      hoff _ (by simp [hfUO]) hUOm, hoff _ (by simp [hfN]) hNilm, hoff _ (by simp [hfC]) hConsm⟩

end Run

end ConLeche.Model
