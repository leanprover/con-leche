module

import ConLeche.Verify.Inductives.BlockRunView
public import ConLeche.Verify.Inductives.BlockInv
public import ConLeche.Verify.Inductives.BlockIx
import ConLeche.Semantics.Inductives.BlockConsFind
import ConLeche.Verify.Inductives.NfMemberFree
import ConLeche.Verify.EnvWF

public section

/-!
# Lookups at the formers' environment (tasks NOTERM, #646)

Where the uniform install stores the block's formers (`consBlockInds`, `checkBlockInds`): every
member at its declared former, every other name as before the block; and no member carries a
string-support name whose stored shape ends in no sort (`declinedAtDefinition`, `MemberAt`).
Syntactic facts about the run; the acceptance theorem reads them (`SpecWF.litOff`), and the
models' agreement off the members (`Model/Inductives/BlockOff.lean`).
-/

namespace ConLeche.Model
open ConLeche (Env Expr Name ConstantInfo ConstantVal BlockShape MemberShape pureOps)

section Formers

variable {env env₁ : Env} {p p₁ : BlockShape} {isRec : Bool}

/-- The declared formers carry the members' names. -/
theorem declared_names
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms) :
    (p.members.map (·.declared)).map (·.name) = p₁.memberNames := by
  obtain ⟨hm, -⟩ := blockInds_keeps hInd
  show _ = p₁.members.map (·.cvT.name)
  rw [hm, List.map_map]
  exact List.map_congr_left fun ms hms => ((hAt ms hms).name).symm

/-- The formers consed in order are stored at their names, at their positions' records. -/
theorem consBlockInds_find_self (p₁ : BlockShape) (isRec : Bool) :
    ∀ (rest : List ConstantVal) (i : Nat) (env : Env), (rest.map (·.name)).Nodup →
      ∀ (j : Nat) (cv : ConstantVal), rest[j]? = some cv →
        (ConLeche.consBlockInds p₁ isRec rest i env).find? cv.name =
          some (.indInfo cv (ConLeche.blockCapsAt p₁ (i + j) isRec))
  | [], _, _, _, _, _, h => nomatch h
  | c :: rest, i, env, hnd, 0, cv, h => by
    obtain rfl := Option.some.inj h
    simp only [List.map_cons, List.nodup_cons] at hnd
    show (ConLeche.consBlockInds p₁ isRec rest (i + 1) ⟨_ :: env.consts, env.tables⟩).find? _ = _
    rw [ConLeche.Semantics.consBlockInds_find?_of_ne fun c' hc' he =>
      hnd.1 (by rw [← he]; exact List.mem_map_of_mem hc'), Nat.add_zero]
    exact ConLeche.Env.find?_cons_self _ _
  | c :: rest, i, env, hnd, j + 1, cv, h => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rw [show i + (j + 1) = (i + 1) + j by omega]
    exact consBlockInds_find_self p₁ isRec rest (i + 1) _ hnd.2 j cv h

/-- **Member `c` is stored at `env₁`** as declared, with the block's capability record. -/
theorem blockFormers_find
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms) (hnd : p.memberNames.Nodup)
    {c : Nat} (hc : c < p₁.k) :
    env₁.find? (p₁.memberNames.getD c .anonymous) =
      some (.indInfo (blkMem p₁ c).declared (ConLeche.blockCapsAt p₁ c isRec)) := by
  obtain ⟨hm, -, -, hnm, -, he⟩ := blockInds_keeps hInd
  have hj : (p.members.map (·.declared))[c]? = some (blkMem p₁ c).declared := by
    rw [List.getElem?_map, ← hm, blkMem_getElem? hc]; rfl
  have h := consBlockInds_find_self p₁ isRec _ 0 env
    (by rw [declared_names hInd hAt, hnm]; exact hnd) c _ hj
  rw [Nat.zero_add] at h
  rw [memberNames_getD hc, (blockMemberAt hInd hAt hc).name, he]; exact h

end Formers

section Run

variable {env env₁ : Env} {p₀ p : BlockShape} {isRec : Bool}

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

/-- A former whose type ends in no sort is definition-headed. -/
theorem formerDefHeaded_of_piResult {cv : ConstantVal}
    (h : ∀ s, cv.type.piResult ≠ .sort s) : ConLeche.formerDefHeaded cv = true := by
  unfold ConLeche.formerDefHeaded ConLeche.formerResSort
  split
  · rename_i s hs; exact absurd hs (h s)
  · rfl

/-- **No member carries a name declined at a definition whose shape ends in no sort.** -/
theorem member_not_declined {nP : Nat} {ms : MemberShape} (hA : ConLeche.MemberAt env nP ms)
    (hn : ConLeche.declinedAtDefinition.contains ms.declared.name = true)
    (hd : ∀ s, ms.declared.type.piResult ≠ .sort s) : False := by
  have hdh := formerDefHeaded_of_piResult hd
  rcases hA.how with ⟨h, -⟩ | ⟨-, h, -⟩
  · rw [hdh] at h; exact nomatch h
  · rw [hn] at h; exact nomatch h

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

/-- **The literal support stored at the formers' environment was stored before the block**: no
member carries a `Nat` name (reserved) or a string-support name (declined at a definition, whose
stored shape ends in no sort); `String`, `List` and `Char` are named by `String.ofList`'s type. -/
theorem strLitStored_of_run
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p₀ isRec = .ok (env₁, p))
    (hAt : ∀ ms ∈ p₀.members, ConLeche.MemberAt env p₀.nP ms) (hnd : p.memberNames.Nodup)
    (hres : ∀ ms ∈ p.members, ConLeche.reservedBasisNames.contains ms.cvT.name = false)
    (hwf : ConLeche.EnvWF env) (hwf₁ : ConLeche.EnvWF env₁)
    (hs : ConLeche.strLitStored env₁ = true) : ConLeche.strLitStored env = true := by
  have hthr : ∀ n, p.memberNames.contains n = false → (env₁.find? n).isSome = true →
      (env.find? n).isSome = true := fun n hn h => by
    rwa [blockInds_find_off hInd hAt hn] at h
  have hresN : ∀ n, ConLeche.reservedBasisNames.contains n = true →
      p.memberNames.contains n = false := fun n hn => by
    cases hc : p.memberNames.contains n with
    | false => rfl
    | true =>
      obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp (List.elem_iff.mp hc)
      rw [hres ms hms] at hn; exact nomatch hn
  have hsh : ∀ {n : Name} {ci : ConstantInfo}, env₁.find? n = some ci →
      ConLeche.litShapeOk ci = true ∧ ci.name = n := fun h =>
    ⟨hwf₁.shapes _ (ConLeche.Env.find?_mem h), ConLeche.Env.find?_name h⟩
  simp only [ConLeche.strLitStored, ConLeche.natLitStored, Bool.and_eq_true] at hs ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hN, hZ⟩, hS⟩, hStr⟩, hSoL⟩, hL⟩, hNil⟩, hCons⟩, hC⟩, hCoN⟩ := hs
  have hnot : ∀ {n : Name}, ConLeche.declinedAtDefinition.contains n = true →
      (∀ ci, ConLeche.litShapeOk ci = true → ci.name = n →
        ∀ s, ci.toConstantVal.type.piResult ≠ .sort s) →
      p.memberNames.contains n = false := fun hd hp =>
    strName_not_member hInd hAt hnd hd fun ci hci => hp ci (hsh hci).1 (hsh hci).2
  have hSoLm : p.memberNames.contains ConLeche.stringOfListName = false :=
    hnot (by decide) fun ci h hn s => by
      simp (decide := true) only [ConLeche.litShapeOk, hn, ↓reduceIte] at h
      obtain ⟨us1, hty⟩ := ConLeche.stringOfListTyOk_list h
      rw [hty]; simp [Expr.piResult]
  -- `String.ofList`'s type, stored before the block, names `List`, `Char`, `String`
  have hSoL' := hthr _ hSoLm hSoL
  obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hSoL
  have hci0 : env.find? ConLeche.stringOfListName = some ci := by
    rw [← blockInds_find_off hInd hAt hSoLm]; exact hci
  have hsh0 := (hsh hci).1
  simp (decide := true) only [ConLeche.litShapeOk, (hsh hci).2, ↓reduceIte] at hsh0
  obtain ⟨us1, hty⟩ := ConLeche.stringOfListTyOk_list hsh0
  have hr := (hwf.consts _ (ConLeche.Env.find?_mem hci0)).2.2.1
  rw [hty] at hr
  simp only [Expr.constsResolve, Bool.and_eq_true] at hr
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hthr _ (hresN _ (by decide)) hN, hthr _ (hresN _ (by decide)) hZ⟩,
    hthr _ (hresN _ (by decide)) hS⟩, hr.2⟩, hSoL'⟩, hr.1.1⟩, ?_⟩, ?_⟩, hr.1.2⟩, ?_⟩
  · refine hthr _ (hnot (by decide) fun ci h hn => ?_) hNil
    simp (decide := true) only [ConLeche.litShapeOk, hn, ↓reduceIte] at h
    exact ConLeche.listNilTyOk_piResult h
  · refine hthr _ (hnot (by decide) fun ci h hn => ?_) hCons
    simp (decide := true) only [ConLeche.litShapeOk, hn, ↓reduceIte] at h
    exact ConLeche.listConsTyOk_piResult h
  · refine hthr _ (hnot (by decide) fun ci h hn s => ?_) hCoN
    simp (decide := true) only [ConLeche.litShapeOk, hn, ↓reduceIte] at h
    rw [ConLeche.charOfNatTyOk_inv h]; simp [Expr.piResult]

end Run

end ConLeche.Model
