module

public import ConLeche.Model.Inductives.Extension
import ConLeche.Model.Capstone
import ConLeche.Verify.Inductives.BlockWF
import ConLeche.Verify.BridgeWfImp
import ConLeche.Semantics.EvalGen
import ConLeche.Model.Env.CanonCrest

public section

/-!
# The formers' types

A member's declared type in the model: it is well denoted and, in every model agreeing with
`m` on `env`, has the value of the function space over the member's parameters and indices
into the block's universe (`readFormer`).  So a former whose value lies in that space has its
type (`memberType`, used for the formers' `ConstTy`).  `Stored.reads` and `Stored.capsOk` give
the lfp record's facts about the stored formers and constructors (`LfpReads`, `LfpCaps`), which
`Stored.record` collects.
-/

namespace ConLeche.Model

variable {lim : Nat}
open Sem SetModel SetTheory Tower

universe w

/-- A type that strips to a sort has that sort as its body and as its former result sort. -/
theorem stripPis_sort {n : Nat} {e : Expr} {bs : List Expr} {s : Level}
    (h : e.stripPis n = some (bs, .sort s)) :
    piBody n e = .sort s ∧ formerResSort e = some s := by
  induction n generalizing e bs with
  | zero =>
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    rw [h.2]
    exact ⟨rfl, rfl⟩
  | succ n ih =>
    obtain ⟨A, B, rfl, _⟩ := stripPis_succ (show (e.stripPis (n + 1)).isSome = true by rw [h]; rfl)
    simp only [Expr.stripPis, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨ds, y⟩, hy, _, rfl⟩ := h
    exact ih hy

theorem piBody_piBody {a b : Nat} {e : Expr} (h : (e.stripPis (a + b)).isSome = true) :
    piBody b (piBody a e) = piBody (a + b) e := by
  induction a generalizing e with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih =>
    rw [Nat.succ_add] at h ⊢
    obtain ⟨_, _, rfl, ht⟩ := stripPis_succ h
    exact ih ht

end ConLeche.Model

namespace ConLeche.Model.IndSig
open Sem SetModel SetTheory Tower

universe w
variable {V : Type w} [SetTheory V]
  {env env₂ : Env} {block : List ConstantInfo} {raw : BlockShape}
  (I : IndSig lim env block raw env₂)

/-- A member's type ends, after its parameters and indices, in a sort whose value is the
block's result sort's at every assignment. -/
theorem memberSort (i : Fin I.p.members.length) :
    ∃ s bs, I.p.members[i.val].cvT.type.stripPis (I.p.nP + I.p.members[i.val].nIdx) =
      some (bs, .sort s) ∧ ∀ ψ, s.eval ψ = I.p.resSort.eval ψ := by
  have ⟨a, rest, cv, u, cs, eq, shape, _, head, tails, agree⟩ := checkBlockInds_shape I.inds
  have h := List.getElem_mem (l := I.p.members) i.isLt
  generalize I.p.members[i.val] = x at *
  rw [shape] at h ⊢
  change I.ms = a :: rest at eq
  change x ∈ I.ms at h
  have formers := checkBlockInds_teles (p := {raw with members := I.ms}) eq head tails
  change cv :: cs.map Prod.fst = I.ms.map MemberShape.cvT at formers
  rw [eq, List.map_cons] at formers
  have ⟨hcv, hcs⟩ := List.cons.inj formers
  rw [eq] at h
  have run : ∃ s, checkBlockTele (pureOps (.verified lim)) env raw.nP x = .ok (x.cvT, s) ∧
      ∀ ψ, s.eval ψ = u.eval ψ := by
    rcases List.mem_cons.mp h with rfl | h
    · rw [hcv] at head
      exact ⟨_, head, fun _ => rfl⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem h
    have ⟨⟨y, s⟩, hy, checked⟩ := (checkBlockTeles_inv tails).2 _ _ (List.getElem?_eq_getElem hk)
    have ey := congrArg (·[k]?) hcs
    simp only [List.getElem?_map, hy, List.getElem?_eq_getElem hk, Option.map_some,
      Option.some.injEq] at ey
    change y = _ at ey
    subst y
    exact ⟨s, checked, Level.isEquiv_sound
      (checkBlockAgree_inv agree _ (List.mem_of_getElem? hy)).1⟩
  have ⟨s, checked, hs⟩ := run
  have ⟨_, _, _, _, _, bs, strip⟩ := checkBlockTele_shape checked
  exact ⟨s, bs, strip, hs⟩

variable (m : EnvModel V env) (off : OffBase env m.M)
include off

/-- A checked constant's type is a well-denoted type. -/
theorem checkedType {cv : ConstantVal}
    (h : checkConstantVal (pureOps (.verified lim)) env cv = .ok ()) (ψ : Name → Nat) :
    WellDenotedTy m.M ψ σ₀ ρ₀ cv.type := by
  have ⟨_, _, bound, closed, _, _, _, _, infer, sort⟩ := checkConstantVal_inv h
  have ⟨wd, ht⟩ := sortRow (harvestClaims (lim := lim) m off ψ) m.wf infer sort closed bound
  exact ⟨wd, IsTy_of_mem_univ ht⟩

/-- A member's declared type is well denoted and has the value of its reduced type `cvT`. -/
theorem declaration (i : Fin I.p.members.length) (ψ : Name → Nat) :
    WellDenotedTy m.M ψ σ₀ ρ₀ I.p.members[i.val].declared.type ∧
    evalS m.M ψ I.p.members[i.val].declared.type = evalS m.M ψ I.p.members[i.val].cvT.type := by
  have hc := I.checkedMember i
  have ht := checkedType m off hc ψ
  rcases (I.memberAt i).how with ⟨_, eq⟩ | ⟨_, _, hd, heq, _⟩
  · rw [← eq]; exact ⟨ht, rfl⟩
  have wd := checkedType m off hd ψ
  have ⟨_, _, bd, fd, _⟩ := checkConstantVal_inv hd
  have ⟨_, _, bt, ft, _⟩ := checkConstantVal_inv hc
  rw [pureOps_isDefEq] at heq
  exact ⟨wd, (harvestClaims (lim := lim) m off ψ).defeq heq (frame0_of_closed fd bd) (frame0_of_closed ft bt)
    σ₀ (fvarsOk_of_nil (Expr.fvarLeaves_eq_nil_of_not_hasFvar fd))
    (fvarsOk_of_nil (Expr.fvarLeaves_eq_nil_of_not_hasFvar ft)) wd.1 ht.1 wd.2.ne_pt ht.2.ne_pt⟩

variable {I}

omit off in
/-- A member's declared type uses only the block's level parameters and its constants resolve
in `env`. -/
theorem declaredWF (I : IndSig lim env block raw env₂) (i : Fin I.p.members.length) :
    I.p.members[i.val].declared.type.allLevelParamsDefined I.p.lps = true ∧
    I.p.members[i.val].declared.type.constsResolve env = true := by
  rw [← I.declaredLevels i]
  have hd : checkConstantVal (pureOps (.verified lim)) env I.p.members[i.val].declared = .ok () := by
    rcases (I.memberAt i).how with ⟨_, eq⟩ | ⟨_, _, hd, _⟩
    · rw [← eq]; exact I.checkedMember i
    exact hd
  have ⟨_, hl, hr, _⟩ := checkConstantVal_typeWF hd
  exact ⟨hl, hr⟩

/-- **A former's type on values**: the member's declared type is the function space over its
parameters and indices into `univ (height ls)`, in every model agreeing with `m` on `env`. -/
theorem readFormer {N : Name → List Nat → V} (ag : AgreeOn env m.M N)
    (i : Fin I.p.members.length) (ls : List Nat) :
    evalS N (I.assign ls) I.p.members[i.val].declared.type =
      piTele (I.parameters m.M ls i) fun ps =>
        piTele (I.indices m.M ls ps i) fun _ => univ (I.height ls) := by
  have ⟨s, bs, strip, hs⟩ := I.memberSort i
  have h := Option.isSome_iff_exists.mpr ⟨_, strip⟩
  have ed := (I.declaration m off i (I.assign ls)).2
  unfold evalS at ed
  unfold evalS parameters indices height
  rw [← eval_congr_M ag ρ₀ (I.declaredWF i).2, ed,
    I.member_eq i, eval_piTele I.p.nP ρ₀ (stripPis_isSome_le (Nat.le_add_right _ _) h)]
  refine piTele_congr _ fun ps _ => ?_
  rw [eval_piTele _ _ (stripPis_piBody _ _ _ h)]
  refine piTele_congr _ fun xs _ => ?_
  rw [piBody_piBody h, (stripPis_sort strip).1, eval_sort, hs]

variable (S : I.Stored)
include S

/-- The lfp record's facts about the formers' types (`LfpReads`) at `env₂`. -/
theorem Stored.reads {N : Name → List Nat → V} (ag : AgreeOn env m.M N) :
    LfpReads env₂ N (I.datum m.M) := by
  intro c hc
  let i : Fin I.p.members.length := ⟨c, hc⟩
  rw [I.memberName m.M i]
  have ⟨_, hn, hi, _⟩ := I.capabilities i
  have hl := I.declaredLevels i
  refine ⟨_, I.caps i, S.former i, hl, ?_, fun hd => ?_, fun ψ => ?_, fun ψ χ eq => ?_⟩
  · change I.p.nP + (I.member i).nIdx = _
    rw [I.member_eq i, hn, hi]
  · rcases (I.memberAt i).how with ⟨_, he⟩ | ⟨hh, _⟩
    · have ⟨s, _, h, _⟩ := I.memberSort i
      rw [hn, hi, ← he]
      exact ⟨by rw [h]; rfl, s, (stripPis_sort h).1⟩
    simp [hd] at hh
  · unfold evalS
    rw [← eval_congr_φ (assign_map_self ψ I.p.lps) ρ₀ (I.declaredWF i).1]
    exact readFormer m off ag i _
  · rw [hl] at eq
    exact congrArg I.height (List.map_congr_left eq)

omit off S in
theorem piDefined {ps : List Name} {e : Expr} (n : Nat) (h : e.allLevelParamsDefined ps = true) :
    (piBody n e).allLevelParamsDefined ps = true := by
  induction n generalizing e with
  | zero => exact h
  | succ n ih =>
    cases e <;> try exact h
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    exact ih h.2

omit off in
/-- The lfp record's capability records and constructor shapes (`LfpCaps`) at `env₂`. -/
theorem Stored.capsOk : LfpCaps env₂ (I.datum m.M) := by
  constructor
  · intro c hc
    suffices ∀ i : Fin I.p.members.length, ∃ cv caps,
        env₂.find? ((I.datum m.M).member i) = some (.indInfo cv caps) ∧
        (∀ ψ, (I.datum m.M).w ψ = 0 → (formerZ cv).holds ψ = true) ∧
        I.p.nP + (I.member i).nIdx = caps.nparams + caps.nIdx from this ⟨c, hc⟩
    intro i
    rw [I.memberName m.M i]
    have ⟨_, hn, hi, _⟩ := I.capabilities i
    refine ⟨_, I.caps i, S.former i, fun ψ hz => ?_, ?_⟩
    · rcases (I.memberAt i).how with ⟨_, he⟩ | ⟨hh, _⟩
      · have ⟨s, _, h, hs⟩ := I.memberSort i
        have hd := piDefined (I.p.nP + I.p.members[i.val].nIdx)
          (checkConstantVal_typeWF (I.checkedMember i)).2.1
        rw [(stripPis_sort h).1, (I.memberAt i).lps, I.declaredLevels i] at hd
        have hv := Level.eval_ext (u := s) (ps := I.p.lps) hd (assign_map_self ψ I.p.lps)
        rw [← he, formerZ, (stripPis_sort h).2]
        dsimp only
        rw [PropWhen.zeronessOf_sound, ← hv, hs, beq_iff_eq]
        exact hz
      · have hn' := Option.isNone_iff_eq_none.mp (show (formerResSort
          I.p.members[i.val].declared.type).isNone = true from hh)
        rw [formerZ, hn']
        rfl
    · change I.p.nP + (I.member i).nIdx = _
      rw [I.member_eq i, hn, hi]
  · intro c hc j hj
    let i : Fin I.p.members.length := ⟨c, hc⟩
    rw [I.ctorCount m.M i] at hj
    let k : Fin I.p.members[i.val].ctors.length := ⟨j, hj⟩
    have ⟨bs, es, strip, _⟩ := (I.ctor i k).run.2.1
    have hf : env₂.find? ((I.datum m.M).ctorName c j) = some (I.ctorInfo i k) := by
      change env₂.find? (I.entry i k).1.name = _
      rw [I.entry_eq i k]
      exact S.constructor i k
    refine ⟨_, _, _, _, hf, bs, es, ?_⟩
    rw [I.memberName m.M i]
    rw [(I.ctor i k).levels]
    exact strip

omit S in
/-- **A former has its type** (`ConstTy`) once its value lies in the function space over
member 0's parameters and its own indices, given its parameters agree with member 0's. -/
theorem memberType {N : Name → List Nat → V} (ag : AgreeOn env m.M N)
    (i : Fin I.p.members.length)
    (leaf : ∀ ls : List Nat, ls.length = I.p.lps.length →
      N I.p.members[i.val].cvT.name ls ∈ˢ piTele (I.parameters m.M ls 0) fun ps =>
        piTele (I.indices m.M ls ps i) fun _ => univ (I.height ls))
    (pars : ∀ ls, TeleEq (I.parameters m.M ls i) (I.parameters m.M ls 0)) :
    ConstTy N (I.indInfo i) := by
  intro ls hl
  change ls.length = I.p.members[i.val].declared.levelParams.length at hl
  change WellDenotedTy _ (Level.assign I.p.members[i.val].declared.levelParams ls) _ _
      I.p.members[i.val].declared.type ∧
    N I.p.members[i.val].declared.name ls ∈ˢ
      evalS N (Level.assign I.p.members[i.val].declared.levelParams ls)
        I.p.members[i.val].declared.type
  rw [I.declaredLevels i] at hl ⊢
  have wd := (I.declaration m off i (I.assign ls)).1
  have res := (I.declaredWF i).2
  refine ⟨⟨(WD_congr_M ag ρ₀ res).mp wd.1, ?_⟩, ?_⟩
  · rw [← eval_congr_M ag ρ₀ res]
    exact wd.2
  · change _ ∈ˢ evalS _ (I.assign ls) _
    rw [← (I.memberAt i).name, readFormer m off ag i ls,
      piTele_congr_tele (pars ls) (B' := fun ps =>
        piTele (I.indices m.M ls ps i) fun _ => univ (I.height ls)) (fun _ _ => rfl)]
    exact leaf ls hl

end ConLeche.Model.IndSig
