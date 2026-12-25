module

import ConLeche.Model.Inductives.Domains
public import ConLeche.Model.Inductives.Target
import ConLeche.Model.Capstone
import ConLeche.Verify.InferLeaves
import ConLeche.Verify.InferLemmas
import ConLeche.Semantics.EvalGen
import ConLeche.Semantics.EvalLift
import ConLeche.Verify.IndFrame
import ConLeche.Verify.ProjGuard
import ConLeche.Verify.Inductives.ExprShape
import ConLeche.Verify.Inductives.RunInversions

public section

/-!
# The index and field telescopes lie in the block's universe

The size facts of `Positive`: every member's index telescope lies in its index sort
(`Stored.indexBound`), and, at a block not in `Prop`, every constructor's field telescope, at
any hole tuple of the tuple space, lies in the block's universe (`Stored.fieldBound`).  Both
come from the sort checks on the opened types: each index domain infers to a sort among the
index sorts, each field domain to a sort below the block's result sort.  For the field bound,
`Stored.vary` gives the formers' environment a model whose formers take the given hole tuple.
-/

namespace ConLeche.Model

variable {lim : Nat}
open Sem SetModel SetTheory Tower
open Model.Rules

universe w

section
variable {V : Type w} {env : Env} {M : Name → List Nat → V} {ψ : Name → Nat} {σ : Nat → V}
  [SetTheory V]

/-- An expression whose inferred type checks as the sort `u` lies in `univ u`. -/
theorem eval_mem_univ_of_infer {d : Nat} {e t : Expr} {u : Level} (wf : EnvWF env)
    (claims : HarvestClaims lim env M ψ) (inf : inferTypeCore (.verified lim) false env d e = .ok t)
    (sort : ensureSortCore (.verified lim) false env d t = .ok u)
    (fr : Frame d e) (ok : FvarsOk M ψ σ e) :
    eval M ψ σ ρ₀ e ∈ˢ (univ (u.eval ψ) : V) := by
  have ⟨_, ty, mem⟩ := claims.infer inf fr σ ok
  have sub := inferTypeCore_fvarLeaves wf inf fr.1
  have ft : Frame d t := ⟨inferTypeCore_WScoped wf inf fr.1,
    inferTypeCore_looseBVars wf inf fr.1 fr.2.1 fr.2.2, fun n h => fr.2.2 n (sub n h)⟩
  rw [(claims.whnf (ensureSortCore_inv sort) ft σ (ok.of_subset sub) ty.1 ty.2.ne_pt).2,
    eval_sort] at mem
  exact mem

end

section
variable {V : Type w} {M : Name → List Nat → V} {ψ : Name → Nat} {σ : Nat → V} {ρ : BVarIdx → V}
  [SetTheory V]

/-- Fits of a telescope's first `a` binders and of the rest append to a fit of the whole. -/
theorem fitsS_evalTele_append {a b : Nat} {e : Expr} {xs ys : List V}
    (h : (e.stripPis a).isSome = true)
    (p : FitsS (evalTele M ψ σ a ρ e) xs)
    (q : FitsS (evalTele M ψ σ b (pushList xs ρ) (piBody a e)) ys) :
    FitsS (evalTele M ψ σ (a + b) ρ e) (xs ++ ys) := by
  induction a generalizing e xs ρ with
  | zero =>
    have eq := List.length_eq_zero_iff.mp p.length_eq
    subst xs
    rw [Nat.zero_add]
    exact q
  | succ a ih =>
    obtain ⟨A, B, rfl, hs⟩ := stripPis_succ h
    rw [Nat.succ_add]
    cases xs with
    | nil => exact nomatch p
    | cons x xs =>
      have ⟨hx, rest⟩ := FitsS_cons.mp p
      exact FitsS_cons.mpr ⟨hx, ih hs rest q⟩

end

section
variable {V : Type w} {M : Name → List Nat → V} {ψ : Name → Nat} {σ : Nat → V} {ρ : BVarIdx → V}
  [SetTheory V]

/-- A telescope whose every domain, at every fitting prefix, lies in `univ w` lies in
`univ w`. -/
theorem teleIn_of_domains {w n : Nat} {e : Expr} (strip : (e.stripPis n).isSome = true)
    (dom : ∀ k, k < n → ∀ vs, FitsS (evalTele M ψ σ k ρ e) vs →
      eval M ψ σ (pushList vs ρ) (piDom k e) ∈ˢ (univ w : V)) :
    TeleIn w (evalTele M ψ σ n ρ e) := by
  induction n generalizing e ρ with
  | zero => trivial
  | succ n ih =>
    obtain ⟨A, B, rfl, hs⟩ := stripPis_succ strip
    refine TeleIn_cons.mpr ⟨dom 0 (Nat.zero_lt_succ _) [] trivial,
      fun x hx => ih hs (fun k hk vs hv => ?_)⟩
    exact dom (k + 1) (Nat.succ_lt_succ hk) (x :: vs) (FitsS_cons.mpr ⟨hx, hv⟩)

end

end ConLeche.Model

namespace ConLeche.Model.IndSig
open Sem SetModel SetTheory Tower

universe w

section

open Model.Rules

variable {V : Type w} [SetTheory V] {env env₂ : Env} {block : List ConstantInfo}
  {raw : BlockShape} {I : IndSig lim env block raw env₂}
  {M : Name → List Nat → V} {ψ : Name → Nat} {σ : Nat → V} {ρ : BVarIdx → V}

/-- **A member's index telescope lies in its index sort** (`Positive.indices`). -/
theorem Stored.indexBound (S : I.Stored) (m : EnvModel V env) (off : OffBase env m.M)
    (ls : List Nat) (ps : List V) (hp : FitsS (I.parameters m.M ls 0) ps)
    (i : Fin I.p.members.length) : TeleIn (I.indexSort ls i) (I.indices m.M ls ps i) := by
  have ⟨a, ha, _⟩ := S.context m off
  have ag : AgreeOn env m.M a.normalize.M := by
    intro n hn
    have ⟨ci, hf⟩ := Option.isSome_iff_exists.mp hn
    rw [← a.normalize_agree n (by rw [(S.formersExt m.wf).find n ci hf]; rfl), ha]
    funext vs
    simp [heads, hn]
  have cv := I.checkedMember i
  have cr := (checkConstantVal_typeWF cv).2.2.1
  have wd := (WD_congr_M ag ρ₀ cr).mp (checkedType m off cv (I.assign ls)).1
  have fit := (I.common m off i ls).fitsS_iff.mpr hp
  have ⟨us, vs, e, hu, op, _, sorts⟩ := I.sorts.2 _ _ (List.getElem?_eq_getElem i.isLt)
  have strip := stripPis_isSome_of_openPisAtFvars _ op
  unfold parameters at fit
  rw [I.member_eq i, evalTele_congr_M ag _ _ cr] at fit
  unfold indices indexSort
  rw [I.member_eq i, List.getD_eq_getElem?_getD, hu, Option.getD_some,
    evalTele_congr_M ag _ _ (piBody_constsResolve _ cr)]
  refine teleIn_of_domains (stripPis_piBody _ _ _ strip) fun k hk xs hx => ?_
  have all := fitsS_evalTele_append (stripPis_mono strip (Nat.le_add_right _ _)) fit hx
  have ⟨d, hd, frame, ok, _, ev⟩ := openPisAtFvars_domain (checkConstantVal_closed cv) wd op
      (Nat.add_lt_add_left hk _) all
  have ⟨fv, t, u, hf, mem, inf, sort, _⟩ := sorts k hk
  rw [List.getElem?_drop, hd, Option.some.injEq] at hf
  subst fv
  have small := eval_mem_univ_of_infer a.wf (harvestClaims (lim := lim) a.normalize a.normalize_offBase _) inf
      sort frame ok
  have eq : piDom k (piBody I.p.nP I.p.members[i.val].cvT.type) =
      piDom (I.p.nP + k) I.p.members[i.val].cvT.type := by
    unfold piDom
    rw [piBody_piBody (stripPis_mono strip (Nat.add_le_add_left (Nat.le_of_lt hk) _))]
  rw [← pushList_append, eq, ← ev]
  exact univ_mono (le_foldl_max (.inr (List.mem_map_of_mem (List.mem_of_getElem? mem)))) _ small

end

section

variable {V : Type w} [SetTheory V] {env env₂ : Env} {block : List ConstantInfo}
  {raw : BlockShape} {I : IndSig lim env block raw env₂} {ψ : Name → Nat}

/-- The block's universe at `ψ` is the value of its result sort. -/
theorem height_eq (I : IndSig lim env block raw env₂) (i : Fin I.p.members.length) (ψ : Name → Nat) :
    I.height (I.p.lps.map ψ) = I.p.resSort.eval ψ := by
  have ⟨s, _, h, hs⟩ := I.memberSort i
  have hd := piDefined (I.p.nP + I.p.members[i.val].nIdx)
    (checkConstantVal_typeWF (I.checkedMember i)).2.1
  rw [(stripPis_sort h).1, (I.memberAt i).lps, I.declaredLevels i] at hd
  have hv := Level.eval_ext (u := s) (ps := I.p.lps) hd (assign_map_self ψ I.p.lps)
  rw [height, ← hs, ← hs, assign]
  exact hv

/-- A block whose universe is nonzero at some levels is not in `Prop`. -/
theorem dataSort (I : IndSig lim env block raw env₂) (hw : I.height (I.p.lps.map ψ) ≠ 0) :
    I.p.isProp = false := by
  have ⟨_, _, _, _, _, _, eq, _⟩ := checkBlockInds_shape I.inds
  rw [eq, BlockShape.withSort_isProp, ← Bool.not_eq_true]
  intro h
  apply hw
  unfold height
  rw [eq, BlockShape.withSort_resSort]
  exact Level.isEquiv_sound h _

variable (S : I.Stored) (m : EnvModel V env) (off : OffBase env m.M)
  {ps : List V} (hp : FitsS ((I.datum m.M).params ψ) ps)
  {X : Nat → V} (hX : InTupleSpace ((I.datum m.M).w ψ) I.p.k ((I.datum m.M).idx ψ ps) X)
include S off hp hX

/-- **A model of the formers' environment at a hole tuple**: one agreeing with `m` on `env`
whose formers, applied to the parameters `ps`, are the holes of `X`. -/
theorem Stored.vary :
    ∃ a : EnvModel V I.E, AgreeOn env m.M a.M ∧ Applied (I.datum m.M) a.M ψ ps X := by
  classical
  let choose := fun (ls : List Nat) (qs : List V) =>
    if ls = I.p.lps.map ψ ∧ qs = ps then X else I.carrier m.M ls qs
  let N := fun n ls =>
    if (env.find? n).isSome then m.M n ls else
      lamTele (I.parameters m.M ls 0) fun qs =>
        I.family m.M ls qs (choose ls qs) (I.p.memberNames.idxOf n)
  have ag : AgreeOn env m.M N := by
    intro n hn
    funext ls
    simp [N, hn]
  have read (i : Fin I.p.members.length) (ls : List Nat) :
      N I.p.members[i.val].cvT.name ls = lamTele (I.parameters m.M ls 0) fun qs =>
        I.family m.M ls qs (choose ls qs) i := by
    simp [N, S.freshMember i, I.memberPosition i]
  have mem (ls : List Nat) (qs : List V) :
      InTupleSpace (I.height ls) I.p.k (I.domain m.M ls qs) (choose ls qs) := by
    unfold choose
    split
    · next h =>
        obtain ⟨rfl, rfl⟩ := h
        exact hX
    exact lfpTuple_mem _ _ _ _
  have ⟨a, ha, _⟩ := S.withFormers m off ag (fun i ls _ => by
    rw [read i ls]
    refine lamTele_mem _ (fun qs _ => lamTele_mem _ (fun xs fit => ?_)
      (fun _ _ => IsTy_univ _)) (fun _ _ => IsTy_piTele _ fun _ _ => IsTy_univ _)
    exact famSpace_app_univ (mem ls qs i i.isLt) (ptAt_mkTower_mem fit))
  refine ⟨a, ha.symm ▸ ag, ?_⟩
  intro c hc
  change FitsS (I.parameters m.M (I.p.lps.map ψ) 0) ps at hp
  change appList (a.M ((I.datum m.M).member c) (I.p.lps.map ψ)) ps = _
  rw [ha, I.memberName m.M ⟨c, hc⟩, read, appList_lamTele _ hp]
  simp only [choose, and_self, ↓reduceIte]
  rfl

/-- **A constructor's field telescope lies in the block's universe**, at a block not in `Prop`
and at every hole tuple of the tuple space (`Positive.fields`). -/
theorem Stored.fieldBound (data : I.p.isProp = false) (i : Fin I.p.members.length)
    (j : Fin I.p.members[i.val].ctors.length) :
    TeleIn ((I.datum m.M).w ψ)
      ((I.datum m.M).fields ψ i j ps ((I.datum m.M).holes ψ ps X)) := by
  have ⟨a, ag, r⟩ := S.vary m off hp hX
  have ⟨wd, pars⟩ := S.domainsAt m off a ag a.normalize_agree i j ψ
  have fields := (decode m a ag r i j hp).1
  have run := (I.ctor i j).run
  have check := run.1.2
  have ⟨vs, _, _, _, xs, _, op, _, _, rest, _, _, _, sorts⟩ := run.2.2
  have opened := openPisAtFvars_append _ op (by rw [Nat.zero_add]; exact rest)
  have cr := (checkConstantVal_typeWF check).2.2.1
  rw [← I.entry_eq i j] at cr check opened
  rw [evalTele_congr_M a.normalize_agree _ _ (piBody_constsResolve _ cr)] at fields
  rw [← fields]
  have strip := stripPis_isSome_of_openPisAtFvars _ opened
  refine teleIn_of_domains (stripPis_piBody _ _ _ strip) fun k hk ys hy => ?_
  have all := fitsS_evalTele_append (stripPis_isSome_le (Nat.le_add_right _ _) strip)
      (pars.fitsS_iff.mpr hp) hy
  have ⟨d, hd, frame, ok, _, ev⟩ := openPisAtFvars_domain (checkConstantVal_closed check) wd.1 opened
    (Nat.add_lt_add_left hk _) all
  have ⟨fv, _, u, hf, _, inf, sort, le, _⟩ := sorts.2 k (by rw [← I.entry_eq i j]; exact hk)
  have len := Verify.openPisAtFvars_length _ op
  rw [List.getElem?_append_right (by rw [len]; omega), len, Nat.add_sub_cancel_left, hf,
    Option.some.injEq] at hd
  subst fv
  have small := eval_mem_univ_of_infer a.wf (harvestClaims (lim := lim) a.normalize a.normalize_offBase ψ) inf
      sort frame ok
  have eq : piDom k (piBody I.p.nP (I.entry i j).1.type) =
      piDom (I.p.nP + k) (I.entry i j).1.type := by
    unfold piDom
    rw [piBody_piBody (stripPis_isSome_le (Nat.add_le_add_left (Nat.le_of_lt hk) _) strip)]
  rw [← pushList_append, eq, ← ev]
  have bound : u.eval ψ ≤ I.height (I.p.lps.map ψ) := by
    rw [I.height_eq i ψ]
    exact Level.leq_sound (le data) ψ
  exact univ_mono bound _ small

end

end ConLeche.Model.IndSig
