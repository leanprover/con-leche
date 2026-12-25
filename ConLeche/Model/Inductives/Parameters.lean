module

public import ConLeche.Model.Inductives.Former
public import ConLeche.Model.Rules.OpenKit
public import ConLeche.Model.Harvest
import ConLeche.Model.Capstone
import ConLeche.Semantics.EvalGen
import ConLeche.Verify.Inductives.RunInversions

public section

/-!
# The members share their parameters

The block check compares each member's parameter domains with member 0's by definitional equality.
`common` turns this into equal parameter telescopes on values, through the definitional-equality
claims the model harvests (`teleEq_of_defEq_domains`).  `blockInstall` uses it for
`Positive.parameters`; the formers' types (`memberType`) and the constructors' parameters
(`Stored.domainsAt`) use it too.
-/

namespace ConLeche.Model

variable {lim : Nat}
open Model.Rules Sem SetModel SetTheory Tower

universe w

section
variable {V : Type w} {M : Name → List Nat → V} {ψ : Name → Nat} [SetTheory V]

/-- Two telescopes whose domains agree at every prefix fitting both are equal (`TeleEq`). -/
theorem teleEq_of_domains {n : Nat} {A B : Expr} {ρ : BVarIdx → V}
    (ha : (A.stripPis n).isSome = true) (hb : (B.stripPis n).isSome = true)
    (agree : ∀ i, i < n → ∀ xs : List V, FitsS (evalTele M ψ σ₀ i ρ A) xs →
      FitsS (evalTele M ψ σ₀ i ρ B) xs →
      eval M ψ σ₀ (pushList xs ρ) (piDom i A) = eval M ψ σ₀ (pushList xs ρ) (piDom i B)) :
    TeleEq (evalTele M ψ σ₀ n ρ A) (evalTele M ψ σ₀ n ρ B) := by
  induction n generalizing A B ρ with
  | zero => trivial
  | succ n ih =>
    obtain ⟨D, A, rfl, ta⟩ := stripPis_succ ha
    obtain ⟨E, B, rfl, tb⟩ := stripPis_succ hb
    have e : eval M ψ σ₀ ρ D = eval M ψ σ₀ ρ E := agree 0 (Nat.zero_lt_succ _) [] trivial trivial
    refine ⟨e, fun x hx => ih (ρ := push x ρ) ta tb fun i hi xs fa fb => ?_⟩
    exact agree _ (Nat.succ_lt_succ hi) (x :: xs)
      (FitsS_cons.mpr ⟨hx, fa⟩) (FitsS_cons.mpr ⟨e ▸ hx, fb⟩)

end

section
variable {V : Type w} {M : Name → List Nat → V} {ψ : Name → Nat} [SetTheory V]

/-- Domain `i` of a closed type opened at free variables is a well-denoted type whose value, at
a fitting prefix `xs`, is the type's domain `i` read under `xs`. -/
theorem openPisAtFvars_domain {n i : Nat} {cv : ConstantVal} {vs : List Expr} {body : Expr}
    (closed : cv.type.hasFvar = false ∧ cv.type.looseBVarsBounded 0 = true)
    (wd : WellDenoted M ψ σ₀ ρ₀ cv.type)
    (op : openPisAtFvars n cv.type 0 = some (vs, body))
    (hi : i < n) {xs : List V} (fit : FitsS (evalTele M ψ σ₀ i ρ₀ cv.type) xs) :
    ∃ d, vs[i]? = some (.fvar (0 + i) d) ∧ Frame i d ∧ FvarsOk M ψ (setFList σ₀ 0 xs) d ∧
      WellDenotedTy M ψ (setFList σ₀ 0 xs) ρ₀ d ∧
      eval M ψ (setFList σ₀ 0 xs) ρ₀ d = eval M ψ σ₀ (pushList xs ρ₀) (piDom i cv.type) := by
  have ⟨fv, bound⟩ := closed
  have ⟨_, D, B, h, hv⟩ := openPisAtFvars_dom n op i hi
  have strip := stripPis_isSome_of_openPisAtFvars _ op
  have hs := stripPis_mono strip hi
  have ⟨frame, ok, _, _, _, dom⟩ := openPisAtFvars_sem i xs σ₀ h (frame0_of_closed fv bound)
    (stripPis_isSome_of_openPisAtFvars _ h) fit.length_eq
    (fvarsOk_of_nil (Expr.fvarLeaves_eq_nil_of_not_hasFvar fv)) wd fit
  rw [Nat.zero_add] at frame
  have ⟨fr, _, _, _, sub, _⟩ := Rules.Frame.binder (Or.inr rfl) frame
  have ⟨val, den⟩ := dom hs D B rfl
  have ht := WD_piDom_of_fit i hs wd fit
  exact ⟨D, hv, fr, ok.of_subset sub, ⟨(den ρ₀).mpr ht.1, (val ρ₀).symm ▸ ht.2⟩, val ρ₀⟩

end

section
variable {V : Type w} {env : Env} {M : Name → List Nat → V} {ψ : Name → Nat} [SetTheory V]

/-- **Definitionally equal opened domains give equal telescopes**: for two closed, well-denoted
types whose first `n` domains, opened at free variables, are pairwise definitionally equal. -/
theorem teleEq_of_defEq_domains (claims : HarvestClaims lim env M ψ) {n : Nat} {a b : ConstantVal}
    (ca : a.type.hasFvar = false ∧ a.type.looseBVarsBounded 0 = true)
    (cb : b.type.hasFvar = false ∧ b.type.looseBVarsBounded 0 = true)
    (wa : WellDenoted M ψ σ₀ ρ₀ a.type) (wb : WellDenoted M ψ σ₀ ρ₀ b.type)
    {as bs : List Expr} {x y : Expr}
    (oa : openPisAtFvars n a.type 0 = some (as, x)) (ob : openPisAtFvars n b.type 0 = some (bs, y))
    (eq : ∀ i, i < n → ∃ u v, as[i]? = some u ∧ (bs.map Expr.fvarTypeD)[i]? = some v ∧
      isDefEqCore (.verified lim) false env (0 + i) u.fvarTypeD v = .ok true) :
    TeleEq (teleS M ψ n a.type) (teleS M ψ n b.type) := by
  apply teleEq_of_domains (stripPis_isSome_of_openPisAtFvars _ oa)
      (stripPis_isSome_of_openPisAtFvars _ ob)
  intro i hi xs fa fb
  have ⟨A, ha, ra, sa, da, va⟩ := openPisAtFvars_domain ca wa oa hi fa
  have ⟨B, hb, rb, sb, db, vb⟩ := openPisAtFvars_domain cb wb ob hi fb
  have ⟨u, v, hu, hv, h⟩ := eq i hi
  rw [ha, Option.some.injEq] at hu
  rw [List.getElem?_map, hb, Option.map_some, Option.some.injEq] at hv
  subst u v
  rw [Nat.zero_add] at h
  rw [← va, ← vb]
  exact (claims.defeq h).types ra rb sa sb da db

end

end ConLeche.Model

namespace ConLeche.Model.IndSig
open Model.Rules Sem SetModel SetTheory Tower

universe w
variable {V : Type w} [SetTheory V] {env env₂ : Env} {block : List ConstantInfo}
  {raw : BlockShape} {M : Name → List Nat → V} {ψ : Name → Nat}

variable (I : IndSig lim env block raw env₂) (m : EnvModel V env) (off : OffBase env m.M)
include off

/-- **Every member's parameter telescope is member 0's**, at every level list. -/
theorem common (i : Fin I.p.members.length) (ls : List Nat) :
    TeleEq (I.parameters m.M ls i) (I.parameters m.M ls 0) := by
  let base : Fin I.p.members.length := ⟨0, I.gen.hk⟩
  have ca := I.checkedMember i
  have cb := I.checkedMember base
  have wa := (checkedType m off ca (I.assign ls)).1
  have wb := (checkedType m off cb (I.assign ls)).1
  unfold parameters
  rw [I.member_eq i, show I.member 0 = _ from I.member_eq base]
  have ⟨a, rest, cv, u, cs, eq, shape, _, head, tail, agree⟩ := checkBlockInds_shape I.inds
  have formers := checkBlockInds_teles (p := {raw with members := I.ms}) eq head tail
  have names : I.p.formers = cv :: cs.map Prod.fst := by rw [shape]; exact formers.symm
  have hn : I.p.nP = raw.nP := by rw [shape]; rfl
  have row : ∀ j : Fin I.p.members.length, (cv :: cs.map Prod.fst)[j.val]? =
      some I.p.members[j.val].cvT := by
    intro j
    rw [← names, BlockShape.formers, List.getElem?_map, List.getElem?_eq_getElem j.isLt]; rfl
  have he : cv = I.p.members[base.val].cvT := Option.some.inj (row base)
  subst cv
  have hi := row i
  by_cases e : i.val = 0
  · have h : i = base := Fin.ext e
    rw [h]
    exact TeleEq.refl _
  · have ⟨k, e⟩ := Nat.exists_eq_succ_of_ne_zero e
    have h := (congrArg (fun j => (I.p.members[base.val].cvT :: cs.map Prod.fst)[j]?) e.symm).trans hi
    rw [List.getElem?_cons_succ, List.getElem?_map, Option.map_eq_some_iff] at h
    have ⟨p, hp, he⟩ := h
    have ⟨_, _, _, _, _, ob, oa, _, doms⟩ := checkBlockAgree_inv agree p (List.mem_of_getElem? hp)
    rw [he] at oa
    rw [hn]
    exact teleEq_of_defEq_domains (harvestClaims (lim := lim) m off _) (checkConstantVal_closed ca)
        (checkConstantVal_closed cb) wa wb oa ob
      (checkBlockDomsAt_inv doms)

end ConLeche.Model.IndSig
