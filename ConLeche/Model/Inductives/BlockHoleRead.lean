module

import ConLeche.Kernel.Inductives.Positivity
import ConLeche.Verify.InferLemmas
public import ConLeche.Verify.Inductives.ReplaceApps
public import ConLeche.Verify.Inductives.DirectGen
public section

/-!
# The walk's term and the concrete opening

Charter item 2: the clause's fields are "the interpretation of [the]
constructor types with holes at the block's members … ordinary open terms
(members abstracted to fvars)".  `nestPos` walks exactly those terms: the
stored constructor type, its parameters instantiated at the canonical
variables `0 ..< nP`, its members' WHOLE applications `T_m.{lps} p⃗`
replaced by the holes `nP ..< nP + k` (`nestCrest`), its fields opened
above the holes (`Kernel/Inductives/Positivity.lean`).

This file relates that walk to the CONCRETE opening the constructor
stage reads (parameters at `0 ..< nP`, fields at `nP ..< nP + nF`, no
holes).  The bridge is one Expr operation, `holeAbs`: the concrete term
with the fields moved `k` slots up (`Expr.shiftFromN`) and the members'
whole applications abstracted to the canonical holes (`replaceApps`,
`nestCanonSub`).  It commutes with opening a binder
(`holeAbs_instantiate1`), so the walk's telescope is the concrete one abstracted field by field, up to `fvar`
annotations (`Expr.ErasedEq`, which the reading ignores).
-/

namespace ConLeche.Model

open ConLeche (Env Expr Name Level ConstantInfo ConstantVal NestCtx instPisWith nestCanonSub)


/-! ## Constant replacement by variables commutes with opening -/

/-- **A variable replacement that only re-annotates is invisible to
erasure.** -/
theorem replaceFVars_erasedEq_idx {g : Nat → Option Expr}
    (hg : ∀ i a, g i = some a → ∃ ty, a = .fvar i ty) :
    ∀ e : Expr, Expr.ErasedEq (e.replaceFVars g) e := by
  intro e
  induction e with
  | fvar i ty _ =>
    simp only [Expr.replaceFVars]
    cases hgi : g i with
    | none => exact Expr.ErasedEq.rfl _
    | some a =>
      obtain ⟨ty', rfl⟩ := hg i a hgi
      rfl
  | app a x iha ihx => exact ⟨iha, ihx⟩
  | lam t b iht ihb => exact ⟨iht, ihb⟩
  | forallE t b iht ihb => exact ⟨iht, ihb⟩
  | letE t v b iht ihv ihb => exact ⟨iht, ihv, ihb⟩
  | proj s i x ih => exact ⟨rfl, rfl, ih⟩
  | bvar => exact Expr.ErasedEq.rfl _
  | sort => exact Expr.ErasedEq.rfl _
  | const => exact Expr.ErasedEq.rfl _
  | lit => exact Expr.ErasedEq.rfl _

/-! ### `shiftFromN`, structurally -/

theorem Expr.shiftFromN_forallE (p : Nat) :
    ∀ (n : Nat) (a b : Expr),
      Expr.shiftFromN p n (.forallE a b)
        = .forallE (Expr.shiftFromN p n a) (Expr.shiftFromN p n b)
  | 0, _, _ => rfl
  | n + 1, a, b => by
    show Expr.shiftFrom p (Expr.shiftFromN p n (.forallE a b)) = _
    rw [Expr.shiftFromN_forallE p n]; rfl

theorem Expr.shiftFromN_app (p : Nat) :
    ∀ (n : Nat) (a b : Expr),
      Expr.shiftFromN p n (.app a b) = .app (Expr.shiftFromN p n a) (Expr.shiftFromN p n b)
  | 0, _, _ => rfl
  | n + 1, a, b => by
    show Expr.shiftFrom p (Expr.shiftFromN p n (.app a b)) = _
    rw [Expr.shiftFromN_app p n]; rfl

theorem Expr.shiftFromN_mkAppN (p n : Nat) :
    ∀ (as : List Expr) (f : Expr),
      Expr.shiftFromN p n (Expr.mkAppN f as) = Expr.mkAppN (Expr.shiftFromN p n f)
        (as.map (Expr.shiftFromN p n))
  | [], _ => rfl
  | a :: as, f => by
    show Expr.shiftFromN p n (Expr.mkAppN (.app f a) as) = _
    rw [Expr.shiftFromN_mkAppN p n as, Expr.shiftFromN_app]
    rfl

theorem Expr.shiftFromN_const (p : Nat) :
    ∀ (n : Nat) (c : Name) (us : List Level), Expr.shiftFromN p n (.const c us) = .const c us
  | 0, _, _ => rfl
  | n + 1, c, us => by
    show Expr.shiftFrom p (Expr.shiftFromN p n (.const c us)) = _
    rw [Expr.shiftFromN_const p n]; rfl

/-- `shiftFrom`, iterated, commutes with opening at an `fvar` above the cut. -/
theorem Expr.shiftFromN_instantiate1 {p d : Nat} (hpd : p ≤ d) {ty : Expr} :
    ∀ (n : Nat) (e : Expr) (k : Nat),
      Expr.shiftFromN p n (e.instantiate1 (.fvar d ty) k) =
        (Expr.shiftFromN p n e).instantiate1 (.fvar (d + n) (Expr.shiftFromN p n ty)) k
  | 0, e, k => rfl
  | n + 1, e, k => by
    show Expr.shiftFrom p (Expr.shiftFromN p n (e.instantiate1 (.fvar d ty) k)) = _
    rw [Expr.shiftFromN_instantiate1 hpd n e k, Expr.shiftFrom_instantiate1 (by omega)]
    rfl

/-! ## The walk's term, from the concrete one -/

/-- **The member abstraction of a concretely opened term**: the fields
(variables at or above `nP`) moved above the `k` member holes, the
members' whole applications replaced by their canonical holes. -/
@[expose] def holeAbs (ctx : NestCtx) (e : Expr) : Expr :=
  (Expr.shiftFromN ctx.nP ctx.names.length e).replaceApps
    (nestCanonSub ctx.names (ctx.lps.map .param) ctx.nP) 0 ctx.nP

theorem nestCanonSub_closed {names : List Name} {us : List Level} {n : Nat} :
    ∀ c v h, nestCanonSub names us n c v = some h → h.looseBVarsBounded 0 = true := by
  intro c v h hs
  obtain ⟨m, -, -, -, rfl⟩ := ConLeche.nestCanonSub_some hs
  rfl

/-- **The member abstraction commutes with opening a field** — the
concrete field variable at `nP + j`, the walk's at `nP + k + j`. -/
theorem holeAbs_instantiate1 {ctx : NestCtx} {j : Nat} {ty : Expr} (e : Expr) (k : Nat) :
    holeAbs ctx (e.instantiate1 (.fvar (ctx.nP + j) ty) k)
      = (holeAbs ctx e).instantiate1
          (.fvar (ctx.nP + j + ctx.names.length) (Expr.shiftFromN ctx.nP ctx.names.length ty)) k := by
  unfold holeAbs
  rw [Expr.shiftFromN_instantiate1 (Nat.le_add_right _ _),
    Expr.replaceApps_instantiate1_fvar nestCanonSub_closed (by omega)]

/-! ### `holeAbs`, structurally -/

theorem holeAbs_forallE (ctx : NestCtx) (ty body : Expr) :
    holeAbs ctx (.forallE ty body) = .forallE (holeAbs ctx ty) (holeAbs ctx body) := by
  unfold holeAbs
  rw [Expr.shiftFromN_forallE]
  rfl

/-! ## The walk's opening IS the concrete one, abstracted -/

/-- **Opening the abstracted telescope** (or any term erasure-equal to
it) at the walk's depth gives, up to erasure, the abstracted body of the
concrete opening (the opened variables' annotations are the concrete
ones shifted, the abstraction does not descend into them). -/
theorem openPisAtFvars_holeAbs {ctx : NestCtx} :
    ∀ (n : Nat) {e : Expr} {j : Nat} {xs : List Expr} {rest : Expr} {e' : Expr},
      openPisAtFvars n e (ctx.nP + j) = some (xs, rest) → Expr.ErasedEq e' (holeAbs ctx e) →
      ∃ xs' rest', openPisAtFvars n e' (ctx.nP + ctx.names.length + j) = some (xs', rest') ∧
        Expr.ErasedEq rest' (holeAbs ctx rest)
  | 0, e, j, xs, rest, e', h, he => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, _, ⟨rfl, rfl⟩, he⟩
  | n + 1, e, j, xs, rest, e', h, he => by
    match e, h with
    | .forallE dom body, h =>
      simp only [openPisAtFvars] at h
      split at h
      · next fvs r hop =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [holeAbs_forallE] at he
        cases e' with
        | forallE dom' body' =>
          obtain ⟨-, hb⟩ := he
          have hop' : openPisAtFvars n (body.instantiate1 (.fvar (ctx.nP + j) dom))
              (ctx.nP + (j + 1)) = some (fvs, r) := by rw [← Nat.add_assoc]; exact hop
          have hb' : Expr.ErasedEq
              (body'.instantiate1 (.fvar (ctx.nP + ctx.names.length + j) dom') 0)
              (holeAbs ctx (body.instantiate1 (.fvar (ctx.nP + j) dom) 0)) := by
            rw [holeAbs_instantiate1 body 0]
            exact Expr.ErasedEq.instantiate1 (v := .fvar _ dom') (v' := .fvar _ _) hb
              (by show ctx.nP + ctx.names.length + j = ctx.nP + j + ctx.names.length; omega)
          obtain ⟨xs', rest', hop'', hr⟩ := openPisAtFvars_holeAbs n hop' hb'
          refine ⟨.fvar (ctx.nP + ctx.names.length + j) dom' :: xs', rest', ?_, hr⟩
          simp only [openPisAtFvars]
          rw [show ctx.nP + ctx.names.length + j + 1 = ctx.nP + ctx.names.length + (j + 1) by omega,
            hop'']
        | _ => simp [Expr.ErasedEq] at he
      · exact nomatch h

/-! ## A member applied: the hole applied -/

theorem findIdx?_beq_of_nodup {names : List Name} (hnd : names.Nodup) {t : Nat}
    (ht : t < names.length) : names.findIdx? (· == names.getD t .anonymous) = some t := by
  rw [List.findIdx?_eq_some_iff_getElem]
  refine ⟨ht, ?_, fun j hj => ?_⟩
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
  · simp only [beq_iff_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht,
      Option.getD_some]
    intro h
    exact (List.pairwise_iff_getElem.mp hnd) j t (by omega) ht hj h

/-- A constant applied to exactly the canonical parameter variables is a
placeholder spine. -/
theorem phApp?_mkAppN_params {b : Nat} {c : Name} {v : List Level} :
    ∀ (n : Nat) (args : List Expr), args.length = n →
      (∀ p x, args[p]? = some x → ∃ ty, x = Expr.fvar (b + p) ty) →
      (Expr.mkAppN (.const c v) args).phApp? b n = some (c, v)
  | 0, args, hl, _ => by
    obtain rfl := List.eq_nil_of_length_eq_zero hl
    rfl
  | n + 1, args, hl, hx => by
    rcases List.eq_nil_or_concat args with rfl | ⟨pre, y, rfl⟩
    · simp at hl
    · rw [List.concat_eq_append] at hl hx ⊢
      simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hl
      obtain ⟨ty, rfl⟩ := hx pre.length y (by simp)
      rw [Expr.mkAppN_append_one]
      simp only [Expr.phApp?, hl, ite_true]
      exact phApp?_mkAppN_params n pre hl fun p x hp =>
        hx p x (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hp).1]; exact hp)

/-- **The abstraction of a member applied to the parameters** is the
member's canonical hole, applied to the rest abstracted. -/
theorem holeAbs_memberApp {ctx : NestCtx} (hnd : ctx.names.Nodup) {t : Nat}
    (ht : t < ctx.names.length) {fvsP : List Expr} (hlen : fvsP.length = ctx.nP)
    (hvar : ∀ p x, fvsP[p]? = some x → ∃ ty, x = Expr.fvar p ty) (rest : List Expr) :
    holeAbs ctx (Expr.mkAppN (.const (ctx.names.getD t .anonymous) (ctx.lps.map .param))
        (fvsP ++ rest))
      = Expr.mkAppN (.fvar (ctx.nP + t) (.sort .zero)) (rest.map (holeAbs ctx)) := by
  unfold holeAbs
  rw [Expr.shiftFromN_mkAppN, Expr.shiftFromN_const, List.map_append]
  have hnm : nestCanonSub ctx.names (ctx.lps.map .param) ctx.nP (ctx.names.getD t .anonymous)
      (ctx.lps.map .param) = some (.fvar (ctx.nP + t) (.sort .zero)) := by
    simp only [ConLeche.nestCanonSub, beq_self_eq_true, ite_true, findIdx?_beq_of_nodup hnd ht,
      Option.map_some]
  rw [Expr.replaceApps_mkAppN_hit hnm (phApp?_mkAppN_params ctx.nP _ (by simp [hlen])
    (fun p x hx => ?_)), List.map_map]
  · rfl
  · rw [List.getElem?_map] at hx
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
    obtain ⟨ty, rfl⟩ := hvar p y hy
    have hp : p < ctx.nP := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hy).1
    obtain ⟨ty', h⟩ := Expr.shiftFromN_fvar ctx.nP ctx.names.length p ty
    rw [ite_eq_left hp] at h
    exact ⟨ty', by rw [h, Nat.zero_add]⟩

/-! ## Peeling a read Π-telescope along its opening -/

/-! ## The walk's own term: parameters at the former's variables -/

/-- A shift from `p` fixes a term whose variables lie below `p`. -/
theorem Expr.shiftFromN_eq_self_of_fvarsBelow {p : Nat} :
    ∀ (n : Nat) {e : Expr}, Expr.fvarsBelow p e → Expr.shiftFromN p n e = e
  | 0, _, _ => rfl
  | n + 1, e, h => by
    show Expr.shiftFrom p (Expr.shiftFromN p n e) = e
    rw [Expr.shiftFromN_eq_self_of_fvarsBelow n h, Expr.shiftFrom_eq_self h]

end ConLeche.Model
