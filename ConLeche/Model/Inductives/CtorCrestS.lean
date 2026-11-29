module

public import ConLeche.Model.Env.CanonCrestS
import ConLeche.Model.Inductives.BlockReadS
public import ConLeche.Semantics.EvalKit
public import ConLeche.Kernel.Inductives.Positivity

public section

/-!
# A recorded constructor's stored type, read at the real model (task NOTERM, wave B, L5 Gen bulk)

`LfpCtorReadsS` reads a recorded constructor through its canonical crest (`nestCanonCrest`:
every member application to the canonical parameters replaced by its hole), at a hole frame.
At the CARRIER's holes the crest is the stored type itself, read at the real model: a hole at
the carrier is its former applied to the parameters (`holes_carrier_getD`), and the whole
application replacement keeps the value wherever each hole's value is the application it
replaces (`eval_replaceApps`).  This is the value-level home of the old `instCtor_open`
(`ContInst`'s `instTau`):

* `eval_phApp`, `eval_replaceApps`, `evalTele_replaceApps`, `piBody_replaceApps` — the
  replacement on values;
* `piBody_instantiate1`, `evalTele_instPisWith` — a telescope instantiated at closed arguments
  (`instPisWith`) is the telescope past them read under their values;
* `evalTele_fvar_irrel`, `evalTele_instLevels_assign` — a closed telescope reads no free
  variable, and level instantiation is a level assignment;
* `holes_carrier_getD` — the carrier's holes are the formers at the parameters;
* `ctor_reads_carrier` — **the key reading**: the stored constructor type, past its parameters
  at fitting values `ps`, has the clause's fields at the carrier's holes, and its body at fitting
  fields is the former applied to `ps` and the result indices.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS TeleEq)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal instPisWith nestPhs nestCanonSub
  nestCanonCrest BVarIdx push ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V] {M : Name → List Nat → V} {φ : Name → Nat}

/-! ## 1. The whole-application replacement on values -/

/-- **A whole application of a constant to the variables `b, …, b + n - 1`** reads as the
constant's value applied to theirs. -/
theorem eval_phApp {σ : Nat → V} {b : Nat} : ∀ (n : Nat) {e : Expr} {c : Name} {us : List Level},
    e.phApp? b n = some (c, us) → ∀ ρ : BVarIdx → V,
      eval M φ σ ρ e = appList (M c (us.map (Level.eval φ))) ((List.range n).map fun i => σ (b + i))
  | 0, e, c, us, h, ρ => by
    cases e <;> simp [Expr.phApp?] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | n + 1, e, c, us, h, ρ => by
    cases e with
    | app f x =>
      cases x with
      | fvar j ty =>
        simp only [Expr.phApp?] at h
        by_cases hj : j = b + n
        · rw [ite_eq_left hj] at h
          rw [eval_app, eval_phApp n h ρ, eval_fvar, List.range_succ, List.map_append,
            appList_append, hj]
          rfl
        · rw [ite_eq_right hj] at h; exact nomatch h
      | _ => simp [Expr.phApp?] at h
    | _ => simp [Expr.phApp?] at h

/-- **The whole-application replacement keeps the value** where every replacing term's value is
the application it replaces. -/
theorem eval_replaceApps {σ : Nat → V} {f : Name → List Level → Option Expr} {b n : Nat}
    (hf : ∀ c us h, f c us = some h → ∀ ρ : BVarIdx → V,
      eval M φ σ ρ h = appList (M c (us.map (Level.eval φ))) ((List.range n).map fun i => σ (b + i))) :
    ∀ (e : Expr) (ρ : BVarIdx → V), eval M φ σ ρ (e.replaceApps f b n) = eval M φ σ ρ e
  | .app a x, ρ => by
    rw [Expr.replaceApps]
    cases hh : (Expr.app a x).appHole? f b n with
    | none =>
      rw [Option.getD_none, eval_app, eval_app, eval_replaceApps hf a ρ, eval_replaceApps hf x ρ]
    | some h =>
      rw [Option.getD_some]
      simp only [Expr.appHole?, Option.bind_eq_some_iff] at hh
      obtain ⟨⟨c, us⟩, hp, hfc⟩ := hh
      rw [hf c us h hfc ρ, eval_phApp n hp ρ]
  | .const c us, ρ => by
    rw [Expr.replaceApps]
    cases hh : (Expr.const c us).appHole? f b n with
    | none => rfl
    | some h =>
      rw [Option.getD_some]
      simp only [Expr.appHole?, Option.bind_eq_some_iff] at hh
      obtain ⟨⟨c', us'⟩, hp, hfc⟩ := hh
      rw [hf c' us' h hfc ρ, eval_phApp n hp ρ]
  | .lam t body, ρ => by
    rw [Expr.replaceApps, eval_lam, eval_lam, eval_replaceApps hf t ρ]
    congr 1; funext x; exact eval_replaceApps hf body _
  | .forallE t body, ρ => by
    rw [Expr.replaceApps, eval_forallE, eval_forallE, eval_replaceApps hf t ρ]
    congr 1; funext x; exact eval_replaceApps hf body _
  | .letE t v body, ρ => by
    rw [Expr.replaceApps, eval_letE, eval_letE, eval_replaceApps hf v ρ,
      eval_replaceApps hf body _]
  | .proj s i x, ρ => by
    rw [Expr.replaceApps, eval_proj, eval_proj, eval_replaceApps hf x ρ]
  | .bvar _, _ | .fvar _ _, _ | .sort _, _ | .lit _, _ => by rw [Expr.replaceApps]

omit [SetTheory V] in
/-- The replacement keeps a non-`∀` a non-`∀`. -/
theorem replaceApps_forallE_iff {f : Name → List Level → Option Expr} {b n : Nat} {e : Expr}
    (hf : ∀ c us h, f c us = some h → ∀ t B, h ≠ .forallE t B) :
    (∀ t B, e ≠ .forallE t B) → ∀ t B, e.replaceApps f b n ≠ .forallE t B := by
  intro he t B
  cases e with
  | forallE t' B' => exact absurd rfl (he t' B')
  | app a x =>
    rw [Expr.replaceApps]
    cases hh : (Expr.app a x).appHole? f b n with
    | none => simp
    | some h =>
      simp only [Expr.appHole?, Option.bind_eq_some_iff] at hh
      obtain ⟨⟨c, us⟩, -, hfc⟩ := hh
      exact hf c us h hfc t B
  | const c us =>
    rw [Expr.replaceApps]
    cases hh : (Expr.const c us).appHole? f b n with
    | none => simp
    | some h =>
      simp only [Expr.appHole?, Option.bind_eq_some_iff] at hh
      obtain ⟨⟨c, us⟩, -, hfc⟩ := hh
      exact hf c us h hfc t B
  | _ => simp [Expr.replaceApps]

omit [SetTheory V] in
theorem piBody_succ_of_not_forallE {k : Nat} {e : Expr} (he : ∀ t B, e ≠ .forallE t B) :
    piBody (k + 1) e = e := by
  cases e with
  | forallE t B => exact absurd rfl (he t B)
  | _ => rfl

theorem evalTele_succ_of_not_forallE {σ : Nat → V} {k : Nat} {ρ : BVarIdx → V} {e : Expr}
    (he : ∀ t B, e ≠ .forallE t B) :
    evalTele M φ σ (k + 1) ρ e = .cons empty fun _ => evalTele M φ σ k ρ (.bvar 0) := by
  cases e with
  | forallE t B => exact absurd rfl (he t B)
  | _ => rfl

/-- **The replacement keeps the value telescope.** -/
theorem evalTele_replaceApps {σ : Nat → V} {f : Name → List Level → Option Expr} {b n : Nat}
    (hf : ∀ c us h, f c us = some h → ∀ ρ : BVarIdx → V,
      eval M φ σ ρ h = appList (M c (us.map (Level.eval φ))) ((List.range n).map fun i => σ (b + i)))
    (hnf : ∀ c us h, f c us = some h → ∀ t B, h ≠ .forallE t B) :
    ∀ (k : Nat) (e : Expr) (ρ : BVarIdx → V),
      evalTele M φ σ k ρ (e.replaceApps f b n) = evalTele M φ σ k ρ e
  | 0, _, _ => rfl
  | k + 1, e, ρ => by
    cases e with
    | forallE t B =>
      rw [Expr.replaceApps]
      simp only [evalTele]
      rw [eval_replaceApps hf t ρ]
      congr 1; funext a
      exact evalTele_replaceApps hf hnf k B (push a ρ)
    | _ =>
      rw [evalTele_succ_of_not_forallE (replaceApps_forallE_iff hnf (fun _ _ h => by cases h)),
        evalTele_succ_of_not_forallE (fun _ _ h => by cases h)]

omit [SetTheory V] in
/-- **The replacement commutes with the telescope's body.** -/
theorem piBody_replaceApps {f : Name → List Level → Option Expr} {b n : Nat}
    (hnf : ∀ c us h, f c us = some h → ∀ t B, h ≠ .forallE t B) :
    ∀ (k : Nat) (e : Expr), piBody k (e.replaceApps f b n) = (piBody k e).replaceApps f b n
  | 0, _ => rfl
  | k + 1, e => by
    cases e with
    | forallE t B => rw [Expr.replaceApps]; exact piBody_replaceApps hnf k B
    | _ =>
      rw [piBody_succ_of_not_forallE (replaceApps_forallE_iff hnf (fun _ _ h => by cases h)),
        piBody_succ_of_not_forallE (fun _ _ h => by cases h)]

/-! ## 2. Telescopes instantiated at closed arguments -/

omit [SetTheory V] in
/-- Instantiating under a telescope's binders. -/
theorem piBody_instantiate1 (a : Expr) :
    ∀ (k : Nat) {B : Expr} (j : Nat), (B.stripPis k).isSome = true →
      piBody k (B.instantiate1 a j) = (piBody k B).instantiate1 a (j + k)
  | 0, _, _, _ => rfl
  | k + 1, .forallE t B, j, h => by
    simp only [Expr.stripPis, Option.isSome_map] at h
    simp only [Expr.instantiate1, piBody]
    rw [piBody_instantiate1 a k (j + 1) h, Nat.add_right_comm, Nat.add_assoc]
  | k + 1, .bvar _, _, h | k + 1, .fvar _ _, _, h | k + 1, .sort _, _, h
  | k + 1, .const _ _, _, h | k + 1, .app _ _, _, h | k + 1, .lam _ _, _, h
  | k + 1, .letE _ _ _, _, h | k + 1, .lit _, _, h | k + 1, .proj _ _ _, _, h => by
    simp [Expr.stripPis] at h

/-- **A telescope instantiated at closed arguments** (`instPisWith`) is the telescope past
them, read under their values: its shape, its value telescope and its body. -/
theorem evalTele_instPisWith {σ : Nat → V} :
    ∀ (args : List Expr) {ty r : Expr} (n : Nat) (ρ : BVarIdx → V),
      (∀ a ∈ args, a.looseBVarsBounded 0 = true) →
      (ty.stripPis (args.length + n)).isSome = true → instPisWith args ty = some r →
      (r.stripPis n).isSome = true ∧
      evalTele M φ σ n ρ r =
        evalTele M φ σ n (pushList (args.map (eval M φ σ ρ)) ρ) (piBody args.length ty) ∧
      ∀ xs : List V, xs.length = n →
        eval M φ σ (pushList xs ρ) (piBody n r) =
          eval M φ σ (pushList xs (pushList (args.map (eval M φ σ ρ)) ρ))
            (piBody n (piBody args.length ty))
  | [], ty, r, n, ρ, _, hs, h => by
    simp only [instPisWith, Option.some.injEq] at h
    subst h
    exact ⟨by simpa using hs, rfl, fun _ _ => rfl⟩
  | a :: as, .forallE dom body, r, n, ρ, hargs, hs, h => by
    have ha := hargs a List.mem_cons_self
    have has : ∀ x ∈ as, x.looseBVarsBounded 0 = true :=
      fun x hx => hargs x (List.mem_cons_of_mem _ hx)
    simp only [instPisWith] at h
    have hs' : (body.stripPis (as.length + n)).isSome = true := by
      simp only [List.length_cons, show as.length + 1 + n = (as.length + n) + 1 by omega,
        Expr.stripPis, Option.isSome_map] at hs
      exact hs
    obtain ⟨hsI, -, -⟩ := evalTele_instantiate1 (M := M) (φ := φ) (σ := σ) ha
      (as.length + n) body 0 ρ hs'
    obtain ⟨hr, htele, hbody⟩ := evalTele_instPisWith as n ρ has hsI h
    obtain ⟨hsL, hsN⟩ := ConLeche.Model.stripPis_add_isSome as.length n hs'
    have hpi := piBody_instantiate1 a as.length 0 hsL
    rw [Nat.zero_add] at hpi
    obtain ⟨-, htele2, hbody2⟩ := evalTele_instantiate1 (M := M) (φ := φ) (σ := σ) ha n
      (piBody as.length body) as.length (pushList (as.map (eval M φ σ ρ)) ρ) hsN
    have hva : eval M φ σ (pushList (as.map (eval M φ σ ρ)) ρ) a = eval M φ σ ρ a :=
      eval_closed ha _ _
    have hpush : instE as.length (eval M φ σ ρ a) (pushList (as.map (eval M φ σ ρ)) ρ) =
        pushList (as.map (eval M φ σ ρ)) (push (eval M φ σ ρ a) ρ) := by
      rw [← instE_zero, pushList_instE, List.length_map, Nat.zero_add]
    refine ⟨hr, ?_, fun xs hxs => ?_⟩
    · rw [htele, hpi, htele2, hva, hpush]
      rfl
    · rw [hbody xs hxs, hpi, hbody2 xs hxs, hva, hpush]
      rfl
  | _ :: _, .bvar _, _, _, _, _, _, h | _ :: _, .fvar _ _, _, _, _, _, _, h
  | _ :: _, .sort _, _, _, _, _, _, h | _ :: _, .const _ _, _, _, _, _, _, h
  | _ :: _, .app _ _, _, _, _, _, _, h | _ :: _, .lam _ _, _, _, _, _, _, h
  | _ :: _, .letE _ _ _, _, _, _, _, _, h | _ :: _, .lit _, _, _, _, _, _, h
  | _ :: _, .proj _ _ _, _, _, _, _, _, h => by simp [instPisWith] at h

/-! ## 3. Closed telescopes, level instantiation -/

/-- **A closed term's value telescope reads no free variable.** -/
theorem evalTele_fvar_irrel (σ σ' : Nat → V) :
    ∀ (n : Nat) (ρ : BVarIdx → V) {e : Expr}, e.hasFvar = false →
      evalTele M φ σ n ρ e = evalTele M φ σ' n ρ e
  | 0, _, _, _ => rfl
  | n + 1, ρ, .forallE A B, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [evalTele]
    rw [eval_fvar_irrel h.1 σ σ' ρ]
    congr 1; funext a
    exact evalTele_fvar_irrel σ σ' n (push a ρ) h.2
  | n + 1, ρ, .bvar _, _ | n + 1, ρ, .fvar _ _, _ | n + 1, ρ, .sort _, _
  | n + 1, ρ, .const _ _, _ | n + 1, ρ, .app _ _, _ | n + 1, ρ, .lam _ _, _
  | n + 1, ρ, .letE _ _ _, _ | n + 1, ρ, .lit _, _ | n + 1, ρ, .proj _ _ _, _ => by
    simp only [evalTele]
    congr 1; funext _
    exact evalTele_fvar_irrel σ σ' n ρ (e := .bvar 0) rfl

/-- **Level instantiation of a value telescope is a level assignment.** -/
theorem evalTele_instLevels_assign {σ : Nat → V} {ps : List Name} {us : List Level}
    (hlen : us.length = ps.length) :
    ∀ (n : Nat) (ρ : BVarIdx → V) {e : Expr}, e.allLevelParamsDefined ps = true →
      evalTele M φ σ n ρ (e.instantiateLevelParams ps us) =
        evalTele M (Level.assign ps (us.map (Level.eval φ))) σ n ρ e
  | 0, _, _, _ => rfl
  | n + 1, ρ, .forallE A B, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [Expr.instantiateLevelParams, evalTele]
    rw [eval_instLevels_assign hlen h.1 ρ]
    congr 1; funext a
    exact evalTele_instLevels_assign hlen n (push a ρ) h.2
  | n + 1, ρ, .bvar _, _ | n + 1, ρ, .fvar _ _, _ | n + 1, ρ, .sort _, _
  | n + 1, ρ, .const _ _, _ | n + 1, ρ, .app _ _, _ | n + 1, ρ, .lam _ _, _
  | n + 1, ρ, .letE _ _ _, _ | n + 1, ρ, .lit _, _ | n + 1, ρ, .proj _ _ _, _ => by
    simp only [Expr.instantiateLevelParams, evalTele]
    congr 1; funext _
    exact evalTele_instLevels_assign hlen n ρ (e := .bvar 0) rfl

/-! ## 4. The crest at the carrier's holes -/

omit [SetTheory V] in
/-- A closed term's telescope body is closed. -/
theorem hasFvar_piBody : ∀ (n : Nat) {e : Expr}, e.hasFvar = false → (piBody n e).hasFvar = false
  | 0, _, h => h
  | n + 1, .forallE _ B, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    exact hasFvar_piBody n h.2
  | n + 1, .bvar _, h | n + 1, .fvar _ _, h | n + 1, .sort _, h | n + 1, .const _ _, h
  | n + 1, .app _ _, h | n + 1, .lam _ _, h | n + 1, .letE _ _ _, h | n + 1, .lit _, h
  | n + 1, .proj _ _ _, h => h

omit [SetTheory V] in
theorem map_eval_param (ψ : Name → Nat) (ps : List Name) :
    (ps.map Level.param).map (Level.eval ψ) = ps.map ψ := by
  simp [List.map_map, Function.comp_def, Level.eval]

/-- **The carrier's holes are the formers at the parameters**: at fitting parameters, member
`mm`'s hole at the carrier is its former applied to them (`leaf`, η). -/
theorem holes_carrier_getD {env : Env} (m : EnvModelS V env) {D : LfpDatumS V}
    (hD : D ∈ m.lfpBlocks) {ψ : Name → Nat} {ps : List V} (hp : FitsS (D.params ψ) ps)
    {mm : Nat} (hmm : mm < D.k) :
    (D.holes ψ ps (D.carrier ψ ps)).getD mm empty =
      appList (m.M (D.member mm) (D.lps.map ψ)) ps := by
  have hcl := (m.lfp_ok D hD).1
  have hpars : FitsS (D.pars mm ψ) ps := (hcl.parsFit mm hmm ψ ps).mpr hp
  have hmem := appList_mem _ (m.member_mem_tower hD hmm ψ) hpars
  rw [LfpDatumS.holes, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hmm, Option.map_some, Option.getD_some, LfpDatumS.holeVal,
    ← lamTele_eta _ hmem fun _ _ => IsTy_univ _]
  refine lamTele_congr _ fun is his => ?_
  rw [← appList_append, hcl.leaf mm hmm ψ ps is hp his]

/-- The carrier's holes lie in their hole types. -/
theorem holes_carrier_mem {env : Env} (m : EnvModelS V env) {D : LfpDatumS V}
    (hD : D ∈ m.lfpBlocks) {ψ : Name → Nat} {ps : List V} (hp : FitsS (D.params ψ) ps)
    {mm : Nat} (hmm : mm < D.k) :
    (D.holes ψ ps (D.carrier ψ ps)).getD mm empty ∈ˢ
      piTele (D.ids mm ψ ps) fun _ => (univ (D.w ψ) : V) := by
  have hcl := (m.lfp_ok D hD).1
  rw [holes_carrier_getD m hD hp hmm]
  exact appList_mem _ (m.member_mem_tower hD hmm ψ) ((hcl.parsFit mm hmm ψ ps).mpr hp)

/-- **The key reading** (the old `instCtor_open`): constructor `j` of member `c` of a recorded
clause, its stored type past its `nP` parameters read at the REAL model at fitting parameter
values `ps`, has the clause's fields at the carrier's holes, and its body at fitting fields is
the member's former applied to `ps` and the result indices — through the crest
(`LfpCtorReadsS`), which at the carrier's holes reads as the stored type
(`holes_carrier_getD`, `eval_replaceApps`). -/
theorem ctor_reads_carrier {env : Env} (m : EnvModelS V env) {D : LfpDatumS V}
    (hD : D ∈ m.lfpBlocks) {c j : Nat} (hc : c < D.k) (hj : j < D.nctors c)
    {cv : ConstantVal} {iT : Name}
    (hf : env.find? (D.ctorName c j) = some (.ctorInfo cv D.nP (D.nF c j) iT))
    (hs : (cv.type.stripPis (D.nP + D.nF c j)).isSome = true)
    {ψ : Name → Nat} {ps : List V} (hp : FitsS (D.params ψ) ps) (σ : Nat → V) :
    TeleEq (evalTele m.M ψ σ (D.nF c j) (pushList ps ρ₀) (piBody D.nP cv.type))
        (D.fields ψ c j ps (D.holes ψ ps (D.carrier ψ ps))) ∧
      ∀ fs : List V, FitsS (D.fields ψ c j ps (D.holes ψ ps (D.carrier ψ ps))) fs →
        eval m.M ψ σ (pushList fs (pushList ps ρ₀)) (piBody (D.nF c j) (piBody D.nP cv.type)) =
          appList (m.M (D.member c) (D.lps.map ψ))
            (ps ++ D.resIdx ψ c j ps (D.holes ψ ps (D.carrier ψ ps)) fs) := by
  obtain ⟨hnk, hrdC⟩ := (m.lfp_ok D hD).2.2.2.1
  obtain ⟨cv', iT', hf', hfv, hlps, -, A, hA, -, -, -, hread⟩ := hrdC c hc j hj
  rw [hf] at hf'
  obtain rfl : cv = cv' := by injection hf' with h; injection h
  have hpl : ps.length = D.nP := hp.length_eq
  obtain ⟨H, hH⟩ : ∃ H, H = D.holes ψ ps (D.carrier ψ ps) := ⟨_, rfl⟩
  rw [← hH]
  have hHl : H.length = D.k := by simp [hH, LfpDatumS.holes]
  obtain ⟨hT, hB⟩ := hread ψ ps H hp hHl fun mm hmm => hH ▸ holes_carrier_mem m hD hp hmm
  -- the crest is the replaced instantiation at the canonical parameters
  unfold nestCanonCrest at hA
  obtain ⟨E, hE, rfl⟩ := Option.map_eq_some_iff.mp hA
  have hphs : ∀ a ∈ nestPhs D.nP, a.looseBVarsBounded 0 = true := by
    intro a ha
    simp only [nestPhs, List.mem_map, List.mem_range] at ha
    obtain ⟨i, -, rfl⟩ := ha
    rfl
  have hlen : (nestPhs D.nP).length = D.nP := by simp [nestPhs]
  have hs' : (cv.type.stripPis ((nestPhs D.nP).length + D.nF c j)).isSome = true := by
    rw [hlen]; exact hs
  have hvals : (nestPhs D.nP).map (eval m.M ψ (crestVal ps H) ρ₀) = ps := by
    apply List.ext_getElem (by simp [nestPhs, hpl])
    intro i h1 h2
    simp only [nestPhs, List.map_map, List.getElem_map, List.getElem_range, Function.comp_def,
      eval_fvar, crestVal]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h2, List.getElem?_eq_getElem h2,
      Option.getD_some]
  have hsub : ∀ c' us' h, nestCanonSub D.names (cv.levelParams.map .param) D.nP c' us' = some h →
      ∀ ρ : BVarIdx → V, eval m.M ψ (crestVal ps H) ρ h =
        appList (m.M c' (us'.map (Level.eval ψ)))
          ((List.range D.nP).map fun i => crestVal ps H (0 + i)) := by
    intro c' us' h hh ρ
    simp only [nestCanonSub] at hh
    split at hh
    · rename_i hus
      obtain ⟨mm, hmm, rfl⟩ := Option.map_eq_some_iff.mp hh
      obtain ⟨hml, hpm, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hmm
      have hmk : mm < D.k := by rw [← hnk]; exact hml
      have hc' : D.member mm = c' := by
        simp only [beq_iff_eq] at hpm
        rw [LfpDatumS.member, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hml,
          Option.getD_some, hpm]
      have hus' : us' = cv.levelParams.map .param := beq_iff_eq.mp hus
      have hr : (List.range D.nP).map (fun i => crestVal ps H (0 + i)) = ps := by
        apply List.ext_getElem (by simp [hpl])
        intro i h1 h2
        simp only [List.getElem_map, List.getElem_range, Nat.zero_add, crestVal]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h2,
          List.getElem?_eq_getElem h2, Option.getD_some]
      rw [eval_fvar, hr, hus', map_eval_param, hlps, ← hc', ← holes_carrier_getD m hD hp hmk, ← hH]
      simp only [crestVal]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hpl,
        Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
    · exact nomatch hh
  have hnf : ∀ c' us' h, nestCanonSub D.names (cv.levelParams.map .param) D.nP c' us' = some h →
      ∀ t B, h ≠ .forallE t B := by
    intro c' us' h hh t B
    simp only [nestCanonSub] at hh
    split at hh
    · obtain ⟨mm, -, rfl⟩ := Option.map_eq_some_iff.mp hh
      exact fun h => nomatch h
    · exact nomatch hh
  obtain ⟨-, hTE, hBE⟩ := evalTele_instPisWith (M := m.M) (φ := ψ) (σ := crestVal ps H)
    (nestPhs D.nP) (D.nF c j) ρ₀ hphs hs' hE
  rw [hvals, hlen] at hTE hBE
  have hcl : (piBody D.nP cv.type).hasFvar = false := hasFvar_piBody _ hfv
  refine ⟨?_, fun fs hfs => ?_⟩
  · rw [evalTele_fvar_irrel σ (crestVal ps H) _ _ hcl, ← hTE,
      ← evalTele_replaceApps hsub hnf]
    exact hT
  · have hcl2 : (piBody (D.nF c j) (piBody D.nP cv.type)).hasFvar = false :=
      hasFvar_piBody _ hcl
    rw [eval_fvar_irrel hcl2 σ (crestVal ps H), ← hBE fs hfs.length_eq,
      ← eval_replaceApps hsub, ← piBody_replaceApps hnf, (hB fs hfs),
      hH, holes_carrier_getD m hD hp hc, ← appList_append]

end ConLeche.Model
