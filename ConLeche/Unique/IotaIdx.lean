module

public import ConLeche.Unique.Iota
import ConLeche.Model.RuleEqsSound
import ConLeche.Model.Inductives.GenDeclRun
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.InstLevels
import ConLeche.Model.Inductives.BlockRead

public section

/-!
# A plain rule's indices, read through the constructor (task #643)

`iotaPartsAt` reads a rule's indices as the constructor type's conclusion arguments behind the
parameters, in the rule's bound-variable context (the parameters instantiated at the prefix's
first variables); the generator reads them off the class's constructor telescope `tyD` opened
at free variables past the prefix (`ctorRes`).  `ctorIdx_eval`: at a prefix spine and fields,
the two readings have one value.
-/

namespace ConLeche.Unique

open ConLeche.SetTheory ConLeche.Sem ConLeche.SetModel ConLeche.Model
open ConLeche (Expr Name Level ρ₀ σ₀)

universe u

variable {V : Type u} [SetTheory V] {M : Name → List Nat → V} {φ : Name → Nat}

/-- `piBody` past an instantiation is the instantiation, `n` binders deeper, of `piBody`. -/
theorem piBody_instantiateLift (vs : List Expr) : ∀ (n : Nat) (e : Expr) (d : Nat),
    (e.stripPis n).isSome = true →
    piBody n (e.instantiateLift vs d) = (piBody n e).instantiateLift vs (d + n)
  | 0, _, _, _ => rfl
  | n + 1, .forallE A B, d, h => by
    simp only [Expr.stripPis, Option.isSome_map] at h
    simp only [Expr.instantiateLift, piBody]
    rw [piBody_instantiateLift vs n B (d + 1) h, Nat.add_right_comm, Nat.add_assoc]
  | _ + 1, .bvar _, _, h | _ + 1, .fvar _ _, _, h | _ + 1, .sort _, _, h
  | _ + 1, .const _ _, _, h | _ + 1, .app _ _, _, h | _ + 1, .lam _ _, _, h
  | _ + 1, .letE _ _ _, _, h | _ + 1, .lit _, _, h | _ + 1, .proj _ _ _, _, h => by
    simp [Expr.stripPis] at h

/-- **A plain rule's indices are the generator's** (run-free): the indices `iotaPartsAt` reads
through the constructor `cvj` (closed, fvar-free, `cnP + nfields` binders, constant-headed
conclusion), at a prefix spine `xs` and fields `fs`, are the arguments behind the parameters of
the constructor's telescope `tyD` (`cvj`'s type at closed parameters `ds` whose values are
`xs.take cnP`) opened past the prefix. -/
theorem ctorIdx_eval {cvj : ConLeche.ConstantVal} {cnP mI rP : Nat} {rl : ConLeche.RecRule}
    {p : ConLeche.IotaParts} (hp : ConLeche.iotaPartsAt cvj cnP mI rP rl = some p)
    (hplain : rl.fire = .plain)
    (hT0 : cvj.type.looseBVarsBounded 0 = true) (hTf : cvj.type.hasFvar = false)
    (hs : (cvj.type.stripPis (cnP + rl.nfields)).isSome = true)
    (hch : ∃ I us, (piBody (cnP + rl.nfields) cvj.type).getAppFn = .const I us)
    {ds : List Expr} {tyD : Expr} (hD : ConLeche.instPisWith ds cvj.type = some tyD)
    (hdb : ∀ a ∈ ds, a.looseBVarsBounded 0 = true) (hdl : ds.length = cnP)
    (htyF : Expr.fvarsBelow rP tyD)
    {xs fs : List V} (hxl : xs.length = rP) (hfl : fs.length = rl.nfields)
    (hdv : ds.map (eval M φ (setFs σ₀ 0 xs) ρ₀) = xs.take cnP)
    {fvs : List Expr} {body : Expr}
    (hop : ConLeche.openPisAtFvars rl.nfields tyD rP = some (fvs, body)) :
    p.idx.map (eval M φ σ₀ (pushList (xs ++ fs) ρ₀)) =
      (body.getAppArgs.drop cnP).map (eval M φ (setFs σ₀ 0 (xs ++ fs)) ρ₀) := by
  -- the rule's reading
  have hp0 := hp
  unfold ConLeche.iotaPartsAt at hp0
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hp0
  obtain ⟨⟨pd, ctorBody⟩, hcb, ⟨fds, concl⟩, hfd, ⟨_, -, hpe⟩⟩ := hp0
  have hidx : p.idx = concl.getAppArgs.drop cnP := by rw [← hpe]
  have hlv : rl.ctorLevels cvj.levelParams = cvj.levelParams.map .param := by
    unfold ConLeche.RecRule.ctorLevels; rw [hplain]
  rw [hlv, Expr.instantiateLevelParams_self] at hcb
  obtain ⟨-, -, -, -, -, hpl', -, -⟩ := ConLeche.iotaPartsAt_inv hp
  have hip : rl.iotaParams rP cnP = (List.range (min cnP rP)).map fun i => .bvar (rP - 1 - i) := by
    unfold ConLeche.RecRule.iotaParams; rw [hplain]
  have hcr : cnP ≤ rP := by
    have := hpl'; rw [hip, List.length_map, List.length_range] at this; omega
  rw [hip, Nat.min_eq_left hcr] at hfd
  generalize hprs : ((List.range cnP).map fun i => Expr.bvar (rP - 1 - i)) = prs at hfd
  obtain ⟨hTeq, hpl⟩ := stripPis_eq_foldr cnP hcb
  obtain ⟨hfeq, hfl'⟩ := stripPis_eq_foldr rl.nfields hfd
  have hbs : (ctorBody.stripPis rl.nfields).isSome = true := by
    rw [hTeq, ← hpl, stripPis_foldr_add] at hs
    simpa using hs
  have hcB : piBody cnP cvj.type = ctorBody := by rw [hTeq, ← hpl, piBody_foldr]
  have hconcl : concl = (piBody (cnP + rl.nfields) cvj.type).instantiateLift prs.reverse
      rl.nfields := by
    have := piBody_instantiateLift prs.reverse rl.nfields ctorBody 0 hbs
    rw [Nat.zero_add] at this
    rw [piBody_add, hcB, ← this, hfeq, ← hfl', piBody_foldr]
  -- the generator's reading
  have hci := getAppArgs_instPisWith (M := M) (φ := φ) (setFs σ₀ 0 xs) ds rl.nfields hD hdb
    (by rw [hdl]; exact hs) (by rw [hdl]; exact hch)
  obtain ⟨hcT, hargsT⟩ := hci
  have ho := (getAppArgs_openPisAtFvars (M := M) (φ := φ) ρ₀ rl.nfields (setFs σ₀ 0 xs) hop
    htyF hcT).2 fs hfl
  rw [setFs_append, Nat.zero_add, hxl, List.map_drop, ho,
    hargsT ρ₀ fs hfl, hdv, hdl, hidx, hconcl,
    getAppArgs_instantiateLift _ _ _ hch, List.map_drop, List.map_map]
  congr 1
  refine List.map_congr_left fun a ha => ?_
  -- one argument
  obtain ⟨⟨ds', b⟩, hsb⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨hTb, hl'⟩ := stripPis_eq_foldr _ hsb
  have hpb : piBody (cnP + rl.nfields) cvj.type = b := by rw [hTb, ← hl', piBody_foldr]
  rw [hpb] at ha
  have hab : a.looseBVarsBounded (cnP + rl.nfields) := by
    have := looseBVarsBounded_foldr_body ds' (hTb ▸ hT0)
    rw [Nat.zero_add, hl'] at this
    exact looseBVarsBounded_getAppArgs this a ha
  have haf : Expr.fvarsBelow 0 a :=
    Expr.fvarsBelow_getAppArgs _ (fvarsBelow_zero_of_noFvar (hasFvar_foldr_body ds' (hTb ▸ hTf)))
      a ha
  simp only [Function.comp_apply]
  rw [eval_instantiateLift, eval_congr_σ (d := 0) (σ' := setFs σ₀ 0 xs)
    (fun _ h => absurd h (Nat.not_lt_zero _)) _ haf]
  refine eval_congr_ρ hab fun j hj => ?_
  have htk : (xs.take cnP).length = cnP := by simp; omega
  unfold ilV
  rw [pushList_append]
  by_cases h1 : j < rl.nfields
  · rw [ite_eq_left h1, pushList_lt fs _ j (by omega), pushList_lt fs _ j (by omega)]
  · have hk : j - rl.nfields < prs.reverse.length := by
      rw [List.length_reverse, ← hprs]; simp; omega
    rw [ite_eq_right h1, dite_eq_left hk, pushList_ge fs _ j (by omega), hfl]
    have e1 := pushList_rev (xs.take cnP) ρ₀ htk (cnP - 1 - (j - rl.nfields)) (by omega)
    rw [show cnP - 1 - (cnP - 1 - (j - rl.nfields)) = j - rl.nfields by omega] at e1
    rw [e1, List.getElem_take, List.getElem_reverse]
    simp only [← hprs, List.getElem_map, List.getElem_range, eval_bvar, List.length_map,
      List.length_range]
    rw [pushList_ge fs _ _ (by omega), hfl, Nat.add_sub_cancel,
      pushList_rev xs ρ₀ hxl _ (by omega)]
