module

public import ConLeche.Semantics.EvalLift
public import ConLeche.Model.Inductives.StructTowerS
public import ConLeche.Model.Inductives.BlockReadS
public import ConLeche.Kernel.Inductives.StructParts

public section

/-!
# A structure's projection bodies read on values (task NOTERM, L5 Struct)

The value half of `Model/Inductives/StructEntryKit.lean`'s `bodyFrames` and of the body frames
`stageFixTable` builds, without `Term`.  The checker stores field `i`'s projection body as the
constructor type's `i`-th field domain with the parameters at the bound variables below the
subject and every earlier field `j` at the subject's projection `.proj T j (bvar 0)`
(`structProjBodies`, one `instantiateLift`).  On values (`eval_structProjBody`): the body read
under the parameters `ts` and the subject `x` is the field domain read under the parameters and
the subject's earlier fields `field (j + 1) x`, and it is graded exactly where that domain is,
once the earlier projections' pair chains are (`FieldOk`).

At a fit of the constructor's telescope whose fields are the subject's (`structProjBody_pos`):
the body is a graded type holding the field — the typing law's `hpos` premise
(`StructFamS.typing`, `towerEntryLawS_of`) at the tagged tuple of a field fit.

The value telescope's domains at a fit (`evalTele_fit_dom`) are here too.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower
open ConLeche (Expr Name Level field structProjArgP structProjPs structProjBodiesGo
  structProjBodies ρ₀)

universe w

variable {V : Type w} [SetTheory V] {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V}

/-! ## The telescope's domains at a fit -/

/-- **At a fit of a graded telescope, each value lies in its domain**, read under the earlier
values, a graded type. -/
theorem evalTele_fit_dom : ∀ (n : Nat) {e : Expr} {ρ : Nat → V} {as : List V},
    WellDenoted M φ σ ρ e → FitsS (evalTele M φ σ n ρ e) as → ∀ k, k < n →
      WellDenotedTy M φ σ (pushList (as.take k) ρ) (piDom k e) ∧
        as.getD k empty ∈ˢ eval M φ σ (pushList (as.take k) ρ) (piDom k e)
  | 0, _, _, _, _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | n + 1, .forallE A B, ρ, a :: as, hwd, hfit, k, hk => by
    rw [WD_forallE] at hwd
    obtain ⟨ha, hfit'⟩ := hfit
    cases k with
    | zero => exact ⟨⟨hwd.1, hwd.2.1⟩, ha⟩
    | succ k =>
      exact evalTele_fit_dom n (hwd.2.2.1 a ha) hfit' k (by omega)
  | n + 1, .forallE _ _, _, [], _, hfit, _, _ => hfit.elim
  | _ + 1, .bvar _, _, _ :: _, _, hfit, _, _ | _ + 1, .fvar _ _, _, _ :: _, _, hfit, _, _
  | _ + 1, .sort _, _, _ :: _, _, hfit, _, _ | _ + 1, .const _ _, _, _ :: _, _, hfit, _, _
  | _ + 1, .app _ _, _, _ :: _, _, hfit, _, _ | _ + 1, .lam _ _, _, _ :: _, _, hfit, _, _
  | _ + 1, .letE _ _ _, _, _ :: _, _, hfit, _, _ | _ + 1, .lit _, _, _ :: _, _, hfit, _, _
  | _ + 1, .proj _ _ _, _, _ :: _, _, hfit, _, _ => absurd hfit.1 (not_mem_empty _)
  | _ + 1, .bvar _, _, [], _, hfit, _, _ | _ + 1, .fvar _ _, _, [], _, hfit, _, _
  | _ + 1, .sort _, _, [], _, hfit, _, _ | _ + 1, .const _ _, _, [], _, hfit, _, _
  | _ + 1, .app _ _, _, [], _, hfit, _, _ | _ + 1, .lam _ _, _, [], _, hfit, _, _
  | _ + 1, .letE _ _ _, _, [], _, hfit, _, _ | _ + 1, .lit _, _, [], _, hfit, _, _
  | _ + 1, .proj _ _ _, _, [], _, hfit, _, _ => hfit.elim

/-! ## Syntax: the bodies' shape -/

/-- The earlier fields' substitutes at field `i₀ + m` of a walk started at `i₀`, innermost
first. -/
@[expose] def projArgs (T : Name) (i₀ m : Nat) : List Expr :=
  ((List.range m).map fun j => structProjArgP T (i₀ + j)).reverse

theorem projArgs_succ (T : Name) (i₀ m : Nat) :
    projArgs T i₀ (m + 1) = projArgs T (i₀ + 1) m ++ [structProjArgP T i₀] := by
  unfold projArgs
  rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.reverse_cons]
  congr 3
  funext j; simp [Function.comp, Nat.add_assoc, Nat.add_comm 1 j]

theorem projArgs_length (T : Name) (i₀ m : Nat) : (projArgs T i₀ m).length = m := by
  simp [projArgs]

theorem piDom_forallE_succ (m : Nat) (A B : Expr) : piDom (m + 1) (.forallE A B) = piDom m B :=
  rfl

/-- **The walk's bodies**: body `m` is the `m`-th domain with the earlier fields' substitutes
and the walk's values. -/
theorem structProjBodiesGo_getD (T : Name) : ∀ (k : Nat) (vs : List Expr) (i₀ : Nat)
    (r : Expr) (bs : List Expr), structProjBodiesGo T vs k i₀ r = some bs → ∀ m, m < k →
      bs.getD m default = (piDom m r).instantiateLift (projArgs T i₀ m ++ vs)
  | 0, _, _, _, _, _, m, hm => absurd hm (Nat.not_lt_zero m)
  | k + 1, vs, i₀, .forallE fdom body, bs, h, m, hm => by
    simp only [structProjBodiesGo, Option.map_eq_some_iff] at h
    obtain ⟨bs', hbs', rfl⟩ := h
    cases m with
    | zero => rfl
    | succ m =>
      rw [List.getD_cons_succ, structProjBodiesGo_getD T k _ (i₀ + 1) body bs' hbs' m (by omega),
        piDom_forallE_succ, projArgs_succ, List.append_assoc]
      rfl
  | _ + 1, _, _, .bvar _, _, h, _, _ | _ + 1, _, _, .fvar _ _, _, h, _, _
  | _ + 1, _, _, .sort _, _, h, _, _ | _ + 1, _, _, .const _ _, _, h, _, _
  | _ + 1, _, _, .app _ _, _, h, _, _ | _ + 1, _, _, .lam _ _, _, h, _, _
  | _ + 1, _, _, .letE _ _ _, _, h, _, _ | _ + 1, _, _, .lit _, _, h, _, _
  | _ + 1, _, _, .proj _ _ _, _, h, _, _ => by simp [structProjBodiesGo] at h

theorem stripPis_snd_eq_piBody : ∀ (n : Nat) {e r : Expr} {bs : List Expr},
    e.stripPis n = some (bs, r) → r = piBody n e
  | 0, _, _, _, h => by simp [ConLeche.Expr.stripPis] at h; exact h.2.symm
  | n + 1, .forallE _ B, r, bs, h => by
    simp only [ConLeche.Expr.stripPis, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs', r'⟩, h', he⟩ := h
    simp only [Prod.mk.injEq] at he
    rw [← he.2]; exact stripPis_snd_eq_piBody n h'
  | _ + 1, .bvar _, _, _, h | _ + 1, .fvar _ _, _, _, h | _ + 1, .sort _, _, _, h
  | _ + 1, .const _ _, _, _, h | _ + 1, .app _ _, _, _, h | _ + 1, .lam _ _, _, _, h
  | _ + 1, .letE _ _ _, _, _, h | _ + 1, .lit _, _, _, h | _ + 1, .proj _ _ _, _, _, h => by
    simp [ConLeche.Expr.stripPis] at h

/-- **The stored bodies' shape.** -/
theorem structProjBodies_getD {T : Name} {nP nF : Nat} {cty : Expr} {bodies : Array Expr}
    (hb : structProjBodies T nP nF cty = some bodies) {i : Nat} (hi : i < nF) :
    bodies.toList.getD i default =
      (piDom (nP + i) cty).instantiateLift (projArgs T 0 i ++ (structProjPs nP).reverse) := by
  unfold structProjBodies at hb
  split at hb
  · next bs r hs =>
    simp only [Option.map_eq_some_iff] at hb
    obtain ⟨l, hl, rfl⟩ := hb
    rw [List.toList_toArray, structProjBodiesGo_getD T nF _ 0 r l hl i hi,
      stripPis_snd_eq_piBody nP hs]
    unfold piDom
    rw [piBody_add]
  · exact nomatch hb

/-! ## Scoping -/

theorem piBody_bounded : ∀ (n : Nat) {k : Nat} {e : Expr}, e.looseBVarsBounded k = true →
    (piBody n e).looseBVarsBounded (k + n) = true
  | 0, _, _, h => h
  | n + 1, k, .forallE _ B, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at h
    rw [show k + (n + 1) = (k + 1) + n by omega]
    exact piBody_bounded n h.2
  | _ + 1, _, .bvar _, h | _ + 1, _, .fvar _ _, h | _ + 1, _, .sort _, h
  | _ + 1, _, .const _ _, h | _ + 1, _, .app _ _, h | _ + 1, _, .lam _ _, h
  | _ + 1, _, .letE _ _ _, h | _ + 1, _, .lit _, h | _ + 1, _, .proj _ _ _, h =>
    ConLeche.Expr.looseBVarsBounded_mono (by omega) h

theorem piDom_bounded (n : Nat) {e : Expr} (h : e.looseBVarsBounded 0 = true) :
    (piDom n e).looseBVarsBounded n = true := by
  have hb := piBody_bounded n h
  rw [Nat.zero_add] at hb
  unfold piDom
  split
  · next A B hAB => rw [hAB] at hb; simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
                    exact hb.1
  · exact hb

/-! ## The bodies on values -/

/-- The subject's first `i` fields. -/
@[expose] noncomputable def preFields (i : Nat) (x : V) : List V :=
  (List.range i).map fun j => field (j + 1) x

theorem preFields_length (i : Nat) (x : V) : (preFields i x).length = i := by simp [preFields]

/-- The substitution's valuation is the parameters then the subject's earlier fields, below the
domain's scope. -/
theorem ilV_struct (T : Name) {nP i : Nat} {ts : List V} (hts : ts.length = nP) (x : V)
    (j : Nat) (hj : j < nP + i) :
    ilV M φ σ (projArgs T 0 i ++ (structProjPs nP).reverse) 0 (pushList (ts ++ [x]) ρ₀) j =
      pushList (ts ++ preFields i x) ρ₀ j := by
  have hlen : (projArgs T 0 i ++ (structProjPs nP).reverse).length = i + nP := by
    simp [projArgs_length, structProjPs]
  simp only [ilV, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, Nat.add_zero]
  rw [dite_eq_left (show j < (projArgs T 0 i ++ (structProjPs nP).reverse).length by
    rw [hlen]; omega)]
  rw [pushList_lt _ _ j (by simp [hts, preFields_length]; omega), List.reverse_append,
    List.getD_eq_getElem?_getD]
  by_cases hji : j < i
  · rw [List.getElem_append_left (by rw [projArgs_length]; exact hji),
      List.getElem?_append_left (by simp [preFields_length]; exact hji)]
    simp only [projArgs, List.getElem_reverse, List.getElem_map, List.getElem_range,
      List.length_map, List.length_range, structProjArgP, eval_proj, eval_bvar, Nat.zero_add]
    rw [pushList_lt _ _ 0 (by simp), List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.getD_cons_zero, List.getElem?_reverse (by
        simp [preFields_length]; omega)]
    simp only [preFields, List.length_map, List.length_range, List.getElem?_map,
      List.getElem?_range (show i - 1 - j < i by omega), Option.map_some, Option.getD_some]
  · rw [List.getElem_append_right (by rw [projArgs_length]; omega),
      List.getElem?_append_right (by simp [preFields_length]; omega)]
    simp only [projArgs_length, List.length_reverse, preFields_length, structProjPs,
      List.getElem_reverse, List.getElem_map, List.getElem_range, List.length_map,
      List.length_range, eval_bvar]
    rw [pushList_lt _ _ _ (by simp [hts]; omega), List.reverse_append, List.reverse_singleton,
      List.singleton_append, show nP - (nP - 1 - (j - i)) = (j - i) + 1 by omega,
      List.getD_cons_succ, List.getD_eq_getElem?_getD]

/-- **A projection body on values** (see the module docstring). -/
theorem eval_structProjBody {T : Name} {nP nF : Nat} {cty : Expr} {bodies : Array Expr}
    (hb : structProjBodies T nP nF cty = some bodies) (hcl : cty.looseBVarsBounded 0 = true)
    {i : Nat} (hi : i < nF) {ts : List V} (hts : ts.length = nP) (x : V) :
    eval M φ σ (pushList (ts ++ [x]) ρ₀) (bodies.toList.getD i default) =
        eval M φ σ (pushList (ts ++ preFields i x) ρ₀) (piDom (nP + i) cty) ∧
      ((∀ j, j < i → FieldOk (j + 1) x) →
        (WellDenoted M φ σ (pushList (ts ++ [x]) ρ₀) (bodies.toList.getD i default) ↔
          WellDenoted M φ σ (pushList (ts ++ preFields i x) ρ₀) (piDom (nP + i) cty))) := by
  have hag : ∀ j, j < nP + i →
      ilV M φ σ (projArgs T 0 i ++ (structProjPs nP).reverse) 0 (pushList (ts ++ [x]) ρ₀) j =
        pushList (ts ++ preFields i x) ρ₀ j := ilV_struct T hts x
  rw [structProjBodies_getD hb hi]
  refine ⟨?_, fun hok => ?_⟩
  · rw [eval_instantiateLift, eval_congr_ρ (piDom_bounded _ hcl) hag]
  · rw [WD_instantiateLift _ _ _ _ ?_, WD_congr_ρ (piDom_bounded _ hcl) hag]
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · simp only [projArgs, List.mem_reverse, List.mem_map, List.mem_range] at hv
      obtain ⟨j, hj, rfl⟩ := hv
      simp only [structProjArgP, Nat.zero_add, Nat.add_zero]
      rw [WD_proj, eval_bvar]
      refine ⟨trivial, ?_⟩
      rw [pushList_lt _ _ 0 (by simp)]
      simpa using hok j hj
    · simp only [structProjPs, List.mem_reverse, List.mem_map, List.mem_range] at hv
      obtain ⟨k, -, rfl⟩ := hv
      simp

/-- **The typing law's body premise** at a fit of the constructor's telescope: where the
subject's fields are the fit's fields and its earlier projection chains graded, the projection
body is a graded type holding the field. -/
theorem structProjBody_pos {T : Name} {nP nF : Nat} {cty : Expr} {bodies : Array Expr}
    (hb : structProjBodies T nP nF cty = some bodies) (hcl : cty.looseBVarsBounded 0 = true)
    (hwd : WellDenoted M φ σ ρ₀ cty) {i : Nat} (hi : i < nF) {ts fs : List V}
    (hts : ts.length = nP) (hfs : fs.length = nF)
    (hfit : FitsS (evalTele M φ σ (nP + nF) ρ₀ cty) (ts ++ fs)) {x : V}
    (hx : ∀ j, j < nF → field (j + 1) x = fs.getD j pt) (hok : ∀ j, j < i → FieldOk (j + 1) x) :
    WellDenotedTy M φ σ (pushList (ts ++ [x]) ρ₀) (bodies.toList.getD i default) ∧
      fs.getD i pt ∈ˢ eval M φ σ (pushList (ts ++ [x]) ρ₀) (bodies.toList.getD i default) := by
  obtain ⟨hev, hwdiff⟩ := eval_structProjBody (M := M) (φ := φ) (σ := σ) hb hcl hi hts x
  have hpre : preFields i x = fs.take i := by
    apply List.ext_getElem (by simp only [preFields_length, List.length_take, hfs]; omega)
    intro j h1 h2
    simp only [preFields_length] at h1
    simp only [preFields, List.getElem_map, List.getElem_range, List.getElem_take]
    rw [hx j (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega), Option.getD_some]
  have htake : (ts ++ fs).take (nP + i) = ts ++ preFields i x := by
    rw [hpre, List.take_append, hts, List.take_of_length_le (by omega),
      show nP + i - nP = i by omega]
  obtain ⟨⟨hd, hty⟩, hm⟩ := evalTele_fit_dom (nP + nF) hwd hfit (nP + i) (by omega)
  rw [htake] at hd hty hm
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hts,
    Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD] at hm
  refine ⟨⟨(hwdiff hok).mpr hd, by rw [hev]; exact hty⟩, ?_⟩
  rw [hev]
  have hd' : fs.getD i pt = fs.getD i empty := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < fs.length by omega)]
  rwa [hd']

/-! ## At a use's levels -/

theorem evalTele_bvar_φ {φ' : Name → Nat} : ∀ (n : Nat) (ρ : Nat → V),
    evalTele M φ σ n ρ (.bvar 0) = evalTele M φ' σ n ρ (.bvar 0)
  | 0, _ => rfl
  | n + 1, ρ => by
    show TeleS.cons empty (fun _ => evalTele M φ σ n ρ (.bvar 0)) =
      TeleS.cons empty (fun _ => evalTele M φ' σ n ρ (.bvar 0))
    rw [evalTele_bvar_φ n ρ]

/-- **A telescope at a use's levels** is the stored telescope at the substituted assignment. -/
theorem evalTele_instLevels (ks : List Name) (us : List Level) :
    ∀ (n : Nat) (ρ : Nat → V) (e : Expr),
      evalTele M φ σ n ρ (e.instantiateLevelParams ks us) =
        evalTele M (Level.substFn φ ks us) σ n ρ e
  | 0, _, _ => rfl
  | n + 1, ρ, .forallE A B => by
    simp only [Expr.instantiateLevelParams, evalTele, eval_instLevels]
    congr 1; funext a; exact evalTele_instLevels ks us n (push a ρ) B
  | n + 1, ρ, .bvar _ | n + 1, ρ, .fvar _ _ | n + 1, ρ, .sort _ | n + 1, ρ, .const _ _
  | n + 1, ρ, .app _ _ | n + 1, ρ, .lam _ _ | n + 1, ρ, .letE _ _ _ | n + 1, ρ, .lit _
  | n + 1, ρ, .proj _ _ _ => by
    show TeleS.cons empty (fun _ => evalTele M φ σ n ρ (.bvar 0)) =
      TeleS.cons empty (fun _ => evalTele M (Level.substFn φ ks us) σ n ρ (.bvar 0))
    rw [evalTele_bvar_φ n ρ]

/-- **The typing law's `hpos` premise for a stored projection body** (`StructFamS.typing`,
`towerEntryLawS_of`): at the use's levels `us`, a structure-like family whose constructor's
stored type `cty` (instantiated at `us`) has the family's telescope (`CtorTeleS`) and is graded,
the projection body `bodies[i]` (instantiated at `us`) at the tagged tuple of a field fit is a
graded type holding the field. -/
theorem structEntry_hpos (F : StructFamS V) {T : Name} {cty : Expr} {lps : List Name}
    {us : List Level} {bodies : Array Expr}
    (hb : structProjBodies T F.nP F.nF cty = some bodies) (hcl : cty.looseBVarsBounded 0 = true)
    (hC : CtorTeleS F M φ (cty.instantiateLevelParams lps us))
    (hwd : WellDenoted M φ σ₀ ρ₀ (cty.instantiateLevelParams lps us)) {i : Nat} (hi : i < F.nF)
    (ts fs : List V) (hp : FitsS F.pars ts) (hfs : FitsS (F.fields ts) fs) (hw : F.w ≠ 0) :
    WellDenotedTy M φ σ₀ (pushList (ts ++ [blockInj F.w 0 fs]) ρ₀)
        ((bodies.toList.getD i default).instantiateLevelParams lps us) ∧
      fs.getD i pt ∈ˢ eval M φ σ₀ (pushList (ts ++ [blockInj F.w 0 fs]) ρ₀)
        ((bodies.toList.getD i default).instantiateLevelParams lps us) := by
  have hts : ts.length = F.nP := hp.length_eq
  have hlf : fs.length = F.nF := hfs.length_eq
  have hfit := (hC (ts ++ fs) (by simp [hts, hlf])).mpr (by
    rw [List.take_left' hts, List.drop_left' hts]; exact ⟨hp, hfs⟩)
  rw [show (ts ++ fs).length = F.nP + F.nF by simp [hts, hlf], teleS, evalTele_instLevels] at hfit
  rw [WD_instLevels] at hwd
  have h := structProjBody_pos (M := M) (φ := Level.substFn φ lps us) (σ := σ₀) hb hcl hwd hi
    hts hlf hfit (x := blockInj F.w 0 fs) (fun j hj => field_blockInj hw (by omega))
    (fun j hj => FieldOk_blockInj (fun hw => F.fieldsIn hw ts hp) hfs (by omega))
  rw [WellDenotedTy, WD_instLevels, eval_instLevels]
  exact ⟨h.1, h.2⟩

end ConLeche.Model
