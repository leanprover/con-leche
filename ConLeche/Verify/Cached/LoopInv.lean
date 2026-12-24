module

public import ConLeche.Verify.Cached.Unspec
public import ConLeche.Verify.Cached.LoopIota
public import ConLeche.Cached.CoreC
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.IotaReduct

public section

/-!
# The invariant of the loops' state, and the firing of a normalised rule

`LoopOK env l` says what each table of `LoopState` holds, in terms of the pure core alone
(`OpenLe`): a specialised recursor stands for the stored recursor at its prefix (`SpecWF`), and a
stored rule, value or memo entry reduces as the term it was made from.

`OpenLe.fire` is the main lemma of the partial evaluation of loops: a redex of a specialised
recursor reduces as its rule, normalised once, at the parameters and the fields.
-/

namespace ConLeche.Cached

open ConLeche Expr

variable {mode : CheckMode} {eager : Bool} {env : Env}

/-- The projections `ps` of `e`, innermost first. -/
@[expose] def projsOf (ps : List (Name × Nat)) (e : Expr) : Expr :=
  ps.foldl (fun e (p : Name × Nat) => .proj p.1 p.2 e) e

/-- **A specialised recursor stands for the stored recursor at its prefix.** -/
structure SpecWF (env : Env) (S : Array SpecRec) (sr : SpecRec) : Prop where
  stored : ∃ cv, env.find? sr.recN = some (.recInfo cv sr.mI sr.rP sr.isK sr.rules) ∧
    sr.us.length = cv.levelParams.length ∧ (Expr.peelPis (sr.mI + 1) cv.type).isSome = true
  le : sr.rP ≤ sr.mI
  noCert : ∀ rl ∈ sr.rules, ∃ cvj nP nF T, env.find? rl.ctor = some (.ctorInfo cvj nP nF T) ∧
    iotaNoCert env.find? sr.isK T (recFireLevelCount rl cvj.levelParams) = true
  size : sr.pre.size = sr.rP
  ok : ∀ a ∈ sr.pre.toList, SpecOK S a 0
  bd : ∀ a ∈ sr.pre.toList.map (unspec S), a.looseBVarsBounded sr.k = true
  out : sr.out = mkAppN (.const sr.recN sr.us) (sr.pre.toList.map (unspec S))
  root : ∃ r, S[sr.root]? = some r ∧ r = { sr with projs := [] }

/-- The rule of `sr` for the constructor of `rl` before its normalisation, with the specialised
recursors unfolded: the stored rule's folded body at the prefix, projected.  Its loose variables are
the constructor's fields, then the parameters. -/
@[expose] def rawRule (S : Array SpecRec) (sr : SpecRec) (lps : List Name) (rl : RecRule) : Expr :=
  projsOf sr.projs ((rl.foldedBody sr.recN lps sr.us sr.rP).instantiateLift
    ((sr.pre.toList.map (unspec S)).reverse ++ [sr.out]) rl.nfields)

theorem closeLams_hasLams : ∀ (n : Nat) (w : Expr) (m : Nat), HasLams m w →
    HasLams (n + m) (closeLams n w)
  | 0, w, m, h => by simpa [closeLams] using h
  | n + 1, w, m, h => by
    have := closeLams_hasLams n (.lam (.sort .zero) w) (m + 1) h
    rwa [show n + (m + 1) = n + 1 + m by omega] at this

theorem lamBody_closeLams : ∀ (n : Nat) (w : Expr) (m : Nat),
    (closeLams n w).lamBody (n + m) = w.lamBody m
  | 0, w, m => by simp [closeLams]
  | n + 1, w, m => by
    have := lamBody_closeLams n (.lam (.sort .zero) w) (m + 1)
    rw [show n + (m + 1) = n + 1 + m by omega] at this
    simpa [closeLams, Expr.lamBody] using this

theorem closeLams_bounded : ∀ (n : Nat) (w : Expr) (k : Nat), w.looseBVarsBounded (k + n) = true →
    (closeLams n w).looseBVarsBounded k = true
  | 0, w, k, h => by simpa [closeLams] using h
  | n + 1, w, k, h => closeLams_bounded n (.lam (.sort .zero) w) k (by
      simp only [looseBVarsBounded, Bool.true_and]
      rwa [show k + n + 1 = k + (n + 1) by omega])

theorem closeLams_WScoped {d : Nat} : ∀ (n : Nat) (w : Expr), WScoped d w → WScoped d (closeLams n w)
  | 0, _, h => h
  | n + 1, w, h => closeLams_WScoped n _ (by simpa [WScoped] using h)

theorem projsOf_bounded {k : Nat} : ∀ (ps : List (Name × Nat)) (e : Expr),
    (projsOf ps e).looseBVarsBounded k = e.looseBVarsBounded k
  | [], _ => rfl
  | p :: ps, e => (projsOf_bounded ps (.proj p.1 p.2 e)).trans (by simp [looseBVarsBounded])

theorem projsOf_WScoped {d : Nat} : ∀ (ps : List (Name × Nat)) (e : Expr),
    WScoped d (projsOf ps e) ↔ WScoped d e
  | [], _ => Iff.rfl
  | p :: ps, e => (projsOf_WScoped ps (.proj p.1 p.2 e)).trans (by simp [WScoped])

theorem projsOf_instantiateLift (ps : List (Name × Nat)) (e : Expr) (us : List Expr) (c : Nat) :
    (projsOf ps e).instantiateLift us c = projsOf ps (e.instantiateLift us c) :=
  foldl_proj_instantiateLift us c ps e

variable {nv : Option Nat} {A : Nat → Prop}

/-- Projections of a term that reduces as another. -/
theorem _root_.ConLeche.WhnfLe.projs (hμ : mode.verifiedChecks = true) (hE : LoopEnv env) {d : Nat} :
    ∀ (ps : List (Name × Nat)) {t q : Expr}, WhnfLe mode eager env d t q →
      WhnfLe mode eager env d (projsOf ps t) (projsOf ps q)
  | [], _, _, h => h
  | p :: ps, _, _, h => ConLeche.WhnfLe.projs hμ hE ps (.projArg hμ hE h.zero p.1 p.2)

/-- `SpecRec.term`, in one form. -/
theorem SpecRec.term_eq (sr : SpecRec) (as : List Expr) :
    sr.term as = mkAppN (projsOf sr.projs (mkAppN (sr.out.instantiateLift (as.take sr.k).reverse)
      ((as.drop sr.k).take (sr.majorPos + 1 - sr.k)))) (as.drop (sr.majorPos + 1)) := by
  have hk : sr.k ≤ sr.majorPos := by unfold SpecRec.majorPos; omega
  unfold SpecRec.term
  simp only
  split
  · rename_i hp
    rw [List.isEmpty_iff.mp hp, projsOf, List.foldl_nil, ← mkAppN_append]
    congr 1
    conv => lhs; rw [← List.take_append_drop (sr.majorPos + 1 - sr.k) (as.drop sr.k)]
    rw [List.drop_drop, show sr.k + (sr.majorPos + 1 - sr.k) = sr.majorPos + 1 by omega]
  · rfl

/-- **The firing of a normalised rule.**  `R as`, for `R` a specialised recursor and `m` what its
major premise is prepared to at every instance, reduces as the rule stored for `m`'s constructor,
at the parameters, the constructor's fields and the further arguments. -/
theorem _root_.ConLeche.OpenLe.fire (henv : EnvWF env) (hμ : mode.verifiedChecks = true)
    (hE : LoopEnv env) {S : Array SpecRec} {sr : SpecRec} (hsr : SpecWF env S sr) {cv : ConstantVal}
    (hc : env.find? sr.recN = some (.recInfo cv sr.mI sr.rP sr.isK sr.rules))
    {as : List Expr} (hpos : sr.majorPos < as.length) {m : Expr} {cj : Name} {usj : List Level}
    {cvj : ConstantVal} {cnP cnF : Nat} {T : Name} {rl : RecRule} {nv' : Option Nat} {w : Expr}
    {ex : Nat} (hex : as.length = sr.majorPos + 1 + ex)
    (hprep : ∀ d σ, Closing mode eager env d nv σ → WScoped d (sr.term as) →
      (sr.term as).looseBVarsBounded σ.length = true →
      prepareMajor mode (pureFns mode eager env) env d sr.recN sr.isK sr.rules
        ((as.getD sr.majorPos (.bvar 0)).instantiateLift σ) = .ok (m.instantiateLift σ))
    (has : ∀ d, WScoped d (sr.term as) → (∀ a ∈ as, WScoped d a) ∧ WScoped d m)
    (hab : ∀ k, (sr.term as).looseBVarsBounded k = true →
      (∀ a ∈ as, a.looseBVarsBounded k = true) ∧ m.looseBVarsBounded k = true)
    (hmf : m.getAppFn = .const cj usj) (hcj : env.find? cj = some (.ctorInfo cvj cnP cnF T))
    (hrl : sr.rules.find? (fun r' => r'.ctor == cj) = some rl)
    (hml : m.getAppArgs.length = cnP + rl.nfields)
    (hw : OpenLe mode eager env nv' (ex ≤ ·) (rawRule S sr cv.levelParams rl) w)
    (hn : ∀ d σ, Closing mode eager env d nv σ → WScoped d (sr.term as) →
      (sr.term as).looseBVarsBounded σ.length = true → ∀ j a, nv' = some j →
      ((as.take sr.k) ++ m.getAppArgs.drop cnP).reverse[j]? = some a →
      SuccField mode eager env d (a.instantiateLift σ)) :
    OpenLe mode eager env nv AnyArgs (sr.term as)
      (mkAppN (closeLams (sr.k + rl.nfields) w)
        ((as.take sr.k ++ m.getAppArgs.drop cnP) ++ as.drop (sr.majorPos + 1))) := by
  obtain ⟨cv', hc', hus, hpi⟩ := hsr.stored
  obtain rfl : cv' = cv := by rw [hc] at hc'; injection Option.some.inj hc' with h; exact h.symm
  have hmem := List.mem_of_find?_eq_some hrl
  have hr := RuleClosed.of_mem henv hc hmem
  obtain ⟨cvj', nP', nF', T', hcj', hno⟩ := hsr.noCert rl hmem
  have hctor : rl.ctor = cj := by simpa using List.find?_some hrl
  rw [hctor, hcj] at hcj'
  injection Option.some.inj hcj' with h₁ h₂ h₃ h₄
  subst h₁ h₂ h₃ h₄
  have hk : sr.k ≤ sr.majorPos := by unfold SpecRec.majorPos; omega
  -- the parameters, the indices with the major premise, the fields
  have hpsl : (as.take sr.k).length = sr.k := by rw [List.length_take]; omega
  have hFl : (m.getAppArgs.drop cnP).length = rl.nfields := by rw [List.length_drop]; omega
  -- the recursor's own redex
  let pre := (sr.pre.toList.map (unspec S)).map (instantiateLift · (as.take sr.k).reverse)
  have hprel : pre.length = sr.rP := by simp [pre, hsr.size]
  have hout : sr.out.instantiateLift (as.take sr.k).reverse =
      mkAppN (.const sr.recN sr.us) pre := by rw [hsr.out, instantiateLift_mkAppN]; rfl
  let idx := (as.drop sr.k).take (sr.majorPos + 1 - sr.k)
  have hidxl : idx.length = sr.mI - sr.rP + 1 := by
    simp only [idx, List.length_take, List.length_drop, SpecRec.majorPos] at *; omega
  let e₀ := mkAppN (.const sr.recN sr.us) (pre ++ idx)
  have he₀f : e₀.getAppFn = .const sr.recN sr.us := by simp only [e₀]; rw [getAppFn_mkAppN]; rfl
  have he₀a : e₀.getAppArgs = pre ++ idx := by
    simp only [e₀]; rw [getAppArgs_mkAppN]; simp [getAppArgs]
  have hterm : sr.term as = mkAppN (projsOf sr.projs e₀) (as.drop (sr.majorPos + 1)) := by
    rw [sr.term_eq, hout, ← mkAppN_append]
  have hle := hsr.le
  have hmaj : e₀.getAppArgs.getD sr.mI (.bvar 0) = as.getD sr.majorPos (.bvar 0) := by
    rw [he₀a, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega), hprel]
    simp only [idx]
    rw [List.getElem?_take, ite_eq_left (by unfold SpecRec.majorPos; omega), List.getElem?_drop]
    rfl
  have htake : e₀.getAppArgs.take sr.rP = pre := by rw [he₀a, List.take_left' hprel]
  have he₀w : ∀ d, WScoped d (sr.term as) → ∀ a ∈ pre ++ idx, WScoped d a := fun d hd => by
    rw [hterm, WScoped_mkAppN_iff, projsOf_WScoped] at hd
    exact (WScoped_mkAppN_iff.mp hd.1).2
  have he₀b : ∀ j, (sr.term as).looseBVarsBounded j = true → e₀.looseBVarsBounded j = true :=
    fun j hj => by
      rw [hterm, bounded_mkAppN_iff, projsOf_bounded] at hj
      exact hj.1
  -- the raw rule at the parameters and the fields
  have hraw : (rawRule S sr cv'.levelParams rl).instantiateLift
      (as.take sr.k ++ m.getAppArgs.drop cnP).reverse =
      projsOf sr.projs (ruleAt rl sr.recN cv'.levelParams sr.us pre (m.getAppArgs.drop cnP)) := by
    unfold rawRule ruleAt
    rw [projsOf_instantiateLift, List.reverse_append]
    have := instantiateLift_past ((sr.pre.toList.map (unspec S)).reverse ++ [sr.out])
      (m.getAppArgs.drop cnP).reverse (as.take sr.k).reverse
      (rl.foldedBody sr.recN cv'.levelParams sr.us sr.rP) 0
      (looseBVarsBounded_le (hr.folded_bounded ..) (by simp [hFl, hsr.size]; omega))
    rw [Nat.zero_add, List.length_reverse, hFl] at this
    rw [this, hprel]
    simp only [List.map_append, List.map_reverse, List.map_cons, List.map_nil, hout, pre]
  have hrawb : (rawRule S sr cv'.levelParams rl).looseBVarsBounded (sr.k + rl.nfields) = true := by
    unfold rawRule
    rw [projsOf_bounded]
    have := looseBVarsBounded_instantiateLift_open (k := sr.k)
      (vs := (sr.pre.toList.map (unspec S)).reverse ++ [sr.out]) (fun v hv => ?_)
      (rl.foldedBody sr.recN cv'.levelParams sr.us sr.rP) rl.nfields
      (looseBVarsBounded_le (hr.folded_bounded ..) (by simp [hsr.size]; omega))
    · rwa [Nat.add_comm] at this
    · have hp : ∀ x ∈ sr.pre.toList.map (unspec S), x.looseBVarsBounded sr.k = true := hsr.bd
      simp only [List.mem_append, List.mem_reverse, List.mem_singleton] at hv
      rcases hv with hv | rfl
      · exact hp v hv
      · rw [hsr.out, bounded_mkAppN_iff]; exact ⟨rfl, hp⟩
  have hwb := hw.bd _ hrawb
  refine OpenLe.toRule (nv' := nv') (A := (ex ≤ ·)) (raw := rawRule S sr cv'.levelParams rl) ?_
    (by simpa using closeLams_hasLams (sr.k + rl.nfields) w 0 trivial)
    (by
      have := lamBody_closeLams (sr.k + rl.nfields) w 0
      have h0 : w.lamBody 0 = w := by cases w <;> rfl
      rw [Nat.add_zero, h0] at this
      rwa [this])
    (by rw [List.length_append, hpsl, hFl]) (closeLams_bounded _ _ 0 (by rwa [Nat.zero_add])) ?_
    hrawb (fun n _ => by rw [List.length_drop]; omega) ?_ ?_ hn
  · -- the recursor's step, projected and applied
    rw [hraw]
    refine ⟨fun d hd => ?_, fun j hj => ?_, fun d σ hσ hd hj args hi _ => ?_⟩
    · refine WScoped_mkAppN_iff.mpr ⟨(projsOf_WScoped _ _).mpr ?_,
        fun a ha => (has d hd).1 a (List.mem_of_mem_drop ha)⟩
      exact ruleAt_WScoped hr _ _ _ (fun a ha => he₀w d hd a (List.mem_append_left _ ha))
        (fun a ha => (has d hd).2.getAppArgs a (List.mem_of_mem_drop ha))
    · refine bounded_mkAppN_iff.mpr ⟨?_, fun a ha => (hab j hj).1 a (List.mem_of_mem_drop ha)⟩
      have hm := (hab j hj).2
      rw [← mkAppN_getApp m, bounded_mkAppN_iff] at hm
      rw [projsOf_bounded]
      exact ruleAt_bounded hr _ _ _ hFl
        (fun a ha => (bounded_mkAppN_iff.mp (he₀b j hj)).2 a (List.mem_append_left _ ha))
        (fun a ha => hm.2 a (List.mem_of_mem_drop ha))
    · have hcore := whnfCore_iota_inst (d := d) henv he₀f hc (by rw [he₀a]; simp [hprel, hidxl]; omega)
        hus hpi hσ (he₀b _ hj) (hab _ hj).2 (by rw [hmaj]; exact hprep d σ hσ hd hj) hmf hcj hrl hml hno
      rw [htake] at hcore
      rw [hterm, instantiateLift_mkAppN, instantiateLift_mkAppN, projsOf_instantiateLift,
        projsOf_instantiateLift]
      exact ((WhnfLe.of_core_eq hcore).projs hμ hE sr.projs).app _ args
  · intro d hd
    have hpre : ∀ a ∈ sr.pre.toList.map (unspec S), WScoped d a := fun a ha =>
      WScoped_of_instantiateLift a 0
        (he₀w d hd _ (List.mem_append_left _ (List.mem_map.mpr ⟨a, ha, rfl⟩)))
    have hrw : WScoped d (rawRule S sr cv'.levelParams rl) := by
      unfold rawRule
      refine (projsOf_WScoped _ _).mpr ((WScoped_instantiateLift (fun v hv => ?_) _ _).mpr
        (WScoped.of_not_hasFvar (hr.folded_hasFvar ..)))
      simp only [List.mem_append, List.mem_reverse, List.mem_singleton] at hv
      rcases hv with hv | rfl
      · exact hpre v hv
      · rw [hsr.out]; exact WScoped_mkAppN_iff.mpr ⟨by simp [WScoped], hpre⟩
    exact ⟨hrw, closeLams_WScoped _ _ (hw.ws d hrw)⟩
  · intro j hj v hv
    rcases List.mem_append.mp hv with hv | hv
    · rcases List.mem_append.mp hv with hv | hv
      · exact (hab j hj).1 v (List.mem_of_mem_take hv)
      · have := (hab j hj).2
        rw [← mkAppN_getApp m, bounded_mkAppN_iff] at this
        exact this.2 v (List.mem_of_mem_drop hv)
    · exact (hab j hj).1 v (List.mem_of_mem_drop hv)
  · intro d hd v hv
    rcases List.mem_append.mp hv with hv | hv
    · rcases List.mem_append.mp hv with hv | hv
      · exact (has d hd).1 v (List.mem_of_mem_take hv)
      · exact (has d hd).2.getAppArgs v (List.mem_of_mem_drop hv)
    · exact (has d hd).1 v (List.mem_of_mem_drop hv)

end ConLeche.Cached
