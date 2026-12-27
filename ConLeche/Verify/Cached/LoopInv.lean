module

public import ConLeche.Cached.CoreC
public import ConLeche.Verify.Cached.Unspec
public import ConLeche.Verify.Cached.LoopIota
import ConLeche.Verify.InferLemmas
import Std.Data.HashMap.Lemmas

public section

/-!
# The invariant of the loops' state, and the firing of a normalised rule

`LoopOK env l` says what each table of `LoopState` holds, in terms of the pure core alone
(`OpenLe`): a specialised recursor stands for the stored recursor at its prefix (`SpecWF`), a marker for its
term (`MarkWF`), and a stored rule or memo entry reduces as the term it was made from.

A marker that fires may be no step of the pure `whnf`: what it stands for can be a head normal form already.
So the invariant also says where a marker can be at the head (`MarkHead`): of a stored rule never, of an answer
only where the pure `whnf` has made a step.

`rawFire` is the main lemma of the partial evaluation of loops: a redex of a specialised
recursor reduces as its rule, normalised once, at the parameters and the fields.
-/

namespace ConLeche.Cached

open ConLeche Expr

variable {cfg : CoreConfig} {eager : Bool} {env : Env}

/-- **A specialised recursor stands for the stored recursor at its prefix.** -/
structure SpecWF (env : Env) (S : Array SpecRec) (sr : SpecRec) : Prop where
  isRec : sr.mark = none
  stored : ∃ cv, env.find? sr.recN = some (.recInfo cv sr.mI sr.rP sr.isK sr.rules) ∧
    sr.us.length = cv.levelParams.length ∧ (Expr.peelPis (sr.mI + 1) cv.type).isSome = true
  le : sr.rP ≤ sr.mI
  noCert : ∀ rl ∈ sr.rules, ∃ cvj nF T, env.find? rl.ctor = some (.ctorInfo cvj sr.nP nF T) ∧
    iotaNoCert env.find? sr.isK T (recFireLevelCount rl cvj.levelParams) = true
  isNat : sr.isNat = isNatRules sr.nP sr.rules
  size : sr.pre.size = sr.rP
  ok : ∀ a ∈ sr.pre.toList, SpecOK S a 0
  bd : ∀ a ∈ sr.pre.toList.map (unspec S), a.looseBVarsBounded sr.k = true
  out : sr.out = mkAppN (.const sr.recN sr.us) (sr.pre.toList.map (unspec S))
  /-- every parameter is used -/
  full : ∀ j < sr.k, ∃ a ∈ sr.pre.toList.map (unspec S), a.hasLooseBVar j = true
  root : ∃ r, S[sr.root]? = some r ∧ r = { sr with projs := [] }

/-- **A marker stands for its term `body`**, which has the parameters as its only variables, uses all of them,
and is one that `markM` is asked for: it is headed by no variable, no specialised constant and no constructor. -/
structure MarkWF (env : Env) (S : Array SpecRec) (sr : SpecRec) (body : Expr) : Prop where
  projs : sr.projs = []
  ok : SpecOK S body 0
  out : sr.out = unspec S body
  bd : (unspec S body).looseBVarsBounded sr.k = true
  full : ∀ j < sr.k, (unspec S body).hasLooseBVar j = true
  noSpec : specNum? body.getAppFn = none
  noVar : ∀ j, body.getAppFn ≠ .bvar j
  noCtor : isCtorApp env body = false
  /-- without parameters it is a λ-expression with which a loop is entered -/
  closed : sr.k = 0 → ∃ ty b, body = .lam ty b

/-- A marker is at the head of `e`. -/
@[expose] def MarkHead (S : Array SpecRec) (e : Expr) : Prop :=
  ∃ i sr, specNum? e.getAppFn = some i ∧ S[i]? = some sr ∧ sr.mark ≠ none

/-- The rule of `sr` for the constructor of `rl` before its normalisation, with the specialised
recursors unfolded: the stored rule's folded body at the prefix, projected.  Its loose variables are
the constructor's fields, then the parameters. -/
@[expose] def rawRule (S : Array SpecRec) (sr : SpecRec) (lps : List Name) (rl : RecRule) : Expr :=
  projChain sr.projs ((rl.foldedBody sr.recN lps sr.us sr.rP).instantiateLift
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

theorem projChain_bounded {k : Nat} : ∀ (ps : List (Name × Nat)) (e : Expr),
    (projChain ps e).looseBVarsBounded k = e.looseBVarsBounded k
  | [], _ => rfl
  | p :: ps, e => (projChain_bounded ps (.proj p.1 p.2 e)).trans (by simp [looseBVarsBounded])

theorem projChain_WScoped {d : Nat} : ∀ (ps : List (Name × Nat)) (e : Expr),
    WScoped d (projChain ps e) ↔ WScoped d e
  | [], _ => Iff.rfl
  | p :: ps, e => (projChain_WScoped ps (.proj p.1 p.2 e)).trans (by simp [WScoped])

/-- Projections around a term leave no constant at the head. -/
theorem projChain_const : ∀ (ps : List (Name × Nat)) (x : Expr) {c : Name} {us : List Level},
    (projChain ps x).getAppFn = .const c us → projChain ps x = x
  | [], _, _, _, _ => rfl
  | p :: ps, x, _, _, h => by
    have h' := projChain_const ps (.proj p.1 p.2 x) h
    rw [show projChain (p :: ps) x = projChain ps (.proj p.1 p.2 x) from rfl, h'] at h
    exact nomatch h

theorem projChain_instantiateLift (ps : List (Name × Nat)) (e : Expr) (us : List Expr) (c : Nat) :
    (projChain ps e).instantiateLift us c = projChain ps (e.instantiateLift us c) :=
  foldl_proj_instantiateLift us c ps e

variable {nv : Option Nat} {A : Nat → Prop}

/-- A step, under a chain of projections. -/
theorem _root_.ConLeche.HeadRed.projs (hE : LoopEnv env) {d : Nat} : ∀ (ps : List (Name × Nat)) {t q : Expr},
    HeadRed cfg eager env d t q → HeadRed cfg eager env d (projChain ps t) (projChain ps q)
  | [], _, _, h => h
  | p :: ps, _, _, h => HeadRed.projs hE ps (.projArg hE p.1 p.2 (.head h))

/-- `SpecRec.term`, in one form. -/
theorem SpecRec.term_eq (sr : SpecRec) (as : List Expr) :
    sr.term as = mkAppN (projChain sr.projs (mkAppN (sr.out.instantiateLift (as.take sr.k).reverse)
      ((as.drop sr.k).take (sr.majorPos + 1 - sr.k)))) (as.drop (sr.majorPos + 1)) := by
  have hk : sr.k ≤ sr.majorPos := by unfold SpecRec.majorPos; omega
  unfold SpecRec.term
  simp only
  split
  · rename_i hp
    rw [List.isEmpty_iff.mp hp, projChain, List.foldl_nil, ← mkAppN_append]
    congr 1
    conv => lhs; rw [← List.take_append_drop (sr.majorPos + 1 - sr.k) (as.drop sr.k)]
    rw [List.drop_drop, show sr.k + (sr.majorPos + 1 - sr.k) = sr.majorPos + 1 by omega]
  · rfl

/-- The redex `t` fires: a step from it leads to the rule's body `raw` at the values `vals` of its `k`
variables, applied to `rest`.  The variable `nv'` of the body, where there is one, is `Nat.succ`'s field. -/
structure RawFire (cfg : CoreConfig) (eager : Bool) (env : Env) (nv nv' : Option Nat) (k : Nat)
    (t raw : Expr) (vals rest : List Expr) : Prop where
  step : OpenStep cfg eager env nv AnyArgs t (mkAppN (raw.instantiateLift vals.reverse) rest)
  len : vals.length = k
  rawBd : raw.looseBVarsBounded k = true
  rawWs : ∀ d, WScoped d t → WScoped d raw
  bd : ∀ j, t.looseBVarsBounded j = true → ∀ v ∈ vals ++ rest, v.looseBVarsBounded j = true
  ws : ∀ d, WScoped d t → ∀ v ∈ vals ++ rest, WScoped d v
  nat : ∀ d σ, Closing cfg eager env d nv σ → WScoped d t → t.looseBVarsBounded σ.length = true →
    ∀ j a, nv' = some j → vals.reverse[j]? = some a → SuccField cfg eager env d (a.instantiateLift σ)

/-- **The firing of a normalised rule.** -/
theorem RawFire.fire {nv nv' : Option Nat} {k ex : Nat} {t raw w : Expr} {vals rest : List Expr}
    (h : RawFire cfg eager env nv nv' k t raw vals rest) (hw : OpenLe cfg eager env nv' (ex ≤ ·) raw w)
    (hex : ex ≤ rest.length) :
    OpenStep cfg eager env nv AnyArgs t (mkAppN (closeLams k w) (vals ++ rest)) :=
  OpenStep.toRule (nv' := nv') (A := (ex ≤ ·)) (raw := raw) h.step
    (by simpa using closeLams_hasLams k w 0 trivial)
    (by
      have := lamBody_closeLams k w 0
      have h0 : w.lamBody 0 = w := by cases w <;> rfl
      rw [Nat.add_zero, h0] at this
      rwa [this])
    h.len (closeLams_bounded _ _ 0 (by rw [Nat.zero_add]; exact hw.bd _ h.rawBd))
    (fun d hd => ⟨h.rawWs d hd, closeLams_WScoped _ _ (hw.ws d (h.rawWs d hd))⟩)
    h.rawBd (fun n _ => by omega) h.bd h.ws h.nat

/-- **A redex of a specialised recursor.**  `R as`, for `R` a specialised recursor and `m` what its
major premise is prepared to at every instance, fires the rule for `m`'s constructor, at the
parameters and the constructor's fields. -/
theorem rawFire (henv : EnvWF env) (hE : LoopEnv env) {S : Array SpecRec} {sr : SpecRec} (hsr : SpecWF env S sr) {cv : ConstantVal}
    (hc : env.find? sr.recN = some (.recInfo cv sr.mI sr.rP sr.isK sr.rules))
    {as : List Expr} (hpos : sr.majorPos < as.length) {m : Expr} {cj : Name} {usj : List Level}
    {cvj : ConstantVal} {cnF : Nat} {T : Name} {rl : RecRule} {nv' : Option Nat}
    (hprep : ∀ d σ, Closing cfg eager env d nv σ → WScoped d (sr.term as) →
      (sr.term as).looseBVarsBounded σ.length = true →
      prepareMajor cfg (pureFns cfg eager env) env d sr.recN sr.isK sr.rules
        ((as.getD sr.majorPos (.bvar 0)).instantiateLift σ) = .ok (m.instantiateLift σ))
    (has : ∀ d, WScoped d (sr.term as) → (∀ a ∈ as, WScoped d a) ∧ WScoped d m)
    (hab : ∀ k, (sr.term as).looseBVarsBounded k = true →
      (∀ a ∈ as, a.looseBVarsBounded k = true) ∧ m.looseBVarsBounded k = true)
    (hmf : m.getAppFn = .const cj usj) (hcj : env.find? cj = some (.ctorInfo cvj sr.nP cnF T))
    (hrl : sr.rules.find? (fun r' => r'.ctor == cj) = some rl)
    (hml : m.getAppArgs.length = sr.nP + rl.nfields)
    (hn : ∀ d σ, Closing cfg eager env d nv σ → WScoped d (sr.term as) →
      (sr.term as).looseBVarsBounded σ.length = true → ∀ j a, nv' = some j →
      ((as.take sr.k) ++ m.getAppArgs.drop sr.nP).reverse[j]? = some a →
      SuccField cfg eager env d (a.instantiateLift σ)) :
    RawFire cfg eager env nv nv' (sr.k + rl.nfields) (sr.term as) (rawRule S sr cv.levelParams rl)
      (as.take sr.k ++ m.getAppArgs.drop sr.nP) (as.drop (sr.majorPos + 1)) := by
  obtain ⟨cv', hc', hus, hpi⟩ := hsr.stored
  obtain rfl : cv' = cv := by rw [hc] at hc'; injection Option.some.inj hc' with h; exact h.symm
  have hmem := List.mem_of_find?_eq_some hrl
  have hr := RuleClosed.of_mem henv hc hmem
  obtain ⟨cvj', nF', T', hcj', hno⟩ := hsr.noCert rl hmem
  have hctor : rl.ctor = cj := by simpa using List.find?_some hrl
  rw [hctor, hcj] at hcj'
  injection Option.some.inj hcj' with h₁ h₂ h₃ h₄
  subst h₁ h₃ h₄
  have hk : sr.k ≤ sr.majorPos := by unfold SpecRec.majorPos; omega
  -- the parameters, the indices with the major premise, the fields
  have hpsl : (as.take sr.k).length = sr.k := by rw [List.length_take]; omega
  have hFl : (m.getAppArgs.drop sr.nP).length = rl.nfields := by rw [List.length_drop]; omega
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
  have hterm : sr.term as = mkAppN (projChain sr.projs e₀) (as.drop (sr.majorPos + 1)) := by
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
    rw [hterm, WScoped_mkAppN_iff, projChain_WScoped] at hd
    exact (WScoped_mkAppN_iff.mp hd.1).2
  have he₀b : ∀ j, (sr.term as).looseBVarsBounded j = true → e₀.looseBVarsBounded j = true :=
    fun j hj => by
      rw [hterm, bounded_mkAppN_iff, projChain_bounded] at hj
      exact hj.1
  -- the raw rule at the parameters and the fields
  have hraw : (rawRule S sr cv'.levelParams rl).instantiateLift
      (as.take sr.k ++ m.getAppArgs.drop sr.nP).reverse =
      projChain sr.projs (ruleAt rl sr.recN cv'.levelParams sr.us pre (m.getAppArgs.drop sr.nP)) := by
    unfold rawRule ruleAt
    rw [projChain_instantiateLift, List.reverse_append]
    have := instantiateLift_past ((sr.pre.toList.map (unspec S)).reverse ++ [sr.out])
      (m.getAppArgs.drop sr.nP).reverse (as.take sr.k).reverse
      (rl.foldedBody sr.recN cv'.levelParams sr.us sr.rP) 0
      (looseBVarsBounded_le (hr.folded_bounded ..) (by simp [hFl, hsr.size]; omega))
    rw [Nat.zero_add, List.length_reverse, hFl] at this
    rw [this, hprel]
    simp only [List.map_append, List.map_reverse, List.map_cons, List.map_nil, hout, pre]
  have hrawb : (rawRule S sr cv'.levelParams rl).looseBVarsBounded (sr.k + rl.nfields) = true := by
    unfold rawRule
    rw [projChain_bounded]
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
  refine ⟨?_, by rw [List.length_append, hpsl, hFl], hrawb, ?_, ?_, ?_, hn⟩
  · -- the recursor's step, projected and applied
    rw [hraw]
    refine ⟨fun d hd => ?_, fun j hj => ?_, fun d σ hσ hd hj args hi _ => ?_⟩
    · refine WScoped_mkAppN_iff.mpr ⟨(projChain_WScoped _ _).mpr ?_,
        fun a ha => (has d hd).1 a (List.mem_of_mem_drop ha)⟩
      exact ruleAt_WScoped hr _ _ _ (fun a ha => he₀w d hd a (List.mem_append_left _ ha))
        (fun a ha => (has d hd).2.getAppArgs a (List.mem_of_mem_drop ha))
    · refine bounded_mkAppN_iff.mpr ⟨?_, fun a ha => (hab j hj).1 a (List.mem_of_mem_drop ha)⟩
      have hm := (hab j hj).2
      rw [← mkAppN_getApp m, bounded_mkAppN_iff] at hm
      rw [projChain_bounded]
      exact ruleAt_bounded hr _ _ _ hFl
        (fun a ha => (bounded_mkAppN_iff.mp (he₀b j hj)).2 a (List.mem_append_left _ ha))
        (fun a ha => hm.2 a (List.mem_of_mem_drop ha))
    · have hcore := iota_inst (d := d) henv he₀f hc (by rw [he₀a]; simp [hprel, hidxl]; omega)
        hus hpi hσ (he₀b _ hj) (hab _ hj).2 (by rw [hmaj]; exact hprep d σ hσ hd hj) hmf hcj hrl hml hno
      rw [htake] at hcore
      rw [hterm, instantiateLift_mkAppN, instantiateLift_mkAppN, projChain_instantiateLift,
        projChain_instantiateLift]
      exact (.single (.head (((hcore.projs hE sr.projs).mkAppN _).mkAppN args)))
  · intro d hd
    have hpre : ∀ a ∈ sr.pre.toList.map (unspec S), WScoped d a := fun a ha =>
      WScoped_of_instantiateLift a 0
        (he₀w d hd _ (List.mem_append_left _ (List.mem_map.mpr ⟨a, ha, rfl⟩)))
    unfold rawRule
    refine (projChain_WScoped _ _).mpr ((WScoped_instantiateLift (fun v hv => ?_) _ _).mpr
      (WScoped.of_not_hasFvar (hr.folded_hasFvar ..)))
    simp only [List.mem_append, List.mem_reverse, List.mem_singleton] at hv
    rcases hv with hv | rfl
    · exact hpre v hv
    · rw [hsr.out]; exact WScoped_mkAppN_iff.mpr ⟨by simp [WScoped], hpre⟩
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

/-! ## The invariant -/

/-- An entry of a memo of the loops: the unfolded key reduces as the unfolded answer. -/
structure MemoLe (cfg : CoreConfig) (eager : Bool) (env : Env) (S : Array SpecRec) (nv : Option Nat)
    (A : Nat → Prop) (k v : Expr) : Prop where
  key : SpecOK S k 0
  val : SpecOK S v 0
  le : OpenLe cfg eager env nv A (unspec S k) (unspec S v)
  /-- a marker at the head of the answer is progress -/
  mark : MarkHead S v → v = k ∨ OpenProg cfg eager env nv A (unspec S k) (unspec S v)

/-- An answer `Nat.succ t` of `whnf`'s loop, for a closed term or closed itself, unfolded, is its own
`whnf`: `t` is no literal. -/
@[expose] def FinalOK (cfg : CoreConfig) (eager : Bool) (env : Env) (S : Array SpecRec) (v : Expr) :
    Prop :=
  v.isNatSuccApp = true → ∀ d, WScoped d (unspec S v) →
    whnf cfg eager env d (unspec S v) = .ok (unspec S v)

/-- A stored rule of the specialised recursor `sr`, for the constructor `c` and `ex` further
arguments: λ-closed, and as the stored rule at the prefix. -/
@[expose] def RuleOK (cfg : CoreConfig) (eager : Bool) (env : Env) (S : Array SpecRec) (sr : SpecRec)
    (c : Name) (ex : Nat) (b : Expr) : Prop :=
  ∃ cv rl w, env.find? sr.recN = some (.recInfo cv sr.mI sr.rP sr.isK sr.rules) ∧
    sr.rules.find? (fun r => r.ctor == c) = some rl ∧ b = closeLams (sr.k + rl.nfields) w ∧
    SpecOK S w 0 ∧ OpenLe cfg eager env (sr.natVar (mkFEnv env) rl) (ex ≤ ·)
      (rawRule S sr cv.levelParams rl) (unspec S w)

/-- A stored rule of the marker for `body` with `k` parameters, for `ex` further arguments: no marker is at its
head. -/
@[expose] def MarkRuleOK (cfg : CoreConfig) (eager : Bool) (env : Env) (S : Array SpecRec) (k : Nat)
    (body : Expr) (ex : Nat) (b : Expr) : Prop :=
  ∃ w, b = closeLams k w ∧ SpecOK S w 0 ∧ OpenLe cfg eager env none (ex ≤ ·) (unspec S body) (unspec S w) ∧
    ¬ MarkHead S w

/-- **The invariant of the loops' state.** -/
structure LoopOK (cfg : CoreConfig) (eager : Bool) (env : Env) (l : LoopState) : Prop where
  lits : l.specs ≠ #[] → LoopEnv env
  specs : ∀ (i : Nat) (sr : SpecRec), l.specs[i]? = some sr → sr.mark = none → SpecWF env l.specs sr
  marks : ∀ (i : Nat) (sr : SpecRec) (body : Expr), l.specs[i]? = some sr → sr.mark = some body →
    MarkWF env l.specs sr body
  specIx : ∀ (e : Expr) (k i : Nat), l.specIx[(e, k)]? = some i → ∃ sr, l.specs[i]? = some sr ∧
    sr.mark = none ∧ sr.projs = [] ∧ sr.k = k ∧ SpecOK l.specs e 0 ∧ sr.out = unspec l.specs e
  projIx : ∀ (i : Nat) (sn : Name) (j i' : Nat), l.projIx[(i, sn, j)]? = some i' →
    ∃ sr, l.specs[i]? = some sr ∧ sr.mark = none ∧
      l.specs[i']? = some { sr with projs := sr.projs ++ [(sn, j)] }
  markIx : ∀ (body : Expr) (k i : Nat), l.markIx[(body, k)]? = some i →
    ∃ sr, l.specs[i]? = some sr ∧ sr.mark = some body ∧ sr.k = k
  ruleC : ∀ (i : Nat) (c : Name) (ex : Nat) (b : Expr), l.ruleC[(i, c, ex)]? = some b →
    ∃ sr, l.specs[i]? = some sr ∧ (sr.mark = none → RuleOK cfg eager env l.specs sr c ex b) ∧
      ∀ body, sr.mark = some body → MarkRuleOK cfg eager env l.specs sr.k body ex b
  markC : ∀ k v, l.markC[k]? = some v → SpecOK l.specs k 0 ∧ SpecOK l.specs v 0 ∧ unspec l.specs v = unspec l.specs k
  coreC : ∀ k v, l.coreC[k]? = some v →
    k.looseBVarsBounded 0 = true ∧ MemoLe cfg eager env l.specs none AnyArgs k v
  whnfC : ∀ k v, l.whnfC[k]? = some v →
    k.looseBVarsBounded 0 = true ∧ MemoLe cfg eager env l.specs none (· = 0) k v ∧
      ¬ MarkHead l.specs v ∧ FinalOK cfg eager env l.specs v
  openCoreC : ∀ k v, l.openCoreC[k]? = some v → MemoLe cfg eager env l.specs l.natVar AnyArgs k v
  openWhnfC : ∀ k v, l.openWhnfC[k]? = some v →
    MemoLe cfg eager env l.specs l.natVar (· = 0) k v ∧ ¬ MarkHead l.specs v ∧
      (isOpen v = false → FinalOK cfg eager env l.specs v)
  outC : ∀ e r, l.outC[e]? = some r → SpecOK l.specs e 0 ∧ r.getD e = unspec l.specs e
  inC : ∀ e e', l.inC[e]? = some e' → SpecOK l.specs e' 0 ∧ unspec l.specs e' = e ∧
    mentionsSpec e' = true

/-- A declaration's loops at its start. -/
theorem LoopOK.empty (b : Bool) : LoopOK cfg eager env { enabled := b } := by
  constructor <;> (intros; simp_all)

/-- The invariant does not read the flag. -/
theorem LoopOK.enabled {l : LoopState} (h : LoopOK cfg eager env l) (b : Bool) :
    LoopOK cfg eager env { l with enabled := b } :=
  { h with }

/-! ### More recursors -/

variable {S S' : Array SpecRec}

theorem unspec_map_grow (hS : SpecsLe S S') {as : List Expr} (h : ∀ a ∈ as, SpecOK S a 0) :
    as.map (unspec S') = as.map (unspec S) :=
  List.map_congr_left fun a ha => unspec_grow hS (h a ha)

theorem MarkWF.grow (hS : SpecsLe S S') {sr : SpecRec} {body : Expr} (h : MarkWF env S sr body) :
    MarkWF env S' sr body where
  projs := h.projs
  ok := h.ok.grow hS
  out := by rw [unspec_grow hS h.ok]; exact h.out
  bd := by rw [unspec_grow hS h.ok]; exact h.bd
  full := by rw [unspec_grow hS h.ok]; exact h.full
  noSpec := h.noSpec
  noVar := h.noVar
  noCtor := h.noCtor
  closed := h.closed

/-- The constant at the head of a well-formed term is known: more of them change nothing. -/
theorem MarkHead.of_grow (hS : SpecsLe S S') {e : Expr} (h : SpecOK S e 0) (hm : MarkHead S' e) : MarkHead S e := by
  obtain ⟨i, sr, hn, hi, hm⟩ := hm
  rw [← mkAppN_getApp e, SpecOK_mkAppN] at h
  cases hf : e.getAppFn with
  | fvar j ty =>
    rw [hf] at hn h
    obtain ⟨sr', hi', -⟩ := h.1 i hn
    have := hS i sr' hi'
    rw [hi] at this
    obtain rfl := Option.some.inj this
    exact ⟨i, sr, by rw [hf]; exact hn, hi', hm⟩
  | _ => rw [hf] at hn; simp [specNum?] at hn

theorem MarkHead.grow (hS : SpecsLe S S') {e : Expr} : MarkHead S e → MarkHead S' e :=
  fun ⟨i, sr, hn, hi, hm⟩ => ⟨i, sr, hn, hS i sr hi, hm⟩

theorem SpecWF.grow (hS : SpecsLe S S') {sr : SpecRec} (h : SpecWF env S sr) : SpecWF env S' sr where
  isRec := h.isRec
  stored := h.stored
  le := h.le
  noCert := h.noCert
  isNat := h.isNat
  size := h.size
  ok a ha := (h.ok a ha).grow hS
  bd := by rw [unspec_map_grow hS h.ok]; exact h.bd
  out := by rw [unspec_map_grow hS h.ok]; exact h.out
  full := by rw [unspec_map_grow hS h.ok]; exact h.full
  root := by obtain ⟨r, h₁, h₂⟩ := h.root; exact ⟨r, hS _ _ h₁, h₂⟩

theorem rawRule_grow (hS : SpecsLe S S') {sr : SpecRec} (h : SpecWF env S sr) (lps : List Name)
    (rl : RecRule) : rawRule S' sr lps rl = rawRule S sr lps rl := by
  unfold rawRule; rw [unspec_map_grow hS h.ok]

theorem MemoLe.grow (hS : SpecsLe S S') {k v : Expr} (h : MemoLe cfg eager env S nv A k v) :
    MemoLe cfg eager env S' nv A k v :=
  ⟨h.key.grow hS, h.val.grow hS, by rw [unspec_grow hS h.key, unspec_grow hS h.val]; exact h.le, fun hm => by
    rw [unspec_grow hS h.key, unspec_grow hS h.val]; exact h.mark (hm.of_grow hS h.val)⟩

theorem FinalOK.grow (hS : SpecsLe S S') {v : Expr} (hv : SpecOK S v 0)
    (h : FinalOK cfg eager env S v) : FinalOK cfg eager env S' v := fun hs d hw => by
  rw [unspec_grow hS hv] at hw ⊢; exact h hs d hw

theorem RuleOK.grow (hS : SpecsLe S S') {sr : SpecRec} (hsr : SpecWF env S sr) {c : Name} {ex : Nat}
    {b : Expr} (h : RuleOK cfg eager env S sr c ex b) : RuleOK cfg eager env S' sr c ex b := by
  obtain ⟨cv, rl, w, h₁, h₂, h₃, h₄, h₅⟩ := h
  exact ⟨cv, rl, w, h₁, h₂, h₃, h₄.grow hS, by rw [rawRule_grow hS hsr, unspec_grow hS h₄]; exact h₅⟩

theorem MarkRuleOK.grow (hS : SpecsLe S S') {k : Nat} {body : Expr} (hb : SpecOK S body 0) {ex : Nat} {b : Expr}
    (h : MarkRuleOK cfg eager env S k body ex b) : MarkRuleOK cfg eager env S' k body ex b := by
  obtain ⟨w, h₁, h₂, h₃, h₄⟩ := h
  exact ⟨w, h₁, h₂.grow hS, by rw [unspec_grow hS hb, unspec_grow hS h₂]; exact h₃,
    fun hm => h₄ (hm.of_grow hS h₂)⟩

/-- **One more specialised constant keeps the invariant.** -/
theorem LoopOK.push {l : LoopState} (h : LoopOK cfg eager env l) (hE : LoopEnv env) {sr : SpecRec}
    (hsr : sr.mark = none → SpecWF env (l.specs.push sr) sr)
    (hmk : ∀ body, sr.mark = some body → MarkWF env (l.specs.push sr) sr body) :
    LoopOK cfg eager env { l with specs := l.specs.push sr } := by
  have hS := SpecsLe.push l.specs sr
  refine
    { lits := fun _ => hE
      specs := fun i sr' hi hm => ?_
      marks := fun i sr' body hi hm => ?_
      specIx := fun e k i hi => ?_
      projIx := fun i sn j i' hi => ?_
      markIx := fun b k i hi => ?_
      ruleC := fun i c ex b hi => ?_
      markC := fun k v hk => ?_
      coreC := fun k v hk => ⟨(h.coreC k v hk).1, (h.coreC k v hk).2.grow hS⟩
      whnfC := fun k v hk => ⟨(h.whnfC k v hk).1, (h.whnfC k v hk).2.1.grow hS,
        fun hm => (h.whnfC k v hk).2.2.1 (hm.of_grow hS (h.whnfC k v hk).2.1.val),
        (h.whnfC k v hk).2.2.2.grow hS (h.whnfC k v hk).2.1.val⟩
      openCoreC := fun k v hk => (h.openCoreC k v hk).grow hS
      openWhnfC := fun k v hk => ⟨(h.openWhnfC k v hk).1.grow hS,
        fun hm => (h.openWhnfC k v hk).2.1 (hm.of_grow hS (h.openWhnfC k v hk).1.val), fun ho =>
        ((h.openWhnfC k v hk).2.2 ho).grow hS (h.openWhnfC k v hk).1.val⟩
      outC := fun e r he => ?_
      inC := fun e e' he => ?_ }
  · rw [Array.getElem?_push] at hi
    split at hi
    · obtain rfl := Option.some.inj hi; exact hsr hm
    · exact (h.specs i sr' hi hm).grow hS
  · rw [Array.getElem?_push] at hi
    split at hi
    · obtain rfl := Option.some.inj hi; exact hmk body hm
    · exact (h.marks i sr' body hi hm).grow hS
  · obtain ⟨sr', h₁, h₀, h₂, h₃, h₄, h₅⟩ := h.specIx e k i hi
    exact ⟨sr', hS _ _ h₁, h₀, h₂, h₃, h₄.grow hS, by rw [unspec_grow hS h₄]; exact h₅⟩
  · obtain ⟨sr', h₁, h₀, h₂⟩ := h.projIx i sn j i' hi
    exact ⟨sr', hS _ _ h₁, h₀, hS _ _ h₂⟩
  · obtain ⟨sr', h₁, h₂⟩ := h.markIx b k i hi
    exact ⟨sr', hS _ _ h₁, h₂⟩
  · obtain ⟨sr', h₁, h₂, h₃⟩ := h.ruleC i c ex b hi
    exact ⟨sr', hS _ _ h₁, fun hm => (h₂ hm).grow hS (h.specs i sr' h₁ hm),
      fun body hm => (h₃ body hm).grow hS (h.marks i sr' body h₁ hm).ok⟩
  · obtain ⟨h₁, h₂, h₃⟩ := h.markC k v hk
    exact ⟨h₁.grow hS, h₂.grow hS, by rw [unspec_grow hS h₁, unspec_grow hS h₂]; exact h₃⟩
  · obtain ⟨h₁, h₂⟩ := h.outC e r he
    exact ⟨h₁.grow hS, by rw [unspec_grow hS h₁]; exact h₂⟩
  · obtain ⟨h₁, h₂, h₃⟩ := h.inC e e' he
    exact ⟨h₁.grow hS, by rw [unspec_grow hS h₁]; exact h₂, h₃⟩

theorem LoopOK.fulls {l : LoopState} (h : LoopOK cfg eager env l) : OutsFull l.specs :=
  fun j sr hj i hi => by
    cases hm : sr.mark with
    | none =>
      have := h.specs j sr hj hm
      rw [this.out]
      exact hasLooseBVar_mkAppN.mpr (.inr (this.full i hi))
    | some body => rw [(h.marks j sr body hj hm).out]; exact (h.marks j sr body hj hm).full i hi

theorem LoopOK.outs {l : LoopState} (h : LoopOK cfg eager env l) : OutsOK l.specs := fun j sr hj => by
  cases hm : sr.mark with
  | none =>
    have := h.specs j sr hj hm
    rw [this.out, bounded_mkAppN_iff]
    exact ⟨rfl, this.bd⟩
  | some body => rw [(h.marks j sr body hj hm).out]; exact (h.marks j sr body hj hm).bd

end ConLeche.Cached
