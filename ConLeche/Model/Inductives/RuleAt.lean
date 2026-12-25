module

public import ConLeche.Model.Inductives.RecursorTypes
import ConLeche.Verify.Inductives.StreamRecsInv
import ConLeche.Verify.Cached.BlockPushes
import ConLeche.Verify.CheckerF
import ConLeche.Verify.Extend.Inversions
import ConLeche.Model.Capstone
import ConLeche.Semantics.EvalGen
import ConLeche.Verify.Inductives.RunInversions

public section

/-!
# A stored recursor rule and its generated counterpart

`RuleAt` places a stored recursor rule in the generator's output: the recursor, the class it
eliminates, the constructor the rule is for, and the generated right-hand side, with the facts
the checker established when it compared the two.  `ruleAt` provides one for every rule of a
checked block.  The remaining lemmas read the stored recursor in a model: its right-hand side
has the generated rule's value (`RuleAt.read`, `RuleAt.instantiate`), and its type's telescope
up to the major is the generated algebra's prefix, indices and major (`RuleAt.fit`,
`RuleAt.full`, `RuleAt.first`).  The rule proofs that follow (`Arguments` to `FiringLaws`)
consume them.
-/

namespace ConLeche.Model

variable {lim : Nat}
open Sem SetModel SetTheory Tower

universe w

section
variable {V : Type w} {M : Name → List Nat → V} {ψ : Name → Nat} {σ : Nat → V} {ρ : BVarIdx → V}
  [SetTheory V]

/-- Equal telescopes of length `n` have equal prefixes of length `k ≤ n`. -/
theorem teleEq_prefix {A B : Expr} {n k : Nat}
    (ha : (A.stripPis n).isSome = true) (hb : (B.stripPis n).isSome = true)
    (h : TeleEq (evalTele M ψ σ n ρ A) (evalTele M ψ σ n ρ B)) (le : k ≤ n) :
    TeleEq (evalTele M ψ σ k ρ A) (evalTele M ψ σ k ρ B) := by
  induction k generalizing A B n ρ with
  | zero => trivial
  | succ k ih =>
    cases n with
    | zero => exact nomatch le
    | succ n =>
      obtain ⟨_, _, rfl, fa⟩ := stripPis_succ ha
      obtain ⟨_, _, rfl, fb⟩ := stripPis_succ hb
      have ⟨e, cont⟩ := TeleEq_cons.mp h
      exact TeleEq_cons.mpr ⟨e, fun x hx => ih (ρ := push x ρ) fa fb (cont x hx) (Nat.le_of_succ_le_succ le)⟩

end

section
variable {V : Type w} {M : Name → List Nat → V} {ψ : Name → Nat} {σ : Nat → V} {ρ : BVarIdx → V}
  [SetTheory V]

/-- A telescope's value depends only on the assignment of the level parameters it mentions. -/
theorem evalTele_level_congr {φ : Name → Nat} {ps : List Name} (eq : ∀ p ∈ ps, ψ p = φ p)
    {e : Expr} (h : e.allLevelParamsDefined ps = true) (n : Nat) :
    evalTele M ψ σ n ρ e = evalTele M φ σ n ρ e := by
  induction n generalizing e ρ with
  | zero => rfl
  | succ n ih =>
    cases e <;> simp only [evalTele] <;>
      try exact congrArg (TeleS.cons empty) (funext fun _ => evalTele_bvar0 _ _ _)
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    rw [eval_congr_φ eq ρ h.1]
    exact congrArg (TeleS.cons _) (funext fun x => ih (ρ := push x ρ) h.2)

end

section
variable {V : Type w} {M : Name → List Nat → V} {ψ : Name → Nat} {σ : Nat → V} {τ : Nat → V}
  {ρ : BVarIdx → V} [SetTheory V]

/-- An evaluated telescope that equals an opened binder list `bs ++ cs` equals the opened `bs`
on its first `bs.length` binders. -/
theorem evalTele_openTele_prefix (bs cs : List Expr) {d : Nat} {e : Expr} {ρ' : BVarIdx → V}
    (strip : (e.stripPis (bs ++ cs).length).isSome = true)
    (eq : evalTele M ψ σ (bs ++ cs).length ρ e = openTele M ψ ρ' τ d (bs ++ cs)) :
    evalTele M ψ σ bs.length ρ e = openTele M ψ ρ' τ d bs := by
  induction bs generalizing ρ τ d e with
  | nil => rfl
  | cons b bs ih =>
    rw [List.cons_append, List.length_cons] at strip
    obtain ⟨A, B, rfl, rest⟩ := stripPis_succ strip
    simp only [List.cons_append, List.length_cons, evalTele, openTele, TeleS.cons.injEq] at eq
    simp only [List.length_cons, evalTele, openTele]
    rw [eq.1]
    refine congrArg (TeleS.cons _) (funext fun x => ?_)
    have tail := congrFun eq.2 x
    exact ih (τ := setF τ d x) (d := d + 1) (ρ := push x ρ) rest tail

end

end ConLeche.Model

namespace ConLeche.Model.IndSig
open Sem SetModel SetTheory Tower

universe w
variable {V : Type w} [SetTheory V] {env env₂ : Env} {block : List ConstantInfo}

section

variable {raw : BlockShape} (I : IndSig lim env block raw env₂)

/-- The generator's constructor list of class `c` is `I.branches c`. -/
theorem branchList (c : Fin I.gen.Ms.length) : I.gen.g.ctors.getD c [] = I.branches c := by
  have lt : c.val < I.gen.ctors.length := by rw [(classesCtors_run I.gen.hctors).1]; exact c.isLt
  change I.gen.ctors.getD c [] = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt]
  rfl

/-- Class `c`'s major lists branch `j`'s constructor and field count at position `j`. -/
theorem branchAt (c : Fin I.gen.Ms.length) (j : Fin (I.branches c).length) :
    (I.row c).ctors[j.val]? = some (((I.branches c).get j).cv, ((I.branches c).get j).nF) := by
  have ⟨len, each⟩ := classCtorsOf_run (I.branchRun c)
  have lt := Nat.lt_of_lt_of_eq j.isLt len
  have ⟨x, hx, ⟨run⟩⟩ := each _ _ (List.getElem?_eq_getElem lt)
  rw [List.getElem?_eq_getElem j.isLt, Option.some.injEq] at hx
  subst x
  rw [List.getElem?_eq_getElem lt]
  exact congrArg some (congrArg (fun x : ClassCtor => (x.cv, x.nF)) run.hx).symm

/-- **A stored rule, located**: rule `rl` of the stored recursor `r` is the rule of branch `j`
of class `c`, with generated right-hand side `gen` and generated type `type`, and the checker's
facts about both. -/
structure RuleAt (r : RecShape) (rl : RecRule) where
  /-- the recursor's position in the block's recursors -/
  i : Fin I.p.recs.length
  /-- the class the recursor eliminates -/
  c : Fin I.gen.Ms.length
  /-- the constructor the rule is for, among the class's branches -/
  j : Fin (I.branches c).length
  /-- the generated right-hand side -/
  gen : Expr
  record : I.p.recs[i.val]? = some r
  slot : I.gen.rd.recCls[i.val]? = some c.val
  levels : r.cvR.levelParams = recLps I.p
  prefixLen : r.rP = I.gen.pre.length
  major : r.mI = r.rP + (I.row c).nIdx
  ctor : rl.ctor = ((I.branches c).get j).cv.name
  arity : rl.nfields = ((I.branches c).get j).nF
  fire : recFire I.p r = generatedFire (I.row c) r.rP
  flag : r.isK = recKExpected I.p (I.row c)
  generated : classGenRule I.gen.g (classRecOf I.gen.rd.recCls I.gen.cvGs)
    (r.cvR.levelParams.map .param) c ((I.branches c).get j) = some gen
  closed : gen.hasFvar = false
  bound : gen.looseBVarsBounded 0 = true
  resolved : gen.constsResolve I.bareEnv = true
  defined : gen.allLevelParamsDefined r.cvR.levelParams = true
  inferred : ∃ ty, inferTypeCore (.verified lim) false I.bareEnv 0 gen = .ok ty
  /-- the generated recursor type -/
  type : Expr
  generatedTy : classGenRecTy I.gen.g c = some type
  checkedTy : classConstOk (pureOps (.verified lim)) (mkFEnv I.headEnv) {r.cvR with type} = .ok ()
  /-- the stored type is the generated one, or the checker compared them -/
  compareTy : r.cvR.type = type ∨ recTyCheck (pureOps (.verified lim)) (mkFEnv I.bareEnv)
    r.cvR.name r.cvR.levelParams (r.mI + 1) r.cvR.type type = .ok ()
  /-- the stored right-hand side is the generated one, or the checker compared them -/
  compare : rl.rhs = gen ∨ ruleAgree (pureOps (.verified lim)) (mkFEnv I.bareEnv)
    r.cvR.name rl.ctor r.cvR.levelParams rl.rhs gen = .ok ()

/-- **Every stored rule of a checked block is located** in the generator's output. -/
theorem ruleAt (scope : ClassGenScoped I.gen.g) {r : RecShape} (hr : r ∈ I.p.recs)
    {rl : RecRule} (hl : rl ∈ r.rules) : Nonempty (I.RuleAt r rl) := by
  have ⟨k, hk⟩ := List.getElem?_of_mem hr
  let i : Fin I.p.recs.length := ⟨k, (List.getElem?_eq_some_iff.mp hk).1⟩
  have lt : k < I.out.length := by rw [I.gen.out_length]; exact i.isLt
  have ⟨rc, cls, G, rhs, hrc, hcls, _, ho, gt, hp, hm, ok, rules⟩ := I.gen.out_at lt
  have er := Option.some.inj (hrc.symm.trans hk)
  subst rc
  have ⟨c, hc⟩ := I.positions i
  have ec := Option.some.inj (hcls.symm.trans hc)
  subst cls
  rw [I.rowEq c] at ho hm
  have bare := I.bareEq
  unfold headEnv at bare
  rw [I.branchList c, bare] at rules
  have ⟨len, every⟩ := classRulesOk_run rules
  have h := (streamRecsCheck_inv I.stream).2 k r _ hk (by rw [ruleOut_getElem?, ho]; rfl)
  let o := ({r.cvR with type := G}, I.row c, rhs)
  have ⟨nested, chk⟩ := streamRecCheck_of_ruleOut (p := I.p) (g := o) h
  rcases chk with nil | chk
  · rw [nil] at hl; exact nomatch hl
  have ⟨shape, _, cmp⟩ := streamRecCheck_inv chk
  have ⟨size, agree⟩ := streamRulesCheck_inv (streamRecCompare_inv cmp).2
  have ⟨j, hj⟩ := List.getElem?_of_mem hl
  have hj' : j < (I.branches c).length := by
    rw [← len]
    exact Nat.lt_of_lt_of_eq (List.getElem?_eq_some_iff.mp hj).1 size
  let l : Fin (I.branches c).length := ⟨j, hj'⟩
  have ⟨gen, out, hg, genEq, ⟨run⟩⟩ := every _ _ (List.getElem?_eq_getElem hj')
  have ⟨tgt, small⟩ := I.major k r _ hk ho
  have fire : recFire I.p r = generatedFire (I.row c) r.rP := by
    unfold generatedFire
    cases e : (I.row c).member with
    | none =>
      change streamNestedOk _ _ _ (generatedFire (I.row c) _) = true at nested
      simp only [generatedFire, e] at nested
      exact recFire_nested (by simp [tgt, e]) nested
    | some a =>
      unfold recFire
      rw [ite_eq_left (by rw [tgt, e]; exact small a e)]
  have names := congrArg (fun ns : List Name => ns[j]?) (streamRulesShape_names shape)
  change (r.rules.map RecRule.ctor)[j]? = ((I.row c).ctors.map (·.1.name))[j]? at names
  rw [List.getElem?_map, hj, List.getElem?_map, I.branchAt c l] at names
  have outEq := run.hout
  subst out
  have defined := run.hlp
  have resolved := run.hres
  have inf := run.htyR
  have compare := (agree j rl gen hj hg).2
  rw [constsResolveF_eq] at resolved
  rw [pureOps_inferType, mkFEnv_env] at inf
  exact ⟨⟨i, c, l, gen, hk, hc, I.gen.lps_eq _ (List.mem_of_getElem? ho),
    hp.trans (ClassGen.prefixBinders_scoped scope scope.pre).1.symm, hm,
    Option.some.inj names, streamRulesShape_inv shape j _ _ hj (I.branchAt c l), fire,
    streamKCheck_inv I.flags _ _ _ hk ho, genEq, run.hfv, run.hbv, resolved, defined,
    ⟨_, inf⟩, G, gt, ok, (streamRecCompare_inv cmp).1, compare⟩⟩

variable {I} {r : RecShape} {rl : RecRule}

/-- In a model of the environment with the rule-less recursors, the stored right-hand side is
well denoted and has the generated right-hand side's value. -/
theorem RuleAt.read (q : I.RuleAt r rl) (b : EnvModel V I.bareEnv) (ψ : Name → Nat) :
    WellDenoted b.M ψ σ₀ ρ₀ rl.rhs ∧ evalS b.M ψ rl.rhs = evalS b.M ψ q.gen := by
  have claims := harvestClaims (lim := lim) b.normalize b.normalize_offBase ψ
  have ag : AgreeOn I.bareEnv b.normalize.M b.M := fun n hn => (b.normalize_agree n hn).symm
  have fg := frame0_of_closed q.closed q.bound
  have vg := fvarsOk_of_nil (M := b.normalize.M) (φ := ψ) (σ := σ₀)
    (Expr.fvarLeaves_eq_nil_of_not_hasFvar q.closed)
  rcases q.compare with eq | cmp
  · have ⟨_, inf⟩ := q.inferred
    rw [eq]
    exact ⟨(WD_congr_M ag ρ₀ q.resolved).mp (claims.infer inf fg σ₀ vg).1, rfl⟩
  have ⟨bs, fs, _, _, cr, ts, tg, is, ig, ty, e⟩ := ruleAgree_inv cmp
  rw [constsResolveF_eq] at cr
  rw [pureOps_inferType, mkFEnv_env] at is ig
  rw [pureOps_isDefEq, mkFEnv_env] at ty e
  have vs := fvarsOk_of_nil (M := b.normalize.M) (φ := ψ) (σ := σ₀)
    (Expr.fvarLeaves_eq_nil_of_not_hasFvar fs)
  have ⟨ws, hs, ms⟩ := claims.infer is (frame0_of_closed fs bs) σ₀ vs
  have ⟨wg, hg, mg⟩ := claims.infer ig fg σ₀ vg
  have ⟨tsf, tsl⟩ := infer_closed b.wf is fs bs
  have ⟨tgf, tgl⟩ := infer_closed b.wf ig q.closed q.bound
  have t := (claims.defeq ty).types tsf tgf (fvarsOk_of_nil tsl) (fvarsOk_of_nil tgl) hs hg
  refine ⟨(WD_congr_M ag ρ₀ cr).mp ws, ?_⟩
  unfold evalS
  rw [← eval_congr_M ag ρ₀ cr, ← eval_congr_M ag ρ₀ q.resolved]
  exact (claims.defeq e).atType (frame0_of_closed fs bs) fg vs vg ws wg hg.2 (t ▸ ms) mg

/-- `RuleAt.read` at a level instantiation `us`: the generated right-hand side is then read at
the recursor's level assignment `I.recAssign (lv ψ us)`. -/
theorem RuleAt.instantiate (q : I.RuleAt r rl) (b : EnvModel V I.bareEnv)
    (ψ : Name → Nat) {us : List Level} (hl : us.length = r.cvR.levelParams.length) :
    WellDenoted b.M ψ σ₀ ρ₀ (rl.rhs.instantiateLevelParams r.cvR.levelParams us) ∧
    evalS b.M ψ (rl.rhs.instantiateLevelParams r.cvR.levelParams us) =
      evalS b.M (I.recAssign (lv ψ us)) q.gen := by
  have ⟨wd, eq⟩ := q.read b (Level.substFn ψ r.cvR.levelParams us)
  refine ⟨(WD_instLevels _ _ _ _).mpr wd, ?_⟩
  unfold evalS at eq ⊢
  rw [eval_instLevels, eq, ← eval_instLevels, eval_instLevels_assign hl q.defined, q.levels]
  rfl

end

section

variable {raw : BlockShape} {I : IndSig lim env block raw env₂} {r : RecShape} {rl : RecRule}
  {M : Name → List Nat → V} {ψ : Name → Nat} {σ : Nat → V} {ρ : BVarIdx → V}

theorem bareMono (I : IndSig lim env block raw env₂) (n : Name) (h : (I.headEnv.find? n).isSome) :
    (I.bareEnv.find? n).isSome := by
  have ⟨cs, eq, _⟩ := consBlockRecsBare_layout I.p 0 (I.out.map fun t => (t.1, t.2.1.nIdx)) I.headEnv
  rw [bareEnv, eq]
  change ((cs.reverse ++ I.headEnv.consts).find? (·.name == n)).isSome = true
  rw [List.find?_append]
  cases cs.reverse.find? (·.name == n) with
  | none => exact h
  | some => rfl

variable (q : I.RuleAt r rl)
include q

/-- The stored and generated recursor types have equal telescopes up to the major. -/
theorem RuleAt.domains (b : EnvModel V I.headEnv) (a : EnvModel V I.bareEnv)
    (ag : AgreeOn I.headEnv b.M a.M) (ψ : Name → Nat) {k : Nat} (le : k ≤ r.mI + 1) :
    TeleEq (teleS a.M ψ k r.cvR.type) (teleS b.M ψ k q.type) := by
  have ck := I.checkedRec (List.mem_of_getElem? q.record)
  have ⟨_, _, _, _, _, _, _, cs, _⟩ := checkConstantVal_inv ck
  have ⟨_, _, bg, fg, _, cg, _, _, inf, sort⟩ := classConstOk_inv q.checkedTy
  change q.type.constsResolve I.headEnv = true at cg
  have sa : AgreeOn I.headEnv a.normalize.M a.M :=
    fun n hn => (a.normalize_agree n (I.bareMono n hn)).symm
  have sb : AgreeOn I.headEnv a.normalize.M b.M :=
    fun n hn => (sa n hn).trans (ag n hn).symm
  unfold teleS
  rw [← evalTele_congr_M sa _ _ cs, ← evalTele_congr_M sb _ _ cg]
  rcases q.compareTy with eq | cmp
  · rw [eq]
    exact TeleEq.refl _
  have ba : AgreeOn I.headEnv b.normalize.M a.normalize.M :=
    fun n hn => (b.normalize_agree n hn).symm.trans (sb n hn).symm
  have wd := checkedType b.normalize b.normalize_offBase ck ψ
  have wg := (sortRow (harvestClaims (lim := lim) b.normalize b.normalize_offBase ψ) b.wf inf sort fg bg).1
  have ⟨_, _, _, _, _, _, as, _, bs, _, oa, ob, ds, _⟩ := recTyCheck_inv cmp
  refine teleEq_prefix (stripPis_isSome_of_openPisAtFvars _ oa)
    (stripPis_isSome_of_openPisAtFvars _ ob) ?_ le
  apply teleEq_of_defEq_domains (a := r.cvR) (b := {r.cvR with type := q.type})
    (harvestClaims (lim := lim) a.normalize a.normalize_offBase ψ) (checkConstantVal_closed ck) ⟨fg, bg⟩
    ((WD_congr_M ba ρ₀ cs).mp wd.1) ((WD_congr_M ba ρ₀ cg).mp wg) oa ob
  intro i hi
  have ⟨u, v, hu, hv, he⟩ := recDomsAt_inv ds i (Nat.zero_le _) (by simpa using hi)
  rw [pureOps_isDefEq, mkFEnv_env] at he
  exact ⟨u, v.fvarTypeD, hu, by rw [List.getElem?_map, hv]; rfl, by rw [Nat.zero_add]; exact he⟩

/-- The stored recursor type at a level instantiation `us` and the generated type at the
recursor's level assignment admit the same arguments up to the major. -/
theorem RuleAt.fit (b : EnvModel V I.headEnv) (a : EnvModel V I.bareEnv)
    (ag : AgreeOn I.headEnv b.M a.M) (ψ : Name → Nat) {us : List Level}
    (hu : us.length = r.cvR.levelParams.length) {k : Nat} (le : k ≤ r.mI + 1) (xs : List V) :
    FitsS (teleS a.M ψ k (r.cvR.type.instantiateLevelParams r.cvR.levelParams us)) xs ↔
      FitsS (teleS b.M (I.recAssign (lv ψ us)) k q.type) xs := by
  have ck := I.checkedRec (List.mem_of_getElem? q.record)
  have ⟨_, _, _, _, _, _, hs, _⟩ := checkConstantVal_inv ck
  have eq := q.domains b a ag (I.recAssign (lv ψ us)) le
  unfold recAssign lv at eq ⊢
  rw [← q.levels] at eq ⊢
  unfold teleS
  rw [evalTele_instLevels, ← evalTele_level_congr (assign_map_eval ψ _ _ hu) hs]
  exact eq.fitsS_iff

end

section

variable {raw : BlockShape} {I : IndSig lim env block raw env₂} {r : RecShape} {rl : RecRule}
  {M : Name → List Nat → V} {ψ : Name → Nat} {σ τ : Nat → V} {ρ : BVarIdx → V}

variable (q : I.RuleAt r rl) (scope : ClassGenScoped I.gen.g)
include q scope

/-- The generated recursor type opens as the prefix, the class's index binders and the major
binder. -/
theorem RuleAt.opened (M : Name → List Nat → V) (φ : Name → Nat) :
    ∃ ds maj, I.gen.g.major q.c I.gen.pre.length = some (ds, maj) ∧
      ds.length = (I.row q.c).nIdx ∧
      (q.type.stripPis (r.mI + 1)).isSome = true ∧
      HEq (teleS M φ (r.mI + 1) q.type)
        (openTele M φ ρ₀ σ₀ 0
          (I.gen.pre ++ ds.map I.gen.g.binder ++ [maj])) := by
  have ⟨s, _, slot, _, pre⟩ := I.motiveAt scope q.c
  have mot : I.gen.g.nP + (ClassRead.motiveSlot ⟨I.gen.g.slots, []⟩ q.c).getD 0 <
      I.gen.g.pre.length := by
    change I.p.nP + (I.gen.rd.motiveSlot q.c).getD 0 < I.gen.pre.length
    rw [slot]
    exact (List.getElem?_eq_some_iff.mp pre).1
  have ⟨ds, maj, gen, len, strip, eq, _⟩ := evalTele_classGenRecTy (M := M)
    (φ := φ) scope q.generatedTy mot σ₀ ρ₀
  rw [I.rowEq q.c] at len strip eq
  rw [q.major, q.prefixLen]
  exact ⟨ds, maj, gen, len, strip, eq⟩

/-- **Arguments up to the major**: they fit the generated recursor type exactly when they are a
fitting prefix `xs`, indices of the class and a major of the algebra at `xs`. -/
theorem RuleAt.full (M : Name → List Nat → V) (ls : List Nat) {xs args : List V}
    (hx : xs.length = r.rP) (ha : args.length = r.mI - r.rP) (x : V) :
    FitsS (teleS (I.heads M) (I.recAssign ls) (r.mI + 1) q.type) (xs ++ args ++ [x]) ↔
      FitsS (I.recPrefix M ls) xs ∧ FitsS ((I.algebra M ls xs).indices q.c) args ∧
        x ∈ˢ (I.algebra M ls xs).major q.c args := by
  have ⟨ds, maj, gen, len, _, eq⟩ := q.opened scope (I.heads M) (I.recAssign ls)
  rw [q.prefixLen] at hx
  rw [q.major, Nat.add_sub_cancel_left] at ha
  have hp := (ClassGen.prefixBinders_scoped scope scope.pre).1
  have ⟨ty, op, _, _, indices, major⟩ := eval_classMajor (M := I.heads M) (φ := I.recAssign ls)
    scope q.c.isLt (by change I.gen.g.nP ≤ I.gen.g.pre.length; rw [hp]; omega)
    gen (setFs σ₀ 0 xs) ρ₀
  rw [I.rowEq q.c] at op indices major
  change instPisWith (I.row q.c).ds (I.gen.formerTysC.getD q.c default) = some ty at op
  have hlen : r.mI + 1 = (I.gen.pre ++ ds.map I.gen.g.binder ++ [maj]).length := by
    simp [q.major, q.prefixLen, len, Nat.add_assoc]
  rw [FitsS_of_heq hlen eq, List.append_assoc, List.append_assoc,
    FitsS_openTele_append _ _ _ _ _ hx, Nat.zero_add,
    FitsS_openTele_append _ _ _ _ _ (by rw [List.length_map, len]; exact ha),
    FitsS_of_heq (by rw [List.length_map, len]) indices]
  simp only [algebra, op, Option.getD_some, openTele, FitsS_cons, major args ha, FitsS, and_true]
  rfl

/-- The generated recursor type's first `r.rP` binders are the recursor prefix. -/
theorem RuleAt.first (M : Name → List Nat → V) (φ : Name → Nat) :
    HEq (teleS M φ r.rP q.type) (openTele M φ ρ₀ σ₀ 0 I.gen.pre) := by
  have ⟨ds, maj, _, len, strip, eq⟩ := q.opened scope M φ
  have hlen : r.mI + 1 = (I.gen.pre ++ ds.map I.gen.g.binder ++ [maj]).length := by
    simp [q.major, q.prefixLen, len, Nat.add_assoc]
  rw [hlen] at strip eq
  rw [q.prefixLen]
  unfold teleS at eq ⊢
  rw [List.append_assoc] at strip eq
  exact heq_of_eq (evalTele_openTele_prefix I.gen.pre _ strip (eq_of_heq eq))

end

end ConLeche.Model.IndSig
