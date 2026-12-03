module

public import ConLeche.Verify.Inductives.GenRecRun
public import ConLeche.Verify.Inductives.ClassGenScope
public import ConLeche.Verify.Inductives.StreamRecsInv
import ConLeche.Verify.ExceptBind
import ConLeche.Verify.CheckerF

public section

/-!
# An accepted inductive block, declaratively (task #646)

`BlockSpec` is what an accepted block IS, in the generator's walked form: the block at its
telescopes (`p`: parameters, level parameters, the members' former and constructor records,
the stream's recursor records, the elimination flag), the generator's class data (`g`:
`ClassGen`, per class its constructors with declared type `tyD`, walked telescope `tyN` and
field kinds), the class of each stream recursor (`recCls`), the generated recursor constants
(`cvGs`) and the generated rules (`out`).  The environments of the install are functions of it
(`BlockSpec.env₁`, `envC`, `installed`).

`SpecWF env s` collects, once, the facts about such a block that the run establishes and the
proofs read: the records' level parameters and names, the stage environments' well-formedness,
the constructors' shape, the recursor types (each stream type checked and definitionally equal
to the generated one), the generator's scoping, the elimination and layout, the member classes,
and the stream's comparison with the generated recursors.  The acceptance theorem
(`RunView.specWF`, `accept`: `Verify/Inductives/BlockAccept`) proves it for every accepted
block; DESIGN task #646 lists the fields still to come.

The statement is about kernel functions and syntax, with no model: `Verify/*`.
-/

namespace ConLeche

/-- **An accepted inductive block, declaratively** (see the module docstring). -/
structure BlockSpec where
  /-- the block at its telescopes, as the formers' check completed it -/
  p : BlockShape
  /-- the formers' recursion flag (their capabilities) -/
  isRec : Bool
  /-- the generator's class data, in walked form -/
  g : ClassGen
  /-- the class of each stream recursor, in stream order -/
  recCls : List Nat
  /-- the generated recursor constants (the stream's names and levels, the generated types) -/
  cvGs : List ConstantVal
  /-- the generated family: per recursor its constant, major and rule right-hand sides -/
  out : List (ConstantVal × TargetMajor × List Expr)

namespace BlockSpec

/-- The environment with the block's formers (the stream's declared records). -/
@[expose] def env₁ (s : BlockSpec) (env : Env) : Env :=
  consBlockInds s.p s.isRec (s.p.members.map (·.declared)) 0 env

/-- The environment with the formers and the constructors. -/
@[expose] def envC (s : BlockSpec) (env : Env) : Env :=
  consBlockCtors s.p.nP s.p.ctorGroups (s.env₁ env)

/-- The installed environment: the stream's recursors over the constructors, then the
projection tables `Q`. -/
@[expose] def installed (s : BlockSpec) (env : Env) (Q : List ProjTable) : Env :=
  (consBlockRecsT s.p 0 (streamRecs s.p.recs s.out) (s.envC env)).pushDelta [] Q

end BlockSpec

/-- **What the run establishes about an accepted block**, stated once (see the module
docstring; DESIGN task #646 lists the fields still to come). -/
structure SpecWF (env : Env) (s : BlockSpec) : Prop where
  /-- every former and constructor record carries the block's level parameters -/
  lps : ∀ ms ∈ s.p.members, ms.cvT.levelParams = s.p.lps
  ctorLps : ∀ c ∈ s.p.allCtors, c.1.levelParams = s.p.lps
  /-- the names are distinct and unreserved -/
  nodup : s.p.memberNames.Nodup
  nodupC : (s.p.allCtors.map (·.1.name)).Nodup
  unresM : ∀ ms ∈ s.p.members, reservedBasisNames.contains ms.cvT.name = false
  unresC : ∀ c ∈ s.p.allCtors, reservedBasisNames.contains c.1.name = false
  unresR : ∀ rc ∈ s.p.recs, reservedBasisNames.contains rc.cvR.name = false
  /-- the stage environments are well formed -/
  wf₁ : EnvWF (s.env₁ env)
  wfC : EnvWF (s.envC env)
  /-- constructor `j` of member `c`: checked at the formers' environment, closed, and past its
  parameters and fields an application of its member at the block's levels and the parameter
  variables -/
  ctor : ∀ (c j : Nat) (ms : MemberShape) (ct : ConstantVal × Nat),
    s.p.members[c]? = some ms → ms.ctors[j]? = some ct →
    checkConstantVal (pureOps .verified) (s.env₁ env) ct.1 = .ok () ∧
    ct.1.type.looseBVarsBounded 0 = true ∧ ct.1.type.hasFvar = false ∧
    ∃ bs es, ct.1.type.stripPis (s.p.nP + ct.2)
      = some (bs, Expr.mkAppN (.const ms.cvT.name (s.p.lps.map .param))
          (structPsAt ct.2 s.p.nP ++ es))
  /-- the generator reads the block's parameter count -/
  gnP : s.g.nP = s.p.nP
  /-- every stream recursor: its class, its generated constant (the record's name and levels
  over `classGenRecTy`, checked at the constructors' environment), and the stream's type
  definitionally equal to the generated one -/
  recsLen : s.cvGs.length = s.p.recs.length
  recTy : ∀ (i : Nat) (rc : RecShape), s.p.recs[i]? = some rc →
    ∃ c cvG, s.recCls[i]? = some c ∧ s.cvGs[i]? = some cvG ∧
      Nonempty (ClassRecTyRun .verified (mkFEnv (s.envC env)) s.g s.p.k rc c cvG) ∧
      isDefEqCore .verified false (s.envC env) 0 rc.cvR.type cvG.type = .ok true
  /-- the stream's recursor records are checked at the constructors' environment -/
  recChecked : ∀ rc ∈ s.p.recs,
    ∃ a b c, checkConstantVal (pureOps .verified) (s.envC env) rc.cvR a b c = .ok ()
  /-- the generator's inputs are scoped (parameters, class data, walked and declared telescopes,
  the shared prefix) -/
  genScoped : ClassGenScoped s.g
  /-- a member class is its member at the block's levels and the generator's parameters, its
  former type the member's -/
  memberCls : ∀ (cls t : Nat), (s.g.cls.getD cls default).member = some t →
    ∃ ms, s.p.members[t]? = some ms ∧ s.g.cls.getD cls default =
      ({ ind := s.p.memberNames.getD t Name.anonymous, lvls := s.p.lps.map Level.param,
         ds := s.g.params, nPc := s.p.nP, nIdx := ms.nIdx, ctors := ms.ctors,
         member := some t, nfs := (s.g.cls.getD cls default).nfs, pfvs := s.g.params } :
        TargetMajor) ∧
      s.g.formerTys.getD cls default = ms.cvT.type
  /-- the elimination: at least one member, and the motive's level the block's elimination
  level (large only where official allows it) -/
  hk : 0 < s.p.k
  elim : s.g.elim = structElimLevel s.p.elim s.p.large
  /-- the layout: no minor premise beyond the classes' constructors -/
  minors : (s.g.slots.filter ClassSlot.isMinor).length = (s.g.ctors.map List.length).sum
  /-- the stream's recursors carry the generated ones' K flags, and their rules agree with the
  generated ones at the rule-less generated recursors (KERNEL-PHRASED: `streamRecsCheck`; the
  per-rule declarative form is open, DESIGN task #646) -/
  kFlags : streamKCheck (m := CheckM) s.p s.p.recs s.out = .ok ()
  rules : streamRecsCheck (m := CheckM) (pureOps .verified)
    (mkFEnv (consBlockRecsBare s.p 0 (s.out.map fun t => (t.1, t.2.1.nIdx)) (s.envC env)))
    s.p.recs s.out = .ok ()

/-! ## The recursor stage's comparisons, kept (moved from `Unique/RecTy`, task #643) -/

local syntax "close_throw" term : tactic
local macro_rules
  | `(tactic| close_throw $h:term) =>
    `(tactic| first
        | exact nomatch $h
        | exact absurd $h (by
            simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
            exact fun hh => nomatch hh))

/-- **`classRecTyOk`, inverted, with the comparison**: the stored constant is the record's at the
generated type, checked, and the stream's checked type is definitionally equal to it. -/
theorem classRecTyOk_defeq {mode : CheckMode} {fe : FEnv} {g : ClassGen} {k : Nat}
    {rc : RecShape} {cvRi : ConstantVal} {c : Nat} {cvG : ConstantVal}
    (h : classRecTyOk (pureOps mode) fe g k rc cvRi c = .ok cvG) :
    classConstOk (pureOps mode) fe cvG = .ok () ∧
      isDefEqCore mode false fe.env 0 cvRi.type cvG.type = .ok true := by
  unfold classRecTyOk at h
  simp only at h
  by_cases h1 : (rc.tgt == (g.cls.getD c default).member.getD k) = true
  case neg => rw [ite_eq_right h1] at h; close_throw h
  rw [ite_eq_left h1] at h
  by_cases h2 : (rc.rP == g.nP + g.slots.length && rc.mI == rc.rP + (g.cls.getD c default).nIdx)
    = true
  case neg => rw [ite_eq_right h2] at h; close_throw h
  rw [ite_eq_left h2] at h
  obtain ⟨gty, -, h⟩ := exceptBind_ok h
  obtain ⟨u, hchk, h⟩ := exceptBind_ok h
  unfold classRecTyCheck at hchk
  obtain ⟨u', hcvOk, hchk⟩ := exceptBind_ok hchk
  obtain ⟨b, hb', hchk⟩ := exceptBind_ok hchk
  by_cases hb : b = true
  case neg => rw [ite_eq_right hb] at hchk; close_throw hchk
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h hb
  cases u'
  exact ⟨hcvOk, hb'⟩

/-- **`classRecTysOk`, inverted, with the comparisons**: per recursor record, its class, its
generated constant, the install's run facts, and the comparison of the paired stream type. -/
theorem classRecTysOk_defeq {mode : CheckMode} {fe : FEnv} {g : ClassGen} {k : Nat} :
    ∀ {recs : List RecShape} {cvs : List ConstantVal} {cls : List Nat} {cvGs : List ConstantVal},
      classRecTysOk (pureOps mode) fe g k recs cvs cls = .ok cvGs →
      ∀ (i : Nat) (rc : RecShape) (cv : ConstantVal), recs[i]? = some rc → cvs[i]? = some cv →
        ∃ c cvG, cls[i]? = some c ∧ cvGs[i]? = some cvG ∧
          Nonempty (ClassRecTyRun mode fe g k rc c cvG) ∧
          isDefEqCore mode false fe.env 0 cv.type cvG.type = .ok true
  | [], _, _, _, _ => fun _ _ _ h => nomatch h
  | rc :: rcs, cv :: cvs, c :: cs, cvGs, h => by
    unfold classRecTysOk at h
    obtain ⟨x, hx, h⟩ := exceptBind_ok h
    obtain ⟨xs, hxs, h⟩ := exceptBind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    intro i rc' cv' hi hci
    cases i with
    | zero =>
      obtain rfl : rc = rc' := by simpa using hi
      obtain rfl : cv = cv' := by simpa using hci
      exact ⟨c, x, rfl, rfl, classRecTyOk_run hx, (classRecTyOk_defeq hx).2⟩
    | succ i => simpa using classRecTysOk_defeq hxs i rc' cv' (by simpa using hi) (by simpa using hci)
  | _ :: _, [], _, cvGs, h => by
    simp [classRecTysOk, throw, throwThe, MonadExceptOf.throw] at h
  | _ :: _, _ :: _, [], cvGs, h => by
    simp [classRecTysOk, throw, throwThe, MonadExceptOf.throw] at h

/-- **`classStreamRecs`, inverted**: the stream's recursor constants, each checked. -/
theorem classStreamRecs_checked {mode : CheckMode} {env : Env} :
    ∀ {recs : List RecShape} {cvs : List ConstantVal},
      classStreamRecs (pureOps mode) (mkFEnv env) recs = .ok cvs →
      cvs = recs.map (·.cvR) ∧
        ∀ rc ∈ recs, ∃ a b c, checkConstantVal (pureOps mode) env rc.cvR a b c = .ok ()
  | [], cvs, h => by
    simp only [classStreamRecs, pure, Except.pure, Except.ok.injEq] at h
    exact ⟨h.symm, fun _ h => nomatch h⟩
  | rc :: rcs, cvs, h => by
    unfold classStreamRecs at h
    obtain ⟨u, hu, h⟩ := exceptBind_ok h
    obtain ⟨xs, hxs, h⟩ := exceptBind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    cases u
    obtain ⟨hl, hall⟩ := classStreamRecs_checked hxs
    refine ⟨by rw [hl]; rfl, fun rc' hrc' => ?_⟩
    rcases List.mem_cons.mp hrc' with rfl | hm
    · rw [checkConstantValF_eq] at hu
      exact ⟨_, _, _, hu⟩
    · exact hall rc' hm

end ConLeche
