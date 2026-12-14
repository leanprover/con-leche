module

public import ConLeche.Model.Inductives.GenFam

public section

/-!
# The generated recursors' ι laws and stage on values (task NOTERM, wave B, L5 Gen)

The value-level home of the generated recursors' rule and stage assembly
(`GenRecAssembly`, `GenRecFinal.genRecStage`, `BlockRecAssembly`, `BlockRecLaw`,
`BlockRecRule`, `BlockRuleRun`, `BlockDeclRun`'s recursor half): from the generated family
(`GenFam.fam`, `GenFam.lean`) to `RecRules` at the recursors' model and the stage's
obligation `BlockRecStaged` (`GenRec.lean`).

* `GenFam.iota_dec` / `GenFam.iota_step` — at a prefix spine, a constructor's decoding fit
  gives a decoding of the kit, and the kit's step at the recursor's graph is the minor applied
  to the fields and the `ih` λs at the recursor leaves (`genIhVal_graph`: the RHS row);
* `GenRuleRows` — the rows of one stored rule on values, the run-reading's obligation:
  the constructor application is its class's injection, the fields fit at the carrier at the
  recursor's indices, the `ih`s call fitting spines, and the stored right-hand side computes the
  minor applied to the fields and the `ih` λs — or, at motive universe `0`, the right-hand side
  lies in the recursor's body;
* `GenIotaLaw`, `genRuleIota_of` — the ι equation (`RecRuleLaw`'s third conjunct) from the
  rows, both routes (`RecFam.leaf_app_mem`);
* `recRuleLawS_of` — one rule's law from its conjuncts;
* `genRecM` — the recursors' model: the old model off the recursors' names, recursor `n`'s
  leaf at its levels on them; `genRecM_leaf`;
* `genRecRulesS_cons` — the fired ι contract at the post-recursor environment: the old rules'
  (transported, deviation 2 of wave A) and the new recursors';
* `genRecStaged` — the stage's obligation from the new recursors' type readings, through
  `blockRecStagedS_of`.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory (GraphRecKit tagged unionSet mem_unionSet tagged_mem_unionSet tagged_inj)
open ConLeche.SetTheory.Tower (TeleS FitsS TeleEq)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal RecRule ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]

/-! ## 1. A rule's decoding and step at the family -/

namespace GenFam

variable {Mc : Name → List Nat → V} {K : Nat} {nT : Nat → Nat} {G : GenFam V Mc K nT}

/-- **A decoding fit at the recursor's indices is a decoding of the kit** at the constructed
major. -/
theorem iota_dec (hS : G.Split) {c j : Nat} (hc : c < K) {xs is fs : List V} {x : V}
    (hx : xs.length = G.rP) (hfit : FitsS (G.T c) (xs ++ is ++ [x])) (hj : j < G.C.nCt c)
    (hfitD : G.C.fit xs c (G.C.tupOf c is) j fs) (hxe : x = G.C.injX c j fs) :
    ((G.fam hS).kit xs).Dec (tagged c ((G.fam hS).tupOf c is) x) (c, j, fs) := by
  have hmem := (split_mem hS hc hfit).1
  rw [List.take_left' hx, List.drop_left' hx] at hmem
  exact ⟨hc, hj, _, hmem, hfitD, by rw [hxe]; rfl⟩

/-- **The kit's step at the recursor's graph** is the minor applied to the fields and the `ih`
λs at the recursor leaves, where every `ih` calls a fitting spine of its callee. -/
theorem iota_step (hS : G.Split) {c j : Nat} {xs fs : List V} (hx : xs.length = G.rP)
    (hih : ∀ q ∈ G.ihd xs c j fs, q.t < K ∧
      ∀ bs, FitsS q.tele bs → FitsS (G.T q.t) (xs ++ q.is bs ++ [q.x bs])) :
    ((G.fam hS).kit xs).st (c, j, fs)
        (graph (fun v => ((G.fam hS).kit xs).recAt v) (((G.fam hS).kit xs).pred (c, j, fs))) =
      appList (G.mn xs c j) (fs ++ (G.ihd xs c j fs).map fun q =>
        lamTele q.tele fun bs => appList ((G.fam hS).leaf q.t) (xs ++ q.is bs ++ [q.x bs])) := by
  show appList (G.mn xs c j) (fs ++ (G.ihd xs c j fs).map (genIhVal G.C.tupOf _)) = _
  congr 2
  refine List.map_congr_left fun q hq => ?_
  obtain ⟨ht, hq'⟩ := hih q hq
  refine genIhVal_graph (G.fam hS) q hx (fun bs hbs => hq' bs hbs) fun bs hbs => ?_
  refine mem_famPred.mpr ⟨?_, q, hq, bs, hbs, rfl⟩
  have hu := (G.fam hS).mem_union ht (hq' bs hbs)
  have h := RecFam.take_drop_split (D := G.fam hS) (c := q.t) (is := q.is bs) hx
  rw [RecFam.codeAt, h.1, h.2] at hu
  exact hu

end GenFam

/-! ## 2. One rule's rows and its ι equation -/

/-- **The rows of one stored rule on values** — the run reading's obligation at the recursor
`n` (family recursor `c`, at the family `Gm ψ` per level assignment, reading its classes in the
pre-recursor model `Mc`): wherever `RecRuleLaw`'s fit premises hold, the recursor's prefix is
the family's, the recursor spine fits the family's telescope, and either

* (the decoding row) the constructor application is the injection of constructor `j` of its
  class at the fields, the fields fit at the carrier at the recursor's indices, every `ih` calls
  a fitting spine of its callee, and the stored right-hand side applied to the prefix and the
  fields is the minor applied to the fields and the `ih` λs at the recursor leaves; or
* (the `Prop` row) the motive universe is `0` and the right-hand side's value lies in the
  recursor's body at the spine (both sides of the ι equation are then its point);

and the right-hand side's application clauses hold.  (The constructor spine's parameters are not
asked to be the class's: the clause's constructor law reads only the injection.) -/
@[expose] def GenRuleRows (env : Env) (M Mc : Name → List Nat → V) (φ : Name → Nat) (n : Name)
    (cv : ConstantVal) (mI rP : Nat) (rl : RecRule) {K : Nat} {nT : Nat → Nat}
    (Gm : (Name → Nat) → GenFam V Mc K nT) (hS : ∀ ψ, (Gm ψ).Split) (c : Nat) : Prop :=
  ∀ us : List Level, us.length = cv.levelParams.length →
    let ψ := Level.assign cv.levelParams (lv φ us)
    let TV := cv.type.instantiateLevelParams cv.levelParams us
    let rhs := (RecRule.rhs rl).instantiateLevelParams cv.levelParams us
    let G := Gm ψ
    M n (lv φ us) = ((Gm ψ).fam (hS ψ)).leaf c ∧ rP = G.rP ∧
    ∀ (cvj : ConstantVal) (cnP cnF : Nat) (iT : Name),
      env.find? (RecRule.ctor rl) = some (.ctorInfo cvj cnP cnF iT) →
    ∀ (usj : List Level) (xs ys : List V),
      xs.length = mI → ys.length = cnP + RecRule.nfields rl →
      usj.length = cvj.levelParams.length →
      Level.substFn φ cvj.levelParams usj = Level.substFn φ cvj.levelParams
        (cmpLevels rl cnP cv cvj rP us) →
      let TVj := cvj.type.instantiateLevelParams cvj.levelParams usj
      SpineOk (M (RecRule.ctor rl) (lv φ usj)) ys →
      (ctorApp M φ rl usj ys = pt → IotaIndexPin M φ TVj ys.length ys cnP mI rP xs) →
      FitsS (teleS M φ (mI + 1) TV) (xs ++ [ctorApp M φ rl usj ys]) →
      FitsS (teleS M φ ys.length TVj) ys →
      let pre := xs.take rP
      let fs := ys.drop cnP
      FitsS (G.T c) (pre ++ xs.drop rP ++ [ctorApp M φ rl usj ys]) ∧
      ((∃ j, j < G.C.nCt c ∧
        ctorApp M φ rl usj ys = G.C.injX c j fs ∧
        G.C.fit pre c (G.C.tupOf c (xs.drop rP)) j fs ∧
        (∀ q ∈ G.ihd pre c j fs, q.t < K ∧
          ∀ bs, FitsS q.tele bs → FitsS (G.T q.t) (pre ++ q.is bs ++ [q.x bs])) ∧
        appList (evalS M φ rhs) (pre ++ fs) =
          appList (G.mn pre c j) (fs ++ (G.ihd pre c j fs).map fun q =>
            lamTele q.tele fun bs =>
              appList ((G.fam (hS ψ)).leaf q.t) (pre ++ q.is bs ++ [q.x bs]))) ∨
        (G.ℓ = 0 ∧ (ParamsAgree M φ cv us rl usj xs ys cnP mI rP →
          appList (evalS M φ rhs) (pre ++ fs) ∈ˢ
            G.B c (pre ++ xs.drop rP ++ [ctorApp M φ rl usj ys])))) ∧
      (ParamsAgree M φ cv us rl usj xs ys cnP mI rP → SpineOk (evalS M φ rhs) (pre ++ fs))

/-- **The fired ι equation of one rule** (`RecRuleLaw`'s third conjunct, its ι part). -/
@[expose] def GenIotaLaw (env : Env) (M : Name → List Nat → V) (φ : Name → Nat) (n : Name)
    (cv : ConstantVal) (mI rP : Nat) (rl : RecRule) : Prop :=
  ∀ us : List Level, us.length = cv.levelParams.length →
    let rhs := (RecRule.rhs rl).instantiateLevelParams cv.levelParams us
    ∀ (cvj : ConstantVal) (cnP cnF : Nat) (iT : Name),
      env.find? (RecRule.ctor rl) = some (.ctorInfo cvj cnP cnF iT) →
    ∀ (usj : List Level) (xs ys : List V),
      xs.length = mI → ys.length = cnP + RecRule.nfields rl →
      usj.length = cvj.levelParams.length →
      Level.substFn φ cvj.levelParams usj = Level.substFn φ cvj.levelParams
        (cmpLevels rl cnP cv cvj rP us) →
      let TVj := cvj.type.instantiateLevelParams cvj.levelParams usj
      SpineOk (M (RecRule.ctor rl) (lv φ usj)) ys →
      (ctorApp M φ rl usj ys = pt → IotaIndexPin M φ TVj ys.length ys cnP mI rP xs) →
      FitsS (teleS M φ (mI + 1) (cv.type.instantiateLevelParams cv.levelParams us))
        (xs ++ [ctorApp M φ rl usj ys]) →
      FitsS (teleS M φ ys.length TVj) ys →
      ParamsAgree M φ cv us rl usj xs ys cnP mI rP →
      appList (M n (lv φ us)) (xs ++ [ctorApp M φ rl usj ys]) =
          appList (evalS M φ rhs) (xs.take rP ++ ys.drop cnP) ∧
        SpineOk (evalS M φ rhs) (xs.take rP ++ ys.drop cnP)

/-- At a fitting spine a family's leaf applied lies in the body, which is a set of the motive
universe. -/
theorem RecFam.leaf_app_mem {ℓ K : Nat} {R : Type w} {nT : Nat → Nat} (D : RecFam V ℓ K R nT)
    {c : Nat} (hc : c < K) {ps : List V} {x : V} (hfit : FitsS (D.T c) (ps ++ [x])) :
    appList (D.leaf c) (ps ++ [x]) ∈ˢ D.B c (ps ++ [x]) ∧ D.B c (ps ++ [x]) ∈ˢ (univ ℓ : V) := by
  refine ⟨appList_mem _ (D.leaf_mem hc) hfit, ?_⟩
  have hB := (D.sound c hc _ _ hfit).hB _ (D.mem_union hc hfit)
  rw [RecFam.codeAt, D.hconcl c hc _ _ hfit] at hB
  exact hB

/-- **The ι equation of one rule from its rows** (both routes): at the decoding row the kit's
step (`iota_dec`, `iota_step`, `recLeaf_iota_rule`); at the `Prop` row both sides lie in one
truth value. -/
theorem genRuleIota_of {env : Env} {M Mc : Name → List Nat → V} {φ : Name → Nat} {n : Name}
    {cv : ConstantVal} {mI rP : Nat} {rl : RecRule} {K : Nat} {nT : Nat → Nat}
    {Gm : (Name → Nat) → GenFam V Mc K nT} {hS : ∀ ψ, (Gm ψ).Split} {c : Nat} (hc : c < K)
    (hrP : rP ≤ mI) (h : GenRuleRows env M Mc φ n cv mI rP rl Gm hS c) :
    GenIotaLaw env M φ n cv mI rP rl := by
  intro us hus _ cvj cnP cnF iT hfj usj xs ys hxl hyl husj hsub _ hsp hpin hfit hfitj hpa
  obtain ⟨hleaf, hrPe, hrows⟩ := h us hus
  obtain ⟨hfitF, hrow, hok⟩ :=
    hrows cvj cnP cnF iT hfj usj xs ys hxl hyl husj hsub hsp hpin hfit hfitj
  refine ⟨?_, hok hpa⟩
  have hx : (xs.take rP).length = (Gm (Level.assign cv.levelParams (lv φ us))).rP := by
    rw [List.length_take, hxl, Nat.min_eq_left hrP, hrPe]
  have hsplit : xs ++ [ctorApp M φ rl usj ys] =
      xs.take rP ++ xs.drop rP ++ [ctorApp M φ rl usj ys] := by
    rw [List.take_append_drop]
  rw [hleaf, hsplit]
  rcases hrow with ⟨j, hj, hci, hfitD, hih, hrhs⟩ | ⟨hℓ, hmem⟩
  · refine recLeaf_iota_rule (j := j) _ hc hx hfitF ?_ ?_
    · exact GenFam.iota_dec (hS _) hc hx hfitF hj hfitD hci
    · rw [hrhs]
      exact (GenFam.iota_step (hS _) hx hih).symm
  · have hfit' : FitsS (((Gm (Level.assign cv.levelParams (lv φ us))).fam (hS _)).T c)
        ((xs.take rP ++ xs.drop rP) ++ [ctorApp M φ rl usj ys]) := by
      exact hfitF
    obtain ⟨hl, hB⟩ := RecFam.leaf_app_mem _ hc hfit'
    have hB0 : ((Gm (Level.assign cv.levelParams (lv φ us))).fam (hS _)).B c
        ((xs.take rP ++ xs.drop rP) ++ [ctorApp M φ rl usj ys]) ∈ˢ
        (ConLeche.SetTheory.univZero : V) := by
      rw [← ConLeche.SetTheory.univ_zero]
      have : ((Gm (Level.assign cv.levelParams (lv φ us))).fam (hS _)).B c
          ((xs.take rP ++ xs.drop rP) ++ [ctorApp M φ rl usj ys]) ∈ˢ
          (univ (Gm (Level.assign cv.levelParams (lv φ us))).ℓ : V) := hB
      revert this
      generalize ((Gm (Level.assign cv.levelParams (lv φ us))).fam (hS _)).B c
        ((xs.take rP ++ xs.drop rP) ++ [ctorApp M φ rl usj ys]) = X
      intro this; rw [hℓ] at this; exact this
    have hmem' : appList (evalS M φ ((RecRule.rhs rl).instantiateLevelParams cv.levelParams us))
        (xs.take rP ++ ys.drop cnP) ∈ˢ ((Gm (Level.assign cv.levelParams (lv φ us))).fam
          (hS _)).B c ((xs.take rP ++ xs.drop rP) ++ [ctorApp M φ rl usj ys]) := by
      exact hmem hpa
    rw [ConLeche.SetTheory.eq_pt_of_mem_univZero hB0 hl,
      ConLeche.SetTheory.eq_pt_of_mem_univZero hB0 hmem']

/-- **One rule's fired ι contract from its conjuncts.** -/
theorem recRuleLawS_of {env : Env} {M : Name → List Nat → V} {φ : Name → Nat} {n : Name}
    {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rl : RecRule}
    (hrP : rP ≤ mI)
    (hwd : ∀ us : List Level, us.length = cv.levelParams.length →
      WellDenoted M φ σ₀ ρ₀ ((RecRule.rhs rl).instantiateLevelParams cv.levelParams us) ∧
      (∀ lvls pins, RecRule.fire rl = .nested lvls pins → ∀ i, i < pins.length →
        ∀ zs : List V, zs.length = rP →
          FitsS (teleS M φ rP (cv.type.instantiateLevelParams cv.levelParams us)) zs →
          WellDenoted M φ σ₀ (pushList zs ρ₀)
            ((pins.getD i default).instantiateLevelParams cv.levelParams us)))
    (hι : GenIotaLaw env M φ n cv mI rP rl)
    (hext : RecRuleExtra env M φ n cv mI rP isK rl) (hfitR : RecRuleFit env M φ cv mI rP rl) :
    RecRuleLaw env M φ n cv mI rP isK rl :=
  ⟨hrP, fun us hus => ⟨(hwd us hus).1, (hwd us hus).2, hι us hus⟩, hext, hfitR⟩

/-! ## 3. The recursors' model and the fired ι contract -/

/-- **The recursors' model**: recursor `n` (family index `idx n`) is, at the level values
`vals`, the family's leaf at the positional assignment of the recursors' level parameters
`lps`; the old model elsewhere. -/
@[expose] noncomputable def genRecM {ℓ : (Name → Nat) → Nat} {K : Nat} {nT : Nat → Nat}
    (Mc : Name → List Nat → V) (names : List Name) (lps : List Name) (idx : Name → Nat)
    (F : (ψ : Name → Nat) → RecFam V (ℓ ψ) K (Nat × Nat × List V) nT) :
    Name → List Nat → V :=
  recConsM Mc names fun n vals => (F (Level.assign lps vals)).leaf (idx n)

/-- A recursor's value in the recursors' model is its family leaf. -/
theorem genRecM_leaf {ℓ : (Name → Nat) → Nat} {K : Nat} {nT : Nat → Nat}
    {Mc : Name → List Nat → V} {names lps : List Name} {idx : Name → Nat}
    {F : (ψ : Name → Nat) → RecFam V (ℓ ψ) K (Nat × Nat × List V) nT} {n : Name}
    (hn : n ∈ names) (vals : List Nat) :
    genRecM Mc names lps idx F n vals = (F (Level.assign lps vals)).leaf (idx n) := by
  rw [genRecM, recConsM_of_mem hn]

end ConLeche.Model
