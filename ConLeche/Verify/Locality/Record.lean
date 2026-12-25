module

public import ConLeche.Verify.Locality.Certified
import ConLeche.Kernel.CheckDecl
public import ConLeche.IsModelWithAxioms
import ConLeche.Verify.Inductives.BlockShapeInv
import ConLeche.Verify.Driver.RouteCtx

public section

/-!
# A record's verdict depends on what the record mentions, and on nothing else

**`checkDecl_local`**: checking a record gives the same result in two environments that agree on what
the record depends on.  It succeeds in both or in neither, and adds the same constants and projection
tables to both (`SamePush`).  In particular, checking a record in a large environment and checking it
in any part of it that holds what the record depends on is the same.  The theorem is about the pure
checker (`checkDecl` at `pureOps`), whole inductive blocks included.

Neither environment is assumed to be well-formed or to extend the other.  They *agree* on a set `N` of
names (`Agree N`) if both store the same constant, or none, at every name of `N`, and the same
projection table, and if `N` is closed: with a name, `N` holds the names its constant and its table
mention.  The record *depends on* the names it mentions (`Declaration.mentions`, the proof of a
theorem included).  Beside these, `N` must hold (`RecordIn`):

* **the names the record declares**, since a name may be declared only once: a record accepted in a
  part of an environment is rejected in the whole where the whole has its name;
* **at a constant the checker computes with or takes at its usual statement only** (a certified
  operation, `String`, a standard axiom, a quotient), what the check of it reads besides: the constants
  of its guards, and those of the certificates and pins (`Cached.certNames`).  No other record's
  verdict depends on the pins;
* **what a few rules read past a term**, which `Agree` asks for: `Nat`, `Nat.zero` and `Nat.succ`
  stand together; `Nat.beq` and `Nat.ble` answer with `Bool`'s constructors; the old string-literal
  rule at `String.ofList` reads `String`, `Char` and `Char.ofNat`.

**Error messages are not compared**, nor is the kind of an error: which of several faults of a record
is found first, and what the message says of an unknown constant, may differ.
-/

namespace ConLeche.Verify

variable {lim : Nat}

open ConLeche ConLeche.Cached

variable {N : Name → Prop} {env₁ env₂ : Env}

/-- What the recogniser reads off a block mentions what the block's records do. -/
theorem scBlock_of_read {nP : Nat} {block : List ConstantInfo} {p : BlockShape}
    (h : readBlock nP block = .ok p) (hN : ∀ c ∈ block, N c.name ∧ ∀ n ∈ c.mentions, N n) :
    ScBlock N p := by
  have ⟨hm, hc, hr⟩ := readBlock_mem h
  have cv : ∀ {c : ConstantInfo}, c ∈ block → ScCV N c.toConstantVal := fun {c} hcb =>
    ⟨(hN c hcb).1, sc_of_readNames fun n hn => (hN c hcb).2 n (List.mem_append_left _ hn)⟩
  constructor
  · intro ms hms
    obtain ⟨caps, hb⟩ := hm ms hms
    refine ⟨readBlock_declared h ms hms ▸ cv hb, cv hb, fun c hcm => ?_⟩
    obtain ⟨_, _, hb⟩ := hc c (List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hms, hcm⟩)
    exact cv hb
  · intro rc hrc
    have hb := hr rc hrc
    refine ⟨cv hb, fun r hrm => ?_⟩
    have hf : ∀ n ∈ r.ctor :: r.rhs.readNames, N n := fun n hn => (hN _ hb).2 n
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hrm, hn⟩))
    exact ⟨hf _ List.mem_cons_self, sc_of_readNames fun n hn => hf n (List.mem_cons_of_mem _ hn)⟩

/-! ## The quotients' pins -/

/-- A pinned constant that names fixed names only. -/
@[expose] def fixedEntry (ci : ConstantInfo) : Bool :=
  fixedB ci.toConstantVal.type &&
    match ci with
    | .axiomInfo _ => true
    | .indInfo _ caps => caps.ctors.isEmpty && caps.all.isEmpty
    | .ctorInfo _ _ _ T => fixedNames.contains T
    | .recInfo _ _ _ _ rules => rules.all fun r => fixedNames.contains r.ctor && fixedB r.rhs &&
        match r.fire with | .nested .. => false | _ => true
    | _ => false

theorem scEntry_fixed (hF : ∀ n ∈ fixedNames, N n) {ci : ConstantInfo} (h : fixedEntry ci = true)
    (ps : List Name) : ScEntry N (ci.atLps ps) := by
  unfold fixedEntry at h
  rw [Bool.and_eq_true] at h
  have ht : Sc N ci.toConstantVal.type := sc_fixed hF h.1
  have ht' := res_inst ci.toConstantVal.levelParams (ps.map Level.param) ht
  have h2 := h.2
  cases ci with
  | axiomInfo cv => exact ⟨ht', trivial⟩
  | indInfo cv caps =>
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h2
    refine ⟨ht', fun c hc => ?_, fun c hc => ?_⟩
    · rw [h2.1] at hc; exact nomatch hc
    · rw [h2.2] at hc; exact nomatch hc
  | ctorInfo cv nP nF T => exact ⟨ht', hF _ (List.contains_iff_mem.mp h2)⟩
  | recInfo cv mI rP isK rules =>
    refine ⟨ht', fun r hr => ?_⟩
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hr
    have hk := List.all_eq_true.mp h2 r' hr'
    simp only [Bool.and_eq_true] at hk
    refine ⟨hF _ (List.contains_iff_mem.mp hk.1.1), res_inst _ _ (sc_fixed hF hk.1.2),
      fun ls pins hf => ?_⟩
    have hk := hk.2
    cases hfi : r'.fire with
    | nested => rw [hfi] at hk; exact nomatch hk
    | plain => simp only [hfi, RecRuleFire.atLps] at hf; exact nomatch hf
    | levels => simp only [hfi, RecRuleFire.atLps] at hf; exact nomatch hf
  | _ => exact nomatch h2

theorem quotPins_fixed (b : Bool) (k : QuotKind) : fixedEntry (quotPinOf b k) = true ∧
    fixedNames.contains (quotPin k).name = true := by
  cases b <;> cases k <;> decide +kernel

/-! ## The records -/

variable {allow : Bool} {pins : List NatOpPinSet}

section
variable (hx : Agree N env₁ env₂)
include hx

/-- An inductive block's record. -/
theorem checkDeclKind_ind_sim {block : List ConstantInfo} {nP : Nat}
    (hN : ∀ c ∈ block, N c.name ∧ ∀ n ∈ c.mentions, N n) :
    SimR (SamePush N env₂ env₁)
      (checkDeclKind (pureOps (.verified lim)) allow pins env₂ (.indDecl block nP))
      (checkDeclKind (pureOps (.verified lim)) allow pins env₁ (.indDecl block nP)) := by
  unfold checkDeclKind
  dsimp only
  refine SimR.ite (fun _ => ?_) fun _ => SimR.err
  split
  · rename_i p hp
    have hb := scBlock_of_read hp hN
    refine SimR.bindR (checkBlock_sim hx block hb) fun c d hcd => ?_
    rw [blockReadsOk_ext (hcd.agree hx) hb]
    split
    · exact hcd
    · exact SimR.err
  · exact SimR.err

/-- A theorem's record. -/
theorem checkDeclKind_thm_sim {cv : ConstantVal} {v : Expr} (hn : N cv.name)
    (hN : ∀ n ∈ (Declaration.thmDecl cv v).mentions, N n) :
    SimR (SamePush N env₂ env₁)
      (checkDeclKind (pureOps (.verified lim)) allow pins env₂ (.thmDecl cv v))
      (checkDeclKind (pureOps (.verified lim)) allow pins env₁ (.thmDecl cv v)) := by
  have ht : Sc N cv.type := sc_of_readNames fun n hn => hN n (List.mem_append_left _ hn)
  have hv : Sc N v := sc_of_readNames fun n hn => hN n (List.mem_append_right _ hn)
  unfold checkDeclKind checkThmVal
  dsimp only
  rw [constsResolve_ext hx hv]
  refine SimR.bind (checkConstantVal_sim hx _ _ _ hn ht) fun _ _ => ?_
  refine SimR.bind (inferType_sim hx 0 ht) fun s hs => ?_
  refine SimR.bind (ensureSort_sim hx 0 hs) fun u _ => ?_
  sim
  refine SimR.bind (inferType_sim hx 0 hv) fun t ht' => ?_
  refine SimR.bind (isDefEq_sim hx 0 ht' ht) fun b _ => ?_
  sim
  exact SimR.pure ⟨[.thmInfo cv], [], rfl, rfl,
    fun c hc => List.mem_singleton.mp hc ▸ ⟨ht, trivial⟩, fun _ h => nomatch h⟩

/-- The values' checks: the value closed, its constants stored, its type the declared one. -/
theorem checkDefnVal_sim {cv : ConstantVal} (ht : Sc N cv.type) {v : Expr} (hv : Sc N v)
    (hint : ReducibilityHint) :
    SimR (fun c d => c = ⟨.defnInfo cv v hint :: env₂.consts, env₂.tables⟩ ∧
        d = ⟨.defnInfo cv v hint :: env₁.consts, env₁.tables⟩)
      (checkDefnVal (pureOps (.verified lim)) env₂ cv v hint)
      (checkDefnVal (pureOps (.verified lim)) env₁ cv v hint) := by
  unfold checkDefnVal
  rw [constsResolve_ext hx hv]
  sim
  refine SimR.bind (inferType_sim hx 0 hv) fun t ht' => ?_
  refine SimR.bind (isDefEq_sim hx 0 ht' ht) fun b _ => ?_
  sim
  exact SimR.pure ⟨rfl, rfl⟩

theorem checkOpaqueVal_sim {cv : ConstantVal} (ht : Sc N cv.type) {v : Expr} (hv : Sc N v) :
    SimR (fun c d => c = ⟨.axiomInfo cv :: env₂.consts, env₂.tables⟩ ∧
        d = ⟨.axiomInfo cv :: env₁.consts, env₁.tables⟩)
      (checkOpaqueVal (pureOps (.verified lim)) env₂ cv v)
      (checkOpaqueVal (pureOps (.verified lim)) env₁ cv v) := by
  unfold checkOpaqueVal
  rw [constsResolve_ext hx hv]
  sim
  refine SimR.bind (inferType_sim hx 0 hv) fun t ht' => ?_
  refine SimR.bind (isDefEq_sim hx 0 ht' ht) fun b _ => ?_
  sim
  exact SimR.pure ⟨rfl, rfl⟩

omit hx in
/-- One constant, pushed on both sides. -/
theorem SamePush.one {c : ConstantInfo} (hc : ScEntry N c) :
    SamePush N env₂ env₁ ⟨c :: env₂.consts, env₂.tables⟩ ⟨c :: env₁.consts, env₁.tables⟩ :=
  ⟨[c], [], rfl, rfl, fun _ h => List.mem_singleton.mp h ▸ hc, fun _ h => nomatch h⟩

/-- A definition's record, a certified operation's included. -/
theorem checkDeclKind_defn_sim {cv : ConstantVal} {v : Expr} {hint : ReducibilityHint}
    (hn : N cv.name) (hN : ∀ n ∈ (Declaration.defnDecl cv v hint).mentions, N n)
    (hc : cv.name ∈ certifiedNames → CertIn N pins) :
    SimR (SamePush N env₂ env₁)
      (checkDeclKind (pureOps (.verified lim)) allow pins env₂ (.defnDecl cv v hint))
      (checkDeclKind (pureOps (.verified lim)) allow pins env₁ (.defnDecl cv v hint)) := by
  have ht : Sc N cv.type := sc_of_readNames fun n hn => hN n (List.mem_append_left _ hn)
  have hv : Sc N v := sc_of_readNames fun n hn => hN n (List.mem_append_right _ hn)
  have he : ScEntry N (.defnInfo cv v hint) := ⟨ht, hv⟩
  have hE := hx.cons he
  unfold checkDeclKind
  dsimp only
  refine SimR.bind (checkConstantVal_sim hx _ _ _ hn ht) fun _ _ => ?_
  refine SimR.bindR (checkDefnVal_sim hx ht hv hint) fun c d h => ?_
  obtain ⟨rfl, rfl⟩ := h
  have key : ∀ (l : List Name), l.all certifiedNames.contains = true → l.contains cv.name = true →
      CertIn N pins := fun l hl h => hc (List.contains_iff_mem.mp
    (List.all_eq_true.mp hl _ (List.contains_iff_mem.mp h)))
  -- from the last check to the first
  have h4 : SimR (SamePush N env₂ env₁)
      (checkOfListGate (pureOps (.verified lim)) pins env₂ ⟨.defnInfo cv v hint :: env₂.consts, env₂.tables⟩
        cv.name >>= fun _ => pure ⟨.defnInfo cv v hint :: env₂.consts, env₂.tables⟩)
      (checkOfListGate (pureOps (.verified lim)) pins env₁ ⟨.defnInfo cv v hint :: env₁.consts, env₁.tables⟩
        cv.name >>= fun _ => pure ⟨.defnInfo cv v hint :: env₁.consts, env₁.tables⟩) := by
    refine SimR.bind (P := TT) ?_ fun _ _ => SimR.pure (SamePush.one he)
    by_cases h : ofListGateNames.contains cv.name = true
    · exact checkOfListGate_sim hx hE (key _ (by decide +kernel) h) _
    · unfold checkOfListGate; simp only [h]; exact Sim.unit
  have h3 := SimR.ite (c := natDivModNames.contains cv.name = true)
    (fun h => SimR.bind (checkDivModPin_sim (lim := lim) hx hE (key _ (by decide +kernel) h) h) fun _ _ => h4)
    fun _ => h4
  have h2 := SimR.ite (c := byteOpNames.contains cv.name = true)
    (fun h => SimR.bind (checkByteOp_sim (lim := lim) hx hE (key _ (by decide +kernel) h).fixed h) fun _ _ => h3)
    fun _ => h3
  refine SimR.ite (fun h => ?_) fun _ => h2
  have hF := (key _ (by decide +kernel) h).fixed
  rw [natOpGuard_ext hE hF, natOpStoredOk_ext hE hF hn, hE.find hn]
  refine SimR.ite (fun _ => ?_) fun _ => SimR.errBind
  split
  · rename_i hf
    have hv' := hE.value hn hf
    refine SimR.bind (certifyEqs_sim hx 2 fun q hq => ?_) fun ok _ => ?_
    · obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
      have := sc_natOpEquations hF h q' hq'
      exact ⟨sc_substConst0 hv' this.1, sc_substConst0 hv' this.2⟩
    · exact SimR.ite (fun _ => h2) fun _ => SimR.errBind
  · exact SimR.errBind

/-- An opaque constant's record. -/
theorem checkDeclKind_opaque_sim {cv : ConstantVal} {v : Expr}
    (hn : N cv.name) (hN : ∀ n ∈ (Declaration.opaqueDecl cv v).mentions, N n)
    (hc : cv.name ∈ certifiedNames → CertIn N pins) :
    SimR (SamePush N env₂ env₁)
      (checkDeclKind (pureOps (.verified lim)) allow pins env₂ (.opaqueDecl cv v))
      (checkDeclKind (pureOps (.verified lim)) allow pins env₁ (.opaqueDecl cv v)) := by
  have ht : Sc N cv.type := sc_of_readNames fun n hn => hN n (List.mem_append_left _ hn)
  have hv : Sc N v := sc_of_readNames fun n hn => hN n (List.mem_append_right _ hn)
  have he : ScEntry N (.axiomInfo cv) := ⟨ht, trivial⟩
  unfold checkDeclKind
  dsimp only
  refine SimR.bind (checkConstantVal_sim hx _ _ _ hn ht) fun _ _ => ?_
  refine SimR.bindR (checkOpaqueVal_sim hx ht hv) fun c d h => ?_
  obtain ⟨rfl, rfl⟩ := h
  refine SimR.ite (fun hr => ?_) fun _ => SimR.pure (SamePush.one he)
  refine SimR.bind (checkReducePin_sim hx (hx.cons he) (hc ?_) hr hv) fun _ _ =>
    SimR.pure (SamePush.one he)
  simp only [certifiedNames, List.mem_append]
  exact .inl (.inr (List.contains_iff_mem.mp hr))

/-- A quotient's record. -/
theorem checkQuotRecord_sim {k : QuotKind} {cv : ConstantVal}
    (hc : cv.name ∈ certifiedNames → CertIn N pins) :
    SimR (SamePush N env₂ env₁) (checkQuotRecord (m := CheckM) env₂ k cv)
      (checkQuotRecord env₁ k cv) := by
  unfold checkQuotRecord
  by_cases hq : quotPinHit k cv = true
  · have hq' := quotPins_fixed (quotLifted k cv) k
    have hname : cv.name = (quotPin k).name := by
      rw [← quotAt_name k cv, Driver.Compose.quotAt_name_of_hit hq]
    have hF := (hc (hname ▸ (by cases k <;> exact List.contains_iff_mem.mp (by decide +kernel)))).fixed
    have hp : quotPredsOk env₂.find? k = quotPredsOk env₁.find? k := by
      unfold quotPredsOk
      simp (disch := decide +kernel) only [find_fixed hx hF]
    have hf : quotFormOk env₂.find? k cv = quotFormOk env₁.find? k cv := by
      unfold quotFormOk quotStoredLifted
      simp (disch := decide +kernel) only [find_fixed hx hF]
    have hfr : env₂.find? (quotAt k cv).name = env₁.find? (quotAt k cv).name := by
      rw [quotAt_name]; exact find_fixed hx hF hq'.2
    unfold installBasisDecl
    rw [hp, hf, hfr]
    sim
    exact SimR.pure (SamePush.one (scEntry_fixed hF hq'.1 _))
  · simp only [hq]
    exact SimR.err

/-- An axiom's record. -/
theorem checkDeclKind_axiom_sim {cv : ConstantVal}
    (hn : N cv.name) (hN : ∀ n ∈ (Declaration.axiomDecl cv).mentions, N n)
    (hc : cv.name ∈ certifiedNames → CertIn N pins) :
    SimR (SamePush N env₂ env₁)
      (checkDeclKind (pureOps (.verified lim)) allow pins env₂ (.axiomDecl cv))
      (checkDeclKind (pureOps (.verified lim)) allow pins env₁ (.axiomDecl cv)) := by
  have ht : Sc N cv.type := sc_of_readNames fun n hn => hN n hn
  have he := SamePush.one (env₂ := env₂) (env₁ := env₁) (N := N) (c := .axiomInfo cv) ⟨ht, trivial⟩
  have pinned : ∀ {n : Name}, cv.name = n → certifiedNames.contains n = true → CertIn N pins :=
    fun h h' => hc (h ▸ List.contains_iff_mem.mp h')
  have hstd : stdAxiomOk env₂ cv = stdAxiomOk env₁ cv := by
    by_cases h1 : cv.name = propextName
    · exact stdAxiomOk_ext hx (pinned h1 (by decide +kernel)) cv
    · by_cases h2 : cv.name = choiceName
      · exact stdAxiomOk_ext hx (pinned h2 (by decide +kernel)) cv
      · unfold stdAxiomOk; simp only [h1, h2, ↓reduceIte]
  unfold checkDeclKind
  dsimp only
  refine SimR.ite (fun _ => checkQuotRecord_sim hx hc) fun _ => ?_
  refine SimR.bind (checkConstantVal_sim hx _ _ _ hn ht) fun _ _ => ?_
  rw [hstd]
  refine SimR.ite (fun _ => SimR.pure he) fun _ => ?_
  refine SimR.ite (fun h => ?_) fun _ => ?_
  · rw [trustCompilerOk_ext hx (pinned h (by decide +kernel))]
    exact SimR.ite (fun _ => SimR.pure he) fun _ => SimR.err
  refine SimR.ite (fun h => ?_) fun _ => ?_
  · have hC : CertIn N pins := by
      rcases h with h | h <;> exact pinned h (by decide +kernel)
    rw [ofReduceAxOk_ext hx hC]
    exact SimR.ite (fun _ => SimR.pure he) fun _ => SimR.err
  refine SimR.ite (fun _ => SimR.err) fun _ => ?_
  unfold checkOtherAxiom
  sim
  · exact SimR.pure he
  · exact SimR.pure ⟨[], [], rfl, rfl, fun _ h => (nomatch h), fun _ h => nomatch h⟩

/-! ## The theorem -/

/-- **`N` holds what the check of the record `d` reads**: the names it mentions, those it declares,
and, where it declares a constant the checker computes with or takes at its usual statement only, those
the checker reads for such constants. -/
structure RecordIn (N : Name → Prop) (pins : List NatOpPinSet) (d : Declaration) : Prop where
  mentions : ∀ n ∈ d.mentions, N n
  names : ∀ n ∈ d.names, N n
  certified : (∃ n ∈ d.names, n ∈ certifiedNames) → CertIn N pins

/-- **A record's verdict depends on what the record depends on, and on nothing else.**  At two
environments that agree on the names the record's check reads, the check succeeds at both, adding the
same constants and projection tables, or fails at both.  See the head of this file for the exceptions
`RecordIn` and `Agree` state. -/
theorem checkDecl_local {d : Declaration} (hd : RecordIn N pins d) :
    SimR (SamePush N env₂ env₁)
      (checkDecl (.verified lim) (pureOps (.verified lim)) allow pins env₂ d)
      (checkDecl (.verified lim) (pureOps (.verified lim)) allow pins env₁ d) := by
  have hstr : declStoresString d = true → CertIn N pins := by
    intro h
    refine hd.certified ⟨stringName, ?_, List.contains_iff_mem.mp (by decide +kernel)⟩
    cases d with
    | indDecl block nP =>
      obtain ⟨c, hc, h⟩ := List.any_eq_true.mp h
      exact List.mem_map.mpr ⟨c, hc, by simpa using h⟩
    | quotDecl => exact nomatch h
    | _ => simp only [declStoresString, beq_iff_eq] at h; simp [Declaration.names, h]
  unfold checkDecl
  refine SimR.bind (P := TT) ?_ fun _ _ => ?_
  · unfold strGateBefore
    exact SimR.ite (fun h => checkStrCertPin_sim hx (hstr h)) fun _ => Sim.unit
  refine SimR.bindR (R := SamePush N env₂ env₁) (S := SamePush N env₂ env₁) ?_ fun c d' h => ?_
  · cases d with
    | defnDecl cv v hint =>
      exact checkDeclKind_defn_sim hx (hd.names _ List.mem_cons_self) hd.mentions
        fun h => hd.certified ⟨_, List.mem_cons_self, h⟩
    | thmDecl cv v => exact checkDeclKind_thm_sim hx (hd.names _ List.mem_cons_self) hd.mentions
    | opaqueDecl cv v =>
      exact checkDeclKind_opaque_sim hx (hd.names _ List.mem_cons_self) hd.mentions
        fun h => hd.certified ⟨_, List.mem_cons_self, h⟩
    | axiomDecl cv =>
      exact checkDeclKind_axiom_sim hx (hd.names _ List.mem_cons_self) hd.mentions
        fun h => hd.certified ⟨_, List.mem_cons_self, h⟩
    | quotDecl k cv =>
      exact checkQuotRecord_sim hx fun h => hd.certified ⟨_, List.mem_cons_self, h⟩
    | indDecl block nP =>
      exact checkDeclKind_ind_sim hx fun c hc => ⟨hd.names _ (List.mem_map_of_mem hc),
        fun n hn => hd.mentions n (List.mem_flatMap.mpr ⟨c, hc, hn⟩)⟩
  · have hs : (declStoresString d && !strGateOk c) = (declStoresString d && !strGateOk d') := by
      cases hsd : declStoresString d with
      | false => rfl
      | true => rw [strGateOk_ext (h.agree hx) (hstr hsd).fixed]
    unfold strGateAfter
    rw [hs]
    sim
    exact SimR.pure h

end

end ConLeche.Verify
