module

public import ConLeche.Verify.Locality.Block
import ConLeche.Verify.AxiomRule
import ConLeche.Kernel.CheckDecl

public section

/-!
# The certified operations' checks, at two environments

The checks of the operations the checker computes with look up constants the operation's record does
not mention: what the certificates' statements and proofs and the guards name.  `CertIn N pins` says
that `N` holds them all (`Cached.certNames`).
-/

namespace ConLeche.Verify

variable {lim : Nat}

open ConLeche ConLeche.Cached

variable {N : Name → Prop} {env₁ env₂ : Env} {pins : List NatOpPinSet}

/-- **`N` holds the names the checker reads for the constants it computes with**, and for those it
takes at their usual statements only. -/
@[expose] def CertIn (N : Name → Prop) (pins : List NatOpPinSet) : Prop := ∀ n ∈ certNames pins, N n

/-- The names among them that no pin set decides. -/
@[expose] def fixedNames : List Name := certifiedNames ++ certifiedNames.flatMap certFootprint

theorem certified_builtin {op : Name} (h : op ∈ certifiedNames) : op ∈ builtinNames :=
  List.mem_append_left _ (List.mem_append_left _ h)

theorem CertIn.fixed (h : CertIn N pins) : ∀ n ∈ fixedNames, N n := by
  intro n hn
  rcases List.mem_append.mp hn with hn | hn
  · exact h n (List.mem_flatMap.mpr ⟨n, certified_builtin hn, List.mem_append_left _ List.mem_cons_self⟩)
  · obtain ⟨op, hop, hn⟩ := List.mem_flatMap.mp hn
    exact h n (List.mem_flatMap.mpr ⟨op, certified_builtin hop,
      List.mem_append_left _ (List.mem_cons_of_mem _ hn)⟩)

theorem foldl_expr_mem {n : Name} : ∀ {l : List Expr}, (∃ e ∈ l, n ∈ e.readNames) →
    n ∈ (l.foldl NeedsSt.expr (({}, #[]) : NeedsSt)).2.toList := by
  intro l ⟨e, he, hn⟩
  have := Covers.foldl (g := Expr.readNames) (fun _ _ e h => h.expr e) l Covers.empty
  exact Array.mem_toList_iff.mpr (this.mem n (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨e, he, hn⟩)))

/-- What a pin set holds for a certified operation. -/
theorem CertIn.pin (h : CertIn N pins) {ps : NatOpPinSet} (hp : ps ∈ pins) {op : Name}
    (hop : op ∈ certifiedNames) : ScAll N (certExprs ps op) := fun e he =>
  sc_of_readNames fun n hn => h n (List.mem_flatMap.mpr ⟨op, certified_builtin hop, List.mem_append_right _
    (foldl_expr_mem ⟨e, List.mem_flatMap.mpr ⟨ps, hp, he⟩, hn⟩)⟩)

/-! ## Closed terms over the fixed names -/

/-- A term that names fixed names only. -/
@[expose] def fixedB (e : Expr) : Bool := e.readNames.all fixedNames.contains

theorem sc_fixed (hF : ∀ n ∈ fixedNames, N n) {e : Expr} (h : fixedB e = true) : Sc N e :=
  sc_of_readNames fun n hn => hF n (List.contains_iff_mem.mp (List.all_eq_true.mp h n hn))

theorem sc_substConst0 {c : Name} {r : Expr} (hr : Sc N r) :
    ∀ {e : Expr}, Sc N e → Sc N (Expr.substConst0 c r e) := by
  intro e
  induction e with
  | const n us => intro h; unfold Expr.substConst0; split <;> first | exact hr | exact h
  | app f a i1 i2 => exact fun h => ⟨i1 h.1, i2 h.2⟩
  | proj s i e ih => exact fun h => ⟨h.1, ih h.2⟩
  | _ => exact fun h => h

theorem sc_substConstAll {c : Name} {r : Expr} (hr : Sc N r) :
    ∀ {e : Expr}, Sc N e → Sc N (Expr.substConstAll c r e) := by
  intro e
  induction e with
  | const n us => intro h; unfold Expr.substConstAll; split <;> first | exact hr | exact h
  | app _ _ i1 i2 | lam _ _ i1 i2 | forallE _ _ i1 i2 => exact fun h => ⟨i1 h.1, i2 h.2⟩
  | letE _ _ _ i1 i2 i3 => exact fun h => ⟨i1 h.1, i2 h.2.1, i3 h.2.2⟩
  | proj s i e ih => exact fun h => ⟨h.1, ih h.2⟩
  | fvar _ _ ih => exact fun h => by first | exact ih h | exact h
  | _ => exact fun h => h

theorem natOpEquations_fixed : natOpNames.all (fun c =>
    (natOpEquations 0 c).all fun eq => fixedB eq.1 && fixedB eq.2) = true := by decide +kernel

theorem byteOpEquations_fixed : byteOpNames.all (fun c =>
    (byteOpEquations 0 c).all fun eq => fixedB eq.1 && fixedB eq.2) = true := by decide +kernel

theorem divModCertStmts_fixed : natDivModNames.all (fun c =>
    (divModCertStmts c).all fun s => s.1.all fixedB && fixedB s.2) = true := by decide +kernel

theorem strCertStmts_fixed :
    strCertStmts.all (fun s => s.2.1.all fixedB && fixedB s.2.2) = true := by decide +kernel

theorem all_ite {α : Type} {p : Prop} [Decidable p] {a b : List α} {f : α → Bool}
    (ha : a.all f = true) (hb : b.all f = true) : (if p then a else b).all f = true := by
  split
  · exact ha
  · exact hb

theorem natOpDeps_fixed (c : Name) : ∀ n ∈ natOpDeps c, fixedNames.contains n = true := by
  have h : (natOpDeps c).all fixedNames.contains = true := by
    unfold natOpDeps
    repeat' refine all_ite ?_ ?_
    all_goals decide +kernel
  exact List.all_eq_true.mp h

/-! ## The guards -/

section
variable (hx : Agree N env₁ env₂) (hF : ∀ n ∈ fixedNames, N n)
include hx hF

theorem find_fixed {n : Name} (h : fixedNames.contains n = true) : env₂.find? n = env₁.find? n :=
  hx.find (hF n (List.contains_iff_mem.mp h))

theorem findProj_fixed {n : Name} (i : Nat) (h : fixedNames.contains n = true) :
    env₂.findProj? n i = env₁.findProj? n i := hx.findProj (hF n (List.contains_iff_mem.mp h)) i

theorem natLitSupported_ext : natLitSupported env₂ = natLitSupported env₁ := by
  unfold natLitSupported
  simp (disch := decide +kernel) only [find_fixed hx hF]

theorem natOpGuard_ext (c : Name) : natOpGuard env₂ c = natOpGuard env₁ c := by
  unfold natOpGuard
  have : ((natOpDeps c).all fun n => (env₂.find? n).isSome) =
      (natOpDeps c).all fun n => (env₁.find? n).isSome := by
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    exact forall₂_congr fun n hn => by rw [find_fixed hx hF (natOpDeps_fixed c n hn)]
  rw [natLitSupported_ext hx hF, this]
  simp (disch := decide +kernel) only [find_fixed hx hF]

theorem natOpStoredOk_ext {c : Name} (hc : N c) : natOpStoredOk env₂ c = natOpStoredOk env₁ c := by
  unfold natOpStoredOk natOpTyPinned natOpCod
  rw [hx.find hc]
  simp (disch := decide +kernel) only [find_fixed hx hF]

theorem byteOpGuard_ext (c : Name) : byteOpGuard env₂ c = byteOpGuard env₁ c := by
  unfold byteOpGuard byteArraySupported
  rw [natLitSupported_ext hx hF]
  simp (disch := decide +kernel) only [find_fixed hx hF]

omit hF in
theorem byteOpStoredOk_ext {c : Name} (hc : N c) :
    byteOpStoredOk env₂ c = byteOpStoredOk env₁ c := by
  unfold byteOpStoredOk
  rw [hx.find hc]

theorem byteOpTowerOk_ext (c : Name) : byteOpTowerOk env₂ c = byteOpTowerOk env₁ c := by
  unfold byteOpTowerOk byteTowerOk byteFieldOk structTypeValued
  simp (disch := decide +kernel) only [find_fixed hx hF, findProj_fixed hx hF]

theorem charTowerOk_ext : charTowerOk env₂ = charTowerOk env₁ := by
  unfold charTowerOk byteFieldOk structTypeValued
  simp (disch := decide +kernel) only [find_fixed hx hF, findProj_fixed hx hF]

theorem byteLitSupported_ext : byteLitSupported env₂ = byteLitSupported env₁ := by
  unfold byteLitSupported
  rw [natLitSupported_ext hx hF]
  simp (disch := decide +kernel) only [find_fixed hx hF]

theorem strGateOk_ext : strGateOk env₂ = strGateOk env₁ := by
  unfold strGateOk strTableOk strLitStored byteLitStored natLitStored
  simp (disch := decide +kernel) only [find_fixed hx hF, findProj_fixed hx hF]

theorem divModEnvGuard_ext {c : Name} (hc : N c) : divModEnvGuard env₂ c = divModEnvGuard env₁ c := by
  unfold divModEnvGuard
  rw [natOpGuard_ext hx hF, natOpStoredOk_ext hx hF hc]
  simp (disch := decide +kernel) only [find_fixed hx hF]

theorem strCertEnvGuard_ext : strCertEnvGuard env₂ = strCertEnvGuard env₁ := by
  unfold strCertEnvGuard
  rw [byteLitSupported_ext hx hF]
  simp (disch := decide +kernel) only [find_fixed hx hF, List.all_cons, List.all_nil]

theorem charOfNatEnvGuard_ext : charOfNatEnvGuard env₂ = charOfNatEnvGuard env₁ := by
  unfold charOfNatEnvGuard
  rw [natLitSupported_ext hx hF]
  simp (disch := decide +kernel) only [find_fixed hx hF, List.all_cons, List.all_nil]

omit hF in
theorem reduceStoredOk_ext {c : Name} (hc : N c) :
    reduceStoredOk env₂ c = reduceStoredOk env₁ c := by
  unfold reduceStoredOk
  rw [hx.find hc]

theorem reduceElemOk_ext (c : Name) : reduceElemOk env₂ c = reduceElemOk env₁ c := by
  unfold reduceElemOk
  simp (disch := decide +kernel) only [find_fixed hx hF]

theorem utf8EncodeStored_ext : utf8EncodeStored env₂ = utf8EncodeStored env₁ ∧
    Sc N (utf8EncodeStored env₁) := by
  unfold utf8EncodeStored
  have h : fixedNames.contains listUtf8EncodeName = true := by decide +kernel
  rw [find_fixed hx hF h]
  refine ⟨rfl, ?_⟩
  split
  · rename_i hf
    exact hx.value (hF _ (List.contains_iff_mem.mp h)) hf
  · trivial

omit hF in
theorem typePinStored_ext {n : Name} (hn : N n) : typePinStored env₂ n = typePinStored env₁ n ∧
    Sc N (typePinStored env₁ n) := by
  unfold typePinStored
  rw [hx.find hn]
  refine ⟨rfl, ?_⟩
  split
  · rename_i hf
    exact hx.type hn hf
  · trivial

end

/-! ## The certificates -/

/-- The type pins of a pin set, their names and their types. -/
@[expose] def ScPins (N : Name → Prop) (l : List (Name × Expr)) : Prop := ∀ p ∈ l, N p.1 ∧ Sc N p.2

/-- A certificate's statement: its hypotheses and its conclusion. -/
@[expose] def ScStmts (N : Name → Prop) (l : List (List Expr × Expr)) : Prop :=
  ∀ s ∈ l, ScAll N s.1 ∧ Sc N s.2

section
variable (hx : Agree N env₁ env₂)
include hx

theorem all_constsResolve_ext {l : List Expr} (h : ScAll N l) :
    (l.all fun e => e.constsResolve env₂) = l.all fun e => e.constsResolve env₁ := by
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  exact forall₂_congr fun e he => by rw [constsResolve_ext hx (h e he)]

theorem certifyEqs_sim (d : Nat) : ∀ {eqs : List (Expr × Expr)}, (∀ q ∈ eqs, Sc N q.1 ∧ Sc N q.2) →
    Sim TT (certifyEqs ((pureOps (.verified lim)).isDefEq env₂) d eqs)
      (certifyEqs ((pureOps (.verified lim)).isDefEq env₁) d eqs)
  | [], _ => Sim.pure trivial
  | q :: _, h => by
    have h1 := h q List.mem_cons_self
    simp only [certifyEqs]
    refine SimR.bind (isDefEq_sim hx d h1.1 h1.2) fun v _ => ?_
    exact SimR.ite (fun _ => certifyEqs_sim d fun a ha => h a (List.mem_cons_of_mem _ ha))
      fun _ => Sim.pure trivial

theorem checkTypePins_sim : ∀ {l : List (Name × Expr)}, ScPins N l →
    Sim TT (checkTypePins (pureOps (.verified lim)) env₂ l) (checkTypePins (pureOps (.verified lim)) env₁ l)
  | [], _ => Sim.pure trivial
  | p :: _, h => by
    have h1 := h p List.mem_cons_self
    have ht := typePinStored_ext hx h1.1
    simp only [checkTypePins]
    rw [ht.1]
    refine SimR.bind (isDefEq_sim hx 0 ht.2 h1.2) fun v _ => ?_
    exact SimR.ite (fun _ => checkTypePins_sim fun a ha => h a (List.mem_cons_of_mem _ ha))
      fun _ => Sim.pure trivial

theorem typePinsGuard_ext {l : List (Name × Expr)} (h : ScPins N l) :
    (l.all fun p => (env₂.find? p.1).isSome && !(typePinStored env₂ p.1).hasFvar &&
      p.2.looseBVarsBounded 0 && !p.2.hasFvar && p.2.constsResolve env₂) =
    l.all fun p => (env₁.find? p.1).isSome && !(typePinStored env₁ p.1).hasFvar &&
      p.2.looseBVarsBounded 0 && !p.2.hasFvar && p.2.constsResolve env₁ := by
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  exact forall₂_congr fun p hp => by
    rw [hx.find (h p hp).1, (typePinStored_ext hx (h p hp).1).1, constsResolve_ext hx (h p hp).2]

theorem divModCertGuard_ext (c : Name) {v : Expr} (hv : Sc N v) {hyps : List Expr} (hh : ScAll N hyps)
    {q pf : Expr} (hq : Sc N q) (hp : Sc N pf) :
    divModCertGuard env₂ c v hyps q pf = divModCertGuard env₁ c v hyps q pf := by
  unfold divModCertGuard
  rw [constsResolve_ext hx (sc_substConstAll hv hp), constsResolve_ext hx (sc_substConst0 hv hq),
    all_constsResolve_ext hx (scAll_map.mpr fun e he => sc_substConst0 hv (hh e he))]

omit hx in
theorem sc_divModCertApplied (hn : N natName) {pf : Expr} (hp : Sc N pf) {hyps : List Expr}
    (hh : ScAll N hyps) : Sc N (divModCertApplied pf hyps) := by
  have hb : Sc N (.app (.app pf (.fvar 0 (.const natName []))) (.fvar 1 (.const natName []))) :=
    ⟨⟨hp, hn⟩, hn⟩
  unfold divModCertApplied
  split
  · rename_i h1
    exact ⟨hb, show Sc N h1 from hh _ List.mem_cons_self⟩
  · rename_i h1 h2
    exact ⟨⟨hb, show Sc N h1 from hh _ List.mem_cons_self⟩,
      show Sc N h2 from hh _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  · exact hb

theorem checkDivModCerts_sim (hn : N natName) (c : Name) {v : Expr} (hv : Sc N v) :
    ∀ {ss : List (List Expr × Expr)} {ps : List Expr}, ScStmts N ss → ScAll N ps →
    Sim TT (checkDivModCerts (pureOps (.verified lim)) env₂ c v ss ps)
      (checkDivModCerts (pureOps (.verified lim)) env₁ c v ss ps)
  | [], [], _, _ => by simp only [checkDivModCerts]; exact Sim.pure trivial
  | [], _ :: _, _, _ => by simp only [checkDivModCerts]; exact Sim.pure trivial
  | _ :: _, [], _, _ => by simp only [checkDivModCerts]; exact Sim.pure trivial
  | s :: ss, p :: ps, hs, hp => by
    have h1 := hs s List.mem_cons_self
    have ⟨p1, p2⟩ := scAll_cons.mp hp
    simp only [checkDivModCerts]
    rw [divModCertGuard_ext hx c hv h1.1 h1.2 p1]
    refine SimR.ite (fun _ => ?_) fun _ => Sim.pure trivial
    refine SimR.bind (inferType_sim hx 4 (sc_divModCertApplied hn (sc_substConstAll hv p1)
      (scAll_map.mpr fun e he => sc_substConst0 hv (h1.1 e he)))) fun t ht => ?_
    refine SimR.bind (isDefEq_sim hx 4 ht (sc_substConst0 hv h1.2)) fun b _ => ?_
    exact SimR.ite (fun _ => checkDivModCerts_sim hn c hv
      (fun a ha => hs a (List.mem_cons_of_mem _ ha)) p2) fun _ => Sim.pure trivial

theorem strCertGuard_ext {tys : List Expr} (ht : ScAll N tys) {q pf : Expr} (hq : Sc N q)
    (hp : Sc N pf) : strCertGuard env₂ tys q pf = strCertGuard env₁ tys q pf := by
  unfold strCertGuard
  rw [constsResolve_ext hx hp, all_constsResolve_ext hx ht, constsResolve_ext hx hq]

theorem checkStrCerts_sim (hF : ∀ n ∈ fixedNames, N n) :
    ∀ {ss : List (Nat × List Expr × Expr)} {ps : List Expr},
    (∀ s ∈ ss, ScAll N s.2.1 ∧ Sc N s.2.2) → ScAll N ps →
    Sim TT (checkStrCerts (pureOps (.verified lim)) env₂ ss ps) (checkStrCerts (pureOps (.verified lim)) env₁ ss ps)
  | [], [], _, _ => by simp only [checkStrCerts]; exact Sim.pure trivial
  | [], _ :: _, _, _ => by simp only [checkStrCerts]; exact Sim.pure trivial
  | _ :: _, [], _, _ => by simp only [checkStrCerts]; exact Sim.pure trivial
  | s :: ss, p :: ps, hs, hp => by
    have h1 := hs s List.mem_cons_self
    have ⟨p1, p2⟩ := scAll_cons.mp hp
    simp only [checkStrCerts]
    rw [strCertGuard_ext hx h1.1 h1.2 p1]
    refine SimR.ite (fun _ => ?_) fun _ => Sim.pure trivial
    refine SimR.bind (inferType_sim hx 4 ?_) fun t ht => ?_
    · have hb : Sc N (.app (.app p (.fvar 0 (.const natName [])))
          (.fvar 1 (.app (.const listName [.zero]) (.const uint8Name [])))) :=
        ⟨⟨p1, hF _ (List.contains_iff_mem.mp (by decide +kernel))⟩,
          sc_fixed hF (e := .app (.const listName [.zero]) (.const uint8Name [])) (by decide +kernel)⟩
      unfold strCertApplied
      dsimp only
      split
      · exact p1
      · split
        · rename_i a ha
          exact ⟨hb, show Sc N a from h1.1 _ (by simp [ha])⟩
        · rename_i a b ha
          exact ⟨⟨hb, show Sc N a from h1.1 _ (by simp [ha])⟩, show Sc N b from h1.1 _ (by simp [ha])⟩
        · exact hb
    · refine SimR.bind (isDefEq_sim hx 4 ht h1.2) fun b _ => ?_
      exact SimR.ite (fun _ => checkStrCerts_sim hF (fun a ha => hs a (List.mem_cons_of_mem _ ha)) p2)
        fun _ => Sim.pure trivial

omit hx in
theorem sc_teleApplied : ∀ {tys : List Expr} {e : Expr} (i : Nat), Sc N e → ScAll N tys →
    Sc N (teleApplied e i tys)
  | [], _, _, he, _ => he
  | _ :: _, _, i, he, ht =>
    sc_teleApplied (i + 1) ⟨he, (scAll_cons.mp ht).1⟩ (scAll_cons.mp ht).2

theorem teleCertGuard_ext {tys : List Expr} (ht : ScAll N tys) {q pf : Expr} (hq : Sc N q)
    (hp : Sc N pf) : teleCertGuard env₂ tys q pf = teleCertGuard env₁ tys q pf := by
  unfold teleCertGuard
  rw [constsResolve_ext hx hp, all_constsResolve_ext hx ht, constsResolve_ext hx hq]

theorem checkTeleCerts_sim : ∀ {ss : List (List Expr × Expr)} {ps : List Expr}, ScStmts N ss →
    ScAll N ps →
    Sim TT (checkTeleCerts (pureOps (.verified lim)) env₂ ss ps)
      (checkTeleCerts (pureOps (.verified lim)) env₁ ss ps)
  | [], [], _, _ => by simp only [checkTeleCerts]; exact Sim.pure trivial
  | [], _ :: _, _, _ => by simp only [checkTeleCerts]; exact Sim.pure trivial
  | _ :: _, [], _, _ => by simp only [checkTeleCerts]; exact Sim.pure trivial
  | s :: ss, p :: ps, hs, hp => by
    have h1 := hs s List.mem_cons_self
    have ⟨p1, p2⟩ := scAll_cons.mp hp
    simp only [checkTeleCerts]
    rw [teleCertGuard_ext hx h1.1 h1.2 p1]
    refine SimR.ite (fun _ => ?_) fun _ => Sim.pure trivial
    refine SimR.bind (inferType_sim hx _ (sc_teleApplied 0 p1 h1.1)) fun t ht => ?_
    refine SimR.bind (isDefEq_sim hx _ ht h1.2) fun b _ => ?_
    exact SimR.ite (fun _ => checkTeleCerts_sim (fun a ha => hs a (List.mem_cons_of_mem _ ha)) p2)
      fun _ => Sim.pure trivial

end

/-! ## The operations' checks -/

/-- What a pin set holds for a `Nat` operation with a pinned declaration. -/
theorem CertIn.divMod (h : CertIn N pins) {ps : NatOpPinSet} (hp : ps ∈ pins) {c : Name}
    (hc : natDivModNames.contains c = true) :
    Sc N (divModDeclPin ps c) ∧ ScAll N (divModCertProofs ps c) ∧ ScPins N (divModTypePins ps c) := by
  have hop : c ∈ certifiedNames := by
    simp only [certifiedNames, List.mem_append]
    exact .inl (.inl (.inl (.inl (.inr (List.contains_iff_mem.mp hc)))))
  have hs := h.pin hp hop
  unfold certExprs at hs
  simp only [hc, ↓reduceIte] at hs
  have ⟨h1, h2⟩ := scAll_cons.mp hs
  have ⟨h2, h3⟩ := scAll_append.mp h2
  exact ⟨h1, h2, fun p hp => ⟨h3 (.const p.1 []) (List.mem_flatMap.mpr ⟨p, hp, by simp⟩),
    h3 p.2 (List.mem_flatMap.mpr ⟨p, hp, by simp⟩)⟩⟩

theorem CertIn.str (h : CertIn N pins) {ps : NatOpPinSet} (hp : ps ∈ pins) :
    Sc N ps.stringPin ∧ ScAll N ps.stringProofs ∧ ScPins N ps.stringTypePins := by
  have hs := h.pin hp (op := stringName) (List.contains_iff_mem.mp (by decide +kernel))
  have e : natDivModNames.contains stringName = false := by decide +kernel
  unfold certExprs at hs
  simp only [e, Bool.false_eq_true, ↓reduceIte] at hs
  have ⟨h1, h2⟩ := scAll_cons.mp hs
  have ⟨h2, h3⟩ := scAll_append.mp h2
  exact ⟨h1, h2, fun p hp => ⟨h3 (.const p.1 []) (List.mem_flatMap.mpr ⟨p, hp, by simp⟩),
    h3 p.2 (List.mem_flatMap.mpr ⟨p, hp, by simp⟩)⟩⟩

theorem CertIn.ofList (h : CertIn N pins) {ps : NatOpPinSet} (hp : ps ∈ pins) {c : Name}
    (hc : ofListGateNames.contains c = true) :
    Sc N ps.ofListPin ∧ ScAll N (ofListProofsOf ps c) ∧ ScPins N (ofListTypePinsOf ps c) := by
  have key : ofListGateNames.all (fun c => certifiedNames.contains c && !natDivModNames.contains c &&
      c != stringName) = true := by decide +kernel
  have hk := List.all_eq_true.mp key c (List.contains_iff_mem.mp hc)
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, bne_iff_ne] at hk
  have hs := h.pin hp (List.contains_iff_mem.mp hk.1.1)
  unfold certExprs at hs
  simp only [hk.1.2, hk.2, hc, Bool.false_eq_true, ↓reduceIte] at hs
  have ⟨h1, h2⟩ := scAll_cons.mp hs
  have ⟨h2, h3⟩ := scAll_append.mp h2
  exact ⟨h1, h2, fun p hp => ⟨h3 (.const p.1 []) (List.mem_flatMap.mpr ⟨p, hp, by simp⟩),
    h3 p.2 (List.mem_flatMap.mpr ⟨p, hp, by simp⟩)⟩⟩

theorem sc_natOpEquations (hF : ∀ n ∈ fixedNames, N n) {c : Name}
    (hc : natOpNames.contains c = true) : ∀ q ∈ natOpEquations 0 c, Sc N q.1 ∧ Sc N q.2 := by
  intro q hq
  have h := List.all_eq_true.mp (List.all_eq_true.mp natOpEquations_fixed c
    (List.contains_iff_mem.mp hc)) q hq
  rw [Bool.and_eq_true] at h
  exact ⟨sc_fixed hF h.1, sc_fixed hF h.2⟩

theorem sc_byteOpEquations (hF : ∀ n ∈ fixedNames, N n) {c : Name}
    (hc : byteOpNames.contains c = true) : ∀ q ∈ byteOpEquations 0 c, Sc N q.1 ∧ Sc N q.2 := by
  intro q hq
  have h := List.all_eq_true.mp (List.all_eq_true.mp byteOpEquations_fixed c
    (List.contains_iff_mem.mp hc)) q hq
  rw [Bool.and_eq_true] at h
  exact ⟨sc_fixed hF h.1, sc_fixed hF h.2⟩

theorem sc_divModCertStmts (hF : ∀ n ∈ fixedNames, N n) {c : Name}
    (hc : natDivModNames.contains c = true) : ScStmts N (divModCertStmts c) := by
  intro q hq
  have h := List.all_eq_true.mp (List.all_eq_true.mp divModCertStmts_fixed c
    (List.contains_iff_mem.mp hc)) q hq
  rw [Bool.and_eq_true] at h
  exact ⟨fun e he => sc_fixed hF (List.all_eq_true.mp h.1 e he), sc_fixed hF h.2⟩

theorem sc_strCertStmts (hF : ∀ n ∈ fixedNames, N n) :
    ∀ s ∈ strCertStmts, ScAll N s.2.1 ∧ Sc N s.2.2 := by
  intro q hq
  have h := List.all_eq_true.mp strCertStmts_fixed q hq
  rw [Bool.and_eq_true] at h
  exact ⟨fun e he => sc_fixed hF (List.all_eq_true.mp h.1 e he), sc_fixed hF h.2⟩

section
variable {E₁ E₂ : Env} (hx : Agree N env₁ env₂) (hE : Agree N E₁ E₂)
include hx hE

theorem checkByteOp_sim (hF : ∀ n ∈ fixedNames, N n) {c : Name}
    (hc : byteOpNames.contains c = true) :
    Sim TT (checkByteOp (pureOps (.verified lim)) env₂ E₂ c) (checkByteOp (pureOps (.verified lim)) env₁ E₁ c) := by
  have hN : N c := hF c (List.contains_iff_mem.mp
    (List.all_eq_true.mp (by decide +kernel : byteOpNames.all fixedNames.contains = true) c
      (List.contains_iff_mem.mp hc)))
  unfold checkByteOp
  rw [byteOpGuard_ext hE hF, byteOpStoredOk_ext hE hN, byteOpTowerOk_ext hx hF, hE.find hN]
  sim
  split
  · rename_i hf
    have hv := hE.value hN hf
    refine SimR.bind (certifyEqs_sim hx 3 fun q hq => ?_) fun ok _ => ?_
    · obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
      have := sc_byteOpEquations hF hc q' hq'
      exact ⟨sc_substConst0 hv this.1, sc_substConst0 hv this.2⟩
    · sim
  · exact SimR.err

omit hE in
theorem checkDivModPinLoop_sim (h : CertIn N pins) {c : Name} (hc : natDivModNames.contains c = true)
    {v : Expr} (hv : Sc N v) : ∀ {ps : List NatOpPinSet} (tried tried' : List String),
    (∀ p ∈ ps, p ∈ pins) →
    Sim TT (checkDivModPinLoop (pureOps (.verified lim)) env₂ c v ps tried)
      (checkDivModPinLoop (pureOps (.verified lim)) env₁ c v ps tried')
  | [], _, _, _ => by simp only [checkDivModPinLoop]; exact SimR.err
  | ps :: rest, tried, tried', hm => by
    have ⟨h1, h2, h3⟩ := h.divMod (hm ps List.mem_cons_self) hc
    have hs := sc_divModCertStmts h.fixed hc
    have hg : divModPinGuard ps env₂ c = divModPinGuard ps env₁ c := by
      unfold divModPinGuard
      rw [constsResolve_ext hx h1, typePinsGuard_ext hx h3]
    have hg' : divModCertsGuard ps env₂ c v = divModCertsGuard ps env₁ c v := by
      unfold divModCertsGuard
      rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
      refine forall₂_congr fun p hp => ?_
      have hz := List.of_mem_zip (a := p.1) (b := p.2) hp
      rw [divModCertGuard_ext hx c hv (hs _ hz.1).1 (hs _ hz.1).2 (h2 _ hz.2)]
    have next := fun t t' => checkDivModPinLoop_sim h hc hv (ps := rest) t t'
      fun p hp => hm p (List.mem_cons_of_mem _ hp)
    simp only [checkDivModPinLoop]
    rw [hg, hg']
    refine SimR.ite (fun _ => ?_) fun _ => next _ _
    refine SimR.bind (P := TT) ?_ fun b _ => SimR.ite (fun _ => Sim.unit) fun _ => next _ _
    unfold checkDivModPinAt
    refine SimR.bind (checkTypePins_sim hx h3) fun b _ => ?_
    refine SimR.ite (fun _ => ?_) fun _ => Sim.pure trivial
    refine SimR.bind (isDefEq_sim hx 0 hv h1) fun b _ => ?_
    refine SimR.ite (fun _ => ?_) fun _ => Sim.pure trivial
    exact checkDivModCerts_sim hx (h.fixed _ (List.contains_iff_mem.mp (by decide +kernel))) c hv hs h2

theorem checkDivModPin_sim (h : CertIn N pins) {c : Name}
    (hc : natDivModNames.contains c = true) :
    Sim TT (checkDivModPin (pureOps (.verified lim)) pins env₂ E₂ c)
      (checkDivModPin (pureOps (.verified lim)) pins env₁ E₁ c) := by
  have hN : N c := h.fixed c (List.contains_iff_mem.mp
    (List.all_eq_true.mp (by decide +kernel : natDivModNames.all fixedNames.contains = true) c
      (List.contains_iff_mem.mp hc)))
  unfold checkDivModPin
  rw [divModEnvGuard_ext hE h.fixed hN, hE.find hN]
  refine SimR.ite (fun _ => ?_) fun _ => SimR.err
  split
  · rename_i hf
    exact checkDivModPinLoop_sim hx h hc (hE.value hN hf) _ _ fun _ h => h
  · exact SimR.err

omit hE in
theorem checkStrCertLoop_sim (h : CertIn N pins) : ∀ {ps : List NatOpPinSet}
    (tried tried' : List String), (∀ p ∈ ps, p ∈ pins) →
    Sim TT (checkStrCertLoop (pureOps (.verified lim)) env₂ ps tried)
      (checkStrCertLoop (pureOps (.verified lim)) env₁ ps tried')
  | [], _, _, _ => by simp only [checkStrCertLoop]; exact SimR.err
  | ps :: rest, tried, tried', hm => by
    have ⟨h1, h2, h3⟩ := h.str (hm ps List.mem_cons_self)
    have hs := sc_strCertStmts h.fixed
    have hu := utf8EncodeStored_ext hx h.fixed
    have hg : strPinGuard env₂ ps = strPinGuard env₁ ps := by
      unfold strPinGuard
      have : ((strCertStmts.zip ps.stringProofs).all fun p => strCertGuard env₂ p.1.2.1 p.1.2.2 p.2) =
          (strCertStmts.zip ps.stringProofs).all fun p => strCertGuard env₁ p.1.2.1 p.1.2.2 p.2 := by
        rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
        refine forall₂_congr fun p hp => ?_
        have hz := List.of_mem_zip (a := p.1) (b := p.2) hp
        rw [strCertGuard_ext hx (hs _ hz.1).1 (hs _ hz.1).2 (h2 _ hz.2)]
      rw [this, constsResolve_ext hx h1, typePinsGuard_ext hx h3]
    have next := fun t t' => checkStrCertLoop_sim h (ps := rest) t t'
      fun p hp => hm p (List.mem_cons_of_mem _ hp)
    simp only [checkStrCertLoop]
    rw [hg]
    refine SimR.ite (fun _ => ?_) fun _ => next _ _
    refine SimR.bind (P := TT) ?_ fun b _ => SimR.ite (fun _ => Sim.unit) fun _ => next _ _
    unfold checkStrCertsAt
    rw [hu.1]
    refine SimR.bind (checkTypePins_sim hx h3) fun b _ => ?_
    refine SimR.ite (fun _ => ?_) fun _ => Sim.pure trivial
    refine SimR.bind (isDefEq_sim hx 0 hu.2 h1) fun b _ => ?_
    refine SimR.ite (fun _ => ?_) fun _ => Sim.pure trivial
    exact checkStrCerts_sim hx h.fixed hs h2

omit hE in
theorem checkStrCertPin_sim (h : CertIn N pins) :
    Sim TT (checkStrCertPin (pureOps (.verified lim)) pins env₂)
      (checkStrCertPin (pureOps (.verified lim)) pins env₁) := by
  unfold checkStrCertPin
  rw [strCertEnvGuard_ext hx h.fixed]
  sim
  exact checkStrCertLoop_sim hx h _ _ fun _ h => h

omit hx hE in
/-- The statements at a definition's value are those at a fixed name they do not use otherwise, with
the value put in. -/
theorem ofListCertStmts_subst (v : Expr) : ofListCertStmts v =
    (ofListCertStmts (.const natPredName [])).map fun s =>
      (s.1.map (Expr.substConst0 natPredName v), Expr.substConst0 natPredName v s.2) := by rfl

omit hx hE in
theorem charOfNatCertStmts_subst (v : Expr) : charOfNatCertStmts v =
    (charOfNatCertStmts (.const natPredName [])).map fun s =>
      (s.1.map (Expr.substConst0 natPredName v), Expr.substConst0 natPredName v s.2) := by rfl

omit hx hE in
theorem sc_ofListCertStmtsAt (hF : ∀ n ∈ fixedNames, N n) (c : Name) {v : Expr} (hv : Sc N v) :
    ScStmts N (ofListCertStmtsAt c v) := by
  have key : ∀ l : List (List Expr × Expr), (l.all fun s => s.1.all fixedB && fixedB s.2) = true →
      ScStmts N (l.map fun s =>
        (s.1.map (Expr.substConst0 natPredName v), Expr.substConst0 natPredName v s.2)) := by
    intro l hl s hs
    obtain ⟨s', hs', rfl⟩ := List.mem_map.mp hs
    have h := List.all_eq_true.mp hl s' hs'
    rw [Bool.and_eq_true] at h
    exact ⟨scAll_map.mpr fun e he =>
      sc_substConst0 hv (sc_fixed hF (List.all_eq_true.mp h.1 e he)),
      sc_substConst0 hv (sc_fixed hF h.2)⟩
  unfold ofListCertStmtsAt
  split
  · rw [ofListCertStmts_subst]; exact key _ (by decide +kernel)
  · rw [charOfNatCertStmts_subst]; exact key _ (by decide +kernel)

omit hE in
theorem checkOfListLoop_sim (h : CertIn N pins) {c : Name} (hc : ofListGateNames.contains c = true)
    {v : Expr} (hv : Sc N v) : ∀ {ps : List NatOpPinSet} (tried tried' : List String),
    (∀ p ∈ ps, p ∈ pins) →
    Sim TT (checkOfListLoop (pureOps (.verified lim)) env₂ c v ps tried)
      (checkOfListLoop (pureOps (.verified lim)) env₁ c v ps tried')
  | [], _, _, _ => by simp only [checkOfListLoop]; exact SimR.err
  | ps :: rest, tried, tried', hm => by
    have ⟨h1, h2, h3⟩ := h.ofList (hm ps List.mem_cons_self) hc
    have hs := sc_ofListCertStmtsAt h.fixed c hv
    have hp : ScAll N (ofListProofsAt ps c v) :=
      scAll_map.mpr fun e he => sc_substConstAll hv (h2 e he)
    have hu := utf8EncodeStored_ext hx h.fixed
    have hg : ofListPinGuard env₂ c v ps = ofListPinGuard env₁ c v ps := by
      unfold ofListPinGuard
      have : (((ofListCertStmtsAt c v).zip (ofListProofsAt ps c v)).all
            fun p => teleCertGuard env₂ p.1.1 p.1.2 p.2) =
          ((ofListCertStmtsAt c v).zip (ofListProofsAt ps c v)).all
            fun p => teleCertGuard env₁ p.1.1 p.1.2 p.2 := by
        rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
        refine forall₂_congr fun p hp' => ?_
        have hz := List.of_mem_zip (a := p.1) (b := p.2) hp'
        rw [teleCertGuard_ext hx (hs _ hz.1).1 (hs _ hz.1).2 (hp _ hz.2)]
      rw [this, constsResolve_ext hx h1, typePinsGuard_ext hx h3]
    have next := fun t t' => checkOfListLoop_sim h hc hv (ps := rest) t t'
      fun p hp => hm p (List.mem_cons_of_mem _ hp)
    simp only [checkOfListLoop]
    rw [hg]
    refine SimR.ite (fun _ => ?_) fun _ => next _ _
    refine SimR.bind (P := TT) ?_ fun b _ => SimR.ite (fun _ => Sim.unit) fun _ => next _ _
    unfold checkOfListCertsAt
    rw [hu.1]
    refine SimR.bind (checkTypePins_sim hx h3) fun b _ => ?_
    refine SimR.ite (fun _ => ?_) fun _ => Sim.pure trivial
    refine SimR.ite (fun _ => ?_) fun _ => checkTeleCerts_sim hx hs hp
    refine SimR.bind (isDefEq_sim hx 0 hu.2 h1) fun b _ => ?_
    exact SimR.ite (fun _ => checkTeleCerts_sim hx hs hp) fun _ => Sim.pure trivial

theorem checkOfListGate_sim (h : CertIn N pins) (c : Name) :
    Sim TT (checkOfListGate (pureOps (.verified lim)) pins env₂ E₂ c)
      (checkOfListGate (pureOps (.verified lim)) pins env₁ E₁ c) := by
  unfold checkOfListGate
  refine SimR.ite (fun hc => ?_) fun _ => Sim.unit
  have hN : N c := h.fixed c (List.contains_iff_mem.mp
    (List.all_eq_true.mp (by decide +kernel : ofListGateNames.all fixedNames.contains = true) c
      (List.contains_iff_mem.mp hc)))
  have he : ofListEnvOk env₂ E₂ c = ofListEnvOk env₁ E₁ c := by
    unfold ofListEnvOk strTableOk
    rw [charTowerOk_ext hx h.fixed, strCertEnvGuard_ext hx h.fixed,
      charOfNatEnvGuard_ext hx h.fixed, hE.find hN]
    simp (disch := decide +kernel) only [find_fixed hx h.fixed, findProj_fixed hx h.fixed]
  rw [he, hE.find hN]
  sim
  split
  · rename_i v _ hf
    have hv := hE.value hN hf
    have rest := checkOfListLoop_sim (lim := lim) hx h hc hv (ps := pins) [] [] fun _ h => h
    dsimp only
    refine SimR.ite (fun _ => ?_) fun _ => rest
    refine SimR.bind (isDefEq_sim hx 1 ?_ ?_) fun b _ => ?_
    · exact ⟨h.fixed _ (List.contains_iff_mem.mp (by decide +kernel)), hv,
        sc_fixed h.fixed (e := listCharTy) (by decide +kernel)⟩
    · exact sc_fixed h.fixed (e := (ofListBytesEq (.bvar 0)).2) (by decide +kernel)
    · exact SimR.ite (fun _ => rest) fun _ => SimR.err
  · exact SimR.err

theorem checkReducePin_sim (h : CertIn N pins) {c : Name} (hc : reduceOpNames.contains c = true)
    {v : Expr} (hv : Sc N v) :
    Sim TT (checkReducePin (pureOps (.verified lim)) env₂ E₂ c v)
      (checkReducePin (pureOps (.verified lim)) env₁ E₁ c v) := by
  have key : reduceOpNames.all (fun c => fixedNames.contains c && fixedB (reduceDeclPin c) &&
      fixedB (reduceCertVar c)) = true := by decide +kernel
  have hk := List.all_eq_true.mp key c (List.contains_iff_mem.mp hc)
  simp only [Bool.and_eq_true] at hk
  have hN : N c := h.fixed c (List.contains_iff_mem.mp hk.1.1)
  have hp := sc_fixed h.fixed hk.1.2
  have hx' := sc_fixed h.fixed hk.2
  have hg : reducePinGuard env₂ c = reducePinGuard env₁ c := by
    unfold reducePinGuard; rw [constsResolve_ext hx hp]
  unfold checkReducePin
  rw [reduceStoredOk_ext hE hN, reduceElemOk_ext hx h.fixed, hg]
  refine SimR.ite (fun _ => ?_) fun _ => SimR.err
  refine SimR.ite (fun _ => ?_) fun _ => SimR.err
  refine SimR.bind (isDefEq_sim hx 0 hv hp) fun b _ => ?_
  refine SimR.ite (fun _ => ?_) fun _ => SimR.err
  refine SimR.bind (isDefEq_sim hx 1 ⟨hv, hx'⟩ hx') fun b _ => ?_
  sim

omit hE in
theorem stdAxiomOk_ext (h : CertIn N pins) (cv : ConstantVal) :
    stdAxiomOk env₂ cv = stdAxiomOk env₁ cv := by
  unfold stdAxiomOk
  simp (disch := decide +kernel) only [find_fixed hx h.fixed]

omit hE in
theorem trustCompilerOk_ext (h : CertIn N pins) (cv : ConstantVal) :
    trustCompilerOk env₂ cv = trustCompilerOk env₁ cv := by
  unfold trustCompilerOk
  simp (disch := decide +kernel) only [find_fixed hx h.fixed]

omit hE in
theorem ofReduceAxOk_ext (h : CertIn N pins) (cv : ConstantVal) :
    ofReduceAxOk env₂ cv = ofReduceAxOk env₁ cv := by
  have hc : N (ofReduceOp cv.name) := by
    unfold ofReduceOp
    split
    · exact h.fixed _ (List.contains_iff_mem.mp (by decide +kernel))
    · exact h.fixed _ (List.contains_iff_mem.mp (by decide +kernel))
  unfold ofReduceAxOk
  dsimp only
  rw [reduceElemOk_ext hx h.fixed, reduceStoredOk_ext hx hc]
  simp (disch := decide +kernel) only [find_fixed hx h.fixed]

end

end ConLeche.Verify
