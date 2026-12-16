module

public import ConLeche.Model.Modular.RestrictAgree
import ConLeche.Model.StreamConsts
import ConLeche.Model.BasisBlocks

public section

/-!
# A context's constant-level laws, read from their sources

The second part of `ctxModel` (`Model/Modular/Restrict.lean`): the context's well-formedness, and
the laws keyed on one stored constant — its type, a definition's value, a constructor's arity, the
basis pins, the `Nat` heads, `Eq`, the compiler-trust opaques, the structure tables and the rules'
constructors.  Each is read off the law of its source, at the constant's own source `E n`: what
the law reads is read alike there (`CtxRead.scope`, `CtxRead.deep`), so it has one value
(`CtxSrc.eval_eq`).
-/

namespace ConLeche.Model.Modular

open ConLeche ConLeche.Modular ConLeche.Model ConLeche.Verify ConLeche.Sem SetTheory

universe w

/-! ## Refinement -/

theorem Refines.cv {ci ci' : ConstantInfo} (h : Refines ci ci') :
    ci.toConstantVal = ci'.toConstantVal := h.alike.cv

/-- A definition or theorem: the kinds a context may present as a statement. -/
@[expose] def _root_.ConLeche.ConstantInfo.isDT : ConstantInfo → Bool
  | .defnInfo .. | .thmInfo .. => true
  | _ => false

/-- **A copy refining a constant that is no definition or theorem is that constant.** -/
theorem Refines.eq_of_isDT {ci ci' : ConstantInfo} (h : Refines ci ci') (hk : ci'.isDT = false) :
    ci = ci' := by
  rcases h with h | ⟨rfl, h⟩
  · exact h
  · cases ci' <;> simp_all [ConstantInfo.isStmtKind, ConstantInfo.isDT] <;> rfl

theorem atLps_isDT (ci : ConstantInfo) (ps : List Name) : (ci.atLps ps).isDT = ci.isDT := by
  cases ci <;> rfl

theorem pinnedInfo_isDT : ∀ b : Bool, ∀ n ∈ reservedBasisNames, (pinnedInfoAt b n).isDT = false := by
  decide

/-- A literal's shape carries to a refining copy. -/
theorem litShapeOk_refines {ci ci' : ConstantInfo} (h : Refines ci ci')
    (hs : litShapeOk ci' = true) : litShapeOk ci = true := by
  rcases h with rfl | ⟨rfl, hk⟩
  · exact hs
  · rw [← hs]
    cases ci' <;> simp only [ConstantInfo.isStmtKind, Bool.false_eq_true] at hk <;>
      simp only [litShapeOk, ConstantInfo.name, ConstantInfo.toConstantVal, natIndOk, natZeroOk,
        natSuccOk, stringTyOk, stringOfByteArrayTyOk, listTyOk, listNilTyOk, listConsTyOk,
        byteArrayTyOk, byteArrayMkTyOk, arrayTyOk, arrayMkTyOk, uint8TyOk, uint8OfNatTyOk] <;> rfl

theorem NestedRead.mono {p q : Expr → Bool} {lps : List Name} {tyA : Expr} {mI rP cnP : Nat}
    {lvls : List Level} {pins : List Expr} (h : NestedRead p lps tyA mI rP cnP lvls pins)
    (hq : ∀ pin ∈ pins, q pin = true) : NestedRead q lps tyA mI rP cnP lvls pins := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, h2, fun pin hp => ⟨(h3 pin hp).1, (h3 pin hp).2.1, hq pin hp, (h3 pin hp).2.2.2⟩, h4⟩

/-- **Two pinned level-free leaves have one value**: both are their pin's. -/
theorem BasisPinned.val_nil_eq {V : Type w} [SetTheory V] {env env' : Env}
    {M M' : Name → List Nat → V} (h : BasisPinned env M) (h' : BasisPinned env' M') {k : Name}
    {ci ci' : ConstantInfo} (hf : env.find? k = some ci) (hf' : env'.find? k = some ci')
    (hres : reservedBasisNames.contains k = true)
    (hl : (pinnedInfo k).toConstantVal.levelParams = []) {x : V}
    (hp : pinnedVal k [] = some x)
    (hnq : ConLeche.Verify.quotFormNames.contains k = false := by decide) : M k [] = M' k [] := by
  rw [h.val hf hres (by rw [h.lps_length hf hres, hl]; rfl) hp hnq,
    h'.val hf' hres (by rw [h'.lps_length hf' hres, hl]; rfl) hp hnq]

namespace CtxSrc

variable {V : Type w} [SetTheory V] {C : Env} {E R : Name → Env}
  {MC : Name → List Nat → V} (S : CtxSrc V C E R MC)
include S

/-! ## Reading off the part read alike -/

/-- What a stored constant's laws read is read alike. -/
theorem scopeR {n : Name} {ci : ConstantInfo} (hf : C.find? n = some ci) :
    EntryScopedP (fun d => ((R n).find? d).isSome = true) C n ci := S.read.scope n ci hf

omit [SetTheory V] S in
theorem resR {n : Name} {e : Expr} (h : Expr.constsAll (fun d => ((R n).find? d).isSome = true) e) :
    e.constsResolve (R n) = true := (Expr.constsResolve_iff (R n)).mpr h

theorem resC {n : Name} {e : Expr} (h : e.constsResolve (R n) = true) :
    e.constsResolve C = true :=
  Expr.constsResolve_of_find (fun _ hd => S.storedC hd) h

omit [SetTheory V] S in
theorem resInst {n : Name} {e : Expr} (h : e.constsResolve (R n) = true) (ks : List Name)
    (us : List Level) : (e.instantiateLevelParams ks us).constsResolve (R n) = true := by
  rw [Expr.constsResolve_instantiateLevelParams]; exact h

/-- An inductive kind read alike: its type is read alike. -/
theorem deepType {n d : Name} (hn : (C.find? n).isSome = true) (hd : ((R n).find? d).isSome = true)
    {ci : ConstantInfo} (hf : C.find? d = some ci) (hk : ci.isIndKind = true) :
    ci.toConstantVal.type.constsResolve (R n) = true :=
  resR (S.read.deep n d ci hn hd hf hk).1

/-- A stored constant, with its source's copy and that copy's well-formedness. -/
theorem srcWF {n : Name} {ci : ConstantInfo} (hf : C.find? n = some ci) :
    ∃ ci', (E n).find? n = some ci' ∧ Refines ci ci' ∧ ConstWF (E n) ci' := by
  obtain ⟨ci', hf', hr⟩ := S.src hf
  exact ⟨ci', hf', hr, (S.m n).wf.consts _ (Env.find?_mem hf')⟩

/-- A stored reserved name is its source's constant. -/
theorem src_reserved {n : Name} {ci : ConstantInfo} (hf : C.find? n = some ci)
    (hres : reservedBasisNames.contains n = true) : (E n).find? n = some ci := by
  obtain ⟨ci', hf', hr⟩ := S.src hf
  obtain ⟨b, hc, -⟩ := (S.m n).laws.basis_pinned n ci' hf' hres
  have hk : ci'.isDT = false := by
    rw [hc.1, atLps_isDT]; exact pinnedInfo_isDT b n (List.contains_iff_mem.mp hres)
  rw [hf', hr.eq_of_isDT hk]

/-! ## Well-formedness -/

theorem nodup : NodupNames C := S.read.nodup

theorem find_of_mem {c : ConstantInfo} (hc : c ∈ C.consts) : C.find? c.name = some c :=
  ConLeche.Cached.find?_of_mem_nodup S.nodup hc

/-- **The context is well formed.** -/
theorem wf : EnvWF C := by
  refine ⟨fun c hc => ?_, fun c hc => ?_, fun t ht => ?_, fun c hc => ?_, fun c hc => ?_,
    fun c hc => ?_⟩
  · have hf := S.find_of_mem hc
    obtain ⟨ci', hf', hr, hwf'⟩ := S.srcWF hf
    have hsc := S.scopeR hf
    obtain ⟨h1, h2, -, h4, hdef, hrec⟩ := hwf'
    refine ⟨by rw [hr.cv]; exact h1, by rw [hr.cv]; exact h2, S.resC (resR hsc.1),
      by rw [hr.cv]; exact h4, fun cv v hint he => ?_, fun cv mI rP isK rules he r hrr => ?_⟩
    · have he' : ci' = .defnInfo cv v hint := by
        have := S.src_eq hf (by rw [he]; exact fun _ h => nomatch h)
        rw [hf'] at this; exact (Option.some.inj this).trans he
      obtain ⟨a, b, -, d⟩ := hdef cv v hint he'
      exact ⟨a, b, S.resC (resR (hsc.2.1 cv v hint he)), d⟩
    · have he' : ci' = .recInfo cv mI rP isK rules := by
        have := S.src_ind hf (by rw [he]; rfl)
        rw [hf'] at this; exact (Option.some.inj this).trans he
      obtain ⟨a, b, -, d, e⟩ := hrec cv mI rP isK rules he' r hrr
      obtain ⟨hrh, -, hpins⟩ := hsc.2.2.1 cv mI rP isK rules he r hrr
      exact ⟨a, b, S.resC (resR hrh), d, fun lvls pins hn =>
        NestedRead.mono (e lvls pins hn) fun pin hp => S.resC (resR (hpins lvls pins hn pin hp))⟩
  · have hf := S.find_of_mem hc
    obtain ⟨ci', hf', hr⟩ := S.src hf
    exact litShapeOk_refines hr ((S.m c.name).wf.shapes _ (Env.find?_mem hf'))
  · obtain ⟨hft, cv, caps, hfT⟩ := S.read.tables_mem t ht
    have hT := isSome_of hfT
    have htE : (E t.structName).findTable? t.structName = some t := by
      rw [← S.table_eq hT (S.selfR hfT)]; exact hft
    obtain ⟨-, hsize, hbodies⟩ := (S.m t.structName).wf.table htE
    refine ⟨hT, hsize, fun i b hb => ?_⟩
    obtain ⟨a, b', -, d⟩ := hbodies i b hb
    obtain ⟨-, -, -, hind, -⟩ := S.scopeR hfT
    exact ⟨a, b', S.resC (resR (((hind cv caps rfl).2 t hft).2 b
      (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hb)))), d⟩
  · intro cv caps he
    subst he
    exact (S.m _).wf.inds _
      (Env.find?_mem (S.src_eq (S.find_of_mem hc) fun _ h => nomatch h)) cv caps rfl
  · intro cv nP nF T he
    subst he
    exact (S.m _).wf.ctors _
      (Env.find?_mem (S.src_eq (S.find_of_mem hc) fun _ h => nomatch h)) cv nP nF T rfl
  · intro cv mI rP isK rules he
    subst he
    exact (S.m _).wf.rules _
      (Env.find?_mem (S.src_eq (S.find_of_mem hc) fun _ h => nomatch h)) cv mI rP isK rules rfl

/-! ## The types, the definitions, the constructors' arity -/

theorem const_ty : ∀ n ci, C.find? n = some ci →
    ∀ vals : List Nat, vals.length = ci.toConstantVal.levelParams.length →
      WellDenotedTy MC (Level.assign ci.toConstantVal.levelParams vals) σ₀ ρ₀
          ci.toConstantVal.type ∧
        MC n vals ∈ˢ eval MC (Level.assign ci.toConstantVal.levelParams vals) σ₀ ρ₀
          ci.toConstantVal.type := by
  intro n ci hf vals hl
  obtain ⟨ci', hf', hr⟩ := S.src hf
  have hn := isSome_of hf
  have hres := resR (S.scopeR hf).1
  rw [hr.cv] at hl hres ⊢
  obtain ⟨⟨hwd, hty⟩, hmem⟩ := (S.m n).const_ty n ci' hf' vals hl
  refine ⟨⟨(S.WD_eq hn hres _ _ _).mpr hwd, by rw [S.eval_eq hn hres]; exact hty⟩, ?_⟩
  rw [S.eval_eq hn hres, S.leafSelf hf]; exact hmem

theorem defn : ∀ n cv value hint, C.find? n = some (.defnInfo cv value hint) →
    ∀ vals : List Nat,
      MC n vals = eval MC (Level.assign cv.levelParams vals) σ₀ ρ₀ value ∧
        WellDenoted MC (Level.assign cv.levelParams vals) σ₀ ρ₀ value := by
  intro n cv value hint hf vals
  have hE := S.src_eq hf fun _ h => nomatch h
  have hn := isSome_of hf
  have hres := resR ((S.scopeR hf).2.1 cv value hint rfl)
  obtain ⟨heq, hwd⟩ := (S.m n).defn n cv value hint hE vals
  exact ⟨by rw [S.leafSelf hf, heq, S.eval_eq hn hres], (S.WD_eq hn hres _ _ _).mpr hwd⟩

theorem ctor_arity : ∀ n cv nP nF T, C.find? n = some (.ctorInfo cv nP nF T) →
    ∀ vals : List Nat, vals.length ≠ cv.levelParams.length → MC n vals = pt := by
  intro n cv nP nF T hf vals hl
  rw [S.leafSelf hf]
  exact (S.m n).ctor_arity n cv nP nF T (S.src_eq hf fun _ h => nomatch h) vals hl

/-! ## The model-free laws -/

/-- **The context's tables are its sources'**, entry by entry. -/
theorem proj_ok : ProjOkT C := by
  intro T tbl ht
  obtain ⟨-, hsn, hT⟩ := Env.findTable?_mem ht
  have hR := S.read.self T hT
  have htE : (E T).findTable? T = some tbl := by rw [← S.table_eq hT hR]; exact ht
  obtain ⟨r1, r2, r3, ⟨cvT, capsT, hfT, hlpT⟩, ⟨cvC, iT, hfC, hlpC, hstrip⟩⟩ :=
    (S.m T).laws.proj_ok T tbl htE
  rw [hsn] at hfT
  have hfTC := S.findC hT hR hfT rfl
  obtain ⟨-, -, -, hind, -⟩ := S.scopeR hfTC
  have hcR : ((R T).find? tbl.ctor).isSome = true := ((hind cvT capsT rfl).2 tbl ht).1
  refine ⟨r1, r2, r3, ⟨cvT, capsT, by rw [hsn]; exact hfTC, hlpT⟩,
    ⟨cvC, iT, S.findC hT hcR hfC rfl, hlpC, hstrip⟩⟩

/-- **The rules' constructors are stored in the context.** -/
theorem rec_ctors : RecCtorsStored C := by
  intro n cv mI rP isK rules hf r hr
  have hE := S.src_ind hf rfl
  obtain ⟨cvj, cnP, cnF, T, hfc⟩ := (S.m n).laws.rec_ctors n cv mI rP isK rules hE r hr
  have hcR := ((S.scopeR hf).2.2.1 cv mI rP isK rules rfl r hr).2.1
  exact ⟨cvj, cnP, cnF, T, S.findC (isSome_of hf) hcR hfc rfl⟩

omit [SetTheory V] S in
/-- What a term reads does not depend on its universe levels. -/
theorem constsAll_instantiateLevelParams (p : Name → Prop) (ks : List Name) (us : List Level)
    (e : Expr) : Expr.constsAll p (e.instantiateLevelParams ks us) ↔ Expr.constsAll p e := by
  induction e with
  | fvar _ _ ih => simp only [Expr.instantiateLevelParams, Expr.constsAll, ih]
  | app f a ihf iha => simp only [Expr.instantiateLevelParams, Expr.constsAll, ihf, iha]
  | lam t b iht ihb => simp only [Expr.instantiateLevelParams, Expr.constsAll, iht, ihb]
  | forallE t b iht ihb => simp only [Expr.instantiateLevelParams, Expr.constsAll, iht, ihb]
  | letE t v b iht ihv ihb =>
    simp only [Expr.instantiateLevelParams, Expr.constsAll, iht, ihv, ihb]
  | proj s i e ih => simp only [Expr.instantiateLevelParams, Expr.constsAll, ih]
  | _ => exact Iff.rfl

omit [SetTheory V] S in
/-- **`Quot.mk`, `Quot.lift` and `Quot.ind` read `Quot`**: a copy of one of their pins, in either
form, mentions it in its type. -/
theorem quotName_read {p : Name → Prop} {b : Bool} {n : Name} {ci : ConstantInfo}
    (hn : n = quotMkName ∨ n = quotLiftName ∨ n = quotIndName)
    (hc : PinCopy ci (pinnedInfoAt b n)) (h : Expr.constsAll p ci.toConstantVal.type) :
    p quotName := by
  rw [hc.1] at h
  rcases hn with rfl | rfl | rfl <;> rw [pinnedInfoAt_of_ne b (by decide) (by decide)] at h
  · change Expr.constsAll p (quotMkA.toConstantVal.type.instantiateLevelParams
      quotMkA.toConstantVal.levelParams _) at h
    rw [constsAll_instantiateLevelParams] at h
    obtain ⟨-, -, -, ⟨hq, -⟩, -⟩ := h
    exact hq
  · change Expr.constsAll p (quotLiftA.toConstantVal.type.instantiateLevelParams
      quotLiftA.toConstantVal.levelParams _) at h
    rw [constsAll_instantiateLevelParams] at h
    obtain ⟨-, -, -, -, -, ⟨⟨hq, -⟩, -⟩, -⟩ := h
    exact hq
  · change Expr.constsAll p (quotIndA.toConstantVal.type.instantiateLevelParams
      quotIndA.toConstantVal.levelParams _) at h
    rw [constsAll_instantiateLevelParams] at h
    obtain ⟨-, -, -, -, ⟨⟨hq, -⟩, -⟩, -⟩ := h
    exact hq

/-- **The basis pins hold in the context**, valued as the source; the stored `Quot` a quotient
constant reads is the context's (its own, or one its type reads). -/
theorem basis_pinned : BasisPinned C MC := by
  intro n ci hf hres
  have hE := S.src_reserved hf hres
  obtain ⟨b, h1, hqf, h2, h3⟩ := (S.m n).laws.basis_pinned n ci hE hres
  refine ⟨b, h1, fun hm => ?_, fun cv mI rP isK rules hci rl hrl hp cvj cnP cnF T hfc us hus => ?_,
    fun vals x hl hp => ?_⟩
  · obtain ⟨ciQ, hfQ, hcQ⟩ := hqf hm
    refine ⟨ciQ, ?_, hcQ⟩
    by_cases hnq : n = quotName
    · subst hnq
      rw [hE] at hfQ
      obtain rfl := Option.some.inj hfQ
      exact hf
    · have hn : n = quotMkName ∨ n = quotLiftName ∨ n = quotIndName := by
        simp only [ConLeche.Verify.quotFormNames, List.contains_cons, List.contains_nil,
          Bool.or_false, Bool.or_eq_true, beq_iff_eq] at hm
        rcases hm with h | h | h | h
        · exact absurd h hnq
        all_goals simp [h]
      have hd := quotName_read hn h1 (S.scopeR hf).1
      refine S.findC (isSome_of hf) hd hfQ ?_
      rw [hcQ.1]
      cases b <;> rfl
  · have hcR := ((S.scopeR hf).2.2.1 cv mI rP isK rules hci rl hrl).2.1
    exact h2 cv mI rP isK rules hci rl hrl hp cvj cnP cnF T
      (S.findE (isSome_of hf) hcR hfc rfl) us hus
  · rw [S.leafSelf hf]; exact h3 vals x hl hp

/-! ## The value laws keyed on one constant -/

theorem nat_heads : NatHeads C MC := by
  intro hs
  obtain ⟨cvN, capsN, cv0, i0, j0, T0, cv1, i1, j1, T1, hfN, hfZ, hfS, -⟩ := natLitSupported_inv hs
  -- the source of `Nat` stores the trio
  have hEN := S.src_reserved hfN (by decide)
  have htrio := (S.nat natName).trio (.inl (by rw [hEN]; rfl))
  have hbE := (S.m natName).laws.basis_pinned
  have hsE : natLitSupported (E natName) = true :=
    natLitSupported_of_shapes
      (fun _ c hc => (S.m natName).wf.shapes _ (Env.find?_mem hc)) hbE.natKinds
      (by simp only [natLitStored, Bool.and_eq_true]; exact ⟨⟨htrio.1, htrio.2.1⟩, htrio.2.2⟩)
  obtain ⟨ciZ, hEZ⟩ := Option.isSome_iff_exists.mp htrio.2.1
  obtain ⟨ciS, hES⟩ := Option.isSome_iff_exists.mp htrio.2.2
  have hb := S.basis_pinned
  have hN : MC natName [] = (S.m natName).M natName [] :=
    BasisPinned.val_nil_eq hb hbE hfN hEN (by decide) rfl (pinnedValS_nat (V := V) [])
  have hZ : MC natZeroName [] = (S.m natName).M natZeroName [] :=
    BasisPinned.val_nil_eq hb hbE hfZ hEZ (by decide) rfl (pinnedValS_natZero (V := V) [])
  have hS : MC natSuccName [] = (S.m natName).M natSuccName [] :=
    BasisPinned.val_nil_eq hb hbE hfS hES (by decide) rfl (pinnedValS_natSucc (V := V) [])
  obtain ⟨hl1, hl2, hl3⟩ := (S.m natName).laws.nat_heads hsE
  refine ⟨?_, ?_, ?_⟩
  · rwa [hN, hZ]
  · rw [hS, SetModel.piR_ext hN fun _ _ => hN]
    exact hl2
  · rwa [hN]

theorem eq_law : EqLaw C MC := by
  intro ci p hf hl u A a b hA ha hb
  rw [S.leafSelf hf]
  exact (S.m eqName).laws.eq_law ci p (S.src_reserved hf (by decide)) hl u A a b hA ha hb

theorem reduce_ops : ReduceOps C MC := by
  intro c hc cv hf hpin
  have hE := S.read.reduce c _ hf hc
  obtain ⟨-, hlaw⟩ := (S.m c).laws.reduce_ops c hc cv hE hpin
  have helR : ((R c).find? (reduceElemName c)).isSome = true :=
    (S.scopeR hf).2.2.2.2 _ (by
      simp only [reduceOpNames, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> decide)
  refine ⟨S.storedC helR, fun x hx => ?_⟩
  rw [S.leaf c (isSome_of hf) _ helR] at hx
  rw [S.leafSelf hf]
  exact hlaw x hx

omit [SetTheory V] S in
theorem pinnedInfo_nat : pinnedInfo natName = natI := by simp (decide := true)

/-- **The context stores `Nat`'s three names together**: a constructor of the trio is at its
literal shape, whose type reads `Nat`; and `Nat` is at its pin, whose constructors are read alike
with it. -/
theorem natFacts : NatFacts C := by
  refine ⟨fun h => ?_⟩
  have hN : (C.find? natName).isSome = true := by
    rcases h with h | h | h
    · exact h
    · obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp h
      have hs := S.wf.shapes ci (Env.find?_mem hci)
      have hty := (S.scopeR hci).1
      unfold litShapeOk at hs
      rw [Env.find?_name hci] at hs
      simp (decide := true) only [↓reduceIte, natZeroOk, Bool.and_eq_true, beq_iff_eq] at hs
      have : Expr.constsAll (fun d => ((R natZeroName).find? d).isSome = true)
          ci.toConstantVal.type := hty
      rw [hs.2] at this
      exact S.storedC this
    · obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp h
      have hs := S.wf.shapes ci (Env.find?_mem hci)
      have hty := (S.scopeR hci).1
      unfold litShapeOk at hs
      rw [Env.find?_name hci] at hs
      simp (decide := true) only [↓reduceIte, natSuccOk, Bool.and_eq_true] at hs
      obtain ⟨-, hm⟩ := hs
      split at hm
      · next c1 c2 heq =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hm
        have : Expr.constsAll (fun d => ((R natSuccName).find? d).isSome = true)
            ci.toConstantVal.type := hty
        rw [heq] at this
        simp only [Expr.constsAll] at this
        rw [← hm.1]; exact S.storedC this.1
      · exact nomatch hm
  obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hN
  have hpin := (S.basis_pinned.copy hci (by decide) (by decide) (by decide)).1
  rw [pinnedInfo_nat] at hpin
  have hci' : C.find? natName = some (.indInfo (natA.toConstantVal.atLps ci.toConstantVal.levelParams)
      { all := [natName], ctors := [natZeroName, natSuccName], neverZero := true }) := by
    rw [hci, hpin]; rfl
  have hc := S.read.ctors natName natName _ _ hN (S.selfR hci) hci'
  exact ⟨hN, S.storedC (hc _ (by simp)), S.storedC (hc _ (by simp))⟩

end CtxSrc

end ConLeche.Model.Modular
