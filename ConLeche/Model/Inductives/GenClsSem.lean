module

public import ConLeche.Model.Inductives.CtorCrestS
public import ConLeche.Model.Inductives.TargetClassesS

public section

/-!
# A class's constructors read, and the decoding at the rule frame (task NOTERM, wave B, L5 Gen bulk)

The value-level home of the old `GenClsRd`, `genCls_open`, `GenClsDec`/`GenClsDecInv`
(`genCls_dec`/`genCls_decInv`): at a class `c` of the recursor's classes (`TgtClsS`, its datum a
recorded clause of the constructors' model), the generator's DECLARED constructor type
(`ClassCtor.tyD`: the stored constructor type at the class's levels, instantiated at the class's
parameter expressions `ds`) is read at the real model:

* `piBody_instLevels`, `stripPis_instLevels` — level instantiation keeps a telescope's shape;
* `declared_reads` — the declared type, read at a valuation where `ds` read as the class's
  parameter values, has the clause's fields at the carrier's holes and its body is the member's
  former at the parameters and the result indices (`ctor_reads_carrier` through
  `evalTele_instPisWith`), given the level reading `hlev`; `declared_lev_member` /
  `declared_lev_out` discharge `hlev` at a member class (the stored type itself, at the
  recursor's levels) and at an outside class (instantiated at the major's levels);
* `TgtClsS.dec_of_declared` — **the decoding**: fields fitting the declared telescope hole-fit
  constructor `j` at the tuple of the declared result indices, a tuple of the class's index set,
  and the constructor application at the class's parameters is the injection, in the carrier;
* `TgtClsS.decInv_of_declared` — **its inverse**: a hole fit at an index of the class fits the
  declared telescope, the index being the declared result indices' tuple;
* `TgtClsS.body_of_declared` — the declared body at fitting fields is the carrier's fibre at
  that tuple.

The declared result indices `E fs` are related to the clause's `resIdx` by the premise `hE`:
`LfpCtorReadsS` reads the crest's body only as a VALUE (`appList hole (resIdx …)`), not its
arguments, so which index values the clause records is the block install's fact
(`GenResIdxS` below states it on the stored type).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS TeleEq projS mkTower ptAt ptAt_pos ptAt_zero projS_pt
  projS_mkTower)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal instPisWith BVarIdx ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]

/-! ## 1. Level instantiation keeps a telescope's shape -/

omit [SetTheory V] in
theorem piBody_instLevels (ps : List Name) (us : List Level) :
    ∀ (n : Nat) (e : Expr),
      piBody n (e.instantiateLevelParams ps us) = (piBody n e).instantiateLevelParams ps us
  | 0, _ => rfl
  | n + 1, .forallE t B => by
    simp only [Expr.instantiateLevelParams, piBody]; exact piBody_instLevels ps us n B
  | n + 1, .bvar _ | n + 1, .fvar _ _ | n + 1, .sort _ | n + 1, .const _ _
  | n + 1, .app _ _ | n + 1, .lam _ _ | n + 1, .letE _ _ _ | n + 1, .lit _
  | n + 1, .proj _ _ _ => rfl

omit [SetTheory V] in
theorem stripPis_instLevels (ps : List Name) (us : List Level) :
    ∀ (n : Nat) {e : Expr}, (e.stripPis n).isSome = true →
      ((e.instantiateLevelParams ps us).stripPis n).isSome = true
  | 0, _, _ => rfl
  | n + 1, .forallE _ B, h => by
    simp only [Expr.stripPis, Option.isSome_map, Expr.instantiateLevelParams] at h ⊢
    exact stripPis_instLevels ps us n h
  | n + 1, .bvar _, h | n + 1, .fvar _ _, h | n + 1, .sort _, h | n + 1, .const _ _, h
  | n + 1, .app _ _, h | n + 1, .lam _ _, h | n + 1, .letE _ _ _, h | n + 1, .lit _, h
  | n + 1, .proj _ _ _, h => by simp [Expr.stripPis] at h

omit [SetTheory V] in
theorem allLevelParamsDefined_piBody {ps : List Name} :
    ∀ (n : Nat) {e : Expr}, e.allLevelParamsDefined ps = true →
      (piBody n e).allLevelParamsDefined ps = true
  | 0, _, h => h
  | n + 1, .forallE _ B, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    exact allLevelParamsDefined_piBody n h.2
  | n + 1, .bvar _, h | n + 1, .fvar _ _, h | n + 1, .sort _, h | n + 1, .const _ _, h
  | n + 1, .app _ _, h | n + 1, .lam _ _, h | n + 1, .letE _ _ _, h | n + 1, .lit _, h
  | n + 1, .proj _ _ _, h => h

/-! ## 2. The declared constructor type, read -/

/-- **The level reading of a declared constructor type** `T0` against its stored type `cv.type`:
past the parameters, `T0` at `ψ` reads as the stored type at the clause's levels `ψ'`. -/
@[expose] def DeclaredLev (M : Name → List Nat → V) (ψ ψ' : Name → Nat) (nP : Nat)
    (T0 S : Expr) : Prop :=
  (∀ (σ : Nat → V) (n : Nat) (ρ : BVarIdx → V),
    evalTele M ψ σ n ρ (piBody nP T0) = evalTele M ψ' σ n ρ (piBody nP S)) ∧
  ∀ (σ : Nat → V) (n : Nat) (ρ : BVarIdx → V),
    eval M ψ σ ρ (piBody n (piBody nP T0)) = eval M ψ' σ ρ (piBody n (piBody nP S))

/-- At a member class the declared type is the stored one, at the recursor's levels. -/
theorem declared_lev_member (M : Name → List Nat → V) (ψ : Name → Nat) (nP : Nat) (S : Expr) :
    DeclaredLev M ψ ψ nP S S :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- At an outside class the declared type is the stored one at the major's levels `lvls`. -/
theorem declared_lev_out (M : Name → List Nat → V) (ψ : Name → Nat) (nP : Nat) {cv : ConstantVal}
    {lvls : List Level} (hlen : lvls.length = cv.levelParams.length)
    (hdef : cv.type.allLevelParamsDefined cv.levelParams = true) :
    DeclaredLev M ψ (Level.assign cv.levelParams (lvls.map (Level.eval ψ))) nP
      (cv.type.instantiateLevelParams cv.levelParams lvls) cv.type := by
  have h1 := allLevelParamsDefined_piBody (ps := cv.levelParams) nP hdef
  refine ⟨fun σ n ρ => ?_, fun σ n ρ => ?_⟩
  · rw [piBody_instLevels]; exact evalTele_instLevels_assign hlen n ρ h1
  · rw [piBody_instLevels, piBody_instLevels]
    exact eval_instLevels_assign hlen (allLevelParamsDefined_piBody n h1) ρ

/-- **The declared constructor type, read** (the old `genCls_open`): constructor `j` of member
`c` of a recorded clause `D`, its declared type `tyD = instPisWith ds T0` read at `σ` where the
parameter expressions `ds` read as the clause's parameters `ps` at the clause's levels `ψ'`:
its field telescope is the clause's fields at the carrier's holes, its body at fitting fields
the member's former at `ps` and the result indices. -/
theorem declared_reads {env : Env} (m : EnvModelS V env) {D : LfpDatumS V}
    (hD : D ∈ m.lfpBlocks) {c j : Nat} (hc : c < D.k) (hj : j < D.nctors c)
    {cv : ConstantVal} {iT : Name}
    (hf : env.find? (D.ctorName c j) = some (.ctorInfo cv D.nP (D.nF c j) iT))
    (hs : (cv.type.stripPis (D.nP + D.nF c j)).isSome = true)
    {ψ ψ' : Name → Nat} {T0 : Expr} (hlev : DeclaredLev m.M ψ ψ' D.nP T0 cv.type)
    (hs0 : (T0.stripPis (D.nP + D.nF c j)).isSome = true)
    {ds : List Expr} (hdc : ∀ a ∈ ds, a.looseBVarsBounded 0 = true) (hdl : ds.length = D.nP)
    {tyD : Expr} (hD0 : instPisWith ds T0 = some tyD) {σ : Nat → V} {ps : List V}
    (hds : ds.map (eval m.M ψ σ ρ₀) = ps) (hp : FitsS (D.params ψ') ps) :
    TeleEq (evalTele m.M ψ σ (D.nF c j) ρ₀ tyD)
        (D.fields ψ' c j ps (D.holes ψ' ps (D.carrier ψ' ps))) ∧
      ∀ fs : List V, FitsS (D.fields ψ' c j ps (D.holes ψ' ps (D.carrier ψ' ps))) fs →
        eval m.M ψ σ (pushList fs ρ₀) (piBody (D.nF c j) tyD) =
          appList (m.M (D.member c) (D.lps.map ψ'))
            (ps ++ D.resIdx ψ' c j ps (D.holes ψ' ps (D.carrier ψ' ps)) fs) := by
  obtain ⟨hT, hB⟩ := ctor_reads_carrier m hD hc hj hf hs hp σ
  have hs0' : (T0.stripPis (ds.length + D.nF c j)).isSome = true := by rw [hdl]; exact hs0
  obtain ⟨-, hTE, hBE⟩ := evalTele_instPisWith (M := m.M) (φ := ψ) (σ := σ) ds (D.nF c j) ρ₀
    hdc hs0' hD0
  rw [hds, hdl] at hTE hBE
  refine ⟨?_, fun fs hfs => ?_⟩
  · rw [hTE, hlev.1]; exact hT
  · rw [hBE fs hfs.length_eq, hlev.2, hB fs hfs]

/-! ## 3. The decoding at a class -/

namespace TgtClsS

variable {C : TgtClsS V} {M : Name → List Nat → V} {K : Nat}

/-- A fitting index spine is recovered from its tuple's projections. -/
theorem eq_of_projS_tupOf {c : Nat} {xs : List V} (h : C.Ok M K) (hc : c < K) (hl : C.Live xs c)
    {is is' : List V} (his : FitsS (C.ids xs c) is) (his' : FitsS (C.ids xs c) is')
    (hp : ∀ l, l < C.nIdx c → is'.getD l empty = projS l (C.tupOf c is)) : is' = is := by
  have hl1 : is.length = C.nIdx c := his.length_eq
  have hl2 : is'.length = C.nIdx c := his'.length_eq
  apply List.ext_getElem (by omega)
  intro l h1 h2
  have := hp l (by omega)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at this
  rw [this]
  by_cases hu : C.u c = 0
  · have h0 : TeleIn 0 (C.ids xs c) := by
      have := (h.cl c hc).idxOk _ _ hl.2 _ (h.lt_N hc); rw [← hu]; exact this
    rw [tupOf, hu, ptAt_zero, projS_pt]
    exact (eq_pt_of_fitsS_teleIn_zero h0 his _ (List.getElem_mem _)).symm
  · rw [tupOf, ptAt_pos hu, projS_mkTower]

/-- **The decoding at the rule frame** (`GenClsDec`): fields fitting the declared telescope `T`
of constructor `j` hole-fit it at the tuple of the declared result indices `E fs` — a tuple of
the class's index set, its spine fitting the class's index telescope — and the constructor
application at the class's parameters is the injection, in the carrier there. -/
theorem dec_of_declared (h : C.Ok M K) {c : Nat} (hc : c < K) {xs : List V} (hl : C.Live xs c)
    {j : Nat} (hj : j < C.nCt c) {T : TeleS V ((C.D c).nF (C.m c) j)}
    (hT : TeleEq T ((C.D c).fields (C.ψ c) (C.m c) j (C.ps c xs)
      ((C.D c).holes (C.ψ c) (C.ps c xs) ((C.D c).carrier (C.ψ c) (C.ps c xs)))))
    {E : List V → List V}
    (hE : ∀ fs, FitsS ((C.D c).fields (C.ψ c) (C.m c) j (C.ps c xs)
        ((C.D c).holes (C.ψ c) (C.ps c xs) ((C.D c).carrier (C.ψ c) (C.ps c xs)))) fs →
      E fs = (C.D c).resIdx (C.ψ c) (C.m c) j (C.ps c xs)
        ((C.D c).holes (C.ψ c) (C.ps c xs) ((C.D c).carrier (C.ψ c) (C.ps c xs))) fs)
    {fs : List V} (hfs : FitsS T fs) :
    C.fit xs c (C.tupOf c (E fs)) j fs ∧ C.tupOf c (E fs) ∈ˢ C.Is xs c ∧
      FitsS (C.ids xs c) (E fs) ∧
      appList (M ((C.D c).ctorName (C.m c) j) ((C.D c).lps.map (C.ψ c))) (C.ps c xs ++ fs)
        = C.injX c j fs ∧
      C.injX c j fs ∈ˢ app (C.Cr xs c) (C.tupOf c (E fs)) := by
  have hfs' := hT.fitsS_iff.mp hfs
  obtain ⟨hfit, hmem⟩ := fit_of_fields h hc hl hj hfs'
  rw [← hE fs hfs'] at hfit hmem
  have hri := (h.cl c hc).resIdxFit _ _ hl.2 _ (h.lt_N hc) j hj fs hfs'
  rw [← hE fs hfs'] at hri
  exact ⟨hfit, hmem, hri, ctor_eq h hc hmem hfit, inj_mem h hc hmem hfit⟩

/-- **The decoding's inverse** (`GenClsDecInv`): a hole fit of constructor `j` at an index of
the class fits the declared telescope, the index being the declared result indices' tuple. -/
theorem decInv_of_declared (h : C.Ok M K) {c : Nat} (hc : c < K) {xs : List V}
    {j : Nat} {T : TeleS V ((C.D c).nF (C.m c) j)}
    (hT : TeleEq T ((C.D c).fields (C.ψ c) (C.m c) j (C.ps c xs)
      ((C.D c).holes (C.ψ c) (C.ps c xs) ((C.D c).carrier (C.ψ c) (C.ps c xs)))))
    {E : List V → List V}
    (hE : ∀ fs, FitsS ((C.D c).fields (C.ψ c) (C.m c) j (C.ps c xs)
        ((C.D c).holes (C.ψ c) (C.ps c xs) ((C.D c).carrier (C.ψ c) (C.ps c xs)))) fs →
      E fs = (C.D c).resIdx (C.ψ c) (C.m c) j (C.ps c xs)
        ((C.D c).holes (C.ψ c) (C.ps c xs) ((C.D c).carrier (C.ψ c) (C.ps c xs))) fs)
    {i : V} {fs : List V} (hi : i ∈ˢ C.Is xs c) (hf : C.fit xs c i j fs) :
    FitsS T fs ∧ i = C.tupOf c (E fs) := by
  obtain ⟨hj, hfs, -, hproj⟩ := hf
  refine ⟨hT.fitsS_iff.mpr hfs, ?_⟩
  obtain ⟨hl, is, his, rfl⟩ := Is_cases hi
  have hri := (h.cl c hc).resIdxFit _ _ hl.2 _ (h.lt_N hc) j hj fs hfs
  rw [hE fs hfs, eq_of_projS_tupOf h hc hl his hri hproj]

/-- **The declared body at fitting fields is the carrier's fibre** at the declared result
indices' tuple (the clause's `leaf`). -/
theorem body_of_declared (h : C.Ok M K) {c : Nat} (hc : c < K) {xs : List V} (hl : C.Live xs c)
    {j : Nat} (hj : j < C.nCt c) {E : List V → List V}
    (hE : ∀ fs, FitsS ((C.D c).fields (C.ψ c) (C.m c) j (C.ps c xs)
        ((C.D c).holes (C.ψ c) (C.ps c xs) ((C.D c).carrier (C.ψ c) (C.ps c xs)))) fs →
      E fs = (C.D c).resIdx (C.ψ c) (C.m c) j (C.ps c xs)
        ((C.D c).holes (C.ψ c) (C.ps c xs) ((C.D c).carrier (C.ψ c) (C.ps c xs))) fs)
    {fs : List V}
    (hfs : FitsS ((C.D c).fields (C.ψ c) (C.m c) j (C.ps c xs)
        ((C.D c).holes (C.ψ c) (C.ps c xs) ((C.D c).carrier (C.ψ c) (C.ps c xs)))) fs) :
    appList (M ((C.D c).member (C.m c)) ((C.D c).lps.map (C.ψ c)))
        (C.ps c xs ++ (C.D c).resIdx (C.ψ c) (C.m c) j (C.ps c xs)
          ((C.D c).holes (C.ψ c) (C.ps c xs) ((C.D c).carrier (C.ψ c) (C.ps c xs))) fs)
      = app (C.Cr xs c) (C.tupOf c (E fs)) := by
  have hri := (h.cl c hc).resIdxFit _ _ hl.2 _ (h.lt_N hc) j hj fs hfs
  rw [hE fs hfs]
  exact former_eq h hc hl hri

end TgtClsS

/-! ## 4. The declared result indices: the block install's fact -/

/-- **The recorded result indices are the stored constructor type's** (the premise of the
decoding at the class's indices): at fitting parameters and fields at the carrier's holes, the
clause's `resIdx` is the stored constructor type's conclusion's index arguments (past its `nP`
parameter arguments), read at the real model.  `LfpCtorReadsS` reads the crest's body only as a
value; this pins its arguments. -/
@[expose] def GenResIdxS {env : Env} (m : EnvModelS V env) (D : LfpDatumS V) : Prop :=
  ∀ c, c < D.k → ∀ j, j < D.nctors c → ∀ (cv : ConstantVal) (iT : Name),
    env.find? (D.ctorName c j) = some (.ctorInfo cv D.nP (D.nF c j) iT) →
    ∀ (ψ : Name → Nat) (ps fs : List V), FitsS (D.params ψ) ps →
      FitsS (D.fields ψ c j ps (D.holes ψ ps (D.carrier ψ ps))) fs →
      ((piBody (D.nF c j) (piBody D.nP cv.type)).getAppArgs.drop D.nP).map
          (eval m.M ψ σ₀ (pushList fs (pushList ps ρ₀))) =
        D.resIdx ψ c j ps (D.holes ψ ps (D.carrier ψ ps)) fs

end ConLeche.Model
