module

import ConLeche.Verify.Cached.PureRun
public import ConLeche.Model.Modular.Restrict
import ConLeche.Model.Modular.Proofs
import ConLeche.Modular.Generic
import ConLeche.Verify.Cached.DeclPushes

public section

/-!
# Con-leche's models as a modular semantics

The instance of `ConLeche.Modular.ModularSemantics` (`ConLeche/Modular/Generic.lean`) for
con-leche's set models (`conlecheSemantics`), so that the modular theorem is the generic one
(`Development.modular`) at con-leche's models.

* **Environments** are con-leche's environments, each with the names it **exposes**; a name is
  stored when `find?` finds it and it is exposed.  A module's own environment and context expose
  every name; the view a module reads of an earlier one is that module's own environment exposing
  what the reader reads alike.  Nothing is renamed.
* **A model** (`MMod`) is a valuation `M : Name → List Nat → V` under which every proof is the
  point (`ProofLeaves`) and the environment has a covered environment model (`EnvModel`, with
  the `Nat` facts) agreeing with it on the stored names; a name's **value** is `M`'s at it, and
  every proof's is the point at every level values.
* **Assembly** (`AssembledX`): the environment is a member's, exposing no more names, or every name
  of it is exposed and read from a member exposing what it reads (`CtxRead`, `Read.lean`).
* **Amalgamation** gives each name the value of the member it is read from, and `ctxModel` builds
  the model (`Restrict.lean`).
* **A proof by `C`** (`ProofInX`): a definition, theorem or axiom whose type `C` infers to be a
  proposition and reads alike (`ReadsX`); a model of `C` reads it as a truth value
  (`semPropTypeS_of_prop'`), so does the agreeing model, and `ProofLeaves` gives the point.
  **A proof by a theorem** (`ProofByX`): a definition, theorem or axiom of the statement of a
  theorem of another environment, both reading it alike over `C`; the theorem's model reads it as a
  truth value (`ProofLeaves.thm`), so does a model of `C` agreeing with it, and so the copy's
  model.
* **Acceptance** is the pure fold's run from the context (`PureRun`); **the step** is
  `pureRun_model` (`Model/Fold.lean`).

The step of an inductive block is the inductive tier's contract, so
the instance takes it (`hind : IndTier V`; `Model.indTier`).
-/

namespace ConLeche.Model.Modular

variable {lim : Nat}

open ConLeche ConLeche.Modular ConLeche.Model ConLeche.Verify ConLeche.Cached ConLeche.Sem
open ConLeche.Semantics SetTheory

universe w

/-- An environment with the names it exposes. -/
abbrev XEnv := Env × (Name → Prop)

/-- The names an environment of the instance stores: the ones it has and exposes. -/
@[expose] def StoresX (E : XEnv) (n : Name) : Prop := (E.1.find? n).isSome = true ∧ E.2 n

variable (V : Type w) [SetTheory V]

/-- **A model of an environment** (see the module docstring). -/
@[expose] def MMod (E : XEnv) : Type w :=
  { M : Name → List Nat → V // FoldInv V E.1 M }

variable {V}

/-- The member a name is read from, as an environment (the empty one for none). -/
@[expose] def srcEnv {ι : Type} (E : ι → XEnv) (src : Name → Option ι) (n : Name) : Env :=
  match src n with
  | some i => (E i).1
  | none => Env.empty

/-- **Assembly** (see the module docstring). -/
inductive AssembledX (C : XEnv) {ι : Type} (E : ι → XEnv) : Prop
  /-- `C` is a member's environment, exposing no more names -/
  | self (i : ι) (hC : C.1 = (E i).1) (hs : ∀ n, (C.1.find? n).isSome = true → C.2 n → (E i).2 n)
  /-- every name of `C` is exposed and read from a member exposing what it reads -/
  | reads (src : Name → Option ι) (R : Name → Env) (hall : ∀ n, C.2 n)
      (hsrc : ∀ n, (C.1.find? n).isSome = true → (src n).isSome = true)
      (hexp : ∀ n i, src n = some i → ∀ d, ((R n).find? d).isSome = true → (E i).2 d)
      (hread : CtxRead C.1 (srcEnv E src) R)

theorem srcEnv_of {ι : Type} {E : ι → XEnv} {src : Name → Option ι} {n : Name} {i : ι}
    (h : src n = some i) : srcEnv E src n = (E i).1 := by
  simp only [srcEnv, h]

theorem AssembledX.src {C : XEnv} {ι : Type} {E : ι → XEnv} (h : AssembledX C E) (n : Name)
    (hn : StoresX C n) : ∃ i, StoresX (E i) n := by
  cases h with
  | self i hC hs => exact ⟨i, by rw [← hC]; exact hn.1, hs n hn.1 hn.2⟩
  | reads src R hall hsrc hexp hread =>
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp (hsrc n hn.1)
    have hself := hread.self n hn.1
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hself
    obtain ⟨hE, -⟩ := hread.R_sub n n ci hci
    rw [srcEnv_of hi] at hE
    exact ⟨i, by rw [hE]; rfl, hexp n i hi n hself⟩

/-- The empty environment's model, covered. -/
theorem envModel_empty : ∃ m : EnvModel V Env.empty, LfpCover m [] ∧ NatFacts Env.empty :=
  ⟨EnvModel.base, lfpCover_empty EnvModel.base_lfpBlocks,
    ⟨fun h => by rcases h with h | h | h <;> exact nomatch h⟩⟩

/-- **Amalgamation** of a family that agrees on `C`. -/
theorem amalgamateX {C : XEnv} {ι : Type} {E : ι → XEnv} (h : AssembledX C E)
    (m : (i : ι) → MMod V (E i))
    (hc : ∀ n i i', StoresX C n → StoresX (E i) n → StoresX (E i') n → (m i).1 n = (m i').1 n) :
    ∃ mC : MMod V C, ∀ n i, StoresX C n → StoresX (E i) n → mC.1 n = (m i).1 n := by
  classical
  cases h with
  | self i hC hs =>
    refine ⟨⟨(m i).1, by rw [hC]; exact (m i).2⟩, fun n i' hn hs' => ?_⟩
    exact hc n i i' hn ⟨by rw [← hC]; exact hn.1, hs n hn.1 hn.2⟩ hs'
  | reads src R hall hsrc hexp hread =>
    -- each name's source model
    have hex : ∀ n, ∃ mp : EnvModel V (srcEnv E src n), LfpCover mp [] ∧
        NatFacts (srcEnv E src n) ∧
        ∀ i, src n = some i → ∀ d, ((E i).1.find? d).isSome = true → mp.M d = (m i).1 d := by
      intro n
      cases hs : src n with
      | none =>
        rw [show srcEnv E src n = Env.empty by simp only [srcEnv, hs]]
        obtain ⟨mp, hcov, hnat⟩ := envModel_empty (V := V)
        exact ⟨mp, hcov, hnat, fun _ h => nomatch h⟩
      | some i =>
        rw [show srcEnv E src n = (E i).1 by simp only [srcEnv, hs]]
        obtain ⟨mp, hcov, hnat, hag⟩ := (m i).2.2
        exact ⟨mp, hcov, hnat, fun i' hi' d hd => by
          obtain rfl := Option.some.inj hi'
          exact hag d hd⟩
    let mm := fun n => Classical.choose (hex n)
    have hmm := fun n => Classical.choose_spec (hex n)
    let MC : Name → List Nat → V := fun n =>
      match src n with
      | some i => (m i).1 n
      | none => fun _ => pt
    have hMC : ∀ n i, src n = some i → MC n = (m i).1 n := fun n i h => by
      simp only [MC, h]
    -- a stored name, stored in its own source and exposed there
    have hown : ∀ d, (C.1.find? d).isSome = true → ∃ i, src d = some i ∧ StoresX (E i) d := by
      intro d hd
      obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp (hsrc d hd)
      have hself := hread.self d hd
      obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hself
      obtain ⟨hE, -⟩ := hread.R_sub d d ci hci
      rw [srcEnv_of hi] at hE
      exact ⟨i, hi, by rw [hE]; rfl, hexp d i hi d hself⟩
    -- the part read alike reads the source's member's values
    have hRm : ∀ n i, src n = some i → (C.1.find? n).isSome = true →
        ∀ d, ((R n).find? d).isSome = true → MC d = (m i).1 d := by
      intro n i hi hn d hd
      obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hd
      obtain ⟨hEd, hCd⟩ := hread.R_sub n d ci hci
      rw [srcEnv_of hi] at hEd
      obtain ⟨i', hi', hs'⟩ := hown d hCd
      rw [hMC d i' hi']
      exact hc d i' i ⟨hCd, hall d⟩ hs' ⟨by rw [hEd]; rfl, hexp n i hi d hd⟩
    have hleaf : ∀ n, (C.1.find? n).isSome = true → ∀ d, ((R n).find? d).isSome = true →
        MC d = (mm n).M d := by
      intro n hn d hd
      obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp (hsrc n hn)
      obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hd
      obtain ⟨hEd, -⟩ := hread.R_sub n d ci hci
      rw [srcEnv_of hi] at hEd
      rw [(hmm n).2.2 i hi d (by rw [hEd]; rfl)]
      exact hRm n i hi hn d hd
    obtain ⟨mp, hcov, hnat, hac⟩ := ctxModel hread mm (fun n => (hmm n).1)
      (fun n => (hmm n).2.1) hleaf
    -- every proof, and every theorem's type, read off its source's
    have hPL : ProofLeaves C.1 MC := by
      have key : ∀ {n ci}, C.1.find? n = some ci → ∃ i ci', src n = some i ∧
          (E i).1.find? n = some ci' ∧ Refines ci ci' ∧
          (SemPropType MC ci.toConstantVal.levelParams ci.toConstantVal.type ↔
            SemPropType (m i).1 ci'.toConstantVal.levelParams ci'.toConstantVal.type) := by
        intro n ci hf
        have hn : (C.1.find? n).isSome = true := by rw [hf]; rfl
        obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp (hsrc n hn)
        obtain ⟨ci', hf', hr⟩ := hread.entry n ci hf
        rw [srcEnv_of hi] at hf'
        have hres : ci.toConstantVal.type.constsResolve (R n) = true :=
          (Expr.constsResolve_iff _).mpr (hread.scope n ci hf).1
        refine ⟨i, ci', hi, hf', hr, ?_⟩
        rw [← hr.alike.cv]
        exact semPropTypeS_congr (hRm n i hi hn) hres _
      refine ⟨fun n cv _ hf => ?_, fun n ci _ hf hk hs => ?_⟩
      · obtain ⟨i, ci', hi, hf', hr, hiff⟩ := key hf
        obtain rfl : ci' = .thmInfo cv := by
          rcases hr with h | ⟨h, -⟩
          · exact h.symm
          · exact nomatch h
        exact hiff.mpr ((m i).2.1.thm n cv trivial hf')
      · obtain ⟨i, ci', hi, hf', hr, hiff⟩ := key hf
        have hk' : ci'.isStmtKind = true := by
          rcases hr with rfl | ⟨-, h⟩
          · exact hk
          · exact h
        rw [hMC n i hi]
        exact (m i).2.1.prf n ci' trivial hf' hk' (hiff.mp hs)
    refine ⟨⟨MC, hPL, mp, hcov, hnat, hac⟩, fun n i hn hs => ?_⟩
    obtain ⟨i', hi', hs'⟩ := hown n hn.1
    show MC n = _
    rw [hMC n i' hi']
    exact hc n i' i hn hs' hs

/-! ## Acceptance and the step -/

/-- **Acceptance**: the pure fold's run from the context's environment, every name exposed. -/
@[expose] def AcceptsX (lim : Nat) (pins : List NatOpPinSet) (Γ : XEnv) (D : List Declaration)
    (Γ' : XEnv) : Prop :=
  Γ'.1 = streamEnv D Γ.1 ∧ (∀ n, Γ'.2 n) ∧ ∃ E, PureRun lim false pins D Γ.1 E

/-- A name stored, or pushed, is stored after a push. -/
theorem find?_pushDelta_isSome {E : Env} {L : List ConstantInfo} {Q : List ProjTable} {n : Name}
    (h : (E.find? n).isSome = true ∨ n ∈ L.map (·.name)) :
    ((E.pushDelta L Q).find? n).isSome = true := by
  unfold Env.find? Env.pushDelta at *
  simp only [List.find?_isSome, List.mem_append, List.mem_reverse, beq_iff_eq] at h ⊢
  rcases h with ⟨c, hc, he⟩ | h
  · exact ⟨c, .inr hc, he⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
    exact ⟨c, .inl hc, rfl⟩

theorem streamEnv_isSome_base : ∀ (D : List Declaration) {E : Env} {n : Name},
    (E.find? n).isSome = true → ((streamEnv D E).find? n).isSome = true
  | [], _, _, h => h
  | d :: D, E, n, h => by
    show ((streamEnv D (E.pushDelta (declConstants d) (declTables d))).find? n).isSome = true
    exact streamEnv_isSome_base D (find?_pushDelta_isSome (.inl h))

/-- **The step**: every model of the context extends to one of the own environment, with the
same values on the context. -/
theorem AcceptsX.step (hind : IndTier lim V) {pins : List NatOpPinSet} {Γ Γ' : XEnv}
    {D : List Declaration} (h : AcceptsX lim pins Γ D Γ') (m : MMod V Γ) :
    ∃ m' : MMod V Γ', ∀ n, StoresX Γ n → StoresX Γ' n ∧ m'.1 n = m.1 n := by
  obtain ⟨hΓ', hall, E, hrun⟩ := h
  have henv : E = Γ'.1 := by rw [hrun.env, hΓ']
  obtain ⟨M', hag, hM'⟩ := pureRun_model hind hrun m.2
  refine ⟨⟨M', henv ▸ hM'⟩, fun n hn => ⟨⟨?_, hall n⟩, (hag n hn.1).symm⟩⟩
  rw [hΓ']
  exact streamEnv_isSome_base D hn.1

/-! ## Proofs -/

/-- **`E` reads `ty` as `C` does**: every name of `ty` is stored by `C` and exposed by `E`, with
alike copies and one table. -/
@[expose] def ReadsX (C E : XEnv) (ty : Expr) : Prop :=
  ∀ c ∈ ty.readNames, StoresX C c ∧ E.2 c ∧ LookAlike (C.1.find? c) (E.1.find? c) ∧
    C.1.findTable? c = E.1.findTable? c

/-- **A proof by `C`** (see the module docstring): `E` stores `n` as a definition, theorem or axiom
whose type `C` infers to be a proposition and `E` reads as `C` does. -/
@[expose] def ProofInX (lim : Nat) (C E : XEnv) (n : Name) : Prop :=
  ∃ ci, E.1.find? n = some ci ∧ ci.isStmtKind = true ∧
    TypeIsProp (.verified lim) C.1 ci.toConstantVal.type ∧ ReadsX C E ci.toConstantVal.type

/-- **A proof by a theorem** (see the module docstring): `E` stores `n` as a definition, theorem or
axiom of the statement of `E'`'s theorem `n`, which both read as `C` does. -/
@[expose] def ProofByX (C E E' : XEnv) (n : Name) : Prop :=
  ∃ ci cv, E.1.find? n = some ci ∧ ci.isStmtKind = true ∧ E'.1.find? n = some (.thmInfo cv) ∧
    cv = ci.toConstantVal ∧ ReadsX C E ci.toConstantVal.type ∧
    ReadsX C E' ci.toConstantVal.type

theorem LookAlike.symm {f g : Option ConstantInfo} (h : LookAlike f g) : LookAlike g f := by
  obtain ⟨a, b, h1, h2, h3⟩ := h
  exact ⟨b, a, h2, h1, h3.symm⟩

/-- **A type read alike is a truth value alike** in a model of `C` and in a model of `E` that agree
on `C`. -/
theorem ReadsX.semProp_iff {C E : XEnv} {ty : Expr} (h : ReadsX C E ty) (mC : MMod V C)
    (m : MMod V E) (hag : ∀ c, StoresX C c → StoresX E c → mC.1 c = m.1 c) (ps : List Name) :
    SemPropType mC.1 ps ty ↔ SemPropType m.1 ps ty := by
  classical
  -- the names the type reads, as an environment
  let q : Name → Bool := fun x => decide (x ∈ ty.readNames)
  let R : Env := ⟨C.1.consts.filter fun c => q c.toConstantVal.name, []⟩
  have hR : ∀ {x}, (R.find? x).isSome = true → x ∈ ty.readNames := fun {x} hx => by
    rw [find?_filter_name (t := C.1.tables)] at hx
    by_cases hq : q x = true
    · simpa [q] using hq
    · rw [ite_eq_right hq] at hx; exact nomatch hx
  have hresR : ty.constsResolve R = true :=
    Expr.constsResolve_of_readNames fun c hc => by
      rw [find?_filter_name (t := C.1.tables), ite_eq_left (by simpa [q] using hc)]
      exact (h c hc).1.1
  refine semPropTypeS_congr (env := R) (fun x hx => ?_) hresR ps
  obtain ⟨hC, hE, hl, -⟩ := h x (hR hx)
  obtain ⟨a, b, -, h2, -⟩ := hl
  exact hag x hC ⟨by rw [h2]; rfl, hE⟩

/-- **A proof by `C` is the point** in every model agreeing on `C` with one of `C`. -/
theorem proofInX_val {C E : XEnv} {n : Name} (h : ProofInX lim C E n) (mC : MMod V C) (m : MMod V E)
    (hag : ∀ c, StoresX C c → StoresX E c → mC.1 c = m.1 c) : m.1 n = fun _ => pt := by
  obtain ⟨ci, hf, hk, hprop, hnames⟩ := h
  obtain ⟨-, mpC, -, -, hagC⟩ := mC.2
  obtain ⟨hPL, mpE, -, -, -⟩ := m.2
  refine hPL.prf n ci trivial hf hk ?_
  -- the type's scoping, off the environment's well-formedness
  have hwf := mpE.wf.consts ci (ConLeche.Env.find?_mem hf)
  have hresC : ci.toConstantVal.type.constsResolve C.1 = true :=
    Expr.constsResolve_of_readNames fun c hc => (hnames c hc).1.1
  have hsC := semPropTypeS_of_prop' mpC hwf.1 hwf.2.2.2.1 hresC hprop
    ci.toConstantVal.levelParams
  exact (hnames.semProp_iff mC m hag _).mp ((semPropTypeS_congr hagC hresC _).mp hsC)

/-- **A proof by a theorem is the point** in every model agreeing on `C` with one of `C` that
agrees on `C` with one of the theorem's environment. -/
theorem proofByX_val {C E E' : XEnv} {n : Name} (h : ProofByX C E E' n) (mC : MMod V C)
    (m : MMod V E) (m' : MMod V E') (hag : ∀ c, StoresX C c → StoresX E c → mC.1 c = m.1 c)
    (hag' : ∀ c, StoresX C c → StoresX E' c → mC.1 c = m'.1 c) : m.1 n = fun _ => pt := by
  obtain ⟨ci, cv, hf, hk, hf', rfl, hE, hE'⟩ := h
  -- the theorem's type is a truth value in its model, so in `C`'s, so in `E`'s
  have hs' := m'.2.1.thm n _ trivial hf'
  exact m.2.1.prf n ci trivial hf hk
    ((hE.semProp_iff mC m hag _).mp ((hE'.semProp_iff mC m' hag' _).mpr hs'))

variable (V) in
/-- **Con-leche's models as a modular semantics.** -/
@[expose, reducible] noncomputable def conlecheSemantics (lim : Nat) (pins : List NatOpPinSet)
    (hind : IndTier lim V) : ModularSemantics.{0, w} where
  Env := XEnv
  Name := Name
  Stores := StoresX
  Mod := MMod V
  Val := List Nat → V
  val m n := m.1 n
  proofVal := fun _ => pt
  Assembled C _ E := AssembledX C E
  assembled_src h n hn := h.src n hn
  amalgamate h m hc := by
    obtain ⟨mC, hmC⟩ := amalgamateX h m fun n i i' hn hs hs' => hc i i' n hn hs hs'
    exact ⟨mC, fun i n hn _ hs => hmC n i hn hs⟩
  ProofIn := ProofInX lim
  proof_val h mC m hag := proofInX_val h mC m fun c hc hs => hag c hc hc hs
  ProofBy := ProofByX
  proofBy_val h mC m m' hag hag' := proofByX_val h mC m m' (fun c hc hs => hag c hc hc hs)
    fun c hc hs => hag' c hc hc hs
  Decls := List Declaration
  Accepts := AcceptsX lim pins
  step h m := h.step hind m

end ConLeche.Model.Modular
