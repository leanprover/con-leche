module

public import ConLeche.Model.Modular.Read

public section

/-!
# A context and its sources: what they read alike

The first part of `ctxModel` (`Model/Modular/Restrict.lean`).  `CtxSrc` bundles a context read
from its sources (`CtxRead`) with the sources' models and the context's values `MC`, which are the
sources' values on every name read alike.  This file proves what the two sides agree on: a name
read alike is stored on both sides, and an inductive kind is stored identically; its table and
projections are the same; the literal guards agree where their names are read alike; and so
(`CtxSrc.eval_eq`) a term all of whose names are read alike (`constsResolve` at `R n`) has one
value at the context's values and at its source's (`eval` reads the environment nowhere, only the
model at constant names: `eval_congr_M`).
-/

namespace ConLeche.Model.Modular

open ConLeche ConLeche.Modular ConLeche.Model ConLeche.Verify ConLeche.Sem

universe w

/-! ## Alike copies and the literal guards -/

theorem Alike.natIndOk {a b : ConstantInfo} (h : Alike a b) :
    natIndOk (some a) = natIndOk (some b) := by
  rcases h with rfl | ⟨-, h1, h2⟩
  · rfl
  · cases a <;> cases b <;> simp_all [ConstantInfo.isStmtKind, ConLeche.natIndOk]

theorem Alike.natZeroOk {a b : ConstantInfo} (h : Alike a b) :
    natZeroOk (some a) = natZeroOk (some b) := by
  rcases h with rfl | ⟨-, h1, h2⟩
  · rfl
  · cases a <;> cases b <;> simp_all [ConstantInfo.isStmtKind, ConLeche.natZeroOk]

theorem Alike.natSuccOk {a b : ConstantInfo} (h : Alike a b) :
    natSuccOk (some a) = natSuccOk (some b) := by
  rcases h with rfl | ⟨-, h1, h2⟩
  · rfl
  · cases a <;> cases b <;> simp_all [ConstantInfo.isStmtKind, ConLeche.natSuccOk]

/-- **Two lookups with alike copies**, the shape every guard reads. -/
@[expose] def LookAlike (f g : Option ConstantInfo) : Prop :=
  ∃ a b, f = some a ∧ g = some b ∧ Alike a b

theorem LookAlike.cv {f g : Option ConstantInfo} (h : LookAlike f g) :
    f.map (·.toConstantVal) = g.map (·.toConstantVal) := by
  obtain ⟨a, b, rfl, rfl, h⟩ := h
  simp [h.cv]

theorem natLitSupported_alike {C E : Env}
    (hN : LookAlike (C.find? natName) (E.find? natName))
    (hZ : LookAlike (C.find? natZeroName) (E.find? natZeroName))
    (hS : LookAlike (C.find? natSuccName) (E.find? natSuccName)) :
    natLitSupported C = natLitSupported E := by
  obtain ⟨a1, b1, e1, f1, h1⟩ := hN
  obtain ⟨a2, b2, e2, f2, h2⟩ := hZ
  obtain ⟨a3, b3, e3, f3, h3⟩ := hS
  unfold natLitSupported
  rw [e1, e2, e3, f1, f2, f3, h1.natIndOk, h2.natZeroOk, h3.natSuccOk]

theorem isSome_of {C : Env} {n : Name} {ci : ConstantInfo} (hf : C.find? n = some ci) :
    (C.find? n).isSome = true := by rw [hf]; rfl

/-! ## The bundle -/

/-- **A context, read from its sources' models** (see the module docstring). -/
structure CtxSrc (V : Type w) [SetTheory V] (C : Env) (E R : Name → Env)
    (MC : Name → List Nat → V) where
  read : CtxRead C E R
  /-- each source's model -/
  m : (n : Name) → EnvModelS V (E n)
  cover : ∀ n, LfpCover (m n) []
  nat : ∀ n, NatFacts (E n)
  /-- the context's value at a name read alike is its source's -/
  leaf : ∀ n, (C.find? n).isSome = true → ∀ d, ((R n).find? d).isSome = true →
    MC d = (m n).M d

namespace CtxSrc

variable {V : Type w} [SetTheory V] {C : Env} {E R : Name → Env}
  {MC : Name → List Nat → V} (S : CtxSrc V C E R MC)
include S

/-! ## Lookups -/

theorem storedC {n d : Name} (h : ((R n).find? d).isSome = true) :
    (C.find? d).isSome = true := by
  obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp h
  exact (S.read.R_sub n d ci hci).2

theorem storedE {n d : Name} (h : ((R n).find? d).isSome = true) :
    ((E n).find? d).isSome = true := by
  obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp h
  rw [(S.read.R_sub n d ci hci).1]; rfl

/-- A stored name is read alike from its own source. -/
theorem selfR {n : Name} {ci : ConstantInfo} (hf : C.find? n = some ci) :
    ((R n).find? n).isSome = true := S.read.self n (isSome_of hf)

/-- A name read alike has alike copies. -/
theorem look {n d : Name} (hn : (C.find? n).isSome = true) (hd : ((R n).find? d).isSome = true) :
    LookAlike (C.find? d) ((E n).find? d) := by
  obtain ⟨a, b, h1, h2, h3⟩ := S.read.alike n d hn hd
  exact ⟨a, b, h1, h2, h3⟩

/-- **An inductive kind read alike is the source's**, from the context's side. -/
theorem findE {n d : Name} (hn : (C.find? n).isSome = true) (hd : ((R n).find? d).isSome = true)
    {ci : ConstantInfo} (hf : C.find? d = some ci) (hk : ci.isIndKind = true) :
    (E n).find? d = some ci := by
  obtain ⟨a, b, h1, h2, h3⟩ := S.read.alike n d hn hd
  rw [hf] at h1
  obtain rfl := Option.some.inj h1
  rw [h2, h3.eq_of_indKind (.inl hk)]

/-- ... and from the source's side. -/
theorem findC {n d : Name} (hn : (C.find? n).isSome = true) (hd : ((R n).find? d).isSome = true)
    {ci : ConstantInfo} (hf : (E n).find? d = some ci) (hk : ci.isIndKind = true) :
    C.find? d = some ci := by
  obtain ⟨a, b, h1, h2, h3⟩ := S.read.alike n d hn hd
  rw [hf] at h2
  obtain rfl := Option.some.inj h2
  rw [h1, h3.eq_of_indKind (.inr hk)]

/-- The context's copy of a stored name and its source's. -/
theorem src {n : Name} {ci : ConstantInfo} (hf : C.find? n = some ci) :
    ∃ ci', (E n).find? n = some ci' ∧ Refines ci ci' := S.read.entry n ci hf

/-- **A stored constant of a kind never presented as a statement is its source's.** -/
theorem src_eq {n : Name} {ci : ConstantInfo} (hf : C.find? n = some ci)
    (hk : ∀ cv, ci ≠ .axiomInfo cv) : (E n).find? n = some ci := by
  obtain ⟨ci', hf', h | ⟨h, -⟩⟩ := S.src hf
  · rw [hf', h]
  · exact absurd h (hk _)

theorem src_ind {n : Name} {ci : ConstantInfo} (hf : C.find? n = some ci)
    (hk : ci.isIndKind = true) : (E n).find? n = some ci :=
  S.src_eq hf fun cv h => by subst h; simp [ConstantInfo.isIndKind] at hk

/-- A table of a name read alike is its source's. -/
theorem table_eq {n d : Name} (hn : (C.find? n).isSome = true)
    (hd : ((R n).find? d).isSome = true) : C.findTable? d = (E n).findTable? d :=
  S.read.table n d hn hd

theorem findProj_eq {n d : Name} (hn : (C.find? n).isSome = true)
    (hd : ((R n).find? d).isSome = true) (i : Nat) :
    C.findProj? d i = (E n).findProj? d i := by
  unfold Env.findProj?
  rw [S.table_eq hn hd]

/-! ## The agreement of values -/

/-- **The source's model agrees with the context's values on the part read alike.** -/
theorem agree {n : Name} (hn : (C.find? n).isSome = true) : AgreeOn (R n) (S.m n).M MC :=
  fun d hd => (S.leaf n hn d hd).symm

/-- A stored constant's value is its source's. -/
theorem leafSelf {n : Name} {ci : ConstantInfo} (hf : C.find? n = some ci) :
    MC n = (S.m n).M n := S.leaf n (isSome_of hf) n (S.selfR hf)

/-- **A term read alike has one value** at the context's values and at its source's. -/
theorem eval_eq {n : Name} (hn : (C.find? n).isSome = true) {e : Expr}
    (h : e.constsResolve (R n) = true) (φ : Name → Nat) (σ : Nat → V) (ρ : Nat → V) :
    eval MC φ σ ρ e = eval (S.m n).M φ σ ρ e :=
  (eval_congr_M (S.agree hn) ρ h).symm

/-- ... and one grading. -/
theorem WD_eq {n : Name} (hn : (C.find? n).isSome = true) {e : Expr}
    (h : e.constsResolve (R n) = true) (φ : Name → Nat) (σ : Nat → V) (ρ : Nat → V) :
    WellDenoted MC φ σ ρ e ↔ WellDenoted (S.m n).M φ σ ρ e :=
  (WD_congr_M (S.agree hn) ρ h).symm

end CtxSrc

end ConLeche.Model.Modular
