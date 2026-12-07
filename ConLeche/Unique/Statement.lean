module

public import ConLeche.Unique.PlainRun
import ConLeche.Unique.ResMem
import ConLeche.Unique.RunSide
import ConLeche.Unique.IotaRun
import ConLeche.Verify.Inductives.BlockAccept

public section

/-!
# The uniqueness of an accepted plain inductive block: the statement (tasks #643, #646)

An inductive declaration the checker accepts (`checkDecl … (.indDecl block nPd) = .ok env₂`)
is recognised as a block shape `p₀` (`readBlock`) and described by a well-formed declarative
spec `s` (`SpecWF`, `acceptDecl`).  This module states what the block's own clauses determine:
two models `M₁`, `M₂` of them next to a model `m` of the environment before the block
(`BlockModel`: every record of the block holds, `ModelOf`; the models agree with `m` there;
the constructors are the point off their level count) have isomorphic carriers.

* **The fibre** is a choice of the block's level values `lvals`, parameters `ps` fitting the
  block's parameter telescope (`ParamsFit`, read in `m`) and, for member `i`, indices `is`
  fitting its index telescope at `ps` (`IndicesFit`).  At level values where the block lives in
  `Prop` and its recursor eliminates only into `Prop`, a model need not be the least one, so
  the theorem asks the block to be in `Prop` there or its recursor to be large (`ElimFibre`).
* **The carriers** are read off the models: member `i`'s former applied to the parameters and
  the indices (`carrier`).
* **The relation** is the least one that respects the constructors (`BlockRel`): it relates a
  constructor applied to the same ordinary fields and related recursive fields in the two
  models (`Rel`, over the block's signature at the fibre, `blockSig`, each model's algebra
  `blockAlg`: carriers and constructor values read off the model).

`plain_block_unique`: on every such fibre `BlockRel` is the graph of a bijection between the
two carriers.  The restrictions are named hypotheses: the block is plain (`PlainBlock`), and its
recursors carry ι rules (`HasRules`).
-/

namespace ConLeche.Unique

open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.Model
open ConLeche.SetTheory.Tower (FitsS)
open ConLeche (Env Expr Name Level ConstantInfo BlockShape σ₀ ρ₀)

universe u

variable {V : Type u} [SetTheory V]

/-! ## The restrictions -/

/-- **The block is plain**: every class the recursor generator builds for it is one of the
block's own members, so no constructor field mentions a member nested inside another
inductive type. -/
@[expose] def PlainBlock (s : ConLeche.BlockSpec) : Prop := ∀ M ∈ s.g.cls, M.member.isSome = true

/-- **The block's recursors carry ι rules.**  A block with declared flags and no large
eliminator (`noRules`) stores recursors without rules.  A recursor without ι rules constrains
nothing, so its clauses do not determine the carriers: like the small-elimination fibres
(`ElimFibre`), this is a genuine exclusion, not a gap of the proof. -/
@[expose] def HasRules (s : ConLeche.BlockSpec) : Prop := s.p.noRules = false

/-! ## The fibre -/

/-- **The block's level assignment** at the block's level values `lvals`, the recursors' extra
elimination level (if any) at `0`. -/
@[expose] noncomputable def lvlAt (s : ConLeche.BlockSpec) (lvals : List Nat) : Name → Nat :=
  Level.assign (ConLeche.recLps s.p) (elimVals s.p 0 lvals)

/-- **The parameters fit the block's parameter telescope** (member 0's former's first `nP`
binders), read in the pre-block model `m` at `lvals`. -/
@[expose] def ParamsFit {env : Env} (m : EnvModel V env) (s : ConLeche.BlockSpec)
    (lvals : List Nat) (ps : List V) : Prop :=
  FitsS (evalTele m.M (lvlAt s lvals) σ₀ s.p.nP ρ₀ (blkMem s.p 0).cvT.type) ps

/-- **The indices fit member `i`'s index telescope** at the parameters `ps`: its former's
binders past the parameters, read in `m` at `lvals`. -/
@[expose] def IndicesFit {env : Env} (m : EnvModel V env) (s : ConLeche.BlockSpec)
    (lvals : List Nat) (ps : List V) (i : Nat) (is : List V) : Prop :=
  FitsS (evalTele m.M (lvlAt s lvals) σ₀ (blkMem s.p i).nIdx (pushList ps ρ₀)
    (piBody s.p.nP (blkMem s.p i).cvT.type)) is

/-- **The block is in `Prop` at `lvals`, or its recursor is large**: the fibres at which the
clauses determine the carriers.  (A `Prop` block whose recursor eliminates only into `Prop` has
models with any truth value above the least.) -/
@[expose] def ElimFibre (s : ConLeche.BlockSpec) (lvals : List Nat) : Prop :=
  s.p.large = true ∨ s.p.resSort.eval (lvlAt s lvals) = 0

/-! ## The carriers and the relation -/

/-- **Member `i`'s carrier in the model `M`**: its former at `lvals` applied to the parameters
and the indices. -/
@[expose] noncomputable def carrier (M : Name → List Nat → V) (s : ConLeche.BlockSpec)
    (lvals : List Nat) (ps : List V) (i : Nat) (is : List V) : V :=
  appList (M (blkMem s.p i).cvT.name (s.p.lps.map (lvlAt s lvals))) (ps ++ is)

/-- **The block's signature at the fibre** (`runTSig`): its classes (here its members), their
index telescopes, each constructor's ordinary fields, recursive fields and result indices,
read in the pre-block model `m` at `lvals` and the parameters `ps`. -/
@[expose] noncomputable def blockSig {env : Env} (m : EnvModel V env) (s : ConLeche.BlockSpec)
    (lvals : List Nat) (ps : List V) : TSig V :=
  runTSig m.M (lvlAt s lvals) s.g ps

/-- **A model's algebra over the block's signature**: the carriers (`rX`, the formers applied)
and the constructors (`cvOf`, each constructor at `lvals` applied to the parameters, then to the
fields) read off the model `M`. -/
@[expose] noncomputable def blockAlg {env : Env} (m : EnvModel V env) (s : ConLeche.BlockSpec)
    (M : Name → List Nat → V) (lvals : List Nat) (ps : List V) : Alg (blockSig m s lvals ps).sig :=
  runAlg (blockSig m s lvals ps) (rX M (lvlAt s lvals) s.g ps) (cvOf M (lvlAt s lvals) s.g ps)

/-- **The class of member `i`** in the generator's classes. -/
@[expose] noncomputable def classOf (s : ConLeche.BlockSpec) (i : Nat) : Nat :=
  s.g.cls.findIdx (·.member == some i)

/-- **The least constructor-respecting relation** between `M₁`'s and `M₂`'s carriers of member
`i` at the indices `is` (`Rel`): it relates a constructor applied to the same ordinary fields
and to recursive fields related at every position. -/
@[expose] def BlockRel {env : Env} (m : EnvModel V env) (s : ConLeche.BlockSpec)
    (lvals : List Nat) (ps : List V) (M₁ M₂ : Name → List Nat → V) (i : Nat) (is : List V) :
    V → V → Prop :=
  Rel (blockAlg m s M₁ lvals ps) (blockAlg m s M₂ lvals ps) (classOf s i) is

/-! ## The theorem -/

/-- Member `i`'s class is a class with member `i`. -/
theorem _root_.ConLeche.SpecWF.classOf_spec {env : Env} {s : ConLeche.BlockSpec}
    (W : ConLeche.SpecWF env s) {i : Nat} (hi : i < s.p.k) :
    classOf s i < s.g.cls.length ∧ (s.g.cls.getD (classOf s i) default).member = some i := by
  unfold classOf
  have hcov := W.memberCov i hi
  obtain ⟨M, hM⟩ : ∃ M, M ∈ s.g.cls.filter (·.member == some i) := by
    cases h : s.g.cls.filter (·.member == some i) with
    | nil => rw [h] at hcov; exact absurd hcov (by simp)
    | cons M _ => exact ⟨M, by simp⟩
  obtain ⟨hMc, hMp⟩ := List.mem_filter.mp hM
  have hlt : s.g.cls.findIdx (·.member == some i) < s.g.cls.length :=
    List.findIdx_lt_length_of_exists ⟨M, hMc, hMp⟩
  refine ⟨hlt, ?_⟩
  have := List.findIdx_getElem (w := hlt)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  simpa using this

/-- **A plain class's carrier is its member's former applied** to the parameters and the
indices. -/
theorem _root_.ConLeche.SpecWF.rX_carrier {env : Env} {s : ConLeche.BlockSpec}
    (W : ConLeche.SpecWF env s) (hplainB : PlainBlock s) (M : Name → List Nat → V)
    {lvals : List Nat} {ps : List V} (hps : ps.length = s.g.nP) {i : Nat} (hi : i < s.p.k)
    (is : List V) :
    rX M (lvlAt s lvals) s.g ps (classOf s i) is = carrier M s lvals ps i is := by
  obtain ⟨hc, hcm⟩ := W.classOf_spec hi
  obtain ⟨ms, -, hclv, hcds, -, -, i', hmi', -, -, hind⟩ := W.memberAt hplainB hc
  obtain rfl : i' = i := Option.some.inj (hmi'.symm.trans hcm)
  have hps' : ps.length = s.p.nP := hps.trans W.gnP
  unfold rX carrier
  rw [hclv, hcds, W.params_eval (Nat.le_of_eq hps'.symm),
    List.take_of_length_le (Nat.le_of_eq hps'), hind, memberNames_getD hi, List.map_map]
  rfl

/-- **The uniqueness of an accepted plain inductive block** (see the module docstring).  An
inductive declaration the checker accepts, over an environment with the fold's stored facts
and a model `m` of it, is read as a block `p₀` with a well-formed spec `s`, installed as
`env₂`; if the block is plain and its recursors carry rules, then for any two models of its
clauses next to `m`, on every fibre where the clauses determine the carriers, the least
constructor-respecting relation is a bijection between the two carriers. -/
theorem _root_.ConLeche.plain_block_unique {pins : List ConLeche.NatOpPinSet} {env env₂ : Env}
    {block : List ConstantInfo} {nPd : Nat}
    (h : ConLeche.checkDecl .verified (ConLeche.pureOps .verified) pins env
      (.indDecl block nPd) = .ok env₂)
    (hres : ∀ c ∈ block, ConLeche.reservedBasisNames.contains c.name = false)
    (hS : ConLeche.Verify.StoredFacts env)
    (m : EnvModel V env) (hoff : OffBase env m.M) (hcov : LfpCover m []) :
    ∃ (p₀ : BlockShape) (s : ConLeche.BlockSpec), ConLeche.readBlock nPd block = .ok p₀ ∧
      ConLeche.SpecWF env s ∧ s.Of p₀ ∧ (∃ Q, env₂ = s.installed env Q) ∧
      (PlainBlock s → HasRules s →
        ∀ M₁ M₂ : Name → List Nat → V, BlockModel s block m M₁ → BlockModel s block m M₂ →
        ∀ lvals : List Nat, lvals.length = s.p.lps.length → ElimFibre s lvals →
        ∀ ps : List V, ParamsFit m s lvals ps →
        ∀ i, i < s.p.k → ∀ is : List V, IndicesFit m s lvals ps i is →
          IsBij (BlockRel m s lvals ps M₁ M₂ i is)
            (carrier M₁ s lvals ps i is) (carrier M₂ s lvals ps i is)) := by
  obtain ⟨p₀, hdp, hreads, s, W, hO, Q, rfl⟩ := ConLeche.acceptDecl h hres hS
  refine ⟨p₀, s, hdp, W, hO, ⟨Q, rfl⟩, ?_⟩
  intro hplainB hnr M₁ M₂ B₁ B₂ lvals hlv hfib ps hpf i hi is his
  have hps : ps.length = s.g.nP := by
    have := hpf.length_eq; rw [W.gnP]; simpa using this
  obtain ⟨hc, hcm⟩ := W.classOf_spec hi
  obtain ⟨i', -, hmi, hnI, key⟩ := W.clsTy_eval hplainB hps hc
  obtain rfl : i = i' := Option.some.inj (hcm.symm.trans hmi)
  have hIT : FitsS ((runTSig m.M (lvlAt s lvals) s.g ps).IT (classOf s i)) is := by
    change FitsS (evalTele m.M (lvlAt s lvals) (setFs σ₀ 0 ps)
      (s.g.cls.getD (classOf s i) default).nIdx ρ₀ (clsTy s.g (classOf s i))) is
    rw [key, hnI]; exact his
  have hwP : s.p.large = false → s.p.resSort.eval (lvlAt s lvals) = 0 := fun hl => by
    rcases hfib with h | h
    · rw [hl] at h; exact nomatch h
    · exact h
  have H := W.plain_iso_run hO hdp Q hreads hplainB hnr m hoff hcov hlv hps hpf B₁ B₂ hwP
    (Nat.le_refl _) (classOf s i) hc is hIT
  change IsBij (BlockRel m s lvals ps M₁ M₂ i is)
    (rX M₁ (lvlAt s lvals) s.g ps (classOf s i) is) (rX M₂ (lvlAt s lvals) s.g ps (classOf s i) is)
    at H
  rw [W.rX_carrier hplainB M₁ hps hi, W.rX_carrier hplainB M₂ hps hi] at H
  exact H

end ConLeche.Unique
