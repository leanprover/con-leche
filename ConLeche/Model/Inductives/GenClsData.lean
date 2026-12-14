module

public import ConLeche.Model.Inductives.GenClsSem
public import ConLeche.Model.Inductives.GenRecAssembly

public section

/-!
# The class induction at a plain block, and the class reading at the run's classes
(task NOTERM, wave B, L5 Gen bulk)

* `TgtCls.classInd_one` — `classInd_single` for classes that are ONE clause at ONE frame on the
  family's recursors (`c < K`) only: the run's classes `genCls` at a block without outside
  class are the block's datum at the recursor's levels and the prefix's parameters there, and
  junk past `K`;
* `GenCallCrest` — the landing of the generated calls at a hole frame, the one row the class
  induction asks of the generated rules: every `ih` of a decoding whose fields hole-fit at a
  tuple `Y` calls a live class, its index arguments fit the callee's index telescope, and its
  applied field is a field applied along the `ih` telescope, lying in the callee's hole at `Y`
  (the crest's field domain at `Y`: `∀ a⃗, hole_t e⃗`);
* `genClsS_classInd` — **the class induction at the generated calls**, for a block whose
  recursors' classes are all members (`hind` of `GenFam.good_of`), from `GenCallCrest`;
* `genClsS_member` / `genClsS_out` — the run's classes, member and outside, as the class data the
  decoding reads (`TgtCls.dec_of_declared` with `declared_reads`): `genCls_declared_member`,
  `genCls_declared_out`.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory (GraphRecKit tagged unionSet mem_unionSet tagged_mem_unionSet tagged_inj
  InTupleSpace TupleLe lfpTuple_mem)
open ConLeche.SetTheory.Tower (TeleS FitsS TeleEq mkTower ptAt ptAt_mkTower_mem)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal TargetMajor ClassGen ClassRead
  instPisWith ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]

/-! ## 3. The run's classes -/

section Run

variable {M : Name → List Nat → V} {ψ : Name → Nat} {g : ClassGen} {rd : ClassRead}
  {DB : LfpDatum V} {Dc : Nat → LfpDatum V} {mc : Nat → Nat} {cvc : Nat → ConstantVal}
  {c : Nat}

/-- A member class of the run is the block's datum at the recursor's levels and the prefix's
parameters. -/
theorem genClsS_member (hm : (g.cls.getD (genClsOf rd c) default).member.isSome = true) :
    (genCls M ψ g rd DB Dc mc cvc).D c = DB ∧ (genCls M ψ g rd DB Dc mc cvc).ψ c = ψ ∧
      (genCls M ψ g rd DB Dc mc cvc).m c
        = ((g.cls.getD (genClsOf rd c) default).member).getD 0 ∧
      (genCls M ψ g rd DB Dc mc cvc).ps c = fun xs => xs.take g.nP := by
  obtain ⟨h1, h2, h3, h4⟩ := tgtClsOf_mem (M := M) (ψ := ψ) (DB := DB) (nP := g.nP)
    (memTgt := fun c => ((g.cls.getD (genClsOf rd c) default).member).getD 0)
    (Mj := fun c => g.cls.getD (genClsOf rd c) default) (Dc := Dc) (mc := mc) (cvc := cvc)
    (G := fun _ _ => True) (c := c) hm
  exact ⟨h1, h2, h3, funext h4⟩

/-- An outside class of the run is its record at the major's levels and parameters. -/
theorem genClsS_out (hm : (g.cls.getD (genClsOf rd c) default).member = none) :
    (genCls M ψ g rd DB Dc mc cvc).D c = Dc c ∧
      (genCls M ψ g rd DB Dc mc cvc).ψ c = Level.assign (cvc c).levelParams
        ((g.cls.getD (genClsOf rd c) default).lvls.map (Level.eval ψ)) ∧
      (genCls M ψ g rd DB Dc mc cvc).m c = mc c ∧
      (genCls M ψ g rd DB Dc mc cvc).ps c = fun xs =>
        (g.cls.getD (genClsOf rd c) default).ds.map (eval M ψ (prefixVal xs) ρ₀) := by
  obtain ⟨h1, h2, h3, h4⟩ := tgtClsOf_out (M := M) (ψ := ψ) (DB := DB) (nP := g.nP)
    (memTgt := fun c => ((g.cls.getD (genClsOf rd c) default).member).getD 0)
    (Mj := fun c => g.cls.getD (genClsOf rd c) default) (Dc := Dc) (mc := mc) (cvc := cvc)
    (G := fun _ _ => True) (c := c) hm
  exact ⟨h1, h2, h3, funext h4⟩

end Run

/-! ## 4. The declared constructor type at the run's classes -/

end ConLeche.Model
