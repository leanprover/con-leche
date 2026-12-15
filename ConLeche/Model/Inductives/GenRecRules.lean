module

public import ConLeche.Model.Inductives.GenRecTyping
public import ConLeche.Model.Inductives.GenRecPreRun
import ConLeche.Model.Inductives.GenCallKit

public section

/-!
# The generated recursors' RULES on values (task NOTERM, wave B, L5 Gen bulk)
* `genRecMS`, `genGm` — the recursors' model and the family of a run (the backbone's
  `genRecM`/`genFamOf` at the run's names, positions and level parameters);
* `classRecOf_name`, `classRecOf_idx` — the generated rule calls, at class `t`, the recursor at
  family position `genRecIdx rd t` (model-free);
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS TeleEq)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal RecRule TargetMajor BlockShape
  ClassGen ClassCtor ClassRead FEnv GenRecRun ClassGenScoped NestState ρ₀ σ₀ consBlockRecsT
  recLps mkFEnv)

universe w

variable {V : Type w} [SetTheory V]

/-! ## 2. The family and the recursors' model of a run -/

section Run

variable {envI envC : Env} {pp : BlockShape} {nb : Bool} {pos : NestState}
  {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}

/-- **The family of a run** (`genFamOf` at the run's class data). -/
@[expose] noncomputable def genGm (Mc : Name → List Nat → V) (g : ClassGen) (rd : ClassRead)
    (K : Nat) (tys : Nat → Expr) (DB : LfpDatum V) (Dc : Nat → LfpDatum V) (mc : Nat → Nat)
    (cvc : Nat → ConstantVal) (hC : ∀ ψ, (genCls Mc ψ g rd DB Dc mc cvc).Ok Mc K)
    (ψ : Name → Nat) : GenFam V Mc K (genNT g rd) :=
  genFamOf Mc g rd K tys ψ (genCls Mc ψ g rd DB Dc mc cvc) (hC ψ)

/-- **The recursors' model of a run** (`genRecM` at the run's names, positions and level
parameters). -/
@[expose] noncomputable def genRecMS (Mc : Name → List Nat → V) {K : Nat} {nT : Nat → Nat}
    (Gm : (Name → Nat) → GenFam V Mc K nT) (hS : ∀ ψ, (Gm ψ).Split)
    (out : List (ConstantVal × TargetMajor × List Expr)) (pp : BlockShape) :
    Name → List Nat → V :=
  recConsM Mc (out.map (·.1.name)) fun n vals =>
    (Gm (Level.assign (recLps pp) vals)).leaf (hS _) ((out.map (·.1.name)).idxOf n)

/-! ### The callees of the generated rules (model-free) -/

omit [SetTheory V] in
/-- At equal lengths, the recursor a generated rule calls at class `t` is the generated constant
at `genRecIdx rd t`. -/
theorem classRecOf_name {rd : ClassRead} {cvGs : List ConstantVal} {t : Nat} {r : Name}
    (hlen : cvGs.length = rd.recCls.length) (h : ConLeche.classRecOf rd.recCls cvGs t = some r) :
    r = (cvGs.getD (genRecIdx rd t) default).name := by
  unfold ConLeche.classRecOf at h
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [hlen] at hk
  simp only [genRecIdx, hk, Option.getD_some]

omit [SetTheory V] in
/-- **The callee's family position**: a generated rule's callee at class `t` is recursor
`genRecIdx rd t` of the stored family. -/
theorem classRecOf_idx (R : GenRecRun .verified (mkFEnv envI) envI (mkFEnv envC) pp nb pos block out)
    {t : Nat} {r : Name} (h : ConLeche.classRecOf R.rd.recCls R.cvGs t = some r) :
    r ∈ out.map (·.1.name) ∧ (out.map (·.1.name)).idxOf r = genRecIdx R.rd t := by
  have hrc := genRun_recCls_length R
  have hlo := R.out_length
  have hlG : R.cvGs.length = R.rd.recCls.length := by
    rw [hrc, (genRun_lengths R).2]
  obtain ⟨-, hlt⟩ := genRecIdx_spec h (by omega)
  have hre := classRecOf_name hlG h
  have hc : genRecIdx R.rd t < out.length := by omega
  obtain ⟨rc, cls, gty, rhss, -, -, hG, ho, -⟩ := R.out_at hc
  have hget : (out.map (·.1.name))[genRecIdx R.rd t]? = some r := by
    rw [List.getElem?_map, ho, hre]
    simp [List.getD_eq_getElem?_getD, hG]
  obtain ⟨hcl', hgc⟩ := List.getElem?_eq_some_iff.mp hget
  refine ⟨hgc ▸ List.getElem_mem hcl', ?_⟩
  rw [← hgc]
  exact List.Nodup.idxOf_getElem R.names_nodup _ hcl'

end Run

end ConLeche.Model
