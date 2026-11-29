module

public import ConLeche.Semantics.EvalKit
public import ConLeche.Semantics.Inductives.TeleAccF

@[expose] public section

/-!
# Opened telescopes and instantiated spines, read (task NOTERM, L5 Nest)

The `eval` laws the inductive tier's opened telescopes need, the value form of
`Model/{IndFrame, IndTowerRead}.lean`'s readings (`interp_instSeq`, `openPisAtFvars_denotePTele`;
the shifted chain frames, `ctxInstAtAV`, `PiTeleAV.inst` and the `instSeqAV` absorption laws of
`Model/{IndSubst, IndOpenRev, IndPinGrade}` have no counterpart — nothing shifts):

* `eval_instSeq`: a spine instantiated at descending indices reads under its values pushed;
* `evalTele_congr_σO`: a telescope's values read the free variables below its scope only;
* `openDomE`: the `l`-th domain of a telescope opened at the levels `d, d + 1, …` (the walk's
  fields, `openPisAtFvars`'s annotations);
* `teleEq_openDomE`: a telescope read under bound variables at a constructor's frame
  (`blockFrame`) is the flat telescope of its opened domains read at the frames of the earlier
  fields — the bridge between `LfpCtorReadsS` (the crest's `evalTele` at `crestVal ps hs`) and
  the walk's level-indexed readings (`LfpDatumS.fitAcc_of_teleAccF`'s `hT`).
-/

namespace ConLeche.Sem

open SetTheory ConLeche.SetModel
open ConLeche.SetTheory.Tower (TeleS FitsS TeleEq)
open ConLeche (Expr Name Level LevelParam BVarIdx push ρ₀)

universe u

variable {V : Type u} [SetTheory V] {M : Name → List Nat → V} {φ : LevelParam → Nat}
  {σ : Nat → V}

/-- **Instantiating a spine of closed arguments at descending indices** (outermost first) reads
under the arguments' values pushed. -/
theorem eval_instSeq : ∀ (ws : List Expr), (∀ w ∈ ws, w.looseBVarsBounded 0 = true) →
    ∀ (e : Expr) (ρ : BVarIdx → V),
      eval M φ σ ρ (Expr.instSeq ws (ws.length - 1) e) =
        eval M φ σ (pushList (ws.map (eval M φ σ ρ)) ρ) e
  | [], _, _, _ => rfl
  | w :: ws, h, e, ρ => by
    have hw : w.looseBVarsBounded 0 = true := h w (List.mem_cons_self ..)
    rw [show (w :: ws).length - 1 = ws.length by simp, Expr.instSeq,
      eval_instSeq ws (fun a ha => h a (List.mem_cons_of_mem _ ha)) _ ρ,
      eval_instantiate1 hw e ws.length, eval_closed hw _ ρ]
    have := pushList_instE (eval M φ σ ρ w) (ws.map (eval M φ σ ρ)) 0 ρ
    rw [instE_zero, Nat.zero_add, List.length_map] at this
    rw [← this]
    rfl

/-- **A telescope's values read the free variables below its scope only.** -/
theorem evalTele_congr_σO {d : Nat} {σ' : Nat → V} (hσ : ∀ l, l < d → σ l = σ' l) :
    ∀ (n : Nat) (e : Expr) (ρ : BVarIdx → V), Expr.fvarsBelow d e →
      evalTele M φ σ n ρ e = evalTele M φ σ' n ρ e
  | 0, _, _, _ => rfl
  | n + 1, .forallE A B, ρ, h => by
    simp only [evalTele]
    rw [eval_congr_σ hσ ρ h.1]
    congr 1
    funext a
    exact evalTele_congr_σO hσ n B (push a ρ) h.2
  | n + 1, .bvar _, ρ, _ | n + 1, .fvar _ _, ρ, _ | n + 1, .sort _, ρ, _
  | n + 1, .const _ _, ρ, _ | n + 1, .app _ _, ρ, _ | n + 1, .lam _ _, ρ, _
  | n + 1, .letE _ _ _, ρ, _ | n + 1, .lit _, ρ, _ | n + 1, .proj _ _ _, ρ, _ => by
    simp only [evalTele]
    congr 1
    funext _
    exact evalTele_congr_σO hσ n (.bvar 0) ρ trivial

/-- **The `l`-th domain of a telescope opened at levels `d, d + 1, …`** (`openPisAtFvars`'s
annotations; junk past the binders). -/
def openDomE : Expr → Nat → Nat → Expr
  | .forallE A _, _, 0 => A
  | .forallE A B, d, l + 1 => openDomE (B.instantiate1 (.fvar d A)) (d + 1) l
  | _, _, _ => .sort .zero

/-- **A telescope read under bound variables at a constructor's frame is the flat telescope of
its opened domains** (see the module docstring): from field `pre.length` on, the telescope `e`
(the opening of `e₀` after the fields `pre`, `he`) read at the frame holding the fields `pre`. -/
theorem teleEq_openDomE (nP k : Nat) (ps hs : List V) (e₀ : Expr) :
    ∀ (n : Nat) (e : Expr) (pre : List V),
      (∀ m, openDomE e (nP + k + pre.length) m = openDomE e₀ (nP + k) (pre.length + m)) →
      Expr.fvarsBelow (nP + k + pre.length) e → (e.stripPis n).isSome = true →
      TeleEq (evalTele M φ (blockFrame nP k ps hs pre) n ρ₀ e)
        (teleOfDom (fun l pre hs => eval M φ (blockFrame nP k ps hs pre) ρ₀ (openDomE e₀ (nP + k) l))
          hs pre.length n pre)
  | 0, _, _, _, _, _ => trivial
  | n + 1, .forallE A B, pre, he, hfv, hst => by
    have hst' : (B.stripPis n).isSome = true := by
      simpa [Expr.stripPis] using hst
    have hA : openDomE e₀ (nP + k) pre.length = A := by
      have := he 0; simp only [openDomE, Nat.add_zero] at this; exact this.symm
    refine ⟨by simp only [hA], fun a _ => ?_⟩
    have hfr := blockFrame_snoc nP k ps hs pre a
    obtain ⟨hst'', hT, -⟩ := evalTele_instantiate1 (M := M) (φ := φ)
      (σ := blockFrame nP k ps hs (pre ++ [a])) (a := .fvar (nP + k + pre.length) A) rfl n B 0
      ρ₀ hst'
    have hstep : evalTele M φ (blockFrame nP k ps hs pre) n (push a ρ₀) B =
        evalTele M φ (blockFrame nP k ps hs (pre ++ [a])) n ρ₀
          (B.instantiate1 (.fvar (nP + k + pre.length) A)) := by
      rw [hT, instE_zero, eval_fvar, ← hfr, setF_same]
      exact evalTele_congr_σO (fun l hl => (setF_lt a hl).symm) n B _ hfv.2
    show TeleEq (evalTele M φ (blockFrame nP k ps hs pre) n (push a ρ₀) B) _
    rw [hstep]
    have := teleEq_openDomE nP k ps hs e₀ n (B.instantiate1 (.fvar (nP + k + pre.length) A))
      (pre ++ [a]) (fun m => by
        have := he (m + 1)
        simp only [openDomE] at this
        rw [List.length_append, List.length_singleton, ← Nat.add_assoc, this,
          show pre.length + (m + 1) = pre.length + 1 + m by omega])
      (by rw [List.length_append, List.length_singleton, ← Nat.add_assoc]
          exact ConLeche.Expr.fvarsBelow_instantiate1 0 hfv.2) hst''
    simpa using this

end ConLeche.Sem
