module

public import ConLeche.SetModel.PiTele
public import ConLeche.SetModel.GraphRec

@[expose] public section

/-!
# A recursor over its telescope (task NOTERM, L1)

`GraphRecKit` (`SetModel/GraphRec.lean`) is the recursor at ONE choice of everything before the
major (parameters, motives, minors, indices): a family over the majors `U`, functional by
induction, with its ι law `rec_eq`.  The recursor constant's value is the abstraction of it over
its whole stored telescope `T : TeleS V (n + 1)` (the prefix, then the major):

* `kit ps` is the kit at the prefix values `ps` (with its set of majors);
* `code ps x` is the major `x`'s code among the kit's majors (at a block, the tagged value of
  the major's class and indices, `tagged c i x`).

`recTele T kit code := lamTele T fun as => (kit (init as)).recAt (code (init as) (last as))`.
Its laws are `lamTele`'s and the kit's: β along a fit (`appList_recTele`), the ι law at a
decoding of the major (`recTele_iota`), and the typing (`recTele_mem`), the motive at a fit
holding the kit's bound.  A prefix that fits nothing needs some kit; `GraphRecKit.emptyKit` is the
one over no majors.

This is the set the recursor's leaf is, replacing the `Term` spellings `famCandG`, `iotaEqAV`,
`instsAV`, `blockTsAV` (`Semantics/Tower/BlockRecTower.lean`).
-/

namespace ConLeche.SetModel

open SetTheory
open ConLeche.SetTheory (GraphRecKit)
open ConLeche.SetTheory.Tower (TeleS FitsS HasTele HasListFun)

universe u

variable {V : Type u} [SetTheory V]

/-- **The kit over no majors**: what a prefix that fits nothing gets. -/
noncomputable def _root_.ConLeche.SetTheory.GraphRecKit.emptyKit (ℓ : Nat) :
    GraphRecKit ℓ (empty : V) where
  Dec := fun _ _ => False
  pred := fun _ => empty
  B := fun _ => empty
  st := fun _ _ => empty
  hDec_def := DefRel.false
  hpred_def := DefFun.empty
  hB_def := DefFun.empty
  hst_def := DefFun.empty
  hpred := fun u hu => absurd hu (not_mem_empty u)
  hB := fun u hu => absurd hu (not_mem_empty u)
  hst := fun u hu => absurd hu (not_mem_empty u)
  huniq := fun u hu => absurd hu (not_mem_empty u)
  ind := fun _ _ _ u hu => absurd hu (not_mem_empty u)

/-- **The recursor over its telescope** (see the module docstring). -/
noncomputable def recTele {ℓ n : Nat} (T : TeleS V (n + 1))
    (kit : List V → Σ U : V, GraphRecKit ℓ U) (code : List V → V → V)
    (hT : HasTele T := by fo_def)
    (hrec : HasListFun (n + 1)
      (fun as => (kit as.dropLast).2.recAt (code as.dropLast (as.getLastD pt))) := by fo_def) : V :=
  lamTele T (fun as => (kit as.dropLast).2.recAt (code as.dropLast (as.getLastD pt))) hT hrec

variable {ℓ n : Nat} {T : TeleS V (n + 1)}
  {kit : List V → Σ U : V, GraphRecKit ℓ U} {code : List V → V → V}

/-- **β along a fit**: at a fitting spine the recursor is the kit's recursor at the major's
code. -/
theorem appList_recTele {ps : List V} {x : V}
    {hT : HasTele T}
    {hrec : HasListFun (n + 1) (fun as => (kit as.dropLast).2.recAt (code as.dropLast (as.getLastD pt)))}
    (hfit : FitsS T (ps ++ [x])) :
    appList (recTele T kit code hT hrec) (ps ++ [x]) = (kit ps).2.recAt (code ps x) := by
  rw [recTele, appList_lamTele T hfit, List.dropLast_concat]
  simp

/-- **The ι law**: at a fitting spine whose major's code decodes as `d`, the recursor is the
kit's step at `d`, every recursive value read off the recursor at the predecessors. -/
theorem recTele_iota {ps : List V} {x d : V}
    {hT : HasTele T}
    {hrec : HasListFun (n + 1) (fun as => (kit as.dropLast).2.recAt (code as.dropLast (as.getLastD pt)))}
    {hG : HasGraph ((kit ps).2.pred d) (fun j => (kit ps).2.recAt j)}
    (hfit : FitsS T (ps ++ [x]))
    (hu : code ps x ∈ˢ (kit ps).1) (hd : (kit ps).2.Dec (code ps x) d) :
    appList (recTele T kit code hT hrec) (ps ++ [x]) =
      (kit ps).2.st d (graph (fun j => (kit ps).2.recAt j) ((kit ps).2.pred d) hG) := by
  rw [appList_recTele hfit]; exact (kit ps).2.rec_eq hu hd

/-- **Typing**: where every fitting major's code is a major of its kit whose bound lies in the
motive at the spine, a family of types, the recursor lies in the telescope's function space
into the motive. -/
theorem recTele_mem {B : List V → V}
    {hT : HasTele T}
    {hrec : HasListFun (n + 1) (fun as => (kit as.dropLast).2.recAt (code as.dropLast (as.getLastD pt)))}
    {hB : HasListFun (n + 1) B}
    (hU : ∀ ps x, FitsS T (ps ++ [x]) → code ps x ∈ˢ (kit ps).1)
    (hBsub : ∀ ps x, FitsS T (ps ++ [x]) → (kit ps).2.B (code ps x) ⊆ˢ B (ps ++ [x]))
    (hty : ∀ as, FitsS T as → IsTy (B as)) :
    recTele T kit code hT hrec ∈ˢ piTele T B hT hB := by
  refine lamTele_mem T (fun as has => ?_) hty
  have heq := has.eq_dropLast
  rw [heq] at has
  have := hBsub _ _ has _ ((kit _).2.rec_mem_B (hU _ _ has))
  rwa [← heq] at this

/-- The recursor at a fitting spine is a value of the kit's graph there (its unique one). -/
theorem appList_recTele_mem_G {ps : List V} {x : V}
    {hT : HasTele T}
    {hrec : HasListFun (n + 1) (fun as => (kit as.dropLast).2.recAt (code as.dropLast (as.getLastD pt)))}
    (hfit : FitsS T (ps ++ [x]))
    (hu : code ps x ∈ˢ (kit ps).1) :
    appList (recTele T kit code hT hrec) (ps ++ [x]) ∈ˢ app (kit ps).2.G (code ps x) := by
  rw [appList_recTele hfit]; exact (kit ps).2.rec_mem_G hu

/-- **Congruence**: the recursor reads its kits and codes on the fits only. -/
theorem recTele_congr {kit' : List V → Σ U : V, GraphRecKit ℓ U} {code' : List V → V → V}
    {hT : HasTele T}
    {hrec : HasListFun (n + 1) (fun as => (kit as.dropLast).2.recAt (code as.dropLast (as.getLastD pt)))}
    {hrec' : HasListFun (n + 1) (fun as => (kit' as.dropLast).2.recAt (code' as.dropLast (as.getLastD pt)))}
    (h : ∀ ps x, FitsS T (ps ++ [x]) →
      (kit ps).2.recAt (code ps x) = (kit' ps).2.recAt (code' ps x)) :
    recTele T kit code hT hrec = recTele T kit' code' hT hrec' := by
  refine lamTele_congr T fun as has => ?_
  have heq := has.eq_dropLast
  rw [heq] at has
  exact h _ _ has

@[fo_def] theorem DefFun.list_getLastD_apply {k n : Nat}
    {L : (Fin k → V) → List V} {D : (Fin k → V) → V}
    (hL : DefList k (n + 1) L) (hD : DefFun k D) :
    DefFun k fun env => (L env).getLastD (D env) :=
  (DefFun.list_getD_apply n hL hD).congr fun env => by
    have hlen := hL.length env
    cases h : L env with
    | nil => simp [h] at hlen
    | cons a as =>
      have hlen' : as.length = n := by simpa [h] using hlen
      simp [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, hlen',
        List.getD_eq_getElem?_getD]

end ConLeche.SetModel
