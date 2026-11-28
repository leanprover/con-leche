module

public import ConLeche.Model.Inductives.BlockRepS
public import ConLeche.Model.Env.CanonCrestS

public section

/-!
# A uniform block's value datum read off its stored types (task NOTERM, L5 Block)

The reading half of `Model/Inductives/{BlockData, BlockCtorReads, BlockHoleRead, BlockAbsRead}`
and `BlockDatum`'s `blockMembers_read`, without `denote`: the datum's telescopes ARE the values of
the stored types at a model `M₀` holding the environment the block is checked in
(`BlockDataS.ofStored`):

* the parameters and a member's indices are the value telescopes of its former's stored type
  (`teleS`, then `evalTele` under the parameters);
* a constructor's fields with holes are the value telescope of its canonical crest (`crest c j`,
  the stored type with the parameters at the canonical variables and every member application
  at the canonical hole, `nestCanonCrest`), read at `crestVal ps hs`;
* its result indices are the crest body's arguments of the hole, read there.

Its records: **the formers read as the block's telescope** (`ofStored_former_eval`, the value
clause of `LfpReadsS`); **the constructors read as their hole telescopes** (`ofStored_ctor_reads`,
the value clauses of `LfpCtorReadsS`), in every model agreeing with `M₀` on a part of the
environment where the crests resolve; **the datum is level-local** (`ofStored_lvLocal`).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower
open ConLeche (Env Expr Name Level σ₀ ρ₀)

universe w

variable {V : Type w} [SetTheory V]

/-! ## Telescope arithmetic -/

theorem piBody_add : ∀ (a b : Nat) (e : Expr), piBody (a + b) e = piBody b (piBody a e)
  | 0, b, e => by simp [piBody]
  | a + 1, b, .forallE _ B => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    exact piBody_add a b B
  | a + 1, b, .bvar _ | a + 1, b, .fvar _ _ | a + 1, b, .sort _ | a + 1, b, .const _ _
  | a + 1, b, .app _ _ | a + 1, b, .lam _ _ | a + 1, b, .letE _ _ _ | a + 1, b, .lit _
  | a + 1, b, .proj _ _ _ => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    cases b <;> rfl

theorem stripPis_add_isSome : ∀ (a b : Nat) {e : Expr}, (e.stripPis (a + b)).isSome = true →
    (e.stripPis a).isSome = true ∧ ((piBody a e).stripPis b).isSome = true
  | 0, b, e, h => by simpa [ConLeche.Expr.stripPis, piBody] using h
  | a + 1, b, .forallE _ B, h => by
    rw [show a + 1 + b = (a + b) + 1 by omega] at h
    simp only [ConLeche.Expr.stripPis, Option.isSome_map] at h ⊢
    exact stripPis_add_isSome a b h
  | a + 1, b, .bvar _, h | a + 1, b, .fvar _ _, h | a + 1, b, .sort _, h
  | a + 1, b, .const _ _, h | a + 1, b, .app _ _, h | a + 1, b, .lam _ _, h
  | a + 1, b, .letE _ _ _, h | a + 1, b, .lit _, h | a + 1, b, .proj _ _ _, h => by
    rw [show a + 1 + b = (a + b) + 1 by omega] at h
    simp [ConLeche.Expr.stripPis] at h

/-- **A term's value telescope reads the level parameters only at the declared ones.** -/
theorem evalTele_congr_φ {M : Name → List Nat → V} {ps : List Name} {φ φ' : Name → Nat}
    (hφ : ∀ p ∈ ps, φ p = φ' p) {σ : Nat → V} :
    ∀ (n : Nat) (ρ : Nat → V) {e : Expr}, e.allLevelParamsDefined ps = true →
      evalTele M φ σ n ρ e = evalTele M φ' σ n ρ e
  | 0, _, _, _ => rfl
  | n + 1, ρ, .forallE A B, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [evalTele]
    rw [eval_congr_φ hφ ρ h.1]
    congr 1; funext a
    exact evalTele_congr_φ hφ n (push a ρ) h.2
  | n + 1, ρ, .bvar _, _ | n + 1, ρ, .fvar _ _, _ | n + 1, ρ, .sort _, _
  | n + 1, ρ, .const _ _, _ | n + 1, ρ, .app _ _, _ | n + 1, ρ, .lam _ _, _
  | n + 1, ρ, .letE _ _ _, _ | n + 1, ρ, .lit _, _ | n + 1, ρ, .proj _ _ _, _ => by
    simp only [evalTele]
    congr 1; funext _
    exact evalTele_congr_φ hφ n ρ (e := .bvar 0) rfl

theorem piBody_allLevelParamsDefined {ps : List Name} :
    ∀ (n : Nat) {e : Expr}, e.allLevelParamsDefined ps = true →
      (piBody n e).allLevelParamsDefined ps = true
  | 0, _, h => h
  | n + 1, .forallE _ B, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    exact piBody_allLevelParamsDefined n h.2
  | _ + 1, .bvar _, h | _ + 1, .fvar _ _, h | _ + 1, .sort _, h | _ + 1, .const _ _, h
  | _ + 1, .app _ _, h | _ + 1, .lam _ _, h | _ + 1, .letE _ _ _, h | _ + 1, .lit _, h
  | _ + 1, .proj _ _ _, h => h

/-! ## The datum -/

/-- **A uniform block's value datum, read off its stored types at the model `M₀`** (see the
module docstring). -/
@[expose] noncomputable def BlockDataS.ofStored (M₀ : Name → List Nat → V)
    (names lps : List Name) (k nP : Nat) (resSort : Level) (nIdx : Nat → Nat)
    (formerTy : Nat → Expr) (u : Nat → (Name → Nat) → Nat) (nctors : Nat → Nat)
    (ctorName : Nat → Nat → Name) (nF : Nat → Nat → Nat) (crest : Nat → Nat → Expr)
    (idxArgs : Nat → Nat → List Expr) : BlockDataS V where
  names := names
  lps := lps
  k := k
  w := fun ψ => resSort.eval ψ
  nP := nP
  params := fun ψ => teleS M₀ ψ nP (formerTy 0)
  pars := fun m ψ => teleS M₀ ψ nP (formerTy m)
  nIdx := nIdx
  ids := fun c ψ ps => evalTele M₀ ψ σ₀ (nIdx c) (pushList ps ρ₀) (piBody nP (formerTy c))
  u := u
  nctors := nctors
  ctorName := ctorName
  nF := nF
  fields := fun ψ c j ps hs => evalTele M₀ ψ (crestVal ps hs) (nF c j) ρ₀ (crest c j)
  resIdx := fun ψ c j ps hs fs => (idxArgs c j).map (eval M₀ ψ (crestVal ps hs) (pushList fs ρ₀))

variable {M₀ : Name → List Nat → V} {names lps : List Name} {k nP : Nat} {resSort : Level}
  {nIdx : Nat → Nat} {formerTy : Nat → Expr} {u : Nat → (Name → Nat) → Nat}
  {nctors : Nat → Nat} {ctorName : Nat → Nat → Name} {nF : Nat → Nat → Nat}
  {crest : Nat → Nat → Expr} {idxArgs : Nat → Nat → List Expr}

/-- **A member's former type reads as the block's telescope** into the block's universe (the
value clause of `LfpReadsS`), when it shows its parameters and indices over a sort of the result
sort's value (a member's own sort is only `Level.isEquiv` to member 0's). -/
theorem ofStored_former_eval {mm : Nat}
    (hstrip : ((formerTy mm).stripPis (nP + nIdx mm)).isSome = true)
    {s : Level} (hbody : piBody (nP + nIdx mm) (formerTy mm) = .sort s)
    (hs : ∀ ψ : Name → Nat, s.eval ψ = resSort.eval ψ) (ψ : Name → Nat) :
    let d := BlockDataS.ofStored (V := V) M₀ names lps k nP resSort nIdx formerTy u nctors
      ctorName nF crest idxArgs
    evalS M₀ ψ (formerTy mm) =
      piTele (d.pars mm ψ) fun ps => piTele (d.ids mm ψ ps) fun _ => (univ (d.w ψ) : V) := by
  intro d
  obtain ⟨h1, h2⟩ := stripPis_add_isSome nP (nIdx mm) hstrip
  show eval M₀ ψ σ₀ ρ₀ (formerTy mm) = piTele (evalTele M₀ ψ σ₀ nP ρ₀ (formerTy mm)) fun ps =>
    piTele (evalTele M₀ ψ σ₀ (nIdx mm) (pushList ps ρ₀) (piBody nP (formerTy mm))) fun _ =>
      (univ (resSort.eval ψ) : V)
  rw [eval_piTele nP ρ₀ h1]
  refine piTele_congr _ fun ps _ => ?_
  rw [eval_piTele (nIdx mm) _ h2]
  refine piTele_congr _ fun is _ => ?_
  rw [← piBody_add, hbody, eval_sort, hs ψ]

/-- **A constructor's crest reads as its hole telescope** in every model agreeing with `M₀` where
the crest and its result indices resolve (the value clauses of `LfpCtorReadsS`): its domains are
the datum's fields, and its body — the hole `nP + c` applied to the result indices — is the
hole's value at the result index values. -/
theorem ofStored_ctor_reads {env₀ : Env} {M : Name → List Nat → V} (hM : AgreeOn env₀ M₀ M)
    {c j : Nat} (hA : (crest c j).constsResolve env₀ = true)
    (hargs : ∀ a ∈ idxArgs c j, a.constsResolve env₀ = true) {ty : Expr}
    (hbody : piBody (nF c j) (crest c j) = Expr.mkAppN (.fvar (nP + c) ty) (idxArgs c j))
    (ψ : Name → Nat) (ps hs : List V) (hps : ps.length = nP) :
    let d := BlockDataS.ofStored (V := V) M₀ names lps k nP resSort nIdx formerTy u nctors
      ctorName nF crest idxArgs
    TeleEq (evalTele M ψ (crestVal ps hs) (nF c j) ρ₀ (crest c j)) (d.fields ψ c j ps hs) ∧
      ∀ fs : List V,
        eval M ψ (crestVal ps hs) (pushList fs ρ₀) (piBody (nF c j) (crest c j)) =
          appList (hs.getD c empty) (d.resIdx ψ c j ps hs fs) := by
  intro d
  refine ⟨?_, fun fs => ?_⟩
  · rw [← evalTele_congr_M hM _ _ hA]; exact TeleEq.refl _
  · rw [hbody, eval_mkAppN_appList, eval_fvar]
    show appList ((ps ++ hs).getD (nP + c) empty) _ =
      appList (hs.getD c empty) ((idxArgs c j).map (eval M₀ ψ (crestVal ps hs) (pushList fs ρ₀)))
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), ← hps,
      Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
    congr 1
    exact List.map_congr_left fun a ha => (eval_congr_M hM _ (hargs a ha)).symm

/-- **The read datum is level-local**, where its stored terms and sorts read only the block's
level parameters. -/
theorem ofStored_lvLocal
    (hres : ∀ ψ ψ' : Name → Nat, (∀ p ∈ lps, ψ p = ψ' p) → resSort.eval ψ = resSort.eval ψ')
    (hu : ∀ c (ψ ψ' : Name → Nat), (∀ p ∈ lps, ψ p = ψ' p) → u c ψ = u c ψ')
    (hT : ∀ m, (formerTy m).allLevelParamsDefined lps = true)
    (hC : ∀ c j, (crest c j).allLevelParamsDefined lps = true)
    (hI : ∀ c j, ∀ a ∈ idxArgs c j, a.allLevelParamsDefined lps = true) :
    (BlockDataS.ofStored (V := V) M₀ names lps k nP resSort nIdx formerTy u nctors ctorName nF
      crest idxArgs).LvLocal := by
  intro ψ ψ' hag
  refine ⟨hres ψ ψ' hag, evalTele_congr_φ hag nP ρ₀ (hT 0),
    fun m => evalTele_congr_φ hag nP ρ₀ (hT m), fun c => ?_, fun c => hu c ψ ψ' hag, ?_, ?_⟩
  · funext ps
    exact evalTele_congr_φ hag _ _ (piBody_allLevelParamsDefined nP (hT c))
  · funext c j ps hs
    exact evalTele_congr_φ hag _ _ (hC c j)
  · funext c j ps hs fs
    exact List.map_congr_left fun a ha => eval_congr_φ hag _ (hI c j a ha)

end ConLeche.Model
