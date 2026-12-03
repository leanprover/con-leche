module

public import ConLeche.Kernel.Inductives.Positivity
import ConLeche.Verify.EnvWF

public section

/-!
# A container's constructors, read off an environment (task #646; moved from `Model/Cover`)

A container frame reads a stored inductive's constructors off the environment (`nestContainer`:
the constructor names its stored record lists, `IndCaps.ctors`, each looked up and kept when it
concludes in it).  `ctorEntry C` is the entry kept for a stored constant at the container name
`C`, `envCtx env` the environment as a walk context, `ctorLook` a recorded constructor's entry;
`nestContainer_congr` reads two environments alike from agreement at `C` and at every entry.
Syntax only: coverage (`Model/Cover`) and the block's run facts read them.
-/

namespace ConLeche

/-- The entry `nestContainer` collects for a stored constant at the
container name `C` (its `filterMap` function, verbatim). -/
@[expose] def ctorEntry (C : Name) : ConstantInfo → Option (ConstantVal × Nat × Nat)
  | .ctorInfo cv nPc nF _ =>
    match cv.type.stripPis (nPc + nF) with
    | some (_, body) =>
      match body.getAppFn with
      | .const n _ => if n == C then some (cv, nPc, nF) else none
      | _ => none
    | none => none
  | _ => none

/-- The environment as a walk context: `nestContainer` reads only its
`find?`. -/
@[expose] def envCtx (env : Env) : ConLeche.NestCtx where
  names := []
  lps := []
  nP := 0
  nIdxs := []
  params := []
  sort := .zero
  find? := env.find?
  formers := []

/-- `nestContainer`'s result from its constructor entries (in the
recorded order). -/
@[expose] def nestPick (caps : ConLeche.IndCaps) :
    List (ConstantVal × Nat × Nat) → Option (Nat × List (ConstantVal × Nat))
  | [] => some (caps.nparams, [])
  | cs@((_, nPc, _) :: _) => some (nPc, cs.map fun c => (c.1, c.2.2))

/-- The recorded constructor `n` of `C`, looked up at `find?`. -/
@[expose] def ctorLook (find? : Name → Option ConstantInfo) (C n : Name) :
    Option (ConstantVal × Nat × Nat) :=
  (find? n).bind (ctorEntry C)

theorem filterMap_ext' {α β : Type} {f g : α → Option β} (h : ∀ a, f a = g a)
    (l : List α) : l.filterMap f = l.filterMap g := by
  rw [funext h]

theorem nestContainer_eq (ctx : ConLeche.NestCtx) (C : Name) :
    ConLeche.nestContainer ctx C = match ctx.find? C with
      | some (.indInfo _ caps) => nestPick caps (caps.ctors.filterMap (ctorLook ctx.find? C))
      | _ => none := by
  unfold ConLeche.nestContainer
  split
  · rename_i hfind
    rw [hfind]
    dsimp only
    rw [filterMap_ext' (g := ctorLook ctx.find? C)]
    · unfold nestPick
      generalize List.filterMap (ctorLook ctx.find? C) _ = cs
      cases cs <;> rfl
    · intro n
      simp only [ctorLook]
      congr 1
  · next hne =>
    split
    · next h => exact absurd h (hne _ _)
    · rfl

/-- `nestContainer` depends on the context only through its lookup. -/
theorem nestContainer_find_congr {ctx ctx' : ConLeche.NestCtx}
    (hfind : ∀ n, ctx.find? n = ctx'.find? n) (C : Name) :
    ConLeche.nestContainer ctx C = ConLeche.nestContainer ctx' C := by
  have : ctx.find? = ctx'.find? := funext hfind
  rw [nestContainer_eq, nestContainer_eq, this]

/-- The walk's context reads `nestContainer` as the environment does. -/
theorem nestContainer_ctx {env : Env} {ctx : ConLeche.NestCtx}
    (hfind : ∀ n, ctx.find? n = env.find? n) (C : Name) :
    ConLeche.nestContainer ctx C = ConLeche.nestContainer (envCtx env) C :=
  nestContainer_find_congr hfind C

/-- Two environments that agree at `C` and at every recorded
constructor's entry read `C`'s container alike. -/
theorem nestContainer_congr {env env' : Env} {C : Name}
    (hC : env'.find? C = env.find? C)
    (hn : ∀ n, ctorLook env'.find? C n = ctorLook env.find? C n) :
    ConLeche.nestContainer (envCtx env') C = ConLeche.nestContainer (envCtx env) C := by
  rw [nestContainer_eq, nestContainer_eq]
  show (match env'.find? C with
      | some (.indInfo _ caps) => nestPick caps (caps.ctors.filterMap (ctorLook env'.find? C))
      | _ => none) = (match env.find? C with
      | some (.indInfo _ caps) => nestPick caps (caps.ctors.filterMap (ctorLook env.find? C))
      | _ => none)
  have : ctorLook env'.find? C = ctorLook env.find? C := funext hn
  rw [hC, this]

/-- A cons whose head is no constructor of `C`, at a stored `C`, keeps
`C`'s constructor list. -/
theorem nestContainer_cons {env : Env} {c₀ : ConstantInfo} {C : Name}
    (hfresh : env.find? c₀.name = none) (hC : (env.find? C).isSome = true)
    (hent : ctorEntry C c₀ = none) :
    ConLeche.nestContainer (envCtx ⟨c₀ :: env.consts, env.tables⟩) C
      = ConLeche.nestContainer (envCtx env) C := by
  refine nestContainer_congr (ConLeche.Env.find?_cons_of_isSome hfresh hC) fun n => ?_
  simp only [ctorLook]
  rw [ConLeche.Env.find?_cons]
  split
  · next heq => subst heq; rw [hfresh]; simp [hent]
  · rfl

/-- A constructor's entry at its own head. -/
theorem ctorEntry_self {c₀ : ConstantInfo} {cv : ConstantVal} {nPc nF : Nat}
    {bs : List Expr} {body : Expr} {T iT : Name} {us : List Level}
    (hc : c₀ = .ctorInfo cv nPc nF iT) (hs : cv.type.stripPis (nPc + nF) = some (bs, body))
    (hg : body.getAppFn = .const T us) : ctorEntry T c₀ = some (cv, nPc, nF) := by
  subst hc
  simp only [ctorEntry, hs, hg, beq_self_eq_true, ite_true]

/-- A constructor has an entry only at its own head. -/
theorem ctorEntry_head {c₀ : ConstantInfo} {cv : ConstantVal} {nPc nF : Nat}
    {bs : List Expr} {body : Expr} {T iT : Name} {us : List Level}
    (hc : c₀ = .ctorInfo cv nPc nF iT) (hs : cv.type.stripPis (nPc + nF) = some (bs, body))
    (hg : body.getAppFn = .const T us) {C : Name} (h : (ctorEntry C c₀).isSome = true) :
    C = T := by
  subst hc
  simp only [ctorEntry, hs, hg] at h
  by_cases hne : T = C
  · exact hne.symm
  · rw [ite_eq_right (by simpa using hne)] at h
    exact nomatch h

end ConLeche
