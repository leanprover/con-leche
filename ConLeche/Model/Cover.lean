module

public import ConLeche.Model.Env.EnvModelS

public section

/-!
# Coverage on values (task NOTERM, L6a; the old `LfpCover` over `EnvModelM`)

Charter item 2 ("the model needs only this least-fixed-point clause from each inductive").
`LfpCover m ex`: every stored inductive but `Quot` and the names in `ex` (a block being
installed: its formers are stored before its clause is recorded) is a member of a recorded
block (`EnvModelS.lfpBlocks`), and every recorded block's names are distinct, as many as its
members, its members' stored `all` lists them, and it owns its members' constructors
(`LfpOwn`).  The fold carries it beside the model (`Model/Fold.lean`); the uniform block
install consumes it (a nested block's outside containers are recorded blocks).

Coverage is model-free but for the recorded list: it reads the environment and
`m.lfpBlocks` only (`LfpCover.ofLfpBlocks`).  The old step shapes (`CoverRel`, `CoverTo`,
`CoverStep`, `CoverStepLeaf`, the funnel's `keepLfp`) are gone: on values a step's model is
any `EnvModelS` at its result, and the fold re-reads coverage at it (`LfpCover.ext`,
`LfpCover.cons`, `LfpCover.addLfp`).

`NatFacts` (moved here from `Model/Inductives/RunEnv.lean`) is the other model-free fact the
fold carries.
-/

namespace ConLeche.Model
open ConLeche.Verify
open ConLeche.Sem
open ConLeche (Env Name ConstantInfo)

universe w

variable {V : Type w} [SetTheory V]

/-! ## Constructor ownership

A container frame reads a recorded member's constructors off the
environment (`nestContainer`: the constructor names the member's stored
record lists, `IndCaps.ctors`, each looked up and kept when it concludes
in the member).  Ownership says that reading is the
block's own list: every stored constructor whose head is a recorded
member is one of that member's recorded constructors, in order, and a
member without constructors reads its recorded parameter count.  It is
stated at the environment's own context (`envCtx`), which the walk's
context reads (`nestContainer_ctx`). -/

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

/-- **A recorded block's constructor ownership** (`ContBlockOk.ctors`/
`noCtors`, at the environment's own context). -/
structure LfpOwn (env : Env) (D : LfpDatumS V) : Prop where
  ctors : ∀ c, c < D.k → ∃ nP' L, ConLeche.nestContainer (envCtx env) (D.member c)
      = some (nP', L) ∧
    L.length = D.nctors c ∧ ∀ j (hj : j < L.length),
      ∃ iT, env.find? (D.ctorName c j) = some (.ctorInfo L[j].1 nP' L[j].2 iT)
  noCtors : ∀ c, c < D.k → ∀ nP',
    ConLeche.nestContainer (envCtx env) (D.member c) = some (nP', []) →
    ∃ cv caps, env.find? (D.member c) = some (.indInfo cv caps) ∧ cv.levelParams.Nodup ∧
      D.nP = nP' ∧
      ∀ mm, mm < D.k → ∃ cvm capsm, env.find? (D.member mm) = some (.indInfo cvm capsm) ∧
        cvm.levelParams = cv.levelParams
  /-- every member's level parameters are distinct (the
  install's `checkConstantValF` checks it, as official's
  `check_duplicated_univ_params` does) -/
  lvlNodup : ∀ c, c < D.k → ∃ cv caps, env.find? (D.member c) = some (.indInfo cv caps) ∧
    cv.levelParams.Nodup
  /-- **every recorded constructor concludes in its member applied to its
  parameters and indices**: past its parameters and fields
  the stored type is the member at the constructor's own level
  parameters applied to `nPc + |ids c|`
  arguments — the constructor check (`SumCtorRun`), as
  official's (`check_constructors`, `is_valid_ind_app`: `nparams +
  nindices` arguments, `inductive.cpp`) -/
  ctorConcl : ∀ c, c < D.k → ∀ j, j < D.nctors c → ∃ cv nPc nF iT,
    env.find? (D.ctorName c j) = some (.ctorInfo cv nPc nF iT) ∧
    ∃ bs args, cv.type.stripPis (nPc + nF)
        = some (bs, Expr.mkAppN (.const (D.member c) (cv.levelParams.map .param)) args) ∧
      args.length = nPc + D.nIdx c
  /-- **a member's constructors have distinct names** (the block's check: the declared
  constructor names are distinct, `checkBlockInds`' `allCtors` nodup) -/
  ctorNames : ∀ c, c < D.k → ∀ j j', j < D.nctors c → j' < D.nctors c →
    D.ctorName c j = D.ctorName c j' → j = j'

omit [SetTheory V] in
/-- Ownership across a change of environment that keeps its members' and
constructors' lookups, and every member's constructor list. -/
theorem LfpOwn.monoOn {env env' : Env} {D : LfpDatumS V} (h : LfpOwn env D)
    (hm : ∀ c, c < D.k → env'.find? (D.member c) = env.find? (D.member c))
    (hC : ∀ c, c < D.k → ∀ j, j < D.nctors c → env'.find? (D.ctorName c j) = env.find? (D.ctorName c j))
    (hnc : ∀ c, c < D.k → ConLeche.nestContainer (envCtx env') (D.member c)
      = ConLeche.nestContainer (envCtx env) (D.member c)) : LfpOwn env' D where
  ctors := fun c hc => by
    obtain ⟨nP', L, hL, hlen, hj⟩ := h.ctors c hc
    exact ⟨nP', L, (hnc c hc).trans hL, hlen, fun j hjl =>
      let ⟨iT, h⟩ := hj j hjl; ⟨iT, (hC c hc j (hlen ▸ hjl)).trans h⟩⟩
  noCtors := fun c hc nP' hL => by
    obtain ⟨cv, caps, hf, hnd, hlen, hall⟩ := h.noCtors c hc nP' ((hnc c hc).symm.trans hL)
    refine ⟨cv, caps, (hm c hc).trans hf, hnd, hlen, fun mm hmm => ?_⟩
    obtain ⟨cvm, capsm, hfm, hl⟩ := hall mm hmm
    exact ⟨cvm, capsm, (hm mm hmm).trans hfm, hl⟩
  lvlNodup := fun c hc => by
    obtain ⟨cv, caps, hf, hnd⟩ := h.lvlNodup c hc
    exact ⟨cv, caps, (hm c hc).trans hf, hnd⟩
  ctorConcl := fun c hc j hj => by
    obtain ⟨cv, nPc, nF, iT, hf, hsh⟩ := h.ctorConcl c hc j hj
    exact ⟨cv, nPc, nF, iT, (hC c hc j hj).trans hf, hsh⟩
  ctorNames := h.ctorNames

omit [SetTheory V] in
/-- Ownership across an extension that keeps every lookup and every
recorded member's constructor list. -/
theorem LfpOwn.mono {env env' : Env} {D : LfpDatumS V} (h : LfpOwn env D)
    (hfwd : ∀ n ci, env.find? n = some ci → env'.find? n = some ci)
    (hnc : ∀ c, c < D.k → ConLeche.nestContainer (envCtx env') (D.member c)
      = ConLeche.nestContainer (envCtx env) (D.member c)) : LfpOwn env' D where
  ctors := fun c hc => by
    obtain ⟨nP', L, hL, hlen, hj⟩ := h.ctors c hc
    exact ⟨nP', L, (hnc c hc).trans hL, hlen, fun j hjl =>
      let ⟨iT, h⟩ := hj j hjl; ⟨iT, hfwd _ _ h⟩⟩
  noCtors := fun c hc nP' hL => by
    obtain ⟨cv, caps, hf, hnd, hlen, hall⟩ := h.noCtors c hc nP' ((hnc c hc).symm.trans hL)
    refine ⟨cv, caps, hfwd _ _ hf, hnd, hlen, fun mm hmm => ?_⟩
    obtain ⟨cvm, capsm, hfm, hl⟩ := hall mm hmm
    exact ⟨cvm, capsm, hfwd _ _ hfm, hl⟩
  lvlNodup := fun c hc => by
    obtain ⟨cv, caps, hf, hnd⟩ := h.lvlNodup c hc
    exact ⟨cv, caps, hfwd _ _ hf, hnd⟩
  ctorConcl := fun c hc j hj => by
    obtain ⟨cv, nPc, nF, iT, hf, hsh⟩ := h.ctorConcl c hc j hj
    exact ⟨cv, nPc, nF, iT, hfwd _ _ hf, hsh⟩
  ctorNames := h.ctorNames

/-! ### Constructor entries, computed -/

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

/-- The cons premise `hhead` at a constructor whose head is `T`. -/
theorem hhead_ctor {env : Env} {ex : List Name} {c₀ : ConstantInfo} {cv : ConstantVal}
    {nPc nF : Nat} {bs : List Expr} {body : Expr} {T iT₀ : Name}
    {us : List Level}
    (hc : c₀ = .ctorInfo cv nPc nF iT₀) (hs : cv.type.stripPis (nPc + nF) = some (bs, body))
    (hg : body.getAppFn = .const T us)
    (hT : T ∈ ex ∨ ∃ cv caps, env.find? T = some (.indInfo cv caps) ∧ caps.all = []) :
    ∀ cv nPc nF iT, c₀ = .ctorInfo cv nPc nF iT → ∀ C, (ctorEntry C c₀).isSome = true →
      C ∈ ex ∨ ∃ cv caps, env.find? C = some (.indInfo cv caps) ∧ caps.all = [] := by
  intro _ _ _ _ _ C h
  rw [ctorEntry_head hc hs hg h]
  exact hT

omit [SetTheory V] in
/-- **Ownership at a one-member block**, from its former, its stored
constructor entries and their lookups. -/
theorem lfpOwn_one {env : Env} {D : LfpDatumS V} {T : Name} {cv : ConstantVal}
    {caps : ConLeche.IndCaps} {cs : List (ConstantVal × Nat × Nat)}
    (hk : D.k = 1) (hm : D.member 0 = T) (hf : env.find? T = some (.indInfo cv caps))
    (hcs : caps.ctors.filterMap (ctorLook env.find? T) = cs)
    (hctors : ∃ nP' L, nestPick caps cs = some (nP', L) ∧ L.length = D.nctors 0 ∧
      ∀ j (hj : j < L.length), ∃ iT, env.find? (D.ctorName 0 j) = some (.ctorInfo L[j].1 nP' L[j].2 iT))
    (hno : ∀ nP', nestPick caps cs = some (nP', []) →
      cv.levelParams.Nodup ∧ D.nP = nP')
    (hnd : cv.levelParams.Nodup)
    (hconcl : ∀ nP' L, nestPick caps cs = some (nP', L) → ∀ j (hj : j < L.length),
      ∃ bs args, L[j].1.type.stripPis (nP' + L[j].2)
          = some (bs, Expr.mkAppN (.const T (L[j].1.levelParams.map .param)) args) ∧
        args.length = nP' + D.nIdx 0)
    (hnames : ∀ j j', j < D.nctors 0 → j' < D.nctors 0 → D.ctorName 0 j = D.ctorName 0 j' →
      j = j') : LfpOwn env D := by
  have hnc : ConLeche.nestContainer (envCtx env) T = nestPick caps cs := by
    rw [nestContainer_eq]
    show (match env.find? T with
      | some (.indInfo _ caps) => nestPick caps (caps.ctors.filterMap (ctorLook env.find? T))
      | _ => none) = _
    rw [hf]
    show nestPick caps (caps.ctors.filterMap (ctorLook env.find? T)) = _
    rw [hcs]
  refine ⟨fun c hc => ?_, fun c hc nP' hL => ?_, fun c hc => ?_, fun c hc j hj => ?_,
    fun c hc => ?_⟩
  rotate_right
  · obtain rfl : c = 0 := by omega
    exact hnames
  · obtain rfl : c = 0 := by omega
    rw [hm, hnc]; exact hctors
  · obtain rfl : c = 0 := by omega
    rw [hm, hnc] at hL
    obtain ⟨h1, h2⟩ := hno nP' hL
    refine ⟨cv, caps, by rw [hm]; exact hf, h1, h2, fun mm hmm => ?_⟩
    obtain rfl : mm = 0 := by omega
    exact ⟨cv, caps, by rw [hm]; exact hf, rfl⟩
  · obtain rfl : c = 0 := by omega
    exact ⟨cv, caps, by rw [hm]; exact hf, hnd⟩
  · obtain rfl : c = 0 := by omega
    obtain ⟨nP', L, hL, hlen, hfj⟩ := hctors
    have hjL : j < L.length := by rw [hlen]; exact hj
    obtain ⟨iT, hfj'⟩ := hfj j hjL
    refine ⟨L[j].1, nP', L[j].2, iT, hfj', ?_⟩
    rw [hm]
    exact hconcl nP' L hL j hjL

omit [SetTheory V] in
/-- **Ownership at a one-member block without constructors**, recorded
right after its former's cons. -/
theorem lfpOwn_former0 {env : Env} {c₀ : ConstantInfo}
    {cv : ConstantVal} {caps : ConLeche.IndCaps} (hc : c₀ = .indInfo cv caps)
    (hcn : caps.ctors = []) {D : LfpDatumS V} (hk : D.k = 1)
    (hm : D.member 0 = c₀.name) (hn : D.nctors 0 = 0) (hnd : cv.levelParams.Nodup)
    (hp : D.nP = caps.nparams) : LfpOwn ⟨c₀ :: env.consts, env.tables⟩ D := by
  subst hc
  refine lfpOwn_one (cs := []) hk hm (ConLeche.Env.find?_cons_self _ _) ?_
    ⟨caps.nparams, [], rfl, hn.symm, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    (fun nP' h => by
      obtain rfl : caps.nparams = nP' := by
        simp only [nestPick, Option.some.injEq, Prod.mk.injEq] at h; exact h.1
      exact ⟨hnd, hp⟩) hnd
    (fun nP' L h j hj => by
      simp only [nestPick, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact absurd hj (Nat.not_lt_zero j))
    (fun j _ hj _ _ => absurd hj (by omega))
  rw [hcn]; rfl

/-- **Coverage**, except at the names `ex`; with constructor ownership. -/
structure LfpCover {env : Env} (mp : EnvModelS V env) (ex : List Name) : Prop where
  cover : ∀ n cv caps, env.find? n = some (.indInfo cv caps) → n ∉ ex →
    n ≠ ConLeche.quotName → ∃ D ∈ mp.lfpBlocks, ∃ mm, mm < D.k ∧ D.member mm = n
  nodup : ∀ D ∈ mp.lfpBlocks, D.names.Nodup
  len : ∀ D ∈ mp.lfpBlocks, D.names.length = D.k
  all : ∀ D ∈ mp.lfpBlocks, ∀ mm, mm < D.k → ∀ cv caps,
    env.find? (D.member mm) = some (.indInfo cv caps) → caps.all = D.names
  /-- no recorded member is pending -/
  fresh : ∀ D ∈ mp.lfpBlocks, ∀ mm, mm < D.k → D.member mm ∉ ex
  /-- every recorded block owns its members' constructors -/
  own : ∀ D ∈ mp.lfpBlocks, LfpOwn env D
  /-- every recorded block's operator is as wide as its members (no
  instance components: official's nested→mutual encoding is never
  mirrored, charter item 4) — the positivity model's frame monotonicity
  covers the members only -/
  wid : ∀ D ∈ mp.lfpBlocks, D.N = D.k

/-- **Coverage reads the model only through its recorded list.** -/
theorem LfpCover.ofLfpBlocks {env : Env} {m m' : EnvModelS V env} {ex : List Name}
    (h : LfpCover m ex) (hL : m'.lfpBlocks = m.lfpBlocks) : LfpCover m' ex where
  cover n cv caps hf hn hq := by rw [hL]; exact h.cover n cv caps hf hn hq
  nodup D hD := h.nodup D (hL ▸ hD)
  len D hD := h.len D (hL ▸ hD)
  all D hD := h.all D (hL ▸ hD)
  fresh D hD := h.fresh D (hL ▸ hD)
  own D hD := h.own D (hL ▸ hD)
  wid D hD := h.wid D (hL ▸ hD)

/-- The empty environment is covered, at any model recording no block. -/
theorem lfpCover_empty {m : EnvModelS V Env.empty} (hL : m.lfpBlocks = []) : LfpCover m [] where
  cover := fun _ _ _ h => by
    rw [show Env.empty.find? _ = none from rfl] at h; exact nomatch h
  nodup := fun _ hD => by rw [hL] at hD; exact nomatch hD
  len := fun _ hD => by rw [hL] at hD; exact nomatch hD
  all := fun _ hD => by rw [hL] at hD; exact nomatch hD
  fresh := fun _ hD => by rw [hL] at hD; exact nomatch hD
  own := fun _ hD => by rw [hL] at hD; exact nomatch hD
  wid := fun _ hD => by rw [hL] at hD; exact nomatch hD

/-- A recorded member is stored as an inductive former. -/
theorem LfpCover.member_find {env : Env} {mp : EnvModelS V env} {D : LfpDatumS V}
    (hD : D ∈ mp.lfpBlocks) {mm : Nat} (hmm : mm < D.k) :
    ∃ cv caps, env.find? (D.member mm) = some (.indInfo cv caps) :=
  (mp.lfp_ok D hD).2.1.1 mm hmm

/-- A recorded member's former lists a non-empty block. -/
theorem LfpCover.all_ne {env : Env} {mp : EnvModelS V env} {ex : List Name}
    (h : LfpCover mp ex) {D : LfpDatumS V} (hD : D ∈ mp.lfpBlocks) {mm : Nat} (hmm : mm < D.k)
    {cv : ConstantVal} {caps : ConLeche.IndCaps}
    (hf : env.find? (D.member mm) = some (.indInfo cv caps)) : caps.all ≠ [] := by
  rw [h.all D hD mm hmm cv caps hf]
  intro h0
  have := h.len D hD
  rw [h0] at this
  simp at this
  omega

/-- **Transport** across an extension of the environment: every lookup
kept, the recorded list kept, the new inductives exempt, the exemption
list growing only by names fresh below, and every stored name's
constructor list kept. -/
theorem LfpCover.ext {env env' : Env} {mp : EnvModelS V env}
    {mp' : EnvModelS V env'} {ex ex' : List Name} (h : LfpCover mp ex)
    (hL : mp'.lfpBlocks = mp.lfpBlocks)
    (hfwd : ∀ n ci, env.find? n = some ci → env'.find? n = some ci)
    (hback : ∀ n cv caps, env'.find? n = some (.indInfo cv caps) → n ∉ ex' →
      n ≠ ConLeche.quotName → env.find? n = some (.indInfo cv caps) ∧ n ∉ ex)
    (hex' : ∀ n ∈ ex', n ∈ ex ∨ env.find? n = none)
    (hnc : ∀ C, (env.find? C).isSome = true → C ∉ ex →
      (∀ cv caps, env.find? C = some (.indInfo cv caps) → caps.all ≠ []) →
      ConLeche.nestContainer (envCtx env') C = ConLeche.nestContainer (envCtx env) C) :
    LfpCover mp' ex' where
  cover := fun n cv caps hf hn hq => by
    obtain ⟨hf0, hn0⟩ := hback n cv caps hf hn hq
    rw [hL]; exact h.cover n cv caps hf0 hn0 hq
  nodup := fun D hD => h.nodup D (hL ▸ hD)
  len := fun D hD => h.len D (hL ▸ hD)
  all := fun D hD mm hmm cv caps hf => by
    rw [hL] at hD
    obtain ⟨cv0, caps0, hf0⟩ := LfpCover.member_find hD hmm
    rw [hfwd _ _ hf0] at hf
    injection hf with hf
    injection hf with _ hcaps
    subst hcaps
    exact h.all D hD mm hmm _ _ hf0
  fresh := fun D hD mm hmm hin => by
    rw [hL] at hD
    rcases hex' _ hin with h' | h'
    · exact h.fresh D hD mm hmm h'
    · obtain ⟨cv0, caps0, hf0⟩ := LfpCover.member_find hD hmm
      rw [hf0] at h'; exact nomatch h'
  own := fun D hD => by
    rw [hL] at hD
    refine (h.own D hD).mono hfwd fun c hc => hnc _ ?_ (h.fresh D hD c hc)
      (fun cv caps hf => h.all_ne hD hc hf)
    obtain ⟨cv0, caps0, hf0⟩ := LfpCover.member_find hD hc
    rw [hf0]; rfl
  wid := fun D hD => h.wid D (hL ▸ hD)

/-- **A fresh cons** keeping the recorded list: the exemption list may
grow by the new name, the new constant, if an inductive, is `Quot` or
exempt, and, if a constructor, its head is pending or a former with an
empty `all` (`Quot.mk`'s `Quot`). -/
theorem LfpCover.cons {env : Env} {mp : EnvModelS V env} {c₀ : ConstantInfo}
    {mp' : EnvModelS V ⟨c₀ :: env.consts, env.tables⟩} {ex ex' : List Name} (h : LfpCover mp ex)
    (hfresh : env.find? c₀.name = none) (hL : mp'.lfpBlocks = mp.lfpBlocks)
    (hex : ∀ n ∈ ex, n ∈ ex')
    (hni : ∀ cv caps, c₀ = .indInfo cv caps → c₀.name = ConLeche.quotName ∨ c₀.name ∈ ex')
    (hex' : ∀ n ∈ ex', n ∈ ex ∨ n = c₀.name)
    (hhead : ∀ cv nPc nF iT, c₀ = .ctorInfo cv nPc nF iT → ∀ C, (ctorEntry C c₀).isSome = true →
      C ∈ ex ∨ ∃ cv caps, env.find? C = some (.indInfo cv caps) ∧ caps.all = []) :
    LfpCover mp' ex' := by
  refine h.ext hL (fun _ _ hf => ConLeche.Env.find?_cons_of_fresh hfresh hf) ?_ ?_ ?_
  · intro n cv caps hf hn hq
    rw [ConLeche.Env.find?_cons] at hf
    split at hf
    · rename_i heq
      have hnm : c₀.name = n := by simpa using heq
      rcases hni cv caps (Option.some.inj hf) with h' | h'
      · exact absurd (hnm ▸ h') hq
      · exact absurd (hnm ▸ h') hn
    · exact ⟨hf, fun h' => hn (hex n h')⟩
  · intro n hn
    rcases hex' n hn with h' | rfl
    · exact Or.inl h'
    · exact Or.inr hfresh
  · intro C hC hCex hall
    refine nestContainer_cons hfresh hC ?_
    cases hent : ctorEntry C c₀ with
    | none => rfl
    | some _ =>
      obtain ⟨cv, nPc, nF, iT, hc0⟩ : ∃ cv nPc nF iT, c₀ = .ctorInfo cv nPc nF iT := by
        cases c₀ with
        | ctorInfo cv a b iT => exact ⟨cv, a, b, iT, rfl⟩
        | _ => simp [ctorEntry] at hent
      rcases hhead cv nPc nF iT hc0 C (by rw [hent]; rfl) with h' | ⟨cv, caps, hf, hnil⟩
      · exact absurd h' hCex
      · exact absurd hnil (hall cv caps hf)

/-- **The block's record** (`EnvModelS.addLfp`, `declBlock`'s step at
its constructors' environment): the block's members leave the
exemption list, given its names distinct, one per member, listed as
their formers' `all`, and its constructors owned. -/
theorem LfpCover.addLfp {env : Env} {mp : EnvModelS V env} {ex : List Name}
    (h : LfpCover mp ex) (D : LfpDatumS V) (hok : LfpOkS env mp.M D)
    (hnd : D.names.Nodup) (hlen : D.names.length = D.k)
    (hall : ∀ mm, mm < D.k → ∀ cv caps,
      env.find? (D.member mm) = some (.indInfo cv caps) → caps.all = D.names)
    (hown : LfpOwn env D) (hwid : D.N = D.k := by rfl) :
    LfpCover (mp.addLfp D hok) (ex.filter (· ∉ D.names)) where
  cover := fun n cv caps hf hn hq => by
    by_cases hD : n ∈ D.names
    · obtain ⟨mm, hmm, rfl⟩ := List.getElem_of_mem hD
      refine ⟨D, List.mem_cons_self, mm, hlen ▸ hmm, ?_⟩
      simp [LfpDatumS.member, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmm]
    · have hn0 : n ∉ ex := fun h' => hn (List.mem_filter.mpr ⟨h', by simpa using hD⟩)
      obtain ⟨D', hD', rest⟩ := h.cover n cv caps hf hn0 hq
      exact ⟨D', List.mem_cons_of_mem _ hD', rest⟩
  nodup := fun D' hD' => by
    rcases List.mem_cons.mp hD' with rfl | h'
    · exact hnd
    · exact h.nodup D' h'
  len := fun D' hD' => by
    rcases List.mem_cons.mp hD' with rfl | h'
    · exact hlen
    · exact h.len D' h'
  all := fun D' hD' => by
    rcases List.mem_cons.mp hD' with rfl | h'
    · exact hall
    · exact h.all D' h'
  fresh := fun D' hD' mm hmm hin => by
    rcases List.mem_cons.mp hD' with rfl | h'
    · have hmem : D'.member mm ∈ D'.names := by
        simp only [LfpDatumS.member, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (hlen ▸ hmm : mm < D'.names.length), Option.getD_some]
        exact List.getElem_mem _
      exact (List.mem_filter.mp hin).2 |> fun h2 => by simp [hmem] at h2
    · exact h.fresh D' h' mm hmm (List.mem_filter.mp hin).1
  own := fun D' hD' => by
    rcases List.mem_cons.mp hD' with rfl | h'
    · exact hown
    · exact h.own D' h'
  wid := fun D' hD' => by
    rcases List.mem_cons.mp hD' with rfl | h'
    · exact hwid
    · exact h.wid D' h'

/-- `LfpCover.addLfp` at a named result list. -/
theorem LfpCover.addLfp_to {env : Env} {mp : EnvModelS V env} {ex ex'' : List Name}
    (h : LfpCover mp ex) (D : LfpDatumS V) (hok : LfpOkS env mp.M D)
    (hnd : D.names.Nodup) (hlen : D.names.length = D.k)
    (hall : ∀ mm, mm < D.k → ∀ cv caps,
      env.find? (D.member mm) = some (.indInfo cv caps) → caps.all = D.names)
    (hown : LfpOwn env D)
    (hex : ex.filter (· ∉ D.names) = ex'') (hwid : D.N = D.k := by rfl) :
    LfpCover (mp.addLfp D hok) ex'' :=
  hex ▸ h.addLfp D hok hnd hlen hall hown hwid

/-- A one-member block's record empties the exemption list its former's
cons opened. -/
theorem filter_not_mem_self (n : Name) : [n].filter (· ∉ [n]) = [] := by
  simp

/-- A one-member block's names are distinct. -/
theorem nodup_one (n : Name) : [n].Nodup := by simp

omit [SetTheory V] in
/-- `LfpCover.addLfp`'s `all` premise at a one-member block: its former's
stored `all`. -/
theorem lfpAll_one {env' : Env} {D : LfpDatumS V} {n : Name} {c : ConstantInfo} (hk : D.k = 1)
    (hm : D.member 0 = n) (hf0 : env'.find? n = some c)
    (hc : ∀ cv caps, c = .indInfo cv caps → caps.all = D.names) :
    ∀ mm, mm < D.k → ∀ cv caps,
      env'.find? (D.member mm) = some (.indInfo cv caps) → caps.all = D.names := by
  intro mm hmm cv caps hf
  obtain rfl : mm = 0 := by omega
  rw [hm, hf0] at hf
  exact hc cv caps (Option.some.inj hf)

/-! ## `Nat`'s block, stored at once -/

/-- **What a run needs of an environment to be read at its extensions** (moved from
`Model/Inductives/RunEnv.lean`): `Nat`'s three names are stored together or not at all. -/
structure NatFacts (env : Env) : Prop where
  trio : (env.find? ConLeche.natName).isSome = true ∨
      (env.find? ConLeche.natZeroName).isSome = true ∨
      (env.find? ConLeche.natSuccName).isSome = true →
    (env.find? ConLeche.natName).isSome = true ∧
      (env.find? ConLeche.natZeroName).isSome = true ∧
      (env.find? ConLeche.natSuccName).isSome = true

omit [SetTheory V] in
/-- An unreserved name is none of `Nat`'s block's three. -/
theorem nat_names_of_unreserved {n : Name} (h : ConLeche.reservedBasisNames.contains n = false) :
    n ≠ ConLeche.natName ∧ n ≠ ConLeche.natZeroName ∧ n ≠ ConLeche.natSuccName := by
  refine ⟨?_, ?_, ?_⟩ <;> (rintro rfl; revert h; decide)

omit [SetTheory V] in
/-- New constants named none of `Nat`'s block's names. -/
theorem NatFacts.append {env env₂ : Env} {new : List ConstantInfo} (hN : NatFacts env)
    (hnew : env₂.consts = new ++ env.consts)
    (hres : ∀ c ∈ new, c.name ≠ ConLeche.natName ∧ c.name ≠ ConLeche.natZeroName ∧
      c.name ≠ ConLeche.natSuccName) : NatFacts env₂ := by
  have hf : ∀ n, (∀ c ∈ new, c.name ≠ n) → env₂.find? n = env.find? n := by
    intro n hn
    show env₂.consts.find? (·.name == n) = _
    rw [hnew, List.find?_append]
    rw [List.find?_eq_none.mpr (fun c hc => by
      intro he
      exact hn c hc (by simpa using he))]
    rfl
  have h₁ := hf ConLeche.natName fun c hc => (hres c hc).1
  have h₂ := hf ConLeche.natZeroName fun c hc => (hres c hc).2.1
  have h₃ := hf ConLeche.natSuccName fun c hc => (hres c hc).2.2
  exact ⟨by rw [h₁, h₂, h₃]; exact hN.trio⟩

end ConLeche.Model
