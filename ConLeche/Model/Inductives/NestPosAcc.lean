module

public import ConLeche.Semantics.Inductives.OpenTele
public import ConLeche.Model.Env.LfpAcc

public section

/-!
# Accessibility in the holes from the positivity walk, on values (task NOTERM, L5 Nest)

The value form of `NestPosAcc.lean`'s vocabulary (what the positivity derivation's induction,
`PosDerivAcc.posD_acc`, states) and of the producer side of (W) (`BlockAccRun`,
`LfpAcc.fitAcc_holeOp`), over level-indexed frames (`Semantics/Inductives/HoleAcc.lean`):

* **the readings** are `evalF M φ e = fun σ => eval M φ σ ρ₀ e`; the walk opens a binder at
  level `d` with `instantiate1 (.fvar d A)`, so a Π's reading is `piF d` of its domain's and its
  opened body's (`evalF_forallE`);
* **the admissible items** (`HoleQ`) are LEVELS: member `t`'s hole at `nP + t` at its index
  count, frame `j`'s hole at `hiAt 0 + j` at its arity — no depth, no shift;
* **the positions a bound may read** (`MentP`): a level the walk's output mentions that is no
  hole, or a parameter;
* **the relation** (`HoleRelA`): frames of a domain `P`, agreeing off the hole levels,
  symmetric, left-reflexive, point-free at a `Type`-valued block; `HoleRelA.underBoth` one
  binder down;
* **a field's conclusion** (`AccConcl`) and **a telescope's** (`PiAccThen`, over the opened
  domains `openDomE`, `Semantics/Inductives/OpenTele.lean`); `teleAccF_of_piAccThen` turns the telescope's into `TeleAccF`;
* **the top**: `holeRelAS_top` — the datum's accessibility relation (`LfpDatum.accRel`) on the
  crest frames (`liftRel … []`) is a hole relation of the walk's root context;
* **the producer** `fitAcc_of_teleAccF`: per constructor a `TeleAccF` along that relation, with
  uniform bounds and ordinary domains (`TMent`), gives `LfpClause.fitAcc`'s obligation
  (`BlockData.lfpClause`'s `hfitAcc`) through `LfpDatum.fitAcc_holes`.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS TeleEq)
open ConLeche.SetTheory (InTupleSpace)
open ConLeche (Env Expr Name NestCtx NestHole ρ₀)

universe w

variable {V : Type w} [SetTheory V]

/-! ## Readings -/

/-- **The reading of a walked term** at a frame. -/
@[expose] noncomputable def evalF (M : Name → List Nat → V) (φ : Name → Nat) (e : Expr) :
    (Nat → V) → V :=
  fun σ => eval M φ σ ρ₀ e

@[fo_def] theorem _root_.ConLeche.Sem.DefFrame.patch_apply {k d : Nat}
    {Xs : (Fin k → V) → Fin d → V} (hXs : ∀ i : Fin d, DefFun k fun env => Xs env i)
    (tail : Nat → V) :
    DefFrame k fun env => patch d (Xs env) tail :=
  ⟨fun l => by
    by_cases hl : l < d
    · exact (hXs ⟨l, hl⟩).congr fun env => by simp [patch, hl]
    · exact (DefFun.const (tail l)).congr fun env => by simp [patch, hl]⟩

/-- **The reading of any expression is a definable bound** at every depth `d`. -/
theorem defBound_evalF {M : Name → List Nat → V} {φ : Name → Nat} (d : Nat) (e : Expr) :
    DefBound d (evalF M φ e) := fun tail =>
  DefFun.eval_frame M φ e
    (DefFrame.patch_apply (fun i => DefFun.proj i) tail) DefFrame.ρ₀_const

/-- **A Π opened at level `d`** reads as `piF d` of its domain and its opened body. -/
theorem evalF_forallE {M : Name → List Nat → V} {φ : Name → Nat} {A B : Expr} {d : Nat}
    (hB : Expr.fvarsBelow d B) :
    evalF M φ (.forallE A B) = piF d (evalF M φ A) (evalF M φ (B.instantiate1 (.fvar d A))) := by
  funext σ
  have hS : HasSigmaPairs (evalF M φ A σ) fun x =>
      evalF M φ (B.instantiate1 (.fvar d A)) (setF σ d x) :=
    hasSigmaPairs_of_defFun1
      ((defBound_evalF (M := M) (φ := φ) (d + 1) _).defFun1_setF σ (by omega))
  rw [piF_eq hS]
  simp only [evalF, eval_forallE]
  exact piV_ext rfl fun x _ => (eval_open hB x ρ₀).symm

/-- **The crest frame is the constructor frame before the fields** (`LfpCtorReads`'s
`crestVal`, at parameter and hole lists of their lengths). -/
theorem crestVal_eq_blockFrame {nP k : Nat} {ps hs : List V} (hp : ps.length = nP)
    (hh : hs.length = k) : crestVal ps hs = blockFrame nP k ps hs [] := by
  funext l
  unfold crestVal blockFrame
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD]
  by_cases h1 : l < nP
  · simp only [h1, ↓reduceIte]
    rw [List.getElem?_append_left (by omega)]
  · by_cases h2 : l < nP + k
    · simp only [h1, h2, ↓reduceIte]
      rw [List.getElem?_append_right (by omega), hp]
    · simp only [h1, h2, ↓reduceIte]
      rw [List.getElem?_eq_none (by simp; omega)]
      simp

/-! ## Items and positions -/

/-- **The admissible items**, by level: a member hole at its index count, or a frame's hole at
its arity. -/
@[expose] def HoleQ (ctx : NestCtx) (prog : List NestHole) : Nat → Nat → Prop :=
  fun i n =>
    (∃ t, t < ctx.names.length ∧ i = ctx.nP + t ∧ n = ctx.nIdxs.getD t 0) ∨
    (∃ (j : Nat) (hk : NestHole), prog.reverse[j]? = some hk ∧ i = ctx.hiAt 0 + j ∧
      n = hk.nIdx)

/-- Every admissible item is a hole level. -/
theorem holeQS_lt {ctx : NestCtx} {prog : List NestHole} {i n : Nat} (h : HoleQ ctx prog i n) :
    ctx.nP ≤ i ∧ i < ctx.hiAt prog.length := by
  rcases h with ⟨t, ht, rfl, -⟩ | ⟨j, hk, hj, rfl, -⟩
  · simp only [NestCtx.hiAt]; omega
  · have := (List.getElem?_eq_some_iff.mp hj).1
    simp only [List.length_reverse] at this
    simp only [NestCtx.hiAt]; omega

/-- **The admissible items have a finite listing witness** (`FinQ`). -/
theorem finQ_holeQ (ctx : NestCtx) (prog : List NestHole) : FinQ (HoleQ ctx prog) := by
  refine ⟨((List.range ctx.names.length).map fun t => (ctx.nP + t, ctx.nIdxs.getD t 0)) ++
      (List.range prog.length).map (fun j =>
        (ctx.hiAt 0 + j, (prog.reverse.getD j default).nIdx)), fun i n => ?_⟩
  simp only [HoleQ, List.mem_append, List.mem_map, List.mem_range]
  constructor
  · rintro (⟨t, ht, rfl, rfl⟩ | ⟨j, hk, hj, rfl, rfl⟩)
    · exact Or.inl ⟨t, ht, rfl⟩
    · have hlt : j < prog.reverse.length := (List.getElem?_eq_some_iff.mp hj).1
      have hget : prog.reverse.getD j default = hk := by
        rw [List.getD_eq_getElem?_getD, hj]; rfl
      rw [List.length_reverse] at hlt
      exact Or.inr ⟨j, hlt, by rw [hget]⟩
  · rintro (⟨t, ht, heq⟩ | ⟨j, hj, heq⟩)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact Or.inl ⟨t, ht, rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have hlt : j < prog.reverse.length := by simpa using hj
      refine Or.inr ⟨j, prog.reverse[j], List.getElem?_eq_getElem hlt, rfl, ?_⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl

/-- **The levels a bound may read**: a level the output `nf` mentions that is no hole of
`[lo, hi)`, or a parameter (below `lo`). -/
@[expose] def MentP (lo hi : Nat) (nf : Expr) : Nat → Prop :=
  fun l => (nf.nestOcc [] l (l + 1) = true ∧ ¬ (lo ≤ l ∧ l < hi)) ∨ l < lo

/-! ## The relation -/

/-- Lifting `R.Def d₁` together with `empty` above `d₁` to any `d₂ ≥ d₁`. -/
theorem def_lift_emptyAbove {d₁ d₂ : Nat} {R : FrameRel V} (hle : d₁ ≤ d₂)
    (hdef : R.Def d₁) (hemp : ∀ σ σ', R σ σ' → ∀ j, d₁ ≤ j → σ j = empty) :
    R.Def d₂ ∧ ∀ σ σ', R σ σ' → ∀ j, d₂ ≤ j → σ j = empty := by
  refine ⟨⟨fun σ σ' hr j hj => hdef.1 σ σ' hr j (by omega), fun tail => ?_⟩,
    fun σ σ' hr j hj => hemp σ σ' hr j (by omega)⟩
  let emptyTail : Nat → V := fun _ => empty
  by_cases htail : ∀ j, d₂ ≤ j → tail j = empty
  · have hsub : DefRelCtx fun p : (Fin d₂ → V) × (Fin d₂ → V) =>
        (∀ j : Fin d₂, d₁ ≤ j.val → p.1 j = empty ∧ p.2 j = empty) ∧
        R (patch d₁ (fun i : Fin d₁ => p.1 ⟨i.val, by omega⟩) emptyTail)
          (patch d₁ (fun i : Fin d₁ => p.2 ⟨i.val, by omega⟩) emptyTail) := by
      have hR1 : DefRel (d₂ + d₂) fun v =>
          R (patch d₁ (fun i : Fin d₁ => (ftake v) ⟨i.val, by omega⟩) emptyTail)
            (patch d₁ (fun i : Fin d₁ => (fdrop v) ⟨i.val, by omega⟩) emptyTail) :=
        DefRelCtx.comp (α := (Fin d₁ → V) × (Fin d₁ → V)) (hdef.2 emptyTail)
          (T := fun v => (fun i : Fin d₁ => (ftake v) ⟨i.val, by omega⟩,
                          fun i : Fin d₁ => (fdrop v) ⟨i.val, by omega⟩))
          (fun idx => by fo_def)
      have hE : DefRel (V := V) (d₂ + d₂) fun v =>
          ∀ j : Fin d₂, d₁ ≤ j.val → (ftake v) j = empty ∧ (fdrop v) j = empty := by
        refine DefRel.finForall fun j => ?_
        by_cases hj : d₁ ≤ j.val
        · exact (by fo_def : DefRel (V := V) (d₂ + d₂) fun v =>
            d₁ ≤ j.val → (ftake v) j = empty ∧ (fdrop v) j = empty)
        · exact (by fo_def : DefRel (V := V) (d₂ + d₂) fun v =>
            d₁ ≤ j.val → (ftake v) j = empty ∧ (fdrop v) j = empty)
      fo_def [hE, hR1]
    refine hsub.congr fun p => ?_
    have heq : ∀ (xs : Fin d₂ → V),
        (∀ j : Fin d₂, d₁ ≤ j.val → xs j = empty) →
        patch d₂ xs tail = patch d₁ (fun i : Fin d₁ => xs ⟨i.val, by omega⟩) emptyTail := by
      intro xs hxs; funext l
      by_cases hl1 : l < d₁
      · simp [patch, hl1, Nat.lt_of_lt_of_le hl1 hle]
      · by_cases hl2 : l < d₂
        · simp [patch, hl1, hl2, hxs ⟨l, hl2⟩ (Nat.le_of_not_lt hl1), emptyTail]
        · simp [patch, hl1, hl2, htail l (Nat.le_of_not_lt hl2), emptyTail]
    constructor
    · rintro ⟨h1, hR⟩
      rw [heq p.1 (fun j hj => (h1 j hj).1), heq p.2 (fun j hj => (h1 j hj).2)]
      exact hR
    · intro hR
      have h1 : ∀ j : Fin d₂, d₁ ≤ j.val → p.1 j = empty ∧ p.2 j = empty := by
        intro j hj
        have h1j : patch d₂ p.1 tail j.val = empty := hemp _ _ hR j.val hj
        have h2j : patch d₂ p.2 tail j.val = empty := by
          rw [← hdef.1 _ _ hR j.val hj]; exact h1j
        simp only [patch, j.isLt, ↓reduceDIte] at h1j h2j
        exact ⟨h1j, h2j⟩
      rw [heq p.1 (fun j hj => (h1 j hj).1), heq p.2 (fun j hj => (h1 j hj).2)] at hR
      exact ⟨h1, hR⟩
  · refine (by fo_def : DefRelCtx fun _ : (Fin d₂ → V) × (Fin d₂ → V) => False).congr fun p =>
      ⟨False.elim, fun hR => htail fun j hj => ?_⟩
    have := hemp _ _ hR j (by omega)
    simpa [patch, Nat.not_lt_of_ge hj] using this

/-- **The hole relation for accessibility** under the frames `prog`, its frames in `P`. -/
structure HoleRelA (w : Nat) (ctx : NestCtx) (prog : List NestHole) (P : (Nat → V) → Prop)
    (R : FrameRel V) : Prop where
  dom : ∀ σ σ', R σ σ' → P σ ∧ P σ'
  agree : R.AgreesOff (fun l => ctx.nP ≤ l ∧ l < ctx.hiAt prog.length)
  /-- right-reflexive -/
  rrefl : ∀ σ σ', R σ σ' → R σ' σ'
  ptFree : w ≠ 0 → PtFreeOnF (HoleQ ctx prog) R
  /-- left-reflexive -/
  lrefl : ∀ σ σ₀, R σ σ₀ → R σ σ
  ptHit : R.PtHitStable (HoleQ ctx prog)
  defRel : ∃ dep, R.Def dep ∧ ∀ σ σ', R σ σ' → ∀ j, dep ≤ j → σ j = empty

/-- The frames under a binder at level `d` of domain `A`, from frames in `P`. -/
@[expose] def underDom (P : (Nat → V) → Prop) (d : Nat) (A : (Nat → V) → V) :
    (Nat → V) → Prop :=
  fun τ => ∃ σ x, τ = setF σ d x ∧ P σ ∧ x ∈ˢ A σ

/-- **Under a binder** past the holes: the relation one level deeper. -/
theorem HoleRelA.underBoth {w : Nat} {ctx : NestCtx} {prog : List NestHole}
    {P : (Nat → V) → Prop} {R : FrameRel V} (h : HoleRelA w ctx prog P R) {d : Nat}
    (hd : ctx.hiAt prog.length ≤ d) (A : (Nat → V) → V)
    (hAdef : ∀ dep, DefBound dep A)
    (hRd : ∀ σ σ', R σ σ' → R (setF σ d empty) (setF σ' d empty))
    (hAd : ∀ σ, A (setF σ d empty) = A σ) :
    HoleRelA w ctx prog (underDom P d A) (R.underBoth d A) where
  dom := by
    rintro _ _ ⟨x, σ, σ', rfl, rfl, hR, hx, hx'⟩
    exact ⟨⟨σ, x, rfl, (h.dom σ σ' hR).1, hx⟩, ⟨σ', x, rfl, (h.dom σ σ' hR).2, hx'⟩⟩
  agree := h.agree.underBoth d A
  rrefl := by
    rintro _ _ ⟨x, σ, σ', rfl, rfl, hR, -, hx'⟩
    exact ⟨x, σ', σ', rfl, rfl, h.rrefl σ σ' hR, hx', hx'⟩
  ptFree hw := (h.ptFree hw).underBoth (fun i n hq => by have := holeQS_lt hq; omega) A
  lrefl := by
    rintro _ _ ⟨x, σ, σ', rfl, rfl, hR, hx, -⟩
    exact ⟨x, σ, σ, rfl, rfl, h.lrefl σ σ' hR, hx, hx⟩
  ptHit := h.ptHit.underBoth (fun i n hq => by have := holeQS_lt hq; omega) A
  defRel := by
    obtain ⟨dep, hdef, hemp⟩ := h.defRel
    let M := max dep d
    obtain ⟨hdefM, hempM⟩ := def_lift_emptyAbove (Nat.le_max_left dep d) hdef hemp
    refine ⟨max M (d + 1), hdefM.underBoth (Nat.le_max_right dep d) (hAdef M) hRd hAd, ?_⟩
    rintro _ _ ⟨x, σ, σ', rfl, rfl, hR, -, -⟩ j hj
    have hne : j ≠ d := by omega
    simp only [setF, hne, ↓reduceIte]
    exact hempM σ σ' hR j (by omega)

/-- **A hole relation restricted to the pairs whose frames both pass a test.** -/
theorem HoleRelA.restrict {w : Nat} {ctx : NestCtx} {prog : List NestHole}
    {P : (Nat → V) → Prop} {R : FrameRel V} (h : HoleRelA w ctx prog P R)
    (T : (Nat → V) → Prop)
    (hT : ∀ dep (tail : Nat → V), DefRel dep fun xs => T (patch dep xs tail)) :
    HoleRelA w ctx prog P (fun σ σ' => R σ σ' ∧ T σ ∧ T σ') where
  dom σ σ' hr := h.dom σ σ' hr.1
  agree σ σ' hr := h.agree σ σ' hr.1
  rrefl σ σ' hr := ⟨h.rrefl σ σ' hr.1, hr.2.2, hr.2.2⟩
  ptFree hw σ σ₀ hr := h.ptFree hw σ σ₀ hr.1
  lrefl σ σ₀ hr := ⟨h.lrefl σ σ₀ hr.1, hr.2.1, hr.2.1⟩
  ptHit := h.ptHit.anti fun _ _ hr => hr.1
  defRel :=
    let ⟨dep, hdef, hemp⟩ := h.defRel
    ⟨dep, hdef.restrict (hT dep), fun σ σ' hr => hemp σ σ' hr.1⟩

/-! ## What a field and a telescope prove -/

/-- **What a field proves of its reading** `a` (the walk's input `e`, its output `nf`): the
point's stability, and accessibility with a definable bound of the level reading only the levels
`MentP` of the output. -/
@[expose] def AccConcl (w : Nat) (ctx : NestCtx) (prog : List NestHole) (nf : Expr)
    (R : FrameRel V) (a : (Nat → V) → V) : Prop :=
  (w ≠ 0 → PtOnF R a) ∧ ∃ A, AccOnF w (HoleQ ctx prog) R A a ∧ SizeOnF w R A ∧
    InvOnF (MentP ctx.nP (ctx.hiAt prog.length) nf) A ∧ ∀ dep, DefBound dep A

/-- **The first `n` domains of a telescope accessible**, each under the earlier ones (opened at
levels `d, d + 1, …`), with a definable bound reading only the levels its walk output (`nds`)
mentions, and `Qf` of the relation and the opened rest below them. -/
@[expose] def PiAccThen (M : Name → List Nat → V) (φ : Name → Nat) (w : Nat) (ctx : NestCtx)
    (prog : List NestHole) (Qf : FrameRel V → Expr → Prop) :
    Nat → Nat → List Expr → FrameRel V → Expr → Prop
  | 0, _, _, R, r => Qf R r
  | n + 1, d, nd :: nds, R, .forallE A B =>
    (∃ Af, AccOnF w (HoleQ ctx prog) R Af (evalF M φ A) ∧ SizeOnF w R Af ∧
      InvOnF (MentP ctx.nP (ctx.hiAt prog.length) nd) Af ∧ ∀ dep, DefBound dep Af) ∧
      PiAccThen M φ w ctx prog Qf n (d + 1) nds (R.underBoth d (evalF M φ A))
        (B.instantiate1 (.fvar d A))
  | _ + 1, _, _, _, _ => False

/-- The opened rest after `n` fields. -/
@[expose] def openRestE : Expr → Nat → Nat → Expr
  | e, _, 0 => e
  | .forallE A B, d, n + 1 => openRestE (B.instantiate1 (.fvar d A)) (d + 1) n
  | e, _, _ + 1 => e

/-- **The walked telescope's accessibility is `TeleAccF`** (the old `teleAccP_of_piAccThen`,
without the move onto other fields: the walked crest's opened domains ARE the fields), its
domains small where the walk says so (`hsm`, the fields' sizes); one definable bound per field,
reading only its output's mentioned levels; `Qf` below the fields. -/
theorem teleAccF_of_piAccThen {M : Name → List Nat → V} {φ : Name → Nat} {w : Nat}
    {ctx : NestCtx} {prog : List NestHole} {Qf : FrameRel V → Expr → Prop} (e₀ : Expr)
    (base : Nat) :
    ∀ (n l : Nat) (e : Expr) (nds : List Expr) (R : FrameRel V),
      (∀ m, openDomE e (base + l) m = openDomE e₀ base (l + m)) →
      (∀ m, m < n → ∀ σ σ₀, underTeleF (fun l => evalF M φ (openDomE e₀ base l)) base l m R
        σ σ₀ → SmallAt w (evalF M φ (openDomE e₀ base (l + m)) σ)) →
      PiAccThen M φ w ctx prog Qf n (base + l) nds R e →
      ∃ Af : Nat → (Nat → V) → V,
        TeleAccF w Af (HoleQ ctx prog) (fun l => evalF M φ (openDomE e₀ base l)) base l n R ∧
        (∀ (i : Nat) (nd : Expr), i < n → nds[i]? = some nd →
          InvOnF (MentP ctx.nP (ctx.hiAt prog.length) nd) (Af (l + i))) ∧
        (∀ i dep, DefBound dep (Af i)) ∧
        Qf (underTeleF (fun l => evalF M φ (openDomE e₀ base l)) base l n R)
          (openRestE e (base + l) n)
  | 0, l, e, nds, R, _, _, hP => ⟨fun _ _ => empty, trivial, fun _ _ h => absurd h (by omega),
      fun _ dep => DefBound.const dep empty, by exact hP⟩
  | n + 1, l, .forallE A B, nd :: nds, R, he, hsm, ⟨⟨Af0, hacc, hsz, hinv, hdef0⟩, hP⟩ => by
    have hA : openDomE e₀ base l = A := by
      have := he 0; simp only [openDomE, Nat.add_zero] at this; exact this.symm
    have he' : ∀ m, openDomE (B.instantiate1 (.fvar (base + l) A)) (base + (l + 1)) m =
        openDomE e₀ base (l + 1 + m) := by
      intro m
      have := he (m + 1)
      simp only [openDomE] at this
      rw [show base + (l + 1) = base + l + 1 by omega, this,
        show l + (m + 1) = l + 1 + m by omega]
    have hsm' : ∀ m, m < n → ∀ σ σ₀, underTeleF (fun l => evalF M φ (openDomE e₀ base l)) base
        (l + 1) m (R.underBoth (base + l) (evalF M φ A)) σ σ₀ →
        SmallAt w (evalF M φ (openDomE e₀ base (l + 1 + m)) σ) := by
      intro m hm σ σ₀ hr
      have := hsm (m + 1) (by omega) σ σ₀ (by simpa [underTeleF, hA] using hr)
      rwa [show l + (m + 1) = l + 1 + m by omega] at this
    rw [show base + l + 1 = base + (l + 1) by omega] at hP
    obtain ⟨Af', htele, hinv', hdef', hQf⟩ :=
      teleAccF_of_piAccThen e₀ base n (l + 1) _ nds _ he' hsm' hP
    classical
    refine ⟨fun l' => if l' = l then Af0 else Af' l', ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · simp only [ite_true, hA]; exact hacc
    · simp only [ite_true]; exact hsz
    · intro σ σ₀ hr
      have := hsm 0 (by omega) σ σ₀ (by simpa [underTeleF] using hr)
      simpa using this
    · show TeleAccF w _ (HoleQ ctx prog) _ base (l + 1) n
        (R.underBoth (base + l) (evalF M φ (openDomE e₀ base l)))
      rw [hA]
      exact TeleAccF.congrAf (l + 1) n
        (fun l' hl' => by simp only [show l' ≠ l by omega, ite_false]) htele
    · intro i nd' hi hnd
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hnd
        subst hnd; simpa using hinv
      | succ i =>
        simp only [List.getElem?_cons_succ] at hnd
        simp only [show l + (i + 1) ≠ l by omega, ite_false]
        have := hinv' i nd' (by omega) hnd
        rwa [show l + 1 + i = l + (i + 1) by omega] at this
    · intro i dep
      by_cases hil : i = l
      · simp only [hil, ite_true]; exact hdef0 dep
      · simp only [hil, ite_false]; exact hdef' i dep
    · simpa [underTeleF, openRestE, hA, show base + l + 1 = base + (l + 1) by omega] using hQf
  | _ + 1, _, .forallE _ _, [], _, _, _, hP => hP.elim
  | _ + 1, _, .bvar _, _, _, _, _, hP | _ + 1, _, .fvar _ _, _, _, _, _, hP
  | _ + 1, _, .sort _, _, _, _, _, hP | _ + 1, _, .const _ _, _, _, _, _, hP
  | _ + 1, _, .app _ _, _, _, _, _, hP | _ + 1, _, .lam _ _, _, _, _, _, hP
  | _ + 1, _, .letE _ _ _, _, _, _, _, hP | _ + 1, _, .lit _, _, _, _, _, hP
  | _ + 1, _, .proj _ _ _, _, _, _, _, hP => by cases ‹List Expr› <;> exact hP.elim

/-! ## The top of the walk: the datum's accessibility relation -/

namespace LfpDatum

variable {D : LfpDatum V}

/-- **The admissible items at the walk's root are the datum's member holes.** -/
theorem holeQS_root {ctx : NestCtx} (hcP : ctx.nP = D.nP) (hcN : ctx.names.length = D.k)
    (har : ∀ t, t < D.k → ctx.nIdxs.getD t 0 = D.nIdx t) {i n : Nat}
    (h : HoleQ ctx [] i n) : D.nP ≤ i ∧ i < D.nP + D.k ∧ D.MemberQ (i - D.nP) n := by
  rcases h with ⟨t, ht, rfl, rfl⟩ | ⟨j, hk, hj, -⟩
  · rw [hcN] at ht
    refine ⟨by omega, by omega, ?_, ?_⟩
    · rw [hcP]; omega
    · rw [hcP, show D.nP + t - D.nP = t by omega]; exact har t ht
  · simp at hj

/-- **The datum's accessibility relation on the crest frames is a hole relation of the walk's
root context** (the old `holeRelA_accRel`): its frames are the hole frames of the tuples of the
space, they agree off the member holes, and at a `Type`-valued block the holes never hold the
point at full arity. -/
theorem holeRelAS_accRel {ψ : Name → Nat} {ps : List V} {ctx : NestCtx} (hkN : D.k ≤ D.N)
    (hcP : ctx.nP = D.nP) (hcN : ctx.names.length = D.k)
    (har : ∀ t, t < D.k → ctx.nIdxs.getD t 0 = D.nIdx t) :
    HoleRelA (D.w ψ) ctx []
      (fun σ => ∃ X, InTupleSpace (D.w ψ) D.N (D.idx ψ ps) X ∧
        σ = blockFrame D.nP D.k ps (D.holes ψ ps X) [])
      (liftRel D.nP D.k ps [] (D.accRel ψ ps)) where
  dom := by
    rintro _ _ ⟨_, _, ⟨X, Y, hX, hY, rfl, rfl⟩, rfl, rfl⟩
    exact ⟨⟨X, hX, rfl⟩, ⟨Y, hY, rfl⟩⟩
  agree := by
    rintro _ _ ⟨hs, hs', -, rfl, rfl⟩ l hl
    have : ¬ (D.nP ≤ l ∧ l < D.nP + D.k) := by
      simpa [NestCtx.hiAt, hcP, hcN] using hl
    unfold blockFrame
    by_cases h1 : l < D.nP
    · simp only [h1, ↓reduceIte]
    · have h2 : ¬ l < D.nP + D.k := by omega
      simp only [h1, h2, ↓reduceIte]
  rrefl := by
    rintro _ _ ⟨hs, hs', ⟨X, Y, hX, hY, rfl, rfl⟩, rfl, rfl⟩
    exact ⟨_, _, accRel_refl hY, rfl, rfl⟩
  ptFree hw := by
    rintro _ _ ⟨hs, hs', hR, rfl, rfl⟩ i vs hq
    obtain ⟨h1, h2, hm⟩ := holeQS_root hcP hcN har hq
    rw [blockFrame_hole h1 h2]
    exact accRel_ptFree hkN hw hs hs' hR (i - D.nP) vs hm
  lrefl := by
    rintro _ _ ⟨hs, hs', ⟨X, Y, hX, -, rfl, -⟩, rfl, -⟩
    exact ⟨_, _, accRel_refl hX, rfl, rfl⟩
  ptHit := liftRel_ptHitStable (fun _ _ hq => holeQS_root hcP hcN har hq) (accRel_ptHitStable hkN)
  defRel := ⟨D.nP + D.k + ([] : List V).length,
    liftRel_def ps [] (fun _ _ h => accRel_length h)
      (by simpa [DefRelCtx, DefCtx.arity, DefCtx.decode] using D.accRel_def),
    liftRel_emptyAbove D.nP D.k ps [] (D.accRel ψ ps)⟩

/-! ## The producer: the hole fit's accessibility from the fields' -/

/-- **The hole fit is accessible with ONE bound** (`LfpClause.fitAcc`, the obligation
`hfitAcc` of `BlockData.lfpClause`), from accessibility over the crest frames: every
constructor's fields with holes are, at the holes of every tuple of the space, the flat
telescope of the frame readings `Dom c j` (`hT`; `teleEq_domOf` makes any telescope family
flat); every field accessible along the datum's accessibility relation lifted to the crest
frames, at levels admitting only member holes (`hQ`, e.g. `holeQS_root` at the walk's
`HoleQ ctx []`), its bound and — at an ordinary field — its domain definable (`hAf_def`,
`hDom_def`) and reading only the parameters and the ordinary earlier fields (`hAf`, `hF`);
and the result indices reading alike at two tuples' holes under a list fitting both (`hres`;
`underTeleF_fit` reduces it to a reading constant along the relation under the fields). -/
theorem fitAcc_of_teleAccF {ψ : Name → Nat} {ps : List V} (hkN : D.k ≤ D.N)
    (Dom : Nat → Nat → Nat → (Nat → V) → V)
    (hT : ∀ c, c < D.N → ∀ j, j < D.nctors c → ∀ X, InTupleSpace (D.w ψ) D.N (D.idx ψ ps) X →
      TeleEq (D.fields ψ c j ps (D.holes ψ ps X))
        (teleOfDom (fun l pre hs => Dom c j l (blockFrame D.nP D.k ps hs pre))
          (D.holes ψ ps X) 0 (D.nF c j) []))
    (ord : Nat → Nat → Nat → Bool) (Af : Nat → Nat → Nat → (Nat → V) → V)
    (hAf : ∀ c, c < D.N → ∀ j, j < D.nctors c → ∀ l,
      InvOnF (TMent D.nP D.k (ord c j) l) (Af c j l))
    (hF : ∀ c, c < D.N → ∀ j, j < D.nctors c → ∀ l, ord c j l = true →
      InvOnF (TMent D.nP D.k (ord c j) l) (Dom c j l))
    (hAf_def : ∀ c, c < D.N → ∀ j, j < D.nctors c → ∀ l,
      DefBound (D.nP + D.k + l) (Af c j l))
    (hDom_def : ∀ c, c < D.N → ∀ j, j < D.nctors c → ∀ l, ord c j l = true →
      DefBound (D.nP + D.k + l) (Dom c j l))
    {Q : Nat → Nat → Prop} (hQ : ∀ i n, Q i n → D.nP ≤ i ∧ i < D.nP + D.k ∧ D.MemberQ (i - D.nP) n)
    (htele : ∀ c, c < D.N → ∀ j, j < D.nctors c →
      TeleAccF (D.w ψ) (Af c j) Q (Dom c j) (D.nP + D.k) 0 (D.nF c j)
        (liftRel D.nP D.k ps [] (D.accRel ψ ps)))
    (hres : ∀ c, c < D.N → ∀ j, j < D.nctors c → ∀ X X',
      InTupleSpace (D.w ψ) D.N (D.idx ψ ps) X → InTupleSpace (D.w ψ) D.N (D.idx ψ ps) X' →
      ∀ fs, FitsS (D.fields ψ c j ps (D.holes ψ ps X)) fs →
        FitsS (D.fields ψ c j ps (D.holes ψ ps X')) fs →
        D.resIdx ψ c j ps (D.holes ψ ps X) fs = D.resIdx ψ c j ps (D.holes ψ ps X') fs) :
    ∃ A, SmallAt (D.w ψ) A ∧ D.FitAcc ψ ps A :=
  D.fitAcc_holes hkN (fun c j l pre hs => Dom c j l (blockFrame D.nP D.k ps hs pre)) hT ord
    (fun c j l pre hs => Af c j l (blockFrame D.nP D.k ps hs pre))
    (fun c hc j hj l pre pre' hs hs' hl hag =>
      invOnF_tagr (hAf c hc j hj l) ps pre pre' hs hs' hl hag)
    (fun c hc j hj l ho pre pre' hs hs' hl hag =>
      invOnF_tagr (hF c hc j hj l ho) ps pre pre' hs hs' hl hag)
    (fun c hc j hj l hs' m Pre hPre =>
      (hAf_def c hc j hj l).comp_frame
        (DefFrame.blockFrame_apply (DefList.const ps) (DefList.const hs') hPre)
        (tail := fun _ => empty)
        fun env i hi => by
          rw [blockFrame_ge_empty (by rw [hPre.length env]; exact hi)])
    (fun c hc j hj l ho hs' m Pre hPre =>
      (hDom_def c hc j hj l ho).comp_frame
        (DefFrame.blockFrame_apply (DefList.const ps) (DefList.const hs') hPre)
        (tail := fun _ => empty)
        fun env i hi => by
          rw [blockFrame_ge_empty (by rw [hPre.length env]; exact hi)])
    (fun c hc j hj => teleAccS_of_teleAccF hQ 0 (D.nF c j) [] _ rfl (htele c hc j hj))
    hres

end LfpDatum

end ConLeche.Model
