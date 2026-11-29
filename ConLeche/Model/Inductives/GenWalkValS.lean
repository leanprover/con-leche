module

public import ConLeche.Model.Inductives.GenWalkRecS
public import ConLeche.Model.Inductives.BlockReadS
public import ConLeche.Verify.Inductives.GenWalkSyn
public import ConLeche.Verify.Inductives.ClassMatchRun
public import ConLeche.Model.Inductives.GenRuleDecS
import ConLeche.Model.Inductives.GenFrameS
import ConLeche.Model.Inductives.PosOccS
import ConLeche.Model.Inductives.GenDeclRun

public section

/-!
# The walked field's pieces at the rule's frame, on values (task NOTERM, L5 Gen bulk, phase 4)

The generated `ih` pieces of a recursive field are, up to annotations, the walked field's
hole-free domains and indices moved to the rule's frame by one parallel substitution
(`Expr.substFvars b D s`: the parameters kept, the holes read back, the earlier fields renamed
to the rule's declared fields, the field's own binders moved from `b` to `D`).  On values:

* `openTele_heq_of` — two opened telescopes agree (heterogeneously) when their domains agree at
  every fit-length prefix;
* `substFvarsVal_setFs` — the substitution's valuation commutes with setting the moved binders;
* `eval_switch` — a hole-free resolving term reads alike in two models agreeing off the members
  and at two frames agreeing off the holes, below its levels;
* `walkPieces_read` — the generator's pieces (`openTele` of the opened binders, the index
  arguments) read at the rule's frame as the walked pieces at the crest's frame.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS)
open ConLeche (Env Expr Name ρ₀ ErasedEqs)

universe w

variable {V : Type w} [SetTheory V]

/-- **Opened telescopes agree** when their domains do at every prefix of the earlier values. -/
theorem openTele_heq_of {M M' : Name → List Nat → V} {φ φ' : Name → Nat} :
    ∀ (l l' : List Expr) (σ σ' : Nat → V) (i i' : Nat), l.length = l'.length →
      (∀ m (h : m < l.length) (h' : m < l'.length) (pre : List V), pre.length = m →
        eval M φ (setFs σ i pre) ρ₀ l[m] = eval M' φ' (setFs σ' i' pre) ρ₀ l'[m]) →
      HEq (openTele M φ ρ₀ σ i l) (openTele M' φ' ρ₀ σ' i' l')
  | [], [], _, _, _, _, _, _ => HEq.rfl
  | [], _ :: _, _, _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, _, _, hl, _ => by simp at hl
  | a :: l, a' :: l', σ, σ', i, i', hl, h => by
    simp only [openTele]
    have h0 := h 0 (by simp) (by simp) [] rfl
    simp only [setFs_nil, List.getElem_cons_zero] at h0
    rw [h0]
    refine heq_cons (by simpa using hl) _ fun x => ?_
    refine openTele_heq_of l l' (setF σ i x) (setF σ' i' x) (i + 1) (i' + 1)
      (by simpa using hl) fun m hm hm' pre hpre => ?_
    have := h (m + 1) (by simpa using hm) (by simpa using hm') (x :: pre) (by simp [hpre])
    simpa [setFs_cons] using this

/-- **The substitution's valuation commutes with the moved binders** (the substituted terms
below `D`). -/
theorem substFvarsVal_setFs {M : Name → List Nat → V} {φ : Name → Nat} {b D : Nat}
    {s : Nat → Expr} (hs : ∀ v, v < b → (s v).fvarsBelow D) (σ : Nat → V) (pre : List V) :
    substFvarsVal M φ b D s (setFs σ D pre) = setFs (substFvarsVal M φ b D s σ) b pre := by
  funext l
  by_cases hlb : l < b
  · rw [setFs_lt pre hlb]
    simp only [substFvarsVal, hlb, ↓reduceIte]
    exact eval_congr_σ (fun l' hl' => setFs_lt pre hl') _ (hs l hlb)
  · by_cases hl2 : l < b + pre.length
    · obtain ⟨m, rfl⟩ : ∃ m, l = b + m := ⟨l - b, by omega⟩
      rw [setFs_at pre (by omega)]
      simp only [substFvarsVal, hlb, ↓reduceIte]
      rw [show b + m - b + D = D + m by omega, setFs_at pre (by omega)]
    · rw [setFs_ge pre (by omega)]
      simp only [substFvarsVal, hlb, ↓reduceIte]
      rw [setFs_ge pre (by omega)]

/-- **A hole-free resolving term reads alike** in two models agreeing off the members and at two
frames agreeing below its levels off the holes `[lo, hi)`. -/
theorem eval_switch {env : Env} {names : List Name} {M M' : Name → List Nat → V}
    (hM : AgreeOff env names M M') {φ : Name → Nat} {lo hi n : Nat} {e : Expr}
    (hres : e.constsResolve env = true) (hocc : e.nestOcc names lo hi = false)
    (hfb : e.fvarsBelow n) {σ σ' : Nat → V}
    (hσ : ∀ l, l < n → ¬ (lo ≤ l ∧ l < hi) → σ l = σ' l) :
    eval M φ σ ρ₀ e = eval M' φ σ' ρ₀ e := by
  rw [eval_congr_off hM ρ₀ hres hocc]
  have h1 : eval M' φ σ ρ₀ e = eval M' φ (fun l => if l < n then σ l else σ' l) ρ₀ e :=
    eval_congr_σ (fun l hl => by simp [hl]) _ hfb
  rw [h1]
  refine invOnF_of_nestOcc (M := M') (φ := φ) hocc _ _ fun l hl => ?_
  by_cases hn : l < n
  · simp only [hn, ↓reduceIte]; exact hσ l hn hl
  · simp [hn]

/-- The free variables with their annotations forgotten (indices kept). -/
@[expose] def stripTys (e : Expr) : Expr := e.replaceFVars fun i => some (.fvar i (.sort .zero))

theorem eval_stripTys {M : Name → List Nat → V} {φ : Name → Nat} (σ : Nat → V) :
    ∀ (e : Expr) (ρ : Nat → V), eval M φ σ ρ (stripTys e) = eval M φ σ ρ e := by
  intro e
  induction e with
  | bvar | sort | const => intro _; rfl
  | lit l => intro _; cases l <;> rfl
  | fvar i ty => intro _; rfl
  | app a b iha ihb => intro ρ; simp only [stripTys, Expr.replaceFVars, eval_app] at *; rw [iha, ihb]
  | lam ty b iht ihb =>
    intro ρ; simp only [stripTys, Expr.replaceFVars, eval_lam] at *; rw [iht]
    congr 1; funext x; exact ihb _
  | forallE ty b iht ihb =>
    intro ρ; simp only [stripTys, Expr.replaceFVars, eval_forallE] at *; rw [iht]
    congr 1; funext x; exact ihb _
  | letE ty v b iht ihv ihb =>
    intro ρ; simp only [stripTys, Expr.replaceFVars, eval_letE] at *; rw [ihv]; exact ihb _
  | proj sn i e ih => intro ρ; simp only [stripTys, Expr.replaceFVars, eval_proj] at *; rw [ih]

theorem stripTys_facts {env : Env} {names : List Name} {lo hi n : Nat} :
    ∀ (e : Expr), ((stripTys e).constsResolve env = (eraseFVars e).constsResolve env) ∧
      (e.nestOcc names lo hi = false → (stripTys e).nestOcc names lo hi = false) ∧
      (e.fvarsBelow n → (stripTys e).fvarsBelow n) := by
  intro e
  induction e with
  | bvar | sort | const | lit => exact ⟨rfl, id, id⟩
  | fvar i ty =>
    refine ⟨rfl, fun h => h, fun h => h⟩
  | app a b iha ihb =>
    simp only [stripTys, eraseFVars, Expr.replaceFVars, Expr.constsResolve, Expr.nestOcc,
      Bool.or_eq_false_iff, Expr.fvarsBelow] at *
    exact ⟨by rw [iha.1, ihb.1], fun h => ⟨iha.2.1 h.1, ihb.2.1 h.2⟩,
      fun h => ⟨iha.2.2 h.1, ihb.2.2 h.2⟩⟩
  | lam a b iha ihb =>
    simp only [stripTys, eraseFVars, Expr.replaceFVars, Expr.constsResolve, Expr.nestOcc,
      Bool.or_eq_false_iff, Expr.fvarsBelow] at *
    exact ⟨by rw [iha.1, ihb.1], fun h => ⟨iha.2.1 h.1, ihb.2.1 h.2⟩,
      fun h => ⟨iha.2.2 h.1, ihb.2.2 h.2⟩⟩
  | forallE a b iha ihb =>
    simp only [stripTys, eraseFVars, Expr.replaceFVars, Expr.constsResolve, Expr.nestOcc,
      Bool.or_eq_false_iff, Expr.fvarsBelow] at *
    exact ⟨by rw [iha.1, ihb.1], fun h => ⟨iha.2.1 h.1, ihb.2.1 h.2⟩,
      fun h => ⟨iha.2.2 h.1, ihb.2.2 h.2⟩⟩
  | letE a v b iha ihv ihb =>
    simp only [stripTys, eraseFVars, Expr.replaceFVars, Expr.constsResolve, Expr.nestOcc,
      Bool.or_eq_false_iff, Expr.fvarsBelow] at *
    exact ⟨by rw [iha.1, ihv.1, ihb.1], fun h => ⟨⟨iha.2.1 h.1.1, ihv.2.1 h.1.2⟩, ihb.2.1 h.2⟩,
      fun h => ⟨iha.2.2 h.1, ihv.2.2 h.2.1, ihb.2.2 h.2.2⟩⟩
  | proj sn i e ih =>
    simp only [stripTys, eraseFVars, Expr.replaceFVars, Expr.constsResolve, Expr.nestOcc,
      Expr.fvarsBelow] at *
    exact ⟨by rw [ih.1], ih.2⟩

/-- `eval_switch` at a term resolving with its annotations forgotten (`RNF`). -/
theorem eval_switchR {env : Env} {names : List Name} {M M' : Name → List Nat → V}
    (hM : AgreeOff env names M M') {φ : Name → Nat} {lo hi n : Nat} {e : Expr}
    (hres : RNF env e) (hocc : e.nestOcc names lo hi = false)
    (hfb : e.fvarsBelow n) {σ σ' : Nat → V}
    (hσ : ∀ l, l < n → ¬ (lo ≤ l ∧ l < hi) → σ l = σ' l) :
    eval M φ σ ρ₀ e = eval M' φ σ' ρ₀ e := by
  obtain ⟨h1, h2, h3⟩ := stripTys_facts (env := env) (names := names) (lo := lo) (hi := hi)
    (n := n) e
  rw [← eval_stripTys σ, ← eval_stripTys σ']
  exact eval_switch hM (by rw [h1]; exact hres) (h2 hocc) (h3 hfb) hσ

theorem erasedEqs_getElem : ∀ {as bs : List Expr}, ErasedEqs as bs →
    as.length = bs.length ∧ ∀ m (h : m < as.length) (h' : m < bs.length),
      Expr.ErasedEq as[m] bs[m]
  | [], [], _ => ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim
  | a :: as, b :: bs, ⟨hab, h⟩ => by
    obtain ⟨hl, hall⟩ := erasedEqs_getElem h
    refine ⟨by simp [hl], fun m hm hm' => ?_⟩
    cases m with
    | zero => exact hab
    | succ m => exact hall m (by simpa using hm) (by simpa using hm')

/-- **The generator's pieces read as the walked pieces, at an argument list** (`walkPieces_read`
with the walked indices any list `args` of terms below the binders). -/
theorem walkPieces_readL {env : Env} {names : List Name} {M M₁ : Name → List Nat → V}
    (hM : AgreeOff env names M₁ M) {ψ : Name → Nat} {b D lo hi : Nat}
    {s : Nat → Expr} (hsF : ∀ v, v < b → (s v).fvarsBelow D)
    (hsB : ∀ v, v < b → (s v).looseBVarsBounded 0 = true) {σR σc : Nat → V}
    (hσ : ∀ l, l < b → ¬ (lo ≤ l ∧ l < hi) → eval M ψ σR ρ₀ (s l) = σc l)
    {bs : List Expr} {args : List Expr} (hFs : FramesAt b bs)
    (hargsF : ∀ x ∈ args, x.fvarsBelow (b + bs.length))
    (hbs : ∀ x ∈ bs, x.nestOcc names lo hi = false ∧ RNF env x)
    (hargs : ∀ x ∈ args, x.nestOcc names lo hi = false ∧ RNF env x)
    {xs idx : List Expr} (hxl : xs.length = bs.length)
    (hxE : ErasedEqs (xs.map Expr.fvarTypeD) (bs.map (Expr.substFvars b D s)))
    (hidx : ErasedEqs idx (args.map (Expr.substFvars b D s))) :
    HEq (openTele M ψ ρ₀ σR D (xs.map Expr.fvarTypeD)) (openTele M₁ ψ ρ₀ σc b bs) ∧
      ∀ as : List V, as.length = bs.length → idx.map (eval M ψ (setFs σR D as) ρ₀) =
        args.map (eval M₁ ψ (setFs σc b as) ρ₀) := by
  -- the frames agree off the holes
  have hag : ∀ pre : List V, ∀ l, l < b + pre.length → ¬ (lo ≤ l ∧ l < hi) →
      setFs (substFvarsVal M ψ b D s σR) b pre l = setFs σc b pre l := by
    intro pre l hl hh
    by_cases hlb : l < b
    · rw [setFs_lt pre hlb, setFs_lt pre hlb]
      simp only [substFvarsVal, hlb, ↓reduceIte]
      exact hσ l hlb hh
    · obtain ⟨m, rfl⟩ : ∃ m, l = b + m := ⟨l - b, by omega⟩
      rw [setFs_at pre (by omega), setFs_at pre (by omega)]
  have hsub : ∀ (x : Expr) (pre : List V), RNF env x →
      x.nestOcc names lo hi = false → x.fvarsBelow (b + pre.length) →
      eval M ψ (setFs σR D pre) ρ₀ (Expr.substFvars b D s x) =
        eval M₁ ψ (setFs σc b pre) ρ₀ x := by
    intro x pre hr ho hf
    rw [eval_substFvars hsB, substFvarsVal_setFs hsF]
    exact (eval_switchR hM hr ho hf fun l hl hh => (hag pre l hl hh).symm).symm
  obtain ⟨hlx, hallx⟩ := erasedEqs_getElem hxE
  obtain ⟨hli, halli⟩ := erasedEqs_getElem hidx
  refine ⟨openTele_heq_of _ _ _ _ _ _ (by simpa using hxl) fun m hm hm' pre hpre => ?_,
    fun as has => ?_⟩
  · have hmb : m < bs.length := by simpa using hm'
    rw [eval_erasedEq _ (hallx m hm (by simpa using hm')) ρ₀]
    simp only [List.getElem_map]
    exact hsub _ pre (hbs _ (List.getElem_mem hmb)).2 (hbs _ (List.getElem_mem hmb)).1
      (by rw [hpre]; exact (hFs m hmb).1.fvarsBelow)
  · apply List.ext_getElem (by simpa using hli)
    intro m hm hm'
    simp only [List.getElem_map]
    have hma : m < args.length := by simpa using hm'
    rw [eval_erasedEq _ (halli m (by simpa using hm) (by simpa using hma)) ρ₀]
    simp only [List.getElem_map]
    have hx := List.getElem_mem hma
    have hfb : (args[m]).fvarsBelow (b + as.length) := by
      rw [has]; exact hargsF _ hx
    exact hsub _ as (hargs _ hx).2 (hargs _ hx).1 hfb

/-- **The generator's pieces read as the walked pieces** (see the module docstring): binders
`xs` whose domains are, up to annotations, the walked domains `bs` substituted, and index
arguments `idx` that are the walked indices substituted, read at the rule's frame `σR` (the
binders from `D`) as the walked pieces at the crest's frame `σc` (the binders from `b`), in two
models agreeing off the members, the crest's frame the substitution's valuation off the holes. -/
theorem walkPieces_read {env : Env} {names : List Name} {M M₁ : Name → List Nat → V}
    (hM : AgreeOff env names M₁ M) {ψ : Name → Nat} {b D lo hi : Nat}
    {s : Nat → Expr} (hsF : ∀ v, v < b → (s v).fvarsBelow D)
    (hsB : ∀ v, v < b → (s v).looseBVarsBounded 0 = true) {σR σc : Nat → V}
    (hσ : ∀ l, l < b → ¬ (lo ≤ l ∧ l < hi) → eval M ψ σR ρ₀ (s l) = σc l)
    {bs : List Expr} {w : Expr} (hFs : FramesAt b bs) (hFw : Frame (b + bs.length) w)
    (hbs : ∀ x ∈ bs, x.nestOcc names lo hi = false ∧ RNF env x)
    (hargs : ∀ x ∈ w.getAppArgs, x.nestOcc names lo hi = false ∧ RNF env x)
    {xs idx : List Expr} (hxl : xs.length = bs.length)
    (hxE : ErasedEqs (xs.map Expr.fvarTypeD) (bs.map (Expr.substFvars b D s)))
    (hidx : ErasedEqs idx (w.getAppArgs.map (Expr.substFvars b D s))) :
    HEq (openTele M ψ ρ₀ σR D (xs.map Expr.fvarTypeD)) (openTele M₁ ψ ρ₀ σc b bs) ∧
      ∀ as : List V, as.length = bs.length → idx.map (eval M ψ (setFs σR D as) ρ₀) =
        w.getAppArgs.map (eval M₁ ψ (setFs σc b as) ρ₀) :=
  walkPieces_readL hM hsF hsB hσ hFs (fun _ hx => Expr.fvarsBelow_getAppArgs w hFw.1.fvarsBelow _ hx)
    hbs hargs hxl hxE hidx

end ConLeche.Model
