module

public import ConLeche.Verify.Inductives.NestCallSyn
public import ConLeche.Model.Inductives.Induct
import ConLeche.Verify.SubstFvars
import ConLeche.Verify.Inductives.NestScope
import ConLeche.Verify.Inductives.TargetAuxFire
import ConLeche.Semantics.EvalKit
import ConLeche.Semantics.EvalGen
import ConLeche.Model.Inductives.WalkBound
import ConLeche.Verify.Inductives.RecCheckRun
import ConLeche.Verify.Shift

public section

/-!
# Evaluating a walked recursive field

The walk records a recursive field's domain as a closed telescope over its arguments `bs` with
the leaf `w`, its free variables then replaced by their images (`g`).  These lemmas evaluate
such a term: the replaced term at one valuation reads as the original at another
(`replaceVal`, `replaceTeleRead`), the domain's telescope is the open telescope of `bs`
(`fieldTele`), and `restoredCall` reads a recursive call's inductive, its matched parameters,
its argument fit and its indices off the leaf.  `fieldDestination` (`InductLeaf.lean`) uses
`restoredCall` at both kinds of leaf.
-/

namespace ConLeche.Model.IndSig
open Sem SetModel SetTheory Tower

universe w

variable {V : Type w} [SetTheory V] {M : Name → List Nat → V} {ψ : Name → Nat}
  {σ τ : Nat → V} {g : Nat → Option Expr} {d n : Nat} {w : Expr} {bs : List Expr}

/-- Replacing the free variables below `d` by terms that have, at `τ`, `σ`'s values (and keeping
the others, on which `τ` and `σ` agree) reads at `τ` as the original at `σ`. -/
theorem replaceVal (rest : ∀ i, d ≤ i → g i = none)
    (closed : ∀ i x, g i = some x → x.looseBVarsBounded 0 = true)
    (read : ∀ i ty, i < d → eval M ψ τ ρ₀ ((g i).getD (.fvar i ty)) = σ i)
    (later : ∀ i, d ≤ i → τ i = σ i) (e : Expr) (ρ : BVarIdx → V) :
    eval M ψ τ ρ (e.replaceFVars g) = eval M ψ σ ρ e := by
  induction e generalizing ρ with
  | fvar i ty =>
    rw [Expr.replaceFVars, eval_fvar]
    by_cases h : i < d
    · have er := read i ty h
      cases hg : g i with
      | none => simpa [hg, eval_fvar] using er
      | some x =>
        simp only [hg, Option.getD_some] at er ⊢
        rw [eval_closed (closed i x hg) _ ρ₀, er]
    rw [rest i (Nat.le_of_not_lt h), Option.getD_none, eval_fvar]
    exact later i (Nat.le_of_not_lt h)
  | lit => exact eval_fvar_irrel rfl _ _ _
  | app _ _ ih ih' => simp only [Expr.replaceFVars, eval_app, ih, ih']
  | lam _ _ ih ih' => simp only [Expr.replaceFVars, eval_lam, ih, ih']
  | forallE _ _ ih ih' => simp only [Expr.replaceFVars, eval_forallE, ih, ih']
  | letE _ _ _ ih ih' ih'' => simp only [Expr.replaceFVars, eval_letE, ih', ih'']
  | proj _ _ _ ih => simp only [Expr.replaceFVars, eval_proj, ih]
  | _ => rfl

/-- The same for the telescope of `n` leading Π-binders. -/
theorem replaceTeleRead (rest : ∀ i, d ≤ i → g i = none)
    (closed : ∀ i x, g i = some x → x.looseBVarsBounded 0 = true)
    (read : ∀ i ty, i < d → eval M ψ τ ρ₀ ((g i).getD (.fvar i ty)) = σ i)
    (later : ∀ i, d ≤ i → τ i = σ i) {e : Expr}
    (strip : (e.stripPis n).isSome = true) (ρ : BVarIdx → V) :
    evalTele M ψ τ n ρ (e.replaceFVars g) = evalTele M ψ σ n ρ e := by
  induction n generalizing e ρ with
  | zero => rfl
  | succ n ih =>
    obtain ⟨A, B, rfl, sh⟩ := stripPis_succ strip
    simp only [Expr.replaceFVars, evalTele, TeleS.cons.injEq]
    exact ⟨replaceVal rest closed read later A ρ, funext fun x => ih sh (push x ρ)⟩

/-- A closed telescope over `bs` whose leaf is a constant application has a constant-headed body
only after exactly `bs.length` binders. -/
theorem closeHeadLength {e t : Expr} {zs : List Expr} {n : Nat} {N C : Name} {us vs : List Level}
    (h : e.getAppFn = .const N us)
    (strip : (closeTelescope bs d e).stripPis n = some (zs, t))
    (head : t.getAppFn = .const C vs) : n = bs.length := by
  by_cases hn : n ≤ bs.length
  · have ⟨q, hq⟩ := closeTelescope_stripPis n bs d e hn
    have he := (Prod.mk.inj (Option.some.inj (strip.symm.trans hq))).2
    by_cases hd : n = bs.length
    · exact hd
    have hd' : 0 < (bs.drop n).length := by rw [List.length_drop]; omega
    cases hb : bs.drop n with
    | nil => simp [hb] at hd'
    | cons x xs => simp [he, hb, closeTelescope, Expr.abstractRange, Expr.getAppFn] at head
  have ⟨q, hq⟩ := closeTelescope_stripPis bs.length bs d e (Nat.le_refl _)
  rw [List.drop_length] at hq
  simp only [closeTelescope] at hq
  have hs : ((closeTelescope bs d e).stripPis n).isSome = true := by rw [strip]; rfl
  have out := stripPis_piBody bs.length (n - bs.length) _ (by rwa [Nat.add_sub_of_le (by omega)] )
  rw [stripBody hq] at out
  have he : (e.abstractRange d bs.length 0).getAppFn = .const N us := by
    rw [← Expr.mkAppN_getApp e, h, abstractRange_mkAppN, Expr.getAppFn_mkAppN]
    rfl
  have nz : 0 < n - bs.length := by omega
  cases he' : n - bs.length with
  | zero => rw [he'] at nz; omega
  | succ k =>
    rw [he'] at out
    obtain ⟨A, B, eq, _⟩ := stripPis_succ out
    rw [eq] at he
    exact nomatch he

/-- An open telescope whose binders mention no hole reads alike at valuations that agree off the
holes. -/
theorem openTeleAway {ctx : NestCtx} {prog : List NestHole}
    (lo : ctx.hiAt prog.length ≤ d)
    (eq : ∀ i, ¬ (ctx.nP ≤ i ∧ i < ctx.hiAt prog.length) → σ i = τ i)
    (free : ∀ a ∈ bs, a.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false) :
    openTele M ψ ρ₀ σ d bs = openTele M ψ ρ₀ τ d bs := by
  induction bs generalizing d σ τ with
  | nil => rfl
  | cons a as ih =>
    simp only [openTele, TeleS.cons.injEq]
    refine ⟨evalAway (free a List.mem_cons_self) eq _, funext fun x => ?_⟩
    exact ih (Nat.le_trans lo (Nat.le_succ _)) (fun i h => by
      by_cases same : i = d
      · subst i
        rw [setF_same, setF_same]
      simp [setF, same, eq i h]) (fun e h => free e (.tail _ h))

/-- **The walked domain's telescope**: arguments that fit the field's telescope fit the open
telescope of `bs` at `σ`. -/
theorem fieldTele {D : TeleS V n} {f : Expr}
    (shape : f = (closeTelescope bs d w).replaceFVars g)
    (arity : n = bs.length)
    (rest : ∀ i, d ≤ i → g i = none)
    (closed : ∀ i x, g i = some x → x.looseBVarsBounded 0 = true)
    (read : ∀ i ty, i < d → eval M ψ τ ρ₀ ((g i).getD (.fvar i ty)) = σ i)
    (binders : ∀ (i : Nat) a, bs[i]? = some a → Frame (d + i) a)
    (body : Frame (d + bs.length) w)
    (fit : FitsS D = FitsS (evalTele M ψ τ n ρ₀ f))
    {ys : List V} (hy : FitsS D ys) : FitsS (openTele M ψ ρ₀ σ d bs) ys := by
  let ξ := fun i => if i < d then σ i else τ i
  have sc (i : Nat) a (h : bs[i]? = some a) : ScB (d + i) a :=
    ⟨(binders i a h).1, (binders i a h).2.1⟩
  have sb := closeOk_closeTelescope_of_scoped sc ⟨body.1, body.2.1⟩
  have ht := (evalTele_closeTelescope (M := M) (φ := ψ) (σ := σ) ρ₀ bs sb).1
  have bound := closeTelescope_wscoped bs d w (fun i a h => (binders i a h).1) body.1
  have eq : ∀ i, i < d → ξ i = σ i := fun i lt => ite_eq_left lt
  subst n
  rw [fit, shape, replaceTeleRead rest closed
    (fun i ty lt => (read i ty lt).trans (eq i lt).symm)
    (fun i hi => (ite_eq_right (Nat.not_lt_of_ge hi)).symm) (stripPis_closeTelescope _ _ _) _,
    evalTele_congr_σ eq _ _ bound.fvarsBelow, ht] at hy
  exact hy

theorem replaceScope {e : Expr} {t : Nat}
    (h : ∀ i a, g i = some a → Expr.WScoped t a) (sc : Expr.WScoped t e) :
    Expr.WScoped t (e.replaceFVars g) := by
  induction e with
  | fvar i ty =>
    simp only [Expr.replaceFVars]
    cases he : g i with
    | none => simpa [he] using sc
    | some a => exact h i a he
  | _ => simp_all [Expr.replaceFVars, Expr.WScoped]

/-- An index of the leaf, replaced and abstracted over the arguments, reads at the argument values
as the original at `σ` extended by them. -/
theorem replaceIndex {e : Expr} {ys : List V}
    (dom : ∀ i a, bs[i]? = some a → ScB (d + i) a)
    (bd : ScB (d + bs.length) e)
    (len : ys.length = bs.length)
    (rest : ∀ i, d ≤ i → g i = none)
    (bound : ∀ i z, g i = some z → Expr.WScoped d z ∧ z.looseBVarsBounded 0 = true)
    (read : ∀ i ty, i < d → eval M ψ τ ρ₀ ((g i).getD (.fvar i ty)) = σ i) :
    eval M ψ τ (pushList ys ρ₀) ((e.replaceFVars g).abstractRange d bs.length 0) =
      eval M ψ (setFs σ d ys) ρ₀ e := by
  have sc : ∀ t a, d ≤ t → ScB t a → ScB t (a.replaceFVars g) := by
    intro t a hlt ha
    exact ⟨replaceScope (fun i z hz => Expr.WScoped.mono hlt (bound i z hz).1) ha.1,
      looseBVarsBounded_replaceFVars (fun i z hz => (bound i z hz).2) a 0 ha.2⟩
  have binders : ∀ (i : Nat) a, (bs.map (·.replaceFVars g))[i]? = some a → ScB (d + i) a := by
    intro i a h
    rw [List.getElem?_map] at h
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
    exact sc _ _ (Nat.le_add_right _ _) (dom i v hv)
  have body := sc _ _ (Nat.le_add_right _ _) bd
  rw [← List.length_map (f := (·.replaceFVars g)) (as := bs)] at body
  have go := (evalTele_closeTelescope (M := M) (φ := ψ) (σ := τ) ρ₀ _
    (closeOk_closeTelescope_of_scoped binders body)).2 ys (by simpa using len)
  rw [closeBody, List.length_map] at go
  rw [go]
  let ξ := fun i => if i < d then setFs σ d ys i else setFs τ d ys i
  have er := replaceVal rest (fun i z hz => (bound i z hz).2)
    (σ := ξ) (τ := setFs τ d ys) (fun i ty hi => by
      change _ = if i < d then setFs σ d ys i else setFs τ d ys i
      rw [ite_eq_left hi, setFs_lt ys hi, ← read i ty hi]
      cases he : g i with
      | none => simp [eval_fvar, setFs_lt ys hi]
      | some z =>
        simp only [Option.getD_some]
        exact eval_congr_σ (fun _ h => setFs_lt ys h) _ (bound i z he).1.fvarsBelow)
    (fun i hi => (ite_eq_right (Nat.not_lt_of_ge hi)).symm) e ρ₀
  rw [er]
  apply eval_congr_σ _ _ bd.1.fvarsBelow
  intro i h
  by_cases hi : i < d
  · exact ite_eq_left hi
  rw [show ξ i = setFs τ d ys i from ite_eq_right hi]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hi)
  rw [setFs_at ys (by omega), setFs_at ys (by omega)]

/-- The extended replacement (`extendF`) reads back, at `τ` extended by the fields, to `σ`
extended by the first `i` fields. -/
theorem extendRead {q : Nat} {vs : List Expr} {fs : List V} {i : Nat}
    (low : ∀ j A, j < d → eval M ψ τ ρ₀ ((g j).getD (.fvar j A)) = σ j)
    (vars : ∀ k v, vs[k]? = some v → ∃ A, v = Expr.fvar (q + k) A)
    (len : fs.length = vs.length) (le : i ≤ fs.length)
    (bound : ∀ j A, g j = some A → Expr.WScoped q A)
    (missing : ∀ j, j < d → g j = none → j < q) :
    ∀ j A, j < d + i →
      eval M ψ (setFs τ q fs) ρ₀ ((extendF g d (vs.take i) j).getD (.fvar j A)) =
        setFs σ d (fs.take i) j := by
  intro j A hj
  by_cases lo : j < d
  · rw [extendF, ite_eq_right (by omega), setFs_lt _ lo, ← low j A lo]
    cases hi : g j with
    | none =>
      simp only [Option.getD_none, eval_fvar]
      exact setFs_lt fs (missing j lo hi)
    | some x =>
      simp only [Option.getD_some]
      exact eval_congr_σ (fun _ h => setFs_lt _ h) _ (bound j x hi).fvarsBelow
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt lo)
  have lt : k < vs.length := by omega
  have hk : k < (vs.take i).length := by rw [List.length_take]; omega
  have ⟨A, eq⟩ := vars k _ (List.getElem?_eq_getElem lt)
  rw [extendF, ite_eq_left (by omega), Nat.add_sub_cancel_left,
    List.getElem?_eq_getElem hk, List.getElem_take, eq, Option.getD_some, eval_fvar,
    setFs_at fs (by omega), setFs_at (fs.take i) (by rw [List.length_take]; omega)]
  rw [atD (by omega), atD (by rw [List.length_take]; omega), List.getElem_take]

variable {env env₂ : Env} {block : List ConstantInfo}
  {raw : BlockShape} {I : IndSig env block raw env₂}
  {ls : List Nat} {fs ys : List V} {pars idx : List Expr} {f rest : Expr} {υ : Nat → V}
  {k : Nat} {r : RecField V I.gen.Ms.length fs}

/-- **The recursive call read off its leaf**: when the walked domain `f` closes the arguments `bs`
over the leaf `w = hd idx`, and `hd`'s image is the constant `n` applied to `pars`, then `n`
is the call's inductive, the class matches `(us, pars)`, the call's arguments fit the open
telescope of `bs` at `τ`, and its indices are the values of `idx` at those arguments. -/
theorem restoredCall {n : Name} {us vs : List Level} {hd : Expr}
    (fit : FitsS r.args ys) (rk : r.arity = k)
    (shape : f = (closeTelescope bs d w).replaceFVars g)
    (head : hd.replaceFVars g = Expr.mkAppN (.const n us) pars)
    (leaf : w = Expr.mkAppN hd idx)
    (params : ∀ a ∈ pars, a.fvarsBelow d)
    (hscope : ∀ i a, g i = some a → Expr.WScoped d a ∧ a.looseBVarsBounded 0 = true)
    (hnone : ∀ i, d ≤ i → g i = none)
    (read : ∀ i ty, i < d → eval (I.heads M) (I.recAssign ls) υ ρ₀ ((g i).getD (.fvar i ty)) = τ i)
    (binders : ∀ i a, bs[i]? = some a → Frame (d + i) a)
    (body : Frame (d + bs.length) w)
    (hfit : FitsS r.args = FitsS (evalTele (I.heads M) (I.recAssign ls) υ k ρ₀ f))
    (strip : (f.stripPis k).isSome = true) (hbody : piBody k f = rest)
    (hhead : rest.getAppFn = .const (I.row r.cls).ind vs)
    (plen : n = (I.row r.cls).ind → pars.length = (I.row r.cls).nPc)
    (hit : I.Matches vs (rest.getAppArgs.take (I.row r.cls).nPc) r.cls)
    (ind : r.indices ys = (rest.getAppArgs.drop (I.row r.cls).nPc).map
      (eval (I.heads M) (I.recAssign ls) υ (pushList ys ρ₀))) :
    n = (I.row r.cls).ind ∧ I.Matches us pars r.cls ∧
      ys.length = bs.length ∧ FitsS (openTele (I.heads M) (I.recAssign ls) ρ₀ τ d bs) ys ∧
      r.indices ys = idx.map (eval (I.heads M) (I.recAssign ls) (setFs τ d ys) ρ₀) := by
  have ⟨⟨q, t⟩, hs⟩ := Option.isSome_iff_exists.mp strip
  have tEq := (stripBody hs).symm.trans hbody
  subst t
  rw [shape, replaceClose (Nat.le_refl _) hnone (fun i a h => (hscope i a h).1.fvarsBelow)] at hs
  have whead : (w.replaceFVars g).getAppFn = .const n us := by
    rw [leaf, replaceApp, head, Expr.getAppFn_mkAppN, Expr.getAppFn_mkAppN]
    rfl
  have len := closeHeadLength whead hs hhead
  rw [List.length_map] at len
  have hy : ys.length = bs.length := fit.length_eq.trans (rk.trans len)
  rw [← rk] at hfit
  have tf := fieldTele shape (rk.trans len) hnone (fun i a h => (hscope i a h).2)
    read binders body hfit fit
  have hdScope : (hd.replaceFVars g).fvarsBelow d := by
    rw [head]
    suffices ∀ as (f : Expr), f.fvarsBelow d → (∀ a ∈ as, a.fvarsBelow d) →
      (f.mkAppN as).fvarsBelow d from this pars _ trivial params
    intro as
    induction as with
    | nil => exact fun _ h _ => h
    | cons a as ih =>
      exact fun f hf ha => ih (.app f a) ⟨hf, ha a List.mem_cons_self⟩
        (fun x hx => ha x (.tail _ hx))
  have restEq : rest = Expr.mkAppN (.const n us)
      (pars ++ idx.map (fun a => (a.replaceFVars g).abstractRange d bs.length 0)) := by
    rw [← hbody, len, shape, closeRead (pars := []) (idx := idx)
      (by rw [List.nil_append]; exact leaf) hnone (fun i a h => (hscope i a h).1.fvarsBelow)
      hdScope (by simp), List.map_nil, List.nil_append, head, mkAppend]
  have names : n = (I.row r.cls).ind ∧ us = vs := by
    rw [restEq, Expr.getAppFn_mkAppN] at hhead
    exact Expr.const.inj hhead
  have plen := plen names.1
  refine ⟨names.1, ?_, hy, tf, ?_⟩
  · rw [restEq, Expr.getAppArgs_mkAppN] at hit
    simp only [Expr.getAppArgs, List.nil_append] at hit
    rw [← plen, List.take_left] at hit
    exact names.2.symm ▸ hit
  rw [ind, restEq, Expr.getAppArgs_mkAppN]
  simp only [Expr.getAppArgs, List.nil_append]
  rw [← plen, List.drop_left' (by rfl), List.map_map]
  refine List.map_congr_left fun a ha => replaceIndex
    (fun i a h => ⟨(binders i a h).1, (binders i a h).2.1⟩) ?_ hy hnone hscope read
  have arg : a ∈ w.getAppArgs := by
    rw [leaf, Expr.getAppArgs_mkAppN]
    exact List.mem_append_right _ ha
  exact ⟨Expr.WScoped.getAppArgs body.1 _ arg, looseBVarsBounded_getAppArgs body.2.1 _ arg⟩

/-- Every hole's image is a constant application. -/
theorem holeImage {ctx : NestCtx} {prog : List NestHole} {i : Nat}
    (lo : ctx.nP ≤ i) (hi : i < ctx.hiAt prog.length) :
    ∃ n us ds, nestHoleImg ctx prog i = some (Expr.mkAppN (.const n us) ds) := by
  induction prog with
  | nil =>
    have h : ctx.nP ≤ i ∧ i < ctx.hiAt 0 := ⟨lo, hi⟩
    simp only [nestHoleImg, ite_eq_left h]
    exact ⟨_, _, _, rfl⟩
  | cons h hs ih =>
    unfold nestHoleImg
    split
    · exact ⟨_, _, _, rfl⟩
    · rename_i neq
      exact ih (by simp only [List.length_cons, NestCtx.hiAt] at hi neq ⊢; omega)

/-- The arguments of a framed term are framed. -/
theorem argsFrame {d : Nat} {e : Expr} (f : Frame d e) :
    ∀ a ∈ e.getAppArgs, Frame d a := fun a ha =>
  ⟨Expr.WScoped.getAppArgs f.1 a ha, looseBVarsBounded_getAppArgs f.2.1 a ha,
    fun l hl => f.2.2 l (fvarLeaves_getAppArgs ha l hl)⟩

/-- The arguments of a placed term are placed. -/
theorem placedArgs {e : Expr} {σ : Nat → V} {ψ : Name → Nat} {a : Expr}
    (h : FvarsOk M ψ σ e) (ha : a ∈ e.getAppArgs) : FvarsOk M ψ σ a :=
  fun l hl => h l (fvarLeaves_getAppArgs ha l hl)
end ConLeche.Model.IndSig
