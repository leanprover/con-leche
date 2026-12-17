module

public import ConLeche.Model.Inductives.Induct
public import ConLeche.Model.Inductives.SupportRead
import ConLeche.Verify.IndFrame
import ConLeche.Verify.Inductives.NestNfScope
import ConLeche.Verify.Inductives.HoleImg
import ConLeche.Verify.Inductives.NestCallSyn
import ConLeche.Verify.Inductives.ReplaceApps
import ConLeche.Semantics.EvalGen
import ConLeche.Model.Env.LfpFormer

public section

/-!
# Reading the walk's holes back

Below the walk's frames, free variables stand for whole applications (`nestHoleImg`): member
`i`'s hole for the member applied to the parameters, a nested frame's hole for its container
applied to the frame's parameters.  `InductReadback` says that a valuation `τ` gives each
variable the value of its image in the recursor prefix's model.  It holds at the root at the
carriers (`rootReadback`) and is kept when a frame is pushed at its container's carriers
(`InductReadback.push`); `InductReadback.read` then evaluates a term with its holes read back.
The induction's frame stack (`Stack`, `VisitRoot.lean`) carries it.
-/

namespace ConLeche.Model.IndSig
open Sem SetModel SetTheory Tower

universe w
variable {V : Type w} [SetTheory V] {env env₂ : Env} {block : List ConstantInfo} {raw : BlockShape}
  {M : Name → List Nat → V} {ls : List Nat} {xs : List V}
  {prog : List NestHole} {τ : Nat → V} (I : IndSig env block raw env₂)

/-- **The holes read back at `τ`**: below the frames `prog`, every variable's image (the variable
itself off the holes) has, at the recursor prefix `xs`, the variable's value under `τ`. -/
structure InductReadback (M : Name → List Nat → V) (ls : List Nat) (xs : List V)
    (prog : List NestHole) (τ : Nat → V) : Prop where
  slot : ∀ i, i < I.gen.ctx.hiAt prog.length → ∀ A,
    eval (I.heads M) (I.recAssign ls) (setFs σ₀ 0 xs) ρ₀
      ((nestHoleImg I.gen.ctx prog i).getD (.fvar i A)) = τ i

variable {I}

/-- At the root, the root valuation at the carriers reads back. -/
theorem rootReadback (S : I.Stored)
    (hp : FitsS ((I.datum M).params (I.recAssign ls)) (xs.take I.p.nP)) :
    I.InductReadback M ls xs []
      (I.rootVal (M := M) (I.recAssign ls) (xs.take I.p.nP)
        ((I.datum M).carrier (I.recAssign ls) (xs.take I.p.nP))) := by
  have plen : (xs.take I.p.nP).length = I.p.nP := hp.length_eq
  have le : I.p.nP ≤ xs.length := by rw [List.length_take] at plen; omega
  have ⟨r, op⟩ := I.rootOpening
  have vals := eval_fvars_setFsAt (M := I.heads M) (φ := I.recAssign ls) (d := 0) σ₀ ρ₀
    (fun i v h => openPisAtFvars_index _ _ _ op i v h) (as := xs) (by rw [I.rootParamLen]; exact le)
  rw [I.rootParamLen] at vals
  let D := I.datum M
  let ps := xs.take I.p.nP
  let hs := D.holes (I.recAssign ls) ps (D.carrier (I.recAssign ls) ps)
  have hn : I.gen.ctx.nP = I.p.nP := by rw [I.rootCtx.1]; rfl
  refine ⟨fun i hi A => ?_⟩
  change i < I.gen.ctx.hiAt 0 at hi
  rw [I.rootHi] at hi
  by_cases h : i < I.p.nP
  · rw [nestHoleImg_root_lt_nP (hn.symm ▸ h), Option.getD_none, eval_fvar]
    change setFs σ₀ 0 xs i = setFs (setFs σ₀ 0 ps) I.p.nP hs i
    rw [setFs_lt _ h, ← List.take_append_drop I.p.nP xs, setFs_append, Nat.zero_add,
      List.length_take, Nat.min_eq_left le, setFs_lt _ h]
  let t := i - I.p.nP
  have it : i = I.p.nP + t := by dsimp [t]; omega
  have ht : t < D.k := by change i - I.p.nP < I.p.k; omega
  have img : nestHoleImg I.gen.ctx [] i =
      some ((Expr.const (D.member t) (I.p.lps.map .param)).mkAppN I.gen.ctx.params) := by
    rw [nestHoleImg, ite_eq_left ⟨by rw [hn]; omega, I.rootHi.symm ▸ hi⟩, hn]
    rw [I.rootCtx.1]
    rfl
  have applied := (S.realizeWith (M := M) fun n _ => M n).applied hp t ht
  change appList (I.heads M (D.member t) (I.p.lps.map (I.recAssign ls))) ps = _ at applied
  rw [img, Option.getD_some, eval_mkAppN_appList, eval_const, vals, List.map_map]
  change appList (I.heads M (D.member t) (I.p.lps.map (I.recAssign ls))) ps = _
  rw [applied, it]
  change _ = setFs (setFs σ₀ 0 ps) I.p.nP hs (I.p.nP + t)
  rw [setFs_at hs (by rw [show hs.length = D.k from D.holes_length _ _ _]; exact ht),
    LfpDatum.holes_getD ht]

/-- Under a readback, a term with its holes read back has at the prefix the term's value at `τ`. -/
theorem InductReadback.read (h : I.InductReadback M ls xs prog τ) (sc : ProgScB I.gen.ctx prog)
    {e : Expr} (ws : e.fvarsBelow (I.gen.ctx.hiAt prog.length)) :
    eval (I.heads M) (I.recAssign ls) (setFs σ₀ 0 xs) ρ₀
      (e.replaceFVars (nestHoleImg I.gen.ctx prog)) = eval (I.heads M) (I.recAssign ls) τ ρ₀ e := by
  let g := nestHoleImg I.gen.ctx prog
  let f := fun i => (g i).getD (.fvar i (.sort .zero))
  have eq : ∀ i, i < I.gen.ctx.hiAt prog.length → ∀ A,
      Expr.ErasedEq ((g i).getD (.fvar i A)) (f i) := by
    intro i _ A
    unfold f
    cases g i with
    | none => rfl
    | some e => exact Expr.ErasedEq.rfl _
  have bd : ∀ i, i < I.gen.ctx.hiAt prog.length → (f i).looseBVarsBounded 0 = true := by
    intro i _
    unfold f
    cases he : g i with
    | none => rfl
    | some r =>
      exact ((nestHoleImg_scb (ctx := I.gen.ctx) (fun x hx => by
        rw [show I.gen.ctx.nP = I.p.nP by rw [I.rootCtx.1]; rfl]
        exact I.rootParams x hx) prog sc).1 i r he).2
  rw [annotation (Expr.replaceFVars_erasedEq_substFvars (D := 0) eq _ ws), eval_substFvars bd]
  refine eval_congr_σ (fun i hi => ?_) ρ₀ ws
  rw [substFvarsVal, ite_eq_left hi]
  exact h.slot i hi _

/-- Replacements that agree below `d` agree on a term scoped below `d`. -/
theorem replaceSame {f g : Nat → Option Expr} {d : Nat} (same : ∀ i, i < d → f i = g i)
    (e : Expr) (sc : e.fvarsBelow d) : e.replaceFVars f = e.replaceFVars g := by
  induction e <;> simp_all only [Expr.fvarsBelow, Expr.replaceFVars]

/-- The image of a pushed frame's `i`-th hole: the group's `i`-th container applied to the
frame's parameters, themselves read back. -/
theorem groupImage {ctx : NestCtx} {us : List Level} {ds : List Expr}
    (hd : ∀ x ∈ ds, x.fvarsBelow (ctx.hiAt prog.length))
    {grp : List (Name × Expr)} {i : Nat} (hi : i < grp.length) :
    nestHoleImg ctx ((grpNews us ds (ctx.hiAt prog.length) grp).reverse ++ prog)
      (ctx.hiAt prog.length + i) =
      some (Expr.mkAppN (.const grp[i].1 us) (ds.map (·.replaceFVars (nestHoleImg ctx prog)))) := by
  let news := grpNews us ds (ctx.hiAt prog.length) grp
  have hl : news.length = grp.length := by simp [news, grpNews]
  have he : (news.reverse ++ prog).reverse[prog.length + i]? = some
      (⟨⟨grp[i].1, us, ds⟩, ctx.hiAt prog.length, grp[i].2.piBinders.1.length⟩ : NestHole) := by
    rw [List.reverse_append, List.reverse_reverse, List.getElem?_append_right (by simp),
      List.length_reverse, Nat.add_sub_cancel_left]
    simp [news, grpNews, hi]
  have h := nestHoleImg_frame (ctx := ctx) he
  rw [show ctx.hiAt (prog.length + i) = ctx.hiAt prog.length + i by simp [NestCtx.hiAt, Nat.add_assoc],
    List.length_append, List.length_reverse, show news.length + prog.length - (prog.length + i)
      = news.length - i by omega, List.drop_append_of_le_length (by simp)] at h
  rw [h]
  congr 2
  exact List.map_congr_left fun e he => replaceSame (fun _ h => nestHoleImg_suffix _ _ h) e (hd e he)

/-- **Pushing a frame keeps the readback**: when the frame's parameter values fit `D`, `τ` with
`D`'s holes at its carriers inserted on top reads back below the pushed frame. -/
theorem InductReadback.push (h : I.InductReadback M ls xs prog τ)
    (sc : ProgScB I.gen.ctx prog) {a : EnvModel V I.E} {D : LfpDatum V}
    {us : List Level} {ds : List Expr} {grp : List (Name × Expr)}
    (F : FrameAt a I.gen.ctx prog us ds grp D) (ws : ∀ x ∈ ds, x.fvarsBelow (I.gen.ctx.hiAt prog.length))
    (ha : a.M = I.heads M)
    (fit : FitsS (D.params (FrameAt.assign D (I.recAssign ls) us))
      (FrameAt.values a.M (I.recAssign ls) ds τ)) :
    I.InductReadback M ls xs
      ((grpNews us ds (I.gen.ctx.hiAt prog.length) grp).reverse ++ prog)
      (FrameAt.insert a.M (I.recAssign ls) D us ds grp (I.gen.ctx.hiAt prog.length) τ
        (D.carrier (FrameAt.assign D (I.recAssign ls) us) (FrameAt.values a.M (I.recAssign ls) ds τ))) := by
  let φ := I.recAssign ls
  let ψ := FrameAt.assign D φ us
  let ps := FrameAt.values a.M φ ds τ
  refine ⟨fun i hi A => ?_⟩
  let d := I.gen.ctx.hiAt prog.length
  by_cases old : i < d
  · rw [nestHoleImg_suffix _ _ old, FrameAt.insert, setFs_lt _ old]
    exact h.slot i old A
  have k : i - d < grp.length := by
    simp only [List.length_append, List.length_reverse, grpNews, List.length_map, NestCtx.hiAt] at hi
    change ¬ i < I.gen.ctx.nP + I.gen.ctx.names.length + prog.length at old
    change i - (I.gen.ctx.nP + I.gen.ctx.names.length + prog.length) < grp.length
    omega
  rw [show i = d + (i - d) by omega, groupImage ws k, Option.getD_some, eval_mkAppN_appList, eval_const,
    FrameAt.insert, setFs_at _ (by rw [List.length_map]; exact k), List.getD_eq_getElem (by rw [List.length_map]; exact k),
    List.getElem_map]
  have eq : (ds.map (·.replaceFVars (nestHoleImg I.gen.ctx prog))).map
      (eval (I.heads M) φ (setFs σ₀ 0 xs) ρ₀) = ps := by
    change (_ : List V) = ds.map (eval a.M φ τ ρ₀)
    rw [List.map_map]
    rw [ha]
    exact List.map_congr_left fun e he => h.read sc (ws e he)
  have ⟨lt, name⟩ := F.member_index (List.getElem_mem k)
  have ⟨cv, cp, found, lps, _⟩ := (a.lfp_ok D F.stored).2.2.1 _ lt
  have ⟨_, _, hf, nd⟩ := F.own.lvlNodup _ lt
  rw [found, Option.some.injEq, ConstantInfo.indInfo.injEq] at hf
  rw [← hf.1, lps] at nd
  rw [eq, ← ha]
  have lvls := paramMap φ nd F.levels
  change D.lps.map ψ = us.map (Level.eval φ) at lvls
  change appList (a.M _ (us.map (Level.eval φ))) ps = _
  rw [← lvls]
  have read := a.former_app_eq F.stored lt fit
  rwa [name] at read

end ConLeche.Model.IndSig
