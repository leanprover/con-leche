module

public import ConLeche.Model.Inductives.ClassCalls
public import ConLeche.Verify.Inductives.NestNfScope
import ConLeche.Verify.Inductives.NestCallSyn
import ConLeche.Model.Inductives.PosOcc
import ConLeche.Semantics.EvalKit

public section

namespace ConLeche.Model.ClassCalls
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory SetTheory
open ConLeche.SetTheory.Tower (FitsS)
open ConLeche (Name Expr Level Env NestCtx NestHole NestKey ScB ProgScB pureOps ρ₀ nestHoleImg grpNews)

universe w

variable {V : Type w} [SetTheory V] {J : ClassCalls V}
variable {prog : List NestHole} {σ τ : Nat → V}

@[expose] def readArgs (ctx : NestCtx) (prog : List NestHole) (ds : List Expr) : List Expr :=
  ds.map (·.replaceFVars (nestHoleImg ctx prog))

theorem replace_congr {d : Nat} {f g : Nat → Option Expr} (h : ∀ i, i < d → f i = g i)
    (e : Expr) (he : e.fvarsBelow d) : e.replaceFVars f = e.replaceFVars g := by
  induction e <;> simp_all only [Expr.fvarsBelow, Expr.replaceFVars]

theorem readArgs_append (ctx : NestCtx) (l : List NestHole) {ds : List Expr}
    (h : ∀ x ∈ ds, x.fvarsBelow (ctx.hiAt prog.length)) :
    readArgs ctx (l ++ prog) ds = readArgs ctx prog ds :=
  List.map_congr_left fun x hx => replace_congr
    (fun _ hi => ConLeche.nestHoleImg_suffix l prog hi) x (h x hx)

theorem holeAt {ctx : NestCtx} {i : Nat} (hl : ctx.nP ≤ i) (hr : i < ctx.hiAt prog.length) :
    ∃ n, HoleQ ctx prog i n := by
  by_cases h : i < ctx.hiAt 0
  · exact ⟨_, .inl ⟨i - ctx.nP, by simp only [NestCtx.hiAt] at h; omega, by omega, rfl⟩⟩
  have hk : i - ctx.hiAt 0 < prog.reverse.length := by
    simp only [NestCtx.hiAt, List.length_reverse] at h hr ⊢
    omega
  exact ⟨_, .inr ⟨_, _, List.getElem?_eq_getElem hk, by omega, rfl⟩⟩

theorem Stack.read (S : J.Stack prog σ τ)
    (par : ∀ x ∈ J.ctx.params, ScB J.ctx.nP x) (sc : ProgScB J.ctx prog)
    {ds : List Expr} (hd : ∀ x ∈ ds, x.fvarsBelow (J.ctx.hiAt prog.length)) :
    keyVals J.M J.ψ (readArgs J.ctx prog ds) (prefixVal J.xs) = keyVals J.M J.ψ ds τ := by
  let sub := fun i => (nestHoleImg J.ctx prog i).getD (.fvar i (.sort .zero))
  have closed : ∀ i, i < J.ctx.hiAt prog.length → (sub i).looseBVarsBounded 0 = true := by
    intro i _
    unfold sub
    cases he : nestHoleImg J.ctx prog i with
    | none => rfl
    | some a => exact ((ConLeche.nestHoleImg_scb par prog sc).1 i a he).2
  have eq : ∀ i, i < J.ctx.hiAt prog.length → ∀ ty,
      Expr.ErasedEq ((nestHoleImg J.ctx prog i).getD (.fvar i ty)) (sub i) := by
    intro i _ ty
    unfold sub
    cases nestHoleImg J.ctx prog i with
    | none => rfl
    | some e => exact Expr.ErasedEq.rfl _
  unfold keyVals readArgs
  rw [List.map_map]
  refine List.map_congr_left fun x hx => ?_
  dsimp only [Function.comp_apply]
  rw [eval_erasedEq _ (Expr.replaceFVars_erasedEq_substFvars (D := 0) eq x (hd x hx)) ρ₀,
    eval_substFvars closed]
  refine eval_congr_σ (fun i hi => ?_) ρ₀ (hd x hx)
  rw [substFvarsVal, ite_eq_left hi]
  unfold sub
  by_cases hp : i < J.ctx.nP
  · rw [ConLeche.nestHoleImg_lt_nP hp, Option.getD_none, eval_fvar, ← S.param i hp]
    exact S.agree i fun h => absurd h.1 (Nat.not_le_of_lt hp)
  have ⟨_, hn⟩ := holeAt (Nat.le_of_not_lt hp) hi
  have ⟨_, _, _, he, v⟩ := S.hole _ _ hn
  rw [he, Option.getD_some]
  exact v.value

theorem groupImage {ctx : NestCtx} {us : List Level} {ds : List Expr}
    (hd : ∀ x ∈ ds, x.fvarsBelow (ctx.hiAt prog.length))
    {grp : List (Name × Expr)} {i : Nat} (hi : i < grp.length) :
    nestHoleImg ctx ((grpNews us ds (ctx.hiAt prog.length) grp).reverse ++ prog)
      (ctx.hiAt prog.length + i) =
      some (Expr.mkAppN (.const grp[i].1 us) (readArgs ctx prog ds)) := by
  let news := grpNews us ds (ctx.hiAt prog.length) grp
  have hl : news.length = grp.length := by simp [news, grpNews]
  have he : (news.reverse ++ prog).reverse[prog.length + i]? = some
      (⟨⟨grp[i].1, us, ds⟩, ctx.hiAt prog.length, grp[i].2.piBinders.1.length⟩ : NestHole) := by
    rw [List.reverse_append, List.reverse_reverse, List.getElem?_append_right (by simp),
      List.length_reverse, Nat.add_sub_cancel_left]
    simp [news, grpNews, hi]
  have h := ConLeche.nestHoleImg_frame (ctx := ctx) he
  rw [show ctx.hiAt (prog.length + i) = ctx.hiAt prog.length + i by simp [NestCtx.hiAt, Nat.add_assoc],
    List.length_append, List.length_reverse, show news.length + prog.length - (prog.length + i)
      = news.length - i by omega, List.drop_append_of_le_length (by simp)] at h
  unfold readArgs
  rw [h]
  congr 2
  exact readArgs_append _ (news.reverse.drop (news.length - i)) hd

variable {env : Env} {m : EnvModel V env} {us : List Level} {ds : List Expr}
  {grp : List (Name × Expr)} {D : LfpDatum V}

theorem Stack.push (S : J.Stack prog σ τ) (F : FrameAt m J.ctx prog us ds grp D)
    (hoff : OffBase env m.M) {Y Z : Nat → V}
    (slots : ∀ i (hi : i < grp.length),
      J.Slot (D.nIdx (D.names.idxOf grp[i].1))
        (D.holeVal (keyLv D J.ψ us) (keyVals m.M J.ψ ds σ) Y (D.names.idxOf grp[i].1))
        (D.holeVal (keyLv D J.ψ us) (keyVals m.M J.ψ ds τ) Z (D.names.idxOf grp[i].1))
        grp[i].1 us (readArgs J.ctx prog ds)) :
    J.Stack ((grpNews us ds (J.ctx.hiAt prog.length) grp).reverse ++ prog)
      (frFrame m J.ψ us ds grp D (J.ctx.hiAt prog.length) σ Y)
      (frFrame m J.ψ us ds grp D (J.ctx.hiAt prog.length) τ Z) where
  param i hi := (frFrame_lt (by simp only [NestCtx.hiAt]; omega)).trans (S.param i hi)
  agree i hi := by
    rw [hiAt_frame'] at hi
    by_cases h : i < J.ctx.hiAt prog.length
    · rw [frFrame_lt h, frFrame_lt h]
      exact S.agree i fun ha => hi ⟨ha.1, by omega⟩
    have : J.ctx.nP ≤ J.ctx.hiAt prog.length := by simp only [NestCtx.hiAt]; omega
    rw [frFrame_ge (by omega), frFrame_ge (by omega)]
  hole i n h := by
    by_cases hi : i < J.ctx.hiAt prog.length
    · rw [ConLeche.nestHoleImg_suffix _ _ hi, frFrame_lt hi, frFrame_lt hi]
      exact S.hole _ _ (holeQS_down h hi)
    have ⟨k, hk, hn⟩ := holeQS_up h (Nat.le_of_not_lt hi)
    have hj := (List.getElem?_eq_some_iff.mp hk).1
    rw [grpNews_length'] at hj
    generalize he : i - J.ctx.hiAt prog.length = j at hk hj
    rw [grpNews, List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some,
      Option.some.injEq] at hk
    subst k
    change n = grp[j].2.piBinders.1.length at hn
    rw [hn, (F.keyInst hoff hj).2.2.2.1, show i = J.ctx.hiAt prog.length + j by omega,
      frFrame_hole hj, frFrame_hole hj]
    exact ⟨_, _, _, groupImage (fun x hx => (F.key x hx).2.1.fvarsBelow) hj, slots j hj⟩

end ConLeche.Model.ClassCalls
