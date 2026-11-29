module

public import ConLeche.Model.Inductives.TargetNodeTie
public import ConLeche.Model.Env.LfpFormerS
public import ConLeche.Model.Inductives.TargetNodeList
public import ConLeche.Verify.Inductives.PosKeyLeaves
public import ConLeche.Model.Inductives.ContHoleTyS
import ConLeche.Model.Inductives.TargetNodeRb
import ConLeche.Model.Inductives.ContAccS
import ConLeche.Verify.Inductives.HoleImg
import ConLeche.Verify.Inductives.NestNfScope
import ConLeche.Verify.Inductives.NestContInv
import ConLeche.Verify.Inductives.NestScope
import ConLeche.Verify.Leaves
import ConLeche.Verify.InferLeaves
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.Cached.Erase

public section

/-!
# The true valuation of a frame stack, at the member holes (task NOTERM, Gen bulk W12)

A node's true valuation (`nodeValS`, `TargetNodeTie.lean`) values every hole by its read-back
image at the prefix.  Below the frames (`l < ctx.hiAt 0`) the frame stack does not matter
(`nodeValS_below`), and a member hole `ctx.nP + m` holds the member's former at the block's own
levels applied to the prefix's parameters (`nodeValS_member`), which at a recorded block whose
parameters the prefix fits is the member's hole value at the carrier (`nodeValS_member_holeVal`,
`EnvModelS.former_app_eq`).

**The stack's leaves, placed** (`StackPlacedS`): every leaf a frame stack provides
(`StackLeaf`, `Verify/Inductives/PosKeyLeaves.lean`) has its true value in its graded type.  A
listed node's key (`NodeLeafOk`, `posD_leafOk`) is then placed at its true valuation
(`nodeKeyPlacedS_of_stack`), the form the admissible frames' `top` and the walk's monotonicity
read (`NodeKeyPlacedS`).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (FitsS)
open ConLeche (Env Expr Name Level NestCtx NestHole ρ₀)

universe w

variable {V : Type w} [SetTheory V]

/-- **Below the frames the stack does not matter.** -/
theorem nodeValS_below (M : Name → List Nat → V) (ψ : Name → Nat) (ctx : NestCtx)
    (prog : List NestHole) (xs : List V) {l : Nat} (hl : l < ctx.hiAt 0) :
    nodeValS M ψ ctx prog xs l = nodeValS M ψ ctx [] xs l := by
  unfold nodeValS replVal
  have := nestHoleImg_append (ctx := ctx) prog [] (v := l) (by simpa using hl)
  rw [List.append_nil] at this
  rw [this]

/-- **A member hole's true value**: the member's former at the block's own levels applied to the
prefix's parameters (the canonical parameters are the variables `0 ..< nP`). -/
theorem nodeValS_member (M : Name → List Nat → V) (ψ : Name → Nat) (ctx : NestCtx)
    (prog : List NestHole) (xs : List V)
    (hpar : ∀ (i : Nat) (x : Expr), ctx.params[i]? = some x → ∃ ty, x = .fvar i ty)
    (hplen : ctx.params.length = ctx.nP) (hxs : ctx.nP ≤ xs.length) {m : Nat}
    (hm : m < ctx.names.length) :
    nodeValS M ψ ctx prog xs (ctx.nP + m) =
      appList (M (ctx.names.getD m .anonymous) (ctx.lps.map ψ)) (xs.take ctx.nP) := by
  have hl : ctx.nP + m < ctx.hiAt 0 := by simp only [NestCtx.hiAt]; omega
  rw [nodeValS_below M ψ ctx prog xs hl]
  unfold nodeValS replVal
  simp only [ConLeche.nestHoleImg]
  rw [ite_eq_left (⟨by omega, hl⟩ : ctx.nP ≤ ctx.nP + m ∧ ctx.nP + m < ctx.hiAt 0),
    show ctx.nP + m - ctx.nP = m by omega]
  simp only
  rw [eval_mkAppN, eval_const, List.map_map]
  have hlv : (Level.eval ψ ∘ Level.param) = ψ := rfl
  rw [hlv, appList]
  have hps : ctx.params.map (eval M ψ (prefixVal xs) ρ₀) = xs.take ctx.nP := by
    refine List.ext_getElem (by simp [hplen]; omega) fun i h1 h2 => ?_
    rw [List.getElem_map, List.getElem_take]
    obtain ⟨ty, he⟩ := hpar i _ (List.getElem?_eq_getElem (by simpa using h1))
    rw [he, eval_fvar]
    simp only [prefixVal, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
      (show i < xs.length by simp at h1; omega), Option.getD_some]
  rw [← hps, List.foldl_map]

/-- **A member hole's true value is its hole value at the carrier** (`former_app_eq`): at a
recorded block whose `m`-th member is the context's, at the block's level values and fitting
parameters. -/
theorem nodeValS_member_holeVal {env : Env} (m₀ : EnvModelS V env) {DB : LfpDatumS V}
    (hDB : DB ∈ m₀.lfpBlocks) (ψ : Name → Nat) (ctx : NestCtx) (prog : List NestHole)
    (xs : List V)
    (hpar : ∀ (i : Nat) (x : Expr), ctx.params[i]? = some x → ∃ ty, x = .fvar i ty)
    (hplen : ctx.params.length = ctx.nP) (hxs : ctx.nP ≤ xs.length) {m : Nat}
    (hm : m < ctx.names.length) (hmk : m < DB.k)
    (hname : ctx.names.getD m .anonymous = DB.member m) (hlps : ctx.lps = DB.lps)
    (hfit : FitsS (DB.params ψ) (xs.take ctx.nP)) :
    nodeValS m₀.M ψ ctx prog xs (ctx.nP + m) =
      DB.holeVal ψ (xs.take ctx.nP) (DB.carrier ψ (xs.take ctx.nP)) m := by
  rw [nodeValS_member m₀.M ψ ctx prog xs hpar hplen hxs hm, hname, hlps]
  exact m₀.former_app_eq hDB hmk hfit

/-- **Every leaf of the frame stack `prog` is placed at the stack's true valuation**: the leaf
types read in the model `Mt` (the walk's), the true valuation's hole values in the model `Mv`
(the list's). -/
@[expose] def StackPlacedS (Mt Mv : Name → List Nat → V) (ψ : Name → Nat)
    (ops : ConLeche.CheckerOps ConLeche.CheckM) (env : Env) (ctx : NestCtx)
    (prog : List NestHole) (xs : List V) : Prop :=
  ∀ l, ConLeche.StackLeaf ops env ctx prog l →
    nodeValS Mv ψ ctx prog xs l.1 ∈ˢ eval Mt ψ (nodeValS Mv ψ ctx prog xs) ρ₀ l.2 ∧
      WellDenotedTy Mt ψ (nodeValS Mv ψ ctx prog xs) ρ₀ l.2

/-- **The base of a frame stack, placed** (the canonical parameters and the member holes, at
the empty stack's true valuation, their leaves' annotations bvar-closed). -/
@[expose] def StackBasePlacedS (Mt Mv : Name → List Nat → V) (ψ : Name → Nat) (ctx : NestCtx)
    (xs : List V) : Prop :=
  ∀ hs, ConLeche.nestHoles ctx = some hs → ∀ x ∈ ctx.params ++ hs,
    Expr.WScoped (ctx.hiAt 0) x ∧ ConLeche.Expr.LeavesBounded x ∧
      FvarsOk Mt ψ (nodeValS Mv ψ ctx [] xs) x

theorem progScB_drop {ctx : NestCtx} :
    ∀ {prog : List NestHole}, ConLeche.ProgScB ctx prog → ∀ k, ConLeche.ProgScB ctx (prog.drop k)
  | [], _, k => by simp [ConLeche.ProgScB]
  | _ :: _, h, 0 => h
  | _ :: _, h, k + 1 => progScB_drop h.2 k

/-- **A frame hole's true value**: its container applied to its key's values at the true
valuation. -/
theorem nodeValS_frame (M : Name → List Nat → V) (ψ : Name → Nat) {ctx : NestCtx}
    (hpar : ∀ x ∈ ctx.params, ConLeche.ScB ctx.nP x) {prog : List NestHole}
    (hsc : ConLeche.ProgScB ctx prog) (xs : List V) {j : Nat} {hk : NestHole}
    (hj : prog.reverse[j]? = some hk) (hb : ∀ x ∈ hk.key.ds, Expr.WScoped (ctx.hiAt j) x) :
    nodeValS M ψ ctx prog xs (ctx.hiAt j) =
      appList (eval M ψ (nodeValS M ψ ctx prog xs) ρ₀ (.const hk.key.cname hk.key.lvls))
        (hk.key.ds.map (eval M ψ (nodeValS M ψ ctx prog xs) ρ₀)) := by
  have hjl : j < prog.length := by
    have := (List.getElem?_eq_some_iff.mp hj).1; simpa using this
  have hsplit : prog = prog.take (prog.length - j) ++ prog.drop (prog.length - j) :=
    (List.take_append_drop _ _).symm
  have hBl : (prog.drop (prog.length - j)).length = j := by simp; omega
  have hscB := progScB_drop hsc (prog.length - j)
  have hag : ∀ l, l < ctx.hiAt j →
      nodeValS M ψ ctx (prog.drop (prog.length - j)) xs l = nodeValS M ψ ctx prog xs l := by
    intro l hl
    unfold nodeValS replVal
    conv => rhs; rw [hsplit]
    rw [nestHoleImg_append _ _ (by rw [hBl]; exact hl)]
  have h1 : nodeValS M ψ ctx prog xs (ctx.hiAt j) = eval M ψ (prefixVal xs) ρ₀
      (Expr.mkAppN (.const hk.key.cname hk.key.lvls) (hk.key.ds.map
        (·.replaceFVars (ConLeche.nestHoleImg ctx (prog.drop (prog.length - j)))))) := by
    unfold nodeValS replVal
    rw [ConLeche.nestHoleImg_frame hj]
  have h2 : ∀ x ∈ hk.key.ds, eval M ψ (prefixVal xs) ρ₀
      (x.replaceFVars (ConLeche.nestHoleImg ctx (prog.drop (prog.length - j)))) =
      eval M ψ (nodeValS M ψ ctx prog xs) ρ₀ x := by
    intro x hx
    rw [eval_replaceFVars (fun i y h => ((ConLeche.nestHoleImg_scb hpar _ hscB).1 i y h).2)]
    exact eval_congr_σ hag ρ₀ (hb x hx).fvarsBelow
  rw [h1, eval_mkAppN, eval_const, eval_const, appList, ← List.map_congr_left h2]
  simp only [List.foldl_map]

/-- **A stack leaf's annotation is bvar-closed** (a base leaf by `StackBasePlacedS`'s scoping, a
frame hole's by its instance type: the family telescope at a bvar-closed key). -/
theorem stackLeaf_bounded {M₀ Mv : Name → List Nat → V} {ψ : Name → Nat} {env : Env}
    (henv : ConLeche.EnvWF env) {ctx : NestCtx} (hfind : ∀ n, ctx.find? n = env.find? n)
    {prog : List NestHole} {xs : List V}
    (hbase : StackBasePlacedS M₀ Mv ψ ctx xs)
    (hS : ConLeche.StackOk (pureOps .verified) env ctx prog) {l : Nat × Expr}
    (hl : ConLeche.StackLeaf (pureOps .verified) env ctx prog l) :
    l.2.looseBVarsBounded 0 = true := by
  rcases hl with ⟨hs, hhs, a, ha, hla⟩ | ⟨j, hk, hj, -, nI, hnI⟩
  · exact (hbase hs hhs a ha).2.1 l hla
  · obtain ⟨-, -, -, hx⟩ := hS j hk hj
    obtain ⟨cvC, capsC, tyC, hfC, hfam, hF⟩ := ConLeche.nestInstType_inv hnI
    have hwfc := henv.consts _ (ConLeche.Env.find?_mem (by rw [← hfind]; exact hfC))
    have hbT : tyC.looseBVarsBounded 0 = true :=
      ConLeche.familyTelescope_bounded (fun d e w hw he => ConLeche.whnf_looseBVars henv hw he)
        hfam hwfc.2.2.2.1
    exact ConLeche.looseBVarsBounded_instPisWith
      (fun x hx' => ConLeche.Expr.bvarB_le (Nat.le_of_eq (hx x hx').2.1))
      (by rw [Expr.looseBVarsBounded_instantiateLevelParams]; exact hbT) hF.inst

/-- **The frame stack's leaves are placed at its true valuation, from the frame-hole step**
(see the module docstring): by strong induction on the leaf's level — a base leaf by
`StackBasePlacedS` (below the frames the stack does not matter, `nodeValS_below`), a frame
hole by its value, the container applied to the key at the true valuation (`nodeValS_frame`),
which the step `hhole` puts in its instance type where the key's leaves (lower stack leaves)
are placed.  The stack is checked at the walk's environment `envW`; the model `Mt` reads the
types, the model `Mv` values the holes, agreeing with `Mt` on every frame's container and key
(`hcon`, `hdsM`). -/
theorem stackPlacedS_gen {envW : Env} (henvW : ConLeche.EnvWF envW) {ctx : NestCtx}
    (hfindW : ∀ n, ctx.find? n = envW.find? n)
    (hpar : ∀ x ∈ ctx.params, ConLeche.ScB ctx.nP x) {Mt Mv : Name → List Nat → V}
    {ψ : Name → Nat} {prog : List NestHole} {xs : List V} (hsc : ConLeche.ProgScB ctx prog)
    (hS : ConLeche.StackOk (pureOps .verified) envW ctx prog)
    (hbase : StackBasePlacedS Mt Mv ψ ctx xs)
    (hcon : ∀ hk ∈ prog, Mv hk.key.cname = Mt hk.key.cname)
    (hdsM : ∀ hk ∈ prog, ∀ x ∈ hk.key.ds, ∀ σ : Nat → V,
      eval Mv ψ σ ρ₀ x = eval Mt ψ σ ρ₀ x)
    (hhole : ∀ (j : Nat) (hk : NestHole), prog.reverse[j]? = some hk → ∀ nI cty,
      ConLeche.nestInstType (m := ConLeche.CheckM) ctx (pureOps .verified) envW hk.base hk.key
        = .ok (nI, cty) →
      ConLeche.familyKeyCheck (pureOps .verified) envW ctx.find? hk.base hk.key.cname
        hk.key.lvls hk.key.ds = .ok () →
      (∀ x ∈ hk.key.ds, Frame hk.base x) → ∀ σ : Nat → V,
      (∀ x ∈ hk.key.ds, FvarsOk Mt ψ σ x) →
      appList (eval Mt ψ σ ρ₀ (.const hk.key.cname hk.key.lvls))
          (hk.key.ds.map (eval Mt ψ σ ρ₀)) ∈ˢ eval Mt ψ σ ρ₀ cty ∧
        WellDenotedTy Mt ψ σ ρ₀ cty) :
    StackPlacedS Mt Mv ψ (pureOps .verified) envW ctx prog xs := by
  generalize hσ : nodeValS Mv ψ ctx prog xs = σ
  have key : ∀ n, ∀ l, ConLeche.StackLeaf (pureOps .verified) envW ctx prog l → l.1 < n →
      σ l.1 ∈ˢ eval Mt ψ σ ρ₀ l.2 ∧ WellDenotedTy Mt ψ σ ρ₀ l.2 := by
    intro n
    induction n with
    | zero => intro l _ h; omega
    | succ n ih =>
      intro l hl hn
      rcases hl with ⟨hs, hhs, a, ha, hla⟩ | ⟨j, hk, hj, h1, nI, hnI⟩
      · obtain ⟨haw, -, hok⟩ := hbase hs hhs a ha
        have hag : ∀ l, l < ctx.hiAt 0 → nodeValS Mv ψ ctx [] xs l = σ l := fun l hl => by
          rw [← hσ]; exact (nodeValS_below Mv ψ ctx prog xs hl).symm
        exact FvarsOk.congr_σS hag haw hok l hla
      · obtain ⟨hb, -, hkty, hx⟩ := hS j hk hj
        have hjH : ctx.hiAt 0 + j = ctx.hiAt j := by simp only [NestCtx.hiAt]; omega
        have hkm : hk ∈ prog := List.mem_reverse.mp (List.mem_of_getElem? hj)
        have hσds : ∀ x ∈ hk.key.ds, FvarsOk Mt ψ σ x := by
          intro x hx' l' hl'
          have hlt := (Expr.WScoped_leaves x (hx x hx').1 l' hl').1
          exact ih l' ((hx x hx').2.2 l' hl') (by omega)
        have hfr : ∀ x ∈ hk.key.ds, Frame hk.base x := fun x hx' =>
          ⟨(hx x hx').1, ConLeche.Expr.bvarB_le (Nat.le_of_eq (hx x hx').2.1),
            fun l' hl' => stackLeaf_bounded henvW hfindW hbase hS ((hx x hx').2.2 l' hl')⟩
        obtain ⟨hmem, hty⟩ := hhole j hk hj nI l.2 hnI hkty hfr σ hσds
        have hv : σ l.1 = appList (eval Mt ψ σ ρ₀ (.const hk.key.cname hk.key.lvls))
            (hk.key.ds.map (eval Mt ψ σ ρ₀)) := by
          rw [h1, hjH, ← hσ, nodeValS_frame Mv ψ hpar hsc xs hj
            (fun x hx' => Expr.WScoped.mono (by omega) (hx x hx').1), hσ]
          simp only [eval_const, hcon hk hkm]
          exact congrArg _ (List.map_congr_left fun x hx' => hdsM hk hkm x hx' σ)
        rw [hv]
        exact ⟨hmem, hty⟩
  intro l hl
  rw [hσ]
  exact key (l.1 + 1) l hl (Nat.lt_succ_self _)

/-- **The frame stack's leaves are placed at its true valuation**, the stack checked at the
walk model's own environment (`stackPlacedS_gen` at `frameHole_mem`). -/
theorem stackPlacedS_of {env : Env} (m : EnvModelS V env) (hoff : OffBase env m.M)
    {ctx : NestCtx} (hfind : ∀ n, ctx.find? n = env.find? n)
    (hpar : ∀ x ∈ ctx.params, ConLeche.ScB ctx.nP x) {Mv : Name → List Nat → V}
    {ψ : Name → Nat} {prog : List NestHole} {xs : List V} (hsc : ConLeche.ProgScB ctx prog)
    (hS : ConLeche.StackOk (pureOps .verified) env ctx prog)
    (hbase : StackBasePlacedS m.M Mv ψ ctx xs)
    (hcon : ∀ hk ∈ prog, Mv hk.key.cname = m.M hk.key.cname)
    (hdsM : ∀ hk ∈ prog, ∀ x ∈ hk.key.ds, ∀ σ : Nat → V,
      eval Mv ψ σ ρ₀ x = eval m.M ψ σ ρ₀ x) :
    StackPlacedS m.M Mv ψ (pureOps .verified) env ctx prog xs :=
  stackPlacedS_gen m.wf hfind hpar hsc hS hbase hcon hdsM
    fun _ _ _ _ _ hnI hkty hfr _ hσ =>
      let h := frameHole_mem m hoff hfind hnI hkty hfr hσ
      ⟨h.1, h.2.1⟩

/-- **A listed node's key is placed at its true valuation** from its stack's leaves: the key's
leaves are the stack's (`NodeLeafOk`), placed at the true valuation of the stack its frame is
derived under, which agrees with its own true valuation below that stack's holes (a cache hit's
key is below every frame hole, `nodeValS_below`). -/
theorem nodeKeyPlacedS_of_stack {M Mv : Name → List Nat → V} {ψ : Name → Nat}
    {ops : ConLeche.CheckerOps ConLeche.CheckM} {env : Env} {ctx : NestCtx} {xs : List V}
    {t : ConLeche.PosTree} (hL : ConLeche.NodeLeafOk ops env ctx t)
    (hanc : t.anc = t.occ ∨ t.anc = [])
    (hsc : ∀ x ∈ t.key.ds, Expr.WScoped (ctx.hiAt t.anc.length) x)
    (hP : StackPlacedS M Mv ψ ops env ctx t.anc xs) :
    NodeKeyPlacedS M ψ t (nodeValS Mv ψ ctx t.occ xs) := by
  have hag : ∀ l, l < ctx.hiAt t.anc.length →
      nodeValS Mv ψ ctx t.anc xs l = nodeValS Mv ψ ctx t.occ xs l := by
    intro l hl
    rcases hanc with h | h
    · rw [h]
    · rw [h] at hl ⊢
      exact (nodeValS_below Mv ψ ctx t.occ xs hl).symm
  intro x hx
  exact FvarsOk.congr_σS hag (hsc x hx) fun l hl => hP l (hL.2 x hx l hl)

end ConLeche.Model
