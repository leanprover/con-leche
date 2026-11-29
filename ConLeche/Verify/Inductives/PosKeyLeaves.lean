module

public import ConLeche.Verify.Inductives.PosNodes
public import ConLeche.Verify.Inductives.NestContInv
public import ConLeche.Verify.EnvWF
import ConLeche.Verify.Leaves
import ConLeche.Verify.InferLeaves
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.Inductives.ReplaceApps

public section

/-!
# The leaves of the positivity walk's keys (task NOTERM, Gen bulk W12)

Every free-variable leaf of a node's key is one the walk's context or the node's frame stack
provides (`StackLeaf`): a leaf of a canonical parameter or of a member hole (`nestHoles`), or a
frame hole of the stack — the variable `hiAt 0 + j` of the stack's `j`-th hole (innermost last),
annotated by the hole's instance type (`nestInstType` at the hole's key, what the frame rule
typed the hole by, `grpHoles`).  Along the stack each hole was checked (`StackOk`): its instance
type exists, its key passes `familyKeyCheck`, its parameters are scoped below the hole's base and
their leaves are such leaves.  `posD_leafOk` proves both of every node of a derivation
(`NodeLeafOk`), by induction on the derivation: the walk reduces (`whnf` only shrinks the leaf
closure), opens binders above the stack's holes (never a key's leaf: keys are scoped below
them), and instantiates crests at a key and at the frame's holes (`fvarLeaves_nestCrest`).

The true valuation's reading of these leaves (each leaf's value in its type) is the semantic
half (`Model/Inductives/NodeTrueValS.lean`).
-/

namespace ConLeche

/-- **A leaf a frame stack provides** (see the module docstring). -/
@[expose] def StackLeaf (ops : CheckerOps CheckM) (env : Env) (ctx : NestCtx)
    (prog : List NestHole) (l : Nat × Expr) : Prop :=
  (∃ hs, nestHoles ctx = some hs ∧ ∃ a ∈ ctx.params ++ hs, l ∈ a.fvarLeaves) ∨
  (∃ (j : Nat) (hk : NestHole), prog.reverse[j]? = some hk ∧ l.1 = ctx.hiAt 0 + j ∧
    ∃ nI, nestInstType (m := CheckM) ctx ops env hk.base hk.key = .ok (nI, l.2))

/-- **A stack hole's origin** (the frame rule that pushed it): its instance type at the hole's
own index count, and the frame's head `h` — off the members, not the quotient, a container at
the key's parameter count — whose recorded block (`nestBlockOf`) holds the hole's container. -/
@[expose] def StackHoleOk (ops : CheckerOps CheckM) (env : Env) (ctx : NestCtx) (hk : NestHole) :
    Prop :=
  (∃ cty, nestInstType (m := CheckM) ctx ops env hk.base hk.key = .ok (hk.nIdx, cty)) ∧
  ∃ h L, ctx.names.contains h = false ∧ h ≠ quotName ∧
    nestContainer ctx h = some (hk.key.ds.length, L) ∧
    (hk.key.cname = h ∨ (nestBlockOf ctx h).contains hk.key.cname = true)

/-- **A checked frame stack** (see the module docstring). -/
@[expose] def StackOk (ops : CheckerOps CheckM) (env : Env) (ctx : NestCtx)
    (prog : List NestHole) : Prop :=
  ∀ (j : Nat) (hk : NestHole), prog.reverse[j]? = some hk →
    hk.base ≤ ctx.hiAt 0 + j ∧
    StackHoleOk ops env ctx hk ∧
    familyKeyCheck ops env ctx.find? hk.base hk.key.cname hk.key.lvls hk.key.ds = .ok () ∧
    ∀ x ∈ hk.key.ds, Expr.WScoped hk.base x ∧ x.bvarB = 0 ∧
      ∀ l ∈ x.fvarLeaves, StackLeaf ops env ctx prog l

/-- **A node's key leaves are its stack's**, the stack checked. -/
@[expose] def NodeLeafOk (ops : CheckerOps CheckM) (env : Env) (ctx : NestCtx) (t : PosTree) :
    Prop :=
  StackOk ops env ctx t.anc ∧ ∀ x ∈ t.key.ds, ∀ l ∈ x.fvarLeaves, StackLeaf ops env ctx t.anc l

/-- The induction's motive. -/
@[expose] def PosJ.LeafOk (ops : CheckerOps CheckM) (env : Env) (ctx : NestCtx) :
    PosJ → List PosTree → Prop
  | .field prog dep _ e _ _, ts => StackOk ops env ctx prog → ctx.hiAt prog.length ≤ dep →
      (∀ l ∈ e.fvarLeaves, l.1 < ctx.hiAt prog.length → StackLeaf ops env ctx prog l) →
      ∀ t ∈ PosTree.forest ts, NodeLeafOk ops env ctx t
  | .tele prog base _ _ cur _ _ _, ts => StackOk ops env ctx prog →
      ctx.hiAt prog.length ≤ base →
      (∀ l ∈ cur.fvarLeaves, l.1 < ctx.hiAt prog.length → StackLeaf ops env ctx prog l) →
      ∀ t ∈ PosTree.forest ts, NodeLeafOk ops env ctx t
  | .ctors prog hi _ ds names holes cs, ts => StackOk ops env ctx prog →
      hi = ctx.hiAt prog.length → names.length ≤ holes.length →
      (∀ x ∈ ds ++ holes, ∀ l ∈ x.fvarLeaves, StackLeaf ops env ctx prog l) →
      (∀ x ∈ cs, x.1.type.hasFvar = false) →
      ∀ t ∈ PosTree.forest ts, NodeLeafOk ops env ctx t
  | .frame prog _ ds _, ts => StackOk ops env ctx prog →
      (∀ x ∈ ds, Expr.WScoped (ctx.hiAt prog.length) x ∧ x.bvarB = 0 ∧
        ∀ l ∈ x.fvarLeaves, StackLeaf ops env ctx prog l) →
      ∀ t ∈ PosTree.forest ts, NodeLeafOk ops env ctx t
  | .seed _, ts => (∃ hs, nestHoles ctx = some hs) →
      ∀ t ∈ PosTree.forest ts, NodeLeafOk ops env ctx t

section Lemmas

variable {ops : CheckerOps CheckM} {env : Env} {ctx : NestCtx}

/-- A stack's leaves are its extensions'. -/
theorem StackLeaf.ext {prog news : List NestHole} {l : Nat × Expr}
    (h : StackLeaf ops env ctx prog l) : StackLeaf ops env ctx (news.reverse ++ prog) l := by
  rcases h with h | ⟨j, hk, hj, h1, h2⟩
  · exact Or.inl h
  · refine Or.inr ⟨j, hk, ?_, h1, h2⟩
    have hjl : j < prog.reverse.length := (List.getElem?_eq_some_iff.mp hj).1
    rw [List.reverse_append, List.reverse_reverse, List.getElem?_append_left hjl]
    exact hj

/-- A stack's leaves below the frame holes are the empty stack's. -/
theorem StackLeaf.nil {prog : List NestHole} {l : Nat × Expr}
    (h : StackLeaf ops env ctx prog l) (hl : l.1 < ctx.hiAt 0) : StackLeaf ops env ctx [] l := by
  rcases h with h | ⟨j, hk, -, h1, -⟩
  · exact Or.inl h
  · omega

theorem StackOk.nil : StackOk ops env ctx [] := fun j hk h => by simp at h

/-- A container's instance type has the key's leaves only. -/
theorem nestInstType_leaves {mode : CheckMode} (henv : EnvWF env)
    (hfind : ∀ n cv caps, ctx.find? n = some (.indInfo cv caps) → cv.type.hasFvar = false)
    {hi : Nat} {key : NestKey} {nI : Nat} {cty : Expr}
    (h : nestInstType (m := CheckM) ctx (pureOps mode) env hi key = .ok (nI, cty)) :
    ∀ l ∈ cty.fvarLeaves, ∃ x ∈ key.ds, l ∈ x.fvarLeaves := by
  obtain ⟨cvC, caps, tyC, hf, hfam, hF⟩ := nestInstType_inv h
  have hcl : tyC.hasFvar = false :=
    familyTelescope_hasFvar (fun d e w hw he => whnf_WScoped henv hw he) hfam
      (hfind _ _ _ hf)
  intro l hl
  rcases fvarLeaves_instPisWith hF.inst l hl with h' | h'
  · rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar
      (by rw [Expr.hasFvar_instantiateLevelParams]; exact hcl)] at h'
    exact absurd h' List.not_mem_nil
  · exact h'

/-- The containers' constructors a group reads, by member. -/
theorem groupCtors_mem_of {nPc : Nat} :
    ∀ {names : List Name} {ctors : List (ConstantVal × Nat)},
      groupCtors ctx nPc names = some ctors → ∀ x ∈ ctors,
        ∃ C nP' L, nestContainer ctx C = some (nP', L) ∧ x ∈ L
  | [], ctors, h, x, hx => by
    simp only [groupCtors, Option.some.injEq] at h; subst h; exact nomatch hx
  | c :: cs, ctors, h, x, hx => by
    unfold groupCtors at h
    split at h
    · rename_i nP₁ L₁ hc
      split at h
      · obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.mp h
        rcases List.mem_append.mp hx with hx | hx
        · exact ⟨c, nP₁, L₁, hc, hx⟩
        · exact groupCtors_mem_of hrest x hx
      · exact nomatch h
    · exact nomatch h

end Lemmas

/-- **Every node of a derivation has its stack's key leaves** (see the module docstring): the
walk's environment well formed, its containers' types and constructor types closed. -/
theorem posD_leafOk {mode : CheckMode} {env : Env} {ctx : NestCtx} (henv : EnvWF env)
    (hfind : ∀ n cv caps, ctx.find? n = some (.indInfo cv caps) → cv.type.hasFvar = false)
    (hcl : ∀ C nP L, nestContainer ctx C = some (nP, L) → ∀ x ∈ L, x.1.type.hasFvar = false) :
    ∀ {J : PosJ} {ts : List PosTree}, PosD (pureOps mode) env ctx J ts →
      J.LeafOk (pureOps mode) env ctx ts := by
  intro J ts h
  induction h with
  | const => intro _ _ _ t ht; exact nomatch ht
  | @pi prog dep kb e a b k nb ts hw hocc ha hb ih =>
    intro hS hd hl
    refine ih hS (by omega) fun l hl' hlt => ?_
    have hwl := whnf_fvarLeaves henv hw
    rcases Expr.fvarLeaves_instantiate1 b 0 hl' with h | h
    · exact hl l (hwl l (by simp only [Expr.fvarLeaves, List.mem_append]; exact Or.inr h)) hlt
    · simp only [Expr.fvarLeaves, List.mem_cons] at h
      rcases h with rfl | h
      · simp at hlt; omega
      · exact hl l (hwl l (by simp only [Expr.fvarLeaves, List.mem_append]; exact Or.inl h)) hlt
  | hole => intro _ _ _ t ht; exact nomatch ht
  | frameHole => intro _ _ _ t ht; exact nomatch ht
  | @contNew prog dep kb e w n us L nPc nI cty grp ts hw hocc hfn hnm hq hlen hquot hidx hds hdsw
      hnI hhead hsc hfr ih =>
    intro hS hd hl
    have hwl := whnf_fvarLeaves henv hw
    have hkl : ∀ x ∈ w.getAppArgs.take nPc, ∀ l ∈ x.fvarLeaves, StackLeaf (pureOps mode) env ctx
        prog l := fun x hx l hlx =>
      hl l (hwl l (fvarLeaves_getAppArgs (List.mem_of_mem_take hx) l hlx))
        (Expr.WScoped_leaves x (hdsw x hx) l hlx).1
    intro t ht
    simp only [PosTree.forest, List.append_nil] at ht
    rcases PosTree.mem_nodes.mp ht with rfl | ht
    · exact ⟨hS, hkl⟩
    · exact ih hS (fun x hx => ⟨hdsw x hx, (hds x hx).1, hkl x hx⟩) t ht
  | @contHit prog dep kb e w n us L nPc nI cty grp ts hw hocc hfn hnm hq hlen hquot hidx hds
      hdsw hnI hmem hfr ih =>
    intro hS hd hl
    have hwl := whnf_fvarLeaves henv hw
    have hkl : ∀ x ∈ w.getAppArgs.take nPc, ∀ l ∈ x.fvarLeaves,
        StackLeaf (pureOps mode) env ctx [] l := fun x hx l hlx => by
      have hlt := (Expr.WScoped_leaves x (hdsw x hx) l hlx).1
      refine (hl l (hwl l (fvarLeaves_getAppArgs (List.mem_of_mem_take hx) l hlx))
        (Nat.lt_of_lt_of_le hlt (by simp [NestCtx.hiAt]))).nil hlt
    intro t ht
    simp only [PosTree.forest, List.append_nil] at ht
    rcases PosTree.mem_nodes.mp ht with rfl | ht
    · exact ⟨StackOk.nil, hkl⟩
    · exact ih StackOk.nil (fun x hx => ⟨hdsw x hx, (hds x hx).1, hkl x hx⟩) t ht
  | @frame prog us ds grp ctors ts hne hhd hhdC hnd hinst hblk hgrp hctors hkty hwalk ih =>
    intro hS hds
    have hlen : (grpNews us ds (ctx.hiAt prog.length) grp).length = grp.length := by
      simp [grpNews]
    -- the new stack's leaves and holes
    have hnew : ∀ (i : Nat) (hi : i < grp.length),
        StackLeaf (pureOps mode) env ctx
          ((grpNews us ds (ctx.hiAt prog.length) grp).reverse ++ prog)
          (ctx.hiAt prog.length + i, grp[i].2) := by
      intro i hi
      refine Or.inr ⟨prog.length + i,
        { key := ⟨grp[i].1, us, ds⟩, base := ctx.hiAt prog.length,
          nIdx := grp[i].2.piBinders.1.length }, ?_, by simp only [NestCtx.hiAt]; omega, ?_⟩
      · rw [List.reverse_append, List.reverse_reverse,
          List.getElem?_append_right (by simp), List.length_reverse, Nat.add_sub_cancel_left]
        simp only [grpNews, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some]
      · simpa using hinst _ (List.getElem_mem hi)
    refine ih ?_
      (by rw [List.length_append, List.length_reverse, hlen]; simp only [NestCtx.hiAt]; omega)
      (by simp [grpHoles]) ?_
      (fun x hx => by
        obtain ⟨C, nP', L, hC, hxL⟩ := groupCtors_mem_of hctors x hx
        exact hcl C nP' L hC x hxL)
    · intro j hk hj
      rw [List.reverse_append, List.reverse_reverse] at hj
      by_cases hjp : j < prog.reverse.length
      · rw [List.getElem?_append_left hjp] at hj
        obtain ⟨h1, h2, h3, h4⟩ := hS j hk hj
        exact ⟨h1, h2, h3, fun x hx => ⟨(h4 x hx).1, (h4 x hx).2.1,
          fun l hl => ((h4 x hx).2.2 l hl).ext⟩⟩
      · rw [List.getElem?_append_right (by omega)] at hj
        have hjl : j - prog.reverse.length < grp.length := by
          have := (List.getElem?_eq_some_iff.mp hj).1; rwa [hlen] at this
        simp only [grpNews, List.getElem?_map, List.getElem?_eq_getElem hjl, Option.map_some,
          Option.some.injEq] at hj
        subst hj
        simp only [List.length_reverse] at hjp
        refine ⟨by simp only [NestCtx.hiAt]; omega, ⟨?_, ?_⟩, hkty _ (List.getElem_mem hjl),
          fun x hx => ⟨(hds x hx).1, (hds x hx).2.1, fun l hl => ((hds x hx).2.2 l hl).ext⟩⟩
        · obtain ⟨nI, h⟩ := hinst _ (List.getElem_mem hjl)
          obtain ⟨_, _, _, -, -, hFI⟩ := nestInstType_inv h
          exact ⟨_, hFI.count ▸ h⟩
        · obtain ⟨L, hL⟩ := hhdC
          refine ⟨(grp.headD default).1, L, hhd.1, hhd.2, hL, ?_⟩
          show grp[j - prog.reverse.length].1 = _ ∨ _
          generalize j - prog.reverse.length = i at hjl ⊢
          obtain ⟨p₀, ps₀, rfl⟩ := List.exists_cons_of_ne_nil hne
          cases i with
          | zero => simp
          | succ i =>
            right
            simp only [List.getElem_cons_succ]
            exact hblk _ (List.getElem_mem _)
    · intro x hx l hl
      rcases List.mem_append.mp hx with hx | hx
      · exact ((hds x hx).2.2 l hl).ext
      · simp only [grpHoles, List.mem_mapIdx] at hx
        obtain ⟨i, hi, rfl⟩ := hx
        simp only [Expr.fvarLeaves, List.mem_cons] at hl
        rcases hl with rfl | hl
        · exact hnew i hi
        · obtain ⟨nI, hnI⟩ := hinst _ (List.getElem_mem hi)
          obtain ⟨y, hy, hly⟩ := nestInstType_leaves henv hfind hnI l hl
          exact ((hds y hy).2.2 l hly).ext
  | ctorsNil => intro _ _ _ _ _ t ht; exact nomatch ht
  | @ctorsCons prog hi us ds names holes cv nF cs crest ty sv ks nds cur ts ts' hnd hcrest hty
      hsort htele hu4 hres hidx hrest ih₁ ih₂ =>
    intro hS hhi hnl hl hcs t ht
    rcases PosTree.mem_forest_append.mp ht with ht | ht
    · refine ih₁ hS (by omega) (fun l hl' _ => ?_) t ht
      have hc : (cv.type.instantiateLevelParams cv.levelParams us).hasFvar = false := by
        rw [Expr.hasFvar_instantiateLevelParams]; exact hcs _ List.mem_cons_self
      obtain ⟨a, ha, hla⟩ := fvarLeaves_nestCrest hc hnl hcrest l hl'
      exact hl a ha l hla
    · exact ih₂ hS hhi hnl hl (fun x hx => hcs x (List.mem_cons_of_mem _ hx)) t ht
  | teleNil => intro _ _ _ t ht; exact nomatch ht
  | @teleCons prog base nF j a b k nd ks nds res ts ts' ha hb ih₁ ih₂ =>
    intro hS hd hl t ht
    rcases PosTree.mem_forest_append.mp ht with ht | ht
    · refine ih₁ hS (by omega) (fun l hl' hlt => hl l ?_ hlt) t ht
      simp only [Expr.fvarLeaves, List.mem_append]; exact Or.inl hl'
    · refine ih₂ hS hd (fun l hl' hlt => ?_) t ht
      rcases Expr.fvarLeaves_instantiate1 b 0 hl' with h | h
      · exact hl l (by simp only [Expr.fvarLeaves, List.mem_append]; exact Or.inr h) hlt
      · simp only [Expr.fvarLeaves, List.mem_cons] at h
        rcases h with rfl | h
        · simp at hlt; omega
        · exact hl l (by simp only [Expr.fvarLeaves, List.mem_append]; exact Or.inl h) hlt
  | @seed n us ds L grp ts hnm hquot hC hds hdsw hleaf hmem hfr ih =>
    intro ⟨hs, hhs⟩
    have hkl : ∀ x ∈ ds, ∀ l ∈ x.fvarLeaves, StackLeaf (pureOps mode) env ctx [] l :=
      fun x hx l hl => Or.inl ⟨hs, hhs, hleaf x hx hs hhs l hl⟩
    intro t ht
    simp only [PosTree.forest, List.append_nil] at ht
    rcases PosTree.mem_nodes.mp ht with rfl | ht
    · exact ⟨StackOk.nil, hkl⟩
    · exact ih StackOk.nil (fun x hx => ⟨hdsw x hx, (hds x hx).1, hkl x hx⟩) t ht

end ConLeche
