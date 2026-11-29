module

public import ConLeche.Verify.Inductives.GenRecRun
public import ConLeche.Verify.Inductives.ClassGenScope
public import ConLeche.Verify.Inductives.RecCheckRun
import ConLeche.Verify.Inductives.PositivityInv
public import ConLeche.Verify.Inductives.PosNodes
public import ConLeche.Verify.Inductives.NestNfScope
import ConLeche.Verify.Cached.Erase
import ConLeche.Verify.Denote.IndFrame

public section

/-!
# Model-free facts of the generated stage's classes and context (task NOTERM, Gen bulk G10)

* `GenRecRun.cls_run` — every class of the generator is a class the run checked as a major
  (`ClassMajorRun`), with its table entries added (`classesNfs`);
* `GenRecRun.ctx_params_length` — the walk's canonical parameters number the block's;
* `GenRecRun.cls_nPc` — a class's parameter count is its parameters' (the `hnpc` of
  `GenDeclRun.genRun_decl_lfp`): a member's are the canonical parameters, an outside
  major's the major type's first `nPc` arguments;
* `GenRecRun.ctx_params_scb` — the canonical parameters are scoped below the block's parameter
  count (`NodeListFactsS.par`);
* `PosTree.forest_progScB` — every node of a derivation forest whose roots' stacks are scoped
  (at the walk's roots, empty) has a scoped stack (`NodeListFactsS.sc`): a kid's stack is its
  parent's ancestors' with the parent's group pushed, at the parent's key — scoped at the
  ancestors' depth by `PosNodeOk` (the ancestors being the parent's own stack or empty).
-/

namespace ConLeche

variable {mode : CheckMode} {fe₁ : FEnv} {env₁ : Env} {fe : FEnv} {p : BlockShape} {nb : Bool}
  {pos : NestState} {block : List ConstantInfo}
  {out : List (ConstantVal × TargetMajor × List Expr)}

/-- **Every class of the generator is a checked major** with its table entries. -/
theorem GenRecRun.cls_run (R : GenRecRun mode fe₁ env₁ fe p nb pos block out) {i : Nat}
    {M : TargetMajor} (hM : R.g.cls[i]? = some M) :
    ∃ M₀ key nfs, M = { M₀ with nfs := nfs } ∧
      Nonempty (ClassMajorRun mode fe p R.ctx.params key M₀) := by
  have hM' : R.Ms[i]? = some M := hM
  obtain ⟨hlen, hall⟩ := classesNfs_run R.hMs
  have hi : i < R.Ms₀.length := by
    rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hM').1
  obtain ⟨M₀, hM₀⟩ : ∃ M₀, R.Ms₀[i]? = some M₀ := ⟨_, List.getElem?_eq_getElem hi⟩
  obtain ⟨nfs, hMs, -⟩ := hall i M₀ hM₀
  rw [hM'] at hMs
  obtain rfl := Option.some.inj hMs
  obtain ⟨hlk, hmaj⟩ := R.majors
  have hik : i < R.keys.length := by rw [← hlk]; exact hi
  obtain ⟨key, hkey⟩ : ∃ key, R.keys[i]? = some key := ⟨_, List.getElem?_eq_getElem hik⟩
  obtain ⟨M₁, hM₁, hR⟩ := hmaj i key hkey
  rw [hM₀] at hM₁
  obtain rfl := Option.some.inj hM₁
  exact ⟨M₀, key, nfs, rfl, hR⟩

/-- **The walk's canonical parameters number the block's.** -/
theorem GenRecRun.ctx_params_length (R : GenRecRun mode fe₁ env₁ fe p nb pos block out) :
    R.ctx.params.length = p.nP ∧ R.ctx.nP = p.nP := by
  obtain ⟨cvTa0, fvsP, rest, -, hop, hctx, -⟩ := blockNestCtx_inv R.hctx
  rw [hctx]
  exact ⟨ConLeche.Verify.openPisAtFvars_length _ hop, rfl⟩

/-- **A class's parameter count is its parameters'** (`hnpc`). -/
theorem GenRecRun.cls_nPc (R : GenRecRun mode fe₁ env₁ fe p nb pos block out) (cls : Nat) :
    (R.g.cls.getD cls default).nPc = (R.g.cls.getD cls default).ds.length := by
  rw [List.getD_eq_getElem?_getD]
  cases hM : R.g.cls[cls]? with
  | none => rfl
  | some M =>
    obtain ⟨M₀, key, nfs, rfl, ⟨CR⟩⟩ := R.cls_run hM
    show M₀.nPc = M₀.ds.length
    cases hm : M₀.member with
    | none =>
      obtain ⟨-, -, -, -, -, -, hl, -⟩ := CR.major.outside_facts hm
      exact hl.symm
    | some t =>
      cases h : CR.major with
      | member I t' ms hfn ht hms hpar nfs' =>
        simp only [List.length_take, (R.ctx_params_length).1, Nat.min_self]
      | outside => simp at hm

/-- **The canonical parameters are scoped** below the block's parameter count. -/
theorem GenRecRun.ctx_params_scb (R : GenRecRun mode fe₁ env₁ fe p nb pos block out)
    (hg : ClassGenScoped R.g) : ∀ x ∈ R.ctx.params, ScB R.ctx.nP x := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hpi : R.g.params[i]? = some R.ctx.params[i] := List.getElem?_eq_getElem hi
  obtain ⟨ty, he, hty⟩ := hg.params i _ hpi
  have hlen : R.g.params.length = R.g.nP := hg.params_len
  have hnP : R.g.nP = R.ctx.nP := (R.ctx_params_length).2.symm
  rw [he]
  refine ScB.fvar ?_ hty
  have : i < R.g.params.length := hi
  omega

/-- A forest's nodes are its trees' nodes. -/
theorem PosTree.mem_forest_iff {u : PosTree} :
    ∀ {ts : List PosTree}, u ∈ PosTree.forest ts ↔ ∃ t ∈ ts, u ∈ t.nodes
  | [] => by simp [PosTree.forest]
  | t :: ts => by
    rw [PosTree.mem_forest_cons, PosTree.mem_forest_iff]
    simp

/-- **A node's kids' stacks are scoped where its own is.** -/
theorem PosNodeOk.kid_progScB {ops : CheckerOps CheckM} {env : Env} {ctx : NestCtx}
    {t : PosTree} (hok : PosNodeOk ops env ctx t) (ht : ProgScB ctx t.occ) :
    ∀ k ∈ t.kids, ProgScB ctx k.occ := by
  obtain ⟨-, -, hkid, -, hds, hcase⟩ := hok
  have hanc : ProgScB ctx t.anc ∧ ∀ x ∈ t.key.ds, ScB (ctx.hiAt t.anc.length) x := by
    rcases hcase with ⟨heq, -⟩ | ⟨h0, h2⟩
    · rw [heq]
      exact ⟨ht, fun x hx => ⟨(hds x hx).1, Expr.bvarB_le (by rw [(hds x hx).2]; exact Nat.zero_le _)⟩⟩
    · rw [h0]
      exact ⟨trivial, fun x hx =>
        ⟨(h2 x hx).2, Expr.bvarB_le (by rw [(hds x hx).2]; exact Nat.zero_le _)⟩⟩
  intro k hk
  rw [hkid k hk]
  refine ProgScB.push hanc.1 hanc.2 _ fun h hh => ?_
  rw [List.mem_reverse] at hh
  simp only [grpNews, List.mem_map] at hh
  obtain ⟨p, -, rfl⟩ := hh
  rfl

/-- **Every node of a forest has a scoped stack** where its roots do. -/
theorem PosTree.forest_progScB {ops : CheckerOps CheckM} {env : Env} {ctx : NestCtx} :
    ∀ (n : Nat) (t : PosTree), t.height ≤ n → ProgScB ctx t.occ →
      (∀ u ∈ t.nodes, PosNodeOk ops env ctx u) → ∀ u ∈ t.nodes, ProgScB ctx u.occ
  | 0, t, hn, _, _, _, _ => by
    cases t with
    | node => simp [PosTree.height] at hn
  | n + 1, t, hn, ht, hok, u, hu => by
    rcases PosTree.mem_nodes.mp hu with rfl | hu
    · exact ht
    obtain ⟨k, hk, hu⟩ := PosTree.mem_forest_iff.mp hu
    have hokt := hok t (PosTree.mem_nodes.mpr (Or.inl rfl))
    refine PosTree.forest_progScB n k (by have := PosTree.height_kid hk; omega)
      (hokt.kid_progScB ht k hk) (fun v hv => hok v ?_) u hu
    exact PosTree.mem_nodes.mpr (Or.inr (PosTree.mem_forest_iff.mpr ⟨k, hk, hv⟩))

/-- **Every node of a walk's forest has a scoped stack** (`NodeListFactsS.sc`): the roots occur
at the empty stack. -/
theorem PosTree.forest_progScB_roots {ops : CheckerOps CheckM} {env : Env} {ctx : NestCtx}
    {ts : List PosTree} (hroot : ∀ r ∈ ts, r.occ = [])
    (hok : ∀ u ∈ PosTree.forest ts, PosNodeOk ops env ctx u) :
    ∀ u ∈ PosTree.forest ts, ProgScB ctx u.occ := by
  intro u hu
  obtain ⟨t, ht, hu⟩ := PosTree.mem_forest_iff.mp hu
  refine PosTree.forest_progScB _ t (Nat.le_refl _) (by rw [hroot t ht]; trivial)
    (fun v hv => hok v (PosTree.mem_forest_iff.mpr ⟨t, ht, hv⟩)) u hu

end ConLeche
