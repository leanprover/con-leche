module

public import ConLeche.Verify.Inductives.GenRecRun
public import ConLeche.Verify.Inductives.ClassGenScope
public import ConLeche.Verify.Inductives.RecCheckRun
import ConLeche.Verify.Inductives.PositivityInv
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
  count (`NodeListFactsS.par`).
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

end ConLeche
