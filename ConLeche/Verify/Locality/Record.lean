module

public import ConLeche.Verify.Locality.Block
public import ConLeche.Kernel.CheckDecl
public import ConLeche.IsModelWithAxioms
import ConLeche.Verify.Inductives.BlockShapeInv

public section

/-!
# A record's check, at two environments

An inductive block's record (`checkDeclKind_ind_sim`) and a theorem's (`checkDeclKind_thm_sim`): at two
environments that agree on the names the record mentions and declares, the check succeeds at both or
at neither, and adds the same constants and projection tables.
-/

namespace ConLeche.Verify

open ConLeche

variable {N : Name → Prop} {env₁ env₂ : Env}

theorem sc_of_readNames : ∀ {e : Expr}, (∀ n ∈ e.readNames, N n) → Sc N e := by
  intro e
  induction e with
  | bvar _ => exact fun _ => trivial
  | sort _ => exact fun _ => trivial
  | const n _ => exact fun h => h n List.mem_cons_self
  | lit l =>
    cases l <;> intro h <;> simp only [Expr.readNames, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at h <;> exact h
  | fvar _ _ ih => exact ih
  | app _ _ i1 i2 | lam _ _ i1 i2 | forallE _ _ i1 i2 =>
    exact fun h => ⟨i1 fun n hn => h n (List.mem_append_left _ hn),
      i2 fun n hn => h n (List.mem_append_right _ hn)⟩
  | letE _ _ _ i1 i2 i3 =>
    exact fun h => ⟨i1 fun n hn => h n (List.mem_append_left _ (List.mem_append_left _ hn)),
      i2 fun n hn => h n (List.mem_append_left _ (List.mem_append_right _ hn)),
      i3 fun n hn => h n (List.mem_append_right _ hn)⟩
  | proj s _ _ ih =>
    exact fun h => ⟨h s List.mem_cons_self, ih fun n hn => h n (List.mem_cons_of_mem _ hn)⟩

/-- What the recogniser reads off a block mentions what the block's records do. -/
theorem scBlock_of_read {nP : Nat} {block : List ConstantInfo} {p : BlockShape}
    (h : readBlock nP block = .ok p) (hN : ∀ c ∈ block, N c.name ∧ ∀ n ∈ c.mentions, N n) :
    ScBlock N p := by
  have ⟨hm, hc, hr⟩ := readBlock_mem h
  have cv : ∀ {c : ConstantInfo}, c ∈ block → ScCV N c.toConstantVal := fun {c} hcb =>
    ⟨(hN c hcb).1, sc_of_readNames fun n hn => (hN c hcb).2 n (List.mem_append_left _ hn)⟩
  constructor
  · intro ms hms
    obtain ⟨caps, hb⟩ := hm ms hms
    refine ⟨readBlock_declared h ms hms ▸ cv hb, cv hb, fun c hcm => ?_⟩
    obtain ⟨_, _, hb⟩ := hc c (List.mem_flatten.mpr ⟨_, List.mem_map_of_mem hms, hcm⟩)
    exact cv hb
  · intro rc hrc
    have hb := hr rc hrc
    refine ⟨cv hb, fun r hrm => ?_⟩
    have hf : ∀ n ∈ r.ctor :: r.rhs.readNames, N n := fun n hn => (hN _ hb).2 n
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hrm, hn⟩))
    exact ⟨hf _ List.mem_cons_self, sc_of_readNames fun n hn => hf n (List.mem_cons_of_mem _ hn)⟩

variable {allow : Bool} {pins : List NatOpPinSet}

section
variable (hx : Agree N env₁ env₂)
include hx

/-- **An inductive block's record.** -/
theorem checkDeclKind_ind_sim {block : List ConstantInfo} {nP : Nat}
    (hN : ∀ c ∈ block, N c.name ∧ ∀ n ∈ c.mentions, N n) :
    SimR (SamePush N env₂ env₁)
      (checkDeclKind (pureOps .verified) allow pins env₂ (.indDecl block nP))
      (checkDeclKind (pureOps .verified) allow pins env₁ (.indDecl block nP)) := by
  unfold checkDeclKind
  dsimp only
  refine SimR.ite (fun _ => ?_) fun _ => SimR.err
  split
  · rename_i p hp
    have hb := scBlock_of_read hp hN
    refine SimR.bindR (checkBlock_sim hx block hb) fun c d hcd => ?_
    rw [blockReadsOk_ext (hcd.agree hx) hb]
    split
    · exact hcd
    · exact SimR.err
  · exact SimR.err

/-- **A theorem's record.** -/
theorem checkDeclKind_thm_sim {cv : ConstantVal} {v : Expr} (hn : N cv.name)
    (hN : ∀ n ∈ (Declaration.thmDecl cv v).mentions, N n) :
    SimR (SamePush N env₂ env₁)
      (checkDeclKind (pureOps .verified) allow pins env₂ (.thmDecl cv v))
      (checkDeclKind (pureOps .verified) allow pins env₁ (.thmDecl cv v)) := by
  have ht : Sc N cv.type := sc_of_readNames fun n hn => hN n (List.mem_append_left _ hn)
  have hv : Sc N v := sc_of_readNames fun n hn => hN n (List.mem_append_right _ hn)
  unfold checkDeclKind checkThmVal
  dsimp only
  rw [constsResolve_ext hx hv]
  refine SimR.bind (checkConstantVal_sim hx _ _ _ hn ht) fun _ _ => ?_
  refine SimR.bind (inferType_sim hx 0 ht) fun s hs => ?_
  refine SimR.bind (ensureSort_sim hx 0 hs) fun u _ => ?_
  sim
  refine SimR.bind (inferType_sim hx 0 hv) fun t ht' => ?_
  refine SimR.bind (isDefEq_sim hx 0 ht' ht) fun b _ => ?_
  sim
  exact SimR.pure ⟨[.thmInfo cv], [], rfl, rfl,
    fun c hc => List.mem_singleton.mp hc ▸ ⟨ht, trivial⟩, fun _ h => nomatch h⟩

end

end ConLeche.Verify
