module

public import ConLeche.Model.Inductives.Parameters
public import ConLeche.Model.Inductives.Laws
public import ConLeche.Model.Inductives.Constructor
import ConLeche.Model.Fold
import ConLeche.Verify.Inductives.BlockWF
import ConLeche.Verify.Cached.BlockPushes
import ConLeche.Model.Capstone

@[expose] public section

namespace ConLeche.Model.IndSig
open Sem SetTheory SetModel Tower

universe w
variable {V : Type w} [SetTheory V] {env env₂ : Env} {block : List ConstantInfo}

section

variable {raw : BlockShape} (I : IndSig env block raw env₂)

theorem envFormers : I.E = env.pushDelta (blockFormers I.p (blockIsRec I.p)) [] := by
  have ⟨_, _, _, _, _, _, shape, e, _⟩ := checkBlockInds_shape I.inds
  rw [e, consBlockInds_consts', shape]
  rfl

theorem formersSub : (blockFormers I.p (blockIsRec I.p)).Sublist (blockConstants I.p) :=
  (List.sublist_append_left _ _).trans (List.sublist_append_left _ _)

theorem atDelta {E : Env} {cs : List ConstantInfo} (layout : E = env.pushDelta cs [])
    {n : Name} {ci : ConstantInfo} (h : E.find? n = some ci) :
    env.find? n = some ci ∨ ci ∈ cs := by
  rw [layout] at h
  unfold Env.pushDelta Env.find? at h
  simp only [List.find?_append] at h
  cases e : cs.reverse.find? (·.name == n) with
  | none => rw [e] at h; exact .inl h
  | some a =>
    rw [e] at h
    obtain rfl := Option.some.inj h
    exact .inr (List.mem_reverse.mp (List.mem_of_find?_eq_some e))

theorem atFormers {n : Name} {ci : ConstantInfo} (h : I.E.find? n = some ci) :
    env.find? n = some ci ∨ ∃ i, ci = I.indInfo i :=
  (atDelta I.envFormers h).imp_right I.formerEntry

structure BeforeRules (N : Name → List Nat → V) (ci : ConstantInfo) : Prop where
  data : Data ci
  type : ConstTy N ci
  arity : CtorArity N ci
  bare : ∀ cv mi rp k rs, ci = .recInfo cv mi rp k rs → rs = []

variable {I} (S : I.Stored)
include S

theorem Stored.prefixExt {E : Env} {cs : List ConstantInfo} (wf : EnvWF env)
    (layout : E = env.pushDelta cs [])
    (sub : (cs.map ConstantInfo.name).Sublist ((blockConstants I.p).map ConstantInfo.name)) :
    EnvExtS env E := by
  have keep : ∀ n ci, env.find? n = some ci → E.find? n = some ci := by
    intro n ci h
    rw [layout]
    exact find?_pushDelta_of_fresh (fun _ hc => S.fresh.2 _ (sub.subset (List.mem_map_of_mem hc))) h
  refine ⟨keep, wf.findTable?_extend (fun n hn => ?_) ?_⟩
  · have ⟨ci, h⟩ := Option.isSome_iff_exists.mp hn
    rw [keep _ _ h]
    rfl
  rw [layout]
  rfl

theorem Stored.formersExt (wf : EnvWF env) : EnvExtS env I.E :=
  S.prefixExt wf I.envFormers (I.formersSub.map _)

theorem Stored.atMember (M : Name → List Nat → V) (i : Fin I.p.members.length) (ls : List Nat) :
    I.heads M I.p.members[i.val].cvT.name ls = I.former M ls i := by
  unfold heads
  rw [S.freshMember i, S.former i]
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, indInfo, interpret,
    I.memberPosition i]

theorem Stored.formersAgree (M : Name → List Nat → V) (R : I.Elimination V) :
    AgreeOn I.E (I.heads M) (R.values M) := by
  intro n hn
  have ⟨ci, hf⟩ := Option.isSome_iff_exists.mp hn
  rcases I.atFormers hf with old | ⟨i, rfl⟩
  · funext ls
    simp [heads, Elimination.values, old]
  have eq : I.p.members[i.val].declared.name = n := Env.find?_name hf
  rw [← eq, ← (I.memberAt i).name]
  funext ls
  simp [heads, Elimination.values, S.freshMember i, S.former i, indInfo, interpret]

theorem Stored.prefixModel (m : EnvModel V env) {E : Env} {N : Name → List Nat → V}
    {cs : List ConstantInfo} (ag : AgreeOn env m.M N) (wf : EnvWF E)
    (layout : E = env.pushDelta cs [])
    (sub : (cs.map ConstantInfo.name).Sublist ((blockConstants I.p).map ConstantInfo.name))
    (ok : ∀ ci ∈ cs, BeforeRules N ci) :
    ∃ a : EnvModel V E, a.M = N ∧ a.lfpBlocks = m.lfpBlocks := by
  have ext := S.prefixExt m.wf layout sub
  have back : ∀ n cv mi rp k rules, E.find? n = some (.recInfo cv mi rp k rules) →
      ∀ r ∈ rules, env.find? n = some (.recInfo cv mi rp k rules) := by
    intro n cv mi rp k rules h r hr
    rcases atDelta layout h with old | new
    · exact old
    rw [(ok _ new).bare _ _ _ _ _ rfl] at hr
    exact nomatch hr
  have laws := S.laws m ag layout sub (fun c h => (ok c h).data) ext.find
    (strLawS_ext ext ag m.laws.str_law)
    (fun T t h => TableHead.mono (fun _ _ _ => ext.find _ _)
      (m.laws.proj_ok T t ((ext.table T).symm.trans h)))
    (fun ψ => towerOkS_ext ext m.wf m.laws.proj_ok ag (m.laws.tower_ok ψ))
    (fun _ _ _ _ _ _ hf r hr => by
      have ⟨_, _, _, _, found⟩ := m.laws.rec_ctors _ _ _ _ _ _ (back _ _ _ _ _ _ hf r hr) r hr
      exact ⟨_, _, _, _, ext.find _ _ found⟩)
    (recRulesS_ext ext m.wf m.laws.rec_ctors ag m.laws.rec_rules
      (fun _ _ _ _ _ _ _ hf hn r hr => by rw [back _ _ _ _ _ _ hf r hr] at hn; exact nomatch hn))
  exact ⟨extendBy m wf ag laws ext.find (· ∈ cs) (atDelta layout)
    (fun c h => (ok c h).type) (fun c h => (ok c h).data) (fun c h => (ok c h).arity), rfl, rfl⟩

theorem Stored.withFormers (m : EnvModel V env) (off : OffBase env m.M)
    {N : Name → List Nat → V} (ag : AgreeOn env m.M N)
    (leaf : ∀ i : Fin I.p.members.length, ∀ ls : List Nat, ls.length = I.p.lps.length →
      N I.p.members[i.val].cvT.name ls ∈ˢ piTele (I.parameters m.M ls 0) fun ps =>
        piTele (I.indices m.M ls ps i) fun _ => univ (I.height ls)) :
    ∃ a : EnvModel V I.E, a.M = N ∧ a.lfpBlocks = m.lfpBlocks := by
  have wf := (direct_block_inds_wf m.wf (fun x hx => (I.atMember x hx).declaredWF) I.inds).1
  refine S.prefixModel m ag wf I.envFormers (I.formersSub.map _) fun ci h => ?_
  obtain ⟨i, rfl⟩ := I.formerEntry h
  exact ⟨.former, memberType m off ag i (leaf i) (I.common m off i),
    (fun _ _ _ _ he => nomatch he), fun _ _ _ _ _ he => nomatch he⟩

theorem Stored.context (m : EnvModel V env) (off : OffBase env m.M) :
    ∃ a : EnvModel V I.E, a.M = I.heads m.M ∧ a.lfpBlocks = m.lfpBlocks := by
  refine S.withFormers m off (fun n hn => ?_) (fun i ls _ => ?_)
  · funext ls
    simp [heads, hn]
  rw [S.atMember m.M i]
  exact I.former_mem m.M ls i.isLt

end

section

variable {raw : BlockShape} {I : IndSig env block raw env₂}

theorem assignTele {M : Name → List Nat → V} {ψ : Name → Nat} {ps : List Name} {σ : Nat → V}
    {e : Expr} (n : Nat) (ρ : BVarIdx → V) (h : e.allLevelParamsDefined ps = true) :
    evalTele M (Level.assign ps (ps.map ψ)) σ n ρ e = evalTele M ψ σ n ρ e := by
  induction n generalizing ρ e with
  | zero => rfl
  | succ n ih =>
    cases e <;> simp only [evalTele] <;>
      try exact congrArg (TeleS.cons empty) (funext fun _ => evalTele_bvar0 _ _ _)
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    rw [eval_congr_φ (assign_map_self ψ ps) ρ h.1]
    exact congrArg (TeleS.cons _) (funext fun x => ih (push x ρ) h.2)

theorem teleTrans {n : Nat} {S T U : TeleS V n} (h : TeleEq S T) (g : TeleEq T U) :
    TeleEq S U := by
  induction n with
  | zero => cases S; cases U; trivial
  | succ n ih =>
    cases S; cases T; cases U
    obtain ⟨rfl, hs⟩ := TeleEq_cons.mp h
    obtain ⟨rfl, ht⟩ := TeleEq_cons.mp g
    exact TeleEq_cons.mpr ⟨rfl, fun x hx => ih (hs x hx) (ht x hx)⟩

variable (S : I.Stored) (m : EnvModel V env) (off : OffBase env m.M)
include S off

theorem Stored.domainsAt {N : Name → List Nat → V} (a : EnvModel V I.E)
    (base : AgreeOn env m.M a.M) (agree : AgreeOn I.E a.M N)
    (i : Fin I.p.members.length) (j : Fin I.p.members[i.val].ctors.length) (ψ : Name → Nat) :
    WellDenotedTy N ψ σ₀ ρ₀ (I.entry i j).1.type ∧
    TeleEq (teleS N ψ I.p.nP (I.entry i j).1.type) ((I.datum m.M).params ψ) := by
  rw [I.entry_eq i j]
  have pre : AgreeOn env m.M a.normalize.M := by
    intro n hn
    have ⟨ci, hf⟩ := Option.isSome_iff_exists.mp hn
    rw [← a.normalize_agree n (by rw [(S.formersExt m.wf).find n ci hf]; rfl), base n hn]
  have ag : AgreeOn I.E a.normalize.M N := by
    intro n hn
    rw [← a.normalize_agree n hn, agree n hn]
  have cv := I.checkedMember i
  have h := (I.ctor i j).run
  have ⟨_, _, _, _, _, _, oa, ob, doms, _⟩ := h.2.2
  have wd := checkedType a.normalize a.normalize_offBase h.1.2 ψ
  have ⟨_, levels, resolved, _⟩ := checkConstantVal_typeWF cv
  rw [(I.memberAt i).lps, I.declaredLevels i] at levels
  have cr := (checkConstantVal_typeWF h.1.2).2.2.1
  refine ⟨⟨(WD_congr_M ag ρ₀ cr).mp wd.1, ?_⟩, ?_⟩
  · rw [← eval_congr_M ag ρ₀ cr]; exact wd.2
  have he := compareParams (harvestClaims a.normalize a.normalize_offBase ψ) (closedType h.1.2)
    (closedType cv) wd.1
    ((WD_congr_M pre ρ₀ resolved).mp (checkedType m off cv ψ).1) oa ob (checkStructDomsAt_inv doms)
  unfold teleS at he ⊢
  rw [evalTele_congr_M ag _ _ cr, ← evalTele_congr_M pre _ _ resolved,
    ← assignTele _ _ levels] at he
  have common := I.common m off i (I.p.lps.map ψ)
  unfold parameters assign at common
  rw [I.member_eq i] at common
  exact teleTrans he common

theorem Stored.domains {N : Name → List Nat → V} (agree : AgreeOn I.E (I.heads m.M) N)
    (i : Fin I.p.members.length) (j : Fin I.p.members[i.val].ctors.length) (ψ : Name → Nat) :
    WellDenotedTy N ψ σ₀ ρ₀ (I.entry i j).1.type ∧
    TeleEq (teleS N ψ I.p.nP (I.entry i j).1.type) ((I.datum m.M).params ψ) := by
  have ⟨a, ha, _⟩ := S.context m off
  refine S.domainsAt m off a ?_ (ha.symm ▸ agree) i j ψ
  intro n hn
  rw [ha]
  funext ls
  simp [heads, hn]

theorem Stored.ctorPars {N : Name → List Nat → V} (ag : AgreeOn I.E (I.heads m.M) N) :
    LfpCtorPars env₂ N (I.datum m.M) := by
  intro c hc j hj cv t hf ψ ps hp
  let i : Fin I.p.members.length := ⟨c, hc⟩
  rw [I.ctorCount m.M i] at hj
  let k : Fin I.p.members[i.val].ctors.length := ⟨j, hj⟩
  have eq := Option.some.inj (hf.symm.trans (S.ctorAt (M := m.M) i k))
  have ec := (ConstantInfo.ctorInfo.inj eq).1
  subst cv
  exact (S.domains m off ag i k ψ).2.fitsS_iff.mp hp

end

end ConLeche.Model.IndSig
