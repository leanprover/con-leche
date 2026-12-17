module

public import ConLeche.Model.Inductives.Extension
public import ConLeche.Verify.Cached.PushChain
import ConLeche.Verify.Cached.Scoped
import ConLeche.Verify.CheckerF
import ConLeche.Verify.Extend.Inversions
import ConLeche.Model.ByteEqs
import ConLeche.Model.Harvest
import ConLeche.Model.DivMod

@[expose] public section

namespace ConLeche.Model.IndSig
open Sem SetTheory

universe w
variable {V : Type w} [SetTheory V] {env env₂ : Env} {block : List ConstantInfo}
  {raw : BlockShape} {M : Name → List Nat → V} {I : IndSig env block raw env₂}

theorem Entry.notOp {ci : ConstantInfo} (h : I.Entry ci) : natOpName ci.name = false := by
  cases h with
  | member i =>
    change natOpName I.p.members[i.val].declared.name = false
    rw [← (I.memberAt i).name]
    exact checkConstantVal_opName_false (I.checkedMember i)
  | constructor i j => exact checkConstantVal_opName_false (I.ctor i j).run.1.2
  | recursor hr =>
    have h := Cached.classStreamRecs_checked I.gen.hcvRis _ hr
    rw [checkConstantValF_eq] at h
    exact checkConstantVal_opName_false h

structure Primitive (E : Env) (M : Name → List Nat → V) : Prop where
  heads : NatHeads E M
  nat : NatOps E M
  div : DivMod E M
  byte : ByteOps E M
  eq : EqLaw E M
  reduce : ReduceOps E M
  list : StrOfListLaw E M
  char : CharOfNatLaw E M

theorem Primitive.extend {env : Env} {cs : List ConstantInfo} (h : Primitive env M)
    (fresh : Cached.FreshNames env (cs.map (·.name)))
    (free : ∀ ci ∈ cs, reservedBasisNames.contains ci.name = false)
    (entries : ∀ ci ∈ cs, Data ci ∧ natOpName ci.name = false) :
    Primitive (env.pushDelta cs []) M := by
  induction cs generalizing env with
  | nil => exact h
  | cons c cs ih =>
    have old := fresh.2 c.name List.mem_cons_self
    have ⟨n, z, s⟩ := nat_names_of_unreserved (free _ List.mem_cons_self)
    have ⟨entry, name⟩ := entries c List.mem_cons_self
    have ⟨op, dm, byte⟩ := not_mem_natOpNames_of name
    have ⟨lst, ch⟩ := not_ofListGate_of name
    have keep : ∀ n, (env.find? n).isSome = true → ((env.consC c).find? n).isSome = true := by
      intro k hk
      have ⟨_, he⟩ := Option.isSome_iff_exists.mp hk
      rw [Env.find?_cons_of_fresh old he]
      rfl
    have same : AgreeOn env M M := fun _ _ => rfl
    have step : Primitive (env.consC c) M := {
      heads := natHeadsS_cons_offNat h.heads same n z s
      nat := natOpsS_cons_fresh h.nat old same op
      div := divModS_cons_fresh h.div old same dm
      byte := byteOpsS_cons_fresh h.byte old same byte
      eq := eqLawS_cons_fresh h.eq same (ne_of_not_reserved (free _ List.mem_cons_self) (by decide))
      reduce := reduceOpsS_cons_fresh h.reduce old same (.inl (by
        intro cv e
        subst c
        cases entry))
      list := strOfListLawS_move (by rw [find?_consC_ne lst]; exact id) keep same h.list
      char := charOfNatLawS_move (by rw [find?_consC_ne ch]; exact id) keep same h.char
    }
    rw [show env.pushDelta (c :: cs) [] = (env.consC c).pushDelta cs [] by
      simp [Env.pushDelta]]
    exact ih step (Cached.FreshNames.step (c := c) fresh)
      (fun _ hm => free _ (List.mem_cons_of_mem _ hm))
      (fun _ hm => entries _ (List.mem_cons_of_mem _ hm))

theorem basis {cs : List ConstantInfo} {tabs : List ProjTable}
    (h : BasisPinned env M) (rules : RecCtorsStored env)
    (keep : ∀ n ci, env.find? n = some ci → env₂.find? n = some ci)
    (layout : env₂ = env.pushDelta cs tabs)
    (free : ∀ ci ∈ cs, reservedBasisNames.contains ci.name = false) :
    BasisPinned env₂ M := by
  intro n ci hf hn
  have old : env.find? n = some ci := by
    rw [layout] at hf
    change List.find? _ (cs.reverse ++ env.consts) = _ at hf
    rw [List.find?_append, List.find?_eq_none.mpr] at hf
    · exact hf
    intro c hc eq
    exact ne_of_not_reserved (free c (List.mem_reverse.mp hc)) hn (beq_iff_eq.mp eq)
  have ⟨b, copy, form, link, val⟩ := h _ _ old hn
  refine ⟨b, copy, fun hq => ?_, ?_, val⟩
  · have ⟨q, hq, hcopy⟩ := form hq
    exact ⟨q, keep _ _ hq, hcopy⟩
  intro cv mI rP isK rs e rl hr hp cvj np nf t hj
  subst ci
  have ⟨_, _, _, _, saved⟩ := rules _ _ _ _ _ _ old rl hr
  have eq := (keep _ _ saved).symm.trans hj
  exact link _ _ _ _ _ rfl rl hr hp _ _ _ _ (saved.trans eq)

variable (S : I.Stored)
include S

theorem Stored.laws (m : EnvModel V env) (agree : AgreeOn env m.M M)
    {E : Env} {cs : List ConstantInfo} {tabs : List ProjTable}
    (layout : E = env.pushDelta cs tabs)
    (names : (cs.map ConstantInfo.name).Sublist ((blockConstants I.p).map ConstantInfo.name))
    (data : ∀ ci ∈ cs, Data ci)
    (keep : ∀ n ci, env.find? n = some ci → E.find? n = some ci)
    (str : StrLaw E M) (proj : ProjOkT E) (tower : ∀ ψ, TowerOk E M ψ)
    (ctors : RecCtorsStored E) (rules : RecRules E M) : EnvLaws V E M := by
  have h := m.laws.agree m.wf agree
  have base : Primitive env M := ⟨h.nat_heads, h.nat_ops, h.div_mod, h.byte_ops, h.eq_law,
    h.reduce_ops, h.str_of_list, h.char_of_nat⟩
  have source (ci : ConstantInfo) (hc : ci ∈ cs) : ∃ c ∈ blockConstants I.p, c.name = ci.name :=
    List.mem_map.mp (names.subset (List.mem_map_of_mem hc))
  have free (ci : ConstantInfo) (hc : ci ∈ cs) : reservedBasisNames.contains ci.name = false := by
    have ⟨c, h, e⟩ := source ci hc
    rw [← e]
    exact S.reserved c h
  have fresh : Cached.FreshNames env (cs.map (·.name)) :=
    ⟨S.fresh.1.sublist names, fun _ hn => S.fresh.2 _ (names.subset hn)⟩
  have b : Primitive E M := by
    rw [layout]
    have next := base.extend fresh free fun ci hc => by
      have ⟨c, h, e⟩ := source ci hc
      exact ⟨data ci hc, e ▸ (I.entry_of_mem h).notOp⟩
    exact ⟨next.heads, next.nat, next.div, next.byte, next.eq, next.reduce, next.list, next.char⟩
  exact ⟨proj, ctors, b.heads, b.nat, b.div, b.byte, str, b.list, b.char, b.eq,
    rules, b.reduce, tower, basis h.basis_pinned h.rec_ctors keep layout free⟩

end ConLeche.Model.IndSig
