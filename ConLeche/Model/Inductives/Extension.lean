module

public import ConLeche.Model.Inductives.Values
public import ConLeche.Model.Install
import ConLeche.Model.Env.CanonCrest

public section

namespace ConLeche.Model.IndSig
open Sem SetTheory

universe w
variable {V : Type w} [SetTheory V]
  {env env₂ : Env} {block : List ConstantInfo} {raw : BlockShape}
  {I : IndSig env block raw env₂} (S : I.Stored)
include S

theorem Stored.preserve (C : Name) (old : (env.find? C).isSome = true) :
    nestContainer (envCtx env₂) C = nestContainer (envCtx env) C := by
  have ⟨_, hf⟩ := Option.isSome_iff_exists.mp old
  refine nestContainer_congr ((S.keep _ _ hf).trans hf.symm) fun n => ?_
  unfold ctorLook
  cases e : env.find? n with
  | some ci => rw [S.keep _ _ e]
  | none =>
    cases e' : env₂.find? n with
    | none => rfl
    | some ci =>
      rcases S.lookup e' with h | new
      · rw [e] at h; exact nomatch h
      cases new with
      | member => rfl
      | recursor => rfl
      | constructor i j =>
        change ctorEntry C (I.ctorInfo i j) = none
        refine Classical.byContradiction fun hn => ?_
        have ⟨_, _, strip, _⟩ := (I.ctor i j).run.2.1
        have eq := ctorEntry_head (c₀ := I.ctorInfo i j) (iT := I.p.members[i.val].cvT.name)
          rfl strip (by rw [Expr.getAppFn_mkAppN]; rfl) (Option.isSome_iff_ne_none.mpr hn)
        rw [eq, S.freshMember i] at old
        exact nomatch old

theorem Stored.cover {m : EnvModel V env} (cover : LfpCover m [])
    {m' : EnvModel V env₂} (eq : m'.lfpBlocks = m.lfpBlocks) :
    LfpCover m' I.p.memberNames := by
  refine cover.ext eq S.keep ?_ ?_ (fun C hc _ _ => S.preserve C hc)
  · intro n cv caps hf hn _
    rcases S.lookup hf with old | new
    · exact ⟨old, List.not_mem_nil⟩
    cases new with
    | member i =>
      have name := Env.find?_name hf
      change I.p.members[i.val].declared.name = n at name
      rw [← name, ← (I.memberAt i).name] at hn
      exact absurd (List.mem_map_of_mem (List.getElem_mem i.isLt)) hn
  · intro n hn
    obtain ⟨ms, hm, rfl⟩ := List.mem_map.mp hn
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    exact .inr (S.freshMember ⟨i, hi⟩)

inductive Data : ConstantInfo → Prop where
  | former {cv caps} : Data (.indInfo cv caps)
  | ctor {cv np nf t} : Data (.ctorInfo cv np nf t)
  | recursor {cv mi rp k rules} : Data (.recInfo cv mi rp k rules)

omit S in
theorem Entry.data {ci} (h : I.Entry ci) : Data ci := by
  cases h with
  | member => exact .former
  | constructor => exact .ctor
  | recursor => exact .recursor

@[expose] noncomputable def extendBy (m : EnvModel V env) {E : Env} {N : Name → List Nat → V}
    (wf : EnvWF E) (agree : AgreeOn env m.M N) (laws : EnvLaws V E N)
    (keep : ∀ n ci, env.find? n = some ci → E.find? n = some ci)
    (P : ConstantInfo → Prop)
    (lookup : ∀ {n ci}, E.find? n = some ci → env.find? n = some ci ∨ P ci)
    (types : ∀ ci, P ci → ConstTy N ci)
    (data : ∀ ci, P ci → Data ci)
    (arity : ∀ ci, P ci → CtorArity N ci) : EnvModel V E := by
  let base := m.agree agree (m.laws.agree m.wf agree)
    (fun D h => LfpOk.transport m.wf agree (fun _ _ hx _ => hx) (m.lfp_ok D h))
  exact {
    wf := wf
    M := N
    const_ty := fun n ci hf => by
      rcases lookup hf with old | new
      · exact base.const_ty n ci old
      rw [← Env.find?_name hf]
      exact types ci new
    defn := fun n cv body hint hf => by
      rcases lookup hf with old | new
      · exact base.defn n cv body hint old
      cases data _ new
    ctor_arity := fun n cv np nf t hf => by
      rcases lookup hf with old | new
      · exact base.ctor_arity n cv np nf t old
      rw [← Env.find?_name hf]
      exact arity _ new cv np nf t rfl
    laws := laws
    lfpBlocks := m.lfpBlocks
    lfp_ok := fun D h => LfpOk.transport m.wf agree (fun _ _ hf _ => keep _ _ hf) (m.lfp_ok D h)
  }

theorem Stored.extend (m : EnvModel V env) (R : I.Elimination V)
    (wf : EnvWF env₂) (cover : LfpCover m [])
    (types : ∀ ci, I.Entry ci → ConstTy (R.values m.M) ci)
    (laws : EnvLaws V env₂ (R.values m.M))
    (record : LfpOk env₂ (R.values m.M) (I.datum m.M)) :
    ∃ m' : EnvModel V env₂, AgreeOn env m.M m'.M ∧ LfpCover m' [] := by
  have agree := R.agree m.M
  let next := extendBy m wf agree laws S.keep I.Entry S.lookup types
    (fun _ h => h.data) (fun _ h => R.arity m.M S h)
  have partialCover : LfpCover next I.p.memberNames := S.cover cover rfl
  refine ⟨next.addLfp _ record, agree, partialCover.addLfp_to _ record I.nodup
    (List.length_map _) (S.all m.M) (S.own m.M) ?_⟩
  change I.p.memberNames.filter (· ∉ I.p.memberNames) = []
  exact List.filter_eq_nil_iff.mpr fun _ h => by simpa using h

end ConLeche.Model.IndSig
