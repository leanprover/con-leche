module

public import ConLeche.Model.Inductives.Bare
import ConLeche.Model.Env.CanonCrest
import ConLeche.Model.Env.LfpFormer
import ConLeche.Verify.CheckerF

@[expose] public section

namespace ConLeche.Model.IndSig
open Sem SetModel SetTheory Tower

universe w
variable {V : Type w} [SetTheory V] {env env₂ : Env} {block : List ConstantInfo}
  {raw : BlockShape} {I : IndSig env block raw env₂} {N : Name → List Nat → V}

structure ClassModel (env₂ : Env) (N : Name → List Nat → V) (C : TargetMajor) where
  D : LfpDatum V
  t : Fin D.k
  ok : LfpOk env₂ N D
  own : LfpOwn env₂ D
  member : D.member t = C.ind
  levels : C.lvls.length = D.lps.length
  container : nestContainer (envCtx env₂) C.ind = some (C.nPc, C.ctors)
  args : C.ds.length = C.nPc
  plain : C.member.isSome → C.lvls = D.lps.map .param
  applied : ∀ {ψ ps}, FitsS (D.params ψ) ps → Applied D N ψ ps (D.carrier ψ ps)

theorem keyLength {E : Env} {n : Name} {us : List Level} {ds : List Expr} {d : Nat}
    (h : familyKeyCheck (pureOps .verified) (mkFEnv E).env (mkFEnv E).find? d n us ds = .ok ()) :
    ∃ cv caps, E.find? n = some (.indInfo cv caps) ∧ us.length = cv.levelParams.length := by
  simp only [familyKeyCheck, mkFEnv_find?] at h
  split at h
  · rename_i cv caps hf
    refine ⟨cv, caps, hf, ?_⟩
    by_cases hl : us.length = cv.levelParams.length
    · exact hl
    simp [hl, bind, Except.bind, throw] at h
  exact nomatch h

theorem Stored.outside (S : I.Stored) (wf : EnvWF env) {n : Name} {np : Nat}
    {cs : List (ConstantVal × Nat)} (old : (env.find? n).isSome = true)
    (hc : targetCtorsOf (mkFEnv I.E) n = some (np, cs)) :
    nestContainer (envCtx env₂) n = some (np, cs) := by
  unfold targetCtorsOf at hc
  rw [nestContainer_ctx (env := I.E) (fun _ => mkFEnv_find? _ _)] at hc
  rw [S.preserve n old]
  have ⟨ci, h⟩ := Option.isSome_iff_exists.mp old
  have keep := (S.formersExt wf).find
  refine Eq.trans (nestContainer_congr ((keep _ _ h).trans h.symm) ?_).symm hc
  intro m
  unfold ctorLook
  cases hm : env.find? m with
  | some ci => rw [keep _ _ hm]
  | none =>
    cases he : I.E.find? m with
    | none => rfl
    | some ci =>
      rcases I.atFormers he with e | ⟨_, rfl⟩
      · rw [hm] at e; exact nomatch e
      rfl

theorem Stored.classModel (S : I.Stored) (m : EnvModel V env) (cover : LfpCover m [])
    (scope : ClassGenScoped I.gen.g) (ag : AgreeOn env m.M N) (realizes : I.Realizes m.M N)
    (record : LfpOk env₂ N (I.datum m.M)) (c : Fin I.gen.Ms.length) :
    Nonempty (ClassModel env₂ N (I.row c)) := by
  have ⟨a, _, ha, eq, ⟨run⟩⟩ := I.rowRun c
  have pin := classMajors_pins I.gen.hMs₀ a ha
  rw [eq]
  cases run.major with
  | member n i ms _ idx hm =>
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hm
    have ⟨_, name, _⟩ := List.findIdx?_eq_some_iff_getElem.mp idx
    have e : I.p.members[i].cvT.name = n := by
      simpa [BlockShape.memberNames] using name
    refine ⟨⟨I.datum m.M, ⟨i, hi⟩, record, S.own m.M,
      (I.memberName m.M ⟨i, hi⟩).trans e, List.length_map _, ?_, ?_, fun _ => rfl,
      fun hp => realizes.applied hp⟩⟩
    · exact e ▸ S.container ⟨i, hi⟩
    change (I.gen.ctx.params.take I.p.nP).length = _
    have h : I.gen.ctx.params.length = I.p.nP := scope.params_len
    rw [List.length_take, h, Nat.min_self]
  | outside n us np ni cs s _ notMem nq ctors dsLen =>
    have ⟨cv, caps, hf, len⟩ := keyLength (targetMajorPins_key pin rfl)
    have old : env.find? n = some (.indInfo cv caps) := by
      rcases I.atFormers hf with old | ⟨i, eq⟩
      · exact old
      have name := Env.find?_name hf
      rw [eq] at name
      change I.p.members[i.val].declared.name = n at name
      have mem : n ∈ I.p.memberNames := by
        rw [← name, ← (I.memberAt i).name]
        exact List.mem_map_of_mem (List.getElem_mem i.isLt)
      simpa using List.findIdx?_eq_none_iff.mp notMem n mem
    have ⟨D, hd, t, ht, eq⟩ := cover.cover n cv caps old List.not_mem_nil nq
    have ok := m.lfp_ok D hd
    have ⟨_, _, found, levels, _⟩ := ok.2.2.1 t ht
    rw [eq, old, Option.some.injEq, ConstantInfo.indInfo.injEq] at found
    rw [← found.1] at levels
    refine ⟨⟨D, ⟨t, ht⟩, LfpOk.transport m.wf ag (fun _ _ h _ => S.keep _ _ h) ok,
      (cover.own D hd).mono S.keep ?_, eq, len.trans (congrArg List.length levels),
      S.outside m.wf (by rw [old]; rfl) ctors, dsLen, (fun h => nomatch h), ?_⟩⟩
    · intro i hi
      have ⟨_, _, h, _⟩ := ok.2.2.1 i hi
      exact S.preserve _ (by rw [h]; rfl)
    intro ψ ps hp i hi
    have ⟨_, _, h, _⟩ := ok.2.2.1 i hi
    rw [← ag _ (by rw [h]; rfl)]
    exact m.former_app_eq hd hi hp

end ConLeche.Model.IndSig
