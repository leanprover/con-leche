module

public import ConLeche.Model.Fold
import ConLeche.Model.Inductives.Visit
import ConLeche.Model.Inductives.Support
import ConLeche.Model.Inductives.Tables

public section

/-!
# The uniform block install

`blockInstall` is the inductive tier's `install` (`Model/IndTier.lean`): from a model of the
environment before a checked inductive block, a model after it that agrees on the prefix,
keeps the coverage of the recorded blocks and `Nat`'s facts.  The proof assembles the files of
`Model/Inductives/`: the block's signature and storage, the carriers and their lfp clause,
the generated recursors as sound abstract recursors, and the laws of the new constants.
-/

namespace ConLeche.Model

variable {lim : Nat}
open Sem Semantics SetModel SetTheory Tower

universe w
variable {V : Type w} [SetTheory V] {env env₂ : Env} {block : List ConstantInfo}
  {raw : BlockShape}

/-- **A checked inductive block extends the model.** -/
theorem blockInstall {n : Nat} (m : EnvModel V env) (off : OffBase env m.M)
    (cover : LfpCover m []) (nat : NatFacts env) (read : readBlock n block = .ok raw)
    (free : ∀ c ∈ block, reservedBasisNames.contains c.name = false)
    (run : BlockRun lim env block raw env₂) (wf : EnvWF env₂)
    (str : ∀ N : Name → List Nat → V, AgreeOn env m.M N → StrLaw env₂ N) :
    ∃ m' : EnvModel V env₂, AgreeOn env m.M m'.M ∧ LfpCover m' [] ∧ NatFacts env₂ := by
  -- The run's signature, and the block's constants stored under fresh names.
  have ⟨I⟩ := IndSig.ofRun read run
  have S := I.stored read run free
  let D := I.datum m.M
  have ⟨a, ha, eq⟩ := S.context m off
  have cov := S.walkCover m cover a eq
  -- The formers and constructors, read in the prefix's model, extend it.
  have ext : AgreeOn env m.M (I.heads m.M) := by
    intro n hn
    funext ls
    simp [IndSig.heads, hn]
  -- The carriers: the block's datum is well-formed.
  have pos : Positive D := by
    refine ⟨?_, fun c hc ψ _ => (I.common m off ⟨c, hc⟩ (I.p.lps.map ψ)).fitsS_iff,
      S.support m off a ha (ha.symm ▸ ext) cov, ?_, ?_⟩
    · exact fun ψ ps hp c hc => S.indexBound m off (I.p.lps.map ψ) ps hp ⟨c, hc⟩
    · intro ψ ps hp hw X hX c hc j hj
      let i : Fin I.p.members.length := ⟨c, hc⟩
      rw [I.ctorCount m.M i] at hj
      exact S.fieldBound m off hp hX (I.dataSort hw) i ⟨j, hj⟩
    · intro ψ ps hp c hc j hj fs hf
      let i : Fin I.p.members.length := ⟨c, hc⟩
      rw [I.ctorCount m.M i] at hj
      exact S.resultFits m off i ⟨j, hj⟩ hp hf
  -- The generated recursors' terms, read in the model of the formers and constructors.
  have scope := I.generatorScope a.wf
  have realizes : I.Realizes m.M (I.heads m.M) := S.realizeWith m.M fun n _ => m.M n
  have root := S.record m off a pos ext (fun _ _ => rfl) realizes
  have classes := S.classModel m cover scope ext realizes root
  have ⟨b, hb, _⟩ := S.headContext m off a pos
  have closed := S.branchValid m off a ha b hb scope ext classes
  -- Every generated algebra is sound, so the recursors exist and are unique.
  have sound : ∀ ls xs, FitsS (I.recPrefix m.M ls) xs → (I.algebra m.M ls xs).Sound := by
    intro ls xs fit
    have child := S.child scope b hb
      (S.headInputs m off (S.prefixExt m.wf I.headLayout (I.headSub.map _)) b hb _) fit
    exact ⟨I.motiveType scope fit, child, S.minor scope fit child,
      S.branchUnique m off a ha b hb scope ext classes fit, fun P step =>
        IndSig.VisitData.all (I := I) (m := m) (a := a) (b := b) (ls := ls) (xs := xs)
          ⟨S, off, ha, hb, cov, scope, ext, root, fit, step⟩⟩
  -- The model with the recursors, its lfp clause and the new constants' types.
  let R := I.elimination m.M sound
  let N := R.values m.M
  have agree : AgreeOn env m.M N := R.agree m.M
  have record := S.record m off a pos agree (S.formersAgree m.M R) (R.realizes m.M S)
  have clause : LfpClause N D := record.1
  have types : ∀ ci, I.Entry ci → ConstTy N ci := by
    have ⟨mem, ctor⟩ := S.headTypes m off a agree (S.formersAgree m.M R) (R.realizes m.M S) clause
    intro ci e
    cases e with
    | member i => exact mem i
    | constructor i j => exact ctor i j
    | recursor hr => exact S.recType m b hb scope sound hr
  -- The laws of the new constants: tables, recursor rules and the prefix's laws.
  have ⟨d, hd⟩ := S.bareContext m b hb scope sound types
  have laws : EnvLaws V env₂ N := by
    refine S.laws m agree S.layout (List.Sublist.refl _)
      (fun _ h => (I.entry_of_mem h).data) S.keep (str N agree) (S.projections m)
      (fun ψ => S.tower m agree ψ (S.tableLaws m off R clause ψ))
      (S.recCtors m.laws.rec_ctors) (S.rules m agree ?_)
    intro ψ rc hr rl hl
    have ⟨q⟩ := I.ruleAt scope hr hl
    have ⟨A⟩ := classes q.c
    exact S.fireLaw m off a ha b hb d scope sound closed hd q A ψ
  -- The extended model, with coverage and `Nat`'s facts.
  have ⟨m', eq, cov⟩ := S.extend m R wf cover types laws record
  exact ⟨m', eq, cov, S.nat nat⟩

end ConLeche.Model
