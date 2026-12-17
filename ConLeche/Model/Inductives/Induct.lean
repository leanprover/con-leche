module

public import ConLeche.Model.Inductives.InductCall
public import ConLeche.Model.Inductives.Seed
import ConLeche.Model.Inductives.SupportFrame

@[expose] public section

namespace ConLeche.Model.IndSig
open Sem SetModel SetTheory Tower

universe w
variable {V : Type w} [SetTheory V] {env env₂ : Env} {block : List ConstantInfo}
  {raw : BlockShape} {I : IndSig env block raw env₂}
  {M : Name → List Nat → V} {ls : List Nat} {xs : List V}
  {D : LfpDatum V} {φ : Name → Nat} {ps qs : List V}
  {c : Fin I.gen.Ms.length} {matched : Fin I.gen.Ms.length → Prop} {m j : Nat} {fs args : List V}

def Matches (I : IndSig env block raw env₂) (us : List Level) (ds : List Expr)
    (c : Fin I.gen.Ms.length) : Prop :=
  targetClassMatch (pureOps .verified) I.headEnv I.p (I.p.formers.map (·.type))
    (I.row c).pfvs (I.row c).lvls (I.row c).ds us ds = .ok true

inductive GroupClass (I : IndSig env block raw env₂) (M : Name → List Nat → V)
    (ls : List Nat) (xs : List V) (D : LfpDatum V) (φ : Name → Nat) (qs : List V)
    (matched : Fin I.gen.Ms.length → Prop) :
    Fin I.gen.Ms.length → Nat → Prop where
  | intro {c : Fin I.gen.Ms.length} (A : I.Selected M ls xs c) :
    A.D = D → A.φ = φ → I.arguments M ls xs c = qs → matched c →
    GroupClass I M ls xs D φ qs matched c A.t

theorem GroupClass.branch (g : GroupClass I M ls xs D φ qs matched c m)
    (hi : FitsS (D.ids m φ qs) args)
    (hf : D.HFits φ qs (D.carrier φ qs) (ptAt (D.u m φ) (mkTower args)) m j fs) :
    I.Branch M ls xs ⟨c, args, D.inj φ m j fs⟩ j fs := by
  cases g with
  | intro A e p q _ =>
    subst D φ qs
    exact A.branchFrom hi hf

theorem GroupClass.induct
    (cl : LfpClause (I.heads M) D) (R : InductPair D φ ps qs)
    (P : Call V I.gen.Ms.length → Prop)
    (step : ∀ a j fs, I.Branch M ls xs a j fs →
      (∀ r ∈ (I.algebra M ls xs).fields a.cls j fs, ∀ ys, FitsS r.args ys → P (r.call ys)) → P a)
    (fields : ∀ Y, InTupleSpace (D.w φ) D.N (D.idx φ ps) Y →
      TupleLe D.N (D.idx φ ps) Y (D.carrier φ qs) →
      InductTuple P (GroupClass I M ls xs D φ qs matched) D φ qs Y →
      ∀ m, m < D.N → ∀ c, GroupClass I M ls xs D φ qs matched c m →
      ∀ args, FitsS (D.ids m φ qs) args → ∀ j fs,
      D.HFits φ ps Y (ptAt (D.u m φ) (mkTower args)) m j fs →
      D.HFits φ qs (D.carrier φ qs) (ptAt (D.u m φ) (mkTower args)) m j fs →
      ∀ r ∈ (I.algebra M ls xs).fields c j fs, ∀ ys, FitsS r.args ys → P (r.call ys)) :
    InductTuple P (GroupClass I M ls xs D φ qs matched) D φ qs (D.carrier φ ps) := by
  let Q := fun m t x =>
    x ∈ˢ SetTheory.app (D.carrier φ qs m) t ∧
      ∀ c, GroupClass I M ls xs D φ qs matched c m → ∀ args, FitsS (D.ids m φ qs) args →
        ptAt (D.u m φ) (mkTower args) = t → P ⟨c, args, x⟩
  have all := cl.induction R.small Q (fun Y hY _ ih m hm t ht j fs hf => by
    have le : TupleLe D.N (D.idx φ ps) Y (D.carrier φ qs) :=
      fun m hm t ht y hy => (ih m hm t ht y hy).1
    have hfull := R.lift Y hY le m hm t ht j fs hf
    refine ⟨cl.inj_mem R.full hm (R.idx m hm ▸ ht) hfull, ?_⟩
    intro c hc args hi eq
    subst t
    refine step _ _ _ (hc.branch hi hfull) (fields Y hY le ?_ m hm c hc args hi j fs hf hfull)
    exact ⟨fun m hm c hc args hi x hx =>
      (ih m hm _ ((R.idx m hm).symm ▸ ptAt_mkTower_mem hi) x hx).2 c hc args hi rfl⟩)
  exact ⟨fun m hm c hc args hi x hx =>
    (all m hm _ ((R.idx m hm).symm ▸ ptAt_mkTower_mem hi) x hx).2 c hc args hi rfl⟩

theorem Stored.inductionFromTuples (S : I.Stored) (m : EnvModel V env) (off : OffBase env m.M)
    (a : EnvModel V I.E) (ha : a.M = I.heads m.M)
    (b : EnvModel V I.headEnv) (hb : b.M = I.heads m.M)
    (scope : ClassGenScoped I.gen.g) (ag : AgreeOn env m.M (I.heads m.M))
    (fit : FitsS (I.recPrefix m.M ls) xs)
    (P : Call V I.gen.Ms.length → Prop)
    (all : ∀ (c : Fin I.gen.Ms.length) (args : List V),
      FitsS ((I.algebra m.M ls xs).indices c) args →
      ∃ (A : I.Selected m.M ls xs c) (matched : Fin I.gen.Ms.length → Prop), matched c ∧
        InductTuple P (GroupClass I m.M ls xs A.D A.φ (I.arguments m.M ls xs c) matched)
          A.D A.φ (I.arguments m.M ls xs c) (A.D.carrier A.φ (I.arguments m.M ls xs c))) :
    ∀ a, (I.algebra m.M ls xs).Valid a → P a := by
  intro call h
  cases h with
  | @intro c args x hi hx =>
    have ⟨A, matched, hit, proved⟩ := all c args hi
    have C := S.classSort m off a ha b hb ag c A.toClassModel (I.recAssign ls)
    have inputs := S.headInputs m off (S.prefixExt m.wf I.headLayout (I.headSub.map _)) b hb (I.recAssign ls)
    have ⟨_, _, idx⟩ := S.validRead scope b hb inputs fit A.toClassModel C.count hi
    rw [A.majorEq idx] at hx
    exact proved.holds A.bound (.intro A rfl rfl rfl hit) idx hx

end ConLeche.Model.IndSig
