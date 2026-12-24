module

public import ConLeche.Model.Inductives.Positive
public import ConLeche.SetModel.Recursor
public import ConLeche.Model.BasisCons

public section

/-!
# The block's constants interpreted

The model at the installed environment: `interpret` gives every new name its value (a former,
a constructor, or a recursor), and leaves the prefix's names to `M`.  The recursors come from
an `Elimination`: one `Algebra` per level list and value of the recursor prefix, each
`Sound`, so each recursor is the unique function its rules determine (`SetModel/Recursor.lean`).
`Elimination.values` is the resulting model, `Elimination.iota` its ι law, and
`Elimination.realizes` says it interprets the block as built (`Realizes`).  The first section
records the lfp clause's bookkeeping facts about the stored block (`Stored.present`,
`Stored.own`).
-/

namespace ConLeche.Model.IndSig lim

variable {lim : Nat}
open SetTheory

universe w

section

variable {V : Type w} [SetTheory V]
  {env env₂ : Env} {block : List ConstantInfo} {raw : BlockShape}
  (I : IndSig lim env block raw env₂)

@[expose] def caps (i : Fin I.p.members.length) := blockCapsAt I.p i (blockIsRec I.p)

theorem capabilities (i : Fin I.p.members.length) :
    (I.caps i).all = I.p.memberNames ∧ (I.caps i).nparams = I.p.nP ∧
    (I.caps i).nIdx = I.p.members[i.val].nIdx ∧
    (I.caps i).ctors = I.p.members[i.val].ctors.map (·.1.name) := by
  unfold caps blockCapsAt
  rw [show I.p.members.getD i.val default = _ from I.member_eq i]
  split <;> simp_all

theorem checkedMember (i : Fin I.p.members.length) :
    checkConstantVal (pureOps (.verified lim)) env I.p.members[i.val].cvT = .ok () := by
  have h := List.getElem_mem (l := I.p.members) i.isLt
  exact checkBlockInds_checked I.inds _ ((checkBlockInds_members I.inds) ▸ h)

theorem declaredLevels (i : Fin I.p.members.length) :
    I.p.members[i.val].declared.levelParams = I.p.lps :=
  I.memberLevels _ (List.getElem_mem _)

theorem levelNodup (i : Fin I.p.members.length) :
    I.p.members[i.val].declared.levelParams.Nodup := by
  rw [← (I.memberAt i).lps]
  exact nodup_of_nameNodup (checkConstantVal_inv (I.checkedMember i)).2.1

theorem ctorNames (i : Fin I.p.members.length) :
    (I.p.members[i.val].ctors.map (·.1.name)).Nodup :=
  I.unique.sublist (List.sublist_flatten_of_mem
    (List.mem_map_of_mem (f := MemberShape.ctors) (List.getElem_mem i.isLt)) |>.map _)

variable (M : Name → List Nat → V)

theorem memberName (i : Fin I.p.members.length) :
    (I.datum M).member i.val = I.p.members[i.val].cvT.name := by
  change I.p.memberNames.getD i.val .anonymous = _
  simp [BlockShape.memberNames, List.getD_eq_getElem?_getD]

theorem ctorCount (i : Fin I.p.members.length) :
    (I.datum M).nctors i.val = I.p.members[i.val].ctors.length :=
  congrArg (fun m => m.ctors.length) (I.member_eq i)

variable {I} (S : I.Stored)
include S

theorem Stored.container (i : Fin I.p.members.length) :
    nestContainer (envCtx env₂) I.p.members[i.val].cvT.name =
      some (I.p.nP, I.p.members[i.val].ctors) := by
  rw [nestContainer_eq]
  have h : (envCtx env₂).find? I.p.members[i.val].cvT.name =
      some (.indInfo I.p.members[i.val].declared (I.caps i)) := S.former i
  rw [h]
  have ⟨_, params, _, names⟩ := I.capabilities i
  have look : ∀ a ∈ I.p.members[i.val].ctors,
      ctorLook (envCtx env₂).find? I.p.members[i.val].cvT.name a.1.name =
        some (a.1, I.p.nP, a.2) := by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    have ⟨_, _, strip, _⟩ := (I.ctor i ⟨j, hj⟩).run.2.1
    unfold ctorLook
    rw [show (envCtx env₂).find? = env₂.find? from rfl, S.constructor i ⟨j, hj⟩]
    exact ctorEntry_self (iT := I.p.members[i.val].cvT.name) rfl strip
      (by rw [Expr.getAppFn_mkAppN]; rfl)
  have filter : ∀ cs : List (ConstantVal × Nat), (∀ a ∈ cs, a ∈ I.p.members[i.val].ctors) →
      (cs.map (·.1.name)).filterMap (ctorLook (envCtx env₂).find? I.p.members[i.val].cvT.name) =
        cs.map (fun a => (a.1, I.p.nP, a.2)) := by
    intro cs
    induction cs with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro sub
      rw [List.map_cons, List.filterMap_cons, look _ (sub _ List.mem_cons_self),
        ih (fun a ha => sub a (List.mem_cons_of_mem _ ha))]
      rfl
  dsimp only
  rw [names, filter _ (fun _ ha => ha)]
  cases I.p.members[i.val].ctors with
  | nil => simp [nestPick, params]
  | cons a cs => simp [nestPick, List.map_map, Function.comp_def]

theorem Stored.present : LfpStored env₂ (I.datum M) := by
  constructor
  · intro c hc
    rw [I.memberName M ⟨c, hc⟩]
    exact ⟨_, _, S.former ⟨c, hc⟩⟩
  intro c hc j hj
  rw [I.ctorCount M ⟨c, hc⟩] at hj
  change ∃ _ _ _ _, env₂.find? (I.entry c j).1.name = _
  rw [I.entry_eq ⟨c, hc⟩ ⟨j, hj⟩]
  exact ⟨_, _, _, _, S.constructor ⟨c, hc⟩ ⟨j, hj⟩⟩

theorem Stored.all (c : Nat) (hc : c < (I.datum M).k) (cv : ConstantVal) (cp : IndCaps)
    (hf : env₂.find? ((I.datum M).member c) = some (.indInfo cv cp)) :
    cp.all = (I.datum M).names := by
  rw [I.memberName M ⟨c, hc⟩, S.former ⟨c, hc⟩] at hf
  have ⟨_, eq⟩ := ConstantInfo.indInfo.inj (Option.some.inj hf)
  subst cp
  exact (I.capabilities ⟨c, hc⟩).1

theorem Stored.own : LfpOwn env₂ (I.datum M) where
  ctors c hc := by
    rw [I.memberName M ⟨c, hc⟩]
    refine ⟨_, _, S.container ⟨c, hc⟩, (I.ctorCount M ⟨c, hc⟩).symm, fun j hj => ?_⟩
    change ∃ t, env₂.find? (I.entry c j).1.name = some (.ctorInfo _ _ _ t)
    rw [I.entry_eq ⟨c, hc⟩ ⟨j, hj⟩]
    exact ⟨_, S.constructor ⟨c, hc⟩ ⟨j, hj⟩⟩
  noCtors c hc n h := by
    rw [I.memberName M ⟨c, hc⟩, S.container ⟨c, hc⟩] at h
    rw [I.memberName M ⟨c, hc⟩]
    refine ⟨_, _, S.former ⟨c, hc⟩, I.levelNodup ⟨c, hc⟩,
      (Prod.mk.inj (Option.some.inj h)).1, fun i hi => ?_⟩
    rw [I.memberName M ⟨i, hi⟩]
    exact ⟨_, _, S.former ⟨i, hi⟩, (I.declaredLevels ⟨i, hi⟩).trans (I.declaredLevels ⟨c, hc⟩).symm⟩
  lvlNodup c hc := by
    rw [I.memberName M ⟨c, hc⟩]
    exact ⟨_, _, S.former ⟨c, hc⟩, I.levelNodup ⟨c, hc⟩⟩
  ctorConcl c hc j hj := by
    rw [I.ctorCount M ⟨c, hc⟩] at hj
    have C := I.ctor ⟨c, hc⟩ ⟨j, hj⟩
    have ⟨bs, args, strip, len⟩ := C.run.2.1
    change ∃ cv np nf t, env₂.find? (I.entry c j).1.name = some (.ctorInfo cv np nf t) ∧ _
    rw [I.entry_eq ⟨c, hc⟩ ⟨j, hj⟩]
    refine ⟨_, _, _, _, S.constructor ⟨c, hc⟩ ⟨j, hj⟩, bs,
      structPsAt I.p.members[c].ctors[j].2 I.p.nP ++ args, ?_, ?_⟩
    · rw [I.memberName M ⟨c, hc⟩, C.levels]
      exact strip
    · change _ = I.p.nP + (I.member c).nIdx
      rw [I.member_eq ⟨c, hc⟩]
      simp [structPsAt, len]
  ctorNames c hc j j' hj hj' e := by
    rw [I.ctorCount M ⟨c, hc⟩] at hj hj'
    change (I.entry c j).1.name = (I.entry c j').1.name at e
    rw [I.entry_eq ⟨c, hc⟩ ⟨j, hj⟩, I.entry_eq ⟨c, hc⟩ ⟨j', hj'⟩] at e
    apply List.nodup_iff_eq_of_getElem_eq.mp (I.ctorNames ⟨c, hc⟩) j j'
      (by rw [List.length_map]; exact hj) (by rw [List.length_map]; exact hj')
    rw [List.getElem_map, List.getElem_map]
    exact e

end

section

open Sem SetModel Tower

variable {V : Type w} [SetTheory V]
  {env env₂ : Env} {block : List ConstantInfo} {raw : BlockShape}
  (I : IndSig lim env block raw env₂)

/-- **The block's recursors, as abstract recursors**: at every level list `ls` and every
value `xs` of the recursor prefix `pre ls` (the parameters, motives and minor premises), a
sound `Algebra`; `position` maps each stored recursor to its class. -/
structure Elimination (V : Type w) [SetTheory V] where
  pre : List Nat → TeleS V I.gen.pre.length
  algebra : List Nat → List V → Algebra V I.gen.Ms.length
  sound : ∀ ls xs, FitsS (pre ls) xs → (algebra ls xs).Sound
  position : Fin I.p.recs.length → Fin I.gen.Ms.length
  layout : ∀ i, I.gen.rd.recCls[i.val]? = some (position i).val

variable {I} (R : I.Elimination V)

/-- Stored recursor `i` at `ls`: the function of the prefix to the class's recursor. -/
@[expose] noncomputable def Elimination.recursor (i : Fin I.p.recs.length) (ls : List Nat) : V := by
  classical
  exact lamTele (R.pre ls) fun xs =>
    if h : FitsS (R.pre ls) xs then (R.sound ls xs h).leaf (R.position i) else empty

theorem Elimination.beta (i : Fin I.p.recs.length) (ls : List Nat) {xs : List V}
    (hx : FitsS (R.pre ls) xs) :
    appList (R.recursor i ls) xs = (R.sound ls xs hx).leaf (R.position i) := by
  unfold recursor
  rw [appList_lamTele _ hx, dite_eq_left hx]

/-- **The ι law of a stored recursor**: at a major decoded as constructor `j` with fields
`fs`, the recursor's application is the rule's right-hand side. -/
theorem Elimination.iota (i : Fin I.p.recs.length) (ls : List Nat) {xs args fs : List V}
    {x : V} {j : Nat} (hx : FitsS (R.pre ls) xs)
    (hi : FitsS ((R.algebra ls xs).indices (R.position i)) args)
    (hm : x ∈ˢ (R.algebra ls xs).major (R.position i) args)
    (hc : (R.algebra ls xs).ctor ⟨R.position i, args, x⟩ j fs) :
    appList (R.recursor i ls) (xs ++ (args ++ [x])) =
      (R.algebra ls xs).step (R.position i) j fs (R.sound ls xs hx).value := by
  rw [appList_append, R.beta i ls hx, (R.sound ls xs hx).apply hi hm]
  exact (R.sound ls xs hx).iota (.intro hi hm) hc

variable (M : Name → List Nat → V)

/-- The value of a new name `n`, by the kind of its stored record: a former, a constructor
(the point at a wrong number of levels), or a recursor (`recValue`); `M` otherwise. -/
@[expose] noncomputable def interpret (lim : Nat) (I : IndSig lim env block raw env₂)
    (recValue : Fin I.p.recs.length → List Nat → V) (n : Name) (ls : List Nat) :
    Option ConstantInfo → V
  | some (.indInfo _ _) => I.former M ls (I.p.memberNames.idxOf n)
  | some (.ctorInfo cv _ _ t) =>
    let c := I.p.memberNames.idxOf t
    if ls.length = cv.levelParams.length then
      I.constructor M ls c (((I.member c).ctors.map (·.1.name)).idxOf n)
    else pt
  | some (.recInfo _ _ _ _ _) =>
    let i := (I.p.recs.map (·.cvR.name)).idxOf n
    if hi : i < I.p.recs.length then recValue ⟨i, hi⟩ ls else M n ls
  | _ => M n ls

/-- The model with the block's formers and constructors and with the recursors left to `M`:
what the recursors' types are read in before the recursors exist. -/
@[expose] noncomputable def heads (lim : Nat) (I : IndSig lim env block raw env₂) (n : Name) (ls : List Nat) : V :=
  if (env.find? n).isSome then M n ls else I.interpret M (fun _ => M n) n ls (env₂.find? n)

/-- **The model at the installed environment**: `M` on the prefix, the block's constants
interpreted with the recursors of `R`. -/
@[expose] noncomputable def Elimination.values (n : Name) (ls : List Nat) : V :=
  if (env.find? n).isSome then M n ls else I.interpret M R.recursor n ls (env₂.find? n)

theorem Elimination.agree : AgreeOn env M (R.values M) := by
  intro n hn
  funext ls
  simp [values, hn]

theorem memberPosition (I : IndSig lim env block raw env₂) (i : Fin I.p.members.length) :
    I.p.memberNames.idxOf I.p.members[i.val].cvT.name = i.val := by
  have e := I.nodup.idxOf_getElem i.val (by rw [BlockShape.memberNames, List.length_map]; exact i.isLt)
  unfold BlockShape.memberNames at e
  rw [List.getElem_map] at e
  exact e

variable (S : I.Stored)
include S

theorem Stored.freshMember (i : Fin I.p.members.length) :
    env.find? I.p.members[i.val].cvT.name = none := by
  refine S.fresh.2 _ ?_
  rw [Cached.blockConstants_names, (I.memberAt i).name]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem _)))

theorem Stored.freshCtor (i : Fin I.p.members.length) (j : Fin I.p.members[i.val].ctors.length) :
    env.find? I.p.members[i.val].ctors[j.val].1.name = none := by
  refine S.fresh.2 _ ?_
  rw [Cached.blockConstants_names]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem
    (List.mem_flatten.mpr ⟨_, List.mem_map_of_mem (List.getElem_mem i.isLt), List.getElem_mem j.isLt⟩)))

theorem Stored.realizeWith (f : Name → Fin I.p.recs.length → List Nat → V) :
    I.Realizes M (fun n ls =>
      if (env.find? n).isSome then M n ls else I.interpret M (f n) n ls (env₂.find? n)) where
  former c hc ls _ := by
    rw [I.memberName M ⟨c, hc⟩]
    rw [S.freshMember ⟨c, hc⟩, S.former ⟨c, hc⟩]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, indInfo, interpret,
      I.memberPosition ⟨c, hc⟩]
  constructor c hc j hj ls hl := by
    let i : Fin I.p.members.length := ⟨c, hc⟩
    have h : j < I.p.members[i.val].ctors.length :=
      (I.ctorCount M i) ▸ (show j < (I.datum M).nctors i.val from hj)
    let k : Fin I.p.members[i.val].ctors.length := ⟨j, h⟩
    have pos := (I.ctorNames i).idxOf_getElem j (by rw [List.length_map]; exact h)
    rw [List.getElem_map] at pos
    rw [I.entry_eq i k]
    rw [S.freshCtor i k, S.constructor i k]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, ctorInfo, interpret,
      I.memberPosition i, I.member_eq i, (I.ctor i k).levels, hl]
    rw [pos]

theorem Elimination.realizes : I.Realizes M (R.values M) :=
  S.realizeWith M (fun _ => R.recursor)

theorem Elimination.arity {ci : ConstantInfo} (he : I.Entry ci) : CtorArity (R.values M) ci := by
  intro cv np nf t eq ls hl
  subst ci
  cases he with
  | constructor i j =>
    change R.values M I.p.members[i.val].ctors[j.val].1.name ls = pt
    unfold values
    rw [S.freshCtor i j, S.constructor i j]
    simp [ctorInfo, interpret, hl]

end

end ConLeche.Model.IndSig lim
