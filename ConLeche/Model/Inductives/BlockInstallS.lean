module

public import ConLeche.Model.Inductives.BlockOverrideS
public import ConLeche.Model.Inductives.BlockLfpOkS
public import ConLeche.Model.Inductives.BlockFormersS
import ConLeche.Model.Fold
import ConLeche.Model.Inductives.BlockOffS
import ConLeche.Verify.Inductives.BlockWF
import ConLeche.Verify.Inductives.DirectInv
import ConLeche.Verify.Extend.Inversions
import ConLeche.Model.RulesS.OpenKit
import ConLeche.Model.Inductives.BlockEvalKitS
import ConLeche.Model.Inductives.ContLeafS
import ConLeche.Model.Inductives.StructBodyS
import ConLeche.Semantics.Inductives.BlockConsFind

public section

/-!
# The model at a block's constructors' environment (task NOTERM, L5 Block install, sub-lane T)

The real model of a checked uniform block up to its constructors: the `k` formers consed with
their leaves (`BlockDataS.formerLeaf`, `blockFormers_leaves`), then every constructor with its
leaf (`BlockDataS.ctorLeaf` at its level count, the point off it), then the block recorded
(`EnvModelS.addLfp` with `BlockDataS.ofStored_lfpOk`), covered (`LfpCover.addLfp`, the block's
own constructor ownership `blockLfpOwn`).  It replaces `Model/Inductives/BlockCover.lean`
(the cons-list facts and the ownership, on values) and the model part of `BlockRunFacts`
(`declBlock`'s stages up to the constructors).

* **the constructors' cons loop** (`consCtorsS`): a list of fresh constructor constants, each
  valued by a leaf in its stored type at a base model the current one agrees with;
* **the constructors' environment as a list** (`consBlockCtors_eq_list`), indexed by the pairs
  (member, constructor) of the block (`ctorIx`);
* **the leaves' rows** (`blockFormer_row`, `blockCtor_row`): a former's leaf lies in its type at
  the pre-block model, a constructor's at the formers' model `mF` (the override law,
  `BlockOverrideS.lean`, with the constructor's parameter telescope read as the block's:
  official's domain agreement `checkStructDomsAt` read by the definitional-equality claim);
* **the model** (`blockCtors_model`).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS TeleEq)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal IndCaps BlockShape MemberShape
  σ₀ ρ₀ pureOps)

universe w

variable {V : Type w} [SetTheory V]

/-! ## The constructors' cons loop -/

section Loop

variable {ι : Type} (ci : ι → ConstantInfo) (L : ι → List Nat → V) {envB : Env}
  (MB : Name → List Nat → V)

/-- **Fresh constructors consed with given leaves** (see the module docstring): each leaf at
its level count lies in its stored type at the base model `MB` (`hrow`), off it is the point
(`harity`); the grown model agrees with the input, keeps its records and its base valuation off
the stored names, and its coverage, the constructors' heads being exempt. -/
theorem consCtorsS
    (hctor : ∀ x, ∃ cv nP nF T, ci x = .ctorInfo cv nP nF T)
    (hnres : ∀ x, ConLeche.reservedBasisNames.contains (ci x).name = false)
    (hop : ∀ x, ConLeche.natOpName (ci x).name = false)
    (hcrB : ∀ x, (ci x).toConstantVal.type.constsResolve envB = true)
    (hrow : ∀ x (vals : List Nat), vals.length = (ci x).toConstantVal.levelParams.length →
      WellDenotedTy MB (Level.assign (ci x).toConstantVal.levelParams vals) σ₀ ρ₀
          (ci x).toConstantVal.type ∧
        L x vals ∈ˢ eval MB (Level.assign (ci x).toConstantVal.levelParams vals) σ₀ ρ₀
          (ci x).toConstantVal.type)
    (harity : ∀ x (vals : List Nat), vals.length ≠ (ci x).toConstantVal.levelParams.length →
      L x vals = pt)
    (hwf : ∀ x {env'' : Env}, ConLeche.EnvWF env'' →
      (ci x).toConstantVal.type.constsResolve env'' = true → ConLeche.EnvWF (env''.consC (ci x)))
    (ex : List Name) (hhead : ∀ x C, (ctorEntry C (ci x)).isSome = true → C ∈ ex) :
    ∀ (l : List ι) (env' : Env) (m' : EnvModelS V env'),
      (l.map fun x => (ci x).name).Nodup → (∀ x ∈ l, env'.find? (ci x).name = none) →
      (∀ n, (envB.find? n).isSome = true → (env'.find? n).isSome = true) →
      AgreeOn envB MB m'.M → OffBase env' m'.M → LfpCover m' ex →
      ∃ m'' : EnvModelS V ⟨(l.map ci).reverse ++ env'.consts, env'.tables⟩,
        AgreeOn env' m'.M m''.M ∧ m''.lfpBlocks = m'.lfpBlocks ∧
        OffBase ⟨(l.map ci).reverse ++ env'.consts, env'.tables⟩ m''.M ∧ LfpCover m'' ex ∧
        ∀ x ∈ l, m''.M (ci x).name = L x
  | [], env', m', _, _, _, _, hoff, hcov => ⟨m', fun _ _ => rfl, rfl, hoff, hcov,
      fun _ h => nomatch h⟩
  | x :: l, env', m', hnd, hfr, hfwd, hagB, hoff, hcov => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    have hfresh : env'.find? (ci x).name = none := hfr x List.mem_cons_self
    have hcr' : (ci x).toConstantVal.type.constsResolve env' = true :=
      Expr.constsResolve_of_find hfwd (hcrB x)
    have hwf₂ := hwf x m'.wf hcr'
    have hag₀ := agreeOn_MWith (M := m'.M) (L x) hfresh
    obtain ⟨cv, nP, nF, T, hcx⟩ := hctor x
    have hnrec : ∀ cvR mI rP isK rules, ci x ≠ .recInfo cvR mI rP isK rules := by
      intro _ _ _ _ _ h; rw [hcx] at h; exact nomatch h
    obtain ⟨hop1, hop2⟩ := ConLeche.not_mem_natOpNames_of (hop x)
    have hty : ConstTyS (MWith m'.M (ci x).name (L x)) (ci x) := by
      refine constTyS_of_rows m' hfresh hcr' fun vals hl => ?_
      obtain ⟨⟨hw, hT⟩, hmem⟩ := hrow x vals hl
      refine ⟨⟨(WD_congr_M hagB ρ₀ (hcrB x)).mp hw, ?_⟩, ?_⟩
      · rw [← eval_congr_M hagB ρ₀ (hcrB x)]; exact hT
      · rw [← eval_congr_M hagB ρ₀ (hcrB x)]; exact hmem
    let mI : EnvModelS V (env'.consC (ci x)) :=
      m'.consS hwf₂ hag₀ hty (DefnS.of_not_defn fun _ _ _ h => by rw [hcx] at h; exact nomatch h)
        (CtorArityS.of_val fun vals hl => by rw [MWith_self]; exact harity x vals hl)
        (envLawsS_valueKind m' hfresh (hnres x) hnrec
          (reduceOpsS_cons_fresh m'.laws.reduce_ops hfresh hag₀
            (Or.inl fun _ h => by rw [hcx] at h; exact nomatch h))
          (ownedLawsS_fresh m' hfresh hwf₂ hop1 hop2 hnrec))
        (consTransportS.lfp m' hfresh hwf₂ hag₀)
    have hMI : mI.M = MWith m'.M (ci x).name (L x) := rfl
    have hfind : ∀ n, (env'.find? n).isSome = true → ((env'.consC (ci x)).find? n).isSome = true :=
      fun n hn => by
        rw [show (env'.consC (ci x)).find? n = _ from ConLeche.Env.find?_cons]
        split
        · rfl
        · exact hn
    obtain ⟨m'', hag'', hL'', hoff'', hcov'', hvals''⟩ := consCtorsS hctor hnres hop hcrB hrow
      harity hwf ex hhead l (env'.consC (ci x)) mI hnd.2
      (fun y hy => by
        rw [find?_consC_ne fun he => hnd.1 ⟨y, hy, he.symm⟩]
        exact hfr y (List.mem_cons_of_mem _ hy))
      (fun n hn => hfind n (hfwd n hn))
      (fun n hn => (hagB n hn).trans (hag₀ n (hfwd n hn)))
      (by rw [hMI]; exact offBase_MWith hoff (L x))
      (hcov.cons hfresh rfl (fun n hn => hn)
        (fun _ _ h => by rw [hcx] at h; exact nomatch h) (fun n hn => Or.inl hn)
        (fun _ _ _ _ _ C hC => Or.inl (hhead x C hC)))
    have he : (⟨((x :: l).map ci).reverse ++ env'.consts, env'.tables⟩ : Env) =
        ⟨(l.map ci).reverse ++ (env'.consC (ci x)).consts, (env'.consC (ci x)).tables⟩ := by
      simp
    rw [he]
    refine ⟨m'', fun n hn => (hag₀ n hn).trans (hag'' n (hfind n hn)), hL'', hoff'', hcov'',
      fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · have hs : ((env'.consC (ci y)).find? (ci y).name).isSome = true := by
        rw [ConLeche.Env.find?_cons_self]; rfl
      rw [← hag'' _ hs, hMI, MWith_self]
    · exact hvals'' y hy

end Loop

/-! ## The kernel's cons functions, as lists (model-free; from the old `BlockCover`) -/

omit [SetTheory V] in
theorem consSumCtors_consts (nP : Nat) (T : Name) :
    ∀ (cs : List (ConstantVal × Nat)) (env : Env),
      (ConLeche.consSumCtors nP T cs env).consts
        = (cs.map fun c => ConstantInfo.ctorInfo c.1 nP c.2 T).reverse ++ env.consts
  | [], _ => rfl
  | c :: cs, env => by
    rw [show ConLeche.consSumCtors nP T (c :: cs) env
      = ConLeche.consSumCtors nP T cs ⟨.ctorInfo c.1 nP c.2 T :: env.consts, env.tables⟩ from rfl,
      consSumCtors_consts nP T cs]
    simp

omit [SetTheory V] in
theorem consSumCtors_tables (nP : Nat) (T : Name) :
    ∀ (L : List (ConstantVal × Nat)) (env : Env),
      (ConLeche.consSumCtors nP T L env).tables = env.tables
  | [], _ => rfl
  | _ :: rest, _ => consSumCtors_tables nP T rest _

omit [SetTheory V] in
theorem consBlockCtors_tables (nP : Nat) :
    ∀ (L : List (Name × List (ConstantVal × Nat))) (env : Env),
      (ConLeche.consBlockCtors nP L env).tables = env.tables
  | [], _ => rfl
  | (T, l) :: L, env => by
    rw [show ConLeche.consBlockCtors nP ((T, l) :: L) env
      = ConLeche.consBlockCtors nP L (ConLeche.consSumCtors nP T l env) from rfl,
      consBlockCtors_tables nP L, consSumCtors_tables]

omit [SetTheory V] in
theorem consBlockCtors_consts (nP : Nat) :
    ∀ (L : List (Name × List (ConstantVal × Nat))) (env : Env),
      (ConLeche.consBlockCtors nP L env).consts
        = (L.flatMap fun g => g.2.map fun c => ConstantInfo.ctorInfo c.1 nP c.2 g.1).reverse ++
          env.consts
  | [], _ => rfl
  | (T, l) :: L, env => by
    rw [show ConLeche.consBlockCtors nP ((T, l) :: L) env
      = ConLeche.consBlockCtors nP L (ConLeche.consSumCtors nP T l env) from rfl,
      consBlockCtors_consts nP L, consSumCtors_consts]
    simp

/-! ## The block's constructors, indexed -/

/-- The block's constructors as (member, constructor) pairs, in install order. -/
@[expose] def ctorIx (p : BlockShape) : List (Nat × Nat) :=
  (List.range p.k).flatMap fun c => (List.range (blkMem p c).ctors.length).map fun j => (c, j)

/-- The stored constructor at a pair. -/
@[expose] def ctorCI (p : BlockShape) (x : Nat × Nat) : ConstantInfo :=
  .ctorInfo (blkCtor p x.1 x.2).1 p.nP (blkCtor p x.1 x.2).2 (blkMem p x.1).cvT.name

omit [SetTheory V] in
theorem mem_ctorIx {p : BlockShape} {x : Nat × Nat} :
    x ∈ ctorIx p ↔ x.1 < p.k ∧ x.2 < (blkMem p x.1).ctors.length := by
  obtain ⟨c, j⟩ := x
  simp only [ctorIx, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨c', hc', j', hj', rfl, rfl⟩; exact ⟨hc', hj'⟩
  · rintro ⟨hc, hj⟩; exact ⟨c, hc, j, hj, rfl, rfl⟩

omit [SetTheory V] in
theorem map_eq_range_getD {α β : Type} [Inhabited α] (f : α → β) (l : List α) :
    l.map f = (List.range l.length).map fun j => f (l.getD j default) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < l.length by simpa using h1)]

omit [SetTheory V] in
theorem members_eq_range (p : BlockShape) : p.members = (List.range p.k).map (blkMem p) := by
  have := map_eq_range_getD id p.members
  rw [List.map_id] at this
  exact this

omit [SetTheory V] in
/-- The constructors the install conses, as the indexed list. -/
theorem ctorGroups_flat (p : BlockShape) :
    (p.ctorGroups.flatMap fun g => g.2.map fun c => ConstantInfo.ctorInfo c.1 p.nP c.2 g.1) =
      (ctorIx p).map (ctorCI p) := by
  unfold BlockShape.ctorGroups ctorIx
  rw [members_eq_range, List.map_map, List.flatMap_map, List.map_flatMap]
  congr 1; funext c
  simp only [Function.comp_apply]
  rw [map_eq_range_getD, List.map_map]
  rfl

omit [SetTheory V] in
/-- **The constructors' environment, as a list.** -/
theorem consBlockCtors_eq_list (p : BlockShape) (env : Env) :
    ConLeche.consBlockCtors p.nP p.ctorGroups env =
      ⟨((ctorIx p).map (ctorCI p)).reverse ++ env.consts, env.tables⟩ := by
  rw [← ctorGroups_flat, ← consBlockCtors_consts, ← consBlockCtors_tables p.nP p.ctorGroups env]

omit [SetTheory V] in
theorem ctorIx_names (p : BlockShape) :
    (ctorIx p).map (fun x => (ctorCI p x).name) = p.allCtors.map (·.1.name) := by
  have h := congrArg (List.map ConstantInfo.name) (ctorGroups_flat p)
  rw [List.map_map] at h
  rw [show (fun x => (ctorCI p x).name) = ConstantInfo.name ∘ ctorCI p from rfl, ← h]
  unfold BlockShape.ctorGroups BlockShape.allCtors
  rw [List.flatMap_map, List.map_flatMap, List.flatten_eq_flatMap, List.map_flatMap, List.flatMap_map]
  congr 1; funext ms
  simp only [Function.comp_def, List.map_map]
  rfl

omit [SetTheory V] in
theorem blkCtor_mem_allCtors {p : BlockShape} {c j : Nat} (hc : c < p.k)
    (hj : j < (blkMem p c).ctors.length) : blkCtor p c j ∈ p.allCtors := by
  unfold BlockShape.allCtors
  refine List.mem_flatten.mpr ⟨(blkMem p c).ctors, List.mem_map_of_mem (blkMem_mem hc), ?_⟩
  unfold blkCtor
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  exact List.getElem_mem hj

omit [SetTheory V] in
/-- A constant of a consed list with distinct names is found at its name. -/
theorem find?_append_nodup :
    ∀ {new : List ConstantInfo}, (new.map (·.name)).Nodup → ∀ {c : ConstantInfo}, c ∈ new →
      ∀ (env : Env), Env.find? ⟨new ++ env.consts, env.tables⟩ c.name = some c
  | [], _, _, h, _ => nomatch h
  | a :: new, hnd, c, hc, env => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rw [List.cons_append, ConLeche.Env.find?_cons]
    rcases List.mem_cons.mp hc with rfl | hc
    · simp
    · have hne : a.name ≠ c.name := fun he => hnd.1 ⟨c, hc, he.symm⟩
      rw [ite_eq_right hne]
      exact find?_append_nodup hnd.2 hc env

omit [SetTheory V] in
theorem blockCapsAt_all (p : BlockShape) (mi : Nat) (isRec : Bool) :
    (ConLeche.blockCapsAt p mi isRec).all = p.memberNames := by
  unfold ConLeche.blockCapsAt; split <;> rfl

omit [SetTheory V] in
theorem blockCapsAt_ctors (p : BlockShape) (mi : Nat) (isRec : Bool) :
    (ConLeche.blockCapsAt p mi isRec).ctors = (blkMem p mi).ctors.map (·.1.name) := by
  unfold ConLeche.blockCapsAt blkMem
  split
  · next h => rw [h]; rfl
  · rfl

/-! ## A block's constructor ownership -/

omit [SetTheory V] in
/-- **A recorded block owns its constructors** (`LfpOwn`; the old `blockLfpOwn`): every
member's recorded constructor names (`IndCaps.ctors`) look up its constructors, stored at its
parameter count and concluding in the member at the parameters and indices. -/
theorem lfpOwn_of {envC : Env} {D : LfpDatumS V} (ctorsOf : Nat → List (ConstantVal × Nat))
    {lps : List Name}
    (hn : ∀ c, c < D.k → D.nctors c = (ctorsOf c).length)
    (hname : ∀ c, c < D.k → ∀ j, j < D.nctors c →
      D.ctorName c j = ((ctorsOf c).getD j default).1.name)
    (hfindT : ∀ m, m < D.k → ∃ cv caps, envC.find? (D.member m) = some (.indInfo cv caps) ∧
      caps.nparams = D.nP ∧ cv.levelParams = lps ∧ caps.ctors = (ctorsOf m).map (·.1.name))
    (hlps : lps.Nodup)
    (hfindC : ∀ c, c < D.k → ∀ ctor ∈ ctorsOf c,
      envC.find? ctor.1.name = some (.ctorInfo ctor.1 D.nP ctor.2 (D.member c)))
    (hshape : ∀ m, m < D.k → ∀ ctor ∈ ctorsOf m, ∃ bs args,
      ctor.1.type.stripPis (D.nP + ctor.2)
        = some (bs, Expr.mkAppN (.const (D.member m) (ctor.1.levelParams.map .param)) args) ∧
      args.length = D.nP + D.nIdx m)
    (hnodup : ∀ c, c < D.k → ((ctorsOf c).map (·.1.name)).Nodup) :
    LfpOwn envC D := by
  -- a member's recorded constructors, looked up
  have hentry : ∀ c, c < D.k → ∀ caps : IndCaps, caps.ctors = (ctorsOf c).map (·.1.name) →
      caps.ctors.filterMap (ctorLook envC.find? (D.member c))
        = (ctorsOf c).map fun ctor => (ctor.1, D.nP, ctor.2) := by
    intro c hc caps hcs
    rw [hcs, List.filterMap_map]
    have hall : ∀ a ∈ ctorsOf c,
        ((ctorLook envC.find? (D.member c)) ∘ fun ctor => ctor.1.name) a
          = some (a.1, D.nP, a.2) := by
      intro a ha
      obtain ⟨bs, args, hs, -⟩ := hshape c hc a ha
      show (envC.find? a.1.name).bind (ctorEntry (D.member c)) = _
      rw [hfindC c hc a ha, Option.bind_some]
      exact ctorEntry_self rfl hs (by rw [ConLeche.Expr.getAppFn_mkAppN]; rfl)
    generalize ctorsOf c = l at hall
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.filterMap_cons, hall a List.mem_cons_self, List.map_cons,
        ih fun a' ha' => hall a' (List.mem_cons_of_mem _ ha')]
  have hnc : ∀ c, c < D.k → ∃ cv caps, envC.find? (D.member c) = some (.indInfo cv caps) ∧
      caps.nparams = D.nP ∧ cv.levelParams = lps ∧
      ConLeche.nestContainer (envCtx envC) (D.member c)
        = nestPick caps ((ctorsOf c).map fun ctor => (ctor.1, D.nP, ctor.2)) := by
    intro c hc
    obtain ⟨cv, caps, hf, hnp, hl, hcs⟩ := hfindT c hc
    refine ⟨cv, caps, hf, hnp, hl, ?_⟩
    rw [nestContainer_eq]
    show (match envC.find? (D.member c) with
      | some (.indInfo _ caps) =>
        nestPick caps (caps.ctors.filterMap (ctorLook envC.find? (D.member c)))
      | _ => none) = _
    rw [hf]
    show nestPick caps (caps.ctors.filterMap (ctorLook envC.find? (D.member c))) = _
    rw [hentry c hc caps hcs]
  have hpick : ∀ (caps : IndCaps) (l : List (ConstantVal × Nat)), l ≠ [] →
      nestPick caps (l.map fun ctor => (ctor.1, D.nP, ctor.2)) = some (D.nP, l) := by
    intro caps l hl
    obtain ⟨a, l', rfl⟩ := List.exists_cons_of_ne_nil hl
    simp [nestPick, List.map_map, Function.comp_def]
  have hget : ∀ c, c < D.k → ∀ j (hj : j < (ctorsOf c).length),
      envC.find? (D.ctorName c j) = some (.ctorInfo (ctorsOf c)[j].1 D.nP (ctorsOf c)[j].2
        (D.member c)) := by
    intro c hc j hj
    rw [hname c hc j (by rw [hn c hc]; exact hj), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hj, Option.getD_some]
    exact hfindC c hc _ (List.getElem_mem hj)
  refine ⟨fun c hc => ?_, fun c hc nP' hL => ?_, fun c hc => ?_, fun c hc j hj => ?_,
    fun c hc j j' hj hj' heq => ?_⟩
  rotate_right
  · have h1 : j < (ctorsOf c).length := by rw [← hn c hc]; exact hj
    have h2 : j' < (ctorsOf c).length := by rw [← hn c hc]; exact hj'
    rw [hname c hc j hj, hname c hc j' hj', List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
      at heq
    have hl1 : j < ((ctorsOf c).map (·.1.name)).length := by simpa using h1
    have hl2 : j' < ((ctorsOf c).map (·.1.name)).length := by simpa using h2
    exact ((hnodup c hc).getElem_inj (hi := hl1) (hj := hl2)).mp (by simpa using heq)
  · obtain ⟨cv, caps, -, hnp, -, hN⟩ := hnc c hc
    rw [hN]
    by_cases hl : ctorsOf c = []
    · refine ⟨caps.nparams, [], by rw [hl]; rfl, ?_, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
      rw [hn c hc, hl]
    · exact ⟨D.nP, ctorsOf c, hpick caps _ hl, (hn c hc).symm, fun j hj =>
        ⟨D.member c, hget c hc j hj⟩⟩
  · obtain ⟨cv, caps, hf, hnp, hl, hN⟩ := hnc c hc
    rw [hN] at hL
    have hnil : ctorsOf c = [] := by
      by_cases hne : ctorsOf c = []
      · exact hne
      · rw [hpick caps _ hne] at hL
        simp only [Option.some.injEq, Prod.mk.injEq] at hL
        exact absurd hL.2 hne
    rw [hnil] at hL
    obtain rfl : caps.nparams = nP' := by
      simp only [List.map_nil, nestPick, Option.some.injEq, Prod.mk.injEq] at hL
      exact hL.1
    refine ⟨cv, caps, hf, hl ▸ hlps, hnp.symm, fun mm hmm => ?_⟩
    obtain ⟨cvm, capsm, hfm, -, hlm, -⟩ := hfindT mm hmm
    exact ⟨cvm, capsm, hfm, by rw [hlm, hl]⟩
  · obtain ⟨cv, caps, hf, -, hl, -⟩ := hfindT c hc
    exact ⟨cv, caps, hf, hl ▸ hlps⟩
  · have hj' : j < (ctorsOf c).length := by rw [← hn c hc]; exact hj
    refine ⟨(ctorsOf c)[j].1, D.nP, (ctorsOf c)[j].2, D.member c, hget c hc j hj', ?_⟩
    exact hshape c hc _ (List.getElem_mem hj')

/-! ## The run's constructors -/

section Run

variable {env env₁ : Env} {p p₁ : BlockShape} {isRec : Bool}
  {sortsss : List (List (List Level))}

omit [SetTheory V] in
/-- **Constructor `j` of member `c`, as checked** (`SumCtorRun`, at the formers'
environment). -/
theorem blockCtor_run
    (hCtors : ConLeche.BlockCtorsRun .verified env₁ env₁ p₁ p₁.members sortsss)
    {c j : Nat} (hc : c < p₁.k) (hj : j < (blkMem p₁ c).ctors.length) :
    ∃ sorts, ConLeche.SumCtorRun .verified env₁ env₁ (blkMem p₁ c).cvT.name p₁.lps p₁.nP
      (blkMem p₁ c).nIdx p₁.resSort p₁.isProp p₁.large (blkCtor p₁ c j).1 (blkCtor p₁ c j).2
      (blkMem p₁ c).cvT (blkCtor p₁ c j).1 sorts := by
  obtain ⟨sortss, -, hS⟩ := hCtors.2 c (blkMem p₁ c) (blkMem_getElem? hc)
  have hgj : (blkMem p₁ c).ctors[j]? = some (blkCtor p₁ c j) := by
    unfold blkCtor; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
  obtain ⟨-, sorts, -, hrun⟩ := hS.2.2 j _ _ hgj hgj
  exact ⟨sorts, hrun⟩

omit [SetTheory V] in
theorem blkCtor_mem {p : BlockShape} {c j : Nat} (hj : j < (blkMem p c).ctors.length) :
    blkCtor p c j ∈ (blkMem p c).ctors := by
  unfold blkCtor
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  exact List.getElem_mem hj

/-- **A constructor's parameter telescope is the block's** along its fits, at every model of the
formers' environment valued as the base off the stored names: official's domain agreement
(`checkStructDomsAt`, against the member's own former) read by the definitional-equality claim,
then the members' parameter agreement (`blockFormers_parsTeleEq`). -/
theorem blockCtor_parsTeleEq (m : EnvModelS V env) (hoff : OffBase env m.M)
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms)
    (hCtors : ConLeche.BlockCtorsRun .verified env₁ env₁ p₁ p₁.members sortsss)
    (mX : EnvModelS V env₁) (hoffX : OffBase env₁ mX.M) (hagX : AgreeOn env m.M mX.M)
    (isorts : List (List Level)) {c j : Nat} (hc : c < p₁.k)
    (hj : j < (blkMem p₁ c).ctors.length) (ψ : Name → Nat) :
    TeleEq (teleS mX.M ψ p₁.nP (blkCtor p₁ c j).1.type)
      ((BlockDataS.ofRun m.M p₁ isorts).params ψ) := by
  obtain ⟨sorts, hrun⟩ := blockCtor_run hCtors hc hj
  obtain ⟨⟨-, hccv⟩, ⟨cbs, es, hst, -⟩, fvsP, crest, tfvs, trest, xF, iA, hopC, hopT, hdoms, -⟩ :=
    hrun
  obtain ⟨-, -, hlbC, hfC, -⟩ := ConLeche.checkConstantVal_inv hccv
  have hsC : ((blkCtor p₁ c j).1.type.stripPis p₁.nP).isSome = true :=
    RulesS.stripPis_mono (by rw [hst]; rfl) (Nat.le_add_right _ _)
  obtain ⟨u, hwC, -⟩ := checkedType_sortRow mX hoffX hccv ψ
  obtain ⟨s, hccvT, ⟨bs, hstT⟩, -⟩ := blockFormer_run hInd hc
  obtain ⟨-, -, hlbT, hfT, -⟩ := ConLeche.checkConstantVal_inv hccvT
  have hsT : ((blkMem p₁ c).cvT.type.stripPis p₁.nP).isSome = true :=
    RulesS.stripPis_mono (by rw [hstT]; rfl) (Nat.le_add_right _ _)
  have hcrT := (ConLeche.checkConstantVal_typeWF hccvT).2.2.1
  have hwT : WellDenoted mX.M ψ σ₀ ρ₀ (blkMem p₁ c).cvT.type :=
    (WD_congr_M hagX ρ₀ hcrT).mp (blockFormer_sem m hoff hInd hAt hc ψ).1.1
  have hpin : ∀ i, i < p₁.nP → ∃ a b, fvsP[i]? = some a ∧ tfvs[i]? = some b ∧
      ConLeche.isDefEqCore .verified false env₁ i a.fvarTypeD b.fvarTypeD = .ok true := by
    intro i hi
    obtain ⟨a, b, ha, hb, hd⟩ := ConLeche.checkStructDomsAt_inv hdoms i hi
    rw [List.getElem?_map] at hb
    obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp hb
    exact ⟨a, b', ha, hb', by rw [Nat.zero_add] at hd; exact hd⟩
  have h1 := teleEq_of_prefixFits p₁.nP hsC hsT fun k hk zs =>
    fitsS_evalTele_iff_of_defeq (harvestClaims mX hoffX ψ) hfC hlbC hsC hwC hfT hlbT hsT hwT hopC
      hopT hpin k hk zs
  have h2 := blockFormers_parsTeleEq m hoff hInd hAt isorts c hc ψ
  have h3 : teleS mX.M ψ p₁.nP (blkMem p₁ c).cvT.type = teleS m.M ψ p₁.nP (blkMem p₁ c).cvT.type :=
    (evalTele_congr_M hagX _ _ hcrT).symm
  change TeleEq _ (teleS mX.M ψ p₁.nP (blkMem p₁ c).cvT.type) at h1
  rw [h3] at h1
  exact teleEq_comp h1 h2

end Run

/-! ## The model at the constructors' environment -/

section Model

variable {env env₁ : Env} {p p₁ : BlockShape} {isRec : Bool}
  {sortsss : List (List (List Level))}

/-- A constructor's leaf at its level count, the point off it. -/
@[expose] noncomputable def ctorLeafAt (d : BlockDataS V) (c j : Nat) (vals : List Nat) : V :=
  if vals.length = d.lps.length then d.ctorLeaf c j vals else pt

/-- **The formers valued by their leaves** (`blockFormers_leaves` at the run datum's former
leaves): the model of the formers' environment whose block names are the former leaves. -/
theorem blockFormers_real (m : EnvModelS V env) (hoff : OffBase env m.M) (hcov : LfpCover m [])
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms)
    (hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps)
    (hresM : ∀ ms ∈ p.members, ConLeche.reservedBasisNames.contains ms.cvT.name = false)
    (hnd : p.memberNames.Nodup) (isorts : List (List Level)) :
    ∃ mF : EnvModelS V env₁, AgreeOn env m.M mF.M ∧ mF.lfpBlocks = m.lfpBlocks ∧
      OffBase env₁ mF.M ∧ LfpCover mF p₁.memberNames ∧
      ∀ c, c < p₁.k → mF.M (blkMem p₁ c).cvT.name = (BlockDataS.ofRun m.M p₁ isorts).formerLeaf c := by
  have hlps₁ : ∀ c, c < p₁.k → (blkMem p₁ c).cvT.levelParams = p₁.lps :=
    fun c hc => blockFormer_lps hInd hlps hc
  have hparsTE := blockFormers_parsTeleEq m hoff hInd hAt isorts
  exact blockFormers_leaves m hoff hcov hInd hAt hresM hnd (fun c => (BlockDataS.ofRun m.M p₁ isorts).formerLeaf c) (fun c hc vals hl => by
      have hlpsD : (blkMem p₁ c).declared.levelParams = p₁.lps := by
        rw [← (blockMemberAt hInd hAt hc).lps]; exact hlps₁ c hc
      obtain ⟨s, -, ⟨bs, hst⟩, hs⟩ := blockFormer_run hInd hc
      rw [hlpsD, (blockFormer_sem m hoff hInd hAt hc _).2.2.1]
      have hstrip : ((blkMem p₁ c).cvT.type.stripPis (p₁.nP + (blkMem p₁ c).nIdx)).isSome = true := by
        rw [hst]; rfl
      have hev : eval m.M (Level.assign p₁.lps vals) σ₀ ρ₀ (blkMem p₁ c).cvT.type =
          piTele ((BlockDataS.ofRun m.M p₁ isorts).pars c (Level.assign p₁.lps vals)) fun ps =>
            piTele ((BlockDataS.ofRun m.M p₁ isorts).ids c (Level.assign p₁.lps vals) ps)
              fun _ => (univ ((BlockDataS.ofRun m.M p₁ isorts).w (Level.assign p₁.lps vals)) : V) :=
        ofStored_former_eval (V := V) (M₀ := m.M) (names := p₁.memberNames) (lps := p₁.lps)
          (k := p₁.k) (nP := p₁.nP) (resSort := p₁.resSort) (nIdx := fun c => (blkMem p₁ c).nIdx)
          (formerTy := fun c => (blkMem p₁ c).cvT.type)
          (u := fun c ψ => idxUnivS (restrictLv p₁.lps ψ) (isorts.getD c []))
          (nctors := fun c => (blkMem p₁ c).ctors.length)
          (ctorName := fun c j => (blkCtor p₁ c j).1.name) (nF := fun c j => (blkCtor p₁ c j).2)
          (crest := blkCrest p₁) (idxArgs := blkIdxArgs p₁) (mm := c) hstrip
          (stripPis_snd_eq_piBody _ hst).symm hs _
      rw [hev]
      exact BlockDataS.formerLeaf_mem hc vals (hparsTE c hc _))

/-- **The real model of a checked block at its constructors' environment** (see the module
docstring): the formers and constructors valued by their leaves, the block recorded and
covered.  Premises from the other lanes: the datum's level locality and the clause's
obligations (`BlockDataS.lfpClause`'s `hidxOk`, `hfitAcc`, `hresIdxFit`, `hfieldsOk`; `hparsFit`
is `blockFormers_parsFit`), and the constructors' crest facts (`hcrest`, the crest part of
`BlockDataS.ofStored_lfpOk`'s `hctor`). -/
theorem blockCtors_model (m : EnvModelS V env) (hoff : OffBase env m.M) (hcov : LfpCover m [])
    (hInd : ConLeche.checkBlockInds (pureOps .verified) env p isRec = .ok (env₁, p₁))
    (hAt : ∀ ms ∈ p.members, ConLeche.MemberAt env p.nP ms)
    (hlps : ∀ ms ∈ p.members, ms.cvT.levelParams = p.lps)
    (hClps : ∀ c ∈ p.allCtors, c.1.levelParams = p.lps)
    (hresM : ∀ ms ∈ p.members, ConLeche.reservedBasisNames.contains ms.cvT.name = false)
    (hresC : ∀ c ∈ p.allCtors, ConLeche.reservedBasisNames.contains c.1.name = false)
    (hnd : p.memberNames.Nodup) (hndC : (p.allCtors.map (·.1.name)).Nodup)
    (hCtors : ConLeche.BlockCtorsRun .verified env₁ env₁ p₁ p₁.members sortsss)
    (isorts : List (List Level))
    (hloc : (BlockDataS.ofRun m.M p₁ isorts).LvLocal)
    (hidxOk : ∀ (ψ : Name → Nat) (ps : List V),
      FitsS ((BlockDataS.ofRun m.M p₁ isorts).params ψ) ps →
      ∀ c, c < (BlockDataS.ofRun m.M p₁ isorts).k →
        TeleIn ((BlockDataS.ofRun m.M p₁ isorts).u c ψ)
          ((BlockDataS.ofRun m.M p₁ isorts).ids c ψ ps))
    (hfitAcc : ∀ (ψ : Name → Nat) (ps : List V),
      FitsS ((BlockDataS.ofRun m.M p₁ isorts).params ψ) ps →
      ∃ A, ((BlockDataS.ofRun m.M p₁ isorts).w ψ ≠ 0 →
          A ∈ˢ (tg ((BlockDataS.ofRun m.M p₁ isorts).w ψ) : V)) ∧
        (BlockDataS.ofRun m.M p₁ isorts).toLfp.FitAcc ψ ps A)
    (hresIdxFit : ∀ (ψ : Name → Nat) (ps : List V),
      FitsS ((BlockDataS.ofRun m.M p₁ isorts).params ψ) ps →
      ∀ c, c < (BlockDataS.ofRun m.M p₁ isorts).k →
      ∀ j, j < (BlockDataS.ofRun m.M p₁ isorts).nctors c → ∀ fs : List V,
        FitsS ((BlockDataS.ofRun m.M p₁ isorts).fields ψ c j ps
          ((BlockDataS.ofRun m.M p₁ isorts).toLfp.holes ψ ps
            ((BlockDataS.ofRun m.M p₁ isorts).toLfp.carrier ψ ps))) fs →
        FitsS ((BlockDataS.ofRun m.M p₁ isorts).ids c ψ ps)
          ((BlockDataS.ofRun m.M p₁ isorts).resIdx ψ c j ps
            ((BlockDataS.ofRun m.M p₁ isorts).toLfp.holes ψ ps
              ((BlockDataS.ofRun m.M p₁ isorts).toLfp.carrier ψ ps)) fs))
    (hfieldsOk : ∀ (ψ : Name → Nat) (ps : List V),
      FitsS ((BlockDataS.ofRun m.M p₁ isorts).params ψ) ps →
      (BlockDataS.ofRun m.M p₁ isorts).w ψ ≠ 0 →
      ∀ X, InTupleSpace ((BlockDataS.ofRun m.M p₁ isorts).w ψ) (BlockDataS.ofRun m.M p₁ isorts).k
        ((BlockDataS.ofRun m.M p₁ isorts).toLfp.idx ψ ps) X →
      ∀ c, c < (BlockDataS.ofRun m.M p₁ isorts).k →
      ∀ j, j < (BlockDataS.ofRun m.M p₁ isorts).nctors c →
        TeleIn ((BlockDataS.ofRun m.M p₁ isorts).w ψ)
          ((BlockDataS.ofRun m.M p₁ isorts).fields ψ c j ps
            ((BlockDataS.ofRun m.M p₁ isorts).toLfp.holes ψ ps X)))
    (hcrest : ∀ c, c < p₁.k → ∀ j, j < (blkMem p₁ c).ctors.length → ∃ ty : Expr,
      ConLeche.nestCanonCrest p₁.memberNames (p₁.lps.map .param) p₁.nP (blkCtor p₁ c j).1.type
          = some (blkCrest p₁ c j) ∧
      (blkCrest p₁ c j).nestOcc p₁.memberNames 0 0 = false ∧
      ((blkCrest p₁ c j).stripPis (blkCtor p₁ c j).2).isSome = true ∧
      piBody (blkCtor p₁ c j).2 (blkCrest p₁ c j)
        = Expr.mkAppN (.fvar (p₁.nP + c) ty) (blkIdxArgs p₁ c j) ∧
      (blkCrest p₁ c j).constsResolve env₁ = true ∧
      ∀ a ∈ blkIdxArgs p₁ c j, a.constsResolve env₁ = true) :
    ∃ mC : EnvModelS V (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁),
      AgreeOn env m.M mC.M ∧
      (∀ c, c < p₁.k →
        mC.M (blkMem p₁ c).cvT.name = (BlockDataS.ofRun m.M p₁ isorts).formerLeaf c) ∧
      (∀ c, c < p₁.k → ∀ j, j < (blkMem p₁ c).ctors.length → ∀ vals : List Nat,
        vals.length = p₁.lps.length →
        mC.M (blkCtor p₁ c j).1.name vals = (BlockDataS.ofRun m.M p₁ isorts).ctorLeaf c j vals) ∧
      (∀ c, c < p₁.k → ∀ j, j < (blkMem p₁ c).ctors.length → ∀ ψ : Name → Nat,
        TeleEq (teleS mC.M ψ p₁.nP (blkCtor p₁ c j).1.type)
          ((BlockDataS.ofRun m.M p₁ isorts).params ψ)) ∧
      mC.lfpBlocks = (BlockDataS.ofRun m.M p₁ isorts).toLfp :: m.lfpBlocks ∧
      OffBase (ConLeche.consBlockCtors p₁.nP p₁.ctorGroups env₁) mC.M ∧ LfpCover mC [] := by
  obtain ⟨hm, hnP, hlpsEq, hnm, hk, he⟩ := blockInds_keeps hInd
  have hlps₁ : ∀ c, c < p₁.k → (blkMem p₁ c).cvT.levelParams = p₁.lps :=
    fun c hc => blockFormer_lps hInd hlps hc
  have hallC : p₁.allCtors = p.allCtors := by unfold BlockShape.allCtors; rw [hm]
  have hlen : p₁.memberNames.length = p₁.k := List.length_map _
  have hlpsNd : p₁.lps.Nodup := by
    by_cases h0 : 0 < p₁.k
    · obtain ⟨-, hccv0, -⟩ := blockFormer_run hInd h0
      rw [← hlps₁ 0 h0]
      exact ConLeche.nodup_of_nameNodup (ConLeche.checkConstantVal_inv hccv0).2.1
    · have : p₁.members = [] :=
        List.eq_nil_of_length_eq_zero (by unfold BlockShape.k at h0; omega)
      unfold BlockShape.lps; rw [this]; exact List.nodup_nil
  have hClps₁ : ∀ c, c < p₁.k → ∀ j, j < (blkMem p₁ c).ctors.length →
      (blkCtor p₁ c j).1.levelParams = p₁.lps := fun c hc j hj => by
    rw [hlpsEq]; exact hClps _ (hallC ▸ blkCtor_mem_allCtors hc hj)
  -- the pre-block names stay stored at the formers' environment
  have henv₁ : ∀ n, (env.find? n).isSome = true → env₁.find? n = env.find? n := by
    intro n hn
    rw [he]
    refine ConLeche.Semantics.consBlockInds_find?_of_ne fun cv hcv hcn => ?_
    obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp hcv
    have hfr := ConLeche.Semantics.checkBlockInds_fresh hInd ms.cvT (List.mem_map_of_mem hms)
    rw [(hAt ms hms).name, hcn] at hfr
    rw [hfr] at hn; exact nomatch hn
  -- the formers, valued by their leaves
  obtain ⟨mF, hagF, hLF, hoffF, hcovF, hvalF⟩ :=
    blockFormers_real m hoff hcov hInd hAt hlps hresM hnd isorts
  have hnd₁ : p₁.memberNames.Nodup := by rw [hnm]; exact hnd
  have hOF : AgreeOff env₁ p₁.memberNames m.M mF.M :=
    agreeOff_of_run hInd hAt hnd₁ m.wf mF.wf mF.laws.basis_pinned.natKinds hagF
  have hMF : ∀ mm, mm < p₁.k → mF.M (p₁.memberNames.getD mm .anonymous) =
      (BlockDataS.ofRun m.M p₁ isorts).formerLeaf mm := fun mm hmm => by
    rw [memberNames_getD hmm, hvalF mm hmm]
  -- the constructors, valued by their leaves
  let ι := {x : Nat × Nat // x ∈ ctorIx p₁}
  let ci : ι → ConstantInfo := fun x => ctorCI p₁ x.1
  let L : ι → List Nat → V := fun x => ctorLeafAt (BlockDataS.ofRun m.M p₁ isorts) x.1.1 x.1.2
  have hx : ∀ x : ι, x.1.1 < p₁.k ∧ x.1.2 < (blkMem p₁ x.1.1).ctors.length :=
    fun x => mem_ctorIx.mp x.2
  have hattach : (ctorIx p₁).attach.map ci = (ctorIx p₁).map (ctorCI p₁) :=
    List.attach_map_val
  obtain ⟨m₂, hag₂, hL₂, hoff₂, hcov₂, hval₂⟩ := consCtorsS ci L mF.M
    (fun x => ⟨_, _, _, _, rfl⟩)
    (fun x => hresC _ (hallC ▸ blkCtor_mem_allCtors (hx x).1 (hx x).2))
    (fun x => by
      obtain ⟨_, hrun⟩ := blockCtor_run hCtors (hx x).1 (hx x).2
      exact ConLeche.checkConstantVal_opName_false hrun.1.2)
    (fun x => by
      obtain ⟨_, hrun⟩ := blockCtor_run hCtors (hx x).1 (hx x).2
      exact (ConLeche.direct_sum_ctor_typeWF hrun).2.2.1)
    (fun x vals hl => by
      obtain ⟨hc, hj⟩ := hx x
      obtain ⟨_, hrun⟩ := blockCtor_run hCtors hc hj
      have hccv := hrun.1.2
      obtain ⟨-, ⟨cbs, es, hst, -⟩, -⟩ := hrun
      obtain ⟨-, -, -, hfC, -⟩ := ConLeche.checkConstantVal_inv hccv
      obtain ⟨ty, hA, hocc, hsA, hbody, hAr, hargs⟩ := hcrest _ hc _ hj
      have hlC := hClps₁ _ hc _ hj
      show WellDenotedTy mF.M (Level.assign (blkCtor p₁ x.1.1 x.1.2).1.levelParams vals) σ₀ ρ₀
          (blkCtor p₁ x.1.1 x.1.2).1.type ∧
        L x vals ∈ˢ eval mF.M (Level.assign (blkCtor p₁ x.1.1 x.1.2).1.levelParams vals) σ₀ ρ₀
          (blkCtor p₁ x.1.1 x.1.2).1.type
      change vals.length = (blkCtor p₁ x.1.1 x.1.2).1.levelParams.length at hl
      rw [hlC] at hl ⊢
      obtain ⟨u, hwC, huC⟩ := checkedType_sortRow mF hoffF hccv (Level.assign p₁.lps vals)
      refine ⟨⟨hwC, IsTy_of_mem_univ huC⟩, ?_⟩
      have hev := ofStored_ctorType_eval (env₀ := env₁) (M := mF.M) hOF hloc hlen
        (ψ := Level.assign p₁.lps vals)
        (fun mm hmm => by rw [hMF mm hmm]; rfl) hc hfC
        (RulesS.stripPis_mono (by rw [hst]; rfl) (Nat.le_add_right _ _)) hA hsA hbody hAr hocc hargs
        (blockCtor_parsTeleEq m hoff hInd hAt hCtors mF hoffF hagF isorts hc hj _)
        (fun ps hp fs hf => hresIdxFit _ ps hp _ hc _ hj fs hf)
      show (if vals.length = p₁.lps.length then _ else pt) ∈ˢ evalS mF.M _ _
      simp only [hl, ↓reduceIte]
      rw [hev]
      exact ofStored_ctorLeaf_mem hc hj hidxOk hfitAcc hresIdxFit hfieldsOk vals)
    (fun x vals hl => by
      show (if vals.length = p₁.lps.length then _ else pt) = pt
      have hl' : vals.length ≠ p₁.lps.length := by rw [← hClps₁ _ (hx x).1 _ (hx x).2]; exact hl
      simp only [hl', ↓reduceIte])
    (fun x env'' henv hcr => by
      obtain ⟨_, hrun⟩ := blockCtor_run hCtors (hx x).1 (hx x).2
      obtain ⟨h1, h2, -, h4, h5⟩ := ConLeche.direct_sum_ctor_typeWF hrun
      exact ConLeche.envWF_cons_ctor henv h1 h2 hcr h4 h5 hrun.head)
    p₁.memberNames
    (fun x C hC => by
      obtain ⟨hc, hj⟩ := hx x
      obtain ⟨_, hrun⟩ := blockCtor_run hCtors hc hj
      obtain ⟨-, ⟨cbs, es, hst, -⟩, -⟩ := hrun
      rw [ctorEntry_head rfl hst (by rw [ConLeche.Expr.getAppFn_mkAppN]; rfl) hC]
      exact List.mem_map_of_mem (blkMem_mem hc))
    (ctorIx p₁).attach env₁ mF
    (by
      rw [show ((ctorIx p₁).attach.map fun x => (ci x).name) =
        (ctorIx p₁).map (fun x => (ctorCI p₁ x).name) from
          List.attach_map_val (f := fun x => (ctorCI p₁ x).name),
        ctorIx_names, hallC]
      exact hndC)
    (fun x _ => by
      obtain ⟨hc, hj⟩ := hx x
      exact ConLeche.checkBlockCtors_fresh hCtors _ (List.mem_map_of_mem (blkMem_mem hc)) _
        (blkCtor_mem hj))
    (fun _ h => h) (fun _ _ => rfl) hoffF hcovF
  rw [consBlockCtors_eq_list, ← hattach]
  -- the formers' environment stays below the constructors'
  have hnew : (((ctorIx p₁).attach.map ci).reverse.map (·.name)).Nodup := by
    rw [List.map_reverse, (List.reverse_perm _).nodup_iff,
      show ((ctorIx p₁).attach.map ci).map (·.name) = (ctorIx p₁).map (fun x => (ctorCI p₁ x).name)
        by rw [List.map_map]; exact List.attach_map_val (f := fun x => (ctorCI p₁ x).name),
      ctorIx_names, hallC]
    exact hndC
  have hext : ∀ n ci', env₁.find? n = some ci' →
      Env.find? ⟨((ctorIx p₁).attach.map ci).reverse ++ env₁.consts, env₁.tables⟩ n = some ci' := by
    intro n ci' hf
    show List.find? _ (((ctorIx p₁).attach.map ci).reverse ++ env₁.consts) = _
    rw [List.find?_append]
    have hnone : (((ctorIx p₁).attach.map ci).reverse).find? (·.name == n) = none := by
      refine List.find?_eq_none.mpr fun c₀ hc₀ hb => ?_
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hc₀)
      obtain ⟨hc, hj⟩ := hx x
      have hfr := ConLeche.checkBlockCtors_fresh hCtors _ (List.mem_map_of_mem (blkMem_mem hc)) _
        (blkCtor_mem hj)
      rw [show (blkCtor p₁ x.1.1 x.1.2).1.name = n from beq_iff_eq.mp hb, hf] at hfr
      exact nomatch hfr
    rw [hnone]
    exact hf
  have hfindC : ∀ x : ι, Env.find? ⟨((ctorIx p₁).attach.map ci).reverse ++ env₁.consts,
      env₁.tables⟩ (ci x).name = some (ci x) := fun x =>
    find?_append_nodup hnew (List.mem_reverse.mpr (List.mem_map_of_mem (List.mem_attach _ x))) _
  have hag₂' : AgreeOn env m.M m₂.M := fun n hn => (hagF n hn).trans (hag₂ n (by
    rw [henv₁ n hn]; exact hn))
  have hmF : ∀ mm, mm < p₁.k → m₂.M (blkMem p₁ mm).cvT.name =
      (BlockDataS.ofRun m.M p₁ isorts).formerLeaf mm := fun mm hmm => by
    rw [← hag₂ _ (by rw [← memberNames_getD hmm, blockFormers_find hInd hAt hnd hmm]; rfl),
      hvalF mm hmm]
  have hcC : ∀ c, c < p₁.k → ∀ j, j < (blkMem p₁ c).ctors.length → ∀ vals : List Nat,
      vals.length = p₁.lps.length →
      m₂.M (blkCtor p₁ c j).1.name vals = (BlockDataS.ofRun m.M p₁ isorts).ctorLeaf c j vals := by
    intro c hc j hj vals hl
    have := hval₂ ⟨(c, j), mem_ctorIx.mpr ⟨hc, hj⟩⟩ (List.mem_attach _ _)
    rw [show (ci ⟨(c, j), mem_ctorIx.mpr ⟨hc, hj⟩⟩).name = (blkCtor p₁ c j).1.name from rfl] at this
    rw [this]
    show (if vals.length = p₁.lps.length then _ else pt) = _
    simp only [hl, ↓reduceIte]
  -- the block's record
  have hclause := BlockDataS.lfpClause (M := m₂.M) hloc
    (fun mm hmm => by
      show m₂.M (p₁.memberNames.getD mm .anonymous) = _
      rw [memberNames_getD hmm]; exact hmF mm hmm)
    (fun c hc j hj vals hl => hcC c hc j hj vals hl)
    hidxOk hfitAcc (blockFormers_parsFit m hoff hInd hAt isorts) hresIdxFit hfieldsOk
  have hteC : ∀ c, c < p₁.k → ∀ j, j < (blkMem p₁ c).ctors.length → ∀ ψ : Name → Nat,
      TeleEq (teleS m₂.M ψ p₁.nP (blkCtor p₁ c j).1.type)
        ((BlockDataS.ofRun m.M p₁ isorts).params ψ) := by
    intro c hc j hj ψ
    obtain ⟨_, hrun⟩ := blockCtor_run hCtors hc hj
    have hcr₁ := (ConLeche.checkConstantVal_typeWF hrun.1.2).2.2.1
    rw [show teleS m₂.M ψ p₁.nP (blkCtor p₁ c j).1.type =
      teleS mF.M ψ p₁.nP (blkCtor p₁ c j).1.type from (evalTele_congr_M hag₂ _ _ hcr₁).symm]
    exact blockCtor_parsTeleEq m hoff hInd hAt hCtors mF hoffF hagF isorts hc hj ψ
  have hok := BlockDataS.ofStored_lfpOk (env₀ := env₁)
    (agreeOff_of_run hInd hAt hnd₁ m.wf mF.wf mF.laws.basis_pinned.natKinds hag₂') hclause hlen
    (blockFormers_hmem m hoff hInd hAt hlps hnd hext hag₂')
    (blockFormers_hres hInd hlps)
    (fun c hc j hj => by
      obtain ⟨_, hrun⟩ := blockCtor_run hCtors hc hj
      have hccv := hrun.1.2
      obtain ⟨-, ⟨cbs, es, hst, -⟩, -⟩ := hrun
      obtain ⟨-, -, -, hfC, -⟩ := ConLeche.checkConstantVal_inv hccv
      have hcr₁ := (ConLeche.checkConstantVal_typeWF hccv).2.2.1
      obtain ⟨ty, hA, hocc, hsA, hbody, hAr, hargs⟩ := hcrest _ hc _ hj
      have hlC := hClps₁ _ hc _ hj
      refine ⟨(blkCtor p₁ c j).1, (blkMem p₁ c).cvT.name, ty,
        hfindC ⟨(c, j), mem_ctorIx.mpr ⟨hc, hj⟩⟩, hfC, hlC, fun ψ ps hps _ => ?_,
        by rw [hlC]; exact hA, hocc, hsA, hbody, hAr, hargs, cbs, es, ?_⟩
      · have hte := blockCtor_parsTeleEq m hoff hInd hAt hCtors mF hoffF hagF isorts hc hj ψ
        rw [show teleS m₂.M ψ p₁.nP (blkCtor p₁ c j).1.type =
          teleS mF.M ψ p₁.nP (blkCtor p₁ c j).1.type from (evalTele_congr_M hag₂ _ _ hcr₁).symm]
        exact hte.symm.fitsS_iff.mp hps
      · rw [hst, memberNames_getD hc, hlC])
    (fun c hc j hj cv iT hf ψ ps hp => by
      change Env.find? _ (ci ⟨(c, j), mem_ctorIx.mpr ⟨hc, hj⟩⟩).name =
        some (.ctorInfo cv p₁.nP (blkCtor p₁ c j).2 iT) at hf
      rw [hfindC] at hf
      dsimp only [ci, ctorCI] at hf
      obtain ⟨rfl, -, -, -⟩ := ConstantInfo.ctorInfo.inj (Option.some.inj hf)
      exact (hteC c hc j hj ψ).fitsS_iff.mp hp)
    -- the result indices: the override law at each stored constructor (as `blockCtors_genResIdx`)
    (fun c hc j hj cv iT hf ψ ps fs hp hfs => by
      have hc' : c < p₁.k := hc
      have hj' : j < (blkMem p₁ c).ctors.length := hj
      change Env.find? _ (ci ⟨(c, j), mem_ctorIx.mpr ⟨hc', hj'⟩⟩).name =
        some (.ctorInfo cv p₁.nP (blkCtor p₁ c j).2 iT) at hf
      rw [hfindC] at hf
      dsimp only [ci, ctorCI] at hf
      obtain ⟨rfl, -, -, -⟩ := ConstantInfo.ctorInfo.inj (Option.some.inj hf)
      obtain ⟨_, hrun⟩ := blockCtor_run hCtors hc' hj'
      have hccv := hrun.1.2
      obtain ⟨-, ⟨cbs, es, hst, -⟩, -⟩ := hrun
      obtain ⟨hfv, -, -, -⟩ := ConLeche.checkConstantVal_typeWF hccv
      obtain ⟨ty, hA, hocc, hsA, hbody, -, hargs⟩ := hcrest c hc' j hj'
      have hpb := stripPis_snd_eq_piBody _ hst
      exact ofStored_resIdx (env₀ := env₁)
        (agreeOff_of_run hInd hAt hnd₁ m.wf mF.wf mF.laws.basis_pinned.natKinds hag₂') hloc
        (List.length_map _) (ψ := ψ)
        (fun mm hmm => by rw [memberNames_getD hmm, hmF mm hmm]; rfl) hc' hfv
        (by rw [hst]; rfl) (T := (blkMem p₁ c).cvT.name) (us := p₁.lps.map .param)
        (by rw [← hpb, ConLeche.Expr.getAppFn_mkAppN]; rfl) hA hsA hbody hocc hargs hp hfs)
    -- the formers' parameter telescopes, at the final and the pre-block model
    (fun mm hmm ψ ps hp => by
      obtain ⟨-, hccv, -⟩ := blockFormer_run hInd hmm
      change FitsS (evalTele m₂.M ψ σ₀ p₁.nP ρ₀ (blkMem p₁ mm).cvT.type) ps at hp
      change FitsS (evalTele m.M ψ σ₀ p₁.nP ρ₀ (blkMem p₁ mm).cvT.type) ps
      rwa [evalTele_congr_M hag₂' _ _ (ConLeche.checkConstantVal_typeWF hccv).2.2.1])
  refine ⟨m₂.addLfp _ hok, hag₂', hmF, hcC, hteC,
    by show _ :: m₂.lfpBlocks = _; rw [hL₂, hLF]; rfl, hoff₂, ?_⟩
  refine hcov₂.addLfp_to _ hok (by rw [hnm]; exact hnd) hlen (fun mm hmm cv caps hf => ?_) ?_
    (by simp [BlockDataS.toLfp, BlockDataS.pre, BlockDataS.ofStored])
  · change Env.find? _ (p₁.memberNames.getD mm .anonymous) = _ at hf
    rw [hext _ _ (blockFormers_find hInd hAt hnd hmm)] at hf
    obtain ⟨-, rfl⟩ := ConstantInfo.indInfo.inj (Option.some.inj hf)
    exact blockCapsAt_all p₁ mm isRec
  · refine lfpOwn_of (D := (BlockDataS.ofRun m.M p₁ isorts).toLfp)
      (fun c => (blkMem p₁ c).ctors) (lps := p₁.lps) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun mm hmm => ⟨_, _, hext _ _ (blockFormers_find hInd hAt hnd hmm),
        (blockCapsAt_tele p₁ mm isRec).1,
        by rw [← (blockMemberAt hInd hAt hmm).lps]; exact hlps₁ mm hmm,
        blockCapsAt_ctors p₁ mm isRec⟩) hlpsNd (fun c hc ctor hct => ?_) (fun c hc ctor hct => ?_)
      (fun c hc => ?_)
    · obtain ⟨j, hj⟩ := List.getElem?_of_mem hct
      have hjl := (List.getElem?_eq_some_iff.mp hj).1
      have hb : blkCtor p₁ c j = ctor := by
        unfold blkCtor; rw [List.getD_eq_getElem?_getD, hj]; rfl
      have h' := hfindC ⟨(c, j), mem_ctorIx.mpr ⟨hc, hjl⟩⟩
      change Env.find? _ (blkCtor p₁ c j).1.name = some (ctorCI p₁ (c, j)) at h'
      dsimp only [ctorCI] at h'
      rw [hb] at h'
      show _ = some (ConstantInfo.ctorInfo ctor.1 p₁.nP ctor.2 (p₁.memberNames.getD c .anonymous))
      rw [memberNames_getD hc]; exact h'
    · obtain ⟨j, hj⟩ := List.getElem?_of_mem hct
      have hjl := (List.getElem?_eq_some_iff.mp hj).1
      have hb : blkCtor p₁ c j = ctor := by
        unfold blkCtor; rw [List.getD_eq_getElem?_getD, hj]; rfl
      obtain ⟨_, hrun⟩ := blockCtor_run hCtors hc hjl
      obtain ⟨-, ⟨cbs, es, hst, hes⟩, -⟩ := hrun
      rw [hb] at hst
      have hlC : ctor.1.levelParams = p₁.lps := hb ▸ hClps₁ c hc j hjl
      refine ⟨cbs, ConLeche.structPsAt ctor.2 p₁.nP ++ es, ?_, ?_⟩
      · show Expr.stripPis (p₁.nP + ctor.2) ctor.1.type =
          some (cbs, Expr.mkAppN (.const (p₁.memberNames.getD c .anonymous) _) _)
        rw [hst, memberNames_getD hc, hlC]
      · show (ConLeche.structPsAt ctor.2 p₁.nP ++ es).length = p₁.nP + (blkMem p₁ c).nIdx
        simp [ConLeche.structPsAt, hes]
    · have hsub : List.Sublist (blkMem p₁ c).ctors p₁.allCtors :=
        List.sublist_flatten_of_mem (List.mem_map_of_mem (blkMem_mem hc))
      have hnd' : (p₁.allCtors.map (·.1.name)).Nodup := by rw [hallC]; exact hndC
      exact hnd'.sublist (hsub.map _)

end Model

end ConLeche.Model
