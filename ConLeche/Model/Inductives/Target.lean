module

public import ConLeche.Model.Inductives.Abstracted
import ConLeche.Verify.SubstFvars
import ConLeche.Verify.Inductives.ReplaceApps
import ConLeche.Semantics.EvalGen
import ConLeche.Verify.PropReadInst
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.Subst
import ConLeche.Semantics.EvalKit
import ConLeche.Semantics.EvalLift
import ConLeche.Verify.Shift

public section

/-!
# The constructors' stored types on values

`decode` reads a constructor's stored type after its parameters `ps`, in a model whose formers,
applied to `ps`, are the holes of a tuple `X` (`Applied`): its telescope is the datum's field
telescope at `X`, and its result is the member's hole applied to the datum's result indices.
The proof replaces each member application by its hole (`evalReplace`), turning the stored type
into the abstracted one that `readBody` reads.  From `decode`, `introRead` gives the stored
type's value `introType`, and `Stored.resultFits` gives `Positive.target`: the result indices
fit the member's index telescope.
-/

namespace ConLeche.Model

variable {lim : Nat}
open Sem SetModel SetTheory Tower

universe w

section
variable {V : Type w} {N : Name → List Nat → V} {ψ : Name → Nat} {σ : Nat → V} [SetTheory V]

/-- A placeholder application of a constant reads as the constant applied to the frame's
parameter values. -/
theorem eval_phApp? {n : Nat} {e : Expr} {c : Name} {us : List Level}
    (h : e.phApp? 0 n = some (c, us)) (ρ : Nat → V) :
    eval N ψ σ ρ e = appList (N c (lv ψ us)) ((List.range n).map σ) := by
  induction n generalizing e with
  | zero => rw [Expr.phApp?_zero h]; rfl
  | succ n ih =>
    obtain ⟨f, ty, rfl, hf⟩ := Expr.phApp?_succ h
    rw [eval_app, ih hf, List.range_succ, List.map_append, appList_append, Nat.zero_add]
    rfl

end

section
variable {V : Type w} [SetTheory V]

theorem crestVal_range {ps hs : List V} {n : Nat} (len : ps.length = n) :
    (List.range n).map (crestVal ps hs) = ps := by
  apply List.ext_getElem
  · simp [len]
  intro i _ hi
  simp [crestVal, List.getD_eq_getElem?_getD, List.getElem?_append_left hi,
    List.getElem?_eq_getElem hi]

end

section
variable {V : Type w} {N : Name → List Nat → V} {ψ : Name → Nat} {σ : Nat → V} [SetTheory V]

/-- The body's arguments after instantiating the leading binders with closed expressions are
the original body's arguments read under those expressions' values. -/
theorem piBody_instPisWith_args_eval {c : Name} {us : List Level} {n : Nat} {e r : Expr}
    {ds : List Expr}
    (op : instPisWith ds e = some r) (strip : (e.stripPis (ds.length + n)).isSome = true)
    (closed : ∀ x ∈ ds, x.looseBVarsBounded 0 = true)
    (head : (piBody (ds.length + n) e).getAppFn = .const c us)
    (fs : List V) (len : fs.length = n) (ρ : Nat → V) :
    (piBody n r).getAppArgs.map (eval N ψ σ (pushList fs ρ)) =
      (piBody (ds.length + n) e).getAppArgs.map
        (eval N ψ σ (pushList fs (pushList (ds.map (eval N ψ σ ρ)) ρ))) := by
  induction ds generalizing e ρ with
  | nil =>
    simp only [instPisWith, Option.some.injEq] at op
    rw [op, List.length_nil, Nat.zero_add]
    rfl
  | cons a ds ih =>
    rw [List.length_cons, Nat.succ_add] at strip head ⊢
    obtain ⟨A, B, rfl, hb⟩ := stripPis_succ strip
    have ha := closed a List.mem_cons_self
    have tail := fun x hx => closed x (List.mem_cons_of_mem a hx)
    have headB : (piBody (ds.length + n) B).getAppFn = .const c us := head
    have hi := Expr.stripPis_instantiate1_isSome (v := a) _ 0 hb
    have he := Sem.piBody_instantiate1 (a := a) _ _ 0 hb
    rw [ih (e := B.instantiate1 a) op hi tail (by
      rw [he]; exact (getApp_instantiate1_of_const headB).1) ρ,
      he, (getApp_instantiate1_of_const headB).2, List.map_map, List.map_cons, pushList, piBody]
    let xs := ds.map (eval N ψ σ ρ)
    have hlen : 0 + (ds.length + n) = 0 + (xs ++ fs).length := by
      rw [List.length_append, len, List.length_map]
    refine List.map_congr_left fun x _ => ?_
    rw [Function.comp_apply, eval_instantiate1 ha, eval_closed ha _ ρ, hlen,
      ← pushList_append, ← pushList_instE, instE_zero, pushList_append]

end

theorem piBody_fvarsBelow_zero {e : Expr} (h : e.hasFvar = false) (n : Nat) :
    Expr.fvarsBelow 0 (piBody n e) := by
  apply fvarsBelow_piBodyE
  induction e <;> simp_all [Expr.hasFvar, Expr.fvarsBelow]

section
variable {V : Type w} {N : Name → List Nat → V} {ψ : Name → Nat} {σ : Nat → V} {ρ : BVarIdx → V}
  [SetTheory V]

/-- After a fitting prefix, the body of a well-denoted type is well denoted. -/
theorem wellDenotedTy_piBody_of_fit {e : Expr} {n : Nat} {xs : List V}
    (h : (e.stripPis n).isSome = true) (wd : WellDenotedTy N ψ σ ρ e)
    (fit : FitsS (evalTele N ψ σ n ρ e) xs) :
    WellDenotedTy N ψ σ (pushList xs ρ) (piBody n e) := by
  induction n generalizing e xs ρ with
  | zero =>
    have eq := List.length_eq_zero_iff.mp fit.length_eq
    subst xs
    exact wd
  | succ n ih =>
    obtain ⟨_, _, rfl, hs⟩ := stripPis_succ h
    cases xs with
    | nil => exact nomatch fit
    | cons x xs =>
      have ⟨hx, tail⟩ := FitsS_cons.mp fit
      exact ih (ρ := push x ρ) hs ((WD_forallE_hoist wd.1).2 x hx) tail

end

section
variable {V : Type w} {N : Name → List Nat → V} {ψ : Name → Nat} {σ : Nat → V} {ρ : BVarIdx → V}
  [SetTheory V]

/-- The bound parameter variables `structPsAt` read as the parameters. -/
theorem structPsAt_eval {ps fs : List V} {n k : Nat} (hp : ps.length = n) (hf : fs.length = k) :
    (structPsAt k n).map (eval N ψ σ (pushList fs (pushList ps ρ))) = ps := by
  subst n k
  apply List.ext_getElem
  · simp [structPsAt]
  intro i _ hi
  simp only [structPsAt, List.getElem_map, List.getElem_range, eval_bvar]
  rw [
    pushList_ge _ _ _ (by omega), pushList_lt _ _ _ (by omega),
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_reverse]; omega),
    Option.getD_some, List.getElem_reverse]
  congr 1
  omega

end

end ConLeche.Model

namespace ConLeche.Model.IndSig lim
open Sem SetModel SetTheory Tower

universe w
variable {V : Type w} [SetTheory V] {env env₂ : Env} {block : List ConstantInfo}
  {raw : BlockShape} {I : IndSig lim env block raw env₂}

section

variable {M N : Name → List Nat → V} {ψ : Name → Nat} {σ : Nat → V}

/-- The substitution of member applications by their holes. -/
def replace (lim : Nat) (I : IndSig lim env block raw env₂) :=
  nestCanonSub I.p.memberNames (I.p.lps.map .param) I.p.nP

/-- The frame of the parameters `ps` and the holes of the tuple `X`. -/
noncomputable def frame (lim : Nat) (I : IndSig lim env block raw env₂) (M : Name → List Nat → V)
    (ψ : Name → Nat) (ps : List V) (X : Nat → V) :=
  crestVal ps ((I.datum M).holes ψ ps X)

/-- **`N`'s formers at the hole tuple `X`**: each former, applied to the parameters `ps`, is
the hole value of `X`'s component. -/
@[expose] def Applied (D : LfpDatum V) (N : Name → List Nat → V)
    (ψ : Name → Nat) (ps : List V) (X : Nat → V) : Prop :=
  ∀ i, i < D.k → appList (N (D.member i) (D.lps.map ψ)) ps = D.holeVal ψ ps X i

/-- A model realizing the block applies its formers as the carrier's holes. -/
theorem Realizes.applied (r : I.Realizes M N) {ps : List V} (hp : FitsS ((I.datum M).params ψ) ps) :
    Applied (I.datum M) N ψ ps ((I.datum M).carrier ψ ps) := by
  intro i hi
  change FitsS (I.parameters M (I.p.lps.map ψ) 0) ps at hp
  change appList (N ((I.datum M).member i) (I.p.lps.map ψ)) ps = _
  rw [r.former _ hi _ (List.length_map _), IndSig.former, appList_lamTele _ hp]
  rfl

variable {D : LfpDatum V} {ps : List V} {X : Nat → V} (r : Applied D N ψ ps X)
  (hp : FitsS (D.params ψ) ps) (hk : D.names.length = D.k)
include r hp hk

/-- A member application and its hole read alike, under `Applied`. -/
theorem evalHole {e x : Expr}
    (h : e.appHole? (nestCanonSub D.names (D.lps.map .param) D.nP) 0 D.nP = some x) (ρ : Nat → V) :
    eval N ψ (crestVal ps (D.holes ψ ps X)) ρ x = eval N ψ (crestVal ps (D.holes ψ ps X)) ρ e := by
  have ⟨⟨c, us⟩, hit, sub⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨i, hi, name, rfl, rfl⟩ := nestCanonSub_some sub
  rw [hk] at hi
  have eq : D.member i = c := by
    rw [LfpDatum.member, List.getD_eq_getElem?_getD, name]; rfl
  have len := hp.length_eq
  rw [eval_phApp? hit, eval_fvar, crestVal_range len]
  have lvls : lv ψ (D.lps.map .param) = D.lps.map ψ := by rw [lv, List.map_map]; rfl
  rw [lvls, ← eq, r i hi, ← LfpDatum.holes_getD hi empty]
  unfold crestVal
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), len,
    Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD]

/-- Replacing member applications by their holes keeps the value, under `Applied`. -/
theorem evalReplace (e : Expr) (ρ : Nat → V) :
    eval N ψ (crestVal ps (D.holes ψ ps X)) ρ
      (e.replaceApps (nestCanonSub D.names (D.lps.map .param) D.nP) 0 D.nP) =
      eval N ψ (crestVal ps (D.holes ψ ps X)) ρ e := by
  induction e generalizing ρ with
  | bvar | sort | fvar | lit => rfl
  | const =>
    rw [Expr.replaceApps_const]
    split
    · exact evalHole r hp hk (by assumption) ρ
    rfl
  | app f x ih ix =>
    rw [Expr.replaceApps_app]
    split
    · exact evalHole r hp hk (by assumption) ρ
    rw [eval_app, ih, ix, eval_app]
  | lam _ _ d b | forallE _ _ d b =>
    simp only [Expr.replaceApps, eval_lam, eval_forallE, d ρ]
    congr 1
    exact funext fun _ => b _
  | letE _ _ _ _ v b => rw [Expr.replaceApps, eval_letE, v, b, eval_letE]
  | proj _ _ _ sub => rw [Expr.replaceApps, eval_proj, sub, eval_proj]

/-- `evalReplace` for a telescope. -/
theorem teleReplace {e : Expr} {n : Nat} (h : (e.stripPis n).isSome = true) (ρ : Nat → V) :
    evalTele N ψ (crestVal ps (D.holes ψ ps X)) n ρ
      (e.replaceApps (nestCanonSub D.names (D.lps.map .param) D.nP) 0 D.nP) =
      evalTele N ψ (crestVal ps (D.holes ψ ps X)) n ρ e := by
  induction n generalizing e ρ with
  | zero => rfl
  | succ n ih =>
    obtain ⟨_, _, rfl, hs⟩ := stripPis_succ h
    rw [Expr.replaceApps, evalTele, evalTele, evalReplace r hp hk]
    exact congrArg (TeleS.cons _) (funext fun x => ih hs (push x ρ))

end

section

variable {N : Name → List Nat → V} {ψ : Name → Nat} {σ : Nat → V}

/-- **A constructor's type after its parameters, on values**: under `Applied` at fitting
parameters, its telescope is the datum's field telescope at the holes, its result arguments
after the parameters are the datum's result indices, and its result is the member's hole
applied to them. -/
theorem decode (m : EnvModel V env) (a : EnvModel V I.E) (ag : AgreeOn env m.M N)
    {ps : List V} {X : Nat → V} (r : Applied (I.datum m.M) N ψ ps X)
    (i : Fin I.p.members.length) (j : Fin I.p.members[i.val].ctors.length)
    (hp : FitsS ((I.datum m.M).params ψ) ps) :
    let D := I.datum m.M
    let hs := D.holes ψ ps X
    let e := piBody I.p.nP (I.entry i j).1.type
    let n := (I.entry i j).2
    evalTele N ψ σ₀ n (pushList ps ρ₀) e = D.fields ψ i j ps hs ∧
    ∀ fs : List V, fs.length = n →
      let read := eval N ψ σ₀ (pushList fs (pushList ps ρ₀))
      ((piBody n e).getAppArgs.drop I.p.nP).map read = D.resIdx ψ i j ps hs fs ∧
      read (piBody n e) = appList (D.holeVal ψ ps X i)
        (D.resIdx ψ i j ps hs fs) := by
  let D := I.datum m.M
  let hs := D.holes ψ ps X
  let σ := I.frame m.M ψ ps X
  have hk : D.names.length = D.k := List.length_map _
  let C := I.ctor i j
  have ⟨dom, idx⟩ := I.readBody m a ag i j ψ ps hs
  have ⟨_, _, crest⟩ := I.crest i j
  dsimp only
  let cv := (I.entry i j).1
  let n := (I.entry i j).2
  let ds := nestPhs I.p.nP
  have len : ds.length = I.p.nP := by simp [ds, nestPhs]
  have vars : ∀ x ∈ ds, ∃ i t, x = Expr.fvar i t := by
    intro x hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    exact ⟨_, _, rfl⟩
  have closed : ∀ x ∈ ds, x.looseBVarsBounded 0 = true := by
    intro x hx
    obtain ⟨_, _, rfl⟩ := vars x hx
    rfl
  have val : ds.map (eval N ψ σ ρ₀) = ps := by
    rw [show ds = nestPhs I.p.nP from rfl, nestPhs, List.map_map]
    exact crestVal_range (hs := hs) hp.length_eq
  have ⟨_, args, sh, _⟩ := C.run.2.1
  have ⟨b, op, eq⟩ := Option.map_eq_some_iff.mp C.canon
  have no := (checkConstantVal_typeWF C.run.1.2).1
  rw [← I.entry_eq i j] at sh op no
  have strip : (cv.type.stripPis (ds.length + n)).isSome = true := by rw [len, sh]; rfl
  have head := piBody_of_stripPis sh
  have ⟨hb, ys, hy⟩ := piBody_instPisWith_mkAppN (pre := []) (args := args)
    (c := I.p.members[i.val].cvT.name) (us := I.p.lps.map .param)
    op strip vars (by rw [len]; exact head)
  have ⟨tele, body⟩ := evalTele_instPisWith (M := N) (φ := ψ) σ ds ρ₀ n op closed strip
  have ah := piBody_instPisWith_args_eval (N := N) (ψ := ψ) (σ := σ)
      (c := I.p.members[i.val].cvT.name)
    (us := I.p.lps.map .param) op strip closed (by rw [len, head, Expr.getAppFn_mkAppN]; rfl)
  have irr : ∀ l, l < 0 → (σ₀ : Nat → V) l = σ l := fun _ h => absurd h (Nat.not_lt_zero _)
  rw [val, len] at tele body
  refine ⟨?_, fun fs hf => ?_⟩
  · rw [evalTele_congr_σ irr _ _ (piBody_fvarsBelow_zero no _), ← tele, ← dom, ← eq]
    exact (teleReplace r hp hk hb ρ₀).symm
  have raw := ah fs hf ρ₀
  rw [val, len] at raw
  rw [len] at strip
  have free := piBody_fvarsBelow_zero no (I.p.nP + n)
  change b.replaceApps I.replace 0 I.p.nP = (I.ctor i j).abstracted at eq
  have he := (piBody_replaceApps hb I.replace I.p.nP).2
  refine ⟨?_, ?_⟩
  · rw [piBody_piBody strip, idx fs, ← eq, he, hy, List.nil_append,
      Expr.replaceApps_mkAppN_hit (f := I.replace) (I.holeAt i) (Expr.phApp?_nestPhs _ _ _),
      Expr.getAppArgs_mkAppN,
      show (Expr.fvar (I.p.nP + i.val) (.sort .zero)).getAppArgs = [] from rfl, List.nil_append,
      List.map_map]
    rw [hy, Expr.getAppArgs_mkAppN,
      show (Expr.const I.p.members[i.val].cvT.name (I.p.lps.map .param)).getAppArgs = [] from rfl,
      List.nil_append, List.nil_append, List.map_append] at raw
    refine Eq.trans (b := (ys.map (eval N ψ σ (pushList fs ρ₀)))) ?_
      (List.map_congr_left fun _ _ => (evalReplace r hp hk _ _).symm)
    have same := List.map_congr_left (f := eval N ψ σ₀ (pushList fs (pushList ps ρ₀)))
      (g := eval N ψ σ (pushList fs (pushList ps ρ₀))) (fun x hx =>
        eval_congr_σ irr _ (Expr.fvarsBelow_getAppArgs _ free x hx))
    rw [List.map_drop, same, ← raw]
    have length : ((nestPhs I.p.nP).map (eval N ψ σ (pushList fs ρ₀))).length = I.p.nP :=
      (List.length_map _).trans len
    exact List.drop_left' length
  · rw [eval_congr_σ irr _ (piBody_fvarsBelow_zero (Expr.not_hasFvar_of_fvarsBelow_zero
      (piBody_fvarsBelow_zero no I.p.nP)) n), ← body fs hf]
    have er : eval N ψ σ (pushList fs ρ₀) ((piBody n b).replaceApps I.replace 0 I.p.nP) =
        eval N ψ σ (pushList fs ρ₀) (piBody n b) := evalReplace r hp hk _ _
    rw [← er, ← he, eq]
    unfold σ frame
    rw [I.crestApp crest ψ ps hs fs hp.length_eq, ← idx fs, LfpDatum.holes_getD i.isLt empty]

/-- **A constructor's stored type has the value `introType`**, given its parameters are the
block's. -/
theorem introRead (m : EnvModel V env) (a : EnvModel V I.E) (ag : AgreeOn env m.M N)
    (r : I.Realizes m.M N) (clause : LfpClause N (I.datum m.M))
    (i : Fin I.p.members.length) (j : Fin I.p.members[i.val].ctors.length)
    (dom : TeleEq (teleS N ψ I.p.nP (I.entry i j).1.type) ((I.datum m.M).params ψ)) :
    evalS N ψ (I.entry i j).1.type = (I.datum m.M).introType ψ i j := by
  have hj : j.val < (I.datum m.M).nctors i := by rw [I.ctorCount m.M i]; exact j.isLt
  have ⟨_, _, sh, _⟩ := (I.ctor i j).run.2.1
  rw [← I.entry_eq i j] at sh
  have strip := Option.isSome_iff_exists.mpr ⟨_, sh⟩
  unfold evalS LfpDatum.introType
  rw [eval_piTele _ _ (stripPis_isSome_le (Nat.le_add_right _ _) strip)]
  refine piTele_congr_tele dom fun ps p => ?_
  have hp := dom.fitsS_iff.mp p
  have ⟨fields, result⟩ := decode m a ag (r.applied hp) i j hp
  rw [eval_piTele _ _ (stripPis_piBody _ _ _ strip), fields]
  refine piTele_congr_tele (TeleEq.refl _) fun fs fit => ?_
  exact ((result fs fit.length_eq).2).trans
    (LfpDatum.holeVal_app (clause.resIdxFit ψ ps hp i i.isLt j hj fs fit))

end

section

variable {N : Name → List Nat → V} {ψ : Name → Nat} {σ : Nat → V} {ρ : BVarIdx → V}

/-- **The constructors' result indices fit** the member's index telescope, at fitting
parameters and fields at the carrier (`Positive.target`). -/
theorem Stored.resultFits (S : I.Stored) (m : EnvModel V env) (off : OffBase env m.M)
    (i : Fin I.p.members.length) (j : Fin I.p.members[i.val].ctors.length) {ps fs : List V}
    (hp : FitsS ((I.datum m.M).params ψ) ps)
    (hf : FitsS ((I.datum m.M).fields ψ i j ps
      ((I.datum m.M).holes ψ ps ((I.datum m.M).carrier ψ ps))) fs) :
    FitsS ((I.datum m.M).ids i ψ ps) ((I.datum m.M).resIdx ψ i j ps
      ((I.datum m.M).holes ψ ps ((I.datum m.M).carrier ψ ps)) fs) := by
  have ⟨a, _, _⟩ := S.context m off
  let N := I.heads m.M
  have ag : AgreeOn env m.M N := by
    intro n hn
    funext ls
    simp [N, heads, hn]
  have r : I.Realizes m.M N := S.realizeWith m.M (fun n _ => m.M n)
  have ⟨wd, pars⟩ := S.domains m off (N := N) (fun _ _ => rfl) i j ψ
  have ⟨fields, result⟩ := decode m a ag (r.applied hp) i j hp
  have ⟨_, args, sh, len⟩ := (I.ctor i j).run.2.1
  rw [← I.entry_eq i j] at sh
  have strip := Option.isSome_iff_exists.mpr ⟨_, sh⟩
  have pre := wellDenotedTy_piBody_of_fit (stripPis_isSome_le (Nat.le_add_right _ _) strip) wd
      (pars.fitsS_iff.mpr hp)
  have fit := fields.symm ▸ hf
  have body := wellDenotedTy_piBody_of_fit (stripPis_piBody _ _ _ strip) pre fit
  have idx := (result fs hf.length_eq).1
  rw [piBody_piBody strip, piBody_of_stripPis sh] at body idx
  have size : (structPsAt (I.entry i j).2 I.p.nP).length = I.p.nP := by simp [structPsAt]
  rw [Expr.getAppArgs_mkAppN,
    show (Expr.const I.p.members[i.val].cvT.name (I.p.lps.map .param)).getAppArgs = [] from rfl,
    List.nil_append, List.drop_left' size] at idx
  have sp := ((WD_mkAppN_iff _ _).mp body.1).2.2
  have ne := body.2.ne_pt
  have lvls : (I.p.lps.map Level.param).map (Level.eval ψ) = I.p.lps.map ψ := by
    rw [List.map_map]; rfl
  rw [eval_mkAppN_appList] at ne
  have params := structPsAt_eval (N := N) (ψ := ψ) (σ := σ₀) (ρ := ρ₀)
    (show ps.length = I.p.nP from hp.length_eq)
    (show fs.length = (I.entry i j).2 from hf.length_eq)
  rw [List.map_append, params, eval_const, lvls, show N _ _ = _ from
    S.atMember m.M i (I.p.lps.map ψ), SpineOk_append] at sp
  rw [List.map_append, params, eval_const, lvls, show N _ _ = _ from
    S.atMember m.M i (I.p.lps.map ψ), appList_append] at ne
  rw [← idx]
  refine fitsS_of_spineOk (appList_mem _ (I.former_mem m.M _ i.isLt) hp) sp.2 ne ?_
  rw [List.length_map, len]
  change _ = (I.member i).nIdx
  rw [I.member_eq i]

end

end ConLeche.Model.IndSig lim
