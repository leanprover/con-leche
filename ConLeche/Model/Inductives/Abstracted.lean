module

public import ConLeche.Model.Inductives.Domains
import ConLeche.Verify.Inductives.ReplaceApps
import ConLeche.Semantics.EvalGen
import ConLeche.Verify.Subst
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.EnvGuards
import ConLeche.Verify.PropReadInst
import ConLeche.Verify.Inductives.BlockWF

public section

/-!
# The constructors' abstracted types

The positivity check records each constructor's type abstracted over the members
(`CtorSig.abstracted`): the parameters become the free variables `0 … nP - 1` and each member
applied to them becomes its hole, the free variable `nP + c`.  The abstracted type ends in its
member's hole applied to the result arguments (`crest`), and it mentions no member, so it reads
alike in `m.M` and in every model agreeing with `m` on `env` (`independent`).  `readBody`
reads it on values: its telescope is the datum's field telescope and its result arguments are
the datum's result indices (`fields` and `target` of `Model/Inductives/Storage.lean`).
-/

namespace ConLeche.Model.IndSig
open Sem

universe w

section

/-- The body after a successful strip. -/
theorem stripBody {e b : Expr} {bs : List Expr} {n : Nat}
    (h : e.stripPis n = some (bs, b)) : piBody n e = b := by
  induction n generalizing e bs with
  | zero => exact (Prod.mk.inj (Option.some.inj h)).2
  | succ n ih =>
    obtain ⟨_, _, rfl, _⟩ := stripPis_succ (Option.isSome_iff_exists.mpr ⟨_, h⟩)
    simp only [Expr.stripPis, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨_, _⟩, he, _, rfl⟩ := h
    exact ih he

theorem applyParams (a : Expr) (k n : Nat) :
    (structPsAt k (n + 1)).map (·.instantiate1 a (k + n)) = a :: structPsAt k n := by
  apply List.ext_getElem
  · simp [structPsAt]
  intro i hi _
  cases i with
  | zero => simp [structPsAt, Expr.instantiate1]
  | succ i =>
    simp only [structPsAt, List.length_map, List.length_range] at hi
    have lt : k + (n + 1) - 1 - (i + 1) < k + n := by omega
    simp only [structPsAt, List.getElem_cons_succ, List.getElem_map, List.getElem_range,
      Expr.instantiate1, ite_eq_right (Nat.ne_of_lt lt), ite_eq_right (Nat.not_lt_of_ge (Nat.le_of_lt lt))]
    congr 1
    omega

/-- Instantiating the leading binders with free variables keeps the head application of the
body, the variables in place of the bound parameters. -/
theorem instBody {c : Name} {us : List Level} {n : Nat} {e r : Expr} {ds args : List Expr}
    (op : instPisWith ds e = some r) (strip : (e.stripPis (ds.length + n)).isSome = true)
    {pre : List Expr} (vars : ∀ x ∈ pre ++ ds, ∃ i t, x = .fvar i t)
    (head : piBody (ds.length + n) e = Expr.mkAppN (.const c us)
      (pre ++ structPsAt n ds.length ++ args)) :
    (r.stripPis n).isSome = true ∧ ∃ ys, piBody n r = Expr.mkAppN (.const c us) (pre ++ ds ++ ys) := by
  induction ds generalizing pre args e with
  | nil =>
    simp only [instPisWith, Option.some.injEq] at op
    subst e
    simp only [List.length_nil, Nat.zero_add, structPsAt, List.range_zero, List.map_nil,
      List.append_nil] at head strip ⊢
    exact ⟨strip, args, head⟩
  | cons a ds ih =>
    rw [List.length_cons, Nat.succ_add] at strip head
    obtain ⟨A, B, rfl, hb⟩ := stripPis_succ strip
    have hp : pre.map (·.instantiate1 a (ds.length + n)) = pre := by
      refine Eq.trans (List.map_congr_left (g := id) fun x hx => ?_) (List.map_id _)
      obtain ⟨_, _, rfl⟩ := vars _ (List.mem_append_left _ hx)
      rfl
    have hh : piBody (ds.length + n) B = Expr.mkAppN (.const c us)
        (pre ++ structPsAt n (ds.length + 1) ++ args) := head
    rw [← show pre ++ [a] ++ ds = pre ++ a :: ds by simp] at vars
    rw [← show pre ++ [a] ++ ds = pre ++ a :: ds by simp]
    apply ih (e := B.instantiate1 a) (args := args.map (·.instantiate1 a (ds.length + n)))
      op (Expr.stripPis_instantiate1_isSome _ _ hb) vars
    rw [Sem.piBody_instantiate1 _ _ _ hb, Nat.zero_add, hh, Expr.mkAppN_instantiate1,
      List.map_append, List.map_append, hp]
    have h := applyParams a n ds.length
    rw [Nat.add_comm n ds.length] at h
    rw [h, List.append_assoc pre [a]]
    rfl

/-- A constant applied to the parameter placeholders is a placeholder application
(`phApp?`). -/
theorem hit (c : Name) (us : List Level) (n : Nat) :
    (Expr.mkAppN (.const c us) (nestPhs n)).phApp? 0 n = some (c, us) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [nestPhs, List.range_succ, List.map_append, List.map_singleton, Expr.mkAppN_append_one]
    change (Expr.app (Expr.mkAppN (.const c us) (nestPhs n)) (.fvar n (.sort .zero))).phApp? _ _ = _
    rw [Expr.phApp?, ite_eq_left (Nat.zero_add _).symm]
    exact ih

theorem replaceBody {n : Nat} {r : Expr} (strip : (r.stripPis n).isSome = true)
    (f : Name → List Level → Option Expr) (k : Nat) :
    ((r.replaceApps f 0 k).stripPis n).isSome = true ∧
      piBody n (r.replaceApps f 0 k) = (piBody n r).replaceApps f 0 k := by
  induction n generalizing r with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    obtain ⟨A, B, rfl, h⟩ := stripPis_succ strip
    simp only [Expr.replaceApps, Expr.stripPis, Option.isSome_map, piBody]
    exact ih h

variable {env env₂ : Env} {block : List ConstantInfo} {raw : BlockShape}
  (I : IndSig env block raw env₂)

/-- `nestCanonSub` replaces member `i` by its hole `nP + i`. -/
theorem holeAt (i : Fin I.p.members.length) :
    nestCanonSub I.p.memberNames (I.p.lps.map .param) I.p.nP I.p.members[i.val].cvT.name
      (I.p.lps.map .param) = some (.fvar (I.p.nP + i.val) (.sort .zero)) := by
  have h : i.val < I.p.memberNames.length := by rw [BlockShape.memberNames, List.length_map]; exact i.isLt
  have idx : I.p.memberNames.findIdx? (· == I.p.members[i.val].cvT.name) = some i.val := by
    refine List.findIdx?_eq_some_iff_getElem.mpr ⟨h, ?_, fun j hj he => ?_⟩
    · simp [BlockShape.memberNames]
    have lt := Nat.lt_trans hj h
    have pos := I.nodup.idxOf_getElem j lt
    rw [beq_iff_eq.mp he, I.memberPosition i] at pos
    exact (Nat.ne_of_lt hj) pos.symm
  simp [nestCanonSub, idx]

/-- **The abstracted type ends in the member's hole**: after its fields it is member `i`'s hole
`nP + i` applied to arguments. -/
theorem crest (i : Fin I.p.members.length) (j : Fin I.p.members[i.val].ctors.length) :
    let A := (I.ctor i j).abstracted
    let n := (I.entry i j).2
    (A.stripPis n).isSome = true ∧
      ∃ args, piBody n A = Expr.mkAppN (.fvar (I.p.nP + i.val) (.sort .zero)) args := by
  have h := (I.ctor i j).canon
  unfold nestCanonCrest at h
  have ⟨r, op, eq⟩ := Option.map_eq_some_iff.mp h
  have len : (nestPhs I.p.nP).length = I.p.nP := by simp [nestPhs]
  have ⟨_, args, sh, _⟩ := (I.ctor i j).run.2.1
  have vars : ∀ x ∈ [] ++ nestPhs I.p.nP, ∃ i t, x = Expr.fvar i t := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact ⟨_, _, rfl⟩
  have ⟨hr, ys, hy⟩ := instBody (n := I.p.members[i.val].ctors[j.val].2) (args := args)
    (c := I.p.members[i.val].cvT.name) (us := I.p.lps.map .param)
    op (by rw [len, sh]; rfl) vars (by rw [len]; exact stripBody sh)
  have ⟨ha, body⟩ := replaceBody hr (nestCanonSub I.p.memberNames (I.p.lps.map .param) I.p.nP) I.p.nP
  rw [hy, List.nil_append, Expr.replaceApps_mkAppN_hit (I.holeAt i) (hit _ _ _)] at body
  dsimp only
  rw [I.entry_eq i j, ← eq]
  exact ⟨ha, _, body⟩

end

section

open SetModel SetTheory Tower

variable {V : Type w} [SetTheory V] {env env₂ : Env} {block : List ConstantInfo}
  {raw : BlockShape} (I : IndSig env block raw env₂)
  {M N : Name → List Nat → V} {ψ : Name → Nat} {σ : Nat → V}

/-- A literal-support constant of the formers' environment (named in `declinedAtDefinition`,
without a former's result sort) is `env`'s. -/
theorem earlier {n : Name} {ci : ConstantInfo} (hf : I.E.find? n = some ci)
    (key : declinedAtDefinition.contains n = true) (shape : formerResSort ci.toConstantVal.type = none) :
    env.find? n = some ci := by
  rcases I.atFormers hf with old | ⟨i, rfl⟩
  · exact old
  have eq : I.p.members[i.val].declared.name = n := Env.find?_name hf
  rw [← eq] at key
  rcases (I.memberAt i).how with ⟨showing, _⟩ | ⟨_, hd, _⟩
  · change formerResSort I.p.members[i.val].declared.type = none at shape
    simp [formerDefHeaded, shape] at showing
  rw [hd] at key
  exact nomatch key

variable (m : EnvModel V env) (a : EnvModel V I.E) (ag : AgreeOn env m.M N)
include a ag

/-- A `Nat` literal has the same value in `m.M` and in a model agreeing with it on `env`. -/
theorem natValue (h : natLitStored I.E = true) (n : Nat) :
    natLitVal m.M n = natLitVal N n := by
  have back : ∀ x, (I.E.find? x).isSome = true →
      (∀ ci, I.E.find? x = some ci → ∃ cv p f t, ci = .ctorInfo cv p f t) → m.M x = N x := by
    intro x hx ctor
    have ⟨ci, hf⟩ := Option.isSome_iff_exists.mp hx
    rcases I.atFormers hf with old | ⟨i, rfl⟩
    · exact ag x (by rw [old]; rfl)
    have ⟨_, _, _, _, eq⟩ := ctor _ hf
    exact nomatch eq
  have kinds := a.laws.basis_pinned.natKinds
  simp only [natLitStored, Bool.and_eq_true] at h
  induction n with
  | zero => exact congrFun (back _ h.1.2 kinds.2.1) []
  | succ n ih => rw [natLitVal, natLitVal, ih, back _ h.2 kinds.2.2]

/-- A byte-array literal has the same value in `m.M` and in a model agreeing with it on
`env`. -/
theorem byteValue (h : byteLitStored I.E = true) (b : ByteArray) :
    byteLitVal m.M b = byteLitVal N b := by
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, bm, gbm, _, _, am, gam, _, _, uo, guo,
    _, _, nil, gn, cons, gc⟩ := byteLitSupported_inv
      (byteLitSupported_of_stored a.wf a.laws.basis_pinned.natKinds h)
  have mk := (byteArrayMkTyOk_inv gbm).2
  have ⟨_, _, ma⟩ := arrayMkTyOk_inv gam
  have ⟨_, _, tn⟩ := listNilTyOk_inv gn
  have ⟨_, _, tc⟩ := listConsTyOk_inv gc
  have hf := I.earlier bm (by simp [declinedAtDefinition]) (by rw [mk]; rfl)
  have res := (m.wf.consts _ (Env.find?_mem hf)).2.2.1
  rw [mk] at res
  simp only [Expr.constsResolve, Bool.and_eq_true] at res
  have old : ∀ {n ci}, I.E.find? n = some ci → declinedAtDefinition.contains n = true →
      formerResSort ci.toConstantVal.type = none → m.M n = N n :=
    fun hf hd hs => ag _ (by rw [I.earlier hf hd hs]; rfl)
  have hn : natLitStored I.E = true := by
    simp only [byteLitStored, Bool.and_eq_true] at h
    exact h.1.1.1.1.1.1.1.1.1
  simp only [byteLitVal, I.natValue m a ag hn, ag _ (show (env.find? byteArrayMkName).isSome =
    true by rw [hf]; rfl), ag _ res.1.2,
    old am (by simp [declinedAtDefinition]) (by rw [ma]; rfl),
    old uo (by simp [declinedAtDefinition]) (by rw [(uint8OfNatTyOk_inv guo).2]; rfl),
    old nil (by simp [declinedAtDefinition]) (by rw [tn]; rfl),
    old cons (by simp [declinedAtDefinition]) (by rw [tc]; rfl)]

/-- **An expression that mentions no member reads alike** in `m.M` and in every model agreeing
with it on `env`. -/
theorem independent {e : Expr} (ρ : BVarIdx → V)
    (cr : e.constsResolve I.E = true) (closed : e.nestOcc I.p.memberNames 0 0 = false) :
    eval m.M ψ σ ρ e = eval N ψ σ ρ e := by
  induction e generalizing ρ with
  | bvar | sort | fvar => rfl
  | const n us =>
    have ⟨ci, hf⟩ := Option.isSome_iff_exists.mp (show (I.E.find? n).isSome = true from cr)
    rcases I.atFormers hf with old | ⟨i, rfl⟩
    · rw [eval_const, eval_const, ag _ (by rw [old]; rfl)]
    have eq : I.p.members[i.val].declared.name = n := Env.find?_name hf
    have mem : n ∈ I.p.memberNames := by
      rw [← eq, ← (I.memberAt i).name]
      exact List.mem_map_of_mem (List.getElem_mem i.isLt)
    simp [Expr.nestOcc, mem] at closed
  | lit l =>
    cases l with
    | natVal n =>
      exact I.natValue m a ag (by simpa [natLitStored, Expr.constsResolve] using cr) n
    | byteArrayVal b => exact I.byteValue m a ag cr b
    | strVal s =>
      have ⟨_, _, _, _, _, hf, guard⟩ := strLitSupported_inv
        (strLitSupported_of_stored a.wf a.laws.basis_pinned.natKinds cr)
      have old := I.earlier hf (by simp [declinedAtDefinition])
        (by rw [(stringOfByteArrayTyOk_inv guard).2]; rfl)
      rw [eval_strLit, eval_strLit, strLitVal, strLitVal,
        ag _ (by rw [old]; rfl), I.byteValue m a ag (strLitStored_iff.mp cr).1]
  | app _ _ f x =>
    simp only [Expr.constsResolve, Bool.and_eq_true, Expr.nestOcc, Bool.or_eq_false_iff] at cr closed
    rw [eval_app, eval_app, f _ cr.1 closed.1, x _ cr.2 closed.2]
  | lam _ _ d b | forallE _ _ d b =>
    simp only [Expr.constsResolve, Bool.and_eq_true, Expr.nestOcc, Bool.or_eq_false_iff] at cr closed
    simp only [eval_lam, eval_forallE, d ρ cr.1 closed.1]
    congr 1
    exact funext fun _ => b _ cr.2 closed.2
  | letE _ _ _ _ v b =>
    simp only [Expr.constsResolve, Bool.and_eq_true, Expr.nestOcc, Bool.or_eq_false_iff] at cr closed
    rw [eval_letE, eval_letE, v _ cr.1.2 closed.1.2, b _ cr.2 closed.2]
  | proj _ _ _ sub =>
    rw [eval_proj, eval_proj, sub _ (Bool.and_eq_true_iff.mp cr).2 closed]

end

section

open SetModel SetTheory Tower

variable {V : Type w} [SetTheory V] {env env₂ : Env} {block : List ConstantInfo}
  {raw : BlockShape} (I : IndSig env block raw env₂) {N : Name → List Nat → V}

/-- Abstracting over the members keeps the level parameters defined. -/
theorem abstractLevels {ps ns : List Name} {us : List Level} {n : Nat} {e A : Expr}
    (he : e.allLevelParamsDefined ps = true) (h : nestCanonCrest ns us n e = some A) :
    A.allLevelParamsDefined ps = true := by
  obtain ⟨r, op, rfl⟩ := Option.map_eq_some_iff.mp h
  clear h
  have vars : ∀ x ∈ nestPhs n, ∃ i, x = Expr.fvar i (.sort .zero) := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact ⟨i, rfl⟩
  have hr : r.allLevelParamsDefined ps = true := by
    generalize nestPhs n = xs at op vars
    induction xs generalizing e with
    | nil => exact (Option.some.inj op : e = r) ▸ he
    | cons x xs ih =>
      obtain ⟨i, rfl⟩ := vars x List.mem_cons_self
      cases e <;> simp only [instPisWith, reduceCtorEq] at op
      exact ih (Expr.allLevelParamsDefined_instantiate1 (ty := .sort .zero) (d := i) rfl 0
        (Bool.and_eq_true_iff.mp he).2) op (fun _ hx => vars _ (List.mem_cons_of_mem _ hx))
  clear op
  have hole : ∀ {x y : Expr}, x.appHole? (nestCanonSub ns us n) 0 n = some y →
      y.allLevelParamsDefined ps = true := by
    intro x y hy
    have ⟨_, _, hf⟩ := Expr.appHole?_some hy
    obtain ⟨_, _, _, _, rfl⟩ := nestCanonSub_some hf
    rfl
  induction r with
  | app _ _ f a =>
    rw [Expr.replaceApps_app]
    split
    · exact hole (by assumption)
    exact Bool.and_eq_true_iff.mpr ⟨f (Bool.and_eq_true_iff.mp hr).1, a (Bool.and_eq_true_iff.mp hr).2⟩
  | const =>
    rw [Expr.replaceApps_const]
    split
    · exact hole (by assumption)
    exact hr
  | _ => simp_all [Expr.replaceApps, Expr.allLevelParamsDefined]

/-- The arguments of an application that mentions no member mention none. -/
theorem argsFree {e : Expr} (h : e.nestOcc I.p.memberNames 0 0 = false) :
    ∀ x ∈ e.getAppArgs, x.nestOcc I.p.memberNames 0 0 = false := by
  induction e with
  | app f a ih _ =>
    simp only [Expr.nestOcc, Bool.or_eq_false_iff] at h
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ih h.1 x hx
    obtain rfl := List.mem_singleton.mp hx
    exact h.2
  | _ => simp [Expr.getAppArgs]

/-- `independent` for a telescope and its body's arguments, at the block's level assignment. -/
theorem readAt (m : EnvModel V env) (a : EnvModel V I.E) (ag : AgreeOn env m.M N)
    (ψ : Name → Nat) (σ ρ : Nat → V) {e : Expr} {n : Nat}
    (strip : (e.stripPis n).isSome = true) (cr : e.constsResolve I.E = true)
    (lvls : e.allLevelParamsDefined I.p.lps = true) (closed : e.nestOcc I.p.memberNames 0 0 = false) :
    evalTele m.M (I.assign (I.p.lps.map ψ)) σ n ρ e = evalTele N ψ σ n ρ e ∧
    ∀ τ, (piBody n e).getAppArgs.map (eval m.M (I.assign (I.p.lps.map ψ)) σ τ) =
      (piBody n e).getAppArgs.map (eval N ψ σ τ) := by
  have change : ∀ x : Expr, x.constsResolve I.E = true → x.allLevelParamsDefined I.p.lps = true →
      x.nestOcc I.p.memberNames 0 0 = false → ∀ τ,
      eval m.M (I.assign (I.p.lps.map ψ)) σ τ x = eval N ψ σ τ x := by
    intro x res l free τ
    exact (eval_congr_φ (assign_map_self ψ I.p.lps) τ l).trans (I.independent m a ag τ res free)
  induction n generalizing e ρ with
  | zero =>
    refine ⟨rfl, fun τ => List.map_congr_left fun x hx => ?_⟩
    exact change x (constsResolve_getAppArgs _ cr x hx) (allLevelParamsDefined_getAppArgs lvls x hx)
      (I.argsFree closed x hx) τ
  | succ n ih =>
    obtain ⟨A, B, rfl, hs⟩ := stripPis_succ strip
    have ⟨ra, rb⟩ := Bool.and_eq_true_iff.mp cr
    have ⟨la, lb⟩ := Bool.and_eq_true_iff.mp lvls
    have ⟨ca, cb⟩ := Bool.or_eq_false_iff.mp closed
    refine ⟨?_, (ih ρ hs rb lb cb).2⟩
    rw [evalTele, evalTele, change A ra la ca ρ]
    exact congrArg (TeleS.cons _) (funext fun x => (ih (push x ρ) hs rb lb cb).1)

/-- **The abstracted type on values**: at the frame `crestVal ps hs` of the parameters and the
holes, its telescope is the datum's field telescope and its result arguments are the datum's
result indices. -/
theorem readBody (m : EnvModel V env) (a : EnvModel V I.E) (ag : AgreeOn env m.M N)
    (i : Fin I.p.members.length) (j : Fin I.p.members[i.val].ctors.length)
    (ψ : Name → Nat) (ps hs : List V) :
    let A := (I.ctor i j).abstracted
    evalTele N ψ (crestVal ps hs) (I.entry i j).2 ρ₀ A =
      (I.datum m.M).fields ψ i j ps hs ∧
    ∀ fs, (I.datum m.M).resIdx ψ i j ps hs fs =
      (piBody (I.entry i j).2 A).getAppArgs.map (eval N ψ (crestVal ps hs) (pushList fs ρ₀)) := by
  let C := I.ctor i j
  have ⟨_, lvls, cr, _⟩ := checkConstantVal_typeWF C.run.1.2
  rw [C.levels] at lvls
  have ⟨eq, args⟩ := I.readAt m a ag ψ (crestVal ps hs) ρ₀ (I.crest i j).1
    (nestCanonCrest_constsResolve cr C.canon) (abstractLevels lvls C.canon) C.closed
  have h : I.body i j = C.abstracted := I.body_eq i.isLt j.isLt
  change evalTele N ψ _ _ _ C.abstracted = I.fields m.M (I.p.lps.map ψ) ps hs i j ∧
    ∀ fs, I.target m.M (I.p.lps.map ψ) ps hs i j fs = _
  unfold fields target
  rw [h]
  exact ⟨eq.symm, fun fs => args (pushList fs ρ₀)⟩

/-- The abstracted type's body, read at the frame, is hole value `c` applied to the result
arguments. -/
theorem crestApp {c n : Nat} {A : Expr} {args : List Expr}
    (body : piBody n A = Expr.mkAppN (.fvar (I.p.nP + c) (.sort .zero)) args)
    (ψ : Name → Nat) (ps hs fs : List V) (len : ps.length = I.p.nP) :
    eval N ψ (crestVal ps hs) (pushList fs ρ₀) (piBody n A) =
      appList (hs.getD c empty)
        ((piBody n A).getAppArgs.map (eval N ψ (crestVal ps hs) (pushList fs ρ₀))) := by
  have eq : crestVal ps hs (I.p.nP + c) = hs.getD c empty := by
    unfold crestVal
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), len,
      Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD]
  rw [body, eval_mkAppN_appList, eval_fvar, eq, Expr.getAppArgs_mkAppN]
  rfl

end

end ConLeche.Model.IndSig
