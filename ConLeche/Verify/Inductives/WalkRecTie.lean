module

public import ConLeche.Verify.Inductives.GenWalkFacts
public import ConLeche.Kernel.Inductives.GenRec
public import ConLeche.Verify.Inductives.GenWalkSyn
import ConLeche.Verify.ExceptBind

public section

/-!
# A recursive field's kind, tied to its walk (task #646)

The generator's kind of a recursive field is `.recursive t' tele` (`classFieldsOf`: `tele` the
number of leading `∀`s of the read-back domain) and its node agreement (`classFieldsAgree`) makes
the read-back domain's leaf headed by class `t'`'s inductive (`classLeafAt`).  The walk's output
`nd` of a recursive field has the recursive shape (`posD_recShape`) and a nested field's output
ends in a container that is not a member (`posD_nested_head`); the read-back keeps the number of
`∀`s and turns the leaf's hole into its member.  So at a class whose inductive is a member, the
field is the walk's recursive one, landing at that member, with `tele` its `∀`s
(`walkRec_tie`).

* `Expr.piResult_abstract1`, `Expr.piResult_replaceFVars`, `Expr.piArity_replaceFVars`,
  `Expr.getAppFn_abstract1`, `Expr.getAppFn_replaceFVars` — the leaf after the `∀`s, through
  closing and reading back;
* `WalkRecShape.piResult_head` — the recursive shape's leaf is headed by its hole;
* `posD_nested_head` — a nested field's output's leaf is headed by a non-member constant;
* `classFieldsOf_tele`, `classFieldsAgree_rec` — the generator's two checks at a recursive field.
-/

namespace ConLeche

namespace Expr

theorem piResult_of_piArity_zero : ∀ {e : Expr}, e.piArity = 0 → e.piResult = e
  | .forallE _ _, h => by simp [piArity] at h
  | .bvar _, _ | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .app _ _, _ | .lam _ _, _
  | .letE _ _ _, _ | .lit _, _ | .proj _ _ _, _ => rfl

theorem piResult_getAppFn_const {e : Expr} {n : Name} {us : List Level}
    (h : e.getAppFn = .const n us) : e.piResult.getAppFn = .const n us := by
  cases e <;> simp_all [piResult, getAppFn]

theorem piArity_of_getAppFn_ne : ∀ {e : Expr}, (∀ t b, e.getAppFn ≠ .forallE t b) → e.piArity = 0
  | .forallE t b, h => absurd rfl (h t b)
  | .bvar _, _ | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .app _ _, _ | .lam _ _, _
  | .letE _ _ _, _ | .lit _, _ | .proj _ _ _, _ => rfl

theorem piResult_abstract1 {d : Nat} : ∀ (e : Expr) (k : Nat),
    (e.abstract1 d k).piResult = e.piResult.abstract1 d (k + e.piArity)
  | .forallE _ b, k => by
    simp only [abstract1, piResult, piArity, piResult_abstract1 b (k + 1)]
    rw [show k + 1 + b.piArity = k + (b.piArity + 1) by omega]
  | .fvar i _, k => by by_cases h : i = d <;> simp [abstract1, piResult, piArity, h]
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .app _ _, _ | .lam _ _, _ | .letE _ _ _, _
  | .lit _, _ | .proj _ _ _, _ => rfl

theorem getAppFn_abstract1 {d : Nat} : ∀ (e : Expr) (k : Nat),
    (e.abstract1 d k).getAppFn = e.getAppFn.abstract1 d k
  | .app f _, k => by simp only [abstract1, getAppFn, getAppFn_abstract1 f k]
  | .fvar i _, k => by simp only [abstract1, getAppFn]; split <;> rfl
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lam _ _, _ | .forallE _ _, _
  | .letE _ _ _, _ | .lit _, _ | .proj _ _ _, _ => rfl

variable {f : Nat → Option Expr}

theorem piArity_replaceFVars (hf : ∀ i y, f i = some y → y.piArity = 0) :
    ∀ e : Expr, (e.replaceFVars f).piArity = e.piArity
  | .forallE _ b => by simp only [replaceFVars, piArity, piArity_replaceFVars hf b]
  | .fvar i _ => by
    simp only [replaceFVars]
    cases h : f i with
    | none => rfl
    | some y => exact hf i y h
  | .bvar _ | .sort _ | .const _ _ | .app _ _ | .lam _ _ | .letE _ _ _ | .lit _ | .proj _ _ _ =>
    rfl

theorem piResult_replaceFVars (hf : ∀ i y, f i = some y → y.piArity = 0) :
    ∀ e : Expr, (e.replaceFVars f).piResult = e.piResult.replaceFVars f
  | .forallE _ b => by simp only [replaceFVars, piResult, piResult_replaceFVars hf b]
  | .fvar i _ => by
    simp only [replaceFVars, piResult]
    cases h : f i with
    | none => rfl
    | some y => exact piResult_of_piArity_zero (hf i y h)
  | .bvar _ | .sort _ | .const _ _ | .app _ _ | .lam _ _ | .letE _ _ _ | .lit _ | .proj _ _ _ =>
    rfl

theorem getAppFn_replaceFVars :
    ∀ e : Expr, (e.replaceFVars f).getAppFn = (e.getAppFn.replaceFVars f).getAppFn
  | .app g _ => by simp only [replaceFVars, getAppFn, getAppFn_replaceFVars g]
  | .fvar _ _ | .bvar _ | .sort _ | .const _ _ | .lam _ _ | .forallE _ _ | .letE _ _ _ | .lit _
  | .proj _ _ _ => by simp only [replaceFVars, getAppFn]

theorem piBinders_length : ∀ e : Expr, e.piBinders.1.length = e.piArity
  | .forallE _ b => by simp only [piBinders, List.length_cons, piArity, piBinders_length b]
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .app _ _ | .lam _ _ | .letE _ _ _ | .lit _
  | .proj _ _ _ => rfl

theorem stripPis_piArity : ∀ e : Expr, ∃ bs, e.stripPis e.piArity = some (bs, e.piResult)
  | .forallE t b => by
    obtain ⟨bs, h⟩ := stripPis_piArity b
    exact ⟨t :: bs, by simp only [piArity, stripPis, h, Option.map_some, piResult]⟩
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .app _ _ | .lam _ _ | .letE _ _ _ | .lit _
  | .proj _ _ _ => ⟨[], rfl⟩

end Expr

/-- **The recursive shape's leaf is headed by its hole.** -/
theorem WalkRecShape.piResult_head {ctx : NestCtx} {hi dep t : Nat} {nf : Expr}
    (h : WalkRecShape ctx hi dep t nf) (hdep : ctx.nP + t < dep) :
    ∃ ty, nf.piResult.getAppFn = .fvar (ctx.nP + t) ty := by
  induction h with
  | @leaf dep t w ty hfn =>
    refine ⟨ty, ?_⟩
    rw [Expr.piResult_of_piArity_zero (Expr.piArity_of_getAppFn_ne fun _ _ h => by
      rw [hfn] at h; exact nomatch h)]
    exact hfn
  | @pi dep t a nb _ _ _ ih =>
    obtain ⟨ty, hty⟩ := ih (by omega)
    refine ⟨ty, ?_⟩
    simp only [Expr.piResult, Expr.piResult_abstract1, Expr.getAppFn_abstract1, hty,
      Expr.abstract1]
    rw [ite_eq_right_of_eq_false _ _ (by simp; omega)]

/-- The recursive shape's hole is a member hole. -/
theorem WalkRecShape.hole_lt {ctx : NestCtx} {hi dep t : Nat} {nf : Expr}
    (h : WalkRecShape ctx hi dep t nf) : ctx.nP + t < ctx.hiAt 0 := by
  induction h with
  | leaf _ hhi => exact hhi
  | pi _ _ _ ih => exact ih

private theorem posD_nested_aux {ops : CheckerOps CheckM} {env : Env} {ctx : NestCtx}
    {J : PosJ} {ts : List PosTree} (h : PosD ops env ctx J ts) :
    ∀ {prog : List NestHole} {dep kb : Nat} {e : Expr} {b : Bool} {nf : Expr},
      J = .field prog dep kb e (.nested b) nf →
      ∃ n us, nf.piResult.getAppFn = .const n us ∧ ctx.names.contains n = false := by
  induction h with
  | const => intro _ _ _ _ _ _ hJ; injection hJ with _ _ _ _ h5; exact nomatch h5
  | pi hw hocc ha hb ih =>
    intro prog dep kb e b nf hJ
    injection hJ with h1 h2 h3 h4 h5 h6
    subst h1 h2 h3 h4 h5 h6
    obtain ⟨n, us, hn, hc⟩ := ih rfl
    refine ⟨n, us, ?_, hc⟩
    simp only [Expr.piResult, Expr.piResult_abstract1, Expr.getAppFn_abstract1, hn,
      Expr.abstract1]
  | hole =>
    intro _ _ _ _ _ _ hJ; injection hJ with _ _ _ _ h5
    split at h5 <;> exact nomatch h5
  | frameHole => intro _ _ _ _ _ _ hJ; injection hJ with _ _ _ _ h5; exact nomatch h5
  | contNew hw hocc hfn hnm =>
    intro _ _ _ _ _ _ hJ; injection hJ with _ _ _ _ _ h6; subst h6
    exact ⟨_, _, Expr.piResult_getAppFn_const hfn, hnm⟩
  | contHit hw hocc hfn hnm =>
    intro _ _ _ _ _ _ hJ; injection hJ with _ _ _ _ _ h6; subst h6
    exact ⟨_, _, Expr.piResult_getAppFn_const hfn, hnm⟩
  | frame => intro _ _ _ _ _ _ hJ; exact nomatch hJ
  | ctorsNil => intro _ _ _ _ _ _ hJ; exact nomatch hJ
  | ctorsCons => intro _ _ _ _ _ _ hJ; exact nomatch hJ
  | teleNil => intro _ _ _ _ _ _ hJ; exact nomatch hJ
  | teleCons => intro _ _ _ _ _ _ hJ; exact nomatch hJ
  | seed => intro _ _ _ _ _ _ hJ; exact nomatch hJ

/-- **A nested field's output ends in a container that is not a member.** -/
theorem posD_nested_head {ops : CheckerOps CheckM} {env : Env} {ctx : NestCtx}
    {prog : List NestHole} {dep kb : Nat} {e : Expr} {b : Bool} {nf : Expr} {ts : List PosTree}
    (h : PosD ops env ctx (.field prog dep kb e (.nested b) nf) ts) :
    ∃ n us, nf.piResult.getAppFn = .const n us ∧ ctx.names.contains n = false :=
  posD_nested_aux h rfl

/-- **The generator's recursive kind** (`classFieldsOf`): its telescope is the opened domain's
leading `∀`s. -/
theorem classFieldsOf_tele {p : BlockShape} {ctor : Name} {ihs : List (Nat × Nat)} :
    ∀ (i : Nat) (fvs : List Expr) (ks : List ClassField),
      classFieldsOf (m := CheckM) p ctor ihs i fvs = .ok ks →
      ∀ (l : Nat) (x : Expr) (t tele : Nat), fvs[l]? = some x →
        ks[l]? = some (ClassField.recursive t tele) → tele = x.fvarTypeD.piArity
  | i, [], ks, h, l, x, t, tele, hx, _ => nomatch hx
  | i, f :: fs, ks, h, l, x, t, tele, hx, hk => by
    unfold classFieldsOf at h
    dsimp only at h
    have step : ∀ k', (classFieldsOf (m := CheckM) p ctor ihs (i + 1) fs >>=
        fun ks' => pure (k' :: ks')) = Except.ok ks →
        (∀ t tele, k' = .recursive t tele → tele = f.fvarTypeD.piArity) →
        tele = x.fvarTypeD.piArity := by
      intro k' hk' hrec
      obtain ⟨ks', hks', hk'⟩ := exceptBind_ok hk'
      simp only [pure, Except.pure, Except.ok.injEq] at hk'
      subst hk'
      cases l with
      | zero =>
        obtain rfl : f = x := by simpa using hx
        exact hrec t tele (by simpa using hk)
      | succ l =>
        exact classFieldsOf_tele (i + 1) fs ks' hks' l x t tele (by simpa using hx)
          (by simpa using hk)
    split at h
    · obtain ⟨k', hk', h⟩ := exceptBind_ok h
      simp only [pure, Except.pure, Except.ok.injEq] at hk'
      subst hk'
      exact step _ h (fun _ _ h => nomatch h)
    · obtain ⟨k', hk', h⟩ := exceptBind_ok h
      simp only [pure, Except.pure, Except.ok.injEq] at hk'
      subst hk'
      refine step _ h (fun _ _ h => ?_)
      injection h with _ h; rw [← h, Expr.piBinders_length]
    · obtain ⟨k', hk', -⟩ := exceptBind_ok h
      simp [throw, throwThe, MonadExceptOf.throw] at hk'

/-- **The generator's node agreement at a recursive field** (`classFieldsAgree`): the opened
domain's leaf after its telescope is headed by its class's inductive. -/
theorem classFieldsAgree_rec {mode : CheckMode} {env : Env} {p : BlockShape}
    {formerTys : List Expr} {Ms : List TargetMajor} {fvs : List Expr} {ctor : Name}
    {E : List NestCtorNf} :
    ∀ (i : Nat) (ks : List ClassField),
      classFieldsAgree (pureOps mode) env p formerTys Ms fvs ctor E i ks = .ok () →
      ∀ l t tele, ks[l]? = some (.recursive t tele) →
        ∃ teleB leaf, (fvs.getD (i + l) default).fvarTypeD.stripPis tele = some (teleB, leaf) ∧
          classLeafAt (Ms.getD t default) leaf = true
  | i, [], _, l, t, tele, hk => nomatch hk
  | i, .ordinary :: ks, h, l, t, tele, hk => by
    cases l with
    | zero => simp at hk
    | succ l =>
      unfold classFieldsAgree at h
      have := classFieldsAgree_rec (i + 1) ks h l t tele (by simpa using hk)
      rwa [show i + 1 + l = i + (l + 1) by omega] at this
  | i, .recursive t₀ tele₀ :: ks, h, l, t, tele, hk => by
    unfold classFieldsAgree at h
    obtain ⟨⟨teleB, leaf⟩, hu, h⟩ := exceptBind_ok h
    have hst : (fvs.getD i default).fvarTypeD.stripPis tele₀ = some (teleB, leaf) := by
      cases hs : (fvs.getD i default).fvarTypeD.stripPis tele₀ with
      | none => simp only [hs, unwrapOr] at hu; cases hu
      | some pr => simp only [hs, unwrapOr, pure, Except.pure, Except.ok.injEq] at hu; rw [hu]
    dsimp only at h
    split at h
    case isFalse => obtain ⟨_, hth, -⟩ := exceptBind_ok h; cases hth
    rename_i hlf
    obtain ⟨u', -, h⟩ := exceptBind_ok h
    cases l with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, ClassField.recursive.injEq] at hk
      obtain ⟨rfl, rfl⟩ := hk
      exact ⟨teleB, leaf, by simpa using hst, hlf⟩
    | succ l =>
      have := classFieldsAgree_rec (i + 1) ks h l t tele (by simpa using hk)
      rwa [show i + 1 + l = i + (l + 1) by omega] at this

end ConLeche
