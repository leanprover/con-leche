module

public import ConLeche.Verify.Rules.Defs
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.InferIOLemmas

public section

/-!
# The inference bridges (task #305)

The full-grade body `inferBody` and the io-grade body `inferBodyIO`
(over the record's io view) over a record whose slots are bridged.
Eleven shapes each:

| clause | full inversion | io inversion | rule |
|---|---|---|---|
| `.sort` | `inferBody_sort_inv` | `inferBodyIO_leaf_eq` | `Infer.sort` |
| `.bvar` | throws | throws | — |
| `.fvar` | `inferBody_fvar_inv` | `inferBodyIO_leaf_eq` | `Infer.fvar` |
| `.const` | `inferBody_const_inv` | `inferBodyIO_leaf_eq` | `Infer.const` |
| `.lit` | `inferBody_natLit_inv` / `_strLit_inv` | `inferBodyIO_leaf_eq` | `Infer.natLit` / `strLit` |
| `.forallE` | `inferBody_forall_inv` | `inferBodyIO_forall_inv` | `Infer.forallE` (+ `ensureSort_inv`) |
| `.lam` | `inferBody_lam_inv` | `inferBodyIO_lam_inv` | `Infer.lam` |
| `.app` | `inferBody_app_inv` | `inferBodyIO_app_inv` | `Infer.app` |
| `.proj` | `inferBody_proj_inv` | `inferBodyIO_proj_inv` | `Infer.proj` |
| `.letE` | `inferBody_letE_inv` | `inferBodyIO_letE_inv` | — |

The io body recurses over the io view, whose `infer` slot is the
record's `inferIO` and whose `whnf` is the record's.
-/

namespace ConLeche.Rules

variable {μ : CoreConfig} {eager : Bool} {env : Env} {r : CoreFns}

/-! ## The leaf clauses' inversions

`Verify/InferLemmas.lean` inverts the four recursive clauses; the six
leaves (`.sort`, `.fvar`, `.const`'s arity, the two literals, the
`.bvar` throw) have no inversion there; they are stated here (the
rules tier may not import `Model/*`, whose `Tiers.lean` has the two
literal ones), over any record, with knot-level corollaries.  Each is
one `simp only [inferBody, …]` deep. -/

variable {cfg : CoreConfig}

/-- The `.sort` clause: the successor sort, no run. -/
theorem inferBody_sort_inv {d : Nat} {u : Level} {t : Expr}
    (h : inferBody cfg r env d (.sort u) = .ok t) :
    t = .sort (.succ u) := by
  simp only [inferBody, pure, Except.pure, Except.ok.injEq] at h
  exact h.symm

/-- The `.fvar` clause: the scope guard and the stored annotation. -/
theorem inferBody_fvar_inv {d idx : Nat} {ty t : Expr}
    (h : inferBody cfg r env d (.fvar idx ty) = .ok t) :
    idx < d ∧ t = ty := by
  simp only [inferBody, pure, Except.pure] at h
  by_cases hlt : idx < d
  · rw [ite_eq_left hlt] at h
    simp only [Except.ok.injEq] at h
    exact ⟨hlt, h.symm⟩
  · rw [ite_eq_right hlt] at h
    simp [throw, throwThe, MonadExceptOf.throw] at h

/-- `inferBody_fvar_inv` at the knot. -/
theorem inferTypeCore_fvar_inv {d idx : Nat} {ty t : Expr}
    (h : inferTypeCore cfg eager env d (.fvar idx ty) = .ok t) : idx < d ∧ t = ty :=
  inferBody_fvar_inv (by rwa [inferTypeCore_unfold] at h)

/-- The `.bvar` clause throws. -/
theorem inferBody_bvar_inv {d i : Nat} {t : Expr}
    (h : inferBody cfg r env d (.bvar i) = .ok t) : False := by
  simp [inferBody, throw, throwThe, MonadExceptOf.throw] at h

/-- The `.const` clause, whole: the stored constant, the level arity
and the instantiated type
(`inferTypeCore_const_inv` drops the arity — it is consumed inside its
own `split`). -/
theorem inferBody_const_inv {d : Nat} {n : Name} {us : List Level}
    {t : Expr} (h : inferBody cfg r env d (.const n us) = .ok t) :
    ∃ ci, env.find? n = some ci ∧
      us.length = ci.toConstantVal.levelParams.length ∧
      t = ci.toConstantVal.type.instantiateLevelParams
        ci.toConstantVal.levelParams us := by
  simp only [inferBody, pure, Except.pure, Bind.bind, Except.bind] at h
  revert h
  cases hf : env.find? n with
  | none => intro h; simp [throw, throwThe, MonadExceptOf.throw] at h
  | some ci =>
    intro h
    dsimp only at h
    by_cases hlen : us.length = ci.toConstantVal.levelParams.length
    · rw [ite_eq_left hlen] at h
      simp only [Except.ok.injEq] at h
      exact ⟨ci, rfl, hlen, h.symm⟩
    · rw [ite_eq_right hlen] at h
      simp [throw, throwThe, MonadExceptOf.throw] at h

/-- `inferBody_const_inv` at the knot. -/
theorem inferTypeCore_const_inv_full {d : Nat} {n : Name} {us : List Level} {t : Expr}
    (h : inferTypeCore cfg eager env d (.const n us) = .ok t) :
    ∃ ci, env.find? n = some ci ∧
      us.length = ci.toConstantVal.levelParams.length ∧
      t = ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams us :=
  inferBody_const_inv (by rwa [inferTypeCore_unfold] at h)

/-- The `Nat`-literal clause: the support guard and `Nat`. -/
theorem inferBody_natLit_inv {d k : Nat} {t : Expr}
    (h : inferBody cfg r env d (.lit (.natVal k)) = .ok t) :
    natLitStored env = true ∧ t = .const natName [] := by
  simp only [inferBody, pure, Except.pure] at h
  by_cases hg : natLitStored env = true
  · rw [ite_eq_left hg] at h
    by_cases hs : natSizeBytes k > cfg.maxNatSize
    · rw [ite_eq_left hs] at h
      simp [throw, throwThe, MonadExceptOf.throw] at h
    · rw [ite_eq_right hs] at h
      simp only [Except.ok.injEq] at h
      exact ⟨hg, h.symm⟩
  · rw [ite_eq_right hg] at h
    simp [throw, throwThe, MonadExceptOf.throw] at h

/-- The string-literal clause: the support guard and `String`. -/
theorem inferBody_strLit_inv {d : Nat} {s : String} {t : Expr}
    (h : inferBody cfg r env d (.lit (.strVal s)) = .ok t) :
    (strLitStored env = true ∧ strTableOk env = true) ∧ t = .const stringName [] := by
  simp only [inferBody, pure, Except.pure] at h
  by_cases hg : (strLitStored env && strTableOk env) = true
  · rw [ite_eq_left hg] at h
    simp only [Except.ok.injEq] at h
    exact ⟨Bool.and_eq_true _ _ |>.mp hg, h.symm⟩
  · rw [ite_eq_right hg] at h
    simp [throw, throwThe, MonadExceptOf.throw] at h

/-- The byte-array-literal clause: the support guard and `ByteArray`. -/
theorem inferBody_byteLit_inv {d : Nat} {b : ByteArray} {t : Expr}
    (h : inferBody cfg r env d (.lit (.byteArrayVal b)) = .ok t) :
    (byteLitStored env = true ∧ byteTableOk env = true) ∧ t = .const byteArrayName [] := by
  simp only [inferBody, pure, Except.pure] at h
  by_cases hg : (byteLitStored env && byteTableOk env) = true
  · rw [ite_eq_left hg] at h
    simp only [Except.ok.injEq] at h
    exact ⟨Bool.and_eq_true _ _ |>.mp hg, h.symm⟩
  · rw [ite_eq_right hg] at h
    simp [throw, throwThe, MonadExceptOf.throw] at h

/-- The io body's `.bvar` clause throws too. -/
theorem inferBodyIO_bvar_inv {d i : Nat} {t : Expr}
    (h : inferBodyIO cfg r env d (.bvar i) = .ok t) : False := by
  simp [inferBodyIO, throw, throwThe, MonadExceptOf.throw] at h

/-- **The leaf clauses are grade- and record-independent**: neither
body recurses at `.sort`, `.fvar`, `.const` or a literal, so the io
body's run there is the full body's, over any two records. -/
theorem inferBodyIO_leaf_eq {r' : CoreFns} {d : Nat} {e : Expr}
    (he : (∃ u, e = .sort u) ∨ (∃ i ty, e = .fvar i ty) ∨ (∃ n us, e = .const n us) ∨
      (∃ l, e = .lit l)) :
    inferBodyIO cfg r' env d e = inferBody cfg r env d e := by
  rcases he with ⟨u, rfl⟩ | ⟨i, ty, rfl⟩ | ⟨n, us, rfl⟩ | ⟨l, rfl⟩
  · rfl
  · rfl
  · rfl
  · cases l <;> rfl

/-- **The full-grade body is bridged.**  The application rule compares
an `eagerReduce _ _` argument in the eager slot (task #353), so the
eager slot's bridge is a premise too. -/
theorem inferBody_bridge (hw : WhnfBridge env r.whnf) (hd : DefEqBridge env r.defeq)
    (hdE : DefEqBridge env r.defeqE) (hi : InferBridge env r.infer)
    (hio : InferIOBridge env r.inferIO) :
    InferBridge env (inferBody cfg r env) := by
  intro d e t h
  match e, h with
  | .bvar _, h => exact (inferBody_bvar_inv h).elim
  | .letE _ _ _, h =>
    obtain ⟨tty, u, tv, hty, hes, hv, hde, hb⟩ := inferBody_letE_inv h
    exact .letE (fun _ => hi hty) (fun _ => hw (ensureSort_inv hes)) (fun _ => hi hv)
      (fun _ => hd hde) (hi hb)
  | .sort u, h =>
    obtain rfl := inferBody_sort_inv h
    exact .sort
  | .fvar idx ty, h =>
    obtain ⟨hlt, rfl⟩ := inferBody_fvar_inv h
    exact .fvar hlt
  | .const n us, h =>
    obtain ⟨ci, hf, hlen, rfl⟩ := inferBody_const_inv h
    exact .const hf hlen
  | .lit (.natVal k), h =>
    obtain ⟨hg, rfl⟩ := inferBody_natLit_inv h
    exact .natLit hg
  | .lit (.strVal s), h =>
    obtain ⟨hg, rfl⟩ := inferBody_strLit_inv h
    exact .strLit hg.1 hg.2
  | .lit (.byteArrayVal b), h =>
    obtain ⟨hg, rfl⟩ := inferBody_byteLit_inv h
    exact .byteLit hg.1 hg.2
  | .forallE ty body, h =>
    obtain ⟨tty, u, bt, v, hty, hwt, hbt, hes, rfl⟩ := inferBody_forall_inv h
    exact .forallE (hi hty) (hw hwt) (hi hbt) (hw (ensureSort_inv hes))
  | .app f a, h =>
    obtain ⟨tf, ty', body', htf, hwf, rfl, ta, hta, hde⟩ := inferBody_app_inv h
    -- an `eagerReduce _ _` argument was compared in the eager slot
    -- (task #353): the same rule, from that slot's bridge
    have hD : DefEq env d ta ty' := by
      unfold defeqArg at hde
      split at hde
      · exact hdE hde
      · exact hd hde
    exact .app (hi htf) (hw hwf) (fun _ => hi hta) (fun _ => hD)
  | .proj sn i pe, h =>
    obtain ⟨tpe, te, T, us, entry, hpe, hwpe, hfn, hentry, hlen, hlvl, hprop,
      rfl, rfl⟩ := inferBody_proj_inv h
    exact .proj (hi hpe) (hw hwpe) hfn hentry hlen hlvl
      (checkProjGuard_bridge (fun _ _ _ h => hio h) (fun _ _ _ h => hw h) hprop)
  | .lam ty body, h =>
    obtain ⟨tty, u, bt, hty, hwt, hbt, rfl⟩ := inferBody_lam_inv h
    exact .lam (fun _ => hi hty) (fun _ => hw hwt) (hi hbt)

/-- **The io-grade body (over the io view) is bridged.** -/
theorem inferBodyIO_bridge (hw : WhnfBridge env r.whnf)
    (hio : InferIOBridge env r.inferIO) :
    InferIOBridge env (inferBodyIO cfg r.ioView env) := by
  intro d e t h
  match e, h with
  | .bvar _, h => exact (inferBodyIO_bvar_inv h).elim
  | .letE _ _ _, h =>
    exact .letE (s := .bvar 0) (u := .zero) (tv := .bvar 0)
      (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h) (fun h => nomatch h)
      (hio (inferBodyIO_letE_inv h))
  | .sort u, h =>
    rw [inferBodyIO_leaf_eq (r := r) (.inl ⟨_, rfl⟩)] at h
    obtain rfl := inferBody_sort_inv h
    exact .sort
  | .fvar idx ty, h =>
    rw [inferBodyIO_leaf_eq (r := r) (.inr (.inl ⟨_, _, rfl⟩))] at h
    obtain ⟨hlt, rfl⟩ := inferBody_fvar_inv h
    exact .fvar hlt
  | .const n us, h =>
    rw [inferBodyIO_leaf_eq (r := r) (.inr (.inr (.inl ⟨_, _, rfl⟩)))] at h
    obtain ⟨ci, hf, hlen, rfl⟩ := inferBody_const_inv h
    exact .const hf hlen
  | .lit (.natVal k), h =>
    rw [inferBodyIO_leaf_eq (r := r) (.inr (.inr (.inr ⟨_, rfl⟩)))] at h
    obtain ⟨hg, rfl⟩ := inferBody_natLit_inv h
    exact .natLit hg
  | .lit (.strVal s), h =>
    rw [inferBodyIO_leaf_eq (r := r) (.inr (.inr (.inr ⟨_, rfl⟩)))] at h
    obtain ⟨hg, rfl⟩ := inferBody_strLit_inv h
    exact .strLit hg.1 hg.2
  | .lit (.byteArrayVal b), h =>
    rw [inferBodyIO_leaf_eq (r := r) (.inr (.inr (.inr ⟨_, rfl⟩)))] at h
    obtain ⟨hg, rfl⟩ := inferBody_byteLit_inv h
    exact .byteLit hg.1 hg.2
  | .forallE ty body, h =>
    obtain ⟨tty, u, bt, v, hty, hwt, hbt, hes, rfl⟩ := inferBodyIO_forall_inv h
    exact .forallE (hio hty) (hw hwt) (hio hbt) (hw (ensureSort_inv (r := r.ioView) hes))
  | .proj sn i pe, h =>
    obtain ⟨tpe, te, T, us, entry, hpe, hwpe, hfn, hentry, hlen, hlvl, hprop,
      rfl, rfl⟩ := inferBodyIO_proj_inv h
    exact .proj (hio hpe) (hw hwpe) hfn hentry hlen hlvl
      (checkProjGuard_bridge (fun _ _ _ h => hio h) (fun _ _ _ h => hw h) hprop)
  | .app f a, h =>
    obtain ⟨tf, ty', body', htf, hwf, rfl⟩ := inferBodyIO_app_inv h
    exact .app (ta := a) (hio htf) (hw hwf) (fun hg => nomatch hg)
      (fun hg => nomatch hg)
  | .lam ty body, h =>
    obtain ⟨bt, hbt, rfl⟩ := inferBodyIO_lam_inv h
    exact .lam (s := ty) (u := .zero) (fun hg => nomatch hg) (fun hg => nomatch hg)
      (hio hbt)

end ConLeche.Rules
