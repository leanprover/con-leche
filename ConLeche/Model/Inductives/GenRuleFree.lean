module

public import ConLeche.Model.Inductives.GenRuleSyn
import ConLeche.Verify.Abstract
import ConLeche.Verify.Inductives.NestScope
import ConLeche.Verify.Inductives.ClassGenMinorSyn

public section

/-!
# The stored rule's `ih` pieces name no recursor (lane GENREC-C)

The rule's `ih` pieces — its telescopes' domains, the calls' index and
major arguments — are, up to their free variables, the generator's
pieces of the walked field types (`ClassCtor.tyN`) and the declared field
types (`ClassCtor.tyD`) — and so are the minor premises' inductive
hypotheses in the stored recursor TYPE, which is checked at the
constructors' environment (`classConstOk`: its constants resolve there).
So the rule's pieces name only constants of the constructors'
environment (`CBNF`, constants bound with the free variables forgotten).

`eraseFVars` forgets every free variable (index and annotation); it is a
homomorphism for every operation the generator opens telescopes with,
so two openings of the same term at different variables agree after
it.
-/

namespace ConLeche.Model
open ConLeche.Verify
open ConLeche (Env Expr Name Level ConstantVal ClassGen ClassCtor)

/-! ## Forgetting the free variables -/

/-- The one variable every free variable is sent to. -/
@[expose] def F0 : Expr := .fvar 0 (.sort .zero)

/-- Every free variable forgotten. -/
@[expose] def eraseFVars (e : Expr) : Expr := e.replaceFVars fun _ => some F0

@[simp] theorem eraseFVars_fvar (i : Nat) (T : Expr) : eraseFVars (.fvar i T) = F0 := rfl

theorem eraseFVars_app (f a : Expr) :
    eraseFVars (.app f a) = .app (eraseFVars f) (eraseFVars a) := rfl

theorem eraseFVars_instantiate1 (v : Expr) :
    ∀ (e : Expr) (k : Nat),
      eraseFVars (e.instantiate1 v k) = (eraseFVars e).instantiate1 (eraseFVars v) k := by
  intro e
  induction e with
  | bvar i =>
    intro k
    simp only [Expr.instantiate1, eraseFVars, Expr.replaceFVars]
    split
    · rfl
    · split <;> rfl
  | fvar i T _ => intro k; rfl
  | sort u => intro k; rfl
  | const n us => intro k; rfl
  | lit l => intro k; rfl
  | app f a ihf iha =>
    intro k
    simp only [Expr.instantiate1, eraseFVars, Expr.replaceFVars] at ihf iha ⊢
    rw [ihf, iha]
  | lam t b iht ihb =>
    intro k
    simp only [Expr.instantiate1, eraseFVars, Expr.replaceFVars] at iht ihb ⊢
    rw [iht, ihb]
  | forallE t b iht ihb =>
    intro k
    simp only [Expr.instantiate1, eraseFVars, Expr.replaceFVars] at iht ihb ⊢
    rw [iht, ihb]
  | letE t v' b iht ihv ihb =>
    intro k
    simp only [Expr.instantiate1, eraseFVars, Expr.replaceFVars] at iht ihv ihb ⊢
    rw [iht, ihv, ihb]
  | proj s i e ih =>
    intro k
    simp only [Expr.instantiate1, eraseFVars, Expr.replaceFVars] at ih ⊢
    rw [ih]

theorem eraseFVars_getAppArgs : ∀ (e : Expr),
    (eraseFVars e).getAppArgs = e.getAppArgs.map eraseFVars := by
  intro e
  induction e with
  | app f a ihf _ =>
    rw [eraseFVars_app]
    simp only [Expr.getAppArgs, List.map_append, ihf, List.map_cons, List.map_nil]
  | _ => rfl

/-! ## `CBNF` -/

/-! ## Openings at different variables agree after erasure -/

theorem eraseFVars_forallE (t b : Expr) :
    eraseFVars (.forallE t b) = .forallE (eraseFVars t) (eraseFVars b) := rfl

/-- **Two openings of erasure-equal telescopes** agree after erasure:
their bodies and their variables' domains. -/
theorem openPis_erase :
    ∀ (n : Nat) {e e' : Expr} {d d' : Nat} {fvs fvs' : List Expr} {b b' : Expr},
      eraseFVars e = eraseFVars e' →
      ConLeche.openPisAtFvars n e d = some (fvs, b) →
      ConLeche.openPisAtFvars n e' d' = some (fvs', b') →
      eraseFVars b = eraseFVars b' ∧
        fvs.map (fun x => eraseFVars x.fvarTypeD) = fvs'.map (fun x => eraseFVars x.fvarTypeD)
  | 0, e, e', d, d', fvs, fvs', b, b', he, h, h' => by
    simp only [ConLeche.openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h h'
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨rfl, rfl⟩ := h'
    exact ⟨he, rfl⟩
  | n + 1, .forallE t bd, .forallE t' bd', d, d', fvs, fvs', b, b', he, h, h' => by
    rw [eraseFVars_forallE, eraseFVars_forallE] at he
    injection he with ht hb
    simp only [ConLeche.openPisAtFvars] at h h'
    cases hi : ConLeche.openPisAtFvars n (bd.instantiate1 (.fvar d t)) (d + 1) with
    | none => rw [hi] at h; exact nomatch h
    | some o =>
      cases hi' : ConLeche.openPisAtFvars n (bd'.instantiate1 (.fvar d' t')) (d' + 1) with
      | none => rw [hi'] at h'; exact nomatch h'
      | some o' =>
        rw [hi] at h; rw [hi'] at h'
        simp only [Option.some.injEq, Prod.mk.injEq] at h h'
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨rfl, rfl⟩ := h'
        have hins : eraseFVars (bd.instantiate1 (.fvar d t))
            = eraseFVars (bd'.instantiate1 (.fvar d' t')) := by
          rw [eraseFVars_instantiate1, eraseFVars_instantiate1, hb]; rfl
        obtain ⟨h1, h2⟩ := openPis_erase n hins (b := o.2) (b' := o'.2) (fvs := o.1) (fvs' := o'.1)
          (by rw [hi]) (by rw [hi'])
        refine ⟨h1, ?_⟩
        rw [List.map_cons, List.map_cons, h2]
        show eraseFVars t :: _ = eraseFVars t' :: _
        rw [ht]
  | _ + 1, .forallE _ _, .bvar _, _, _, _, _, _, _, he, _, h'
  | _ + 1, .forallE _ _, .fvar _ _, _, _, _, _, _, _, he, _, h'
  | _ + 1, .forallE _ _, .sort _, _, _, _, _, _, _, he, _, h'
  | _ + 1, .forallE _ _, .const _ _, _, _, _, _, _, _, he, _, h'
  | _ + 1, .forallE _ _, .app _ _, _, _, _, _, _, _, he, _, h'
  | _ + 1, .forallE _ _, .lam _ _, _, _, _, _, _, _, he, _, h'
  | _ + 1, .forallE _ _, .letE _ _ _, _, _, _, _, _, _, he, _, h'
  | _ + 1, .forallE _ _, .lit _, _, _, _, _, _, _, he, _, h'
  | _ + 1, .forallE _ _, .proj _ _ _, _, _, _, _, _, _, he, _, h' => by
    simp [ConLeche.openPisAtFvars] at h'
  | _ + 1, .bvar _, _, _, _, _, _, _, _, _, h, _ | _ + 1, .fvar _ _, _, _, _, _, _, _, _, _, h, _
  | _ + 1, .sort _, _, _, _, _, _, _, _, _, h, _ | _ + 1, .const _ _, _, _, _, _, _, _, _, _, h, _
  | _ + 1, .app _ _, _, _, _, _, _, _, _, _, h, _ | _ + 1, .lam _ _, _, _, _, _, _, _, _, _, h, _
  | _ + 1, .letE _ _ _, _, _, _, _, _, _, _, _, h, _ | _ + 1, .lit _, _, _, _, _, _, _, _, _, h, _
  | _ + 1, .proj _ _ _, _, _, _, _, _, _, _, _, h, _ => by simp [ConLeche.openPisAtFvars] at h

/-- **`targetPiDomsWith` at two variable lists** agrees after erasure. -/
theorem targetPiDomsWith_erase :
    ∀ (xs xs' : List Expr) {t t' : Expr} {ws ws' : List Expr},
      (∀ x ∈ xs, ∃ i T, x = .fvar i T) → (∀ x ∈ xs', ∃ i T, x = .fvar i T) →
      xs.length = xs'.length → eraseFVars t = eraseFVars t' →
      ConLeche.targetPiDomsWith xs t = some ws → ConLeche.targetPiDomsWith xs' t' = some ws' →
      ws.map eraseFVars = ws'.map eraseFVars
  | [], [], t, t', ws, ws', _, _, _, _, h, h' => by
    simp only [ConLeche.targetPiDomsWith, Option.some.injEq] at h h'
    subst h h'; rfl
  | x :: xs, x' :: xs', .forallE d b, .forallE d' b', ws, ws', hx, hx', hl, he, h, h' => by
    rw [eraseFVars_forallE, eraseFVars_forallE] at he
    injection he with hd hb
    simp only [ConLeche.targetPiDomsWith] at h h'
    cases hi : ConLeche.targetPiDomsWith xs (b.instantiate1 x) with
    | none => rw [hi] at h; exact nomatch h
    | some w =>
      cases hi' : ConLeche.targetPiDomsWith xs' (b'.instantiate1 x') with
      | none => rw [hi'] at h'; exact nomatch h'
      | some w' =>
        rw [hi] at h; rw [hi'] at h'
        simp only [Functor.map, Option.map_some, Option.some.injEq] at h h'
        subst h h'
        obtain ⟨i, T, rfl⟩ := hx x List.mem_cons_self
        obtain ⟨i', T', rfl⟩ := hx' _ List.mem_cons_self
        have hins : eraseFVars (b.instantiate1 (.fvar i T)) = eraseFVars (b'.instantiate1 (.fvar i' T')) := by
          rw [eraseFVars_instantiate1, eraseFVars_instantiate1, hb]; rfl
        have := targetPiDomsWith_erase xs xs' (fun y hy => hx y (List.mem_cons_of_mem _ hy))
          (fun y hy => hx' y (List.mem_cons_of_mem _ hy)) (by simpa using hl) hins hi hi'
        simp only [List.map_cons, this, hd]
  | [], _ :: _, _, _, _, _, _, _, hl, _, _, _ => nomatch hl
  | _ :: _, [], _, _, _, _, _, _, hl, _, _, _ => nomatch hl
  | _ :: _, _ :: _, .forallE _ _, .bvar _, _, _, _, _, _, _, _, h'
  | _ :: _, _ :: _, .forallE _ _, .fvar _ _, _, _, _, _, _, _, _, h'
  | _ :: _, _ :: _, .forallE _ _, .sort _, _, _, _, _, _, _, _, h'
  | _ :: _, _ :: _, .forallE _ _, .const _ _, _, _, _, _, _, _, _, h'
  | _ :: _, _ :: _, .forallE _ _, .app _ _, _, _, _, _, _, _, _, h'
  | _ :: _, _ :: _, .forallE _ _, .lam _ _, _, _, _, _, _, _, _, h'
  | _ :: _, _ :: _, .forallE _ _, .letE _ _ _, _, _, _, _, _, _, _, h'
  | _ :: _, _ :: _, .forallE _ _, .lit _, _, _, _, _, _, _, _, h'
  | _ :: _, _ :: _, .forallE _ _, .proj _ _ _, _, _, _, _, _, _, _, h' => by
    simp [ConLeche.targetPiDomsWith] at h'
  | _ :: _, _ :: _, .bvar _, _, _, _, _, _, _, _, h, _
  | _ :: _, _ :: _, .fvar _ _, _, _, _, _, _, _, _, h, _
  | _ :: _, _ :: _, .sort _, _, _, _, _, _, _, _, h, _
  | _ :: _, _ :: _, .const _ _, _, _, _, _, _, _, _, h, _
  | _ :: _, _ :: _, .app _ _, _, _, _, _, _, _, _, h, _
  | _ :: _, _ :: _, .lam _ _, _, _, _, _, _, _, _, h, _
  | _ :: _, _ :: _, .letE _ _ _, _, _, _, _, _, _, _, h, _
  | _ :: _, _ :: _, .lit _, _, _, _, _, _, _, _, h, _
  | _ :: _, _ :: _, .proj _ _ _, _, _, _, _, _, _, _, h, _ => by
    simp [ConLeche.targetPiDomsWith] at h

/-! ## The minor premise, spelled out -/

theorem filterMap_eq_recs (x : ClassCtor) {f : Nat → Option (Nat × Nat × Nat)}
    (hf : ∀ i, f i = match x.kinds.getD i .ordinary with
      | .recursive t tele => some (i, t, tele)
      | .ordinary => none) :
    (List.range x.nF).filterMap f = x.recs := by
  unfold ClassCtor.recs
  congr 1
  funext i
  rw [hf]
  cases x.kinds.getD i .ordinary <;> rfl

/-- **A generated minor premise, spelled out** (`ClassGen.minorTy`): the
telescope of the declared fields and, per recursive field, the `ih`
binder `Π a⃗, motive_t e⃗ (f a⃗)` from the walked field type. -/
theorem minorTy_spec' {g : ClassGen} {c : Nat} {x : ClassCtor} {d : Nat} {T : Expr}
    (h : g.minorTy c x d = some T) :
    ∃ (fvs : List Expr) (res : Expr) (ws : List Expr) (ihs : List Expr)
      (concl : Expr),
      ConLeche.openPisAtFvars x.nF x.tyD d = some (fvs, res) ∧
      ConLeche.targetPiDomsWith fvs x.tyN = some ws ∧
      T = ConLeche.closeTelescope (fvs.map g.binder ++ ihs) d concl ∧
      ihs.length = x.recs.length ∧
      ∀ (l : Nat) (q : Nat × Nat × Nat), x.recs[l]? = some q →
        ∃ xs idx, g.ihParts q.2.1 q.2.2 (ws.getD q.1 default) (d + x.nF + l) = some (xs, idx) ∧
          ihs[l]? = some (ConLeche.closeTelescope (xs.map g.binder) (d + x.nF + l)
            (Expr.mkAppN (g.motVar q.2.1) (idx ++ [Expr.mkAppN (fvs.getD q.1 default) xs]))) := by
  unfold ClassGen.minorTy at h
  obtain ⟨⟨fvs, res⟩, hop, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ws, hws, h⟩ := Option.bind_eq_some_iff.mp h
  simp only at h
  obtain ⟨ihs, hihs, h⟩ := Option.bind_eq_some_iff.mp h
  rw [filterMap_eq_recs x ?hf] at hihs
  case hf => intro i; cases x.kinds.getD i .ordinary <;> rfl
  simp only [Option.pure_def, Option.some.injEq] at h
  refine ⟨fvs, res, ws, ihs, _, hop, hws, h.symm, ?_, fun l q hq => ?_⟩
  · rw [ConLeche.option_mapM_length hihs, List.length_range]
  · have hl : l < x.recs.length := (List.getElem?_eq_some_iff.mp hq).1
    obtain ⟨y, hy, hly⟩ := ConLeche.option_mapM_getElem? hihs l l
      (List.getElem?_range hl)
    have hqd : x.recs.getD l default = q := by rw [List.getD_eq_getElem?_getD, hq]; rfl
    simp only [hqd] at hy
    obtain ⟨⟨xs, idx⟩, hparts, hy⟩ := Option.bind_eq_some_iff.mp hy
    simp only [Option.pure_def, Option.some.injEq] at hy
    exact ⟨xs, idx, hparts, by rw [hly, hy]⟩

/-! ## `CBNF` and the environment crossing -/

theorem ihParts_erase {g : ClassGen} {t tele : Nat} {w w' : Expr} {d d' : Nat}
    {xs idx xs' idx' : List Expr} (hw : eraseFVars w = eraseFVars w')
    (h : g.ihParts t tele w d = some (xs, idx)) (h' : g.ihParts t tele w' d' = some (xs', idx')) :
    xs.map (fun x => eraseFVars x.fvarTypeD) = xs'.map (fun x => eraseFVars x.fvarTypeD) ∧
      idx.map eraseFVars = idx'.map eraseFVars := by
  unfold ClassGen.ihParts at h h'
  obtain ⟨⟨ys, leaf⟩, hop, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨ys', leaf'⟩, hop', h'⟩ := Option.bind_eq_some_iff.mp h'
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h h'
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨rfl, rfl⟩ := h'
  obtain ⟨hl, hx⟩ := openPis_erase tele hw hop hop'
  refine ⟨hx, ?_⟩
  rw [List.map_drop, List.map_drop, ← eraseFVars_getAppArgs, ← eraseFVars_getAppArgs, hl]

end ConLeche.Model
