module

public import ConLeche.Semantics.EvalTele
public import ConLeche.Verify.SubstFvars
import ConLeche.Verify.Subst

@[expose] public section

/-!
# The `eval` kit: sorts, spines, literals, parallel substitution (task NOTERM, L0 rest)

The facts on `Expr` that the `Term` tier keeps in `Semantics/{Kit, Skeleton, Hoist, Sat,
SubstAV, LitStep, DefEqStep}`, restated over `eval`/`WellDenoted`
(`Semantics/Eval.lean`, `Semantics/EvalWD.lean`):

* **the per-former typing rows** (`Skeleton`): a sort lies in its successor, a `∀` of a domain
  in `Sort u` and a codomain in `Sort v` lies in `Sort (imax u v)`, a λ lies in its `∀`, an
  application lies in the codomain at the argument (`sound_sort`, `sound_forallE`,
  `sound_lam`, `sound_app`); the two Σ-projections at a pair of universes
  (`sfst_mem_sigma`, `ssnd_mem_sigma`);
* **the hoists** (`Hoist`, `RedSoundKit.hoist_spineV`): a graded `∀` grades its domain and its
  codomain under every value (`WD_forallE_hoist`), a graded spine grades its head and its
  arguments, and its application clauses hold on values (`WD_mkAppN_iff`);
* **the numerals** (`LitStep`): from the zero's and the successor's membership, every numeral
  is graded and a member (`natLit_facts`);
* **the congruences** (`DefEqStep`): an application, λ and ∀ read their parts only through
  their values (`eval_app_congr`, `eval_lam_congr`, `eval_forallE_congr`);
* **parallel substitution of free variables** (`SubstAV`'s `interp_substAV`, the readings'
  `denote_substFvars`/`denote_substFvarAt`): `Expr.substFvars` and `Expr.substFvarAt` are
  changes of the free-variable valuation (`eval_substFvars`, `eval_substFvarAt`, and their
  `WD_` twins);
* **instantiation along a spine** (`denote_instPisAt_peel`, `TeleFitPA`): `instantiateList`
  at closed values is a bound-variable update (`eval_instantiateList`), and `instPisAt`'s
  residual is the telescope body at the values (`eval_instPisAt`), with the peeled domains the
  value telescope's (`fitsS_evalTele_iff_instPisAt`).

`Sat`, `CtxOk` and the shifted valuations have no counterpart: a free variable is read by its
level (`FvarsOk`).
-/

namespace ConLeche.Sem

open SetTheory ConLeche.SetModel
open ConLeche.SetTheory.Tower (TeleS FitsS)
open ConLeche (Expr Name Level LevelParam BVarIdx push field natLitVal Env ρ₀)

universe w

variable {V : Type w} [SetTheory V] {M : Name → List Nat → V} {φ : LevelParam → Nat}
  {σ : Nat → V}


/-! ## The hoists -/

/-- **A graded `∀`** grades its domain, and its codomain under every value of it. -/
theorem WD_forallE_hoist {ρ : BVarIdx → V} {A B : Expr} (h : WellDenoted M φ σ ρ (.forallE A B)) :
    WellDenotedTy M φ σ ρ A ∧ ∀ x, x ∈ˢ eval M φ σ ρ A → WellDenotedTy M φ σ (push x ρ) B := by
  rw [WD_forallE] at h
  exact ⟨⟨h.1, h.2.1⟩, fun x hx => ⟨h.2.2.1 x hx, h.2.2.2 x hx⟩⟩

/-- **A spine is graded exactly when its head and arguments are and its application clauses
hold on values** (the hoist `hoist_spineV`, and its converse `WD_mkAppN_of_spineOk`). -/
theorem WD_mkAppN_iff {ρ : BVarIdx → V} : ∀ (as : List Expr) (f : Expr),
    WellDenoted M φ σ ρ (Expr.mkAppN f as) ↔
      WellDenoted M φ σ ρ f ∧ (∀ x ∈ as, WellDenoted M φ σ ρ x) ∧
        SpineOk (eval M φ σ ρ f) (as.map (eval M φ σ ρ))
  | [], f => by simp [Expr.mkAppN, SpineOk]
  | a :: as, f => by
    rw [show Expr.mkAppN f (a :: as) = Expr.mkAppN (.app f a) as from rfl,
      WD_mkAppN_iff as (.app f a), WD_app]
    simp only [List.mem_cons, forall_eq_or_imp, List.map_cons, SpineOk, eval_app]
    constructor
    · rintro ⟨⟨hf, ha, hap⟩, has, hs⟩; exact ⟨hf, ⟨ha, has⟩, hap, hs⟩
    · rintro ⟨hf, ⟨ha, has⟩, hap, hs⟩; exact ⟨⟨hf, ha, hap⟩, has, hs⟩

/-! ## The numerals -/

/-- **The numeral facts**: from the zero's membership in a type `N` and the successor's in the
graph-regime function space `N → N`, every numeral is graded and a member of `N`. -/
theorem natLit_facts {N : V}
    (hz : M ConLeche.natZeroName [] ∈ˢ N)
    (hs : M ConLeche.natSuccName [] ∈ˢ piR 1 N fun _ => N) (hN : IsTy N) :
    ∀ n : Nat, NatLitOk M n ∧ natLitVal M n ∈ˢ N
  | 0 => ⟨trivial, hz⟩
  | n + 1 =>
    let ⟨hok, hm⟩ := natLit_facts hz hs hN n
    ⟨⟨hok, appliesTo_of_mem_piR hs hN hm⟩, app_mem_piR_pos Nat.one_ne_zero hs hm⟩

/-! ## The congruences -/

theorem eval_forallE_congr {ρ : BVarIdx → V} {A A' B B' : Expr}
    (hA : eval M φ σ ρ A = eval M φ σ ρ A')
    (hB : ∀ x, x ∈ˢ eval M φ σ ρ A → eval M φ σ (push x ρ) B = eval M φ σ (push x ρ) B') :
    eval M φ σ ρ (.forallE A B) = eval M φ σ ρ (.forallE A' B') := by
  simp only [eval_forallE, ← hA]
  exact piV_congr hB

theorem eval_lam_congr {ρ : BVarIdx → V} {A A' b b' : Expr}
    (hA : eval M φ σ ρ A = eval M φ σ ρ A')
    (hb : ∀ x, x ∈ˢ eval M φ σ ρ A → eval M φ σ (push x ρ) b = eval M φ σ (push x ρ) b') :
    eval M φ σ ρ (.lam A b) = eval M φ σ ρ (.lam A' b') := by
  simp only [eval_lam, ← hA]
  exact lamV_congr hb

/-! ## Parallel substitution of free variables -/

section SubstFvars
variable (M φ) in
/-- The valuation `Expr.substFvars b D s` reads at: below `b` the substituted terms' values,
above it the moved variables'. -/
noncomputable def substFvarsVal (b D : Nat) (s : Nat → Expr) (σ : Nat → V) : Nat → V :=
  fun l => if l < b then eval M φ σ ρ₀ (s l) else σ (l - b + D)

/-- **Parallel substitution of free variables is a change of valuation** (the substituted
terms closed). -/
theorem eval_substFvars {b D : Nat} {s : Nat → Expr}
    (hs : ∀ i, i < b → (s i).looseBVarsBounded 0 = true) :
    ∀ (e : Expr) (ρ : BVarIdx → V),
      eval M φ σ ρ (Expr.substFvars b D s e) = eval M φ (substFvarsVal M φ b D s σ) ρ e := by
  intro e
  induction e with
  | bvar | sort | const => intro _; rfl
  | lit l => intro _; cases l <;> rfl
  | fvar i ty =>
    intro ρ
    by_cases hi : i < b
    · rw [Expr.substFvars_fvar_lt hi, eval_fvar, substFvarsVal]
      simp only [hi, ↓reduceIte]
      exact eval_closed (hs i hi) ρ ρ₀
    · rw [Expr.substFvars_fvar_ge (Nat.le_of_not_lt hi), eval_fvar, eval_fvar, substFvarsVal]
      simp [hi]
  | app f a ihf iha => intro ρ; simp only [Expr.substFvars, eval_app, ihf, iha]
  | lam ty bd iht ihb =>
    intro ρ; simp only [Expr.substFvars, eval_lam, iht]; congr 1; funext x; exact ihb _
  | forallE ty bd iht ihb =>
    intro ρ; simp only [Expr.substFvars, eval_forallE, iht]; congr 1; funext x; exact ihb _
  | letE ty v bd _ ihv ihb => intro ρ; simp only [Expr.substFvars, eval_letE, ihv]; exact ihb _
  | proj sn i e ih => intro ρ; simp only [Expr.substFvars, eval_proj, ih]

end SubstFvars

/-! ## Instantiation along a spine -/

/-- The bound-variable update `instantiateList · xs d` matches: below `d` unchanged, then the
values (the first innermost), then the rest moved down past them. -/
def instEList (d : Nat) (xs : List V) (ρ : Nat → V) : Nat → V :=
  fun i => if i < d then ρ i else if h : i - d < xs.length then xs[i - d] else ρ (i - xs.length)

omit [SetTheory V] in
theorem instEList_nil (d : Nat) (ρ : Nat → V) : instEList d [] ρ = ρ := by
  funext i; simp only [instEList, List.length_nil, Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero]
  split <;> rfl

omit [SetTheory V] in
theorem instEList_cons (d : Nat) (x : V) (xs : List V) (ρ : Nat → V) :
    instEList (d + 1) xs (instE d x ρ) = instEList d (x :: xs) ρ := by
  funext i
  unfold instEList
  rcases Nat.lt_trichotomy i d with h | rfl | h
  · have h' : i < d + 1 := by omega
    simp only [h, h', ↓reduceIte, instE]
  · simp [instE]
  · have h1 : ¬ i < d := by omega
    have h3 : ¬ i < d + 1 := by omega
    simp only [h3, h1, ↓reduceIte]
    by_cases h4 : i - (d + 1) < xs.length
    · have h5 : i - d < (x :: xs).length := by simp; omega
      simp only [h4, h5, ↓reduceDIte]
      have : i - d = (i - (d + 1)) + 1 := by omega
      simp only [this, List.getElem_cons_succ]
    · have h5 : ¬ i - d < (x :: xs).length := by simp; omega
      simp only [h4, h5, ↓reduceDIte]
      simp only [instE, List.length_cons]
      have : ¬ i - xs.length < d := by omega
      have : ¬ i - xs.length = d := by omega
      simp only [*, ↓reduceIte]
      congr 1


/-- **Instantiating at closed values is a bound-variable update.** -/
theorem eval_instantiateList : ∀ (vs : List Expr), (∀ v ∈ vs, v.looseBVarsBounded 0 = true) →
    ∀ (e : Expr) (d : Nat) (ρ : BVarIdx → V),
      eval M φ σ ρ (e.instantiateList vs d) = eval M φ σ (instEList d (vs.map (eval M φ σ ρ)) ρ) e
  | [], _, e, d, ρ => by rw [Expr.instantiateList_nil, List.map_nil, instEList_nil]
  | v :: vs, hvs, e, d, ρ => by
    have hv := hvs v List.mem_cons_self
    have hvs' : ∀ v ∈ vs, v.looseBVarsBounded 0 = true := fun v h => hvs v (List.mem_cons_of_mem _ h)
    rw [Expr.instantiateList_cons, eval_instantiate1 hv, eval_instantiateList vs hvs' e (d + 1),
      List.map_cons, ← instEList_cons]
    congr 2
    exact List.map_congr_left fun a ha => eval_closed (hvs' a ha) _ _

/-- The grading twin of `eval_instantiateList`. -/
theorem WD_instantiateList : ∀ (vs : List Expr), (∀ v ∈ vs, v.looseBVarsBounded 0 = true) →
    ∀ (e : Expr) (d : Nat) (ρ : BVarIdx → V), (∀ v ∈ vs, WellDenoted M φ σ ρ v) →
      (WellDenoted M φ σ ρ (e.instantiateList vs d) ↔
        WellDenoted M φ σ (instEList d (vs.map (eval M φ σ ρ)) ρ) e)
  | [], _, e, d, ρ, _ => by rw [Expr.instantiateList_nil, List.map_nil, instEList_nil]
  | v :: vs, hvs, e, d, ρ, hws => by
    have hv := hvs v List.mem_cons_self
    have hvs' : ∀ v ∈ vs, v.looseBVarsBounded 0 = true := fun v h => hvs v (List.mem_cons_of_mem _ h)
    rw [Expr.instantiateList_cons, WD_instantiate1 hv _ _ _ (hws v List.mem_cons_self),
      WD_instantiateList vs hvs' e (d + 1) _ (fun w hw => (WD_closed (hvs' w hw) _ _).mp
        (hws w (List.mem_cons_of_mem _ hw))),
      List.map_cons, ← instEList_cons]
    have : vs.map (eval M φ σ (instE d (eval M φ σ ρ v) ρ)) = vs.map (eval M φ σ ρ) :=
      List.map_congr_left fun a ha => eval_closed (hvs' a ha) _ _
    rw [this]

omit [SetTheory V] in
/-- Pushing values past an update at depth `k` is the update at depth `k + #values`. -/
theorem pushList_instE (x : V) : ∀ (xs : List V) (k : Nat) (ρ : BVarIdx → V),
    pushList xs (instE k x ρ) = instE (k + xs.length) x (pushList xs ρ)
  | [], k, ρ => rfl
  | y :: ys, k, ρ => by
    rw [pushList, pushList, push_instE, pushList_instE x ys (k + 1) (push y ρ), List.length_cons,
      Nat.add_assoc, Nat.add_comm 1]

/-- Values lying in values, pairwise (a spine against its peeled domains). -/
def MemAll : List V → List V → Prop
  | [], [] => True
  | x :: xs, D :: Ds => x ∈ˢ D ∧ MemAll xs Ds
  | _, _ => False

/-- **A telescope instantiated at a closed term** is the telescope read under the term's value
(where it has its binders): its shape, its value telescope and its body. -/
theorem evalTele_instantiate1 {a : Expr} (ha : a.looseBVarsBounded 0 = true) :
    ∀ (n : Nat) (B : Expr) (k : Nat) (ρ : BVarIdx → V), (B.stripPis n).isSome = true →
      ((B.instantiate1 a k).stripPis n).isSome = true ∧
      evalTele M φ σ n ρ (B.instantiate1 a k) = evalTele M φ σ n (instE k (eval M φ σ ρ a) ρ) B ∧
      ∀ xs : List V, xs.length = n →
        eval M φ σ (pushList xs ρ) (piBody n (B.instantiate1 a k)) =
          eval M φ σ (pushList xs (instE k (eval M φ σ ρ a) ρ)) (piBody n B)
  | 0, B, k, ρ, _ => by
    refine ⟨rfl, rfl, fun xs hxs => ?_⟩
    rw [List.length_eq_zero_iff.mp hxs]
    exact eval_instantiate1 ha B k ρ
  | n + 1, .forallE A C, k, ρ, hB => by
    simp only [Expr.stripPis, Option.isSome_map] at hB
    have ih := fun y => evalTele_instantiate1 ha n C (k + 1) (push y ρ) hB
    have hx : ∀ y, eval M φ σ (push y ρ) a = eval M φ σ ρ a := fun y => eval_closed ha _ _
    refine ⟨?_, ?_, ?_⟩
    · show ((Expr.forallE (A.instantiate1 a k) (C.instantiate1 a (k + 1))).stripPis (n + 1)).isSome
        = true
      simp only [Expr.stripPis, Option.isSome_map]
      exact (ih empty).1
    · show evalTele M φ σ (n + 1) ρ (.forallE (A.instantiate1 a k) (C.instantiate1 a (k + 1))) = _
      simp only [evalTele, eval_instantiate1 ha]
      congr 1; funext y
      rw [(ih y).2.1, hx, ← push_instE]
    · intro xs hxs
      obtain ⟨y, ys, rfl⟩ : ∃ y ys, xs = y :: ys := by
        cases xs with
        | nil => simp at hxs
        | cons y ys => exact ⟨y, ys, rfl⟩
      show eval M φ σ (pushList ys (push y ρ)) (piBody n (C.instantiate1 a (k + 1))) =
        eval M φ σ (pushList ys (push y (instE k (eval M φ σ ρ a) ρ))) (piBody n C)
      rw [(ih y).2.2 ys (by simpa using hxs), hx, ← push_instE]
  | _ + 1, .bvar _, _, _, h | _ + 1, .fvar _ _, _, _, h | _ + 1, .sort _, _, _, h
  | _ + 1, .const _ _, _, _, h | _ + 1, .app _ _, _, _, h | _ + 1, .lam _ _, _, _, h
  | _ + 1, .letE _ _ _, _, _, h | _ + 1, .lit _, _, _, h | _ + 1, .proj _ _ _, _, _, h => by
    simp [Expr.stripPis] at h

/-- **`instPisAt`'s residual is the telescope's body at the values**, and its domains are the
value telescope's (the fit-free peel `denote_instPisAt_peel` and the readings' `TeleFitPA`):
at closed arguments and a type with the binders, a spine of values fits the value telescope
exactly when each value lies in its peeled domain. -/
theorem eval_instPisAt : ∀ (args : List Expr) {ty rest : Expr} {ds : List Expr} (ρ : BVarIdx → V),
    (∀ a ∈ args, a.looseBVarsBounded 0 = true) → (ty.stripPis args.length).isSome = true →
    Expr.instPisAt args ty = some (ds, rest) →
    eval M φ σ ρ rest =
        eval M φ σ (pushList (args.map (eval M φ σ ρ)) ρ) (piBody args.length ty) ∧
    (FitsS (evalTele M φ σ args.length ρ ty) (args.map (eval M φ σ ρ)) ↔
      MemAll (args.map (eval M φ σ ρ)) (ds.map (eval M φ σ ρ)))
  | [], ty, rest, ds, ρ, _, _, h => by
    simp only [Expr.instPisAt, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, by simp [evalTele, MemAll]⟩
  | a :: as, .forallE dom body, rest, ds, ρ, hargs, hpis, h => by
    simp only [Expr.instPisAt, Option.map_eq_some_iff, Prod.exists] at h
    obtain ⟨ds', rest', hrec, hds⟩ := h
    simp only [Prod.mk.injEq] at hds
    obtain ⟨rfl, rfl⟩ := hds
    have ha := hargs a List.mem_cons_self
    have has : ∀ x ∈ as, x.looseBVarsBounded 0 = true :=
      fun x hx => hargs x (List.mem_cons_of_mem _ hx)
    simp only [List.length_cons, Expr.stripPis, Option.isSome_map] at hpis
    obtain ⟨hs', htele, hbody⟩ := evalTele_instantiate1 (M := M) (φ := φ) (σ := σ) ha
      as.length body 0 ρ hpis
    obtain ⟨hr, hf⟩ := eval_instPisAt as ρ has hs' hrec
    rw [instE_zero] at htele hbody
    refine ⟨?_, ?_⟩
    · rw [hr, hbody _ (by simp)]; rfl
    · rw [List.map_cons, List.map_cons, MemAll, ← hf]
      show (_ ∧ _) ↔ _
      rw [htele]
  | _ :: _, .bvar _, _, _, _, _, _, h | _ :: _, .fvar _ _, _, _, _, _, _, h
  | _ :: _, .sort _, _, _, _, _, _, h | _ :: _, .const _ _, _, _, _, _, _, h
  | _ :: _, .app _ _, _, _, _, _, _, h | _ :: _, .lam _ _, _, _, _, _, _, h
  | _ :: _, .letE _ _ _, _, _, _, _, _, h | _ :: _, .lit _, _, _, _, _, _, h
  | _ :: _, .proj _ _ _, _, _, _, _, _, h => by simp [Expr.instPisAt] at h

/-- **A list read below its length** with a default is its entry. -/
theorem getD_of_lt {α : Type _} {as : List α} {i : Nat} (d : α) (h : i < as.length) :
    as.getD i d = as[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

end ConLeche.Sem
