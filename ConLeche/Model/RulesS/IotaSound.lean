module

public import ConLeche.Model.RulesS.Kit
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.InferLeaves
import ConLeche.Verify.InstSpine
import ConLeche.Verify.InstList
import ConLeche.Verify.InstLevels
import ConLeche.Verify.IotaReduct
import ConLeche.Verify.Subst
import ConLeche.Model.RulesS.OpenKit
import ConLeche.Model.RulesS.CertsSound
import ConLeche.Model.RulesS.RedSound
import ConLeche.Model.RulesS.InferSoundG

public section

/-!
# The ι rule and the three stuck-major rescues over `eval` (task NOTERM, wave B)

`Model/Rules/IotaSound.lean` on values.  One lemma per constructor: `Red.iota`,
`Red.rescueK`, `Red.rescueEta`, `Red.rescueAnd`.

**The ι step** reads the stored recursor's fired contract `RecRuleLawS` and its case-split
facts `RecRuleExtraS` (`Model/Env/LawsS.lean`) at the redex's values: the recursor's spine fits
its telescope (the arity check, `fit_of_spine`, the redex not the point); a K rule fires at the
recursor's own parameters; at case 2 (the family never `Prop` at the comparand levels) the
major is not the point ((S)), its reduction is an equation, the constructor's spine fits
(`fit_of_spine`) and (T) moves it to the comparand levels; at case 3 the constructor's
certificate (`CertsFSem`, the substitution-peeling `PeelFit`) fits its spine, the major's value
is the fired constructor application (its reduction, or the slot law (P) where it is the
point), and the comparisons the step ran give the index pin ((U)).  A nested rule's comparand
`instSpine (args.take rP) (rP - 1) pin` reads as the pin under the prefix's values (`pinVal`);
the residual's index arguments read as the constructor type's trailing spine under the
constructor's values.

**The rescues.**  The K and `And` rescues fabricate from a major that is a proof (`PropPt`): the
major is the point, and the conditional claim is vacuous.  The structure-η rescue is structure
η's stuck side (`DefEq.structEta_sound`): the η law makes the major its fabrication, the
coherence law fits the fabricated spine.

The conclusions are the CONDITIONAL `RedSem` (as in the old tier): the ι step reads the
recursor's fit off the redex not being the point, and the rescues off the major not being it.

**One premise the old reading gave for free.**  `denote` read a constant only at its own level
count, so the old ι step got `usj.length = cvj.levelParams.length` from the major's reading.
`eval` is total and the checker does not compare the constructor's level count at case 2, so
`Red.iota_sound` takes it as `hjunk`: the rule's constructor at another level count is the
point (then case 2's major, not the point by (S), has the right count).  At case 3 the count
follows from the level comparison (`RecRuleLevelsS`).  `hjunk` is the instance of a model law
`EnvModelS` does not carry yet ("a stored constant at a wrong level count is the point").
-/

namespace ConLeche.Model.RulesS
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal ProjTable IndCaps RecRule BVarIdx push
  ρ₀ σ₀)
open ConLeche.SetTheory.Tower (TeleS FitsS)
open ConLeche.Rules

universe w

variable {V : Type w} [SetTheory V] {M : Name → List Nat → V} {φ : Name → Nat}

/-! ## Model-free helpers -/

theorem take_append_getD {α : Type _} (l : List α) (n : Nat) (dflt : α) (h : l.length = n + 1) :
    l = l.take n ++ [l.getD n dflt] := by
  have hd : l.drop n = [l.getD n dflt] := by
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show n < l.length by omega)]
  have := List.take_append_drop n l
  rw [hd] at this
  exact this.symm

theorem getD_take_lt {α : Type _} {l : List α} {k i : Nat} (dflt : α) (h : i < k) :
    (l.take k).getD i dflt = l.getD i dflt := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, h, ↓reduceIte]

theorem getD_drop' {α : Type _} (l : List α) (k i : Nat) (dflt : α) :
    (l.drop k).getD i dflt = l.getD (k + i) dflt := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem getD_map_lt {α β : Type _} (f : α → β) {l : List α} {i : Nat} (da : α) (db : β)
    (h : i < l.length) : (l.map f).getD i db = f (l.getD i da) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h,
    Option.map_some, Option.getD_some]

/-- A pointwise comparison conditional on the point, read at an index. -/
theorem zip_cond_getD {A B : List V} (h : ∀ p ∈ A.zip B, p.1 ≠ pt → p.2 ≠ pt → p.1 = p.2)
    {i : Nat} (hA : i < A.length) (hB : i < B.length) (ha : A.getD i empty ≠ pt)
    (hb : B.getD i empty ≠ pt) : A.getD i empty = B.getD i empty := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hA,
    List.getElem?_eq_getElem hB, Option.getD_some] at ha hb ⊢
  have hmem : (A[i], B[i]) ∈ A.zip B := List.mem_iff_getElem.mpr
    ⟨i, by simp only [List.length_zip]; exact Nat.lt_min.mpr ⟨hA, hB⟩, by simp⟩
  exact h _ hmem ha hb

theorem fvarsBelow_getAppArgs' {d : Nat} : ∀ (e : Expr), Expr.fvarsBelow d e →
    ∀ x ∈ e.getAppArgs, Expr.fvarsBelow d x
  | .app f a, h, x, hx => by
    simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact fvarsBelow_getAppArgs' f h.1 x hx
    · exact h.2
  | .bvar _, _, _, hx | .fvar _ _, _, _, hx | .sort _, _, _, hx | .const _ _, _, _, hx
  | .lam _ _, _, _, hx | .forallE _ _, _, _, hx | .letE _ _ _, _, _, hx | .lit _, _, _, hx
  | .proj _ _ _, _, _, hx => by simp [Expr.getAppArgs] at hx

theorem instantiateList_mkAppN' :
    ∀ (as : List Expr) (f : Expr) (xs : List Expr) (k : Nat),
      (Expr.mkAppN f as).instantiateList xs k
        = Expr.mkAppN (f.instantiateList xs k) (as.map (·.instantiateList xs k))
  | [], _, _, _ => rfl
  | a :: as, f, xs, k => by
    show (Expr.mkAppN (.app f a) as).instantiateList xs k = _
    rw [instantiateList_mkAppN' as (.app f a) xs k, Expr.instantiateList]
    rfl

/-- A spine head is no application. -/
theorem getAppFn_ne_app : ∀ (e f a : Expr), e.getAppFn ≠ .app f a
  | .app g _, f, a => getAppFn_ne_app g f a
  | .bvar _, _, _ | .fvar _ _, _, _ | .sort _, _, _ | .const _ _, _, _ | .lam _ _, _, _
  | .forallE _ _, _, _ | .letE _ _ _, _, _ | .lit _, _, _ | .proj _ _ _, _, _ => by
    simp [Expr.getAppFn]

/-- Instantiating a head that is no bound variable and no application leaves no spine. -/
theorem getAppArgs_instantiateList_head {H : Expr} (hb : ∀ i, H ≠ .bvar i)
    (ha : ∀ f a, H ≠ .app f a) (xs : List Expr) (k : Nat) :
    (H.instantiateList xs k).getAppArgs = [] := by
  cases H with
  | bvar i => exact absurd rfl (hb i)
  | app f a => exact absurd rfl (ha f a)
  | _ => simp [Expr.instantiateList, Expr.getAppArgs]

/-- A telescope concluding in a constant-headed spine: its body past any number of binders
has no bound-variable head. -/
theorem piBody_head_ne_bvar {T : Name} {us : List Level} :
    ∀ (n : Nat) {e : Expr}, e.piResult.getAppFn = .const T us →
      ∀ i, (piBody n e).getAppFn ≠ .bvar i
  | 0, .forallE _ _, _, i => by simp [piBody, Expr.getAppFn]
  | n + 1, .forallE _ B, h, i => piBody_head_ne_bvar n (e := B) h i
  | 0, .bvar _, h, i | _ + 1, .bvar _, h, i | 0, .fvar _ _, h, i | _ + 1, .fvar _ _, h, i
  | 0, .sort _, h, i | _ + 1, .sort _, h, i | 0, .const _ _, h, i | _ + 1, .const _ _, h, i
  | 0, .app _ _, h, i | _ + 1, .app _ _, h, i | 0, .lam _ _, h, i | _ + 1, .lam _ _, h, i
  | 0, .letE _ _ _, h, i | _ + 1, .letE _ _ _, h, i | 0, .lit _, h, i | _ + 1, .lit _, h, i
  | 0, .proj _ _ _, h, i | _ + 1, .proj _ _ _, h, i => by
    simp only [Expr.piResult] at h
    simp only [piBody, h, ne_eq, reduceCtorEq, not_false_eq_true]

/-- `piResidual` is the telescope's body at the arguments, substituted at once. -/
theorem piResidual_eq : ∀ (args : List Expr) {T rest : Expr},
    (∀ a ∈ args, a.looseBVarsBounded 0 = true) → (T.stripPis args.length).isSome = true →
    ConLeche.piResidual T args = some rest →
    rest = (piBody args.length T).instantiateList args.reverse 0
  | [], T, rest, _, _, h => by
    obtain rfl : T = rest := Option.some.inj h
    rw [List.reverse_nil, Expr.instantiateList_nil]; rfl
  | a :: as, .forallE A B, rest, hcl, hs, h => by
    simp only [List.length_cons, Expr.stripPis, Option.isSome_map] at hs
    have hs' := ConLeche.Expr.stripPis_instantiate1_isSome (v := a) as.length 0 hs
    have ih := piResidual_eq as (fun x hx => hcl x (List.mem_cons_of_mem _ hx)) hs' h
    rw [ih, piBody_instantiate1 a as.length 0 hs, Nat.zero_add, List.reverse_cons,
      Expr.instantiateList_append_one, Nat.zero_add, List.length_reverse]
    rfl
  | _ :: _, .bvar _, _, _, _, h | _ :: _, .fvar _ _, _, _, _, h
  | _ :: _, .sort _, _, _, _, h | _ :: _, .const _ _, _, _, _, h
  | _ :: _, .app _ _, _, _, _, h | _ :: _, .lam _ _, _, _, _, h
  | _ :: _, .letE _ _ _, _, _, _, h | _ :: _, .lit _, _, _, _, h
  | _ :: _, .proj _ _ _, _, _, _, h => nomatch h

/-- The frame of a ∀-telescope's residual; its leaves are the telescope's or the arguments'. -/
theorem Frame.piResidual {d : Nat} : ∀ (args : List Expr) {T rest : Expr},
    ConLeche.piResidual T args = some rest → Frame d T → (∀ x ∈ args, Frame d x) →
    Frame d rest ∧ ∀ l ∈ rest.fvarLeaves, l ∈ T.fvarLeaves ∨ ∃ x ∈ args, l ∈ x.fvarLeaves
  | [], T, rest, h, hT, _ => by
    obtain rfl : T = rest := Option.some.inj h
    exact ⟨hT, fun l hl => Or.inl hl⟩
  | a :: as, .forallE A B, rest, h, hT, hargs => by
    obtain ⟨-, hwb, hbb, hLb, -, hsb⟩ := Frame.binder (Or.inr rfl) hT
    obtain ⟨hfi, hsubi⟩ := Frame.inst hwb hbb hLb (hargs a List.mem_cons_self)
    obtain ⟨hfr, hl⟩ := Frame.piResidual as h hfi
      (fun x hx => hargs x (List.mem_cons_of_mem _ hx))
    refine ⟨hfr, fun l hl' => ?_⟩
    rcases hl l hl' with h1 | ⟨x, hx, h2⟩
    · rcases hsubi l h1 with h3 | h3
      · exact Or.inl (hsb l h3)
      · exact Or.inr ⟨a, List.mem_cons_self, h3⟩
    · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, h2⟩
  | _ :: _, .bvar _, _, h, _, _ | _ :: _, .fvar _ _, _, h, _, _
  | _ :: _, .sort _, _, h, _, _ | _ :: _, .const _ _, _, h, _, _
  | _ :: _, .app _ _, _, h, _, _ | _ :: _, .lam _ _, _, h, _, _
  | _ :: _, .letE _ _ _, _, h, _, _ | _ :: _, .lit _, _, h, _, _
  | _ :: _, .proj _ _ _, _, h, _, _ => nomatch h

/-- The frame of a spine over framed parts. -/
theorem Frame.mkAppN {d : Nat} {f : Expr} {as : List Expr} (hf : Frame d f)
    (has : ∀ x ∈ as, Frame d x) : Frame d (Expr.mkAppN f as) := by
  refine ⟨ConLeche.Expr.WScoped.mkAppN hf.1 (fun y hy => (has y hy).1),
    ConLeche.looseBVarsBounded_mkAppN hf.2.1 (fun y hy => (has y hy).2.1), fun l hl => ?_⟩
  rcases ConLeche.fvarLeaves_mkAppN hl with hl' | ⟨y, hy, hly⟩
  · exact hf.2.2 l hl'
  · exact (has y hy).2.2 l hly

/-- `instSpine` along a whole prefix is the reversed bulk instantiation. -/
theorem instSpine_eq_instantiateList' : ∀ (as : List Expr) (e : Expr),
    Expr.instSpine as (as.length - 1) e = e.instantiateList as.reverse 0
  | [], e => by rw [List.reverse_nil, Expr.instantiateList_nil]; rfl
  | a :: as, e => ConLeche.Expr.instSpine_eq_instantiateList (a :: as) _ e (by simp)

/-- Bulk instantiation at closed arguments reads the arguments pushed in order. -/
theorem eval_instantiateList_rev {σ : Nat → V} (as : List Expr)
    (hcl : ∀ a ∈ as, a.looseBVarsBounded 0 = true) (e : Expr) :
    eval M φ σ ρ₀ (e.instantiateList as.reverse 0) =
      eval M φ σ (pushList (as.map (eval M φ σ ρ₀)) ρ₀) e := by
  rw [eval_instantiateList as.reverse (fun a ha => hcl a (List.mem_reverse.mp ha)) e 0 ρ₀,
    instEList_zero_eq, List.map_reverse, List.reverse_reverse]

theorem WD_instantiateList_rev {σ : Nat → V} (as : List Expr)
    (hcl : ∀ a ∈ as, a.looseBVarsBounded 0 = true) (e : Expr)
    (hw : ∀ a ∈ as, WellDenoted M φ σ ρ₀ a) :
    WellDenoted M φ σ ρ₀ (e.instantiateList as.reverse 0) ↔
      WellDenoted M φ σ (pushList (as.map (eval M φ σ ρ₀)) ρ₀) e := by
  rw [WD_instantiateList as.reverse (fun a ha => hcl a (List.mem_reverse.mp ha)) e 0 ρ₀
    (fun a ha => hw a (List.mem_reverse.mp ha)), instEList_zero_eq, List.map_reverse,
    List.reverse_reverse]

/-! ## Telescope fits -/

/-- A fit of a telescope's first `n` binders fits its first `k ≤ n` at the prefix. -/
theorem fitsS_evalTele_take {σ : Nat → V} : ∀ (k n : Nat) (ρ : BVarIdx → V) {e : Expr}
    {xs : List V}, k ≤ n → FitsS (evalTele M φ σ n ρ e) xs →
      FitsS (evalTele M φ σ k ρ e) (xs.take k)
  | 0, _, _, _, _, _, _ => trivial
  | _ + 1, 0, _, _, _, hk, _ => absurd hk (by omega)
  | k + 1, n + 1, ρ, .forallE A B, x :: xs, hk, h =>
    ⟨h.1, fitsS_evalTele_take k n (push x ρ) (by omega) h.2⟩
  | _ + 1, _ + 1, _, .forallE _ _, [], _, h => nomatch h
  | _ + 1, _ + 1, _, .bvar _, xs, _, h | _ + 1, _ + 1, _, .fvar _ _, xs, _, h
  | _ + 1, _ + 1, _, .sort _, xs, _, h | _ + 1, _ + 1, _, .const _ _, xs, _, h
  | _ + 1, _ + 1, _, .app _ _, xs, _, h | _ + 1, _ + 1, _, .lam _ _, xs, _, h
  | _ + 1, _ + 1, _, .letE _ _ _, xs, _, h | _ + 1, _ + 1, _, .lit _, xs, _, h
  | _ + 1, _ + 1, _, .proj _ _ _, xs, _, h => by
    cases xs with
    | nil => exact nomatch h
    | cons x xs => exact absurd h.1 (not_mem_empty x)

/-- **The substitution-peeling fit is the value fit** (at closed arguments, a telescope with the
binders). -/
theorem fitsS_of_peelFit {σ : Nat → V} : ∀ (args : List Expr) {T : Expr},
    (∀ a ∈ args, a.looseBVarsBounded 0 = true) → (T.stripPis args.length).isSome = true →
    PeelFit M φ σ T args → FitsS (evalTele M φ σ args.length ρ₀ T) (args.map (eval M φ σ ρ₀))
  | [], _, _, _, _ => trivial
  | a :: as, .forallE A B, hcl, hs, h => by
    simp only [List.length_cons, Expr.stripPis, Option.isSome_map] at hs
    obtain ⟨hmem, hrest⟩ := h
    have ha := hcl a List.mem_cons_self
    obtain ⟨hs', htele, -⟩ := evalTele_instantiate1 (M := M) (φ := φ) (σ := σ) ha as.length B 0
      ρ₀ hs
    have ih := fitsS_of_peelFit as (fun x hx => hcl x (List.mem_cons_of_mem _ hx)) hs' hrest
    rw [htele, instE_zero] at ih
    exact ⟨hmem, ih⟩
  | _ :: _, .bvar _, _, hs, _ | _ :: _, .fvar _ _, _, hs, _ | _ :: _, .sort _, _, hs, _
  | _ :: _, .const _ _, _, hs, _ | _ :: _, .app _ _, _, hs, _ | _ :: _, .lam _ _, _, hs, _
  | _ :: _, .letE _ _ _, _, hs, _ | _ :: _, .lit _, _, hs, _ | _ :: _, .proj _ _ _, _, hs, _ => by
    simp [Expr.stripPis] at hs

/-- The peeling fit grades the residual. -/
theorem WD_of_peelFit {σ : Nat → V} : ∀ (args : List Expr) {T rest : Expr},
    PeelFit M φ σ T args → ConLeche.piResidual T args = some rest →
    WellDenoted M φ σ ρ₀ rest
  | [], T, rest, h, hr => by
    obtain rfl : T = rest := Option.some.inj hr
    exact h
  | a :: as, .forallE A B, rest, h, hr => WD_of_peelFit as h.2 hr
  | _ :: _, .bvar _, _, h, _ | _ :: _, .fvar _ _, _, h, _ | _ :: _, .sort _, _, h, _
  | _ :: _, .const _ _, _, h, _ | _ :: _, .app _ _, _, h, _ | _ :: _, .lam _ _, _, h, _
  | _ :: _, .letE _ _ _, _, h, _ | _ :: _, .lit _, _, h, _ | _ :: _, .proj _ _ _, _, h, _ =>
    h.elim

/-! ## The rescues -/

/-- A fabrication's frame, from the rule's three scope guards. -/
theorem fab_frame {d : Nat} {major fab : Expr} (hfM : Frame d major)
    (hws : fab.wscopedB d = true) (hb : fab.looseBVarsBounded 0 = true)
    (hlv' : fab.fvarLeaves.all (fun l => major.fvarLeaves.contains l) = true) :
    Frame d fab ∧ LeavesSub fab major := by
  have hsub : LeavesSub fab major := fun l hl => by
    have := List.all_eq_true.mp hlv' l hl
    simpa using this
  exact ⟨⟨ConLeche.Expr.WScoped.of_wscopedB hws, hb, fun l hl => hfM.2.2 l (hsub l hl)⟩, hsub⟩

/-- **The K rescue**: the major is a proof (`htp`, `hpt`), the point at every valuation, and
a reduction claims nothing of the point.  The fabrication's frame is syntactic; the rest of the
branch's data is read by no step of the model. -/
theorem Red.rescueK_sound {env : Env} (m : EnvModelS V env) {d : Nat}
    {major tm tmaj fab tp : Expr} {recName : Name} {cv : ConstantVal}
    {mI rP : Nat} {isK : Bool} {rl : RecRule} {cvj : ConstantVal} {cnP cnF : Nat} {T : Name}
    {ust : List Level} {cvT : ConstantVal} {caps : IndCaps}
    (_hrec : env.find? recName = some (.recInfo cv mI rP isK [rl]))
    (_hk : isK = true)
    (_hctor : env.find? rl.ctor = some (.ctorInfo cvj cnP cnF T))
    (_hind : env.find? T = some (.indInfo cvT caps))
    (_htm : InferSemIO m.M φ d major tm) (_htmaj : RedSem m.M φ d tm tmaj)
    (_hthead : tmaj.getAppFn = .const T ust)
    (_hlv : cvj.levelParams.length = ust.length)
    (_hnP : cnP ≤ tmaj.getAppArgs.length)
    (_hfab : fab = Expr.mkAppN (.const rl.ctor ust) (tmaj.getAppArgs.take cnP))
    (hws : fab.wscopedB d = true) (hb : fab.looseBVarsBounded 0 = true)
    (hlv' : fab.fvarLeaves.all (fun l => major.fvarLeaves.contains l) = true)
    (htp : InferSemIO m.M φ d major tp) (hpt : PropPt m.M φ d tp) :
    RedSem m.M φ d major fab := by
  intro hfM
  obtain ⟨hfF, hsub⟩ := fab_frame hfM hws hb hlv'
  refine ⟨hfF, hsub, fun σ hσ hg hne => ?_⟩
  obtain ⟨hftp, hsubtp, hX⟩ := htp hfM
  exact absurd (hpt hftp σ _ (hσ.of_subset hsubtp) (hX σ hσ hg).1) hne

/-- **The `And` rescue**: as the K rescue, the major is a proof, the point at every
valuation. -/
theorem Red.rescueAnd_sound {env : Env} (m : EnvModelS V env) {d : Nat}
    {major tm tmaj fab tp : Expr} {recName : Name} {cv : ConstantVal}
    {mI rP : Nat} {isK : Bool} {rl : RecRule} {cvj : ConstantVal} {cnP cnF : Nat}
    {ust : List Level} {cvT : ConstantVal} {caps : IndCaps}
    (_hrec : env.find? recName = some (.recInfo cv mI rP isK [rl]))
    (_hctor : env.find? rl.ctor = some (.ctorInfo cvj cnP cnF ConLeche.andName))
    (_hind : env.find? ConLeche.andName = some (.indInfo cvT caps))
    (_htm : InferSemIO m.M φ d major tm) (_htmaj : RedSem m.M φ d tm tmaj)
    (_hthead : tmaj.getAppFn = .const ConLeche.andName ust)
    (_hlen : tmaj.getAppArgs.length = cnP)
    (_hlv : cvj.levelParams.length = ust.length)
    (_hslots : ConLeche.andRescueSlots env rl.ctor cnP = true)
    (_hfab : fab = Expr.mkAppN (.const rl.ctor ust)
      (tmaj.getAppArgs ++ [.proj ConLeche.andName 0 major, .proj ConLeche.andName 1 major]))
    (hws : fab.wscopedB d = true) (hb : fab.looseBVarsBounded 0 = true)
    (hlv' : fab.fvarLeaves.all (fun l => major.fvarLeaves.contains l) = true)
    (htp : InferSemIO m.M φ d major tp) (hpt : PropPt m.M φ d tp) :
    RedSem m.M φ d major fab := by
  intro hfM
  obtain ⟨hfF, hsub⟩ := fab_frame hfM hws hb hlv'
  refine ⟨hfF, hsub, fun σ hσ hg hne => ?_⟩
  obtain ⟨hftp, hsubtp, hX⟩ := htp hfM
  exact absurd (hpt hftp σ _ (hσ.of_subset hsubtp) (hX σ hσ hg).1) hne

/-- **The structure-η rescue**: structure η's stuck side.  The major's io type is a type that
reduces to the family at its parameters, so the major is a member there (`IORel.mem_of_red`);
the η law makes it the table's constructor at the parameters and its projections (the
fabrication's value), and the coherence law fits that spine to the constructor's telescope,
which grades the fabrication (`WD_mkAppN_of_fit`; the projections by the tower's typing
law). -/
theorem Red.rescueEta_sound {env : Env} (m : EnvModelS V env) {d : Nat}
    {major tm tmaj fab : Expr} {recName : Name} {cv : ConstantVal}
    {mI rP : Nat} {isK : Bool} {rl : RecRule} {cvj : ConstantVal} {cnP cnF : Nat} {T : Name}
    {ust : List Level} {cvT : ConstantVal} {caps : IndCaps} {tbl : ProjTable}
    (_hrec : env.find? recName = some (.recInfo cv mI rP isK [rl]))
    (hctor : env.find? rl.ctor = some (.ctorInfo cvj cnP cnF T))
    (hind : env.find? T = some (.indInfo cvT caps))
    (heta : ConLeche.etaRescueTable? (env.findTable? T) rl.ctor cvj cvT caps = some tbl)
    (htm : InferSemIO m.M φ d major tm) (htmaj : RedSem m.M φ d tm tmaj)
    (htmajr : Red env d tm tmaj)
    (hthead : tmaj.getAppFn = .const T ust)
    (hlen : tmaj.getAppArgs.length = tbl.numParams)
    (hlv : ust.length = cvT.levelParams.length)
    (hfab : fab = Expr.mkAppN (.const tbl.ctor ust)
      (ConLeche.etaFabArgsE T tmaj.getAppArgs major tbl.numFields))
    (hws : fab.wscopedB d = true) (hb : fab.looseBVarsBounded 0 = true)
    (hlv' : fab.fvarLeaves.all (fun l => major.fvarLeaves.contains l) = true) :
    RedSem m.M φ d major fab := by
  intro hfM
  obtain ⟨hfF, hsub⟩ := fab_frame hfM hws hb hlv'
  refine ⟨hfF, hsub, fun σ hσ hg hne => ?_⟩
  obtain ⟨htbl, hcapseta, hectr, hlpsE⟩ := ConLeche.etaRescueTable?_inv heta
  have hfC : env.find? tbl.ctor = some (.ctorInfo cvj cnP cnF T) := by
    rw [hectr]; exact hctor
  -- the major's io type, reduced: the family at its parameters, holding the major
  obtain ⟨hftm, hsubtm, hX⟩ := htm hfM
  obtain ⟨hokTm, hmemM0⟩ := IORel.mem_of_red (hX σ hσ hg).1 hne htmajr
    (not_forallE_of_getAppFn hthead)
  obtain ⟨-, -, hY⟩ := htmaj hftm
  obtain ⟨hokW, heqW⟩ := hY σ (hσ.of_subset hsubtm) hokTm.1 hokTm.2.ne_pt
  have hwe : tmaj = Expr.mkAppN (.const T ust) tmaj.getAppArgs := by
    rw [← hthead]; exact (ConLeche.Expr.mkAppN_getApp tmaj).symm
  have hevW : eval m.M φ σ ρ₀ tmaj =
      appList (m.M T (lv φ ust)) (tmaj.getAppArgs.map (eval m.M φ σ ρ₀)) := by
    have h := eval_mkAppN_appList (M := m.M) (φ := φ) (σ := σ) ρ₀ (.const T ust)
      tmaj.getAppArgs
    rw [← hwe, eval_const] at h; exact h
  have hokW' := hokW
  rw [hwe, WD_mkAppN_iff] at hokW'
  obtain ⟨-, hwtargs, hspW⟩ := hokW'
  rw [eval_const] at hspW
  obtain ⟨tvs, htvs⟩ : ∃ l, l = tmaj.getAppArgs.map (eval m.M φ σ ρ₀) := ⟨_, rfl⟩
  rw [← htvs] at hevW hspW
  have hneW : eval m.M φ σ ρ₀ tmaj ≠ pt := heqW ▸ hokTm.2.ne_pt
  have hfam : FamFitS (m.M T (lv φ ust)) tvs := ⟨hspW, hevW ▸ hneW⟩
  have hlenT : tvs.length = tbl.numParams := by rw [htvs, List.length_map, hlen]
  have hmemFam : eval m.M φ σ ρ₀ major ∈ˢ appList (m.M T (lv φ ust)) tvs := by
    rw [← hevW, ← heqW]; exact hmemM0
  -- the η and coherence laws
  obtain ⟨⟨cvT', capsT', hfT', hlpsT'⟩, hetaL⟩ := (m.laws.tower_ok φ).table T tbl htbl
  obtain ⟨rfl, rfl⟩ : cvT = cvT' ∧ caps = capsT' := by
    rw [hind] at hfT'
    exact ConstantInfo.indInfo.inj (Option.some.inj hfT')
  obtain ⟨hlaw, hcoh⟩ := hetaL cvT caps hind ust (by rw [← hlpsT']; exact hlv)
  have hbη := hlaw tvs _ hlenT hfam hmemFam
  have hfitC := hcoh hcapseta cvj cnP cnF T hfC tvs _ hlenT hfam hmemFam hne
  -- the fabricated spine's values
  have hprojv : (ConLeche.etaProjs T major tbl.numFields).map (eval m.M φ σ ρ₀) =
      (List.range tbl.numFields).map fun j =>
        ConLeche.SetTheory.Tower.projS (j + 1) (eval m.M φ σ ρ₀ major) := by
    simp only [ConLeche.etaProjs, List.map_map]
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_apply, eval_proj, field_eq_projS]
  have hfabv : (ConLeche.etaFabArgsE T tmaj.getAppArgs major tbl.numFields).map
      (eval m.M φ σ ρ₀) = etaSpine tbl.numFields tvs (eval m.M φ σ ρ₀ major) := by
    rw [ConLeche.etaFabArgsE, List.map_append, hprojv, ← htvs]; rfl
  -- the fabrication is graded: its spine fits the constructor's telescope
  have hlvc : ust.length =
      (ConstantInfo.ctorInfo cvj cnP cnF T).toConstantVal.levelParams.length := by
    show ust.length = cvj.levelParams.length
    rw [hlpsE]; exact hlv
  obtain ⟨hwTC, hmemC⟩ := m.const_at hfC hlvc φ σ ρ₀
  have hnfC : (cvj.type.instantiateLevelParams cvj.levelParams ust).hasFvar = false :=
    (storedType_closed m.wf hfC ust).1
  have hfit : FitsS (evalTele m.M φ σ
      (ConLeche.etaFabArgsE T tmaj.getAppArgs major tbl.numFields).length ρ₀
      (cvj.type.instantiateLevelParams cvj.levelParams ust))
      ((ConLeche.etaFabArgsE T tmaj.getAppArgs major tbl.numFields).map
        (eval m.M φ σ ρ₀)) := by
    have hl : (ConLeche.etaFabArgsE T tmaj.getAppArgs major tbl.numFields).length =
        (etaSpine tbl.numFields tvs (eval m.M φ σ ρ₀ major)).length := by
      rw [← hfabv, List.length_map]
    rw [evalTele_fvar_irrel σ σ₀ _ _ hnfC, hfabv, hl]
    exact hfitC
  have hstrip := stripPis_of_fitsS _ ρ₀ hfit
  have hwargs : ∀ x ∈ ConLeche.etaFabArgsE T tmaj.getAppArgs major tbl.numFields,
      WellDenoted m.M φ σ ρ₀ x := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hwtargs x hx
    · simp only [ConLeche.etaProjs, List.mem_map, List.mem_range] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      rw [WD_proj]
      refine ⟨hg, ?_⟩
      obtain ⟨-, -, -, ⟨cvTj, capsTj, hfTj, hlpsTj⟩, cvCj, iTj, -, -, hlawj⟩ :=
        (m.laws.tower_ok φ).entry T j (tbl.entry j) (ConLeche.Env.findProj?_of_table htbl hj)
      rw [hind] at hfTj
      obtain ⟨hcvTj, -⟩ := ConstantInfo.indInfo.inj (Option.some.inj hfTj)
      rw [← hcvTj] at hlpsTj
      obtain ⟨hA, -⟩ := hlawj ust (by rw [← hlpsTj]; exact hlv)
      exact (hA tvs _ (by rw [hlenT]; rfl) hspW (hevW ▸ hneW) hmemFam (Or.inr hne)).1
  obtain ⟨hgF, -⟩ := WD_mkAppN_of_fit _ hstrip hwTC.1 (by simp) hwargs hmemC hfit
  refine ⟨hfab ▸ hgF, ?_⟩
  rw [hfab, eval_mkAppN_appList, hfabv, eval_const]
  exact hbη

/-! ## The ι step -/

theorem length_eq_of_isEquivList {us vs : List Level}
    (h : ConLeche.Level.isEquivList us vs = some true) : us.length = vs.length := by
  have := congrArg List.length (lv_eq_of_isEquivList h (fun _ => 0))
  simpa using this

/-- **A nested rule's parameter comparisons** (case 3): the comparand `instSpine (args.take rP)
(rP - 1) pin` is framed, placed and graded (the law's pin clause, at the recursor's prefix fit)
and reads as the pin under the prefix's values (`pinVal`), so the step's comparison is the
law's. -/
theorem iota_nested {env : Env} (m : EnvModelS V env) {d : Nat} {c : Name} {cv : ConstantVal}
    {mI rP : Nat} {isK : Bool} {rules : List RecRule} {rl : RecRule} {us : List Level}
    {lvls : List Level} {pins : List Expr} {cnP : Nat} {args margs : List Expr} {σ : Nat → V}
    (hrec : env.find? c = some (.recInfo cv mI rP isK rules)) (hrmem : rl ∈ rules)
    (hn : RecRule.fire rl = .nested lvls pins)
    (hlenA : args.length = mI + 1) (hrPle : rP ≤ mI) (hcnP : cnP ≤ margs.length)
    (hfa : ∀ x ∈ args, Frame d x) (hσa : ∀ x ∈ args, FvarsOk m.M φ σ x)
    (hwa : ∀ x ∈ args, WellDenoted m.M φ σ ρ₀ x)
    (hfm : ∀ x ∈ margs, Frame d x) (hσm : ∀ x ∈ margs, FvarsOk m.M φ σ x)
    (hwm : ∀ x ∈ margs, WellDenoted m.M φ σ ρ₀ x)
    (hfitP : FitsS (teleS m.M φ rP (cv.type.instantiateLevelParams cv.levelParams us))
      ((args.take rP).map (eval m.M φ σ ρ₀)))
    (hpinWD : ∀ i, i < pins.length → ∀ zs : List V, zs.length = rP →
      FitsS (teleS m.M φ rP (cv.type.instantiateLevelParams cv.levelParams us)) zs →
      WellDenoted m.M φ σ₀ (pushList zs ρ₀)
        ((pins.getD i default).instantiateLevelParams cv.levelParams us))
    (hdef : DefEqListSem m.M φ d (margs.take cnP)
      (pins.map fun p => Expr.instSpine (args.take rP) (rP - 1)
        (p.instantiateLevelParams cv.levelParams us))) :
    ∀ i, i < cnP → (margs.map (eval m.M φ σ ρ₀)).getD i empty ≠ pt →
      pinVal m.M φ cv us pins i ((args.take rP).map (eval m.M φ σ ρ₀)) ≠ pt →
      (margs.map (eval m.M φ σ ρ₀)).getD i empty =
        pinVal m.M φ cv us pins i ((args.take rP).map (eval m.M φ σ ρ₀)) := by
  intro i hi hy hx
  obtain ⟨-, -, -, -, -, hrec'⟩ := m.wf.consts _ (ConLeche.Env.find?_mem hrec)
  obtain ⟨-, -, -, -, hnest⟩ := hrec' cv mI rP isK rules rfl rl hrmem
  obtain ⟨-, -, hpinsWf, -⟩ := hnest lvls pins hn
  have hprelen : (args.take rP).length = rP := by rw [List.length_take]; omega
  have hpre : ∀ x ∈ args.take rP, x ∈ args := fun x hx => List.mem_of_mem_take hx
  have hclP : ∀ x ∈ args.take rP, x.looseBVarsBounded 0 = true :=
    fun x hx => (hfa x (hpre x hx)).2.1
  -- each comparand: the pin under the prefix
  have hcmp : ∀ p ∈ pins,
      Frame d (Expr.instSpine (args.take rP) (rP - 1)
        (p.instantiateLevelParams cv.levelParams us)) ∧
      FvarsOk m.M φ σ (Expr.instSpine (args.take rP) (rP - 1)
        (p.instantiateLevelParams cv.levelParams us)) ∧
      (WellDenoted m.M φ σ ρ₀ (Expr.instSpine (args.take rP) (rP - 1)
          (p.instantiateLevelParams cv.levelParams us)) ↔
        WellDenoted m.M φ σ₀ (pushList ((args.take rP).map (eval m.M φ σ ρ₀)) ρ₀)
          (p.instantiateLevelParams cv.levelParams us)) ∧
      eval m.M φ σ ρ₀ (Expr.instSpine (args.take rP) (rP - 1)
          (p.instantiateLevelParams cv.levelParams us)) =
        eval m.M φ σ₀ (pushList ((args.take rP).map (eval m.M φ σ ρ₀)) ρ₀)
          (p.instantiateLevelParams cv.levelParams us) := by
    intro p hp
    obtain ⟨hpinF, -, -, hpinB⟩ := hpinsWf p hp
    have hPnf : (p.instantiateLevelParams cv.levelParams us).hasFvar = false := by
      rw [ConLeche.Expr.hasFvar_instantiateLevelParams]; exact hpinF
    have hPb : (p.instantiateLevelParams cv.levelParams us).looseBVarsBounded
        (args.take rP).length = true := by
      rw [ConLeche.Expr.looseBVarsBounded_instantiateLevelParams, hprelen]; exact hpinB
    have hleaves : ∀ l ∈ (Expr.instSpine (args.take rP) (rP - 1)
        (p.instantiateLevelParams cv.levelParams us)).fvarLeaves,
        ∃ y ∈ args, l ∈ y.fvarLeaves := by
      intro l hl
      rcases ConLeche.fvarLeaves_instSpine _ hl with hl' | ⟨y, hy, hly⟩
      · rw [ConLeche.Expr.fvarLeaves_eq_nil_of_not_hasFvar hPnf] at hl'; exact nomatch hl'
      · exact ⟨y, hpre y hy, hly⟩
    have hspine : Expr.instSpine (args.take rP) (rP - 1)
        (p.instantiateLevelParams cv.levelParams us) =
        (p.instantiateLevelParams cv.levelParams us).instantiateList (args.take rP).reverse 0 := by
      rw [← instSpine_eq_instantiateList', hprelen]
    refine ⟨⟨ConLeche.instSpine_WScoped _ (ConLeche.Expr.WScoped.of_not_hasFvar hPnf)
        (fun y hy => (hfa y (hpre y hy)).1), ?_, fun l hl => ?_⟩, fun l hl => ?_, ?_, ?_⟩
    · rw [show rP - 1 = (args.take rP).length - 1 by rw [hprelen]]
      exact ConLeche.instSpine_closed hclP hPb
    · obtain ⟨y, hy, hly⟩ := hleaves l hl; exact (hfa y hy).2.2 l hly
    · obtain ⟨y, hy, hly⟩ := hleaves l hl; exact hσa y hy l hly
    · rw [hspine, WD_instantiateList_rev _ hclP _ (fun y hy => hwa y (hpre y hy)),
        WD_fvar_irrel hPnf σ σ₀]
    · rw [hspine, eval_instantiateList_rev _ hclP, eval_fvar_irrel hPnf σ σ₀]
  have hlenP : pins.length = cnP := by
    have h1 := hdef.1
    rw [List.length_map, List.length_take] at h1
    omega
  have hz := hdef.2 (fun x hx => hfm x (List.mem_of_mem_take hx))
    (fun x hx => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx; exact (hcmp p hp).1) σ
    (fun x hx => hσm x (List.mem_of_mem_take hx))
    (fun x hx => by obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx; exact (hcmp p hp).2.1)
    (fun x hx => hwm x (List.mem_of_mem_take hx))
    (fun x hx => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      obtain ⟨j, hj, hpj⟩ := List.mem_iff_getElem.mp hp
      have hgj : pins.getD j default = p := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, hpj]
      refine (hcmp p hp).2.2.1.mpr ?_
      rw [← hgj]
      exact hpinWD j hj _ (by rw [List.length_map, hprelen]) hfitP)
  have hil : i < pins.length := by omega
  have hyl : (margs.map (eval m.M φ σ ρ₀)).getD i empty =
      ((margs.take cnP).map (eval m.M φ σ ρ₀)).getD i empty := by
    rw [List.map_take, getD_take_lt _ hi]
  have hxl : pinVal m.M φ cv us pins i ((args.take rP).map (eval m.M φ σ ρ₀)) =
      ((pins.map fun p => Expr.instSpine (args.take rP) (rP - 1)
        (p.instantiateLevelParams cv.levelParams us)).map (eval m.M φ σ ρ₀)).getD i empty := by
    rw [getD_map_lt _ default _ (by rw [List.length_map]; exact hil),
      getD_map_lt _ default _ hil, (hcmp _ (ConLeche.getD_mem hil)).2.2.2]
    rfl
  rw [hyl] at hy ⊢
  rw [hxl] at hx ⊢
  exact zip_cond_getD hz (by simp only [List.length_map, List.length_take]; omega)
    (by simp only [List.length_map]; exact hil) hy hx

/-- **The index pin's comparisons** (case 3): the constructor type's residual at the major's
arguments is its body past the binders instantiated at them (`piResidual_eq`), whose head is no
bound variable (`EnvWF.ctorHead`), so the residual's arguments are the body's trailing spine
read under the constructor's values; the step compared them with the recursor's index
arguments. -/
theorem iota_index {env : Env} (m : EnvModelS V env) {d : Nat} {cj : Name} {cvj : ConstantVal}
    {cnP cnF : Nat} {cT : Name} {usj : List Level} {mI rP : Nat} {args margs : List Expr}
    {residual : Expr} {σ : Nat → V}
    (hctor : env.find? cj = some (.ctorInfo cvj cnP cnF cT))
    (hstrip : ((cvj.type.instantiateLevelParams cvj.levelParams usj).stripPis
      margs.length).isSome = true)
    (hlenA : args.length = mI + 1) (hrPle : rP ≤ mI)
    (hfa : ∀ x ∈ args, Frame d x) (hσa : ∀ x ∈ args, FvarsOk m.M φ σ x)
    (hwa : ∀ x ∈ args, WellDenoted m.M φ σ ρ₀ x)
    (hfm : ∀ x ∈ margs, Frame d x) (hσm : ∀ x ∈ margs, FvarsOk m.M φ σ x)
    (hpeel : PeelFit m.M φ σ (cvj.type.instantiateLevelParams cvj.levelParams usj) margs)
    (hres : mI ≠ rP → ConLeche.piResidual
      (cvj.type.instantiateLevelParams cvj.levelParams usj) margs = some residual)
    (hidx : mI ≠ rP → DefEqListSem m.M φ d (residual.getAppArgs.drop cnP)
      ((args.take mI).drop rP)) :
    IotaIndexPinCS m.M φ (cvj.type.instantiateLevelParams cvj.levelParams usj)
      (margs.map (eval m.M φ σ ρ₀)).length (margs.map (eval m.M φ σ ρ₀)) cnP mI rP
      ((args.take mI).map (eval m.M φ σ ρ₀)) := by
  by_cases hmr : mI = rP
  · exact ⟨_, [], rfl, Or.inl hmr, fun i hi => absurd hi (by omega)⟩
  have hres' := hres hmr
  have hdef := hidx hmr
  have hnf : (cvj.type.instantiateLevelParams cvj.levelParams usj).hasFvar = false :=
    (storedType_closed m.wf hctor usj).1
  have hbd : (cvj.type.instantiateLevelParams cvj.levelParams usj).looseBVarsBounded 0 = true :=
    (storedType_closed m.wf hctor usj).2
  have hclM : ∀ x ∈ margs, x.looseBVarsBounded 0 = true := fun x hx => (hfm x hx).2.1
  -- the residual: framed, its leaves the major's arguments', graded by the peeling fit
  obtain ⟨hfRes, hlRes⟩ := Frame.piResidual margs hres'
    (frame_closed (M := m.M) (φ := φ) (σ := σ) (d := d) hnf hbd).1 hfm
  have hσRes : FvarsOk m.M φ σ residual := fun l hl => by
    rcases hlRes l hl with h | ⟨x, hx, hlx⟩
    · rw [ConLeche.Expr.fvarLeaves_eq_nil_of_not_hasFvar hnf] at h; exact nomatch h
    · exact hσm x hx l hlx
  have hwRes := WD_of_peelFit margs hpeel hres'
  rw [← ConLeche.Expr.mkAppN_getApp residual, WD_mkAppN_iff] at hwRes
  obtain ⟨-, hwRA, -⟩ := hwRes
  have hspR := Frame.spine hfRes
  -- the residual's spine is the body's, instantiated
  obtain ⟨us0, hhead⟩ := m.wf.ctorHead hctor
  have hheadI : ∃ us1, (cvj.type.instantiateLevelParams cvj.levelParams usj).piResult.getAppFn =
      .const cT us1 := ⟨_, by
    rw [ConLeche.Expr.piResult_instantiateLevelParams,
      ConLeche.Expr.getAppFn_instantiateLevelParams, hhead]
    rfl⟩
  have hB := piBody_head_ne_bvar margs.length hheadI.choose_spec
  have hargsEq : residual.getAppArgs = (piBody margs.length
      (cvj.type.instantiateLevelParams cvj.levelParams usj)).getAppArgs.map
        (·.instantiateList margs.reverse 0) := by
    rw [piResidual_eq margs hclM hstrip hres', ← ConLeche.Expr.mkAppN_getApp (piBody _ _),
      instantiateList_mkAppN', ConLeche.Expr.getAppArgs_mkAppN,
      getAppArgs_instantiateList_head hB (getAppFn_ne_app _), List.nil_append,
      ConLeche.Expr.mkAppN_getApp]
  have hfb : Expr.fvarsBelow 0 (piBody margs.length
      (cvj.type.instantiateLevelParams cvj.levelParams usj)) :=
    fvarsBelow_piBody _ (ConLeche.Expr.WScoped.of_not_hasFvar (d := 0) hnf).fvarsBelow
  have hval : ∀ x ∈ (piBody margs.length
      (cvj.type.instantiateLevelParams cvj.levelParams usj)).getAppArgs,
      eval m.M φ σ ρ₀ (x.instantiateList margs.reverse 0) =
        eval m.M φ σ₀ (pushList (margs.map (eval m.M φ σ ρ₀)) ρ₀) x := by
    intro x hx
    rw [eval_instantiateList_rev margs hclM]
    exact eval_congr_σ (d := 0) (fun _ h => absurd h (Nat.not_lt_zero _)) _
      (fvarsBelow_getAppArgs' _ hfb x hx)
  have hz := hdef.2 (fun x hx => (hspR x (List.mem_of_mem_drop hx)).1)
    (fun x hx => hfa x (List.mem_of_mem_take (List.mem_of_mem_drop hx))) σ
    (fun x hx => hσRes.of_subset (hspR x (List.mem_of_mem_drop hx)).2)
    (fun x hx => hσa x (List.mem_of_mem_take (List.mem_of_mem_drop hx)))
    (fun x hx => hwRA x (List.mem_of_mem_drop hx))
    (fun x hx => hwa x (List.mem_of_mem_take (List.mem_of_mem_drop hx)))
  have hlen1 := hdef.1
  rw [hargsEq] at hlen1 hz
  simp only [List.length_drop, List.length_map, List.length_take] at hlen1
  refine ⟨_, _, by rw [List.length_map]; exact (ConLeche.Expr.mkAppN_getApp _).symm,
    Or.inr (by omega), fun i hi hc hx => ?_⟩
  have hci : cnP + i < (piBody margs.length
      (cvj.type.instantiateLevelParams cvj.levelParams usj)).getAppArgs.length := by omega
  have hA : eval m.M φ σ₀ (pushList (margs.map (eval m.M φ σ ρ₀)) ρ₀)
      ((piBody margs.length
        (cvj.type.instantiateLevelParams cvj.levelParams usj)).getAppArgs.getD (cnP + i)
          default) =
      ((((piBody margs.length (cvj.type.instantiateLevelParams cvj.levelParams usj)).getAppArgs.map
        (·.instantiateList margs.reverse 0)).drop cnP).map (eval m.M φ σ ρ₀)).getD i empty := by
    rw [List.map_drop, getD_drop', getD_map_lt _ default _ (by simpa using hci),
      getD_map_lt _ default _ hci, hval _ (ConLeche.getD_mem hci)]
  have hX : ((args.take mI).map (eval m.M φ σ ρ₀)).getD (rP + i) empty =
      (((args.take mI).drop rP).map (eval m.M φ σ ρ₀)).getD i empty := by
    rw [List.map_drop, getD_drop']
  rw [hA] at hc ⊢
  rw [hX] at hx ⊢
  exact zip_cond_getD hz (by simp only [List.length_map, List.length_drop]; omega)
    (by simp only [List.length_map, List.length_drop, List.length_take]; omega) hc hx

/-- **The ι row at the rule's application**: the redex is the stored right-hand side applied to
the rule prefix and the constructor's fields.  `hjunk`: see the module docstring. -/
theorem Red.iota_app_sound {env : Env} (m : EnvModelS V env) {d : Nat} {e : Expr} {c : Name}
    {us : List Level} {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule}
    {major : Expr} {cj : Name} {usj : List Level} {cvj : ConstantVal}
    {cnP cnF : Nat} {cT : Name} {rl : RecRule} {residual : Expr}
    (hhead : e.getAppFn = .const c us)
    (hrec : env.find? c = some (.recInfo cv mI rP isK rules))
    (hlen : e.getAppArgs.length = mI + 1)
    (hus : us.length = cv.levelParams.length)
    (hmajor : RedSem m.M φ d (e.getAppArgs.getD mI (.bvar 0)) major)
    (hmhead : major.getAppFn = .const cj usj)
    (hctor : env.find? cj = some (.ctorInfo cvj cnP cnF cT))
    (hrule : rules.find? (fun r' => r'.ctor == cj) = some rl)
    (hmlen : major.getAppArgs.length = cnP + rl.nfields)
    {c3 : Bool}
    (hcase : IotaCaseSem env m.M φ isK cvj
      (ConLeche.recFireComparands rl cnP cv.levelParams us cvj.levelParams e.getAppArgs rP).1 c3)
    (hlv : c3 = true →
      Level.isEquivList usj
        (ConLeche.recFireComparands rl cnP cv.levelParams us cvj.levelParams
          e.getAppArgs rP).1 = some true)
    (hparams : c3 = true →
      DefEqListSem m.M φ d (major.getAppArgs.take cnP)
        (ConLeche.recFireComparands rl cnP cv.levelParams us cvj.levelParams
          e.getAppArgs rP).2)
    (hcertR : TeleAritySem m.M φ d (cv.type.instantiateLevelParams cv.levelParams us)
      e.getAppArgs)
    (hcertC : c3 = true →
      CertsFSem m.M φ d (cvj.type.instantiateLevelParams cvj.levelParams usj)
        major.getAppArgs)
    (hres : c3 = true → mI ≠ rP →
      ConLeche.piResidual (cvj.type.instantiateLevelParams cvj.levelParams usj)
        major.getAppArgs = some residual)
    (hidx : c3 = true → mI ≠ rP →
      DefEqListSem m.M φ d (residual.getAppArgs.drop cnP)
        ((e.getAppArgs.take mI).drop rP))
    (hjunk : ∀ vals : List Nat, vals.length ≠ cvj.levelParams.length → m.M cj vals = pt) :
    RedSem m.M φ d e
      (Expr.mkAppN (rl.rhs.instantiateLevelParams cv.levelParams us)
        (e.getAppArgs.take rP ++ major.getAppArgs.drop cnP)) := by
  intro hf
  have hrmem : rl ∈ rules := List.mem_of_find?_eq_some hrule
  have hrctor : rl.ctor = cj := by
    have := List.find?_some hrule
    simpa using this
  subst hrctor
  obtain ⟨hrPle, hlaw0, hextra, hfitL⟩ := m.laws.rec_rules φ c cv mI rP isK rules hrec rl hrmem
  obtain ⟨hwR, hpinsWD, hlaw⟩ := hlaw0 us hus
  obtain ⟨-, -, -, -, -, hrec'⟩ := m.wf.consts _ (ConLeche.Env.find?_mem hrec)
  obtain ⟨hRnf0, -, -, hRbd0, -⟩ := hrec' cv mI rP isK rules rfl rl hrmem
  have hRnf : (rl.rhs.instantiateLevelParams cv.levelParams us).hasFvar = false := by
    rw [ConLeche.Expr.hasFvar_instantiateLevelParams]; exact hRnf0
  have hRbd : (rl.rhs.instantiateLevelParams cv.levelParams us).looseBVarsBounded 0 = true := by
    rw [ConLeche.Expr.looseBVarsBounded_instantiateLevelParams]; exact hRbd0
  obtain ⟨hfR, hsubR, -⟩ := frame_closed (M := m.M) (φ := φ) (σ := σ₀) (d := d) hRnf hRbd
  -- the spines' frames; the major, prepared
  have hspE := Frame.spine hf
  have hmIlt : mI < e.getAppArgs.length := by omega
  have hslotMem : e.getAppArgs.getD mI (.bvar 0) ∈ e.getAppArgs := ConLeche.getD_mem hmIlt
  obtain ⟨hfslot, hsubslot⟩ := hspE _ hslotMem
  obtain ⟨hfmj, hsubmj, hmaj⟩ := hmajor hfslot
  have hspM := Frame.spine hfmj
  have hmemRed : ∀ x ∈ e.getAppArgs.take rP ++ major.getAppArgs.drop cnP,
      Frame d x ∧ LeavesSub x e := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hspE x (List.mem_of_mem_take hx)
    · obtain ⟨h1, h2⟩ := hspM x (List.mem_of_mem_drop hx)
      exact ⟨h1, LeavesSub.trans h2 (LeavesSub.trans hsubmj hsubslot)⟩
  refine ⟨Frame.mkAppN hfR (fun x hx => (hmemRed x hx).1), fun l hl => ?_,
    fun σ hσ hg hne => ?_⟩
  · rcases ConLeche.fvarLeaves_mkAppN hl with hl' | ⟨y, hy, hly⟩
    · exact hsubR e l hl'
    · exact (hmemRed y hy).2 l hly
  -- **per valuation**: the two spines' values
  have hae : e = Expr.mkAppN (.const c us) e.getAppArgs := by
    rw [← hhead]; exact (ConLeche.Expr.mkAppN_getApp e).symm
  have hme : major = Expr.mkAppN (.const rl.ctor usj) major.getAppArgs := by
    rw [← hmhead]; exact (ConLeche.Expr.mkAppN_getApp major).symm
  have hevE : eval m.M φ σ ρ₀ e =
      appList (m.M c (lv φ us)) (e.getAppArgs.map (eval m.M φ σ ρ₀)) := by
    have h := eval_mkAppN_appList (M := m.M) (φ := φ) (σ := σ) ρ₀ (.const c us) e.getAppArgs
    rw [← hae, eval_const] at h; exact h
  have hevM : eval m.M φ σ ρ₀ major =
      ctorApp m.M φ rl usj (major.getAppArgs.map (eval m.M φ σ ρ₀)) := by
    have h := eval_mkAppN_appList (M := m.M) (φ := φ) (σ := σ) ρ₀ (.const rl.ctor usj)
      major.getAppArgs
    rw [← hme, eval_const] at h; exact h
  have hg' := hg
  rw [hae, WD_mkAppN_iff] at hg'
  obtain ⟨-, hwargs, hspE'⟩ := hg'
  rw [eval_const] at hspE'
  have hσargs : ∀ x ∈ e.getAppArgs, FvarsOk m.M φ σ x := fun x hx => hσ.of_subset (hspE x hx).2
  have hσslot : FvarsOk m.M φ σ (e.getAppArgs.getD mI (.bvar 0)) := hσ.of_subset hsubslot
  have hwslot := hwargs _ hslotMem
  have hσmargs : ∀ x ∈ major.getAppArgs, FvarsOk m.M φ σ x := fun x hx =>
    (hσslot.of_subset hsubmj).of_subset (hspM x hx).2
  -- the recursor's fit (the arity check, the redex not the point)
  have hnfR : (cv.type.instantiateLevelParams cv.levelParams us).hasFvar = false :=
    (storedType_closed m.wf hrec us).1
  have hbdR : (cv.type.instantiateLevelParams cv.levelParams us).looseBVarsBounded 0 = true :=
    (storedType_closed m.wf hrec us).2
  obtain ⟨hfTR, -, hσTR⟩ := frame_closed (M := m.M) (φ := φ) (σ := σ) (d := d) hnfR hbdR
  obtain ⟨hwTR, hmemR⟩ := m.const_at hrec hus φ σ ρ₀
  obtain ⟨-, hfitR0⟩ := hcertR hfTR (fun x hx => (hspE x hx).1)
  have hfitR1 := (hfitR0 σ hσTR hσargs hwTR.1 hwargs _ hmemR hspE'
    (fun h => hne (by rw [hevE]; exact h))).1
  rw [evalTele_fvar_irrel σ σ₀ _ _ hnfR, hlen] at hfitR1
  have hsplit := congrArg (List.map (eval m.M φ σ ρ₀))
    (take_append_getD e.getAppArgs mI (.bvar 0) hlen)
  rw [List.map_append, List.map_cons, List.map_nil] at hsplit
  rw [hsplit] at hfitR1 hevE
  obtain ⟨xs0, hxs0⟩ : ∃ l, l = (e.getAppArgs.take mI).map (eval m.M φ σ ρ₀) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ v, v = eval m.M φ σ ρ₀ (e.getAppArgs.getD mI (.bvar 0)) := ⟨_, rfl⟩
  obtain ⟨ys, hys⟩ : ∃ l, l = major.getAppArgs.map (eval m.M φ σ ρ₀) := ⟨_, rfl⟩
  rw [← hxs0, ← ha] at hfitR1 hevE
  rw [← hys] at hevM
  have hxs0len : xs0.length = mI := by rw [hxs0, List.length_map, List.length_take]; omega
  have hylen : ys.length = cnP + rl.nfields := by rw [hys, List.length_map, hmlen]
  have hpre : xs0.take rP = (e.getAppArgs.take rP).map (eval m.M φ σ ρ₀) := by
    rw [hxs0, List.map_take, List.map_take, List.take_take, Nat.min_eq_left hrPle]
  have hdropY : ys.drop cnP = (major.getAppArgs.drop cnP).map (eval m.M φ σ ρ₀) := by
    rw [hys, List.map_drop]
  -- the reduct, from the law's equation and application clauses
  have hfinal : (∀ x ∈ major.getAppArgs.drop cnP, WellDenoted m.M φ σ ρ₀ x) →
      appList (m.M c (lv φ us)) (xs0 ++ [a]) =
        appList (evalS m.M φ (rl.rhs.instantiateLevelParams cv.levelParams us))
          (xs0.take rP ++ ys.drop cnP) →
      SpineOk (evalS m.M φ (rl.rhs.instantiateLevelParams cv.levelParams us))
          (xs0.take rP ++ ys.drop cnP) →
      WellDenoted m.M φ σ ρ₀ (Expr.mkAppN (rl.rhs.instantiateLevelParams cv.levelParams us)
          (e.getAppArgs.take rP ++ major.getAppArgs.drop cnP)) ∧
        eval m.M φ σ ρ₀ e = eval m.M φ σ ρ₀ (Expr.mkAppN
          (rl.rhs.instantiateLevelParams cv.levelParams us)
          (e.getAppArgs.take rP ++ major.getAppArgs.drop cnP)) := by
    intro hwd heq hsp
    rw [hpre, hdropY] at heq hsp
    refine ⟨(WD_mkAppN_iff _ _).mpr ⟨(WD_fvar_irrel hRnf σ σ₀ ρ₀).mpr hwR, fun x hx => ?_, ?_⟩,
      ?_⟩
    · rcases List.mem_append.mp hx with hx | hx
      · exact hwargs x (List.mem_of_mem_take hx)
      · exact hwd x hx
    · rw [List.map_append, eval_fvar_irrel hRnf σ σ₀]; exact hsp
    · rw [hevE, heq, eval_mkAppN_appList, List.map_append, eval_fvar_irrel hRnf σ σ₀]
  -- the ι facts at the recursor's levels
  obtain ⟨hK, hext⟩ := hextra us hus
  obtain ⟨hstrip0, hextNK⟩ := hext cvj cnP cnF cT hctor
  have hstrip : ((cvj.type.instantiateLevelParams cvj.levelParams usj).stripPis
      (cnP + rl.nfields)).isSome = true :=
    ConLeche.Expr.stripPis_instantiateLevelParams_isSome _ _ _ hstrip0
  have hnfC : (cvj.type.instantiateLevelParams cvj.levelParams usj).hasFvar = false :=
    (storedType_closed m.wf hctor usj).1
  have hbdC : (cvj.type.instantiateLevelParams cvj.levelParams usj).looseBVarsBounded 0 =
      true := (storedType_closed m.wf hctor usj).2
  by_cases hk : isK = true
  · -- **K**: the law at the recursor's own parameters; the major is not read
    obtain ⟨hnf0, hKlaw⟩ := hK hk
    obtain ⟨heqK, hspK⟩ := hKlaw xs0 a hxs0len hfitR1
    have hdrop : major.getAppArgs.drop cnP = [] :=
      List.drop_eq_nil_of_le (by rw [hmlen, hnf0]; omega)
    have hdrop' : ys.drop cnP = [] := by rw [hdropY, hdrop, List.map_nil]
    refine hfinal (by rw [hdrop]; simp) ?_ ?_
    · rw [hdrop', List.append_nil]; exact heqK
    · rw [hdrop', List.append_nil]; exact hspK
  have hk' : isK = false := by simpa using hk
  obtain ⟨hS, hT, hPU⟩ := hextNK hk'
  have hcmpE : (ConLeche.recFireComparands rl cnP cv.levelParams us cvj.levelParams
      e.getAppArgs rP).1 = cmpLevels rl cnP cv cvj rP us := by
    unfold cmpLevels ConLeche.recFireComparands
    cases rl.fire <;> rfl
  by_cases h2 : c3 = false
  · ---------------------------------------------------------------- case 2
    have hlic : FamNZS env m.M φ cvj (cmpLevels rl cnP cv cvj rP us) := by
      rw [← hcmpE]; exact hcase h2 hk'
    -- (S): the major is not the point, its reduction an equation
    have hapt : a ≠ pt := hS hlic xs0 a hxs0len hfitR1
    obtain ⟨hwM, heqA⟩ := hmaj σ hσslot hwslot (ha ▸ hapt)
    rw [hevM, ← ha] at heqA
    have hneY : ctorApp m.M φ rl usj ys ≠ pt := heqA ▸ hapt
    have hlenUj : usj.length = cvj.levelParams.length := by
      refine Classical.byContradiction fun hl => hneY ?_
      show appList _ _ = _
      rw [hjunk _ (by simpa using hl), appList_pt]
    have hwM' := hwM
    rw [hme, WD_mkAppN_iff] at hwM'
    obtain ⟨-, hwmargs, hspY⟩ := hwM'
    rw [eval_const, ← hys] at hspY
    obtain ⟨hwTC, hmemC⟩ := m.const_at hctor hlenUj φ σ ρ₀
    -- the constructor's spine fits its telescope
    have hstripY : ((cvj.type.instantiateLevelParams cvj.levelParams usj).stripPis
        ys.length).isSome = true := by rw [hylen]; exact hstrip
    have hfitC0 := (fit_of_spine ys hstripY hwTC.1 hmemC hspY hneY).1
    rw [evalTele_fvar_irrel σ σ₀ _ _ hnfC] at hfitC0
    -- (T): the fired application, read at the comparand levels; the law fires there
    obtain ⟨usj', ys', hlen', hψ', hyl', hdrop', hfitC', hspY', hval'⟩ :=
      hT hlic usj hlenUj xs0 ys hxs0len hylen (by rw [← heqA]; exact hfitR1) hfitC0 hspY hneY
    obtain ⟨heqLaw, hspLaw⟩ := hlaw cvj cnP cnF cT hctor usj' xs0 ys' hxs0len
      (by rw [hyl', hylen]) hlen' hψ' hspY' (fun hpt => absurd (hval' ▸ hpt) hneY)
      (by rw [hval', ← heqA]; exact hfitR1) hfitC'
      ⟨fun _ hpt => absurd (hval' ▸ hpt) hneY, fun _ _ _ hpt => absurd (hval' ▸ hpt) hneY⟩
    rw [hdrop'] at heqLaw hspLaw
    refine hfinal (fun x hx => hwmargs x (List.mem_of_mem_drop hx)) ?_ hspLaw
    rw [heqA, ← hval']; exact heqLaw
  ------------------------------------------------------------------ case 3
  have h3 : c3 = true := by simpa using h2
  have hlv3 := hlv h3
  rw [hcmpE] at hlv3
  have hψ : Level.substFn φ cvj.levelParams usj =
      Level.substFn φ cvj.levelParams (cmpLevels rl cnP cv cvj rP us) :=
    ConLeche.Level.substFn_congr (ConLeche.Level.isEquivList_sound hlv3 φ)
  have hlenUj : usj.length = cvj.levelParams.length := by
    rw [length_eq_of_isEquivList hlv3, cmpLevels, ConLeche.recFireComparands_fst_length]
    exact hfitL.1 cvj cnP cnF cT hctor
  obtain ⟨hP, hU⟩ := hPU usj hlenUj hψ
  obtain ⟨hwTC, hmemC⟩ := m.const_at hctor hlenUj φ σ ρ₀
  -- the constructor's certificate: its arguments graded, its spine fits
  obtain ⟨hfTC, -, hσTC⟩ := frame_closed (M := m.M) (φ := φ) (σ := σ) (d := d) hnfC hbdC
  obtain ⟨hwmargs, hpeel⟩ := hcertC h3 hfTC (fun x hx => (hspM x hx).1) σ hσTC hσmargs hwTC.1
  have hclM : ∀ x ∈ major.getAppArgs, x.looseBVarsBounded 0 = true :=
    fun x hx => (hspM x hx).1.2.1
  have hstripM : ((cvj.type.instantiateLevelParams cvj.levelParams usj).stripPis
      major.getAppArgs.length).isSome = true := by rw [hmlen]; exact hstrip
  have hfitCσ := fitsS_of_peelFit _ hclM hstripM hpeel
  obtain ⟨hwMaj, -⟩ := WD_mkAppN_of_fit _ hstripM hwTC.1 (by simp) hwmargs hmemC hfitCσ
  have hspY : SpineOk (m.M rl.ctor (lv φ usj)) ys := by
    have := ((WD_mkAppN_iff _ _).mp hwMaj).2.2
    rwa [eval_const, ← hys] at this
  have hfitC : FitsS (teleS m.M φ ys.length
      (cvj.type.instantiateLevelParams cvj.levelParams usj)) ys := by
    have h := hfitCσ
    rw [evalTele_fvar_irrel σ σ₀ _ _ hnfC] at h
    rw [hys, List.length_map]; exact h
  -- the major's value is the fired constructor application
  have heqA : a = ctorApp m.M φ rl usj ys := by
    by_cases hapt : a = pt
    · rw [hapt, hP xs0 a hxs0len hfitR1 hapt ys hfitC hylen hspY]
    · rw [ha, (hmaj σ hσslot hwslot (ha ▸ hapt)).2, hevM]
  have hfitR' : FitsS (teleS m.M φ (mI + 1) (cv.type.instantiateLevelParams cv.levelParams us))
      (xs0 ++ [ctorApp m.M φ rl usj ys]) := by rw [← heqA]; exact hfitR1
  -- the comparisons the step ran
  have hplain : RecRule.fire rl = .plain → ctorApp m.M φ rl usj ys = pt →
      ∀ i, i < cnP → i < mI → ys.getD i empty ≠ pt → xs0.getD i empty ≠ pt →
        ys.getD i empty = xs0.getD i empty := by
    intro hp _ i hi him hy hx
    have hdefP := hparams h3
    rw [show (ConLeche.recFireComparands rl cnP cv.levelParams us cvj.levelParams
        e.getAppArgs rP).2 = e.getAppArgs.take cnP by
      unfold ConLeche.recFireComparands; rw [hp]] at hdefP
    have hz := hdefP.2 (fun x hx => (hspM x (List.mem_of_mem_take hx)).1)
      (fun x hx => (hspE x (List.mem_of_mem_take hx)).1) σ
      (fun x hx => hσmargs x (List.mem_of_mem_take hx))
      (fun x hx => hσargs x (List.mem_of_mem_take hx))
      (fun x hx => hwmargs x (List.mem_of_mem_take hx))
      (fun x hx => hwargs x (List.mem_of_mem_take hx))
    have hyl : ys.getD i empty =
        ((major.getAppArgs.take cnP).map (eval m.M φ σ ρ₀)).getD i empty := by
      rw [hys, List.map_take, getD_take_lt _ hi]
    have hxl : xs0.getD i empty =
        ((e.getAppArgs.take cnP).map (eval m.M φ σ ρ₀)).getD i empty := by
      rw [hxs0, List.map_take, List.map_take, getD_take_lt _ him, getD_take_lt _ hi]
    rw [hyl] at hy ⊢
    rw [hxl] at hx ⊢
    exact zip_cond_getD hz (by simp only [List.length_map, List.length_take]; omega)
      (by simp only [List.length_map, List.length_take]; omega) hy hx
  have hnested : ∀ lvls pins, RecRule.fire rl = .nested lvls pins →
      ctorApp m.M φ rl usj ys = pt → ∀ i, i < cnP →
        ys.getD i empty ≠ pt → pinVal m.M φ cv us pins i (xs0.take rP) ≠ pt →
        ys.getD i empty = pinVal m.M φ cv us pins i (xs0.take rP) := by
    intro lvls pins hn _ i hi hy hx
    have hdefP := hparams h3
    rw [show (ConLeche.recFireComparands rl cnP cv.levelParams us cvj.levelParams
        e.getAppArgs rP).2 = pins.map (fun p => Expr.instSpine (e.getAppArgs.take rP) (rP - 1)
          (p.instantiateLevelParams cv.levelParams us)) by
      unfold ConLeche.recFireComparands; rw [hn]] at hdefP
    have hfitP : FitsS (teleS m.M φ rP (cv.type.instantiateLevelParams cv.levelParams us))
        ((e.getAppArgs.take rP).map (eval m.M φ σ ρ₀)) := by
      have h := fitsS_evalTele_take rP (mI + 1) ρ₀ (by omega) hfitR1
      rwa [List.take_append_of_le_length (by omega), hpre] at h
    rw [hpre] at hx ⊢
    rw [hys] at hy ⊢
    exact iota_nested m hrec hrmem hn hlen hrPle (by rw [hmlen]; omega)
      (fun x hx => (hspE x hx).1) hσargs hwargs (fun x hx => (hspM x hx).1) hσmargs hwmargs
      hfitP (hpinsWD lvls pins hn) hdefP i hi hy hx
  have hpinC : ctorApp m.M φ rl usj ys = pt →
      IotaIndexPinCS m.M φ (cvj.type.instantiateLevelParams cvj.levelParams usj) ys.length ys
        cnP mI rP xs0 := fun _ => by
    rw [hys, hxs0]
    exact iota_index m hctor hstripM hlen hrPle (fun x hx => (hspE x hx).1) hσargs hwargs
      (fun x hx => (hspM x hx).1) hσmargs hpeel (hres h3) (hidx h3)
  -- **(U)**, and the law fires
  have hpinU := hU xs0 ys hxs0len hylen hfitR' hfitC hspY hplain hnested hpinC
  obtain ⟨heqLaw, hspLaw⟩ := hlaw cvj cnP cnF cT hctor usj xs0 ys hxs0len hylen hlenUj hψ hspY
    hpinU hfitR' hfitC ⟨hplain, hnested⟩
  refine hfinal (fun x hx => hwmargs x (List.mem_of_mem_drop hx)) ?_ hspLaw
  rw [heqA]; exact heqLaw

/-- **The ι row**: the rule's application (`Red.iota_app_sound`) followed by its β steps
(`Red.betaSpine_sound`), the λs there by the record's `RuleWF`. -/
theorem Red.iota_sound {env : Env} (m : EnvModelS V env) {d : Nat} {e : Expr} {c : Name}
    {us : List Level} {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule}
    {major : Expr} {cj : Name} {usj : List Level} {cvj : ConstantVal}
    {cnP cnF : Nat} {cT : Name} {rl : RecRule} {residual : Expr}
    (hhead : e.getAppFn = .const c us)
    (hrec : env.find? c = some (.recInfo cv mI rP isK rules))
    (hlen : e.getAppArgs.length = mI + 1)
    (hus : us.length = cv.levelParams.length)
    (hmajor : RedSem m.M φ d (e.getAppArgs.getD mI (.bvar 0)) major)
    (hmhead : major.getAppFn = .const cj usj)
    (hctor : env.find? cj = some (.ctorInfo cvj cnP cnF cT))
    (hrule : rules.find? (fun r' => r'.ctor == cj) = some rl)
    (hmlen : major.getAppArgs.length = cnP + rl.nfields)
    {c3 : Bool}
    (hcase : IotaCaseSem env m.M φ isK cvj
      (ConLeche.recFireComparands rl cnP cv.levelParams us cvj.levelParams e.getAppArgs rP).1 c3)
    (hlv : c3 = true →
      Level.isEquivList usj
        (ConLeche.recFireComparands rl cnP cv.levelParams us cvj.levelParams
          e.getAppArgs rP).1 = some true)
    (hparams : c3 = true →
      DefEqListSem m.M φ d (major.getAppArgs.take cnP)
        (ConLeche.recFireComparands rl cnP cv.levelParams us cvj.levelParams
          e.getAppArgs rP).2)
    (hcertR : TeleAritySem m.M φ d (cv.type.instantiateLevelParams cv.levelParams us)
      e.getAppArgs)
    (hcertC : c3 = true →
      CertsFSem m.M φ d (cvj.type.instantiateLevelParams cvj.levelParams usj)
        major.getAppArgs)
    (hres : c3 = true → mI ≠ rP →
      ConLeche.piResidual (cvj.type.instantiateLevelParams cvj.levelParams usj)
        major.getAppArgs = some residual)
    (hidx : c3 = true → mI ≠ rP →
      DefEqListSem m.M φ d (residual.getAppArgs.drop cnP)
        ((e.getAppArgs.take mI).drop rP))
    (hjunk : ∀ vals : List Nat, vals.length ≠ cvj.levelParams.length → m.M cj vals = pt) :
    RedSem m.M φ d e
      (rl.iotaReduct cv.levelParams us rP
        (e.getAppArgs.take rP ++ major.getAppArgs.drop cnP)) := by
  obtain ⟨hrPle, hbinds⟩ := m.wf.rules _ (ConLeche.Env.find?_mem hrec) cv mI rP isK rules rfl
    rl (List.mem_of_find?_eq_some hrule)
  obtain ⟨⟨bs, b⟩, hs⟩ := Option.isSome_iff_exists.mp hbinds
  have hvl := ConLeche.iotaVals_length (args := e.getAppArgs) (margs := major.getAppArgs)
    (rP := rP) (cnP := cnP) (nf := rl.nfields) (by rw [hlen]; omega) hmlen
  have hsI : (rl.rhs.instantiateLevelParams cv.levelParams us).stripLams
      (e.getAppArgs.take rP ++ major.getAppArgs.drop cnP).length
      = some (bs.map (·.instantiateLevelParams cv.levelParams us),
          b.instantiateLevelParams cv.levelParams us) := by
    rw [hvl, ConLeche.stripLams_instantiateLevelParams, hs]; rfl
  refine Red.trans_sound (Red.iota_app_sound m hhead hrec hlen hus hmajor hmhead hctor hrule
    hmlen hcase hlv hparams hcertR hcertC hres hidx hjunk) ?_
  rw [RecRule.iotaReduct, ConLeche.Expr.lamBody_of_stripLams hs]
  exact Red.betaSpine_sound _ hsI

end ConLeche.Model.RulesS
