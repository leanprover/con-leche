module

public import ConLeche.Verify.Cached.LoopMajorC
public import ConLeche.Verify.Cached.LoopMarkC
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.Cached.LoopIotaC
import ConLeche.Verify.EnvBound
import Std.Data.HashMap.Lemmas
import ConLeche.Verify.InstSpine
import ConLeche.Verify.Deep
import ConLeche.Verify.Cached.LoopNatC

public section

/-!
# The rules of the specialised recursors and of the markers

Making a rule (`specRuleI`, `markRuleI`) keeps the invariant: what is stored reduces as the stored rule at the
prefix, or as the term that the marker stands for (`RuleOK`, `MarkRuleOK`).  Then the ι step of a specialised
recursor and δ inside `whnf`'s loop (`unfoldLoopI`), at a marker too.
-/

set_option experimental.vcgen true

namespace ConLeche.Cached

variable {lim : Nat}

open ConLeche Expr Std.WP
open scoped Lean.Order

variable {eager : Bool} {env : Env} {S : Array SpecRec} {d : Nat} {r₀ : CoreFnsC}

/-! ## Normalising a body -/

/-- What the normalisation of a body answers: `v` is the variable that is `Nat.succ`'s field. -/
structure BodyOK (lim : Nat) (eager : Bool) (env : Env) (v : Option Nat) (A : Nat → Prop) (e w : Expr)
    (s s' : CState) : Prop where
  step : LStep (.verified lim) eager env s s'
  ok : SpecOK s'.loops.specs w 0
  le : OpenLe (.verified lim) eager env v A (unspec s.loops.specs e) (unspec s'.loops.specs w)
  /-- a marker at the head was there -/
  mark : MarkHead s'.loops.specs w → MarkHead s.loops.specs e

theorem BodyOK.ltm {v : Option Nat} {A : Nat → Prop} {e w : Expr} {s s' : CState}
    (h : BodyOK lim eager env v A e w s s') (he : LTm s.loops.specs d e) : LTm s'.loops.specs d w :=
  ⟨h.ok, h.le.ws d he.ws⟩

theorem normBody_run (il : LSim lim eager env r₀) {v : Option Nat} {body w : Expr} {s s' : CState}
    (hs : CSOK (.verified lim) eager env s) (hh : HasSpecs s) (he : LTm s.loops.specs d body)
    (h : normBodyI (mkFEnv env) r₀ d v body s = .ok (w, s')) :
    BodyOK lim eager env v AnyArgs body w s s' := by
  have hE := hs.loops.lits hh
  rw [normBodyI.eq_def] at h
  obtain ⟨w₁, s₁, h₁, h⟩ := run_bind.mp h
  obtain ⟨w₂, s₂, h₂, h₃⟩ := run_bind.mp h
  obtain ⟨t₁, t₂, ht₁, hsp, hnv, hx, hfin⟩ := inBodyM_run hs h₁
  have he₁ : LTm t₁.loops.specs d body := by rw [hsp]; exact he
  obtain ⟨hr, hnm⟩ := il.rule ht₁ (by unfold HasSpecs; rw [hsp]; exact hh) he₁ hx
  obtain ⟨hst₁, hs₁⟩ := hfin hr.step.ok hr.step.le
  have hw₁ : LTm s₁.loops.specs d w₁ := by rw [hs₁]; exact hr.ltm he₁
  rw [mkFEnv_find_fun] at h₂ h₃
  obtain ⟨hst₂, hsame, hm₂⟩ := (specialise_run hE _).1 w₁ w₂ s₁ s₂ (Nat.le_refl _) hst₁.ok hw₁ h₂
  obtain ⟨hst₃, hsame₃, hm₃⟩ := markStored_run hE hst₂.ok hsame.ok h₃
  have hle := hr.memo.le
  rw [unspec_grow hr.step.le he₁.ok, hsp, hnv, ← hs₁] at hle
  exact ⟨hst₁.trans (hst₂.trans hst₃), hsame₃.ok, by rw [hsame₃.eq, hsame.eq]; exact hle, fun hm =>
    absurd (hm₂ (hm₃ hm)) (by rw [hs₁]; exact hnm)⟩

theorem BodyOK.refl {v : Option Nat} {A : Nat → Prop} {e : Expr} {s : CState}
    (hs : CSOK (.verified lim) eager env s) (he : SpecOK s.loops.specs e 0) : BodyOK lim eager env v A e e s s :=
  ⟨.refl hs, he, .refl _, id⟩

theorem normUnderLams₀_run (il : LSim lim eager env r₀) : ∀ (ex : Nat) (v : Option Nat) (e : Expr)
    {w : Expr} {s s' : CState}, CSOK (.verified lim) eager env s → HasSpecs s → LTm s.loops.specs d e →
    normUnderLamsI (mkFEnv env) r₀ d v 0 ex e s = .ok (w, s') →
    BodyOK lim eager env v (ex ≤ ·) e w s s'
  | 0, v, e, w, s, s', hs, hh, he, h => by
    rw [normUnderLamsI.eq_def] at h
    obtain ⟨rfl, rfl⟩ := run_pure.mp h
    exact .refl hs he.ok
  | ex + 1, v, e, w, s, s', hs, hh, he, h => by
    rw [normUnderLamsI.eq_def] at h
    cases e with
    | lam ty b =>
      simp only at h
      obtain ⟨b₁, s₁, h₁, h⟩ := run_bind.mp h
      obtain ⟨b₂, s₂, h₂, h⟩ := run_bind.mp h
      obtain ⟨rfl, rfl⟩ := run_pure.mp h
      have hws : WScoped d (.lam (unspec s.loops.specs ty) (unspec s.loops.specs b)) := he.ws
      simp only [WScoped] at hws
      have hb : LTm s.loops.specs d b := ⟨he.ok.2, hws.2⟩
      have hr₁ := normBody_run il hs hh hb h₁
      have hr₂ := normUnderLams₀_run il ex _ b₁ hr₁.step.ok (hr₁.step.hasSpecs hh) (hr₁.ltm hb) h₂
      have hst := hr₁.step.trans hr₂.step
      refine ⟨hst, ⟨he.ok.1.grow hst.le, hr₂.ok⟩, ?_, fun h => absurd h (not_markHead rfl)⟩
      show OpenLe _ _ _ _ _ (.lam (unspec s.loops.specs ty) (unspec s.loops.specs b))
        (.lam (unspec s₂.loops.specs ty) (unspec s₂.loops.specs b₂))
      rw [unspec_grow hst.le he.ok.1]
      exact .lam _ (OpenLe.trans (hr₁.le.weaken fun _ _ => trivial) hr₂.le)
    | _ => obtain ⟨rfl, rfl⟩ := run_pure.mp h; exact .refl hs he.ok

theorem closeLams_succ : ∀ (n : Nat) (w : Expr),
    closeLams (n + 1) w = .lam (.sort .zero) (closeLams n w)
  | 0, _ => rfl
  | n + 1, w => by
    show closeLams (n + 1) (.lam (.sort .zero) w) = _
    rw [closeLams_succ n]; rfl

/-- The λs over the parameters and the fields stay. -/
theorem normUnderLams_close {v : Option Nat} {ex : Nat} : ∀ (n : Nat) (w : Expr) {r : Expr}
    {s s' : CState},
    normUnderLamsI (mkFEnv env) r₀ d v n ex (closeLams n w) s = .ok (r, s') →
    ∃ w', normUnderLamsI (mkFEnv env) r₀ d v 0 ex w s = .ok (w', s') ∧
      r = closeLams n w'
  | 0, w, r, s, s', h => ⟨r, h, rfl⟩
  | n + 1, w, r, s, s', h => by
    rw [closeLams_succ, normUnderLamsI.eq_def] at h
    obtain ⟨b, s₁, h₁, h⟩ := run_bind.mp h
    obtain ⟨rfl, rfl⟩ := run_pure.mp h
    obtain ⟨w', h₂, rfl⟩ := normUnderLams_close n w h₁
    exact ⟨w', h₂, (closeLams_succ n w').symm⟩

/-! ## The rule of a specialised recursor -/

theorem instantiateLift_bvars {k : Nat} : ∀ (e : Expr) (c : Nat),
    e.looseBVarsBounded (c + k) = true → e.instantiateLift ((List.range k).map Expr.bvar) c = e := by
  intro e
  induction e with
  | bvar i =>
    intro c h
    simp only [looseBVarsBounded, decide_eq_true_eq] at h
    rw [instantiateLift]
    by_cases hi : i < c
    · rw [ite_eq_left hi]
    · rw [ite_eq_right hi, dite_eq_left (by simp; omega)]
      simp only [List.getElem_map, List.getElem_range, liftLooseBVars]
      rw [ite_eq_left (by omega), show i - c + c = i by omega]
  | app f a ih₁ ih₂ =>
    intro c h
    simp only [looseBVarsBounded, Bool.and_eq_true] at h
    simp only [instantiateLift, ih₁ c h.1, ih₂ c h.2]
  | lam t b ih₁ ih₂ | forallE t b ih₁ ih₂ =>
    intro c h
    simp only [looseBVarsBounded, Bool.and_eq_true] at h
    simp only [instantiateLift, ih₁ c h.1,
      ih₂ (c + 1) (by rw [show c + 1 + k = c + k + 1 by omega]; exact h.2)]
  | letE t v b ih₁ ih₂ ih₃ =>
    intro c h
    simp only [looseBVarsBounded, Bool.and_eq_true] at h
    simp only [instantiateLift, ih₁ c h.1.1, ih₂ c h.1.2,
      ih₃ (c + 1) (by rw [show c + 1 + k = c + k + 1 by omega]; exact h.2)]
  | proj sn i b ih =>
    intro c h
    simp only [looseBVarsBounded] at h
    simp only [instantiateLift, ih c h]
  | _ => intro c _; rfl

theorem foldl_app_params (k : Nat) (f : Expr) :
    (List.range k).foldl (fun f q => Expr.app f (.mkBvar (k - 1 - q))) f =
      mkAppN f ((List.range k).map Expr.bvar).reverse := by
  have h₁ : ∀ (l : List Nat) (f : Expr), l.foldl (fun f q => Expr.app f (.mkBvar (k - 1 - q))) f =
      mkAppN f (l.map fun q => .bvar (k - 1 - q)) := by
    intro l
    induction l with
    | nil => intro f; rfl
    | cons q l ih => intro f; rw [List.foldl_cons, ih, Expr.mkBvar_eq]; rfl
  rw [h₁]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp at h₁
    simp only [List.getElem_map, List.getElem_range, List.getElem_reverse, List.length_map,
      List.length_range]

theorem specRuleBody_run {i : Nat} {sr : SpecRec} {rl : RecRule} {b : Expr} {s s' : CState}
    (hs : CSOK (.verified lim) eager env s) (henv : EnvWF env) (hi : s.loops.specs[i]? = some sr) (hm : sr.mark = none)
    (hp : sr.projs = []) {cv : ConstantVal}
    (hc : env.find? sr.recN = some (.recInfo cv sr.mI sr.rP sr.isK sr.rules))
    (hrl : sr.rules.find? (fun r => r.ctor == rl.ctor) = some rl)
    (h : specRuleBodyM (mkFEnv env) i sr rl s = .ok (b, s')) :
    LStep (.verified lim) eager env s s' ∧ SpecOK s'.loops.specs b 0 ∧
      unspec s'.loops.specs b = rawRule s'.loops.specs sr cv.levelParams rl := by
  unfold specRuleBodyM at h
  obtain ⟨body, s₁, h₁, h⟩ := run_bind.mp h
  obtain ⟨rfl, rfl⟩ := run_pure.mp h
  obtain ⟨hf₁, rfl⟩ := run_spec (ruleBodyAtM_spec_of_find hs.tables hc hrl) h₁
  have hs₁ := hs.fill hf₁
  have hst : LStep (.verified lim) eager env s s₁ := .of_fill hs hf₁
  have hi₁ := hst.le i sr hi
  have hw := hs₁.loops.specs i sr hi₁ hm
  have hr := RuleClosed.of_mem henv hc (List.mem_of_find?_eq_some hrl)
  have hbw : WScoped 0 (rl.foldedBody sr.recN cv.levelParams sr.us sr.rP) :=
    WScoped.of_not_hasFvar (hr.folded_hasFvar ..)
  have hlen : ((List.range sr.k).map Expr.bvar).reverse.length = sr.k := by simp
  have hR := specConst_spine (as := ((List.range sr.k).map Expr.bvar).reverse) hi₁
    (by rw [hlen]; simp [SpecRec.need, hp]) (fun a ha => by
      obtain ⟨n, -, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ha); trivial)
  have hRu : unspec s₁.loops.specs (mkAppN (specConst i) ((List.range sr.k).map Expr.bvar).reverse) =
      sr.out := by
    rw [hR.2, List.map_reverse, List.map_map,
      show unspec s₁.loops.specs ∘ Expr.bvar = Expr.bvar from rfl, SpecRec.term]
    simp only [hp, List.isEmpty_nil, ↓reduceIte]
    rw [List.take_of_length_le (by simp), List.drop_of_length_le (by simp), List.reverse_reverse]
    exact instantiateLift_bvars _ 0 (by rw [Nat.zero_add]; exact hs₁.loops.outs i sr hi₁)
  rw [foldl_app_params, instantiateLiftC_spec]
  have hvok : ∀ v ∈ sr.pre.toList.reverse ++
      [mkAppN (specConst i) ((List.range sr.k).map Expr.bvar).reverse], SpecOK s₁.loops.specs v 0 := by
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact hw.ok v (List.mem_reverse.mp hv)
    · obtain rfl := List.mem_singleton.mp hv; exact hR.1
  refine ⟨hst, SpecOK.instantiateLift hvok _ (SpecOK_WScoped hbw 0), ?_⟩
  rw [unspec_instantiateLift hs₁.loops.outs hvok _ (SpecOK_WScoped hbw 0), unspec_WScoped hbw,
    List.map_append, List.map_reverse, List.map_singleton, hRu]
  unfold rawRule
  rw [hp]; rfl

/-- The prefix of `sr` is scoped at `d` where an application of it is. -/
theorem SpecWF.pre_ws {sr : SpecRec} (hw : SpecWF env S sr) {as : List Expr} (h : WScoped d (sr.term as)) :
    ∀ a ∈ sr.pre.toList.map (unspec S), WScoped d a := by
  have := (SpecRec.term_rest (P := WScoped d) (fun f args h => WScoped_mkAppN_iff.mp h)
    (fun ps e h => (foldl_proj_WScoped ps e).mp h) h).1
  have := WScoped_of_instantiateLift _ _ this
  rw [hw.out, WScoped_mkAppN_iff] at this
  exact this.2

theorem rawRule_WScoped (henv : EnvWF env) {sr : SpecRec} (hw : SpecWF env S sr) {cv : ConstantVal}
    (hc : env.find? sr.recN = some (.recInfo cv sr.mI sr.rP sr.isK sr.rules)) {rl : RecRule}
    (hrl : rl ∈ sr.rules) (hpre : ∀ a ∈ sr.pre.toList.map (unspec S), WScoped d a) :
    WScoped d (rawRule S sr cv.levelParams rl) := by
  have hr := RuleClosed.of_mem henv hc hrl
  unfold rawRule
  refine (projChain_WScoped _ _).mpr ((WScoped_instantiateLift (fun v hv => ?_) _ _).mpr
    (WScoped.of_not_hasFvar (hr.folded_hasFvar ..)))
  simp only [List.mem_append, List.mem_reverse, List.mem_singleton] at hv
  rcases hv with hv | rfl
  · exact hpre v hv
  · rw [hw.out]; exact WScoped_mkAppN_iff.mpr ⟨by simp [WScoped], hpre⟩

theorem LoopOK.insertRule {l : LoopState} (hl : LoopOK (.verified lim) eager env l) {i : Nat} {c : Name}
    {ex : Nat} {b : Expr} {sr : SpecRec} (hi : l.specs[i]? = some sr)
    (hb : sr.mark = none → RuleOK (.verified lim) eager env l.specs sr c ex b)
    (hm : ∀ body, sr.mark = some body → MarkRuleOK (.verified lim) eager env l.specs sr.k body ex b) :
    LoopOK (.verified lim) eager env { l with ruleC := l.ruleC.insert (i, c, ex) b } :=
  { hl with
    ruleC := fun i' c' ex' b' h => by
      simp only [Std.HashMap.getElem?_insert] at h
      split at h
      · rename_i heq
        have heq := eq_of_beq heq
        injection heq with h₁ h₂; injection h₂ with h₂ h₃
        subst h₁ h₂ h₃
        obtain rfl := Option.some.inj h
        exact ⟨sr, hi, hb, hm⟩
      · exact hl.ruleC i' c' ex' b' h }

/-- **Normalising a body and storing it**, where what is stored on the way may be stored (`hins`). -/
theorem normStore_run (il : LSim lim eager env r₀) {key : Nat × Name × Nat} {v : Option Nat} {n : Nat}
    {body b : Expr} {s s' : CState} (hs : CSOK (.verified lim) eager env s) (hh : HasSpecs s)
    (he : LTm s.loops.specs d body)
    (hins : ∀ {t : CState} {w : Expr}, BodyOK lim eager env v (key.2.2 ≤ ·) body w s t →
      LoopOK (.verified lim) eager env { t.loops with ruleC := t.loops.ruleC.insert key (closeLams n w) })
    (h : normRuleI (mkFEnv env) r₀ d key v n body s = .ok (b, s')) :
    ∃ w, b = closeLams n w ∧ BodyOK lim eager env v (key.2.2 ≤ ·) body w s s' := by
  rw [normRuleI.eq_def] at h
  obtain ⟨u, s₁, h₁, h⟩ := run_bind.mp h
  obtain ⟨w, s₂, h₂, h⟩ := run_bind.mp h
  obtain ⟨b', s₃, h₃, h⟩ := run_bind.mp h
  obtain ⟨u', s₄, h₄, h⟩ := run_bind.mp h
  obtain ⟨rfl, rfl⟩ := run_pure.mp h
  obtain rfl := run_modifyLoops.mp h₁
  obtain rfl := run_modifyLoops.mp h₄
  have hr₁ := normBody_run il (hs.setLoops (hins (.refl hs he.ok))) hh he h₂
  obtain ⟨w', h₅, rfl⟩ := normUnderLams_close _ _ h₃
  have hr₂ := normUnderLams₀_run il _ _ w hr₁.step.ok (hr₁.step.hasSpecs hh) (hr₁.ltm he) h₅
  have hst : LStep (.verified lim) eager env s s₃ := ⟨hr₂.step.ok, hr₁.step.le.trans hr₂.step.le, fun hh =>
    (hr₂.step.nv (hr₁.step.hasSpecs hh)).trans (hr₁.step.nv hh)⟩
  have hle₁ : OpenLe (.verified lim) eager env v (key.2.2 ≤ ·) _ _ := hr₁.le.weaken fun _ _ => trivial
  have hB : BodyOK lim eager env v (key.2.2 ≤ ·) body w' s s₃ := by
    exact ⟨hst, hr₂.ok, hle₁.trans hr₂.le, fun hm => hr₁.mark (hr₂.mark hm)⟩
  exact ⟨w', rfl, ⟨hst.ok.setLoops (hins hB), hst.le, hst.nv⟩, hB.ok, hB.le, hB.mark⟩

/-- **Normalising and storing a rule** of a specialised recursor. -/
theorem normRule_run (il : LSim lim eager env r₀) {i : Nat} {sr : SpecRec} {rl : RecRule} {ex : Nat}
    {body b : Expr} {s s' : CState} (hs : CSOK (.verified lim) eager env s) (hh : HasSpecs s)
    (hi : s.loops.specs[i]? = some sr) (hm : sr.mark = none) {cv : ConstantVal}
    (hc : env.find? sr.recN = some (.recInfo cv sr.mI sr.rP sr.isK sr.rules))
    (hrl : sr.rules.find? (fun r => r.ctor == rl.ctor) = some rl) (he : LTm s.loops.specs d body)
    (hraw : OpenLe (.verified lim) eager env (sr.natVar (mkFEnv env) rl) (ex ≤ ·)
      (rawRule s.loops.specs sr cv.levelParams rl) (unspec s.loops.specs body))
    (h : normRuleI (mkFEnv env) r₀ d (i, rl.ctor, ex) (sr.natVar (mkFEnv env) rl)
      (sr.k + rl.nfields) body s = .ok (b, s')) :
    LStep (.verified lim) eager env s s' ∧ RuleOK (.verified lim) eager env s'.loops.specs sr rl.ctor ex b := by
  have rule : ∀ {t : CState} {w : Expr}, BodyOK lim eager env (sr.natVar (mkFEnv env) rl) (ex ≤ ·) body w s t →
      RuleOK (.verified lim) eager env t.loops.specs sr rl.ctor ex (closeLams (sr.k + rl.nfields) w) := fun hB =>
    ⟨cv, rl, _, hc, hrl, rfl, hB.ok, by
      rw [rawRule_grow hB.step.le (hs.loops.specs i sr hi hm)]; exact hraw.trans hB.le⟩
  obtain ⟨w, rfl, hB⟩ := normStore_run il hs hh he (fun hB =>
    hB.step.ok.loops.insertRule (hB.step.le i sr hi) (fun _ => rule hB) fun _ h => by rw [hm] at h; exact nomatch h) h
  exact ⟨hB.step, rule hB⟩

theorem specRuleRoot_run (henv : EnvWF env) (il : LSim lim eager env r₀) {i : Nat} {sr : SpecRec}
    {rl : RecRule} {ex : Nat} {b : Expr} {s s' : CState} (hs : CSOK (.verified lim) eager env s) (hh : HasSpecs s)
    (hi : s.loops.specs[i]? = some sr) (hm : sr.mark = none) (hp : sr.projs = [])
    (hrl : sr.rules.find? (fun r => r.ctor == rl.ctor) = some rl)
    (hpre : ∀ a ∈ sr.pre.toList.map (unspec s.loops.specs), WScoped d a)
    (h : specRuleRootI (mkFEnv env) r₀ d i sr rl ex s = .ok (b, s')) :
    LStep (.verified lim) eager env s s' ∧ RuleOK (.verified lim) eager env s'.loops.specs sr rl.ctor ex b := by
  rw [specRuleRootI.eq_def] at h
  replace h := run_get_bind.mp h
  cases hC : s.loops.ruleC[(i, rl.ctor, ex)]? with
  | some b' =>
    simp only [hC] at h
    obtain ⟨rfl, rfl⟩ := run_pure.mp h
    obtain ⟨sr', hi', hR⟩ := hs.loops.ruleC _ _ _ _ hC
    rw [hi] at hi'; obtain rfl := Option.some.inj hi'
    exact ⟨.refl hs, hR.1 hm⟩
  | none =>
    simp only [hC] at h
    obtain ⟨body, s₁, h₁, h⟩ := run_bind.mp h
    obtain ⟨cv, hc, -, -⟩ := (hs.loops.specs i sr hi hm).stored
    obtain ⟨hst, hok, hu⟩ := specRuleBody_run hs henv hi hm hp hc hrl h₁
    have hw₁ := hst.ok.loops.specs i sr (hst.le i sr hi) hm
    obtain ⟨hst₂, hR⟩ := normRule_run il hst.ok (hst.hasSpecs hh) (hst.le i sr hi) hm hc hrl
      ⟨hok, by
        rw [hu]
        refine rawRule_WScoped henv hw₁ hc (List.mem_of_find?_eq_some hrl) ?_
        rw [unspec_map_grow hst.le (hs.loops.specs i sr hi hm).ok]; exact hpre⟩
      (by rw [hu]; exact .refl _) h
    exact ⟨hst.trans hst₂, hR⟩

theorem _root_.ConLeche.OpenLe.projs (hE : LoopEnv env) {nv : Option Nat} : ∀ (ps : List (Name × Nat))
    {t q : Expr}, OpenLe (.verified lim) eager env nv AnyArgs t q →
      OpenLe (.verified lim) eager env nv AnyArgs (projChain ps t) (projChain ps q)
  | [], _, _, h => h
  | p :: ps, _, _, h => ConLeche.OpenLe.projs hE ps
      (.projArg rfl hE (h.weaken fun _ _ => trivial) p.1 p.2)

theorem projChain_unspec : ∀ (ps : List (Name × Nat)) {e : Expr}, SpecOK S e 0 →
    SpecOK S (projChain ps e) 0 ∧ unspec S (projChain ps e) = projChain ps (unspec S e)
  | [], _, h => ⟨h, rfl⟩
  | p :: ps, e, h => projChain_unspec ps (e := .proj p.1 p.2 e) h

/-- **The normalised rule of a specialised recursor.** -/
theorem normSpecRule_run (henv : EnvWF env) (il : LSim lim eager env r₀) {i : Nat} {sr : SpecRec}
    {rl : RecRule} {ex : Nat} {b : Expr} {s s' : CState} (hs : CSOK (.verified lim) eager env s) (hh : HasSpecs s)
    (hi : s.loops.specs[i]? = some sr) (hm : sr.mark = none) (hrl : sr.rules.find? (fun r => r.ctor == rl.ctor) = some rl)
    (hpre : ∀ a ∈ sr.pre.toList.map (unspec s.loops.specs), WScoped d a)
    (h : normSpecRuleI (mkFEnv env) r₀ d i sr rl ex s = .ok (b, s')) :
    LStep (.verified lim) eager env s s' ∧ RuleOK (.verified lim) eager env s'.loops.specs sr rl.ctor ex b := by
  have hE := hs.loops.lits hh
  have hw := hs.loops.specs i sr hi hm
  obtain ⟨root, hroot, hreq⟩ := hw.root
  rw [normSpecRuleI.eq_def] at h
  replace h := run_get_bind.mp h
  simp only [hroot] at h
  cases hp : sr.projs with
  | nil => simp only [hp] at h; exact specRuleRoot_run henv il hs hh hi hm hp hrl hpre h
  | cons p ps =>
    simp only [hp] at h
    replace h := run_get_bind.mp h
    cases hC : s.loops.ruleC[(i, rl.ctor, ex)]? with
    | some b' =>
      simp only [hC] at h
      obtain ⟨rfl, rfl⟩ := run_pure.mp h
      obtain ⟨sr', hi', hR⟩ := hs.loops.ruleC _ _ _ _ hC
      rw [hi] at hi'; obtain rfl := Option.some.inj hi'
      exact ⟨.refl hs, hR.1 hm⟩
    | none =>
      simp only [hC] at h
      obtain ⟨b₀, s₁, h₁, h⟩ := run_bind.mp h
      obtain ⟨hst, cv, rl', w, hc, hrl', rfl, hok, hle⟩ := specRuleRoot_run henv il hs hh hroot
        (by rw [hreq]; exact hm) (by rw [hreq]) (by rw [hreq]; exact hrl) (by rw [hreq]; exact hpre) h₁
      subst hreq
      simp only at hc hrl' hok hle h
      obtain rfl : rl' = rl := by rw [hrl] at hrl'; exact (Option.some.inj hrl').symm
      have hlb : (closeLams (sr.k + rl'.nfields) w).lamBody (sr.k + rl'.nfields) = w := by
        have := lamBody_closeLams (sr.k + rl'.nfields) w 0
        have h0 : w.lamBody 0 = w := by cases w <;> rfl
        rwa [Nat.add_zero, h0] at this
      rw [hlb] at h
      obtain ⟨hok', hu'⟩ := projChain_unspec sr.projs hok
      have hraw : OpenLe (.verified lim) eager env (sr.natVar (mkFEnv env) rl') AnyArgs
          (rawRule s₁.loops.specs sr cv.levelParams rl')
          (unspec s₁.loops.specs (projChain sr.projs w)) := by
        rw [hu']
        exact .projs hE sr.projs (hle.weaken fun _ _ => Nat.zero_le _)
      have hw₁ := hst.ok.loops.specs i sr (hst.le i sr hi) hm
      have hc' : env.find? sr.recN = some (.recInfo cv sr.mI sr.rP sr.isK sr.rules) := hc
      have hpre₁ : ∀ a ∈ sr.pre.toList.map (unspec s₁.loops.specs), WScoped d a := by
        rw [unspec_map_grow hst.le hw.ok]; exact hpre
      rw [← hp] at h
      obtain ⟨hst₂, hR⟩ := normRule_run (body := projChain sr.projs w) il hst.ok (hst.hasSpecs hh)
        (hst.le i sr hi) hm hc' hrl ⟨hok', hraw.ws d (rawRule_WScoped henv hw₁ hc'
          (List.mem_of_find?_eq_some hrl) hpre₁)⟩ (hraw.weaken fun _ _ => trivial) h
      exact ⟨hst.trans hst₂, hR⟩

/-- **The rule as it is stored**, at the prefix. -/
theorem rawRule_run (henv : EnvWF env) {i : Nat} {sr : SpecRec}
    {rl : RecRule} {ex : Nat} {body : Expr} {s s' : CState} (hs : CSOK (.verified lim) eager env s) (hh : HasSpecs s)
    (hi : s.loops.specs[i]? = some sr) (hm : sr.mark = none) (hrl : sr.rules.find? (fun r => r.ctor == rl.ctor) = some rl)
    (h : specRuleBodyM (mkFEnv env) sr.root sr rl s = .ok (body, s')) :
    LStep (.verified lim) eager env s s' ∧ RuleOK (.verified lim) eager env s'.loops.specs sr rl.ctor ex
      (closeLams (sr.k + rl.nfields) (projChain sr.projs body)) := by
  have hE := hs.loops.lits hh
  obtain ⟨root, hroot, hreq⟩ := (hs.loops.specs i sr hi hm).root
  obtain ⟨cv, hc, -, -⟩ := (hs.loops.specs i sr hi hm).stored
  subst hreq
  obtain ⟨hst, hok, hu⟩ := specRuleBody_run hs henv hroot hm rfl (cv := cv) (by exact hc) (by exact hrl) h
  obtain ⟨hok', hu'⟩ := projChain_unspec sr.projs hok
  refine ⟨hst, cv, rl, _, hc, hrl, rfl, hok', ?_⟩
  rw [hu', hu]
  exact (ConLeche.OpenLe.projs hE sr.projs (.refl _)).weaken fun _ _ => trivial

/-- **The rule of a specialised recursor.** -/
theorem specRule_run (henv : EnvWF env) (il : LSim lim eager env r₀) {i : Nat} {sr : SpecRec}
    {rl : RecRule} {ex : Nat} {b : Expr} {s s' : CState} (hs : CSOK (.verified lim) eager env s) (hh : HasSpecs s)
    (hi : s.loops.specs[i]? = some sr) (hm : sr.mark = none) (hrl : sr.rules.find? (fun r => r.ctor == rl.ctor) = some rl)
    (hpre : ∀ a ∈ sr.pre.toList.map (unspec s.loops.specs), WScoped d a)
    (h : specRuleI (mkFEnv env) r₀ d i sr rl ex s = .ok (b, s')) :
    LStep (.verified lim) eager env s s' ∧ RuleOK (.verified lim) eager env s'.loops.specs sr rl.ctor ex b := by
  rw [specRuleI.eq_def] at h
  replace h := run_get_bind.mp h
  cases hC : s.loops.ruleC[(i, rl.ctor, ex)]? with
  | some b' =>
    simp only [hC] at h
    obtain ⟨rfl, rfl⟩ := run_pure.mp h
    obtain ⟨sr', hi', hR⟩ := hs.loops.ruleC _ _ _ _ hC
    rw [hi] at hi'; obtain rfl := Option.some.inj hi'
    exact ⟨.refl hs, hR.1 hm⟩
  | none =>
    simp only [hC] at h
    split at h
    · exact normSpecRule_run henv il hs hh hi hm hrl hpre h
    · obtain ⟨body, s₁, h₁, h⟩ := run_bind.mp h
      obtain ⟨_, s₂, h₂, h⟩ := run_bind.mp h
      obtain ⟨rfl, rfl⟩ := run_pure.mp h
      obtain ⟨hst, hR⟩ := rawRule_run henv hs hh hi hm hrl h₁
      obtain ⟨hst₂, heq⟩ := markFiredM_run hst.ok h₂
      exact ⟨hst.trans hst₂, by rw [heq]; exact hR⟩

/-! ## Firing -/

theorem mkAppRange_size (f : Expr) (A : Array Expr) (i : Nat) :
    mkAppRange f A i A.size = mkAppN f (A.toList.drop i) := by
  rw [mkAppRange_eq, List.take_of_length_le (by simp)]

theorem closeLams_unspec : ∀ (n : Nat) {w : Expr}, SpecOK S w 0 → SpecOK S (closeLams n w) 0 ∧
    unspec S (closeLams n w) = closeLams n (unspec S w)
  | 0, _, h => ⟨h, rfl⟩
  | n + 1, w, h => closeLams_unspec n (w := .lam (.sort .zero) w) ⟨trivial, h⟩

theorem nameIsC_beq (c n : Name) : nameIsC c n = (c == n) := by
  rw [nameIsC_eq]; by_cases h : c = n <;> simp [h]

theorem getAppArgsArr_const (c : Name) (us : List Level) : getAppArgsArr (.const c us) = #[] :=
  Array.ext' (by simp [getAppArgsArr_toList, getAppArgs])

theorem getAppArgsArr_const_app (c : Name) (us : List Level) (a : Expr) :
    getAppArgsArr (.app (.const c us) a) = #[a] :=
  Array.ext' (by simp [getAppArgsArr_toList, getAppArgs])

/-- What the rule found at a major premise says: it is the rule of the constructor at the head of the
premise, whose record the environment has. -/
theorem ruleAtMajor_some {sr : SpecRec} (hw : SpecWF env S sr) {m : Expr} {rl : RecRule}
    {margs : Array Expr} (h : ruleAtMajor sr m = some (rl, margs)) :
    ∃ cj usj cvj nF T, (MajorView.ctor m cj usj cvj sr.nP nF T).OK env ∧
      sr.rules.find? (fun r' => r'.ctor == cj) = some rl ∧ margs = getAppArgsArr m ∧
      m.getAppArgs.length = sr.nP + rl.nfields ∧
      (cj != natSuccName || m.isNatSuccApp && rl.nfields == 1) = true := by
  simp only [ruleAtMajor, nameIsC_beq] at h
  split at h
  · rename_i cj usj hf
    split at h
    · rename_i rl' hrl
      split at h
      · rename_i hg
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        obtain ⟨cvj, nF, T, hcj, -⟩ := hw.noCert _ (List.mem_of_find?_eq_some hrl)
        have hc : rl'.ctor = cj := by simpa using List.find?_some hrl
        rw [hc] at hcj
        exact ⟨cj, usj, cvj, nF, T, ⟨hf, hcj⟩, hrl, rfl, by rw [← getAppArgsArr_size]; exact hg.1, hg.2⟩
      · exact nomatch h
    · exact nomatch h
  · exact nomatch h

theorem ruleAtNat_eq {sr : SpecRec} (h : sr.isNat = isNatRules sr.nP sr.rules) (n : Nat) :
    ruleAtNat sr n = ruleAtMajor sr (natLitToConstructor n) := by
  have hne : (natZeroName == natSuccName) = false := by decide
  have key : sr.isNat = true → ∃ rz rs rest, sr.rules = rz :: rs :: rest ∧ rz.ctor = natZeroName ∧
      rs.ctor = natSuccName ∧ sr.nP = 0 ∧ rz.nfields = 0 ∧ rs.nfields = 1 := by
    intro hn
    rw [h] at hn
    unfold isNatRules at hn
    split at hn
    · rename_i rz rs rest hr
      simp only [nameIsC_beq, Bool.and_eq_true, beq_iff_eq] at hn
      obtain ⟨⟨⟨⟨hz, hs⟩, hP⟩, hfz⟩, hfs⟩ := hn
      exact ⟨rz, rs, rest, hr, hz, hs, hP, hfz, hfs⟩
    · exact nomatch hn
  cases hn : sr.isNat with
  | false => simp [ruleAtNat, hn]
  | true =>
    obtain ⟨rz, rs, rest, hr, hz, hs, hP, hfz, hfs⟩ := key hn
    cases n with
    | zero =>
      simp [ruleAtNat, hn, ruleAtMajor, natLitToConstructor, getAppFn, nameIsC_beq, hr, hz, hP, hfz,
        hne, getAppArgsArr_const]
    | succ k =>
      simp [ruleAtNat, hn, ruleAtMajor, natLitToConstructor, getAppFn, nameIsC_beq, hr, hz, hs, hP,
        hfs, hne, isNatSuccApp, getAppArgsArr_const_app]

/-- The rule at an answer is the one at its constructor form, which is no applied truth value. -/
theorem ruleAtAnswer_some {sr : SpecRec} (hsr : sr.isNat = isNatRules sr.nP sr.rules) {w : Expr} {x : RecRule × Array Expr}
    (h : ruleAtAnswer (mkFEnv env) sr w = some x) :
    isAppliedLit w = false ∧ ruleAtMajor sr (litToCtorIfNat env w) = some x := by
  unfold ruleAtAnswer at h
  split at h
  · rename_i n
    split at h
    · rename_i hn
      refine ⟨rfl, ?_⟩
      rw [ruleAtNat_eq hsr] at h
      unfold litToCtorIfNat
      rw [ite_eq_left (by rwa [mkFEnv_natLit] at hn)]; exact h
    · exact nomatch h
  · rename_i hl
    rw [litToCtor_id fun k hk => hl k hk]
    split at h
    · rename_i rl margs hr
      split at h
      · rename_i hg
        refine ⟨?_, by rw [hr]; exact h⟩
        rcases (Bool.or_eq_true _ _).mp hg with he | he
        · have hm : margs = getAppArgsArr w := by
            simp only [ruleAtMajor] at hr
            split at hr
            · split at hr
              · split at hr
                · exact (Prod.mk.inj (Option.some.inj hr)).2.symm
                · exact nomatch hr
              · exact nomatch hr
            · exact nomatch hr
          have : (getAppArgsArr w).toList = [] := by
            rw [← hm]; simpa [Array.isEmpty_iff] using he
          rw [getAppArgsArr_toList] at this
          cases w with
          | app f a => simp [getAppArgs] at this
          | _ => rfl
        · simpa using he
      · exact nomatch h
    · exact nomatch h

/-- Two rules: the major premise is head-normalised first. -/
theorem majorFirst_two {rules : List RecRule} (h : twoRules rules = true) :
    majorFirst env rules = true := by
  match rules with
  | _ :: _ :: _ => rfl

/-- **The rule that a specialised recursor fires at `major`**: the one of `m`, the major premise
prepared. -/
theorem loopRule_run (henv : EnvWF env) (ih : SSimCSound (.verified lim) eager env r₀) (il : LSim lim eager env r₀)
    {sr : SpecRec} {major : Expr} {o : Option (RecRule × Array Expr)} {s s' : CState}
    (hs : CSOK (.verified lim) eager env s) (hh : HasSpecs s) (hw : SpecWF env s.loops.specs sr)
    (he : LTm s.loops.specs d major)
    (h : loopRuleI .verified (mkFEnv env) r₀ d sr major s = .ok (o, s')) :
    LStep (.verified lim) eager env s s' ∧ ∀ rl margs, o = some (rl, margs) → ∃ m,
      ruleAtMajor sr m = some (rl, margs) ∧ SpecOK s'.loops.specs m 0 ∧
      PrepLe lim eager env s.loops.natVar sr.recN sr.isK sr.rules (unspec s.loops.specs major)
        (unspec s'.loops.specs m) := by
  rw [loopRuleI.eq_def] at h
  split at h
  · rename_i hg
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hg
    obtain ⟨⟨hk, htwo⟩, hop⟩ := hg
    have hf : majorFirst env sr.rules = true := majorFirst_two htwo
    have hE := hs.loops.lits hh
    have hcl : (unspec s.loops.specs major).looseBVarsBounded 0 = true :=
      unspec_bounded hs.loops.outs he.ok (isOpen_false.mp hop)
    cases hx : (if major.isNatSuccApp = true then none else ruleAtMajor sr major) with
    | some x =>
      -- a constructor application already
      simp only [hx] at h
      obtain ⟨rfl, rfl⟩ := run_pure.mp h
      refine ⟨.refl hs, ?_⟩
      rintro rl margs ⟨⟩
      split at hx
      · exact nomatch hx
      rename_i hns
      obtain ⟨cj, usj, cvj, nF, T, hOK, -⟩ := ruleAtMajor_some hw hx
      have hu := hOK.unspec he.ok
      have hns' := hu.2.trans (Bool.not_eq_true _ ▸ hns)
      refine ⟨major, hx, he.ok, .of_closed henv hcl he.ws ?_ fun _ _ t ht => ?_⟩
      · rw [hk]; exact (prepareMajor_steps (majorToCtor_of_ctor hu.1)).1 hu.1 hns'
      · rw [ht] at hns'; simp [isNatSuccApp] at hns'
    | none =>
      -- its head normal form
      simp only [hx] at h
      obtain ⟨w, s₁, h₁, h₀⟩ := run_bind.mp h
      obtain ⟨hwr, hfin, -⟩ := il.inn hs hh he h₁
      obtain ⟨u, s₂, h₂, h₃⟩ := run_bind.mp h₀
      obtain ⟨hs₂, hnw⟩ := run_spec (refuseBigMajorM_spec (cfg := .verified lim) (eager := eager)
        (env := env) hwr.step.ok w False.elim) h₂
      obtain rfl := hs₂.symm
      obtain ⟨rfl, rfl⟩ := run_pure.mp h₃
      refine ⟨hwr.step, fun rl margs hr => ?_⟩
      obtain ⟨hna, hr⟩ := ruleAtAnswer_some hw.isNat hr
      refine ⟨_, hr, ?_⟩
      obtain ⟨cj, usj, cvj, nF, T, hOK, -⟩ := ruleAtMajor_some hw hr
      have ha : isWhnfAnswer (mkFEnv env) w = true := by
        by_cases hl : ∃ k, w = .lit (.natVal k)
        · obtain ⟨k, rfl⟩ := hl; rfl
        · rw [litToCtor_id fun k hk => hl ⟨k, hk⟩] at hOK
          simp only [isWhnfAnswer, hna, hOK.1, mkFEnv_find_fun, hOK.2, Bool.not_false, Bool.and_self]
      obtain ⟨hn, hgd⟩ := isWhnfAnswer_good hwr.memo.val ha
      have hle := hwr.memo.le
      rw [unspec_grow hwr.step.le he.ok] at hle
      have hx : whnf (.verified lim) eager env d (unspec s.loops.specs major) = .ok (unspec s₁.loops.specs w) :=
        hle.exact rfl hE (A := (· = 0)) rfl hcl he.ws
          (whnf_answer hE hwr.memo.val ha (hfin (.inl hop)) (hwr.ltm he).ws) hgd
      obtain ⟨hlit, hokl⟩ := litToCtor_unspec (env := env) hwr.memo.val hn
      -- the conversion of the unfolded answer is within the limit too
      have hnx : natMajorToCtor (.verified lim) env (unspec s₁.loops.specs w) =
          .ok (litToCtorIfNat env (unspec s₁.loops.specs w)) := by
        by_cases hl : ∃ k, w = .lit (.natVal k)
        · obtain ⟨k, rfl⟩ := hl; exact hnw
        · rw [litToCtor_id fun k hk => hl ⟨k, hk⟩] at hOK hokl
          have hcu := (hOK.unspec hokl).1
          rw [natMajorToCtor_of_ctor hcu, litToCtorIfNat_of_ctor hcu]
      refine ⟨hokl, .of_closed henv hcl he.ws ?_ fun _ _ t ht => ?_⟩
      · rw [hk, ← hlit]
        exact prepareMajor_first hE hf hx (by rw [hlit]; exact (hOK.unspec hokl).1) hnx
      · rw [← hlit] at ht
        exact .of_lit hE hx (fun k hk hst => natMajorToCtor_bound hst (hk ▸ hnx)) ht
  · -- prepared as the recursor's own
    obtain ⟨v, s₁, h₁, h⟩ := run_bind.mp h
    obtain ⟨hst, hv⟩ := prepareInLoop_run henv ih il hs hh he h₁
    cases v with
    | stuck => obtain ⟨rfl, rfl⟩ := run_pure.mp h; exact ⟨hst, fun _ _ h => nomatch h⟩
    | ctor m =>
      obtain ⟨rfl, rfl⟩ := run_pure.mp h
      exact ⟨hst, fun rl margs hr => ⟨m, hr, hv.2⟩⟩

/-- **The redex of a specialised recursor fires** the rule found for its major premise `major`. -/
theorem specRedex (henv : EnvWF env) {i : Nat} {sr : SpecRec} {args : Array Expr} {s s₁ : CState}
    (hs : CSOK (.verified lim) eager env s) (hh : HasSpecs s) (hi : s.loops.specs[i]? = some sr) (hm : sr.mark = none)
    (hpos : sr.majorPos < args.size) (hst₁ : LStep (.verified lim) eager env s s₁) {rl : RecRule}
    {margs : Array Expr} {major : Expr} (hr : ruleAtMajor sr major = some (rl, margs))
    (hmok : SpecOK s₁.loops.specs major 0)
    (hP : PrepLe lim eager env s.loops.natVar sr.recN sr.isK sr.rules
      (unspec s.loops.specs (spineArg args sr.majorPos)) (unspec s₁.loops.specs major)) {cv : ConstantVal}
    (hc : env.find? sr.recN = some (.recInfo cv sr.mI sr.rP sr.isK sr.rules)) :
    RawFire (.verified lim) eager env s.loops.natVar (sr.natVar (mkFEnv env) rl) (sr.k + rl.nfields)
      (sr.term (args.toList.map (unspec s.loops.specs))) (rawRule s₁.loops.specs sr cv.levelParams rl)
      ((args.toList.map (unspec s.loops.specs)).take sr.k ++
        (unspec s₁.loops.specs major).getAppArgs.drop sr.nP)
      ((args.toList.map (unspec s.loops.specs)).drop (sr.majorPos + 1)) := by
  have hE := hs.loops.lits hh
  have hw := hs.loops.specs i sr hi hm
  have hfull := hs.loops.fulls i sr hi
  have hwa : ∀ {d}, WScoped d (sr.term (args.toList.map (unspec s.loops.specs))) →
      ∀ a ∈ args.toList, WScoped d (unspec s.loops.specs a) := fun h a ha =>
    SpecRec.term_WScoped hfull h _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
  have hba : ∀ {k}, (sr.term (args.toList.map (unspec s.loops.specs))).looseBVarsBounded k = true →
      ∀ a ∈ args.toList, (unspec s.loops.specs a).looseBVarsBounded k = true := fun h a ha =>
    SpecRec.term_args_bounded hfull h _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
  have hposl : sr.majorPos < args.toList.length := by simpa using hpos
  have hmajq : spineArg args sr.majorPos = args.toList[sr.majorPos] := by
    unfold spineArg
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hpos]; simp
  have hmaj : spineArg args sr.majorPos ∈ args.toList := by rw [hmajq]; exact List.getElem_mem _
  obtain ⟨cj, usj, cvj, cnF, T, ⟨hmf, hcj⟩, hrl, rfl, hml, hsu⟩ := ruleAtMajor_some hw hr
  have hctor : rl.ctor = cj := by simpa using List.find?_some hrl
  have hw₁ := hst₁.ok.loops.specs i sr (hst₁.le i sr hi) hm
  have hum := unspec_const hmok hmf
  have hgd : (args.toList.map (unspec s.loops.specs)).getD sr.majorPos (.bvar 0) =
      unspec s.loops.specs (spineArg args sr.majorPos) := by
    rw [hmajq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hposl]; rfl
  refine rawFire (S := s₁.loops.specs) (nv' := sr.natVar (mkFEnv env) rl) henv hE hw₁ hc
    (cj := cj) (usj := usj) (by simpa using hposl) ?_ (fun d hd => ⟨fun a ha => ?_, hP.ws d (hwa hd _ hmaj)⟩)
    (fun k hk => ⟨fun a ha => ?_, hP.bd k (hba hk _ hmaj)⟩) hum.1 hcj hrl
    (by rw [hum.2, List.length_map]; exact hml) ?_
  · intro d σ hσ hd hb
    rw [hgd]
    exact hP.prep d σ hσ (hwa hd _ hmaj) (hba hb _ hmaj)
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha; exact hwa hd x hx
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha; exact hba hk x hx
  · -- the field of `Nat.succ`
    intro d σ hσ hd hb j a hj ha
    unfold SpecRec.natVar ruleNatVar at hj
    split at hj
    · rename_i hcond
      obtain rfl := Option.some.inj hj
      simp only [Bool.and_eq_true, Bool.not_eq_true', headNormalisedFirst_eq] at hcond
      obtain ⟨⟨hk, hf⟩, hsn⟩ := hcond
      have hsn := eq_of_beq hsn
      rw [hctor] at hsn
      simp only [hsn, bne_self_eq_false, Bool.false_or, Bool.and_eq_true] at hsu
      obtain ⟨hs₁, hnf⟩ := hsu
      have hnf := eq_of_beq hnf
      obtain ⟨t, rfl⟩ := isNatSuccApp_iff.mp hs₁
      have hcn : sr.nP = 0 := by simp [getAppArgs] at hml; omega
      have hut : unspec s₁.loops.specs (.app (.const natSuccName []) t) =
          .app (.const natSuccName []) (unspec s₁.loops.specs t) := unspec_app (by trivial)
      rw [hut, hcn] at ha
      simp only [getAppArgs, List.nil_append, List.drop_zero, List.reverse_append,
        List.reverse_singleton, List.singleton_append, List.getElem?_cons_zero, Option.some.injEq] at ha
      subst ha
      exact hP.succ hk hf _ hut d σ hσ (hwa hd _ hmaj) (hba hb _ hmaj)
    · exact nomatch hj

/-- **The ι step of a specialised recursor.** -/
theorem specIota_run (henv : EnvWF env) (ih : SSimCSound (.verified lim) eager env r₀) (il : LSim lim eager env r₀)
    {i : Nat} {sr : SpecRec} {args : Array Expr} {o : Option Expr} {s s' : CState}
    (hs : CSOK (.verified lim) eager env s) (hh : HasSpecs s) (hi : s.loops.specs[i]? = some sr) (hm : sr.mark = none)
    (hargs : ∀ a ∈ args.toList, SpecOK s.loops.specs a 0)
    (hterm : WScoped d (sr.term (args.toList.map (unspec s.loops.specs))))
    (h : specIotaI .verified (mkFEnv env) r₀ d i args s = .ok (o, s')) :
    LStep (.verified lim) eager env s s' ∧ ∀ r, o = some r → SpecOK s'.loops.specs r 0 ∧
      OpenStep (.verified lim) eager env s.loops.natVar AnyArgs
        (sr.term (args.toList.map (unspec s.loops.specs))) (unspec s'.loops.specs r) := by
  have hE := hs.loops.lits hh
  have hw := hs.loops.specs i sr hi hm
  have hfull := hs.loops.fulls i sr hi
  obtain ⟨cv, hc, -, -⟩ := hw.stored
  have hwa : ∀ {d}, WScoped d (sr.term (args.toList.map (unspec s.loops.specs))) →
      ∀ a ∈ args.toList, WScoped d (unspec s.loops.specs a) := fun h a ha =>
    SpecRec.term_WScoped hfull h _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
  have hba : ∀ {k}, (sr.term (args.toList.map (unspec s.loops.specs))).looseBVarsBounded k = true →
      ∀ a ∈ args.toList, (unspec s.loops.specs a).looseBVarsBounded k = true := fun h a ha =>
    SpecRec.term_args_bounded hfull h _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
  rw [specIotaI.eq_def] at h
  replace h := run_get_bind.mp h
  simp only [hi] at h
  split at h
  rotate_left
  · obtain ⟨rfl, rfl⟩ := run_pure.mp h; exact ⟨.refl hs, fun _ h => nomatch h⟩
  rename_i hpos
  replace hpos : sr.majorPos < args.size := by simpa [hm] using hpos
  have hposl : sr.majorPos < args.toList.length := by simpa using hpos
  have hmajq : spineArg args sr.majorPos = args.toList[sr.majorPos] := by
    unfold spineArg
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hpos]; simp
  have hmaj : spineArg args sr.majorPos ∈ args.toList := by rw [hmajq]; exact List.getElem_mem _
  obtain ⟨v, s₁, h₁, h⟩ := run_bind.mp h
  obtain ⟨hst₁, hv⟩ := loopRule_run henv ih il hs hh hw ⟨hargs _ hmaj, hwa hterm _ hmaj⟩ h₁
  cases v with
  | none => obtain ⟨rfl, rfl⟩ := run_pure.mp h; exact ⟨hst₁, fun _ h => nomatch h⟩
  | some x =>
  obtain ⟨rl, margs⟩ := x
  obtain ⟨major, hr, hmok, hP⟩ := hv rl margs rfl
  obtain ⟨cj, usj, cvj, cnF, T, ⟨hmf, hcj⟩, hrl, rfl, hml, hsu⟩ := ruleAtMajor_some hw hr
  have hctor : rl.ctor = cj := by simpa using List.find?_some hrl
  obtain ⟨b, s₂, h₂, h⟩ := run_bind.mp h
  obtain ⟨rfl, rfl⟩ := run_pure.mp h
  have hw₁ := hst₁.ok.loops.specs i sr (hst₁.le i sr hi) hm
  obtain ⟨hst₂, cv', rl', w, hc', hrl', rfl, hwok, hle⟩ := specRule_run henv il hst₁.ok (hst₁.hasSpecs hh)
    (hst₁.le i sr hi) hm (by rw [hctor]; exact hrl)
    (by rw [unspec_map_grow hst₁.le hw.ok]; exact hw.pre_ws hterm) h₂
  obtain rfl : cv' = cv := by rw [hc] at hc'; injection Option.some.inj hc' with h; exact h.symm
  obtain rfl : rl' = rl := by rw [hctor, hrl] at hrl'; exact (Option.some.inj hrl').symm
  have hst := hst₁.trans hst₂
  have hw₂ := hst.ok.loops.specs i sr (hst.le i sr hi) hm
  have hum := unspec_const hmok hmf
  have hmargs := (SpecOK.head hmok (by rw [hmf]; rfl)).2
  have hkm : sr.k ≤ sr.majorPos := by unfold SpecRec.majorPos; omega
  -- the reduct, as a list spine
  have hspine : mkAppRange (mkAppRange (mkAppRange (closeLams (sr.k + rl'.nfields) w) args 0 sr.k)
      (getAppArgsArr major) sr.nP (getAppArgsArr major).size) args (sr.majorPos + 1) args.size =
      mkAppN (closeLams (sr.k + rl'.nfields) w)
        ((args.toList.take sr.k ++ major.getAppArgs.drop sr.nP) ++ args.toList.drop (sr.majorPos + 1)) := by
    rw [mkAppRange_size, mkAppRange_size, mkAppRange_eq, ← mkAppN_append, ← mkAppN_append,
      getAppArgsArr_toList, List.drop_zero, List.append_assoc]
  rw [hspine]
  have hcl := closeLams_unspec (sr.k + rl'.nfields) hwok
  refine ⟨hst, ?_⟩
  rintro r ⟨⟩
  have hspok : ∀ a ∈ (args.toList.take sr.k ++ major.getAppArgs.drop sr.nP) ++
      args.toList.drop (sr.majorPos + 1), SpecOK s₂.loops.specs a 0 := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · rcases List.mem_append.mp ha with ha | ha
      · exact (hargs a (List.mem_of_mem_take ha)).grow hst.le
      · exact (hmargs a (List.mem_of_mem_drop ha)).grow hst₂.le
    · exact (hargs a (List.mem_of_mem_drop ha)).grow hst.le
  refine ⟨SpecOK_mkAppN.mpr ⟨hcl.1.mono (Nat.zero_le _), hspok⟩, ?_⟩
  rw [unspec_mkAppN hcl.1, hcl.2]
  have hmap : ((args.toList.take sr.k ++ major.getAppArgs.drop sr.nP) ++
      args.toList.drop (sr.majorPos + 1)).map (unspec s₂.loops.specs) =
      ((args.toList.map (unspec s.loops.specs)).take sr.k ++
        (unspec s₁.loops.specs major).getAppArgs.drop sr.nP) ++
        (args.toList.map (unspec s.loops.specs)).drop (sr.majorPos + 1) := by
    rw [List.map_append, List.map_append, hum.2, ← List.map_take, ← List.map_drop, ← List.map_drop,
      unspec_map_grow hst.le fun a ha => hargs a (List.mem_of_mem_take ha),
      unspec_map_grow hst.le fun a ha => hargs a (List.mem_of_mem_drop ha),
      unspec_map_grow hst₂.le fun a ha => hmargs a (List.mem_of_mem_drop ha)]
  rw [hmap]
  have hR := specRedex henv hs hh hi hm hpos hst₁ hr hmok hP hc
  rw [← rawRule_grow hst₂.le hw₁] at hR
  exact hR.fire hle (by simp)

/-- A marker has no ι step. -/
theorem specIota_mark {i : Nat} {sr : SpecRec} {args : Array Expr} {s : CState} (hi : s.loops.specs[i]? = some sr)
    (hm : sr.mark ≠ none) : specIotaI .verified (mkFEnv env) r₀ d i args s = .ok (none, s) := by
  rw [specIotaI.eq_def]
  show (match s.loops.specs[i]? with | none => _ | some sr => _ : CheckCM (Option Expr)) s = _
  simp only [hi]
  rw [ite_eq_right (by cases h : sr.mark with | none => exact absurd h hm | some _ => simp)]
  rfl

/-- What an ι step of the loop answers for `e`: a term to go on with. -/
@[expose] def ContOK (lim : Nat) (eager : Bool) (env : Env) (e : Expr) (o : Option Expr) (s s' : CState) : Prop :=
  LStep (.verified lim) eager env s s' ∧ ∀ r, o = some r → SpecOK s'.loops.specs r 0 ∧
    OpenStep (.verified lim) eager env s.loops.natVar AnyArgs (unspec s.loops.specs e) (unspec s'.loops.specs r)

theorem ContOK.none {e : Expr} {s s' : CState} (h : LStep (.verified lim) eager env s s') :
    ContOK lim eager env e none s s' := ⟨h, fun _ h => nomatch h⟩

theorem specStep_run (henv : EnvWF env) (ih : SSimCSound (.verified lim) eager env r₀) (il : LSim lim eager env r₀)
    {e : Expr} {o : Option Expr} {s s' : CState} (hs : CSOK (.verified lim) eager env s)
    (he : LTm s.loops.specs d e)
    (h : specStepI .verified (mkFEnv env) r₀ d e s = .ok (o, s')) : ContOK lim eager env e o s s' := by
  rw [specStepI.eq_def] at h
  cases hn : specNum? e.getAppFn with
  | none => simp only [hn] at h; obtain ⟨rfl, rfl⟩ := run_pure.mp h; exact .none (.refl hs)
  | some i =>
    simp only [hn] at h
    obtain ⟨sr, hi, -, hargs⟩ := he.ok.spine hn
    have hh : HasSpecs s := fun h => by rw [h] at hi; exact nomatch hi
    by_cases hm : sr.mark = none
    rotate_left
    · rw [specIota_mark hi hm] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h); exact .none (.refl hs)
    have hu := unspec_spec_spine hn hi
    have hw := he.ws
    rw [hu] at hw
    unfold ContOK
    rw [hu]
    have := specIota_run henv ih il hs hh hi hm (args := getAppArgsArr e)
      (by rw [getAppArgsArr_toList]; exact hargs) (by rw [getAppArgsArr_toList]; exact hw) h
    rwa [getAppArgsArr_toList] at this

theorem loopIota_args {c : Name} {us : List Level} {args : Array Expr} {s : CState}
    (hs : CSOK (.verified lim) eager env s) (he : LTm s.loops.specs d (mkAppN (.const c us) args.toList)) :
    ∀ a ∈ args.toList, LTm s.loops.specs d a := by
  have := he.args hs.loops.fulls
  rw [getAppArgs_mkAppN] at this; simpa [getAppArgs] using this

/-- The recursor of a second round is there already. -/
theorem loopIota_hit {c : Name} {us : List Level} {cv : ConstantVal} {mI rP : Nat} {isK : Bool}
    {rules : List RecRule} {args : Array Expr} {pn : List Expr} {i : Nat} {s : CState}
    (hs : CSOK (.verified lim) eager env s) (hc : env.find? c = some (.recInfo cv mI rP isK rules))
    (hpn : rP ≤ mI → pn = args.toList.take rP) (hix : s.loops.specIx[(mkAppN (.const c us) pn, 0)]? = some i) :
    ∃ sr, s.loops.specs[i]? = some sr ∧ sr.mark = none ∧ sr.projs = [] ∧ HasSpecs s ∧ sr.mI = mI ∧
      sr.term ((args.toList.map (unspec s.loops.specs)).drop rP) =
        unspec s.loops.specs (mkAppN (.const c us) args.toList) := by
  have hue : unspec s.loops.specs (mkAppN (.const c us) args.toList) =
      mkAppN (.const c us) (args.toList.map (unspec s.loops.specs)) := unspec_mkAppN (by trivial) _
  obtain ⟨sr, hi, hm, hp, hk0, hok, hout⟩ := hs.loops.specIx _ _ _ hix
  have hh : HasSpecs s := fun h => by rw [h] at hi; exact nomatch hi
  -- the hit is a recursor specialised to a prefix of `c`
  have hw := hs.loops.specs i sr hi hm
  obtain ⟨hmI, hrP⟩ : sr.mI = mI ∧ sr.rP = rP := by
    obtain ⟨cv', hc', -, -⟩ := hw.stored
    have h₁ := hw.out
    rw [hout, unspec_mkAppN (by trivial)] at h₁
    obtain ⟨hcn, -, -⟩ := mkAppN_const_inj h₁
    rw [← hcn, hc] at hc'
    injection Option.some.inj hc' with _ h₂ h₃
    exact ⟨h₂.symm, h₃.symm⟩
  refine ⟨sr, hi, hm, hp, hh, hmI, ?_⟩
  obtain rfl : pn = args.toList.take rP := hpn (by rw [← hmI, ← hrP]; exact hw.le)
  rw [hue, SpecRec.term]
  simp only [hp, List.isEmpty_nil, ↓reduceIte, hk0, List.take_zero, List.reverse_nil, List.drop_zero]
  have hbd := hs.loops.outs i sr hi
  rw [hk0] at hbd
  rw [instantiateLift_eq_self hbd, hout, unspec_mkAppN (by trivial), ← mkAppN_append, List.map_take,
    List.take_append_drop]
  rfl

/-- The recursor of a second round is new. -/
theorem loopIota_new {c : Name} {us : List Level} {cv : ConstantVal} {mI rP : Nat} {isK : Bool}
    {rules : List RecRule} (hc : env.find? c = some (.recInfo cv mI rP isK rules)) {args : Array Expr}
    (hk : mI + 1 ≤ args.size) {i : Nat} {ps : List Nat} {s s₁ : CState}
    (hs : CSOK (.verified lim) eager env s) (he : LTm s.loops.specs d (mkAppN (.const c us) args.toList))
    (hg : ¬ ((s.loops.specs.isEmpty && !litOpsOk (mkFEnv env).find?) ||
        !specialisable (mkFEnv env).find? cv us mI rP isK rules) = true)
    (h₁ : getSpecM c us mI rP isK rules (ctorParams (mkFEnv env).find? rules) (args.extract 0 rP) s =
      .ok ((i, ps), s₁)) :
    LStep (.verified lim) eager env s s₁ ∧ LoopEnv env ∧ ∃ sr, s₁.loops.specs[i]? = some sr ∧ sr.mark = none ∧
      sr.projs = [] ∧ sr.mI = mI ∧
      sr.term (ps.map Expr.bvar ++ (args.toList.map (unspec s₁.loops.specs)).drop rP) =
        unspec s.loops.specs (mkAppN (.const c us) args.toList) := by
  have hargs := loopIota_args hs he
  have hue : unspec s.loops.specs (mkAppN (.const c us) args.toList) =
      mkAppN (.const c us) (args.toList.map (unspec s.loops.specs)) := unspec_mkAppN (by trivial) _
  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, not_and,
    mkFEnv_find_fun] at hg
  obtain ⟨hlit, hsp⟩ := hg
  have hfacts := specialisable_facts hc hsp
  have hE : LoopEnv env := by
    by_cases hh : s.loops.specs = #[]
    · exact litOpsOk_env (by simpa using hlit (by simp [hh]))
    · exact hs.loops.lits hh
  have hle := hfacts.le
  have hpl : (args.extract 0 rP).toList = args.toList.take rP := by simp
  simp only [mkFEnv_find_fun] at h₁
  obtain ⟨hst, sr, hsr⟩ := getSpecM_run (d := d) hs hE hfacts (by simp; omega)
    (fun a ha => (hargs a (by rw [hpl] at ha; exact List.mem_of_mem_take ha)).ok)
    (fun a ha => (hargs a (by rw [hpl] at ha; exact List.mem_of_mem_take ha)).ws) h₁
  have hmapg : (args.toList.map (unspec s₁.loops.specs)) = args.toList.map (unspec s.loops.specs) :=
    unspec_map_grow hst.le fun a ha => (hargs a ha).ok
  have hk' : sr.k = (ps.map Expr.bvar).length := by rw [List.length_map]; exact hsr.k_eq
  refine ⟨hst, hE, sr, hsr.get, hsr.isRec, hsr.projs, hsr.mI_eq, ?_⟩
  rw [hue, SpecRec.term, hmapg]
  have hout := hsr.out
  simp only [hsr.projs, List.isEmpty_nil, ↓reduceIte, hk', List.take_left' rfl, List.drop_left' rfl] at hout ⊢
  rw [hout, hpl, unspec_map_grow hst.le fun a ha => (hargs a (List.mem_of_mem_take ha)).ok,
    ← mkAppN_append, List.map_take, List.take_append_drop]

/-- The parameters of a new recursor are variables here. -/
theorem loopIota_params {sr : SpecRec} {ps : List Nat} {rs : Array Expr} {t : Expr}
    (h : sr.term (ps.map Expr.bvar ++ rs.toList.map (unspec S)) = t) :
    ((∀ a ∈ rs.toList, SpecOK S a 0) → ∀ a ∈ ((ps.map Expr.mkBvar).toArray ++ rs).toList, SpecOK S a 0) ∧
      sr.term (((ps.map Expr.mkBvar).toArray ++ rs).toList.map (unspec S)) = t := by
  have hmk : ps.map Expr.mkBvar = ps.map Expr.bvar := List.map_congr_left fun _ _ => Expr.mkBvar_eq _
  have hal : ((ps.map Expr.mkBvar).toArray ++ rs).toList = ps.map Expr.bvar ++ rs.toList := by simp [hmk]
  rw [hal]
  refine ⟨fun hrs a ha => ?_, ?_⟩
  · rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨n, -, rfl⟩ := List.mem_map.mp ha; trivial
    · exact hrs a ha
  · have hbv : (ps.map Expr.bvar).map (unspec S) = ps.map Expr.bvar := by
      rw [List.map_map]; exact List.map_congr_left fun _ _ => rfl
    rw [List.map_append, hbv]; exact h

/-- **The second round of a loop.** -/
theorem loopIota_run (henv : EnvWF env) (ih : SSimCSound (.verified lim) eager env r₀) (il : LSim lim eager env r₀)
    {c : Name} {us : List Level} {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule}
    (hc : env.find? c = some (.recInfo cv mI rP isK rules)) {args : Array Expr}
    (hk : mI + 1 ≤ args.size) {o : Option Expr} {s s' : CState} (hs : CSOK (.verified lim) eager env s)
    (hh : HasSpecs s ∨ isOpen (mkAppN (.const c us) args.toList) = false)
    (he : LTm s.loops.specs d (mkAppN (.const c us) args.toList)) {pn : List Expr}
    (hpn : rP ≤ mI → pn = args.toList.take rP)
    (h : loopIotaI .verified (mkFEnv env) r₀ d c us cv mI rP isK rules
      (mkAppN (.const c us) (args.toList.take (mI + 1))) (mkAppN (.const c us) pn) args s =
        .ok (o, s')) :
    ContOK lim eager env (mkAppN (.const c us) args.toList) o s s' ∧ (¬ HasSpecs s' → o = none ∧ s = s') := by
  have hargs := loopIota_args hs he
  rw [loopIotaI.eq_def] at h
  replace h := run_get_bind.mp h
  simp only at h
  cases hix : s.loops.specIx[(mkAppN (.const c us) pn, 0)]? with
  | some i =>
    simp only [hix] at h
    obtain ⟨sr, hi, hm, -, hh, -, hterm⟩ := loopIota_hit hs hc hpn hix
    obtain ⟨rs, s₁, h₁, h⟩ := run_bind.mp h
    rw [mkFEnv_find_fun] at h₁
    obtain ⟨hst, hrs, heq⟩ := markEntry_run (hs.loops.lits hh) hs (fun a ha => (hargs a ha).ok) h₁
    rw [← heq] at hterm
    have := specIota_run henv ih il hst.ok (hst.hasSpecs hh) (hst.le i sr hi) hm hrs (by rw [hterm]; exact he.ws) h
    rw [hterm, hst.nv hh] at this
    exact ⟨⟨hst.trans this.1, this.2⟩, fun hn => absurd (this.1.hasSpecs (hst.hasSpecs hh)) hn⟩
  | none =>
    simp only [hix] at h
    cases hhyp : s.loops.hyps[mkAppN (.const c us) (args.toList.take (mI + 1))]? with
    | none =>
      simp only [hhyp] at h
      obtain ⟨rfl, rfl⟩ := run_pure.mp h; exact ⟨.none (.refl hs), fun _ => ⟨rfl, rfl⟩⟩
    | some cj =>
    simp only [hhyp] at h
    split at h
    · obtain ⟨rfl, rfl⟩ := run_pure.mp h; exact ⟨.none (.refl hs), fun _ => ⟨rfl, rfl⟩⟩
    rename_i hg
    obtain ⟨⟨i, ps⟩, s₀, h₀, h⟩ := run_bind.mp h
    obtain ⟨_, s₁, h₁, h⟩ := run_bind.mp h
    obtain ⟨hst, hE, sr, hsr, hm, -, -, hterm⟩ := loopIota_new hc hk hs he hg h₀
    obtain ⟨hstr, heq⟩ := markFiredM_run hst.ok h₁
    rw [← heq] at hsr hterm
    replace hst := hst.trans hstr
    obtain ⟨rs, s₂, h₂, h⟩ := run_bind.mp h
    rw [mkFEnv_find_fun] at h₂
    obtain ⟨hst₂, hrs, heq₂⟩ := markEntry_run hE hst.ok (fun a ha => ((hargs a ha).grow hst.le).ok) h₂
    have hh₁ : HasSpecs s₁ := fun h => by rw [h] at hsr; exact nomatch hsr
    rw [← heq₂] at hterm
    obtain ⟨hal, hterm⟩ := loopIota_params hterm
    have := specIota_run henv ih il hst₂.ok (hst₂.hasSpecs hh₁) (hst₂.le i sr hsr) hm (hal hrs)
      (by rw [hterm]; exact he.ws) h
    rw [hterm] at this
    replace hst := hst.trans hst₂
    replace hh₁ := hst₂.hasSpecs hh₁
    refine ⟨⟨hst.trans this.1, fun r hr => ⟨(this.2 r hr).1, ?_⟩⟩, fun hn => absurd (this.1.hasSpecs hh₁) hn⟩
    have hle := (this.2 r hr).2
    rcases hh with hh | hop
    · rwa [hst.nv hh] at hle
    · exact hle.nv_closed (he.closed hs.loops hop)

/-! ## δ -/

/-- What the stored value of a definition is. -/
theorem constVal_closed (henv : EnvWF env) {n : Name} {cv : ConstantVal} {v : Expr} {h : ReducibilityHint}
    (hn : env.find? n = some (.defnInfo cv v h)) (us : List Level) :
    (v.instantiateLevelParams cv.levelParams us).looseBVarsBounded 0 = true ∧
      ∀ d, WScoped d (v.instantiateLevelParams cv.levelParams us) := by
  obtain ⟨h₁, h₂⟩ := unfoldDefinition_value_wf henv hn us
  exact ⟨h₂, fun _ => WScoped.of_not_hasFvar h₁⟩

theorem unfoldDefinition_unspec (henv : EnvWF env) {e r : Expr} (h : SpecOK S e 0)
    (hr : unfoldDefinition env e = some r) :
    unfoldDefinition env (unspec S e) = some (unspec S r) ∧ SpecOK S r 0 := by
  unfold unfoldDefinition at hr
  split at hr
  · rename_i n us hf
    split at hr
    · rename_i cv v hint hn
      split at hr
      · rename_i hl
        obtain rfl := Option.some.inj hr
        have hw := (constVal_closed henv hn us).2 0
        have hv := SpecOK_WScoped (S := S) hw 0
        have hu := unspec_const h hf
        refine ⟨?_, SpecOK_mkAppN.mpr ⟨hv.mono (Nat.zero_le _), (h.head (by rw [hf]; rfl)).2⟩⟩
        rw [unspec_mkAppN hv, unspec_WScoped hw]
        unfold unfoldDefinition
        simp only [hu.1, hn, hl, ↓reduceIte, hu.2]
      · exact nomatch hr
    · exact nomatch hr
  · exact nomatch hr

/-- Unfolding keeps leading λs. -/
theorem _root_.ConLeche.HasLams.unspec : ∀ {k : Nat} {t : Expr}, HasLams k t →
    HasLams k (unspec S t) ∧ (Cached.unspec S t).lamBody k = Cached.unspec S (t.lamBody k)
  | 0, t, _ => by
    have h0 : ∀ e : Expr, e.lamBody 0 = e := fun e => by cases e <;> rfl
    exact ⟨trivial, by rw [h0, h0]⟩
  | k + 1, .lam ty b, h => HasLams.unspec (k := k) (t := b) h

theorem _root_.ConLeche.HasLams.specOK : ∀ {k : Nat} {t : Expr}, HasLams k t → SpecOK S t 0 → SpecOK S (t.lamBody k) 0
  | 0, t, _, h => by
    have h0 : t.lamBody 0 = t := by cases t <;> rfl
    rwa [h0]
  | k + 1, .lam ty b, h, ht => HasLams.specOK (k := k) (t := b) h ht.2

/-- **The β steps at the head**, on a loop's term. -/
theorem headBeta_unspec (hO : OutsOK S) {nv : Option Nat} {A : Nat → Prop} {e : Expr}
    (hcl : HeadArgsClosed e) (he : SpecOK S e 0) :
    SpecOK S e.headBeta 0 ∧ OpenLe (.verified lim) eager env nv A (unspec S e) (unspec S e.headBeta) := by
  unfold Expr.headBeta
  dsimp only
  split
  · exact ⟨he, .refl _⟩
  rename_i h
  unfold HeadArgsClosed at hcl
  rw [← mkAppN_getApp e] at he
  rw [show Cached.unspec S e = Cached.unspec S (mkAppN e.getAppFn e.getAppArgs) by rw [mkAppN_getApp]]
  generalize e.getAppFn = v at *
  generalize e.getAppArgs = as at *
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h
  have hl := hasLams_of_le v _ (Nat.min_le_left v.leadingLams as.length)
  have hle := Nat.min_le_right v.leadingLams as.length
  replace hcl : ∀ a ∈ as.take (min v.leadingLams as.length), a.looseBVarsBounded 0 = true := fun a ha =>
    hcl a (List.take_subset_take_left as (Nat.min_le_left v.leadingLams as.length) ha)
  obtain ⟨hv, has⟩ := SpecOK_mkAppN.mp he
  replace hv : SpecOK S v 0 := by
    cases v with
    | lam ty b => exact hv
    | _ => exact absurd (Nat.zero_min _) h
  rw [hk] at hl h hcl hle ⊢
  have hvals : ∀ a ∈ (as.take (k + 1)).reverse, SpecOK S a 0 := fun a ha =>
    has a (List.mem_of_mem_take (List.mem_reverse.mp ha))
  have hb := SpecOK.instantiateLift hvals 0 (hl.specOK hv)
  rw [← instantiateLift_eq_instantiateList fun a ha => hcl a (List.mem_reverse.mp ha)]
  refine ⟨SpecOK_mkAppN.mpr ⟨hb.mono (Nat.zero_le _), fun a ha => has a (List.mem_of_mem_drop ha)⟩, ?_⟩
  rw [unspec_mkAppN hb, unspec_instantiateLift hO hvals 0 (hl.specOK hv), unspec_mkAppN hv,
    ← hl.unspec.2, List.map_reverse, List.map_take, List.map_drop]
  exact (OpenProg.beta hl.unspec.1 (by simpa using hle)).toLe

theorem litOpArity_none {n : Name} (h : litOpArity? n = none) : n ∉ litOpNames := by
  unfold litOpArity? at h
  simp only [nameIsC_eq] at h
  split at h
  · exact nomatch h
  · rename_i h₁
    split at h
    · exact nomatch h
    · rename_i h₂
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Option.isSome_eq_false_iff,
        Option.isNone_iff_eq_none] at h₁
      have := NatBinOp.ofName?_none h₁.1
      simp only [litOpNames, List.mem_cons, List.not_mem_nil, or_false]
      simp only [decide_eq_false_iff_not, decide_eq_true_eq] at h₁ h₂
      simp only [not_or] at this ⊢
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := this
      exact ⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, h₂, h₁.2⟩

/-- An operation on literals at more arguments than it takes is not computed. -/
theorem reduceNat_none_of_extra {r : CoreFns} {e : Expr} {n : Name} {us : List Level} {m : Nat}
    (hf : e.getAppFn = .const n us) (ha : litOpArity? n = some m) (hl : m < e.getAppArgs.length) :
    reduceNat (.verified lim) r env d e = .ok none := by
  by_cases h2 : 2 < e.getAppArgs.length
  · exact reduceNat_none_of_args h2
  · -- `ByteArray.size` with one argument too many
    unfold litOpArity? at ha
    simp only [nameIsC_eq] at ha
    split at ha
    · obtain rfl := Option.some.inj ha; omega
    rename_i h₁
    split at ha
    · rename_i h₂
      obtain rfl := Option.some.inj ha
      obtain rfl := of_decide_eq_true h₂
      unfold reduceNat
      split
      · rename_i c t; simp [getAppArgs] at hl
      · rename_i c t t'
        have : c = byteArraySizeName := by injection hf
        subst this
        rw [ite_eq_right (by decide), ite_eq_right (by decide)]; rfl
      · rfl
    · exact nomatch ha

/-- **No literal reduction** at a term that the loop unfolds, at any instance and any arguments. -/
theorem noLit (henv : EnvWF env) (hE : LoopEnv env) {nv : Option Nat} {body : Bool} {e : Expr} {n : Name}
    {us : List Level} (hf : e.getAppFn = .const n us) {cv : ConstantVal} {v : Expr}
    {hint : ReducibilityHint} (hn : env.find? n = some (.defnInfo cv v hint)) (hok : SpecOK S e 0)
    (hO : OutsOK S) (hw : WScoped d (unspec S e))
    (hp : isPendingLitOp body (isOpen e) n (iotaNumArgs e 0) = false)
    (h : body = false → isOpen e = false →
      reduceNat (.verified lim) (pureFns (.verified lim) eager env) env d (unspec S e) = .ok none) :
    ∀ d' σ, Closing (.verified lim) eager env d' nv σ → WScoped d' (unspec S e) → ∀ args,
      reduceNat (.verified lim) (pureFns (.verified lim) eager env) env d' (mkAppN ((unspec S e).instantiateLift σ) args) =
        .ok none := by
  intro d' σ hσ hw' args
  have hu := unspec_const hok hf
  have hfσ : (mkAppN ((unspec S e).instantiateLift σ) args).getAppFn = .const n us := by
    rw [getAppFn_mkAppN]; exact getAppFn_instantiateLift hu.1 σ 0
  have hlen : (mkAppN ((unspec S e).instantiateLift σ) args).getAppArgs.length =
      e.getAppArgs.length + args.length := by
    rw [getAppArgs_mkAppN, getAppArgs_instantiateLift hu.1, hu.2]; simp
  unfold isPendingLitOp at hp
  cases ha : litOpArity? n with
  | none =>
    refine reduceNat_none_of_head fun c us' hc => ?_
    rw [hfσ] at hc
    injection hc with hc _
    subst hc
    refine ⟨litOpArity_none ha, fun hs => ?_⟩
    rw [hs] at hn; obtain ⟨_, _, _, _, h⟩ := hE.succ _ hn; exact nomatch h
  | some m =>
    simp only [ha, Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt] at hp
    obtain ⟨⟨ho, hm⟩, hb⟩ := hp
    rw [iotaNumArgs_eq_length] at hm hb
    by_cases hlt : m < e.getAppArgs.length + args.length
    · exact reduceNat_none_of_extra hfσ ha (by rw [hlen]; exact hlt)
    · -- exactly its number of arguments: the head of no body
      obtain rfl := List.eq_nil_of_length_eq_zero (show args.length = 0 by omega)
      have hcl : (unspec S e).looseBVarsBounded 0 = true := unspec_bounded hO hok (isOpen_false.mp ho)
      rw [instantiateLift_eq_self hcl]
      show reduceNat (.verified lim) _ env d' (unspec S e) = _
      rw [reduceNat_depth_inv henv hw'.to_wscopedB hw.to_wscopedB]
      refine h ?_ ho
      cases body with
      | false => rfl
      | true => simp at hb hlt; omega

/-- What δ in the loop answers for `e`: a term to go on with, that is a step further or has markers less deeply
nested at its head; and none only where no marker is at the head. -/
structure UnfoldOK (lim : Nat) (eager : Bool) (env : Env) (e : Expr) (o : Option Expr) (s s' : CState) : Prop where
  step : LStep (.verified lim) eager env s s'
  none : o = none → ¬ MarkHead s.loops.specs e
  ok : ∀ r, o = some r → SpecOK s'.loops.specs r 0
  le : ∀ r, o = some r → OpenLe (.verified lim) eager env s.loops.natVar AnyArgs (unspec s.loops.specs e)
    (unspec s'.loops.specs r)
  prog : ∀ r, o = some r → OpenStep (.verified lim) eager env s.loops.natVar AnyArgs (unspec s.loops.specs e)
    (unspec s'.loops.specs r) ∨ markDepth s'.loops.specs r < markDepth s.loops.specs e

/-- **The rule of a marker**: its term, normalised. -/
theorem markRule_run (il : LSim lim eager env r₀) {i : Nat} {sr : SpecRec} {body b : Expr} {ex : Nat}
    {s s' : CState} (hs : CSOK (.verified lim) eager env s) (hh : HasSpecs s) (hi : s.loops.specs[i]? = some sr)
    (hm : sr.mark = some body) (he : LTm s.loops.specs d body)
    (h : markRuleI (mkFEnv env) r₀ d i sr.k body ex s = .ok (b, s')) :
    LStep (.verified lim) eager env s s' ∧ MarkRuleOK (.verified lim) eager env s'.loops.specs sr.k body ex b := by
  rw [markRuleI.eq_def] at h
  replace h := run_get_bind.mp h
  cases hC : s.loops.ruleC[(i, Name.anonymous, ex)]? with
  | some b' =>
    simp only [hC] at h
    obtain ⟨rfl, rfl⟩ := run_pure.mp h
    obtain ⟨sr', hi', -, hR⟩ := hs.loops.ruleC _ _ _ _ hC
    rw [hi] at hi'; obtain rfl := Option.some.inj hi'
    exact ⟨.refl hs, hR body hm⟩
  | none =>
    simp only [hC] at h
    have hw := hs.loops.marks i sr body hi hm
    have rule : ∀ {t : CState} {w : Expr}, BodyOK lim eager env none (ex ≤ ·) body w s t →
        MarkRuleOK (.verified lim) eager env t.loops.specs sr.k body ex (closeLams sr.k w) := fun hB =>
      ⟨_, rfl, hB.ok, by rw [unspec_grow hB.step.le hw.ok]; exact hB.le,
        fun hmk => not_markHead hw.noSpec (hB.mark hmk)⟩
    obtain ⟨w, rfl, hB⟩ := normStore_run il hs hh he (fun hB =>
      hB.step.ok.loops.insertRule (hB.step.le i sr hi) (fun h => by rw [hm] at h; exact nomatch h) fun b h => by
        rw [hm] at h; obtain rfl := Option.some.inj h; exact rule hB) h
    exact ⟨hB.step, rule hB⟩

/-- **A marker unfolds.** -/
theorem unfoldMark_run (il : LSim lim eager env r₀) {e : Expr} {i : Nat} {o : Option Expr}
    {s s' : CState} (hs : CSOK (.verified lim) eager env s) (hh : HasSpecs s) (he : LTm s.loops.specs d e)
    (hn : specNum? e.getAppFn = some i)
    (h : unfoldMarkI (mkFEnv env) r₀ d i (isOpen e) (getAppArgsArr e) s = .ok (o, s')) :
    UnfoldOK lim eager env e o s s' := by
  obtain ⟨sr, hi, hneed, hargs⟩ := he.ok.spine hn
  have noMark : sr.mark = none → ¬ MarkHead s.loops.specs e := by
    rintro hm ⟨j, sr', hj, hi', hmk⟩
    rw [hn] at hj; obtain rfl := Option.some.inj hj
    rw [hi] at hi'; obtain rfl := Option.some.inj hi'
    exact hmk hm
  rw [unfoldMarkI.eq_def] at h
  replace h := run_get_bind.mp h
  simp only [hi] at h
  cases hm : sr.mark with
  | none =>
    simp only [hm] at h
    obtain ⟨rfl, rfl⟩ := run_pure.mp h
    exact ⟨.refl hs, fun _ => noMark hm, fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
  | some body =>
    simp only [hm] at h
    have hw := hs.loops.marks i sr body hi hm
    have hk : sr.k ≤ e.getAppArgs.length := by rw [← hw.need]; exact hneed
    rw [ite_eq_left (by rw [getAppArgsArr_size]; exact hk)] at h
    -- what the marker stands for here
    have hterm := unspec_spec_spine hn hi
    rw [hw.term] at hterm
    have hws := he.ws
    rw [hterm, WScoped_mkAppN_iff] at hws
    have heb : LTm s.loops.specs d body := ⟨hw.ok, WScoped_of_instantiateLift _ _ hws.1⟩
    obtain ⟨b, s₁, h₁, h⟩ := run_bind.mp h
    obtain ⟨rfl, rfl⟩ := run_pure.mp h
    obtain ⟨hst, w, rfl, hwok, hle, hnm⟩ := markRule_run il hs hh hi hm heb h₁
    rw [getAppArgsArr_size] at hle
    have hlb : (closeLams sr.k w).lamBody sr.k = w := by
      have := lamBody_closeLams sr.k w 0
      have h0 : w.lamBody 0 = w := by cases w <;> rfl
      rwa [Nat.add_zero, h0] at this
    rw [hlb, instRevRangeAt_eq (fun ho a ha => by
        rw [getAppArgsArr_toList] at ha
        have := isOpen_false.mp ho
        rw [← mkAppN_getApp e, bounded_mkAppN_iff] at this
        exact this.2 a (List.mem_of_mem_take ha)), mkAppRange_size, getAppArgsArr_toList]
    have hvok : ∀ x ∈ (e.getAppArgs.take sr.k).reverse, SpecOK s₁.loops.specs x 0 := fun a ha =>
      (hargs a (List.mem_of_mem_take (List.mem_reverse.mp ha))).grow hst.le
    have hiok := SpecOK.instantiateLift hvok 0 hwok
    refine ⟨hst, fun h => (nomatch h), ?_, ?_, ?_⟩ <;> rintro r ⟨⟩
    · exact SpecOK_mkAppN.mpr ⟨hiok.mono (Nat.zero_le _), fun a ha => (hargs a (List.mem_of_mem_drop ha)).grow hst.le⟩
    · rw [unspec_mkAppN hiok, unspec_instantiateLift hst.ok.loops.outs hvok 0 hwok, List.map_reverse,
        unspec_map_grow hst.le fun a ha => hargs a (List.mem_of_mem_take ha),
        unspec_map_grow hst.le fun a ha => hargs a (List.mem_of_mem_drop ha), List.map_take, List.map_drop, hterm]
      rw [unspec_grow hst.le hw.ok] at hle
      have hfull := hs.loops.fulls i sr hi
      have hsp : unspec s.loops.specs e = sr.term (e.getAppArgs.map (unspec s.loops.specs)) := unspec_spec_spine hn hi
      rw [hw.term] at hsp
      refine hle.inst (by simp [Nat.min_eq_left hk]) hw.bd (fun n _ => by simp) (fun j hb v hv => ?_) (fun d' hw' v hv => ?_)
        fun _ _ _ _ _ _ _ h => nomatch h
      · rw [← hw.term] at hb
        exact SpecRec.term_args_bounded hfull hb v (List.mem_of_mem_take hv)
      · rw [← hw.term] at hw'
        exact SpecRec.term_WScoped hfull hw' v (List.mem_of_mem_take hv)
    · refine .inr ?_
      rw [markDepth_mkAppN hiok]
      have hd := markDepth_param hn hi (by rw [hm]; exact fun h => nomatch h)
      refine markDepth_instantiateLift hvok (fun v hv => ?_) ?_ hnm
      · have hv := List.mem_reverse.mp hv
        rw [markDepth, markDepthL_grow hst.le (hargs v (List.mem_of_mem_take hv))]
        exact hd v hv
      · exact MarkHead.depth_pos ⟨i, sr, hn, hi, by rw [hm]; exact fun h => nomatch h⟩

/-- **δ inside `whnf`'s loop.** -/
theorem unfoldLoop_run (henv : EnvWF env) (il : LSim lim eager env r₀) {body : Bool} {e : Expr} {o : Option Expr}
    {s s' : CState} (hs : CSOK (.verified lim) eager env s) (hh : HasSpecs s) (he : LTm s.loops.specs d e)
    (hnat : body = false → isOpen e = false → ¬ MarkHead s.loops.specs e →
      reduceNat (.verified lim) (pureFns (.verified lim) eager env) env d (unspec s.loops.specs e) = .ok none)
    (h : unfoldLoopI (mkFEnv env) r₀ d body e s = .ok (o, s')) :
    UnfoldOK lim eager env e o s s' := by
  have hE := hs.loops.lits hh
  have none : ¬ MarkHead s.loops.specs e → (pure none : CheckCM (Option Expr)) s = .ok (o, s') →
      UnfoldOK lim eager env e o s s' := fun hm h => by
    obtain ⟨rfl, rfl⟩ := run_pure.mp h
    exact ⟨.refl hs, fun _ => hm, fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
  rw [unfoldLoopI.eq_def] at h
  cases hf : e.getAppFn with
  | const n us =>
    simp only [hf] at h
    have hm : ¬ MarkHead s.loops.specs e := not_markHead (by rw [hf]; rfl)
    split at h
    · exact none hm h
    rename_i hp
    simp only [Bool.not_eq_true] at hp
    obtain ⟨hf', hr⟩ := run_spec (unfoldDefinitionC_spec_loop henv hs.tables e) h
    have hst : LStep (.verified lim) eager env s s' := .of_fill hs hf'
    have key : ∀ r, o = some r → SpecOK s'.loops.specs r 0 ∧
        OpenStep (.verified lim) eager env s.loops.natVar AnyArgs (unspec s.loops.specs e)
          (unspec s'.loops.specs r) := fun r hr' => by
      rw [hr'] at hr
      obtain ⟨e₂, hr, hok, hle⟩ : ∃ e₂, unfoldDefinition env e = some e₂ ∧ SpecOK s'.loops.specs r 0 ∧
          OpenLe (.verified lim) eager env s.loops.natVar AnyArgs (unspec s'.loops.specs e₂)
            (unspec s'.loops.specs r) := by
        cases hr with
        | raw hr => exact ⟨r, hr, (unfoldDefinition_unspec henv (he.ok.grow hst.le) hr).2, .refl _⟩
        | beta hr hcl h =>
          subst h
          exact ⟨_, hr, headBeta_unspec hst.ok.loops.outs hcl
            (unfoldDefinition_unspec henv (he.ok.grow hst.le) hr).2⟩
      obtain ⟨hu, -⟩ := unfoldDefinition_unspec henv (he.ok.grow hst.le) hr
      refine ⟨hok, .trans_le ?_ hle⟩
      rw [unspec_grow hst.le he.ok] at hu
      obtain ⟨n', us', cv, v, hint, hf', hn⟩ := unfoldDefinition_head hr
      rw [hf] at hf'; injection hf' with h₁ _; subst h₁
      exact .delta henv hu (noLit henv hE hf hn he.ok hs.loops.outs he.ws hp fun h₁ h₂ => hnat h₁ h₂ hm)
    exact ⟨hst, fun _ => hm, fun r h => (key r h).1, fun r h => (key r h).2.toLe, fun r h => .inl (key r h).2⟩
  | fvar j ty =>
    simp only [hf] at h
    cases hn : specNum? (.fvar j ty) with
    | none => simp only [hn] at h; exact none (not_markHead (by rw [hf]; exact hn)) h
    | some i => simp only [hn] at h; exact unfoldMark_run il hs hh he (by rw [hf]; exact hn) h
  | _ => simp only [hf] at h; exact none (not_markHead (by rw [hf]; rfl)) h

end ConLeche.Cached
