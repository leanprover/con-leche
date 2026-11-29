module

public import ConLeche.Model.Env.EnvModelS
public import ConLeche.Model.Env.BlockLfpTupS
import ConLeche.Verify.Inductives.ReplaceApps
import ConLeche.Model.RecRulesConsS

public section

/-!
# A recorded block's records on values: the canonical crest, growth, the formers' type
(task NOTERM, L5 Block)

`Model/Env/CanonCrest.lean` on `EnvModelS`:

* **The canonical crest resolves** where the stored type does (`nestCanonCrest_constsResolve`):
  its variables are annotated `Sort 0` and its replacements are variables, so it mentions only
  the stored type's constants.  (The old file proved the `ConstsBound` form, for the reading's
  transport; a total `eval` is transported by `eval_congr_M`, which asks `constsResolve`.)
* **The records cross an environment extension and a model agreeing on the old names**
  (`LfpOkS.transport`, the old `EnvModelM.lfp_ok_transport`): every record reads the model at
  stored names, or at stored terms which resolve (`eval_congr_M`, `evalTele_congr_M`).
* **A recorded member inhabits its block's telescope** (`EnvModelS.member_mem_tower`) and **its
  telescope reads alike at two level assignments agreeing on its parameters**
  (`EnvModelS.tower_congr`), from `LfpReadsS`.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS TeleEq)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal instPisWith σ₀ ρ₀)

universe w

/-! ## The canonical crest resolves -/

theorem constsResolve_instPisWith {env : Env} :
    ∀ {as : List Expr} {e r : Expr}, (∀ a ∈ as, ∃ d ty, a = .fvar d ty ∧ ty.constsResolve env) →
      e.constsResolve env = true → instPisWith as e = some r → r.constsResolve env = true
  | [], e, r, _, he, h => by
    simp only [instPisWith, Option.some.injEq] at h; subst h; exact he
  | a :: as, e, r, has, he, h => by
    match e, h with
    | .forallE t b, h =>
      have h' : instPisWith as (b.instantiate1 a) = some r := h
      simp only [Expr.constsResolve, Bool.and_eq_true] at he
      obtain ⟨d, ty, rfl, hty⟩ := has a List.mem_cons_self
      exact constsResolve_instPisWith (fun x hx => has x (List.mem_cons_of_mem _ hx))
        (ConLeche.Expr.constsResolve_instantiate1 hty 0 he.2) h'

theorem constsResolve_replaceApps {env : Env} {f : Name → List Level → Option Expr} {b n : Nat}
    (hf : ∀ c us e, f c us = some e → e.constsResolve env = true) :
    ∀ (e : Expr), e.constsResolve env = true → (e.replaceApps f b n).constsResolve env = true := by
  intro e
  induction e with
  | bvar i => intro _; simp [ConLeche.Expr.replaceApps, Expr.constsResolve]
  | fvar i ty ih => intro h; simpa [ConLeche.Expr.replaceApps] using h
  | sort u => intro _; simp [ConLeche.Expr.replaceApps, Expr.constsResolve]
  | const c us =>
    intro h
    rw [ConLeche.Expr.replaceApps_const]
    split
    · rename_i r hr
      obtain ⟨c', us', hc⟩ := ConLeche.Expr.appHole?_some hr
      exact hf _ _ _ hc
    · exact h
  | lit l => intro h; simpa [ConLeche.Expr.replaceApps] using h
  | app a x iha ihx =>
    intro h
    rw [ConLeche.Expr.replaceApps_app]
    split
    · rename_i r hr
      obtain ⟨c', us', hc⟩ := ConLeche.Expr.appHole?_some hr
      exact hf _ _ _ hc
    · simp only [Expr.constsResolve, Bool.and_eq_true] at h ⊢
      exact ⟨iha h.1, ihx h.2⟩
  | lam ty b iht ihb =>
    intro h
    simp only [ConLeche.Expr.replaceApps, Expr.constsResolve, Bool.and_eq_true] at h ⊢
    exact ⟨iht h.1, ihb h.2⟩
  | forallE ty b iht ihb =>
    intro h
    simp only [ConLeche.Expr.replaceApps, Expr.constsResolve, Bool.and_eq_true] at h ⊢
    exact ⟨iht h.1, ihb h.2⟩
  | letE ty v b iht ihv ihb =>
    intro h
    simp only [ConLeche.Expr.replaceApps, Expr.constsResolve, Bool.and_eq_true] at h ⊢
    exact ⟨⟨iht h.1.1, ihv h.1.2⟩, ihb h.2⟩
  | proj s i e ih =>
    intro h
    simp only [ConLeche.Expr.replaceApps, Expr.constsResolve, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ih h.2⟩

/-- **The canonical crest of a resolving type resolves.** -/
theorem nestCanonCrest_constsResolve {env : Env} {names : List Name} {us : List Level} {n : Nat}
    {ty A : Expr} (he : ty.constsResolve env = true)
    (hA : ConLeche.nestCanonCrest names us n ty = some A) : A.constsResolve env = true := by
  unfold ConLeche.nestCanonCrest at hA
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hA
  refine constsResolve_replaceApps (fun c us' r hr => ?_) _
    (constsResolve_instPisWith (fun x hx => ?_) he ht)
  · obtain ⟨m, -, -, -, rfl⟩ := ConLeche.nestCanonSub_some hr
    simp [Expr.constsResolve]
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    exact ⟨i, _, rfl, by simp [Expr.constsResolve]⟩

/-- A resolving spine's arguments resolve. -/
theorem constsResolve_getAppArgs {env : Env} :
    ∀ (e : Expr), e.constsResolve env = true → ∀ x ∈ e.getAppArgs, x.constsResolve env = true
  | .app f a, h, x, hx => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact constsResolve_getAppArgs f h.1 x hx
    · exact h.2
  | .bvar _, _, _, hx | .fvar _ _, _, _, hx | .sort _, _, _, hx | .const _ _, _, _, hx
  | .lam _ _, _, _, hx | .forallE _ _, _, _, hx | .letE _ _ _, _, _, hx | .lit _, _, _, hx
  | .proj _ _ _, _, _, hx => by simp [Expr.getAppArgs] at hx

/-! ## Telescopes under model agreement -/

variable {V : Type w} [SetTheory V]

theorem piBody_constsResolve {env : Env} :
    ∀ (n : Nat) {e : Expr}, e.constsResolve env = true → (piBody n e).constsResolve env = true
  | 0, _, h => h
  | n + 1, .forallE _ B, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    exact piBody_constsResolve n h.2
  | _ + 1, .bvar _, h | _ + 1, .fvar _ _, h | _ + 1, .sort _, h | _ + 1, .const _ _, h
  | _ + 1, .app _ _, h | _ + 1, .lam _ _, h | _ + 1, .letE _ _ _, h | _ + 1, .lit _, h
  | _ + 1, .proj _ _ _, h => h

/-! ## The records cross growth -/

/-- **The recorded clauses cross an environment extension keeping the stored inductives and
constructors, and a model agreeing on the old names** (`EnvModelM.lfp_ok_transport`). -/
theorem LfpOkS.transport {env env' : Env} (hwf : ConLeche.EnvWF env)
    {M M' : Name → List Nat → V} (hM : AgreeOn env M M') {D : LfpDatumS V}
    (hfind : ∀ n ci, env.find? n = some ci → (∀ cv mI rP isK rules, ci ≠ .recInfo cv mI rP isK rules) →
      env'.find? n = some ci)
    (h : LfpOkS env M D) : LfpOkS env' M' D := by
  obtain ⟨hL, ⟨hst, hstC⟩, hrd, ⟨hnk, hrdC⟩, ⟨hcK, hcC⟩, ⟨hbk, hri⟩, hfp⟩ := h
  have hres : ∀ {n ci}, env.find? n = some ci → ci.toConstantVal.type.constsResolve env = true :=
    fun hf => (hwf.consts _ (ConLeche.Env.find?_mem hf)).2.2.1
  have hsome : ∀ {n ci}, env.find? n = some ci → (env.find? n).isSome = true :=
    fun hf => by rw [hf]; rfl
  -- a constructor stored in `env'` at a recorded name is the one stored in `env`
  have hback : ∀ c, c < D.k → ∀ j, j < D.nctors c → ∀ cv iT,
      env'.find? (D.ctorName c j) = some (.ctorInfo cv D.nP (D.nF c j) iT) →
      env.find? (D.ctorName c j) = some (.ctorInfo cv D.nP (D.nF c j) iT) := by
    intro c hc j hj cv iT hf'
    obtain ⟨cv₀, a, b, iT₀, hf⟩ := hstC c (Nat.lt_of_lt_of_le hc hL.kN) j hj
    rw [hfind _ _ hf fun _ _ _ _ _ h => ConstantInfo.noConfusion h] at hf'
    rw [hf, hf']
  refine ⟨hL.congr (fun mm hmm => ?_) (fun c hc j hj => ?_),
    ⟨fun mm hmm => ?_, fun c hc j hj => ?_⟩, fun mm hmm => ?_, ⟨hnk, fun c hc j hj => ?_⟩,
    ⟨fun mm hmm => ?_, fun c hc j hj => ?_⟩,
    ⟨fun c hc j hj cv iT hf' ψ ps hp => ?_, fun c hc j hj cv iT hf' ψ ps fs hp hfs => ?_⟩,
    fun mm hmm cv caps hf' hdh ψ ps hp => ?_⟩
  · obtain ⟨cv, caps, hf⟩ := hst mm hmm
    exact (hM _ (hsome hf)).symm
  · obtain ⟨cv, a, b, iT, hf⟩ := hstC c hc j hj
    exact (hM _ (hsome hf)).symm
  · obtain ⟨cv, caps, hf⟩ := hst mm hmm
    exact ⟨cv, caps, hfind _ _ hf fun _ _ _ _ _ h => ConstantInfo.noConfusion h⟩
  · obtain ⟨cv, a, b, iT, hf⟩ := hstC c hc j hj
    exact ⟨cv, a, b, iT, hfind _ _ hf fun _ _ _ _ _ h => ConstantInfo.noConfusion h⟩
  · obtain ⟨cv, caps, hf, hlps, hn, hfl, hval, hw⟩ := hrd mm hmm
    refine ⟨cv, caps, hfind _ _ hf fun _ _ _ _ _ h => ConstantInfo.noConfusion h, hlps, hn, hfl,
      fun ψ => ?_, hw⟩
    rw [← hval ψ]
    exact (eval_congr_M hM ρ₀ (hres hf)).symm
  · obtain ⟨cv, iT, hf, hcf, hlps, hpars, A, hA, hocc, hsA, ⟨ty, args, hbody, hres'⟩, hrdA⟩ :=
      hrdC c hc j hj
    have hcr : cv.type.constsResolve env = true := hres hf
    have hAr := nestCanonCrest_constsResolve hcr hA
    have hargs : ∀ a ∈ args, a.constsResolve env = true := by
      have := piBody_constsResolve (D.nF c j) hAr
      rw [hbody] at this
      exact (constsResolve_mkAppN args this).2
    refine ⟨cv, iT, hfind _ _ hf fun _ _ _ _ _ h => ConstantInfo.noConfusion h, hcf, hlps,
      fun ψ ps hp hs => ?_, A, hA, hocc, hsA,
      ⟨ty, args, hbody, fun ψ ps hs fs hp => by
        rw [hres' ψ ps hs fs hp]
        exact List.map_congr_left fun a ha => eval_congr_M hM _ (hargs a ha)⟩,
      fun ψ ps hs hp hl hmem => ?_⟩
    · show FitsS (evalTele M' ψ σ₀ D.nP ρ₀ cv.type) ps
      rw [← evalTele_congr_M hM _ _ hcr]; exact hpars ψ ps hp hs
    · obtain ⟨hT, hb⟩ := hrdA ψ ps hs hp hl hmem
      refine ⟨by rw [← evalTele_congr_M hM _ _ hAr]; exact hT, fun fs hfs => ?_⟩
      rw [← eval_congr_M hM _ (piBody_constsResolve _ hAr)]
      exact hb fs hfs
  · obtain ⟨cv, caps, hf, hz⟩ := hcK mm hmm
    exact ⟨cv, caps, hfind _ _ hf fun _ _ _ _ _ h => ConstantInfo.noConfusion h, hz⟩
  · obtain ⟨cv, nPc, nF, iT, hf, hsh⟩ := hcC c hc j hj
    exact ⟨cv, nPc, nF, iT, hfind _ _ hf fun _ _ _ _ _ h => ConstantInfo.noConfusion h, hsh⟩
  · have hf := hback c hc j hj cv iT hf'
    refine hbk c hc j hj cv iT hf ψ ps ?_
    show FitsS (evalTele M ψ σ₀ D.nP ρ₀ cv.type) ps
    rw [evalTele_congr_M hM _ _ (show cv.type.constsResolve env = true from hres hf)]; exact hp
  · have hf := hback c hc j hj cv iT hf'
    rw [← hri c hc j hj cv iT hf ψ ps fs hp hfs]
    refine List.map_congr_left fun a ha => (eval_congr_M hM _ ?_).symm
    exact constsResolve_getAppArgs _ (piBody_constsResolve _ (piBody_constsResolve _
      (show cv.type.constsResolve env = true from hres hf))) a (List.mem_of_mem_drop ha)
  · obtain ⟨cv₀, caps₀, hf⟩ := hst mm hmm
    rw [hfind _ _ hf fun _ _ _ _ _ h => ConstantInfo.noConfusion h] at hf'
    obtain ⟨rfl, rfl⟩ : cv₀ = cv ∧ caps₀ = caps := by simpa using hf'
    refine hfp mm hmm cv₀ caps₀ hf hdh ψ ps ?_
    show FitsS (evalTele M ψ σ₀ D.nP ρ₀ cv₀.type) ps
    rw [evalTele_congr_M hM _ _ (show cv₀.type.constsResolve env = true from hres hf)]; exact hp

/-! ## The formers' telescope -/

/-- The positional assignment of a parameter list's own values is the assignment, on the
parameters. -/
theorem assign_map_self (ψ : Name → Nat) :
    ∀ (ps : List Name), ∀ p ∈ ps, Level.assign ps (ps.map ψ) p = ψ p
  | [], _, hp => nomatch hp
  | q :: ps, p, hp => by
    simp only [List.map_cons, Level.assign]
    by_cases hq : q = p
    · simp [hq]
    · simp only [hq, ↓reduceIte]
      exact assign_map_self ψ ps p
        (by rcases List.mem_cons.mp hp with h' | h'; exact absurd h'.symm hq; exact h')

/-- **A recorded member's former type, read at its own parameters' values, is its block's
telescope.** -/
theorem EnvModelS.member_tower_eq {env : Env} (m : EnvModelS V env) {D : LfpDatumS V}
    (hD : D ∈ m.lfpBlocks) {mm : Nat} (hmm : mm < D.k) {cv : ConstantVal}
    {caps : ConLeche.IndCaps} (hf : env.find? (D.member mm) = some (.indInfo cv caps))
    (ψ : Name → Nat) :
    eval m.M (Level.assign cv.levelParams (D.lps.map ψ)) σ₀ ρ₀ cv.type =
      piTele (D.pars mm ψ) fun ps => piTele (D.ids mm ψ ps) fun _ => (univ (D.w ψ) : V) := by
  obtain ⟨cv', caps', hf', hlps, -, -, hval, -⟩ := (m.lfp_ok D hD).2.2.1 mm hmm
  rw [hf] at hf'
  obtain ⟨rfl, rfl⟩ : cv = cv' ∧ caps = caps' := by simpa using hf'
  rw [← hval ψ, ← hlps]
  exact eval_congr_φ (fun p hp => assign_map_self ψ _ p hp) ρ₀
    (m.wf.consts _ (ConLeche.Env.find?_mem hf)).2.1

/-- **A recorded member inhabits its block's telescope** (`EnvModelM.member_mem_tower`). -/
theorem EnvModelS.member_mem_tower {env : Env} (m : EnvModelS V env) {D : LfpDatumS V}
    (hD : D ∈ m.lfpBlocks) {mm : Nat} (hmm : mm < D.k) (ψ : Name → Nat) :
    m.M (D.member mm) (D.lps.map ψ) ∈ˢ
      piTele (D.pars mm ψ) fun ps => piTele (D.ids mm ψ ps) fun _ => (univ (D.w ψ) : V) := by
  obtain ⟨cv, caps, hf, hlps, -⟩ := (m.lfp_ok D hD).2.2.1 mm hmm
  rw [← m.member_tower_eq hD hmm hf ψ]
  have h := (m.const_ty _ _ hf (D.lps.map ψ) (by rw [List.length_map, ← hlps]; rfl)).2
  exact h

/-- **A recorded member's telescope reads alike at two level assignments agreeing on its
parameters** (`EnvModelM.tower_congr`). -/
theorem EnvModelS.tower_congr {env : Env} (m : EnvModelS V env) {D : LfpDatumS V}
    (hD : D ∈ m.lfpBlocks) {mm : Nat} (hmm : mm < D.k) {cv : ConstantVal}
    {caps : ConLeche.IndCaps} (hf : env.find? (D.member mm) = some (.indInfo cv caps))
    {ψ₁ ψ₂ : Name → Nat} (hag : ∀ q ∈ cv.levelParams, ψ₁ q = ψ₂ q) :
    (piTele (D.pars mm ψ₁) fun ps => piTele (D.ids mm ψ₁ ps) fun _ => (univ (D.w ψ₁) : V)) =
      piTele (D.pars mm ψ₂) fun ps => piTele (D.ids mm ψ₂ ps) fun _ => (univ (D.w ψ₂) : V) := by
  obtain ⟨cv', caps', hf', -, -, -, hval, -⟩ := (m.lfp_ok D hD).2.2.1 mm hmm
  rw [hf] at hf'
  obtain ⟨rfl, rfl⟩ : cv = cv' ∧ caps = caps' := by simpa using hf'
  rw [← hval ψ₁, ← hval ψ₂]
  exact eval_congr_φ hag ρ₀ (m.wf.consts _ (ConLeche.Env.find?_mem hf)).2.1

end ConLeche.Model
