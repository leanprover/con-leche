module

public import ConLeche.Verify.Inductives.BlockAccSyn
import ConLeche.Verify.Inductives.ReplaceApps
import ConLeche.Verify.EnvExt.Reads
public import ConLeche.Semantics.EvalTele

public section

/-!
# The crests resolve (moved from `Model/Env/CanonCrest.lean`, `Model/Inductives/GenWalkSynRun.lean`;
task #646: the acceptance proof reads them)

* **The canonical crest resolves** where the stored type does (`nestCanonCrest_constsResolve`):
  its variables are annotated `Sort 0` and its replacements are variables, so it mentions only
  the stored type's constants.
* **The root crest resolves** where the formers' and the constructor's stored types do
  (`rootCrest_res`).
-/

namespace ConLeche.Model

open ConLeche (Env Expr Name Level ConstantInfo ConstantVal instPisWith)
open ConLeche.Sem (piBody)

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

theorem piBody_constsResolve {env : Env} :
    ∀ (n : Nat) {e : Expr}, e.constsResolve env = true → (piBody n e).constsResolve env = true
  | 0, _, h => h
  | n + 1, .forallE _ B, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    exact piBody_constsResolve n h.2
  | _ + 1, .bvar _, h | _ + 1, .fvar _ _, h | _ + 1, .sort _, h | _ + 1, .const _ _, h
  | _ + 1, .app _ _, h | _ + 1, .lam _ _, h | _ + 1, .letE _ _ _, h | _ + 1, .lit _, h
  | _ + 1, .proj _ _ _, h => h

/-! ## Resolution of the root crest -/

theorem constsResolve_replaceFVars {env : Env} {f : Nat → Option Expr}
    (hf : ∀ i y, f i = some y → y.constsResolve env = true) :
    ∀ X : Expr, X.constsResolve env = true → (X.replaceFVars f).constsResolve env = true := by
  intro X
  induction X with
  | fvar i ty _ =>
    intro h
    simp only [Expr.replaceFVars]
    cases hi : f i with
    | none => exact h
    | some y => exact hf i y hi
  | _ => intro h; simp_all [Expr.replaceFVars, Expr.constsResolve]

theorem openPis_fvs_res {env : Env} :
    ∀ (n : Nat) (T : Expr) (d : Nat) (fvs : List Expr) (r : Expr),
      ConLeche.openPisAtFvars n T d = some (fvs, r) → T.constsResolve env = true →
      ∀ x ∈ fvs, ∃ i ty, x = .fvar i ty ∧ ty.constsResolve env = true
  | 0, _, _, fvs, _, h, _, x, hx => by
    simp only [ConLeche.openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1] at hx; exact nomatch hx
  | n + 1, .forallE dom body, d, fvs, r, h, hT, x, hx => by
    simp only [ConLeche.openPisAtFvars] at h
    obtain ⟨hd, hb⟩ := ConLeche.Verify.res_forall.mp hT
    split at h
    · rename_i fvs' e' hrec
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨d, dom, rfl, hd⟩
      · exact openPis_fvs_res n _ (d + 1) fvs' e' hrec (ConLeche.Verify.res_open hd hb) x hx
    · exact nomatch h
  | n + 1, .bvar _, _, _, _, h, _, _, _ | n + 1, .fvar _ _, _, _, _, h, _, _, _
  | n + 1, .sort _, _, _, _, h, _, _, _ | n + 1, .const _ _, _, _, _, h, _, _, _
  | n + 1, .app _ _, _, _, _, h, _, _, _ | n + 1, .lam _ _, _, _, _, h, _, _, _
  | n + 1, .letE _ _ _, _, _, _, h, _, _, _ | n + 1, .lit _, _, _, _, h, _, _, _
  | n + 1, .proj _ _ _, _, _, _, h, _, _, _ => by simp [ConLeche.openPisAtFvars] at h

/-- **The root crest resolves** where the formers' and the constructor's stored types do. -/
theorem rootCrest_res {env : Env} {p : ConLeche.BlockShape} {c j : Nat} (hk : 0 < p.k)
    (hTres : ∀ ms ∈ p.members, ms.cvT.type.constsResolve env = true)
    (hcres : (blkCtor p c j).1.type.constsResolve env = true)
    (hro : ∃ rest, rootOpen p = some (rootFvs p, rest))
    (hho : ConLeche.nestHoles (rootCtx p env) = some (rootHoles p env))
    (hcr : ConLeche.nestCrest (rootCtx p env).names (p.lps.map .param) (rootFvs p)
      (rootHoles p env) (blkCtor p c j).1.type = some (rootCrest p env c j)) :
    (rootCrest p env c j).constsResolve env = true := by
  obtain ⟨rest, hop⟩ := hro
  have h0 : blkMem p 0 ∈ p.members := by
    simp only [blkMem, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem hk]
    exact List.getElem_mem hk
  have hpar := openPis_fvs_res _ _ _ _ _ hop (hTres _ h0)
  unfold ConLeche.nestCrest at hcr
  obtain ⟨A, hA, hAe⟩ := Option.map_eq_some_iff.mp hcr
  rw [← hAe]
  refine constsResolve_replaceFVars (fun i y hy => ?_) A (nestCanonCrest_constsResolve hcres hA)
  unfold ConLeche.nestKeyMap at hy
  split at hy
  · obtain ⟨d, ty, rfl, hty⟩ := hpar y (List.mem_of_getElem? hy)
    exact ConLeche.Verify.res_fvar.mpr hty
  · obtain ⟨i', cv, ty, hcv, hty, rfl⟩ := ConLeche.nestHoles_mem hho y (List.mem_of_getElem? hy)
    refine ConLeche.Verify.res_fvar.mpr (constsResolve_instPisWith (fun a ha => ?_) ?_ hty)
    · obtain ⟨d, ty', rfl, h⟩ := hpar a ha
      exact ⟨d, ty', rfl, h⟩
    · have hcvm : cv ∈ p.members.map (·.cvT) := List.mem_of_getElem? hcv
      obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp hcvm
      exact hTres ms hms
end ConLeche.Model
