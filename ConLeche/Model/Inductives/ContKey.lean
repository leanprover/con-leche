module

public import ConLeche.Model.Inductives.ContCover
public import ConLeche.Model.Inductives.BlockAcc
public import ConLeche.SetModel.PiTeleSort
import ConLeche.Model.Rules.Sound
import ConLeche.Model.Rules.IotaSound
import ConLeche.Model.Rules.OpenKit
import ConLeche.Verify.Rules.Bridge
import ConLeche.Verify.Inductives.NestContInv
import ConLeche.Verify.Inductives.RecCheckRun
import ConLeche.Verify.InstLevels
import ConLeche.Verify.Abstract
import ConLeche.Verify.Leaves
import ConLeche.Verify.Level
import ConLeche.Verify.Shift

public section

/-!
# A container key's instance type, read (task NOTERM, L5 Block install, sub-lane N)

The value form of the old `familyRead`/`FormerRead` (`FamilyRun.lean`) and of `ContN2.lean`'s
readings (`n2_tower`, `n2_sortV`, `grp_sort`, `grp_idx_eq`): at a model of the walk's
environment, a container key `C.{us} ds` of a recorded block `D`, checked by `nestInstType`
(`NestInstFacts`) and by `familyKeyCheck`, at every frame placing and grading the key's
parameters:

* **the family telescope** (`familyInst`): the member's stored type, or its reduct
  (`whnfTelescope_sem`: a telescope of reductions reads like its subject), instantiated at the
  key's levels, is a graded type whose value is the block's telescope at the key's level values
  (`keyLv`) — `LfpReads`' value clause;
* **the key's parameters fit its instantiated telescope** (`keyCerts_fit`): `familyKeyCheck` is
  a full-grade certificate run (`CertsF`), sound at the model (`certsF_sound`);
* **the instance type** (`keyInst_eval`): `cty`, the family telescope past the key's
  parameters, reads at a frame fitting the block's parameters as the block's index telescope at
  the key's values over the block's universe (`piTele_univ_tail_eq`);
* **N3** (`keyInst_sort`): at an index fit the block's universe is the walk context's sort
  (`Level.isEquiv`);
* **N2** (`keyInst_idx`): the instance type reads no hole (`NestInstFacts.occ`), so at two
  frames agreeing off the holes the block's index telescopes at the two key values have one
  function space over the universe — one set of fits, one index set.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS TeleEq towerSet mkTower ptAt ptAt_mkTower_mem)
open ConLeche (Env Expr Name Level ConstantVal ConstantInfo IndCaps CheckM NestCtx NestKey
  pureOps closeTelescope instPisWith ρ₀)

universe w

variable {V : Type w} [SetTheory V]

/-! ## A telescope of reductions reads like its subject -/

section Whnf

variable {M : Name → List Nat → V} {φ : Name → Nat}

/-- **A telescope of reductions reads like its subject** (the old `teleRed_read`): at every
frame where the subject is a placed, graded type, the closed telescope the run returns is graded
and has the subject's value; it is framed where the subject is. -/
theorem whnfTelescope_sem {env : Env} (hred : RedSound M φ env) :
    ∀ (n i : Nat) (e : Expr) (bs : List Expr) (s : Level),
      ConLeche.whnfTelescope (pureOps .verified) env i n e = .ok (bs, s) →
      Frame i e → ∀ {P : (Nat → V) → Prop}, FrameDom M φ P e →
      Frame i (closeTelescope bs i (.sort s)) ∧
        ∀ σ, P σ → WellDenoted M φ σ ρ₀ (closeTelescope bs i (.sort s)) ∧
          eval M φ σ ρ₀ (closeTelescope bs i (.sort s)) = eval M φ σ ρ₀ e
  | 0, i, e, bs, s, h, hfr, P, hP => by
    simp only [ConLeche.whnfTelescope, bind, Except.bind] at h
    split at h
    · simp at h
    rename_i wt hw
    split at h
    · rename_i s'
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hfw, -, -, heq⟩ := whnf_stepS hred hw hfr hP
      exact ⟨hfw, fun σ hσ => ⟨by simp [closeTelescope], (heq σ hσ).symm⟩⟩
    · simp [throw, throwThe, MonadExceptOf.throw] at h
  | n + 1, i, e, bs, s, h, hfr, P, hP => by
    simp only [ConLeche.whnfTelescope, bind, Except.bind] at h
    split at h
    · simp at h
    rename_i wt hw
    split at h
    · rename_i dom body
      split at h
      · simp at h
      rename_i q hq
      obtain ⟨bs', s'⟩ := q
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hfw, -, hPw, heq⟩ := whnf_stepS hred hw hfr hP
      obtain ⟨hPb, -⟩ := FrameDom.open hfw hPw
      obtain ⟨hfa, hwb, hbb, hLb, -, -⟩ := Rules.Frame.binder (Or.inr rfl) hfw
      obtain ⟨hfX, hX⟩ := whnfTelescope_sem hred n (i + 1) _ bs' s' hq
        (Rules.Frame.open hfa hwb hbb hLb) hPb
      have hbB := hwb.fvarsBelow
      -- the closed telescope's body, opened at a value of the domain
      have hval : ∀ σ, P σ → ∀ x, x ∈ˢ eval M φ σ ρ₀ dom →
          WellDenoted M φ σ (push x ρ₀) ((closeTelescope bs' (i + 1) (.sort s')).abstract1 i 0) ∧
          eval M φ σ (push x ρ₀) ((closeTelescope bs' (i + 1) (.sort s')).abstract1 i 0) =
            eval M φ σ (push x ρ₀) body := by
        intro σ hσ x hx
        obtain ⟨h1, h2⟩ := hX (setF σ i x) ⟨σ, x, rfl, hσ, hx⟩
        refine ⟨(WD_abstract1' hfX.2.1 hfX.1 x ρ₀).mpr h1, ?_⟩
        rw [eval_abstract1' hfX.2.1 hfX.1 x ρ₀, h2, eval_open hbB]
      refine ⟨⟨?_, ?_, fun l hl => ?_⟩, fun σ hσ => ?_⟩
      · simp only [closeTelescope, Expr.WScoped]
        exact ⟨hfa.1, ConLeche.WScoped.abstract1 0 hfX.1⟩
      · simp only [closeTelescope, Expr.looseBVarsBounded, Bool.and_eq_true]
        exact ⟨hfa.2.1, ConLeche.looseBVarsBounded_abstract1 _ 0 hfX.2.1⟩
      · simp only [closeTelescope, Expr.fvarLeaves, List.mem_append] at hl
        rcases hl with hl | hl
        · exact hfa.2.2 l hl
        · exact hfX.2.2 l (Expr.fvarLeaves_abstract1_lt _ 0 hfX.1 l hl).1
      · obtain ⟨hTd, hTb⟩ := WD_forallE_hoist (hPw σ hσ).2.1
        refine ⟨?_, ?_⟩
        · show WellDenoted M φ σ ρ₀ (.forallE dom _)
          rw [WD_forallE]
          refine ⟨hTd.1, hTd.2, fun x hx => (hval σ hσ x hx).1, fun x hx => ?_⟩
          rw [(hval σ hσ x hx).2]; exact (hTb x hx).2
        · show eval M φ σ ρ₀ (.forallE dom _) = _
          rw [show eval M φ σ ρ₀ e = evalF M φ e σ from rfl, heq σ hσ]
          show _ = eval M φ σ ρ₀ (.forallE dom body)
          rw [eval_forallE, eval_forallE]
          exact piV_congr fun x hx => (hval σ hσ x hx).2
    · simp [throw, throwThe, MonadExceptOf.throw] at h

end Whnf

/-! ## Telescopes over a sort, read -/

section SortTeleEval

variable {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V}

theorem SortTele.stripPis : ∀ (n : Nat) (e : Expr), SortTele n e → (e.stripPis n).isSome = true
  | 0, _, _ => by simp [Expr.stripPis]
  | n + 1, .forallE _ b, h => by
    simp only [Expr.stripPis, Option.isSome_map]; exact SortTele.stripPis n b h
  | _ + 1, .bvar _, h | _ + 1, .fvar _ _, h | _ + 1, .sort _, h | _ + 1, .const _ _, h
  | _ + 1, .app _ _, h | _ + 1, .lam _ _, h | _ + 1, .letE _ _ _, h | _ + 1, .lit _, h
  | _ + 1, .proj _ _ _, h => h.elim

theorem SortTele.sort : ∀ (n : Nat) (e : Expr), SortTele n e → ∃ s, piBody n e = .sort s
  | 0, .sort s, _ => ⟨s, rfl⟩
  | n + 1, .forallE _ b, h => SortTele.sort n b h
  | 0, .bvar _, h | 0, .fvar _ _, h | 0, .const _ _, h | 0, .app _ _, h | 0, .lam _ _, h
  | 0, .forallE _ _, h | 0, .letE _ _ _, h | 0, .lit _, h | 0, .proj _ _ _, h => h.elim
  | _ + 1, .bvar _, h | _ + 1, .fvar _ _, h | _ + 1, .sort _, h | _ + 1, .const _ _, h
  | _ + 1, .app _ _, h | _ + 1, .lam _ _, h | _ + 1, .letE _ _ _, h | _ + 1, .lit _, h
  | _ + 1, .proj _ _ _, h => h.elim

theorem SortTele.rest : ∀ (a b : Nat) (e : Expr), SortTele (a + b) e → SortTele b (piBody a e)
  | 0, b, e, h => by simpa [Sem.piBody] using h
  | a + 1, b, .forallE _ B, h => by
    rw [show a + 1 + b = (a + b) + 1 by omega] at h
    exact SortTele.rest a b B h
  | a + 1, b, .bvar _, h | a + 1, b, .fvar _ _, h | a + 1, b, .sort _, h
  | a + 1, b, .const _ _, h | a + 1, b, .app _ _, h | a + 1, b, .lam _ _, h
  | a + 1, b, .letE _ _ _, h | a + 1, b, .lit _, h | a + 1, b, .proj _ _ _, h => by
    rw [show a + 1 + b = (a + b) + 1 by omega] at h; exact h.elim

theorem SortTele.piBinders_snd : ∀ (n : Nat) (e : Expr), SortTele n e →
    e.piBinders.2 = piBody n e
  | 0, .sort _, _ => rfl
  | n + 1, .forallE _ b, h => by
    simp only [Expr.piBinders, piBody]; exact SortTele.piBinders_snd n b h
  | 0, .bvar _, h | 0, .fvar _ _, h | 0, .const _ _, h | 0, .app _ _, h | 0, .lam _ _, h
  | 0, .forallE _ _, h | 0, .letE _ _ _, h | 0, .lit _, h | 0, .proj _ _ _, h => h.elim
  | _ + 1, .bvar _, h | _ + 1, .fvar _ _, h | _ + 1, .sort _, h | _ + 1, .const _ _, h
  | _ + 1, .app _ _, h | _ + 1, .lam _ _, h | _ + 1, .letE _ _ _, h | _ + 1, .lit _, h
  | _ + 1, .proj _ _ _, h => h.elim

/-- **A telescope over a sort reads as a function space over its universe.** -/
theorem eval_sortTele {n : Nat} {e : Expr} {s : Level} (h : SortTele n e)
    (hs : piBody n e = .sort s) (ρ : Nat → V) :
    eval M φ σ ρ e = piTele (evalTele M φ σ n ρ e) fun _ => (univ (s.eval φ) : V) := by
  rw [eval_piTele n ρ (SortTele.stripPis n e h)]
  exact piTele_congr _ fun as _ => by rw [hs, eval_sort]

theorem defListTeleS_evalTele_pushList (M : Name → List Nat → V) (φ : Name → Nat)
    (σ : Nat → V) (e : Expr) :
    ∀ {k a b : Nat} {ρ : (Fin k → V) → BVarIdx → V}, DefFrame k ρ →
      ConLeche.SetTheory.Tower.DefListTeleS k a b fun env as =>
        evalTele M φ σ b (pushList as (ρ env)) e
  | _, 0, b, _, hρ => DefTeleS.evalTele_apply M φ b e (DefFrame.const σ) hρ
  | _, a + 1, b, ρ, hρ => by
    have hρ' : DefFrame (_ + 1) fun v => push (v 0) (ρ (ftail v)) :=
      DefFrame.push_apply (DefFun.proj 0) ⟨fun i => (hρ.slot i).weaken⟩
    exact defListTeleS_evalTele_pushList M φ σ e (a := a) hρ'

/-- **Split at `a` binders**: the first `a` domains, then the rest under them. -/
theorem eval_sortTele_split {a b : Nat} {e : Expr} {s : Level} (h : SortTele (a + b) e)
    (hs : piBody (a + b) e = .sort s) (ρ : Nat → V) :
    eval M φ σ ρ e = piTele ((evalTele M φ σ a ρ e).append fun as =>
      evalTele M φ σ b (pushList as ρ) (piBody a e)) (fun _ => (univ (s.eval φ) : V))
      (ConLeche.SetTheory.Tower.DefTeleS.append
        (DefTeleS.evalTele_apply M φ a e (DefFrame.const σ) (DefFrame.const ρ))
        (defListTeleS_evalTele_pushList M φ σ (piBody a e) (DefFrame.const ρ)))
      (ConLeche.SetTheory.Tower.DefListFun.constV _) := by
  rw [piTele_append (T := evalTele M φ σ a ρ e)
        (F := fun as => evalTele M φ σ b (pushList as ρ) (piBody a e))
        (B := fun _ => (univ (s.eval φ) : V))
        (hTF := ConLeche.SetTheory.Tower.DefTeleS.append
          (DefTeleS.evalTele_apply M φ a e (DefFrame.const σ) (DefFrame.const ρ))
          (defListTeleS_evalTele_pushList M φ σ (piBody a e) (DefFrame.const ρ)))
        (hB := ConLeche.SetTheory.Tower.DefListFun.constV _)
        (hFas := fun as => DefTeleS.evalTele_apply M φ b (piBody a e)
          (DefFrame.const σ) (DefFrame.const (pushList as ρ)))
        (hBas := fun _ => ConLeche.SetTheory.Tower.DefListFun.constV _),
    eval_piTele a ρ (Rules.stripPis_mono (SortTele.stripPis _ e h) (by omega))]
  refine piTele_congr _ fun as _ => ?_
  rw [piBody_add] at hs
  exact eval_sortTele (SortTele.rest a b e h) hs _

theorem piResidual_eq_instPisWith : ∀ (as : List Expr) (e : Expr),
    ConLeche.piResidual e as = instPisWith as e
  | [], e => by simp [ConLeche.piResidual, instPisWith]
  | a :: as, e => by
    cases e with
    | forallE dom body =>
      simp only [ConLeche.piResidual, instPisWith]; exact piResidual_eq_instPisWith as _
    | _ => simp [ConLeche.piResidual, instPisWith]

end SortTeleEval

/-! ## The family telescope at a key's levels -/

/-- **A recorded member's family telescope at a key's levels** (the old `familyRead`): its stored
type, or its reduct, instantiated at levels `us` of the block's count, is closed, `nP + nIdx`
binders over a sort, a graded type, and reads as the block's telescope at the key's level values
over the block's universe. -/
theorem familyInst {env : Env} (m : EnvModel V env) (hoff : OffBase env m.M)
    {D : LfpDatum V} (hD : D ∈ m.lfpBlocks) {c : Nat} (hc : c < D.k)
    {cv : ConstantVal} {caps : IndCaps} (hf : env.find? (D.member c) = some (.indInfo cv caps))
    {tyC : Expr} (hfam : ConLeche.familyTelescope (pureOps .verified) env cv caps = .ok tyC)
    {us : List Level} (hul : us.length = D.lps.length) (φ : Name → Nat) :
    cv.levelParams = D.lps ∧
    (tyC.instantiateLevelParams cv.levelParams us).hasFvar = false ∧
    (tyC.instantiateLevelParams cv.levelParams us).looseBVarsBounded 0 = true ∧
    SortTele (D.nP + D.nIdx c) (tyC.instantiateLevelParams cv.levelParams us) ∧
    ∀ σ ρ, WellDenotedTy m.M φ σ ρ (tyC.instantiateLevelParams cv.levelParams us) ∧
      eval m.M φ σ ρ (tyC.instantiateLevelParams cv.levelParams us) =
        piTele (D.pars c (keyLv D φ us)) fun ps =>
          piTele (D.ids c (keyLv D φ us) ps) fun _ => (univ (D.w (keyLv D φ us)) : V) := by
  obtain ⟨-, -, hRd, -, -⟩ := m.lfp_ok D hD
  obtain ⟨cv', caps', hf', hlps, -, -, hval, -⟩ := hRd c hc
  rw [hf] at hf'
  obtain ⟨rfl, rfl⟩ : cv = cv' ∧ caps = caps' := by simpa using hf'
  have hwfc := m.wf.consts _ (ConLeche.Env.find?_mem hf)
  have h1 : cv.type.hasFvar = false := hwfc.1
  have h2 : cv.type.allLevelParamsDefined cv.levelParams = true := hwfc.2.1
  have h4 : cv.type.looseBVarsBounded 0 = true := hwfc.2.2.2.1
  have hus : us.length = cv.levelParams.length := by rw [hlps]; exact hul
  have hST := familyTelescope_sortTele hD hc hf hfam
  have hval' : ∀ σ ρ, eval m.M φ σ ρ (cv.type.instantiateLevelParams cv.levelParams us) =
      piTele (D.pars c (keyLv D φ us)) fun ps =>
        piTele (D.ids c (keyLv D φ us) ps) fun _ => (univ (D.w (keyLv D φ us)) : V) := by
    intro σ ρ
    rw [eval_instLevels_assign hus h2 ρ, eval_fvar_irrel h1 σ σ₀, eval_closed h4 ρ ρ₀]
    have := hval (keyLv D φ us)
    unfold keyLv at this ⊢
    rw [hlps]
    exact this
  have hWD : ∀ σ ρ, WellDenotedTy m.M φ σ ρ (cv.type.instantiateLevelParams cv.levelParams us) :=
    fun σ ρ => (m.const_at hf hus φ σ ρ).1
  refine ⟨hlps, ?_⟩
  rcases ConLeche.familyTelescope_cases hfam with ⟨-, rfl⟩ | ⟨-, cvR, hr, rfl⟩
  · exact ⟨by rw [Expr.hasFvar_instantiateLevelParams]; exact h1,
      by rw [Expr.looseBVarsBounded_instantiateLevelParams]; exact h4,
      SortTele.instLevels _ _ hST, fun σ ρ => ⟨hWD σ ρ, hval' σ ρ⟩⟩
  · unfold ConLeche.reducedFormer at hr
    simp only [bind, Except.bind] at hr
    split at hr
    · simp at hr
    rename_i q hq
    obtain ⟨bs, s⟩ := q
    simp only [pure, Except.pure, Except.ok.injEq] at hr
    subst hr
    have hST0 : SortTele (D.nP + D.nIdx c) (closeTelescope bs 0 (.sort s)) := hST
    let φ' := Level.substFn φ cv.levelParams us
    have hfr0 : Frame 0 cv.type := ⟨ConLeche.Expr.WScoped.of_not_hasFvar h1, h4, fun l hl => by
      rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar h1] at hl; exact absurd hl List.not_mem_nil⟩
    have hP : FrameDom m.M φ' (fun _ => True) cv.type := fun σ _ => by
      refine ⟨fun l hl => by
        rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar h1] at hl; exact absurd hl List.not_mem_nil, ?_⟩
      obtain ⟨hw1, hw2⟩ := hWD σ ρ₀
      rw [WD_instLevels] at hw1
      rw [eval_instLevels] at hw2
      exact ⟨hw1, hw2⟩
    obtain ⟨hfC, hC⟩ := whnfTelescope_sem (redSoundS_of m hoff φ') _ 0 cv.type bs s hq hfr0 hP
    have hcl : (closeTelescope bs 0 (.sort s)).hasFvar = false :=
      ConLeche.Expr.not_hasFvar_of_fvarsBelow_zero hfC.1.fvarsBelow
    refine ⟨by rw [Expr.hasFvar_instantiateLevelParams]; exact hcl,
      by rw [Expr.looseBVarsBounded_instantiateLevelParams]; exact hfC.2.1,
      SortTele.instLevels _ _ hST0, fun σ ρ => ?_⟩
    obtain ⟨hc1, hc2⟩ := hC σ trivial
    have heq : eval m.M φ σ ρ ((closeTelescope bs 0 (.sort s)).instantiateLevelParams
        cv.levelParams us) = eval m.M φ σ ρ (cv.type.instantiateLevelParams cv.levelParams us) := by
      rw [eval_instLevels, eval_instLevels, eval_closed hfC.2.1 ρ ρ₀, eval_closed h4 ρ ρ₀]
      exact hc2
    have hwd : WellDenoted m.M φ σ ρ ((closeTelescope bs 0 (.sort s)).instantiateLevelParams
        cv.levelParams us) := by
      rw [WD_instLevels, WD_closed hfC.2.1 ρ ρ₀]; exact hc1
    exact ⟨⟨hwd, by rw [heq]; exact (hWD σ ρ).2⟩, by rw [heq]; exact hval' σ ρ⟩

/-! ## The key's parameters against the family telescope -/

theorem checkSpineAt_certs {env : Env} {d : Nat} :
    ∀ {ds : List Expr} {T : Expr},
      ConLeche.checkSpineAt (pureOps .verified) env d T ds = .ok () →
      ConLeche.Rules.CertsF env d T ds
  | [], _, _ => .nil
  | a :: as, T, h => by
    unfold ConLeche.checkSpineAt at h
    split at h
    · obtain ⟨ta, hta, h⟩ := ConLeche.exceptBind_ok h
      obtain ⟨b, hb, h⟩ := ConLeche.exceptBind_ok h
      cases b with
      | false => simp [throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at h
      | true =>
        simp only [↓reduceIte] at h
        exact .cert (ConLeche.Rules.inferTypeCore_bridge hta) (ConLeche.Rules.isDefEqCore_bridge hb)
          (checkSpineAt_certs h)
    · simp [throw, throwThe, MonadExceptOf.throw] at h

theorem familyKeyCheck_inv {env : Env} {find? : Name → Option ConstantInfo} {d : Nat} {c : Name}
    {cv : ConstantVal} {caps : IndCaps} (hf : find? c = some (.indInfo cv caps)) {us : List Level}
    {ds : List Expr}
    (h : ConLeche.familyKeyCheck (pureOps .verified) env find? d c us ds = .ok ()) :
    ∃ tyC, ConLeche.familyTelescope (pureOps .verified) env cv caps = .ok tyC ∧
      ConLeche.checkSpineAt (pureOps .verified) env d
        (tyC.instantiateLevelParams cv.levelParams us) ds = .ok () := by
  unfold ConLeche.familyKeyCheck at h
  rw [hf] at h
  simp only [Bind.bind, Except.bind] at h
  split at h
  · split at h
    · simp at h
    rename_i tyC hfam
    exact ⟨tyC, hfam, h⟩
  · simp [throw, throwThe, MonadExceptOf.throw] at h

/-! ## The key's instance type -/

theorem fvarLeaves_instPisWith : ∀ {as : List Expr} {e r : Expr}, instPisWith as e = some r →
    ∀ l ∈ r.fvarLeaves, l ∈ e.fvarLeaves ∨ ∃ a ∈ as, l ∈ a.fvarLeaves
  | [], e, r, h, l, hl => by
    simp only [instPisWith, Option.some.injEq] at h; subst h; exact Or.inl hl
  | a :: as, .forallE t b, r, h, l, hl => by
    rcases fvarLeaves_instPisWith (as := as) (e := b.instantiate1 a) h l hl with h1 | ⟨x, hx, h2⟩
    · rcases Expr.fvarLeaves_instantiate1 b 0 h1 with h3 | h3
      · exact Or.inl (by simp [Expr.fvarLeaves, h3])
      · exact Or.inr ⟨a, List.mem_cons_self, h3⟩
    · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, h2⟩
  | _ :: _, .bvar _, _, h, _, _ | _ :: _, .fvar _ _, _, h, _, _ | _ :: _, .sort _, _, h, _, _
  | _ :: _, .const _ _, _, h, _, _ | _ :: _, .app _ _, _, h, _, _ | _ :: _, .lam _ _, _, h, _, _
  | _ :: _, .letE _ _ _, _, h, _, _ | _ :: _, .lit _, _, h, _, _
  | _ :: _, .proj _ _ _, _, h, _, _ => by simp [instPisWith] at h

/-- A telescope over a sort whose domains have no occurrence in `[lo, hi)` has none. -/
theorem SortTele.nestOcc : ∀ (n : Nat) (e : Expr) {names : List Name} {lo hi : Nat},
    SortTele n e → (e.piBinders.1.any fun b => b.nestOcc names lo hi) = false →
    e.nestOcc names lo hi = false
  | 0, .sort _, _, _, _, _, _ => by simp [Expr.nestOcc]
  | n + 1, .forallE t b, _, _, _, h, hocc => by
    simp only [Expr.piBinders, List.any_cons, Bool.or_eq_false_iff] at hocc
    simp only [Expr.nestOcc, hocc.1, Bool.false_or]
    exact SortTele.nestOcc n b h hocc.2
  | 0, .bvar _, _, _, _, h, _ | 0, .fvar _ _, _, _, _, h, _ | 0, .const _ _, _, _, _, h, _
  | 0, .app _ _, _, _, _, h, _ | 0, .lam _ _, _, _, _, h, _ | 0, .forallE _ _, _, _, _, h, _
  | 0, .letE _ _ _, _, _, _, h, _ | 0, .lit _, _, _, _, h, _ | 0, .proj _ _ _, _, _, _, h, _
  | _ + 1, .bvar _, _, _, _, h, _ | _ + 1, .fvar _ _, _, _, _, h, _ | _ + 1, .sort _, _, _, _, h, _
  | _ + 1, .const _ _, _, _, _, h, _ | _ + 1, .app _ _, _, _, _, h, _
  | _ + 1, .lam _ _, _, _, _, h, _ | _ + 1, .letE _ _ _, _, _, _, h, _
  | _ + 1, .lit _, _, _, _, h, _ | _ + 1, .proj _ _ _, _, _, _, h, _ => h.elim

/-- **A container key's instance type, read** (see the module docstring): `cty` is closed below
the key's scope, its leaves the key's parameters', `nIdx` binders over the block's sort-checked
sort (`Level.isEquiv`), its domains hole-free; at every frame placing and grading the key's
parameters it is graded, and where they fit the block's parameters it reads as the block's index
telescope at their values over the block's universe. -/
theorem keyInstS {env : Env} (m : EnvModel V env) (hoff : OffBase env m.M) {ctx : NestCtx}
    (hfind : ∀ n, ctx.find? n = env.find? n) {D : LfpDatum V} (hD : D ∈ m.lfpBlocks) {c : Nat}
    (hc : c < D.k) {hi : Nat} {us : List Level} {ds : List Expr} {nI : Nat} {cty : Expr}
    (hnI : ConLeche.nestInstType (m := CheckM) ctx (pureOps .verified) env hi
      ⟨D.member c, us, ds⟩ = .ok (nI, cty))
    (hkey : ConLeche.familyKeyCheck (pureOps .verified) env ctx.find? hi (D.member c) us ds
      = .ok ())
    (hul : us.length = D.lps.length) (hdl : ds.length = D.nP) (hds : KeyArgsOk ds hi) :
    cty.looseBVarsBounded 0 = true ∧ Expr.WScoped hi cty ∧
    (∀ l ∈ cty.fvarLeaves, ∃ x ∈ ds, l ∈ x.fvarLeaves) ∧ nI = D.nIdx c ∧
    SortTele (D.nIdx c) cty ∧
    (∃ s, piBody (D.nIdx c) cty = .sort s ∧ Level.isEquiv s ctx.sort = some true) ∧
    cty.nestOcc ctx.names ctx.nP hi = false ∧
    ∀ (φ : Name → Nat) (σ : Nat → V), (∀ x ∈ ds, FvarsOk m.M φ σ x ∧ WellDenoted m.M φ σ ρ₀ x) →
      WellDenoted m.M φ σ ρ₀ cty ∧
      (FitsS (D.params (keyLv D φ us)) (keyVals m.M φ ds σ) →
        eval m.M φ σ ρ₀ cty = piTele (D.ids c (keyLv D φ us) (keyVals m.M φ ds σ))
          fun _ => (univ (D.w (keyLv D φ us)) : V)) := by
  obtain ⟨cvC, capsC, tyC, hfC0, hfam, hF⟩ := ConLeche.nestInstType_inv hnI
  have hfC : env.find? (D.member c) = some (.indInfo cvC capsC) := by rw [← hfind]; exact hfC0
  obtain ⟨tyC₂, hfam₂, hspine⟩ := familyKeyCheck_inv hfC0 hkey
  have htt : tyC₂ = tyC := by rw [hfam] at hfam₂; exact (Except.ok.inj hfam₂).symm
  rw [htt] at hspine
  obtain ⟨hlps, hcl, hbcl, hST, -⟩ := familyInst m hoff hD hc hfC hfam hul (fun _ => 0)
  have hinst : instPisWith ds (tyC.instantiateLevelParams cvC.levelParams us) = some cty := hF.inst
  have hST' : SortTele (ds.length + D.nIdx c) (tyC.instantiateLevelParams cvC.levelParams us) := by
    rw [hdl]; exact hST
  have hSTc : SortTele (D.nIdx c) cty := SortTele.instPisWith ds _ _ _ hST' hinst
  have hnIc : nI = D.nIdx c := hF.count.trans (SortTele.piBinders _ _ hSTc)
  obtain ⟨s, hs, hiso⟩ := hF.sort
  have hsc : piBody (D.nIdx c) cty = .sort s := by rw [← SortTele.piBinders_snd _ _ hSTc]; exact hs
  have hocc : cty.nestOcc ctx.names ctx.nP hi = false :=
    SortTele.nestOcc _ _ hSTc hF.occ
  have hleaves : ∀ l ∈ cty.fvarLeaves, ∃ x ∈ ds, l ∈ x.fvarLeaves := fun l hl => by
    rcases fvarLeaves_instPisWith hinst l hl with h | h
    · rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar hcl] at h; exact absurd h List.not_mem_nil
    · exact h
  refine ⟨ConLeche.looseBVarsBounded_instPisWith (fun x hx => (hds x hx).1) hbcl hinst,
    ConLeche.wscoped_instPisWith (fun x hx => (hds x hx).2.1)
      (ConLeche.Expr.WScoped.of_not_hasFvar hcl) hinst, hleaves, hnIc, hSTc, ⟨s, hsc, hiso⟩, hocc,
    fun φ σ hσ => ?_⟩
  obtain ⟨-, -, -, -, hsem⟩ := familyInst m hoff hD hc hfC hfam hul φ
  have hnl : (tyC.instantiateLevelParams cvC.levelParams us).fvarLeaves = [] :=
    Expr.fvarLeaves_eq_nil_of_not_hasFvar hcl
  have hfrT : Frame hi (tyC.instantiateLevelParams cvC.levelParams us) :=
    ⟨ConLeche.Expr.WScoped.of_not_hasFvar hcl, hbcl, fun l hl => by
      rw [hnl] at hl; exact absurd hl List.not_mem_nil⟩
  obtain ⟨-, hpeel⟩ := Rules.certsF_sound m (rulesInputsS_of m hoff φ) (checkSpineAt_certs hspine)
    hfrT (fun x hx => ⟨(hds x hx).2.1, (hds x hx).1, (hds x hx).2.2⟩) σ
    (fun l hl => by rw [hnl] at hl; exact absurd hl List.not_mem_nil) (fun x hx => (hσ x hx).1)
    (hsem σ ρ₀).1.1
  have hwd : WellDenoted m.M φ σ ρ₀ cty :=
    Rules.WD_of_peelFit ds hpeel (by rw [piResidual_eq_instPisWith]; exact hinst)
  refine ⟨hwd, fun hfit => ?_⟩
  have hstrip : ((tyC.instantiateLevelParams cvC.levelParams us).stripPis ds.length).isSome = true :=
    Rules.stripPis_mono (SortTele.stripPis _ _ hST') (by omega)
  have hfitT := Rules.fitsS_of_peelFit ds (fun a ha => (hds a ha).1) hstrip hpeel
  obtain ⟨⟨doms, rest⟩, hpa, hrest⟩ : ∃ p, Expr.instPisAt ds
      (tyC.instantiateLevelParams cvC.levelParams us) = some p ∧ p.2 = cty := by
    rw [ConLeche.instPisWith_eq_instPisAt] at hinst
    obtain ⟨p, hp, hp2⟩ := Option.map_eq_some_iff.mp hinst
    exact ⟨p, hp, hp2⟩
  simp only at hrest
  subst hrest
  obtain ⟨hR, -⟩ := eval_instPisAt (M := m.M) (φ := φ) (σ := σ) ds ρ₀
    (fun a ha => (hds a ha).1) hstrip hpa
  obtain ⟨s', hs'⟩ := SortTele.sort _ _ hST'
  have hE := eval_sortTele_split (M := m.M) (φ := φ) (σ := σ) hST' hs' ρ₀
  rw [(hsem σ ρ₀).2] at hE
  rw [show (piTele (D.pars c (keyLv D φ us)) fun ps =>
      piTele (D.ids c (keyLv D φ us) ps) fun _ => (univ (D.w (keyLv D φ us)) : V)) =
      piTele ((D.pars c (keyLv D φ us)).append (D.ids c (keyLv D φ us)))
        (fun _ => (univ (D.w (keyLv D φ us)) : V)) from
      (piTele_append (D.pars c (keyLv D φ us)) (D.ids c (keyLv D φ us))
        (fun _ => (univ (D.w (keyLv D φ us)) : V))
        (hTF := ConLeche.SetTheory.Tower.DefTeleS.append (D.pars_def c (keyLv D φ us))
          (ConLeche.SetTheory.Tower.DefListTeleS.lfpDatum_ids D c (keyLv D φ us)))
        (hB := ConLeche.SetTheory.Tower.DefListFun.constV _)
        (hFas := D.ids_def_at c (keyLv D φ us))
        (hBas := fun _ => ConLeche.SetTheory.Tower.DefListFun.constV _)).symm] at hE
  rw [hdl] at hE hfitT hR hs'
  have hpars : FitsS (D.pars c (keyLv D φ us)) (keyVals m.M φ ds σ) :=
    ((m.lfp_ok D hD).1.parsFit c hc _ _).mpr hfit
  have htail := piTele_univ_tail_eq
    (F := fun as => evalTele m.M φ σ (D.nIdx c) (pushList as ρ₀)
      (piBody D.nP (tyC.instantiateLevelParams cvC.levelParams us)))
    (F' := D.ids c (keyLv D φ us))
    (hFas := DefTeleS.evalTele_apply m.M φ (D.nIdx c)
      (piBody D.nP (tyC.instantiateLevelParams cvC.levelParams us))
      (DefFrame.const σ) (DefFrame.const (pushList (keyVals m.M φ ds σ) ρ₀)))
    (hF'as := D.ids_def_at c (keyLv D φ us) (keyVals m.M φ ds σ))
    hE.symm hfitT hpars
  rw [hR]
  rw [piBody_add] at hs'
  rw [eval_sortTele (SortTele.rest _ _ _ (by rw [← hdl]; exact hST')) hs']
  exact htail

/-- **N3**: at an index fit, the block's universe is the walk context's sort. -/
theorem keyInst_sort {env : Env} (m : EnvModel V env) {ctx : NestCtx} {D : LfpDatum V} {c : Nat}
    {us : List Level} {ds : List Expr} {cty : Expr}
    (hSTc : SortTele (D.nIdx c) cty)
    (hsort : ∃ s, piBody (D.nIdx c) cty = .sort s ∧ Level.isEquiv s ctx.sort = some true)
    {φ : Name → Nat} {σ : Nat → V}
    (heq : eval m.M φ σ ρ₀ cty = piTele (D.ids c (keyLv D φ us) (keyVals m.M φ ds σ))
      fun _ => (univ (D.w (keyLv D φ us)) : V))
    {is : List V} (his : FitsS (D.ids c (keyLv D φ us) (keyVals m.M φ ds σ)) is) :
    D.w (keyLv D φ us) = ctx.sort.eval φ := by
  obtain ⟨s, hs, hiso⟩ := hsort
  rw [eval_sortTele hSTc hs] at heq
  rw [(piTele_univ_fitsS_of_eq heq.symm his).2]
  exact ConLeche.Level.isEquiv_sound hiso φ

end ConLeche.Model
