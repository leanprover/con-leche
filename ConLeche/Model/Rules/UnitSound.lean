module

public import ConLeche.Model.Rules.Kit
import ConLeche.Model.Rules.OpenKit
import ConLeche.Model.Rules.CertsSound
import ConLeche.Verify.InstSpine
import ConLeche.Verify.EnvWF

public section

/-!
# Unit-likeness and the η-expansion over `eval` (task NOTERM, wave B)

`Model/Rules/UnitSound.lean` on values.  The η-expansion and a unit-like ∀ open the ∀ at a
value of its domain and compare the applications (`piV_ext`).  An instance of an η family is
the constructor at the parameters and its own projections (the table's η law), and that spine
fits the constructor's telescope (the coherence law); past the parameters it fits the field
telescope the checker walks (`unitTele_fit`), whose fields are propositions or unit-like, so
two members' projections coincide.
-/

namespace ConLeche.Model.Rules
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal ProjTable IndCaps BVarIdx push ρ₀ σ₀)
open ConLeche.SetTheory.Tower (TeleS FitsS)
open ConLeche.Rules

universe w

variable {V : Type w} [SetTheory V] {M : Name → List Nat → V} {φ : Name → Nat}

/-- **Two members of a function space whose fibres are types are equal where all their
applications are.** -/
theorem piV_ext {A f g : V} {B : V → V} {hS : HasSigmaPairs A B}
    (hf : f ∈ˢ piV A B hS) (hg : g ∈ˢ piV A B hS)
    (hB : ∀ x, x ∈ˢ A → IsTy (B x)) (h : ∀ x, x ∈ˢ A → app f x = app g x) : f = g := by
  rw [← lamV_eta hf hB, ← lamV_eta hg hB]
  exact lamV_congr h

/-- The frame of a side applied to the opened variable. -/
theorem Frame.app_fvar {d : Nat} {a dom : Expr} (ha : Frame d a) (hdom : Frame d dom) :
    Frame (d + 1) (.app a (.fvar d dom)) := by
  obtain ⟨hwa, hba, hLa⟩ := ha
  obtain ⟨hwd, hbd, hLd⟩ := hdom
  refine ⟨?_, by simp [Expr.looseBVarsBounded, hba], fun l hl => ?_⟩
  · simp only [Expr.WScoped]
    exact ⟨Expr.WScoped.mono (by omega) hwa, by omega, hwd⟩
  · rw [ConLeche.Expr.fvarLeaves] at hl
    rcases List.mem_append.mp hl with h2 | h2
    · exact hLa l h2
    · rw [ConLeche.Expr.fvarLeaves] at h2
      rcases List.mem_cons.mp h2 with rfl | h3
      · exact hbd
      · exact hLd l h3

/-- **The opened application**: a side applied to the variable of a graded domain, at a value
`z` of it placed at level `d`: placed, its value the application, graded where the side is a
member of the function space. -/
theorem open_app {d : Nat} {a dom : Expr} {σ : Nat → V} (hfa : Frame d a) (hfd : Frame d dom)
    (hσa : FvarsOk M φ σ a) (hσd : FvarsOk M φ σ dom) (hokd : WellDenotedTy M φ σ ρ₀ dom)
    {z : V} (hz : z ∈ˢ eval M φ σ ρ₀ dom) :
    FvarsOk M φ (setF σ d z) (.app a (.fvar d dom)) ∧
      eval M φ (setF σ d z) ρ₀ (.app a (.fvar d dom)) = SetTheory.app (eval M φ σ ρ₀ a) z ∧
      (∀ (B : V → V) {hS : HasSigmaPairs (eval M φ σ ρ₀ dom) B}, WellDenoted M φ σ ρ₀ a →
        eval M φ σ ρ₀ a ∈ˢ piV (eval M φ σ ρ₀ dom) B hS →
        WellDenoted M φ (setF σ d z) ρ₀ (.app a (.fvar d dom))) := by
  have hag : ∀ l, l < d → setF σ d z l = σ l := fun l hl => setF_lt z hl
  have hfba : Expr.fvarsBelow d a := hfa.1.fvarsBelow
  refine ⟨fun l hl => ?_, by rw [eval_app, eval_fvar, setF_same, eval_congr_σ hag _ hfba],
    fun B {hS} hwa hmem => ?_⟩
  · rw [ConLeche.Expr.fvarLeaves] at hl
    rcases List.mem_append.mp hl with h2 | h2
    · exact FvarsOk.congr_below hag hfa.1 hσa l h2
    · rw [ConLeche.Expr.fvarLeaves] at h2
      rcases List.mem_cons.mp h2 with rfl | h3
      · refine ⟨?_, ?_, ?_⟩
        · show setF σ d z d ∈ˢ _
          rw [setF_same, eval_congr_σ hag _ hfd.1.fvarsBelow]; exact hz
        · exact (WD_congr_σ hag _ hfd.1.fvarsBelow).mpr hokd.1
        · rw [eval_congr_σ hag _ hfd.1.fvarsBelow]; exact hokd.2
      · exact FvarsOk.congr_below hag hfd.1 hσd l h3
  · rw [WD_app]
    refine ⟨(WD_congr_σ hag _ hfba).mpr hwa, by simp, ?_⟩
    rw [eval_fvar, setF_same, eval_congr_σ hag _ hfba]
    exact appliesTo_of_mem_piV hmem hokd.2 hz

/-! ## The η-expansion -/

theorem DefEqExpand.done_sound {d : Nat} {a b T : Expr} (h : DefEqSem M φ d a b) :
    DefEqExpandSem M φ d a b T := by
  intro hfa hfb _ σ hσa hσb _ hwa hwb hokT hma hmb
  exact IsTy.eq_of_ne_pt hokT.2 hma hmb fun hna hnb => h hfa hfb σ hσa hσb hwa hwb hna hnb

/-- One binder: both sides applied to the variable of the ∀'s domain are members of its
fibre, equal at every value of it (`piV_ext`). -/
theorem DefEqExpand.step_sound {d : Nat} {a b dom body : Expr}
    (ih : DefEqExpandSem M φ (d + 1) (.app a (.fvar d dom)) (.app b (.fvar d dom))
      (body.instantiate1 (.fvar d dom))) :
    DefEqExpandSem M φ d a b (.forallE dom body) := by
  intro hfa hfb hfT σ hσa hσb hσT hwa hwb hokT hma hmb
  obtain ⟨hfd, hwbd, hbbd, hLbd, hsd, hsb⟩ := Frame.binder (Or.inr rfl) hfT
  have hpi := hokT.1
  rw [WD_forallE] at hpi
  obtain ⟨hwd, htyd, hwB, htyB⟩ := hpi
  have hokd : WellDenotedTy M φ σ ρ₀ dom := ⟨hwd, htyd⟩
  rw [eval_forallE] at hma hmb
  refine piV_ext hma hmb htyB fun z hz => ?_
  obtain ⟨hσA, hiA, hwA⟩ := open_app hfa hfd hσa (hσT.of_subset hsd) hokd hz
  obtain ⟨hσB, hiB, hwB'⟩ := open_app hfb hfd hσb (hσT.of_subset hsd) hokd hz
  have h := ih (Frame.app_fvar hfa hfd) (Frame.app_fvar hfb hfd) (Frame.open hfd hwbd hbbd hLbd)
    (setF σ d z) hσA hσB (FvarsOk.open (hσT.of_subset hsd) (hσT.of_subset hsb) hfd.1 hwbd hz hokd)
    (hwA _ hwa hma) (hwB' _ hwb hmb)
    ⟨(WD_open hwbd.fvarsBelow z ρ₀).mpr (hwB z hz),
      by rw [eval_open hwbd.fvarsBelow]; exact htyB z hz⟩
    (by rw [hiA, eval_open hwbd.fvarsBelow]; exact app_mem_piV hma hz)
    (by rw [hiB, eval_open hwbd.fvarsBelow]; exact app_mem_piV hmb hz)
  rwa [hiA, hiB] at h

/-- **η of a partially applied constructor**: two neutral sides that are not the point are
members of their io-inferred types, which the comparison makes one. -/
theorem DefEq.etaExpand_sound {d : Nat} {a ta b tb : Expr}
    (hna : a.ioNeutral = true) (hnb : b.ioNeutral = true)
    (hta : InferSemIO M φ d a ta) (htb : InferSemIO M φ d b tb)
    (hd : DefEqSem M φ d tb ta) (hex : DefEqExpandSem M φ d a b ta) :
    DefEqSem M φ d a b := by
  intro hfa hfb σ hσa hσb hwa hwb hna' hnb'
  obtain ⟨hfta, hsuba, hXA⟩ := hta hfa
  obtain ⟨hftb, hsubb, hXB⟩ := htb hfb
  have hmA : IOMem M φ σ ρ₀ ta (eval M φ σ ρ₀ a) := by
    rcases (hXA σ hσa hwa).2 hna with h | h
    · exact absurd h hna'
    · exact h
  have hmB : IOMem M φ σ ρ₀ tb (eval M φ σ ρ₀ b) := by
    rcases (hXB σ hσb hwb).2 hnb with h | h
    · exact absurd h hnb'
    · exact h
  have heq := hd hftb hfta σ (hσb.of_subset hsubb) (hσa.of_subset hsuba) hmB.1.1 hmA.1.1
    hmB.1.2.ne_pt hmA.1.2.ne_pt
  exact hex hfa hfb hfta σ hσa hσb (hσa.of_subset hsuba) hwa hwb hmA.1 hmA.2 (heq ▸ hmB.2)

/-! ## A unit-like ∀, the field telescope -/

theorem UnitLike.pi_sound {d : Nat} {T dom body : Expr}
    (hr : RedSem M φ d T (.forallE dom body))
    (ih : UnitLikeSem M φ (d + 1) (body.instantiate1 (.fvar d dom))) :
    UnitLikeSem M φ d T := by
  intro hfT σ hσT hokT x y hx hy
  obtain ⟨hfW, hsubW, hY⟩ := hr hfT
  obtain ⟨hokW, heqW⟩ := hY σ hσT hokT.1 hokT.2.ne_pt
  have hσW := hσT.of_subset hsubW
  obtain ⟨hfd, hwbd, hbbd, hLbd, hsd, hsb⟩ := Frame.binder (Or.inr rfl) hfW
  rw [WD_forallE] at hokW
  obtain ⟨hwd, htyd, hwB, htyB⟩ := hokW
  rw [heqW, eval_forallE] at hx hy
  refine piV_ext hx hy htyB fun z hz => ?_
  have h := ih (Frame.open hfd hwbd hbbd hLbd) (setF σ d z)
    (FvarsOk.open (hσW.of_subset hsd) (hσW.of_subset hsb) hfd.1 hwbd hz ⟨hwd, htyd⟩)
    ⟨(WD_open hwbd.fvarsBelow z ρ₀).mpr (hwB z hz),
      by rw [eval_open hwbd.fvarsBelow]; exact htyB z hz⟩
    (SetTheory.app x z) (SetTheory.app y z)
  rw [eval_open hwbd.fvarsBelow] at h
  exact h (app_mem_piV hx hz) (app_mem_piV hy hz)

theorem UnitFields.nil_sound {d : Nat} {tele : Expr} : UnitFieldsSem M φ d tele 0 := by
  intro _ _ _ _ xs ys hx hy
  rw [List.length_eq_zero_iff.mp hx.length_eq, List.length_eq_zero_iff.mp hy.length_eq]

/-- **A field and the rest**: the field's values are equal by `hfield`, and the rest fits the
body opened at that value. -/
theorem UnitFields.cons_sound {d n : Nat} {dom body : Expr}
    (hfield : Frame d dom → ∀ σ : Nat → V, FvarsOk M φ σ dom → WellDenotedTy M φ σ ρ₀ dom →
      ∀ x y : V, x ∈ˢ eval M φ σ ρ₀ dom → y ∈ˢ eval M φ σ ρ₀ dom → x = y)
    (ih : UnitFieldsSem M φ (d + 1) (body.instantiate1 (.fvar d dom)) n) :
    UnitFieldsSem M φ d (.forallE dom body) (n + 1) := by
  intro hfT σ hσT hokT xs ys hfx hfy
  obtain ⟨hfd, hwbd, hbbd, hLbd, hsd, hsb⟩ := Frame.binder (Or.inr rfl) hfT
  rw [WD_forallE] at hokT
  obtain ⟨hwd, htyd, hwB, -⟩ := hokT
  cases xs with
  | nil => exact nomatch hfx
  | cons x xs' =>
    cases ys with
    | nil => exact nomatch hfy
    | cons y ys' =>
      simp only [evalTele, FitsS_cons] at hfx hfy
      obtain rfl : x = y := hfield hfd σ (hσT.of_subset hsd) ⟨hwd, htyd⟩ x y hfx.1 hfy.1
      have hrest := ih (Frame.open hfd hwbd hbbd hLbd) (setF σ d x)
        (FvarsOk.open (hσT.of_subset hsd) (hσT.of_subset hsb) hfd.1 hwbd hfx.1 ⟨hwd, htyd⟩)
        ((WD_open hwbd.fvarsBelow x ρ₀).mpr (hwB x hfx.1)) xs' ys'
      obtain ⟨-, htele, -⟩ := evalTele_instantiate1 (M := M) (φ := φ) (σ := setF σ d x)
        (a := .fvar d dom) (by simp [Expr.looseBVarsBounded]) n body 0 ρ₀
        (stripPis_of_fits n _ hfx.2)
      rw [htele, eval_fvar, setF_same, instE_zero,
        evalTele_congr_σ (fun l hl => setF_lt x hl) n _ hwbd.fvarsBelow] at hrest
      rw [hrest hfx.2 hfy.2]

/-- A proposition's field: its io claim is the point. -/
theorem UnitFields.prop_sound {d n : Nat} {dom body : Expr} (hpt : PropPt M φ d dom)
    (ih : UnitFieldsSem M φ (d + 1) (body.instantiate1 (.fvar d dom)) n) :
    UnitFieldsSem M φ d (.forallE dom body) (n + 1) :=
  UnitFields.cons_sound (fun hfd σ hσd hokd x y hx hy => by
    rw [hpt hfd σ x hσd (Or.inr (Or.inl ⟨hokd, hx⟩)),
      hpt hfd σ y hσd (Or.inr (Or.inl ⟨hokd, hy⟩))]) ih

/-- A unit-like field. -/
theorem UnitFields.unit_sound {d n : Nat} {dom body : Expr} (hu : UnitLikeSem M φ d dom)
    (ih : UnitFieldsSem M φ (d + 1) (body.instantiate1 (.fvar d dom)) n) :
    UnitFieldsSem M φ d (.forallE dom body) (n + 1) :=
  UnitFields.cons_sound (fun hfd σ hσd hokd x y hx hy => hu hfd σ hσd hokd x y hx hy) ih

/-! ## The field telescope of an instance -/

/-- Instantiation commutes with a peel, at the cursor moved past the peeled binders. -/
theorem peelPis_instantiate1 {a : Expr} :
    ∀ (k : Nat) {B F : Expr} (c : Nat), Expr.peelPis k B = some F →
      Expr.peelPis k (B.instantiate1 a c) = some (F.instantiate1 a (c + k))
  | 0, B, F, c, h => by
    simp only [Expr.peelPis, Option.some.injEq] at h ⊢; rw [h]; rfl
  | k + 1, .forallE X Y, F, c, h => by
    have := peelPis_instantiate1 (a := a) k (c + 1) h
    simpa [Expr.instantiate1, Expr.peelPis, Nat.add_assoc, Nat.add_comm 1 k] using this
  | _ + 1, .bvar _, _, _, h | _ + 1, .fvar _ _, _, _, h | _ + 1, .sort _, _, _, h
  | _ + 1, .const _ _, _, _, h | _ + 1, .app _ _, _, _, h | _ + 1, .lam _ _, _, _, h
  | _ + 1, .letE _ _ _, _, _, h | _ + 1, .lit _, _, _, h
  | _ + 1, .proj _ _ _, _, _, h => nomatch h

/-- One parameter substituted: the field telescope of the rest. -/
theorem unitFieldTele_cons {A B tele a : Expr} {as : List Expr} :
    ConLeche.unitFieldTele (.forallE A B) (as.length + 1) (a :: as) = some tele →
      ConLeche.unitFieldTele (B.instantiate1 a 0) as.length as = some tele := by
  rw [ConLeche.unitFieldTele_eq, ConLeche.unitFieldTele_eq]
  intro h
  cases hb : Expr.peelPis as.length B with
  | none => simp [Expr.peelPis, hb] at h
  | some F =>
    simp only [Expr.peelPis, hb, Option.map_some, Option.some.injEq,
      List.length_cons, Nat.add_sub_cancel] at h
    rw [peelPis_instantiate1 as.length 0 hb, Nat.zero_add]
    simp only [Option.map_some, Option.some.injEq]
    rw [← h]
    rfl

theorem unitFieldTele_nil {cty tele : Expr} (h : ConLeche.unitFieldTele cty 0 [] = some tele) :
    tele = cty := by
  rw [ConLeche.unitFieldTele_eq] at h
  simp only [Expr.peelPis, Option.map_some, Option.some.injEq] at h
  rw [← h]; rfl

theorem looseBVarsBounded_peelPis :
    ∀ (k : Nat) {e r : Expr} {j : Nat}, e.looseBVarsBounded j = true →
      Expr.peelPis k e = some r → r.looseBVarsBounded (j + k) = true
  | 0, e, r, j, he, h => by
    simp only [Expr.peelPis, Option.some.injEq] at h; rw [← h]; exact he
  | k + 1, .forallE _ b, r, j, he, h => by
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at he
    have := looseBVarsBounded_peelPis k he.2 h
    rwa [Nat.add_assoc, Nat.add_comm 1 k] at this
  | _ + 1, .bvar _, _, _, _, h | _ + 1, .fvar _ _, _, _, _, h | _ + 1, .sort _, _, _, _, h
  | _ + 1, .const _ _, _, _, _, h | _ + 1, .app _ _, _, _, _, h | _ + 1, .lam _ _, _, _, _, h
  | _ + 1, .letE _ _ _, _, _, _, h | _ + 1, .lit _, _, _, _, h
  | _ + 1, .proj _ _ _, _, _, _, h => nomatch h

/-- **The field telescope's frame**: a closed constructor type at closed arguments gives a
closed telescope whose leaves are the arguments'. -/
theorem unitFieldTele_frame {cty tele : Expr} {args : List Expr}
    (hc : cty.hasFvar = false) (hb : cty.looseBVarsBounded 0 = true)
    (hargs : ∀ a ∈ args, a.looseBVarsBounded 0 = true)
    (h : ConLeche.unitFieldTele cty args.length args = some tele) :
    tele.looseBVarsBounded 0 = true ∧
      ∀ l ∈ tele.fvarLeaves, ∃ a ∈ args, l ∈ a.fvarLeaves := by
  rw [ConLeche.unitFieldTele_eq] at h
  cases hp : Expr.peelPis args.length cty with
  | none => rw [hp] at h; exact nomatch h
  | some body =>
    rw [hp] at h
    obtain rfl := Option.some.inj h
    have hbb : body.looseBVarsBounded args.length = true := by
      simpa using looseBVarsBounded_peelPis args.length hb hp
    refine ⟨ConLeche.instSpine_closed hargs hbb, fun l hl => ?_⟩
    rcases ConLeche.fvarLeaves_instSpine _ hl with hl' | hl'
    · rw [ConLeche.Expr.fvarLeaves_eq_nil_of_not_hasFvar (ConLeche.hasFvar_peelPis hc hp)] at hl'
      exact absurd hl' List.not_mem_nil
    · exact hl'

/-- **The fit through the parameters**: a spine fitting the constructor's telescope at the
instance's parameter values fits, past them, the field telescope with the parameters
substituted, which is graded. -/
theorem unitTele_fit {σ : Nat → V} :
    ∀ (targs : List Expr) {cty tele : Expr} (L : List V),
      ConLeche.unitFieldTele cty targs.length targs = some tele →
      (∀ a ∈ targs, a.looseBVarsBounded 0 = true ∧ WellDenoted M φ σ ρ₀ a) →
      WellDenoted M φ σ ρ₀ cty →
      FitsS (evalTele M φ σ (targs.length + L.length) ρ₀ cty)
        (targs.map (eval M φ σ ρ₀) ++ L) →
      WellDenoted M φ σ ρ₀ tele ∧ FitsS (evalTele M φ σ L.length ρ₀ tele) L
  | [], cty, tele, L, h, _, hw, hf => by
    obtain rfl := unitFieldTele_nil h
    rw [List.length_nil, Nat.zero_add] at hf
    exact ⟨hw, by simpa using hf⟩
  | a :: as, cty, tele, L, h, hargs, hw, hf => by
    cases cty with
    | forallE A B =>
      have h' := unitFieldTele_cons (by simpa using h)
      obtain ⟨hba, hwa⟩ := hargs a List.mem_cons_self
      rw [List.length_cons, Nat.add_right_comm] at hf
      simp only [List.map_cons, List.cons_append, evalTele, FitsS_cons] at hf
      rw [WD_forallE] at hw
      obtain ⟨-, -, hwB, -⟩ := hw
      obtain ⟨hmem, hf'⟩ := hf
      have hs := stripPis_of_fits _ _ hf'
      obtain ⟨-, htele, -⟩ := evalTele_instantiate1 (M := M) (φ := φ) (σ := σ) hba _ B 0 ρ₀ hs
      rw [instE_zero] at htele
      exact unitTele_fit as L h' (fun x hx => hargs x (List.mem_cons_of_mem _ hx))
        ((WD_inst0 hba B hwa).mpr (hwB _ hmem)) (by rw [htele]; exact hf')
    | _ => simp [ConLeche.unitFieldTele_eq, Expr.peelPis] at h

/-! ## A unit-like family instance -/

/-- **An η family**: two members that are not the point are the constructor at the parameters
and their projections, which fit the field telescope and so coincide. -/
theorem UnitLike.struct_sound {env : Env} (m : EnvModel V env) {d n : Nat} {T w tele : Expr}
    (hr : RedSem m.M φ d T w) (hsh : ConLeche.unitLikeShape env w = some (tele, n))
    (hf : UnitFieldsSem m.M φ d tele n) :
    UnitLikeSem m.M φ d T := by
  intro hfT σ hσT hokT x y hx hy
  obtain ⟨hfW, hsubW, hY⟩ := hr hfT
  obtain ⟨hokW, heqW⟩ := hY σ hσT hokT.1 hokT.2.ne_pt
  have hσW := hσT.of_subset hsubW
  obtain ⟨S, us, cvS, caps, tbl, cvC, nPc, nFc, Tc, hfn, hfS, heta, hus, hTb, hlen, hfC, rfl,
    htele⟩ := ConLeche.unitLikeShape_some hsh
  obtain ⟨⟨cvT', capsT', hfT', hlpsT'⟩, hetaL⟩ := (m.laws.tower_ok φ).table S tbl hTb
  obtain ⟨rfl, rfl⟩ : cvS = cvT' ∧ caps = capsT' := by
    rw [hfS] at hfT'
    exact ConstantInfo.indInfo.inj (Option.some.inj hfT')
  obtain ⟨hlaw, hcoh⟩ := hetaL cvS caps hfS us (by rw [← hlpsT']; exact hus)
  have hwe : w = Expr.mkAppN (.const S us) w.getAppArgs := by
    rw [← hfn]; exact (ConLeche.Expr.mkAppN_getApp w).symm
  have hevW : eval m.M φ σ ρ₀ w =
      appList (m.M S (lv φ us)) (w.getAppArgs.map (eval m.M φ σ ρ₀)) := by
    have h := eval_mkAppN_appList (M := m.M) (φ := φ) (σ := σ) ρ₀ (.const S us) w.getAppArgs
    rw [← hwe, eval_const] at h; exact h
  have hokW' := hokW
  rw [hwe, WD_mkAppN_iff] at hokW'
  obtain ⟨-, hwargs, hspW⟩ := hokW'
  rw [eval_const] at hspW
  have hTy : IsTy (eval m.M φ σ ρ₀ w) := heqW ▸ hokT.2
  rw [heqW] at hx hy
  refine IsTy.eq_of_ne_pt hTy hx hy fun hnx hny => ?_
  rw [hevW] at hx hy
  have hfam : FamFit (m.M S (lv φ us)) (w.getAppArgs.map (eval m.M φ σ ρ₀)) :=
    ⟨hspW, hevW ▸ hTy.ne_pt⟩
  have hlenP : (w.getAppArgs.map (eval m.M φ σ ρ₀)).length = tbl.numParams := by
    rw [List.length_map, hlen]
  have hfx := hcoh heta cvC nPc nFc _ hfC _ x hlenP hfam hx hnx
  have hfy := hcoh heta cvC nPc nFc _ hfC _ y hlenP hfam hy hny
  obtain ⟨hnfC, hbdC⟩ := storedType_closed m.wf hfC us
  simp only [ConstantInfo.toConstantVal] at hnfC hbdC
  have hargs : ∀ a ∈ w.getAppArgs, a.looseBVarsBounded 0 = true ∧
      WellDenoted m.M φ σ ρ₀ a :=
    fun a ha => ⟨ConLeche.looseBVarsBounded_getAppArgs hfW.2.1 a ha, hwargs a ha⟩
  have htele' : ConLeche.unitFieldTele (cvC.type.instantiateLevelParams cvC.levelParams us)
      w.getAppArgs.length w.getAppArgs = some tele := by rw [hlen]; exact htele
  -- the constructor's type, graded
  obtain ⟨-, -, -, -, cvC', _, hfC', hlpsC, -⟩ := m.laws.proj_ok S tbl hTb
  obtain rfl : cvC = cvC' := by
    rw [hfC] at hfC'
    exact (ConstantInfo.ctorInfo.inj (Option.some.inj hfC')).1
  have hlenC : us.length =
      (ConstantInfo.ctorInfo cvC nPc nFc Tc).toConstantVal.levelParams.length := by
    show us.length = cvC.levelParams.length
    rw [hlpsC, ← hlpsT']; exact hus
  have hwC := (m.const_at hfC hlenC φ σ ρ₀).1.1
  simp only [ConstantInfo.toConstantVal] at hwC
  have hfit : ∀ z, FitsS (teleS m.M φ (etaSpine tbl.numFields
      (w.getAppArgs.map (eval m.M φ σ ρ₀)) z).length
      (cvC.type.instantiateLevelParams cvC.levelParams us))
      (etaSpine tbl.numFields (w.getAppArgs.map (eval m.M φ σ ρ₀)) z) →
      WellDenoted m.M φ σ ρ₀ tele ∧
      FitsS (evalTele m.M φ σ tbl.numFields ρ₀ tele)
        ((List.range tbl.numFields).map fun j => ConLeche.SetTheory.Tower.projS (j + 1) z) := by
    intro z hz
    unfold teleS at hz
    rw [evalTele_fvar_irrel σ₀ σ _ _ hnfC] at hz
    have h := unitTele_fit (M := m.M) (φ := φ) (σ := σ) w.getAppArgs
      ((List.range tbl.numFields).map fun j => ConLeche.SetTheory.Tower.projS (j + 1) z)
      htele' hargs hwC (fitsS_evalTele_congr (by simp [etaSpine]) hz)
    exact ⟨h.1, fitsS_evalTele_congr (by simp) h.2⟩
  obtain ⟨hwt, hfx'⟩ := hfit x hfx
  obtain ⟨-, hfy'⟩ := hfit y hfy
  obtain ⟨hbt, hlt⟩ := unitFieldTele_frame hnfC hbdC (fun a ha => (hargs a ha).1) htele'
  have hsubt : LeavesSub tele w := fun l hl => by
    obtain ⟨a, ha, hla⟩ := hlt l hl
    exact ConLeche.fvarLeaves_getAppArgs ha l hla
  have hfte : Frame d tele :=
    ⟨ConLeche.unitFieldTele_WScoped hnfC (fun a ha => hfW.1.getAppArgs a ha) htele', hbt,
      fun l hl => hfW.2.2 l (hsubt l hl)⟩
  have hproj := hf hfte σ (hσW.of_subset hsubt) hwt _ _ hfx' hfy'
  rw [hlaw _ x hlenP hfam hx, hlaw _ y hlenP hfam hy, etaSpine, etaSpine, hproj]

/-! ## Unit-likeness -/

/-- **Unit-likeness**: each side, not the point, is a member of its reduced type; the two
types are one, and unit-like. -/
theorem DefEq.unitLike_sound {env : Env} {d : Nat} {a ta wta b tb wtb : Expr}
    (hta : InferSemIO M φ d a ta) (hwta : RedSem M φ d ta wta) (hwtar : Red env d ta wta)
    (hnA : wta.isForallE = true → a.ioNeutral = true) (hu : UnitLikeSem M φ d wta)
    (htb : InferSemIO M φ d b tb) (hwtb : RedSem M φ d tb wtb) (hwtbr : Red env d tb wtb)
    (hnB : wtb.isForallE = true → b.ioNeutral = true) (hd : DefEqSem M φ d wta wtb) :
    DefEqSem M φ d a b := by
  intro hfa hfb σ hσa hσb hwa hwb hna hnb
  have hmem : ∀ {e te wte : Expr}, InferSemIO M φ d e te → Red env d te wte →
      (wte.isForallE = true → e.ioNeutral = true) → Frame d e → FvarsOk M φ σ e →
      WellDenoted M φ σ ρ₀ e → eval M φ σ ρ₀ e ≠ pt →
      Frame d te ∧ LeavesSub te e ∧ IOMem M φ σ ρ₀ te (eval M φ σ ρ₀ e) := by
    intro e te wte hte hr hn hfe hσe hwe hne
    obtain ⟨hft, hsub, hX⟩ := hte hfe
    refine ⟨hft, hsub, ?_⟩
    cases hF : wte.isForallE with
    | true =>
      rcases (hX σ hσe hwe).2 (hn hF) with h | h
      · exact absurd h hne
      · exact h
    | false =>
      exact IORel.mem_of_red (hX σ hσe hwe).1 hne hr
        (fun ty body h => by rw [h] at hF; exact nomatch hF)
  obtain ⟨hfta, hsuba, hokTa, hmA⟩ := hmem hta hwtar hnA hfa hσa hwa hna
  obtain ⟨hftb, hsubb, hokTb, hmB⟩ := hmem htb hwtbr hnB hfb hσb hwb hnb
  obtain ⟨hfWA, hsubWA, hYA⟩ := hwta hfta
  obtain ⟨hfWB, hsubWB, hYB⟩ := hwtb hftb
  have hσta := hσa.of_subset hsuba
  have hσtb := hσb.of_subset hsubb
  obtain ⟨hokWA, heqA⟩ := hYA σ hσta hokTa.1 hokTa.2.ne_pt
  obtain ⟨hokWB, heqB⟩ := hYB σ hσtb hokTb.1 hokTb.2.ne_pt
  have hEq := hd hfWA hfWB σ (hσta.of_subset hsubWA) (hσtb.of_subset hsubWB) hokWA hokWB
    (heqA ▸ hokTa.2.ne_pt) (heqB ▸ hokTb.2.ne_pt)
  exact hu hfWA σ (hσta.of_subset hsubWA) ⟨hokWA, heqA ▸ hokTa.2⟩ _ _ (heqA ▸ hmA)
    (by rw [hEq, ← heqB]; exact hmB)

end ConLeche.Model.Rules
