module

public import ConLeche.Model.Inductives.BlockCtors
import ConLeche.Verify.InferLeaves
import ConLeche.Verify.Leaves
import ConLeche.Verify.Abstract
import ConLeche.Semantics.Frame

public section

/-!
# A uniform block's install: the gaps between the lanes (task NOTERM, L5 Block install, lane G)

* **The constructors' parameter telescopes at the final model** (`ctorPars_iff_at`): at every
  model agreeing with the pre-block model on the pre-block environment, a constructor's
  parameter binders fit exactly where the block's parameters do.  The parameters' domains name
  no member (`nestUniformOk`'s `piDomsOcc`, the positivity stage's uniformity check), so they read
  there as at the formers' model `m₁` (`evalTele_congr_off_doms`, `agreeOff_of_run`), where
  `ctorPars_iff_of_run` reads them.
* **The root walk's outputs** (`RootOut`, the constructors' lane's premise, `rootOutS_of_run`):
  the walk's syntax — one output per field, the result bvar-closed, the normal form framed at the
  holes' context with the crest's leaves (`posD_frame`, by induction on the derivation: the
  walk's whnf keeps scope, bound and leaves; a Π's body is closed back over its variable) — and
  the accessibility lane's reading of the outputs (`rootWalk_outTele`).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal BlockShape MemberShape NestCtx
  NestFieldKind NestHole CheckM PosD PosJ PosTree pureOps σ₀ ρ₀)

universe w

variable {V : Type w} [SetTheory V]

/-! ## The constructors' parameters at the final model -/

section Pars

variable {env env₁ : Env} {p₀ p : BlockShape} {isRec : Bool}
  {sortsss : List (List (List Level))} {kinds : List (List (List NestFieldKind))}
  {nfs : List (List Expr)} {pos : ConLeche.NestState}

end Pars

/-! ## The walk keeps its frame -/

section Frame

variable {env : Env} {ctx : NestCtx}

/-- **What a derivation keeps of its input's frame**: a field's output framed at its depth with
the input's leaves; a telescope's one output per field, its result bvar-closed, and its closed
normal form framed with the input's leaves. -/
@[expose] def PosFrameJ : PosJ → Prop
  | .field _ dep _ e _ nd => Frame dep e → Frame dep nd ∧ LeavesSub nd e
  | .tele _ base n j cur _ nds res => Frame (base + j) cur →
      nds.length = n ∧ res.looseBVarsBounded 0 = true ∧
      Frame (base + j) (ConLeche.closeTelescope nds (base + j) res) ∧
      LeavesSub (ConLeche.closeTelescope nds (base + j) res) cur
  | _ => True

omit [SetTheory V] in
/-- The walk's whnf keeps the frame and adds no leaf. -/
theorem frame_whnf (hwf : ConLeche.EnvWF env) {dep : Nat} {e w : Expr}
    (hw : (pureOps .verified).whnf env dep e = .ok w) (hfr : Frame dep e) :
    Frame dep w ∧ LeavesSub w e := by
  have hw' : ConLeche.whnf .verified false env dep e = .ok w := hw
  have hsub := ConLeche.whnf_fvarLeaves hwf hw'
  exact ⟨⟨ConLeche.whnf_WScoped hwf hw' hfr.1, ConLeche.whnf_looseBVars hwf hw' hfr.2.1,
    fun l hl => hfr.2.2 l (hsub l hl)⟩, hsub⟩

omit [SetTheory V] in
/-- **The walk keeps its frame** (see `PosFrameJ`), by induction on the derivation. -/
theorem posD_frame (hwf : ConLeche.EnvWF env) :
    ∀ {J : PosJ} {ts : List PosTree}, PosD (pureOps .verified) env ctx J ts → PosFrameJ J := by
  intro J ts h
  induction h with
  | @const prog dep kb e w hw hocc =>
    intro hfr
    split
    · exact frame_whnf hwf hw hfr
    · exact ⟨hfr, fun _ h => h⟩
  | @pi prog dep kb e a b k nb ts hw hocc ha hb ihb =>
    intro hfr
    obtain ⟨hfrw, hsub⟩ := frame_whnf hwf hw hfr
    obtain ⟨hws, hb, hLb⟩ := hfrw
    simp only [Expr.WScoped] at hws
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    have hLa : Expr.LeavesBounded a := fun l hl => hLb l (by simp [Expr.fvarLeaves, hl])
    have hLbd : Expr.LeavesBounded b := fun l hl => hLb l (by simp [Expr.fvarLeaves, hl])
    obtain ⟨⟨hwsn, hbn, hLn⟩, hsubn⟩ :=
      ihb (ConLeche.Semantics.frame_open2 hws.1 hb.1 hws.2 hb.2 hLa hLbd)
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · simp only [Expr.WScoped]
      exact ⟨hws.1, ConLeche.WScoped.abstract1 0 hwsn⟩
    · simp only [Expr.looseBVarsBounded, Bool.and_eq_true]
      exact ⟨hb.1, ConLeche.looseBVarsBounded_abstract1 nb 0 hbn⟩
    · intro l hl
      simp only [Expr.fvarLeaves, List.mem_append] at hl
      rcases hl with hl | hl
      · exact hLa l hl
      · exact hLn l (Expr.fvarLeaves_abstract1_lt nb 0 hwsn l hl).1
    · intro l hl
      simp only [Expr.fvarLeaves, List.mem_append] at hl
      rcases hl with hl | hl
      · exact hsub l (by simp [Expr.fvarLeaves, hl])
      · obtain ⟨hl₁, hl₂⟩ := Expr.fvarLeaves_abstract1_lt nb 0 hwsn l hl
        rcases Expr.fvarLeaves_instantiate1 b 0 (hsubn l hl₁) with h3 | h3
        · exact hsub l (by simp [Expr.fvarLeaves, h3])
        · simp only [Expr.fvarLeaves, List.mem_cons] at h3
          rcases h3 with rfl | h3
          · exact absurd hl₂ (by simp)
          · exact hsub l (by simp [Expr.fvarLeaves, h3])
  | hole hw => intro hfr; exact frame_whnf hwf hw hfr
  | frameHole hw => intro hfr; exact frame_whnf hwf hw hfr
  | contNew hw => intro hfr; exact frame_whnf hwf hw hfr
  | contHit hw => intro hfr; exact frame_whnf hwf hw hfr
  | teleNil =>
    intro hfr
    exact ⟨rfl, hfr.2.1, by simpa [ConLeche.closeTelescope] using hfr,
      fun l hl => by simpa [ConLeche.closeTelescope] using hl⟩
  | @teleCons prog base n j a b k nd ks nds res ts ts' _ _ iha ihb =>
    intro hfr
    obtain ⟨hws, hb, hLb⟩ := hfr
    simp only [Expr.WScoped] at hws
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hb
    have hLa : Expr.LeavesBounded a := fun l hl => hLb l (by simp [Expr.fvarLeaves, hl])
    have hLbd : Expr.LeavesBounded b := fun l hl => hLb l (by simp [Expr.fvarLeaves, hl])
    obtain ⟨⟨hwsn, hbn, hLn⟩, hsubn⟩ := iha ⟨hws.1, hb.1, hLa⟩
    have hfr' := ConLeche.Semantics.frame_open2 hws.1 hb.1 hws.2 hb.2 hLa hLbd
    rw [show base + j + 1 = base + (j + 1) by omega] at hfr'
    obtain ⟨hlen, hres, hfrc, hsubc⟩ := ihb hfr'
    rw [show base + (j + 1) = base + j + 1 by omega] at hfrc hsubc
    obtain ⟨hwsc, hbc, hLc⟩ := hfrc
    refine ⟨by simp [hlen], hres, ⟨?_, ?_, ?_⟩, ?_⟩
    · simp only [ConLeche.closeTelescope, Expr.WScoped]
      exact ⟨hwsn, ConLeche.WScoped.abstract1 0 hwsc⟩
    · simp only [ConLeche.closeTelescope, Expr.looseBVarsBounded, Bool.and_eq_true]
      exact ⟨hbn, ConLeche.looseBVarsBounded_abstract1 _ 0 hbc⟩
    · intro l hl
      simp only [ConLeche.closeTelescope, Expr.fvarLeaves, List.mem_append] at hl
      rcases hl with hl | hl
      · exact hLn l hl
      · exact hLc l (Expr.fvarLeaves_abstract1_lt _ 0 hwsc l hl).1
    · intro l hl
      simp only [ConLeche.closeTelescope, Expr.fvarLeaves, List.mem_append] at hl
      rcases hl with hl | hl
      · exact (by simp [Expr.fvarLeaves, hsubn l hl] : l ∈ (Expr.forallE a b).fvarLeaves)
      · obtain ⟨hl₁, hl₂⟩ := Expr.fvarLeaves_abstract1_lt _ 0 hwsc l hl
        rcases Expr.fvarLeaves_instantiate1 b 0 (hsubc l hl₁) with h3 | h3
        · simp [Expr.fvarLeaves, h3]
        · simp only [Expr.fvarLeaves, List.mem_cons] at h3
          rcases h3 with rfl | h3
          · exact absurd hl₂ (by simp)
          · simp [Expr.fvarLeaves, h3]
  | _ => trivial

end Frame

/-! ## The root walk's outputs -/

section Root

variable {env₁ : Env} {p : BlockShape} {kinds : List (List (List NestFieldKind))}
  {nfs : List (List Expr)} {pos : ConLeche.NestState}

/-- **The root walk's outputs, at the run** (`RootOut`, the constructors' lane's premise): the
walk's syntax by `posD_frame`, its reading by `rootWalk_outTele`, at accessibility kits `K` of
the root context covering the nested fields (`hcov`, as `rootWalk_outTele` asks). -/
theorem rootOutS_of_run (m₁ : EnvModel V env₁) (hoff₁ : OffBase env₁ m₁.M)
    (hrun : RootRun env₁ p kinds nfs pos)
    (K : ∀ ψ : Name → Nat, ContAccKit m₁.M ψ (p.resSort.eval ψ) (rootCtx p env₁) env₁)
    (hcov : ∀ (ψ : Name → Nat) (c : Nat), c < p.k → ∀ j, j < (blkMem p c).ctors.length →
      (∃ k ∈ (kinds.getD c []).getD j [], k.flat = false) → (K ψ).ok) :
    RootOut m₁ p kinds nfs := by
  intro ψ c hc j hj
  obtain ⟨ts, nds, cur, htele, htyN, hOut⟩ :=
    rootWalk_outTele m₁ hoff₁ hrun ψ (K ψ) hc hj (hcov ψ c hc j hj)
  obtain ⟨hro, hho, -, -⟩ := checkBlockPositivity_derivS hrun.wf hrun.run hrun.formerFvar
    hrun.ctorFvar hrun.ctorLps
  obtain ⟨-, hcr, -⟩ := (checkBlockPositivity_derivS hrun.wf hrun.run hrun.formerFvar
    hrun.ctorFvar hrun.ctorLps).2.2.1 c hc j hj
  have hfr := rootCrest_frame hrun.formerFvar hrun.formerBVar hro hho hc
    (hrun.ctorFvar c hc j hj) (hrun.ctorBVar c hc j hj) hcr
  have hsyn := posD_frame hrun.wf htele
  simp only [PosFrameJ, Nat.add_zero] at hsyn
  obtain ⟨hlen, hcur, hfrN, hsubN⟩ := hsyn hfr
  have hhi := rootCtx_hiAt p env₁
  rw [hhi] at htyN hfrN hsubN hOut
  exact ⟨nds, cur, htyN, hlen, hcur, htyN ▸ hfrN, htyN ▸ hsubN, hOut⟩

end Root

end ConLeche.Model
