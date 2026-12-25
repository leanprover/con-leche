module

public import ConLeche.Verify.Cached.Cone
public import ConLeche.Verify.Cached.PushChain
import ConLeche.Semantics.DeclRun
import ConLeche.Kernel.CheckDecl
public import ConLeche.Verify.Cached.Scoped
import ConLeche.Verify.Cached.JustifyBridge
import ConLeche.Verify.Cached.PureRun
import ConLeche.Verify.Cached.BridgeC
import ConLeche.Semantics.DeclWF

public section

/-!
# An accepted run with a solution, as a pure run

`SolvedRun`: each record of a challenge passes its own check, or offers a statement the solution
justifies (`Justified`), whose type is checked and which is installed as an axiom.  Every accepting run
of the fold with a solution is one (`DeclsRun.solvedRun`).
-/

namespace ConLeche.Model.Solution

variable {lim : Nat}

open ConLeche ConLeche.Cached ConLeche.Verify ConLeche.Semantics

variable {allow : Bool} {pins : List NatOpPinSet} {J : Solution}

/-- **The solution justifies the statement `cv`** at the environment `E`: it has a constant of the name
with the same statement up to level names, and everything the type reads, and what that reads in turn,
is the same constant in both. -/
@[expose] def Justified (J : Solution) (E : Env) (cv : ConstantVal) : Prop :=
  ∃ cS, J.idx.find? cv.name = some cS ∧ sameCvUpToLevels cv cS.toConstantVal = true ∧
    ∃ T : Name → Prop, ConeClosed J E.find? E.findTable? T ∧
      ∀ n ∈ (needsGo {} #[] cv.type).2, T n

/-- **An accepting run with a solution.** -/
inductive SolvedRun (lim : Nat) (allow : Bool) (pins : List NatOpPinSet) (J : Solution) :
    List Declaration → Env → Env → Prop
  | nil (E : Env) : SolvedRun lim allow pins J [] E E
  | own {d : Declaration} {ds : List Declaration} {E E₁ E' : Env} : justifiable d = none →
      checkDecl (.verified lim) (pureOps (.verified lim)) allow pins E d = .ok E₁ →
      SolvedRun lim allow pins J ds E₁ E' → SolvedRun lim allow pins J (d :: ds) E E'
  | solved {d : Declaration} {cv : ConstantVal} {ds : List Declaration} {E E' : Env} :
      justifiable d = some cv → basisNamesOk d = true → Justified J E cv →
      ConstantValRun lim E cv cv.type →
      SolvedRun lim allow pins J ds ⟨.axiomInfo cv :: E.consts, E.tables⟩ E' →
      SolvedRun lim allow pins J (d :: ds) E E'

/-- **An accepting run of the fold with a solution is one.** -/
theorem DeclsRun.solvedRun {cfg : Config} (hv : cfg.mode = .verified) {ds : List Declaration}
    {p q : Nat × FEnv} (hrun : DeclsRun cfg pins (some J) ds p q) :
    p.2 = mkFEnv p.2.env → EnvWF p.2.env →
      SolvedRun cfg.maxNatSize false pins J ds p.2.env q.2.env := by
  induction hrun with
  | nil p => exact fun _ _ => .nil _
  | @cons pd ds p p₁ q hstep rest ih =>
    intro hfe hw
    obtain ⟨fe₁, s₁, rfl, hC⟩ := declStep_ok hstep
    rw [hv, hfe] at hC
    cases hj : justifiable pd with
    | none =>
      rw [checkRecordC_own (.verified cfg.maxNatSize) (some J) _ hj] at hC
      obtain ⟨-, hfe₁, hF⟩ := checkDeclStepC_run hw (DeclStateOK.fresh _) hC
      exact .own hj hF (ih hfe₁ (checkDecl_envWF hw hF))
    | some cv =>
      obtain ⟨-, hfe₁, hwhy, hb, hrunv⟩ := checkRecordC_justified_run hw hj (DeclStateOK.fresh _) hC
      subst hfe₁
      obtain ⟨cS, h1, h2, T, h3, h4⟩ := justifyWhy_cone hwhy
      rw [show (mkFEnv p.2.env).find? = p.2.env.find? from funext (mkFEnv_find? _),
        show (mkFEnv p.2.env).findTable? = p.2.env.findTable? from
          funext (mkFEnv_findTable? _)] at h3
      exact .solved hj hb ⟨cS, h1, h2, T, h3, h4⟩ hrunv
        (ih (by rw [mkFEnv_env]) (by rw [mkFEnv_env]; exact hrunv.envWF_axiom hw))

/-- A justified statement's step: what it stores is new, and its footprint is empty. -/
theorem solved_scoped {d : Declaration} {cv : ConstantVal} (hj : justifiable d = some cv) {E : Env}
    (hw : EnvWF E) (hS : Scoped E) (hrun : ConstantValRun lim E cv cv.type) :
    EnvWF ⟨.axiomInfo cv :: E.consts, E.tables⟩ ∧ Scoped ⟨.axiomInfo cv :: E.consts, E.tables⟩ := by
  have hw₁ := hrun.envWF_axiom hw
  obtain ⟨hop, hred, hstr⟩ := justifiable_names hj
  exact ⟨hw₁, hS.cons_of hw₁ (fun _ _ _ _ _ he => nomatch he) (fun _ _ he => nomatch he)
    (footprint_of_nil hop hred hstr)⟩

/-- **Every stored entry of the start is stored at the end**, with its table. -/
theorem SolvedRun.keep {ds : List Declaration} {E E' : Env} (h : SolvedRun lim allow pins J ds E E') :
    PushChain E (mkFEnv E') := by
  suffices H : ∀ E₀, PushChain E₀ (mkFEnv E) → PushChain E₀ (mkFEnv E') from H E (PushChain.refl E)
  induction h with
  | nil => exact fun _ h => h
  | own _ hd _ ih =>
    intro E₀ hc
    obtain ⟨hnd, hfr⟩ := checkDecl_fresh hd
    refine ih E₀ ?_
    rw [checkDecl_pushes hd]
    exact pushChain_step hc hnd hfr
  | @solved d cv ds E E' hj _ _ hr _ ih =>
    intro E₀ hc
    obtain ⟨h1, h2⟩ := justifiable_constants hj
    refine ih E₀ ?_
    have := pushChain_step (allow := false) (pd := d) hc (by rw [h1]; simp) (fun c hc => by
      rw [h1] at hc
      obtain rfl := List.mem_singleton.mp hc
      exact Option.isNone_iff_eq_none.mp hr.1)
    rw [h1, h2] at this
    exact this

end ConLeche.Model.Solution
