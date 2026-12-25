module

public import ConLeche.Verify.Justify
public import ConLeche.Kernel.CheckDecls
public import ConLeche.Verify.Cached.PushChain
import ConLeche.Semantics.DeclRun
import ConLeche.Kernel.CheckDecl
public import ConLeche.Verify.Cached.Scoped
import ConLeche.Verify.Cached.PureRun
import ConLeche.Semantics.DeclWF
import ConLeche.Semantics.Bridge.DeclRun

public section

/-!
# An accepted run with a solution, as a pure run

`SolvedRun`: each record of a challenge passes its own check, or offers a statement the solution
justifies (`Solution.Justified`), whose type is checked and which is installed as an axiom.  Every accepting run
with a solution is one (`CheckRun.solvedRun`).
-/

namespace ConLeche.Model.Solution

variable {lim : Nat}

open ConLeche ConLeche.Cached ConLeche.Verify ConLeche.Semantics

variable {allow : Bool} {pins : List NatOpPinSet} {J : Solution}

/-- **An accepting run with a solution.** -/
inductive SolvedRun (lim : Nat) (allow : Bool) (pins : List NatOpPinSet) (J : Solution) :
    List Declaration → Env → Env → Prop
  | nil (E : Env) : SolvedRun lim allow pins J [] E E
  | own {d : Declaration} {ds : List Declaration} {E E₁ E' : Env} : justifiable d = none →
      checkDecl (.verified lim) (pureOps (.verified lim)) allow pins E d = .ok E₁ →
      SolvedRun lim allow pins J ds E₁ E' → SolvedRun lim allow pins J (d :: ds) E E'
  | solved {d : Declaration} {cv : ConstantVal} {ds : List Declaration} {E E' : Env} :
      justifiable d = some cv → basisNamesOk d = true → J.Justified E cv →
      ConstantValRun lim E cv cv.type →
      SolvedRun lim allow pins J ds ⟨.axiomInfo cv :: E.consts, E.tables⟩ E' →
      SolvedRun lim allow pins J (d :: ds) E E'

/-- **An accepting run of the specification with a solution is one.** -/
theorem _root_.ConLeche.CheckRun.solvedRun {cfg : CheckConfig} (hv : cfg.mode = .verified)
    {ds : List Declaration} {E E' : Env} (h : CheckRun cfg pins (some J) ds E E') :
    SolvedRun cfg.maxNatSize false pins J ds E E' := by
  induction h with
  | nil => exact .nil _
  | cons hd _ ih =>
    rcases checkRecord_run hv hd with ⟨hd, h | hj⟩ | ⟨_, cv, hJ, hj, hjust, hb, hr, rfl⟩
    · exact nomatch h
    · exact .own hj hd ih
    · obtain rfl := Option.some.inj hJ
      exact .solved hj hb (Solution.justifies_iff.mp hjust) (constantValRun_of hr).2.2 ih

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
