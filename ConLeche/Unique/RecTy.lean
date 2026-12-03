module

public import ConLeche.Model.Install
import ConLeche.Model.Capstone
public import ConLeche.Verify.Inductives.GenRecRun
import ConLeche.Verify.ExceptBind
import ConLeche.Verify.Extend.Inversions
import ConLeche.Verify.CheckerF
import ConLeche.Verify.Cached.GenRecC

public section

/-!
# The stream recursor's type is the generated one, in any model of the constructors' environment
(task #643)

The generated-recursor stage (`genRecCheck`) checks the stream's recursor types at the
constructors' environment (`classStreamRecs`) and compares each with the generated type there
(`classRecTyCheck`, `isDefEq`).  The install's own inversion (`ClassRecTyRun`) drops the
comparison: the constructed install stores the generated type and reads nothing from the
stream's.  The uniqueness theorem reads the stream's recursor through an arbitrary model of the
block, so it needs the comparison: `classRecTysOk_defeq` keeps it, and `streamRecTy_eval` reads it
at any `EnvModel` of the constructors' environment (definitional-equality soundness): the
stream's recursor type and the generated one have one value at every level assignment.
-/

namespace ConLeche.Unique
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.Model
open ConLeche (Env FEnv Expr Name Level ConstantInfo ConstantVal BlockShape RecShape ClassGen
  CheckMode σ₀ ρ₀ pureOps mkFEnv)

/-! ## The comparison, kept -/

local syntax "close_throw" term : tactic
local macro_rules
  | `(tactic| close_throw $h:term) =>
    `(tactic| first
        | exact nomatch $h
        | exact absurd $h (by
            simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
            exact fun hh => nomatch hh))

/-- **`classRecTyOk`, inverted, with the comparison**: the stored constant is the record's at the
generated type, checked, and the stream's checked type is definitionally equal to it. -/
theorem classRecTyOk_defeq {mode : CheckMode} {fe : FEnv} {g : ClassGen} {k : Nat}
    {rc : RecShape} {cvRi : ConstantVal} {c : Nat} {cvG : ConstantVal}
    (h : ConLeche.classRecTyOk (pureOps mode) fe g k rc cvRi c = .ok cvG) :
    ConLeche.classConstOk (pureOps mode) fe cvG = .ok () ∧
      ConLeche.isDefEqCore mode false fe.env 0 cvRi.type cvG.type = .ok true := by
  unfold ConLeche.classRecTyOk at h
  simp only at h
  by_cases h1 : (rc.tgt == (g.cls.getD c default).member.getD k) = true
  case neg => rw [ite_eq_right h1] at h; close_throw h
  rw [ite_eq_left h1] at h
  by_cases h2 : (rc.rP == g.nP + g.slots.length && rc.mI == rc.rP + (g.cls.getD c default).nIdx)
    = true
  case neg => rw [ite_eq_right h2] at h; close_throw h
  rw [ite_eq_left h2] at h
  obtain ⟨gty, -, h⟩ := ConLeche.exceptBind_ok h
  obtain ⟨u, hchk, h⟩ := ConLeche.exceptBind_ok h
  unfold ConLeche.classRecTyCheck at hchk
  obtain ⟨u', hcvOk, hchk⟩ := ConLeche.exceptBind_ok hchk
  obtain ⟨b, hb', hchk⟩ := ConLeche.exceptBind_ok hchk
  by_cases hb : b = true
  case neg => rw [ite_eq_right hb] at hchk; close_throw hchk
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h hb
  cases u'
  exact ⟨hcvOk, hb'⟩

/-- **`classRecTysOk`, inverted, with the comparisons**: per recursor record, its class, its
generated constant, the install's run facts, and the comparison of the paired stream type. -/
theorem classRecTysOk_defeq {mode : CheckMode} {fe : FEnv} {g : ClassGen} {k : Nat} :
    ∀ {recs : List RecShape} {cvs : List ConstantVal} {cls : List Nat} {cvGs : List ConstantVal},
      ConLeche.classRecTysOk (pureOps mode) fe g k recs cvs cls = .ok cvGs →
      ∀ (i : Nat) (rc : RecShape) (cv : ConstantVal), recs[i]? = some rc → cvs[i]? = some cv →
        ∃ c cvG, cls[i]? = some c ∧ cvGs[i]? = some cvG ∧
          Nonempty (ConLeche.ClassRecTyRun mode fe g k rc c cvG) ∧
          ConLeche.isDefEqCore mode false fe.env 0 cv.type cvG.type = .ok true
  | [], _, _, _, _ => fun _ _ _ h => nomatch h
  | rc :: rcs, cv :: cvs, c :: cs, cvGs, h => by
    unfold ConLeche.classRecTysOk at h
    obtain ⟨x, hx, h⟩ := ConLeche.exceptBind_ok h
    obtain ⟨xs, hxs, h⟩ := ConLeche.exceptBind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    intro i rc' cv' hi hci
    cases i with
    | zero =>
      obtain rfl : rc = rc' := by simpa using hi
      obtain rfl : cv = cv' := by simpa using hci
      exact ⟨c, x, rfl, rfl, ConLeche.classRecTyOk_run hx, (classRecTyOk_defeq hx).2⟩
    | succ i => simpa using classRecTysOk_defeq hxs i rc' cv' (by simpa using hi) (by simpa using hci)
  | _ :: _, [], _, cvGs, h => by
    simp [ConLeche.classRecTysOk, throw, throwThe, MonadExceptOf.throw] at h
  | _ :: _, _ :: _, [], cvGs, h => by
    simp [ConLeche.classRecTysOk, throw, throwThe, MonadExceptOf.throw] at h

/-- **`classStreamRecs`, inverted**: the stream's recursor constants, each checked. -/
theorem classStreamRecs_checked {mode : CheckMode} {env : Env} :
    ∀ {recs : List RecShape} {cvs : List ConstantVal},
      ConLeche.classStreamRecs (pureOps mode) (mkFEnv env) recs = .ok cvs →
      cvs = recs.map (·.cvR) ∧
        ∀ rc ∈ recs, ∃ a b c, ConLeche.checkConstantVal (pureOps mode) env rc.cvR a b c = .ok ()
  | [], cvs, h => by
    simp only [ConLeche.classStreamRecs, pure, Except.pure, Except.ok.injEq] at h
    exact ⟨h.symm, fun _ h => nomatch h⟩
  | rc :: rcs, cvs, h => by
    unfold ConLeche.classStreamRecs at h
    obtain ⟨u, hu, h⟩ := ConLeche.exceptBind_ok h
    obtain ⟨xs, hxs, h⟩ := ConLeche.exceptBind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    cases u
    obtain ⟨hl, hall⟩ := classStreamRecs_checked hxs
    refine ⟨by rw [hl]; rfl, fun rc' hrc' => ?_⟩
    rcases List.mem_cons.mp hrc' with rfl | hm
    · rw [ConLeche.checkConstantValF_eq] at hu
      exact ⟨_, _, _, hu⟩
    · exact hall rc' hm

/-! ## The comparison on values -/

universe w

variable {V : Type w} [SetTheory V]

/-- **The stream's recursor type and the generated one have one value** at any model of the
constructors' environment: both are checked types there (graded, non-point), and the check
found them definitionally equal. -/
theorem streamRecTy_eval {envC : Env} (m : EnvModel V envC) (hoff : OffBase envC m.M)
    {cvR cvG : ConstantVal} {a b c : Bool}
    (hR : ConLeche.checkConstantVal (pureOps .verified) envC cvR a b c = .ok ())
    (hG : ConLeche.classConstOk (pureOps .verified) (mkFEnv envC) cvG = .ok ())
    (hd : ConLeche.isDefEqCore .verified false envC 0 cvR.type cvG.type = .ok true)
    (φ : Name → Nat) :
    WellDenotedTy m.M φ σ₀ ρ₀ cvR.type ∧ WellDenotedTy m.M φ σ₀ ρ₀ cvG.type ∧
      eval m.M φ σ₀ ρ₀ cvR.type = eval m.M φ σ₀ ρ₀ cvG.type := by
  have hcl := harvestClaims m hoff φ
  obtain ⟨-, -, hRb, hRf, sR, uR, -, -, hRi, hRs⟩ := ConLeche.checkConstantVal_inv hR
  obtain ⟨-, -, hGb, hGf, -, -, sG, uG, hGi, hGs⟩ := ConLeche.classConstOk_inv hG
  obtain ⟨hwR, hmR⟩ := sortRow hcl m.wf hRi hRs hRf hRb
  obtain ⟨hwG, hmG⟩ := sortRow hcl m.wf hGi hGs hGf hGb
  have hTR : WellDenotedTy m.M φ σ₀ ρ₀ cvR.type := ⟨hwR, IsTy_of_mem_univ hmR⟩
  have hTG : WellDenotedTy m.M φ σ₀ ρ₀ cvG.type := ⟨hwG, IsTy_of_mem_univ hmG⟩
  refine ⟨hTR, hTG, hcl.defeq hd (frame0_of_closed hRf hRb) (frame0_of_closed hGf hGb) σ₀
    (fvarsOk_of_nil (Expr.fvarLeaves_eq_nil_of_not_hasFvar hRf))
    (fvarsOk_of_nil (Expr.fvarLeaves_eq_nil_of_not_hasFvar hGf)) hwR hwG
    hTR.2.ne_pt hTG.2.ne_pt⟩


/-- **At the generated-recursor stage, every stream recursor's type is the generated one's on
values**, at any model of the constructors' environment: the stored (generated) constant is the
record's at the generated type, and both types have one value at every level assignment. -/
theorem genStage_recTy_eval {envC : Env} (m : EnvModel V envC) (hoff : OffBase envC m.M)
    {p : BlockShape} {nestedBit : Bool} {params : List Expr} {tbl : List ConLeche.NestCtorNf}
    {rd : ConLeche.ClassRead} {Ms₀ : List ConLeche.TargetMajor} {block : List ConstantInfo}
    {out : List (ConstantVal × ConLeche.TargetMajor × List Expr)}
    (R : ConLeche.GenStageRun .verified (mkFEnv envC) p nestedBit params tbl rd Ms₀ block out)
    {i : Nat} {rc : RecShape} (hi : p.recs[i]? = some rc) :
    ∃ c cvG, rd.recCls[i]? = some c ∧ R.cvGs[i]? = some cvG ∧
      Nonempty (ConLeche.ClassRecTyRun .verified (mkFEnv envC) R.g p.k rc c cvG) ∧
      ConLeche.classConstOk (pureOps .verified) (mkFEnv envC) cvG = .ok () ∧
      cvG.name = rc.cvR.name ∧ cvG.levelParams = rc.cvR.levelParams ∧
      ∀ φ : Name → Nat, WellDenotedTy m.M φ σ₀ ρ₀ rc.cvR.type ∧
        WellDenotedTy m.M φ σ₀ ρ₀ cvG.type ∧
        eval m.M φ σ₀ ρ₀ rc.cvR.type = eval m.M φ σ₀ ρ₀ cvG.type := by
  obtain ⟨hcvs, hchk⟩ := classStreamRecs_checked R.hcvRis
  have hcv : R.cvRis[i]? = some rc.cvR := by rw [hcvs, List.getElem?_map, hi]; rfl
  obtain ⟨c, cvG, hc, hG, ⟨T⟩, hd⟩ := classRecTysOk_defeq R.hcvGs i rc rc.cvR hi hcv
  obtain ⟨a, b, c', hR⟩ := hchk rc (List.mem_of_getElem? hi)
  have hok : ConLeche.classConstOk (pureOps .verified) (mkFEnv envC) cvG = .ok () := T.hcv
  have hd' : ConLeche.isDefEqCore .verified false envC 0 rc.cvR.type cvG.type = .ok true := hd
  have hcvG := T.hcvG
  refine ⟨c, cvG, hc, hG, ⟨T⟩, hok, by rw [hcvG], by rw [hcvG], fun φ => ?_⟩
  exact streamRecTy_eval m hoff hR hok hd' φ

/-- **`genStage_recTy_eval`, read in a valuation agreeing with the model on the constructors'
environment** (both types resolve there). -/
theorem genStage_recTy_agree {envC : Env} (m : EnvModel V envC) (hoff : OffBase envC m.M)
    {M' : Name → List Nat → V} (hag : AgreeOn envC m.M M')
    {p : BlockShape} {nestedBit : Bool} {params : List Expr} {tbl : List ConLeche.NestCtorNf}
    {rd : ConLeche.ClassRead} {Ms₀ : List ConLeche.TargetMajor} {block : List ConstantInfo}
    {out : List (ConstantVal × ConLeche.TargetMajor × List Expr)}
    (R : ConLeche.GenStageRun .verified (mkFEnv envC) p nestedBit params tbl rd Ms₀ block out)
    {i : Nat} {rc : RecShape} (hi : p.recs[i]? = some rc) :
    ∃ cvG, R.cvGs[i]? = some cvG ∧
      ConLeche.classConstOk (pureOps .verified) (mkFEnv envC) cvG = .ok () ∧
      cvG.name = rc.cvR.name ∧ cvG.levelParams = rc.cvR.levelParams ∧
      ∀ φ : Name → Nat, eval M' φ σ₀ ρ₀ rc.cvR.type = eval M' φ σ₀ ρ₀ cvG.type := by
  obtain ⟨-, cvG, -, hG, -, hok, hn, hl, hev⟩ := genStage_recTy_eval m hoff R hi
  have hcrR := (ConLeche.Cached.classStreamRecs_typeWF R.hcvRis rc (List.mem_of_getElem? hi)).2.2.1
  have hcrG := (ConLeche.classConstOk_typeWF hok).2.2.1
  refine ⟨cvG, hG, hok, hn, hl, fun φ => ?_⟩
  rw [← eval_congr_M hag ρ₀ hcrR, ← eval_congr_M hag ρ₀ hcrG]
  exact (hev φ).2.2

end ConLeche.Unique
