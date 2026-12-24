module

public import ConLeche.Model.Inductives.SupportMove
public import ConLeche.Model.Inductives.SupportField
import ConLeche.Model.Env.LfpAcc
import ConLeche.SetModel.Access

public section

/-!
# A container frame's constructors have supports

`constructorSupport` gives every constructor of the recorded block `D` at a container frame a
support of its hole fit along `Move` (SupportMove.lean).  The derivation's `ctors` judgment
walked the constructor's crest (`CtorWalk`, `ctorWalk`); `walkLift` (WalkLift.lean) turns the
field supports, a premise one frame deeper, into a support of the fit; and `crest`
(SupportRead.lean) reads the walked telescope as `D`'s fields and result indices.
`supportNested` passes the result to `joint` (SupportJoint.lean).
-/

namespace ConLeche.Model.FrameAt lim

variable {lim : Nat}
open Sem SetTheory SetModel Tower IndSig

universe w
variable {V : Type w} [SetTheory V] {E : Env} {m : EnvModel V E} {D : LfpDatum V}
  {ctx : NestCtx} {prog : List NestHole} {us : List Level} {ds : List Expr}
  {φ : Name → Nat} {grp : List (Name × Expr)} {R : SupportFrames V}
  {ts : List PosTree} {u : Nat} (F : FrameAt lim m ctx prog us ds grp D)

/-- **The walk of a group constructor `cv` with `n` fields**, from the `ctors` judgment: its crest,
typed at a sort; the `tele` derivation of its fields one frame deeper, with U4 and result
indices free of members and holes; and its subtrees among `ts`. -/
inductive CtorWalk (lim : Nat) (E : Env) (ctx : NestCtx) (prog : List NestHole) (us : List Level)
    (ds : List Expr) (grp : List (Name × Expr)) (ts : List PosTree) (cv : ConstantVal) (n : Nat) : Prop where
  | intro {T ty : Expr} {s : Level} {ks : List NestFieldKind} {nds : List Expr} {res : Expr}
      {ys : List PosTree} :
    nestCrest (grp.map (·.1)) us ds (grpHoles (ctx.hiAt prog.length) grp)
      (cv.type.instantiateLevelParams cv.levelParams us) = some T →
    (pureOps (.verified lim)).inferType E (ctx.hiAt prog.length + grp.length) T = .ok ty →
    (pureOps (.verified lim)).ensureSort E (ctx.hiAt prog.length + grp.length) ty = .ok s →
    PosD (pureOps (.verified lim)) E ctx (.tele (more ctx prog us ds grp)
      (ctx.hiAt (more ctx prog us ds grp).length) n 0 T ks nds res) ys →
    ((List.range n).any fun i => ks.getD i .ordinary != .ordinary &&
      structUsedLater (closeTelescope nds (ctx.hiAt (more ctx prog us ds grp).length) res) 0 i) = false →
    res.getAppArgs.all (fun x => !x.nestOcc ctx.names ctx.nP (ctx.hiAt (more ctx prog us ds grp).length)) = true →
    (∀ t ∈ ys, t ∈ ts) → CtorWalk lim E ctx prog us ds grp ts cv n

/-- Every constructor of the `ctors` judgment's list is walked. -/
theorem ctorWalk {cs : List (ConstantVal × Nat)} {cv : ConstantVal} {n : Nat}
    (h : PosD (pureOps (.verified lim)) E ctx (.ctors (more ctx prog us ds grp) (ctx.hiAt prog.length + grp.length)
      us ds (grp.map (·.1)) (grpHoles (ctx.hiAt prog.length) grp) cs) ts) (mem : (cv, n) ∈ cs) :
    CtorWalk lim E ctx prog us ds grp ts cv n := by
  generalize eq : PosJ.ctors (more ctx prog us ds grp) (ctx.hiAt prog.length + grp.length)
    us ds (grp.map (·.1)) (grpHoles (ctx.hiAt prog.length) grp) cs = J at h
  induction h generalizing cs with
  | ctorsNil => cases eq; exact nomatch mem
  | ctorsCons _ shape inf sort tele u4 _ free _ _ ih =>
    cases eq
    rcases List.mem_cons.mp mem with same | tail
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      rw [← moreDepth] at tele u4 free
      exact .intro shape inf sort tele u4 free (fun t hm => List.mem_append_left _ hm)
    have rest := ih tail rfl
    cases rest with
    | intro op inf sort tele u4 free incl =>
      exact .intro op inf sort tele u4 free fun t ht => List.mem_append_right _ (incl t ht)
  | _ => cases eq

include F

/-- **Constructor `j` of member `c` has supports of its hole fit**: there is a small bound `A`
that reads only the parameters, such that every hole fit at a valuation `σ` of `R` and a tuple
`Y` has a support under `A σ` held at `extend σ Y`, which makes it a hole fit at every related
`τ` and tuple `Z` holding it. -/
theorem constructorSupport {cs : List (ConstantVal × Nat)}
    (run : groupCtors ctx ds.length (grp.map (·.1)) = some cs)
    (walk : PosD (pureOps (.verified lim)) E ctx (.ctors (more ctx prog us ds grp) (ctx.hiAt prog.length + grp.length)
      us ds (grp.map (·.1)) (grpHoles (ctx.hiAt prog.length) grp) cs) ts)
    (rel : SupportRel u ctx prog R) (inputs : ∀ ψ, Rules.RulesInputs m ψ)
    (args : ∀ e ∈ ds, Frame (ctx.hiAt prog.length) e)
    (place : ∀ σ, R σ σ → ∀ e ∈ ds, FvarsOk m.M φ σ e)
    (level : D.w (assign D φ us) = u)
    (live : ∃ σ, R σ σ ∧ FitsS (D.params (assign D φ us)) (values m.M φ ds σ))
    (sub : ∀ {qs : List PosTree} {δ : Nat} {a nd : Expr} {k : NestFieldKind} {Q : SupportFrames V},
      (∀ t ∈ qs, t ∈ ts) →
      FieldRead lim E m.M φ ctx (more ctx prog us ds grp) qs δ a k nd →
      ctx.hiAt (more ctx prog us ds grp).length ≤ δ →
      SupportRel u ctx (more ctx prog us ds grp) Q →
      (∀ σ, Q σ σ → FvarsOk m.M φ σ a ∧ WellDenotedTy m.M φ σ ρ₀ a) →
      ∃ A, SupportOn u ctx (more ctx prog us ds grp) Q A (fun σ => eval m.M φ σ ρ₀ a) ∧
        InvOnF (SupportDepends ctx (more ctx prog us ds grp) nd) A)
    (c j : Nat) (hc : c < D.N) (hj : j < D.nctors c) :
    ∃ A : (Nat → V) → V, InvOnF (· < ctx.nP) A ∧ (∀ σ, SmallAt u (A σ)) ∧
      ∀ σ, R σ σ →
        let q := assign D φ us
        let ps := values m.M φ ds σ
        FitsS (D.params q) ps → ∀ Y, InTupleSpace (D.w q) D.N (D.idx q ps) Y →
        ∀ fs i, D.HFits q ps Y i c j fs →
          ∃ (B : V) (g : V → Occ V), B ⊆ˢ A σ ∧
            (∀ b, b ∈ˢ B → SupportAdm ctx (more ctx prog us ds grp) (g b) ∧
              supportHolds (extend D m.M φ ctx prog us ds grp σ Y) (g b)) ∧
            ∀ τ, R σ τ → let qs := values m.M φ ds τ
              FitsS (D.params q) qs → ∀ Z, InTupleSpace (D.w q) D.N (D.idx q qs) Z →
              (∀ b, b ∈ˢ B → supportHolds (extend D m.M φ ctx prog us ds grp τ Z) (g b)) →
              D.HFits q qs Z i c j fs := by
  let q := assign D φ us
  let ps := values m.M φ ds
  have hc' : c < D.k := F.width ▸ hc
  have ⟨np, L, cont, len, _⟩ := F.own.ctors c hc'
  rw [← nestContainer_ctx F.lookup] at cont
  have jl := len.symm ▸ hj
  have ⟨dest, found, _, fields⟩ := (F.install hc' cont).2.2 j jl
  have mem := findConstructor run (F.member_mem hc') cont (List.getElem_mem jl)
  change (L[j].1, L[j].2) ∈ cs at mem
  rw [← fields] at mem
  cases ctorWalk walk mem with
  | @intro T ty s ks nds res ys op inf sort tele u4 free incl =>
  have ⟨σ₀', ok₀, fit₀⟩ := live
  let Y₀ := D.carrier q (ps σ₀')
  have ⟨fr, _, _, _⟩ := F.crestSafe inputs args (place _ ok₀) fit₀
    (show InTupleSpace _ _ _ Y₀ from lfpTuple_mem _ _ _ _) hc' hj found op inf sort
  rw [← moreDepth] at fr
  have count : ∀ i (hi : i < grp.length), grp[i].2.piBinders.1.length = D.nIdx (D.names.idxOf grp[i].1) :=
    fun i hi => (F.keyRead inputs (List.getElem_mem hi) args (place _ ok₀)).2.2.2.1
  have full := F.moveRel rel level count
  let Q := Move D m.M φ ctx prog us ds grp R
  have safe : WalkSafe u Q m.M φ (D.nF c j) T := by
    have aux : ∀ a b, Q a b → (FvarsOk m.M φ a T ∧ WellDenotedTy m.M φ a ρ₀ T) ∧
        (u ≠ 0 → TeleIn u (evalTele m.M φ a (D.nF c j) ρ₀ T)) := by
      intro a b h
      cases h with
      | intro hr fit _ space _ =>
        have ⟨_, pf, wd, sm⟩ := F.crestSafe inputs args (place _ (rel.refl _ _ hr))
          fit space hc' hj found op inf sort
        exact ⟨⟨pf, wd⟩, by rwa [← level]⟩
    exact ⟨fun a h => (aux a a h).1, fun a h => (aux a a h).2⟩
  have ⟨A, dep, small, transfer⟩ := walkLift m.wf (harvestClaims_of_inputs (inputs φ)) full tele fr
      safe u4 free
    (fun i hi a k nd ws ht rd rel ok _ => sub (fun t h => incl _ (ht _ h)) rd (by omega) rel ok)
  have ⟨_, es, body, read⟩ := F.crest args hc' hj found op
  refine ⟨A, dep, small, ?_⟩
  intro σ self q' ps' fit Y space fs i hf
  have ⟨ty, eq⟩ := read φ σ Y fit space
  have ⟨B, g, hb, held, lift⟩ := transfer _ (.intro self fit fit space space) fs (ty.fitsS_iff.mpr hf.2.1)
  have agree : A (extend D m.M φ ctx prog us ds grp σ Y) = A σ :=
    dep _ _ fun l h => setFs_lt _ (by unfold NestCtx.hiAt; omega)
  refine ⟨B, g, fun b h => agree ▸ hb b h, held, ?_⟩
  intro τ hr qs fit' Z space' h
  have ⟨f, out⟩ := lift _ (.intro hr fit fit' space space') h
  have ⟨ty', eq'⟩ := read φ τ Z fit' space'
  rw [body, Expr.getAppArgs_mkAppN] at out
  have target := (eq fs).trans (out.trans (eq' fs).symm)
  exact ⟨hf.1, ty'.fitsS_iff.mp f, target ▸ hf.2.2.1, target ▸ hf.2.2.2⟩

end ConLeche.Model.FrameAt lim
