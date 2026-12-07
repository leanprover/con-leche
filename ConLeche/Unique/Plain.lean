module

public import ConLeche.Unique.LayoutRun
import ConLeche.Unique.Input
import ConLeche.Unique.Pres
import ConLeche.Unique.Run
import ConLeche.Unique.Extend
import ConLeche.Verify.Inductives.GenRecCons

public section

/-!
# The plain block's uniqueness theorem, over a signature side (task #643)

Two models `M₁`, `M₂` of an accepted plain block's own clauses (`BlockModel`: `ModelOf` of every
record of the block, agreement with the pre-block `EnvModel`, the constructors `pt` off their
level count) are related by the least constructor-respecting relation `Rel`, a bijection on
every fibre (`SpecWF.plain_iso`).

The theorem is stated over a **signature side** (`SigSide`) per model: a signature `G` shared by
both models, an algebra whose carriers are the formers' values (`rX`), constructor maps that are
typed, and the generated prefix's presentation `readPres` faithful to `G` (`Pres.Faithful`), at
every admissible level-value list `Vs` (the elimination level varies, the block's own levels
do not).  Constructing `G` and the algebras from the run and proving `SigSide` is step 5 of the
DESIGN handover: the faithful presentation needs the ordinary-field independence (the typing
lemma).  The eliminators come from the run (`SpecWF.elimAt`: `SpecWF.inputs`,
`SpecWF.readsM`, `SpecWF.layout`, `SpecWF.readElimRun`, `Pres.elimAt`); the isomorphism is
`Core.iso`.
-/

namespace ConLeche.Unique

open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.Model
open ConLeche.SetTheory.Tower (FitsS)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal BlockShape TargetMajor σ₀ ρ₀ mkFEnv
  ModelOf)

universe u

variable {V : Type u} [SetTheory V]

/-- **A model of the block's own clauses next to the pre-block model `m`**: every record of the
block holds in `M'`, `M'` agrees with `m` on the pre-block environment, the constructors are
`pt` off their level count; and the annotations' typing in the block's constructors
(`AnnTyped`, read in any model of the formers' environment agreeing with `M'`; hypothesis until
the typing descent discharges it, task #646). -/
structure BlockModel {env : Env} (s : ConLeche.BlockSpec) (block : List ConstantInfo)
    (Q : List ConLeche.ProjTable) (m : EnvModel V env) (M' : Name → List Nat → V) : Prop where
  clauses : ∀ c ∈ block, ModelOf M' c
  agree : AgreeOn env m.M M'
  ctorOff : ∀ c, c < s.p.k → ∀ j, j < (blkMem s.p c).ctors.length → ∀ vals : List Nat,
    vals.length ≠ s.p.lps.length → M' (blkCtor s.p c j).1.name vals = pt
  annTyped : ∀ mF : EnvModel V (s.env₁ env), AgreeOn (s.env₁ env) mF.M M' →
    AnnTyped M' mF.M (s.installed env Q).find? s

/-- **The signature side of a model** (step 5, hypotheses for now): at every admissible
level-value list, the algebra's carriers are the formers' values at the parameters `ps`, the
parameters fit the prefix's parameter domains, and `readPres` is faithful to `G`; the
constructor maps are typed. -/
structure SigSide (g : ConLeche.ClassGen) {G : Sig V} (A : Alg G) (M' : Name → List Nat → V)
    (lpsR : List Name) (ps : List V) (Vs : List Nat → Prop) : Prop where
  ok : A.Ok
  carrier : ∀ vals, Vs vals → ∀ t is, A.X t is = rX M' (Level.assign lpsR vals) g ps t is
  params : ∀ vals, Vs vals → ∀ k, k < g.nP → ps.getD k empty ∈ˢ
    eval M' (Level.assign lpsR vals) (setFs σ₀ 0 ps) ρ₀ (g.pre.getD k default)
  faithful : ∀ vals, Vs vals → Nonempty (readPres M' (Level.assign lpsR vals) g ps G A).Faithful

/-- **The plain block's generated recursors are an eliminator of any model of its clauses**,
at the elimination level of every admissible level-value list. -/
theorem _root_.ConLeche.SpecWF.elimAt {env : Env} {s : ConLeche.BlockSpec} {block : List ConstantInfo} {p₀ : BlockShape} {nPd : Nat}
    (W : ConLeche.SpecWF env s) (hO : s.Of p₀) (hdp : ConLeche.readBlock nPd block = .ok p₀)
    (Q : List ConLeche.ProjTable) (hreads : ConLeche.blockReadsOk (s.installed env Q).find? p₀ = .ok ()) (hplainB : ∀ M ∈ s.g.cls, M.member.isSome = true)
    (hnr : s.p.noRules = false)
    (m : EnvModel V env) (hoff : OffBase env m.M) (hcov : LfpCover m [])
    {M' : Name → List Nat → V} (B : BlockModel s block Q m M')
    {lpsR : List Name} (hlpsR : ∀ rc ∈ s.p.recs, rc.cvR.levelParams = lpsR) (hnd : lpsR.Nodup)
    {G : Sig V} (hGK : G.K = s.g.cls.length)
    (hGnC : ∀ t, t < G.K → G.nC t = (s.g.ctors.getD t []).length) (hW : G.WF)
    {A : Alg G} {ps : List V} (hps : ps.length = s.g.nP) {Vs : List Nat → Prop}
    (hS : SigSide s.g A M' lpsR ps Vs)
    {vals : List Nat} (hvs : Vs vals) (hvl : vals.length = lpsR.length) :
    A.ElimAt (Level.eval (Level.assign lpsR vals) s.g.elim) := by
  obtain ⟨hF, hC, hRR⟩ := W.inputs hO hdp M' B.clauses
  have hR : ∀ rc ∈ s.p.recs, ∀ vals : List Nat, vals.length = rc.cvR.levelParams.length →
      M' rc.cvR.name vals ∈ˢ eval M' (Level.assign rc.cvR.levelParams vals) σ₀ ρ₀ rc.cvR.type :=
    fun rc h vals hl => (hRR rc h vals hl).1
  obtain ⟨hty, hrhsE, htele⟩ :=
    W.readsM m hoff hcov M' B.agree hF hC B.ctorOff hR
  obtain ⟨mF, -, -, -, -, hagF⟩ := W.formersModel m hoff hcov M' B.agree hF
  have L := W.layout hplainB hnr hGK hGnC hlpsR
  have hRH : ∀ rc ∈ s.p.recs, ∀ i rl, rc.rules[i]? = some rl →
      ConLeche.RuleHolds V M' (Level.assign lpsR vals) rc.cvR rc.mI rc.rP i rl := by
    intro rc h i rl hi
    have := (hRR rc h vals (by rw [hlpsR rc h]; exact hvl)).2 i rl hi
    rwa [hlpsR rc h] at this
  obtain ⟨hQ⟩ := hS.faithful vals hvs
  exact Pres.elimAt hW hS.ok hQ
    (W.readElimRun hO Q hreads hplainB hnr L M' hty hrhsE htele hR hlpsR hnd hvl hRH (annFit_of_typed Q mF hagF (B.annTyped mF hagF)) hps
      (hS.params vals hvs) (hS.carrier vals hvs))

/-- **The plain block's uniqueness theorem, over the signature sides.**  Two models of an
accepted plain block's clauses next to the pre-block model, each with a signature side over one
signature `G`, admissible level values at elimination levels `0` and `w`, and carriers in
`univ w`: on every fibre the least constructor-respecting relation is a bijection.  A `Prop`
fibre is `w = 0`. -/
theorem _root_.ConLeche.SpecWF.plain_iso {env : Env} {s : ConLeche.BlockSpec} {block : List ConstantInfo} {p₀ : BlockShape} {nPd : Nat}
    (W : ConLeche.SpecWF env s) (hO : s.Of p₀) (hdp : ConLeche.readBlock nPd block = .ok p₀)
    (Q : List ConLeche.ProjTable) (hreads : ConLeche.blockReadsOk (s.installed env Q).find? p₀ = .ok ()) (hplainB : ∀ M ∈ s.g.cls, M.member.isSome = true)
    (hnr : s.p.noRules = false)
    (m : EnvModel V env) (hoff : OffBase env m.M) (hcov : LfpCover m [])
    {lpsR : List Name} (hlpsR : ∀ rc ∈ s.p.recs, rc.cvR.levelParams = lpsR) (hnd : lpsR.Nodup)
    {G : Sig V} (hGK : G.K = s.g.cls.length)
    (hGnC : ∀ t, t < G.K → G.nC t = (s.g.ctors.getD t []).length) (hW : G.WF)
    {ps : List V} (hps : ps.length = s.g.nP) {Vs : List Nat → Prop}
    {M₁ M₂ : Name → List Nat → V} (B₁ : BlockModel s block Q m M₁) (B₂ : BlockModel s block Q m M₂)
    {A₁ A₂ : Alg G} (S₁ : SigSide s.g A₁ M₁ lpsR ps Vs) (S₂ : SigSide s.g A₂ M₂ lpsR ps Vs)
    {w : Nat}
    (h0 : ∃ vals, Vs vals ∧ vals.length = lpsR.length ∧
      Level.eval (Level.assign lpsR vals) s.g.elim = 0)
    (hw : ∃ vals, Vs vals ∧ vals.length = lpsR.length ∧
      Level.eval (Level.assign lpsR vals) s.g.elim = w)
    (hX₁ : ∀ c, c < G.K → ∀ i, G.I c i → A₁.X c i ∈ˢ (univ w : V))
    (hX₂ : ∀ c, c < G.K → ∀ i, G.I c i → A₂.X c i ∈ˢ (univ w : V)) :
    ∀ c, c < G.K → ∀ i, G.I c i → IsBij (Rel A₁ A₂ c i) (A₁.X c i) (A₂.X c i) := by
  obtain ⟨vals₀, hv₀, hl₀, he₀⟩ := h0
  obtain ⟨valsw, hvw, hlw, hew⟩ := hw
  have E := fun {M'} {A : Alg G} (B : BlockModel s block Q m M') (hS : SigSide s.g A M' lpsR ps Vs)
      {vals} (hvs : Vs vals) (hvl : vals.length = lpsR.length) =>
    W.elimAt hO hdp Q hreads hplainB hnr m hoff hcov B hlpsR hnd hGK hGnC hW hps hS hvs hvl
  have e₁₀ := E B₁ S₁ hv₀ hl₀
  have e₂₀ := E B₂ S₂ hv₀ hl₀
  have e₁w := E B₁ S₁ hvw hlw
  have e₂w := E B₂ S₂ hvw hlw
  rw [he₀] at e₁₀ e₂₀
  rw [hew] at e₁w e₂w
  exact iso hW S₁.ok S₂.ok e₁₀ e₂₀ e₁w e₂w hX₁ hX₂

/-! ## The level values -/

/-- The recursors' level values at elimination level `ℓ` and the block's level values. -/
@[expose] def elimVals (p : BlockShape) (ℓ : Nat) (lvals : List Nat) : List Nat :=
  if p.large then ℓ :: lvals else lvals

theorem elimVals_length {p : BlockShape} {ℓ : Nat} {lvals : List Nat}
    (h : lvals.length = p.lps.length) : (elimVals p ℓ lvals).length = (ConLeche.recLps p).length := by
  unfold elimVals ConLeche.recLps; split <;> simp [h]

theorem eval_elimVals {p : BlockShape} {ℓ : Nat} {lvals : List Nat} :
    Level.eval (Level.assign (ConLeche.recLps p) (elimVals p ℓ lvals))
      (ConLeche.structElimLevel p.elim p.large) = if p.large then ℓ else 0 := by
  unfold elimVals ConLeche.recLps ConLeche.structElimLevel
  split <;> simp [Level.eval, Level.assign]

/-- **The plain block's uniqueness theorem at the block's level values** `lvals`: the
eliminators at `0` and at `w` are the recursors at `elimVals`; a block eliminating only into
`Prop` has `w = 0`. -/
theorem _root_.ConLeche.SpecWF.plain_iso_at {env : Env} {s : ConLeche.BlockSpec} {block : List ConstantInfo} {p₀ : BlockShape} {nPd : Nat}
    (W : ConLeche.SpecWF env s) (hO : s.Of p₀) (hdp : ConLeche.readBlock nPd block = .ok p₀)
    (Q : List ConLeche.ProjTable) (hreads : ConLeche.blockReadsOk (s.installed env Q).find? p₀ = .ok ()) (hplainB : ∀ M ∈ s.g.cls, M.member.isSome = true)
    (hnr : s.p.noRules = false)
    (m : EnvModel V env) (hoff : OffBase env m.M) (hcov : LfpCover m [])
    (hnd : (ConLeche.recLps s.p).Nodup)
    {G : Sig V} (hGK : G.K = s.g.cls.length)
    (hGnC : ∀ t, t < G.K → G.nC t = (s.g.ctors.getD t []).length) (hW : G.WF)
    {ps : List V} (hps : ps.length = s.g.nP) {lvals : List Nat}
    (hlv : lvals.length = s.p.lps.length)
    {M₁ M₂ : Name → List Nat → V} (B₁ : BlockModel s block Q m M₁) (B₂ : BlockModel s block Q m M₂)
    {A₁ A₂ : Alg G}
    (S₁ : SigSide s.g A₁ M₁ (ConLeche.recLps s.p) ps fun vals => ∃ ℓ, vals = elimVals s.p ℓ lvals)
    (S₂ : SigSide s.g A₂ M₂ (ConLeche.recLps s.p) ps fun vals => ∃ ℓ, vals = elimVals s.p ℓ lvals)
    {w : Nat} (hwP : s.p.large = false → w = 0)
    (hX₁ : ∀ c, c < G.K → ∀ i, G.I c i → A₁.X c i ∈ˢ (univ w : V))
    (hX₂ : ∀ c, c < G.K → ∀ i, G.I c i → A₂.X c i ∈ˢ (univ w : V)) :
    ∀ c, c < G.K → ∀ i, G.I c i → IsBij (Rel A₁ A₂ c i) (A₁.X c i) (A₂.X c i) := by
  have he : ∀ ℓ, Level.eval (Level.assign (ConLeche.recLps s.p) (elimVals s.p ℓ lvals))
      s.g.elim = if s.p.large then ℓ else 0 := fun ℓ => by rw [W.elim]; exact eval_elimVals
  refine W.plain_iso hO hdp Q hreads hplainB hnr m hoff hcov W.recLps hnd hGK hGnC hW hps B₁ B₂ S₁ S₂
    ⟨elimVals s.p 0 lvals, ⟨0, rfl⟩, elimVals_length hlv, by rw [he]; split <;> rfl⟩
    ⟨elimVals s.p w lvals, ⟨w, rfl⟩, elimVals_length hlv, ?_⟩ hX₁ hX₂
  rw [he]; split
  · rfl
  · next h => exact (hwP (by simpa using h)).symm

end ConLeche.Unique
