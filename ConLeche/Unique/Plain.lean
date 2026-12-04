module

public import ConLeche.Unique.LayoutRun
import ConLeche.Unique.Input
import ConLeche.Unique.Pres
import ConLeche.Unique.Run
import ConLeche.Verify.Inductives.GenRecCons

public section

/-!
# The plain block's uniqueness theorem, over a signature side (task #643)

Two models `M₁`, `M₂` of an accepted plain block's own clauses (`BlockModel`: `ModelOf` of every
record of the block, agreement with the pre-block `EnvModel`, the constructors `pt` off their
level count) are related by the least constructor-respecting relation `Rel`, a bijection on
every fibre (`RunView.plain_iso`).

The theorem is stated over a **signature side** (`SigSide`) per model: a signature `G` shared by
both models, an algebra whose carriers are the formers' values (`rX`), constructor maps that are
typed, and the generated prefix's presentation `readPres` faithful to `G` (`Pres.Faithful`), at
every admissible level-value list `Vs` (the elimination level varies, the block's own levels
do not).  Constructing `G` and the algebras from the run and proving `SigSide` is step 5 of the
DESIGN handover: the faithful presentation needs the ordinary-field independence (the typing
lemma).  The eliminators come from the run (`RunView.elimAt`: `RunView.inputs`,
`SpecWF.readsM`, `RunView.layout`, `RunView.readElimRun`, `Pres.elimAt`); the isomorphism is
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
`pt` off their level count; and the annotated arm's field transfer `AnnFit` (a typing fact in
`M'`, hypothesis until the typing lemma discharges it). -/
structure BlockModel {env env₂ : Env} {block : List ConstantInfo} {p₀ : BlockShape}
    (v : RunView env block p₀ env₂) (m : EnvModel V env) (M' : Name → List Nat → V) : Prop where
  clauses : ∀ c ∈ block, ModelOf M' c
  agree : AgreeOn env m.M M'
  ctorOff : ∀ c, c < v.p₁.k → ∀ j, j < (blkMem v.p₁ c).ctors.length → ∀ vals : List Nat,
    vals.length ≠ v.p₁.lps.length → M' (blkCtor v.p₁ c j).1.name vals = pt
  annFit : AnnFit M' env₂.find? v.p₁.recs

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
theorem _root_.ConLeche.RunView.elimAt {env env₂ : Env} {block : List ConstantInfo} {p₀ : BlockShape}
    {nPd : Nat} (v : RunView env block p₀ env₂) (hdp : ConLeche.readBlock nPd block = .ok p₀)
    (R : ConLeche.GenStageRun .verified
      (mkFEnv (ConLeche.consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁)) v.p₁
      (ConLeche.blockNestedBit v.p₁ v.kinds) v.ctx.params v.st.ctorNfs.toList v.rd v.Ms block
      v.out)
    (hSF : ConLeche.Verify.StoredFacts env)
    (hreads : ConLeche.blockReadsOk env₂.find? p₀ = .ok ()) (hplainB : ∀ M ∈ R.g.cls, M.member.isSome = true)
    (m : EnvModel V env) (hoff : OffBase env m.M) (hcov : LfpCover m [])
    {M' : Name → List Nat → V} (B : BlockModel v m M')
    {lpsR : List Name} (hlpsR : ∀ rc ∈ v.p₁.recs, rc.cvR.levelParams = lpsR) (hnd : lpsR.Nodup)
    {G : Sig V} (hGK : G.K = R.g.cls.length)
    (hGnC : ∀ t, t < G.K → G.nC t = (R.g.ctors.getD t []).length) (hW : G.WF)
    {A : Alg G} {ps : List V} (hps : ps.length = R.g.nP) {Vs : List Nat → Prop}
    (hS : SigSide R.g A M' lpsR ps Vs)
    {vals : List Nat} (hvs : Vs vals) (hvl : vals.length = lpsR.length) :
    A.ElimAt (Level.eval (Level.assign lpsR vals) R.g.elim) := by
  obtain ⟨hF, hC, hRR⟩ := (v.specWF (v.genRunAt hSF R) hSF).inputs (v.specOf _) hdp M' B.clauses
  have hR : ∀ rc ∈ v.p₁.recs, ∀ vals : List Nat, vals.length = rc.cvR.levelParams.length →
      M' rc.cvR.name vals ∈ˢ eval M' (Level.assign rc.cvR.levelParams vals) σ₀ ρ₀ rc.cvR.type :=
    fun rc h vals hl => (hRR rc h vals hl).1
  obtain ⟨hty, hrhsE, htele⟩ :=
    (v.specWF (v.genRunAt hSF R) hSF).readsM m hoff hcov M' B.agree hF hC B.ctorOff hR
  have L := v.layout R hSF hplainB hGK hGnC hlpsR
  have hRH : ∀ rc ∈ v.p₁.recs, ∀ i rl, rc.rules[i]? = some rl →
      ConLeche.RuleHolds V M' (Level.assign lpsR vals) rc.cvR rc.mI rc.rP i rl := by
    intro rc h i rl hi
    have := (hRR rc h vals (by rw [hlpsR rc h]; exact hvl)).2 i rl hi
    rwa [hlpsR rc h] at this
  obtain ⟨hQ⟩ := hS.faithful vals hvs
  exact Pres.elimAt hW hS.ok hQ
    (v.readElimRun R hSF hreads hplainB L M' hty hrhsE htele hR hlpsR hnd hvl hRH B.annFit hps
      (hS.params vals hvs) (hS.carrier vals hvs))

/-- **The plain block's uniqueness theorem, over the signature sides.**  Two models of an
accepted plain block's clauses next to the pre-block model, each with a signature side over one
signature `G`, admissible level values at elimination levels `0` and `w`, and carriers in
`univ w`: on every fibre the least constructor-respecting relation is a bijection.  A `Prop`
fibre is `w = 0`. -/
theorem _root_.ConLeche.RunView.plain_iso {env env₂ : Env} {block : List ConstantInfo} {p₀ : BlockShape}
    {nPd : Nat} (v : RunView env block p₀ env₂) (hdp : ConLeche.readBlock nPd block = .ok p₀)
    (R : ConLeche.GenStageRun .verified
      (mkFEnv (ConLeche.consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁)) v.p₁
      (ConLeche.blockNestedBit v.p₁ v.kinds) v.ctx.params v.st.ctorNfs.toList v.rd v.Ms block
      v.out)
    (hSF : ConLeche.Verify.StoredFacts env)
    (hreads : ConLeche.blockReadsOk env₂.find? p₀ = .ok ()) (hplainB : ∀ M ∈ R.g.cls, M.member.isSome = true)
    (m : EnvModel V env) (hoff : OffBase env m.M) (hcov : LfpCover m [])
    {lpsR : List Name} (hlpsR : ∀ rc ∈ v.p₁.recs, rc.cvR.levelParams = lpsR) (hnd : lpsR.Nodup)
    {G : Sig V} (hGK : G.K = R.g.cls.length)
    (hGnC : ∀ t, t < G.K → G.nC t = (R.g.ctors.getD t []).length) (hW : G.WF)
    {ps : List V} (hps : ps.length = R.g.nP) {Vs : List Nat → Prop}
    {M₁ M₂ : Name → List Nat → V} (B₁ : BlockModel v m M₁) (B₂ : BlockModel v m M₂)
    {A₁ A₂ : Alg G} (S₁ : SigSide R.g A₁ M₁ lpsR ps Vs) (S₂ : SigSide R.g A₂ M₂ lpsR ps Vs)
    {w : Nat}
    (h0 : ∃ vals, Vs vals ∧ vals.length = lpsR.length ∧
      Level.eval (Level.assign lpsR vals) R.g.elim = 0)
    (hw : ∃ vals, Vs vals ∧ vals.length = lpsR.length ∧
      Level.eval (Level.assign lpsR vals) R.g.elim = w)
    (hX₁ : ∀ c, c < G.K → ∀ i, G.I c i → A₁.X c i ∈ˢ (univ w : V))
    (hX₂ : ∀ c, c < G.K → ∀ i, G.I c i → A₂.X c i ∈ˢ (univ w : V)) :
    ∀ c, c < G.K → ∀ i, G.I c i → IsBij (Rel A₁ A₂ c i) (A₁.X c i) (A₂.X c i) := by
  obtain ⟨vals₀, hv₀, hl₀, he₀⟩ := h0
  obtain ⟨valsw, hvw, hlw, hew⟩ := hw
  have E := fun {M'} {A : Alg G} (B : BlockModel v m M') (hS : SigSide R.g A M' lpsR ps Vs)
      {vals} (hvs : Vs vals) (hvl : vals.length = lpsR.length) =>
    v.elimAt hdp R hSF hreads hplainB m hoff hcov B hlpsR hnd hGK hGnC hW hps hS hvs hvl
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

/-- The run's recursors share the level parameters `recLps` (the records' pin). -/
theorem GenStageRun.recs_lps {fe : ConLeche.FEnv} {p : BlockShape} {nb : Bool} {params : List Expr}
    {tbl : List ConLeche.NestCtorNf} {rd : ConLeche.ClassRead} {Ms₀ : List TargetMajor}
    {block : List ConstantInfo} {out : List (ConstantVal × TargetMajor × List Expr)}
    (R : ConLeche.GenStageRun .verified fe p nb params tbl rd Ms₀ block out) :
    ∀ rc ∈ p.recs, rc.cvR.levelParams = ConLeche.recLps p := by
  intro rc hrc
  have hpin := ConLeche.targetRecPins_lpsOk R.pins
  unfold ConLeche.blockRecLpsOk at hpin
  have hall := List.all_eq_true.mp hpin rc hrc
  unfold ConLeche.recLps
  split <;> simp_all

/-- **The plain block's uniqueness theorem at the block's level values** `lvals`: the
eliminators at `0` and at `w` are the recursors at `elimVals`; a block eliminating only into
`Prop` has `w = 0`. -/
theorem _root_.ConLeche.RunView.plain_iso_at {env env₂ : Env} {block : List ConstantInfo} {p₀ : BlockShape}
    {nPd : Nat} (v : RunView env block p₀ env₂) (hdp : ConLeche.readBlock nPd block = .ok p₀)
    (R : ConLeche.GenStageRun .verified
      (mkFEnv (ConLeche.consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁)) v.p₁
      (ConLeche.blockNestedBit v.p₁ v.kinds) v.ctx.params v.st.ctorNfs.toList v.rd v.Ms block
      v.out)
    (hSF : ConLeche.Verify.StoredFacts env)
    (hreads : ConLeche.blockReadsOk env₂.find? p₀ = .ok ()) (hplainB : ∀ M ∈ R.g.cls, M.member.isSome = true)
    (m : EnvModel V env) (hoff : OffBase env m.M) (hcov : LfpCover m [])
    (hnd : (ConLeche.recLps v.p₁).Nodup)
    {G : Sig V} (hGK : G.K = R.g.cls.length)
    (hGnC : ∀ t, t < G.K → G.nC t = (R.g.ctors.getD t []).length) (hW : G.WF)
    {ps : List V} (hps : ps.length = R.g.nP) {lvals : List Nat}
    (hlv : lvals.length = v.p₁.lps.length)
    {M₁ M₂ : Name → List Nat → V} (B₁ : BlockModel v m M₁) (B₂ : BlockModel v m M₂)
    {A₁ A₂ : Alg G}
    (S₁ : SigSide R.g A₁ M₁ (ConLeche.recLps v.p₁) ps fun vals => ∃ ℓ, vals = elimVals v.p₁ ℓ lvals)
    (S₂ : SigSide R.g A₂ M₂ (ConLeche.recLps v.p₁) ps fun vals => ∃ ℓ, vals = elimVals v.p₁ ℓ lvals)
    {w : Nat} (hwP : v.p₁.large = false → w = 0)
    (hX₁ : ∀ c, c < G.K → ∀ i, G.I c i → A₁.X c i ∈ˢ (univ w : V))
    (hX₂ : ∀ c, c < G.K → ∀ i, G.I c i → A₂.X c i ∈ˢ (univ w : V)) :
    ∀ c, c < G.K → ∀ i, G.I c i → IsBij (Rel A₁ A₂ c i) (A₁.X c i) (A₂.X c i) := by
  have he : ∀ ℓ, Level.eval (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ ℓ lvals))
      R.g.elim = if v.p₁.large then ℓ else 0 := fun ℓ => eval_elimVals
  refine v.plain_iso hdp R hSF hreads hplainB m hoff hcov (GenStageRun.recs_lps R) hnd hGK hGnC hW hps B₁ B₂ S₁ S₂
    ⟨elimVals v.p₁ 0 lvals, ⟨0, rfl⟩, elimVals_length hlv, by rw [he]; split <;> rfl⟩
    ⟨elimVals v.p₁ w lvals, ⟨w, rfl⟩, elimVals_length hlv, ?_⟩ hX₁ hX₂
  rw [he]; split
  · rfl
  · next h => exact (hwP (by simpa using h)).symm

end ConLeche.Unique
