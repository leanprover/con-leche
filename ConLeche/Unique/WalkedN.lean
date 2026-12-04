module

public import ConLeche.Unique.Walked
import ConLeche.Verify.Inductives.BlockAccept
import ConLeche.Verify.Inductives.RootTyN
import ConLeche.Unique.IotaRun
import ConLeche.Model.Inductives.TargetNodeRb
import ConLeche.Verify.Inductives.HoleImg
import ConLeche.Verify.Inductives.NestCallSyn
import ConLeche.Verify.InferLeaves
import ConLeche.Verify.Inductives.PositivityInv
import ConLeche.Model.Inductives.BlockFormers
import ConLeche.Model.Inductives.BlockCtors
import ConLeche.Unique.Ctor
import ConLeche.Unique.Extend

public section

/-!
# The walked side of "declared = walked" at a plain block (task #643)

Constructor `(t, j)`'s WALKED telescope `tyN` is the root walk's normal form read back
(`RunView.tyN_root`): its closed telescope `closeTelescope nds (nP + k) cur` with every member hole
replaced by its member's application to the parameters.  Read in `M'` (`fnOf`), the replacement is
a change of valuation (`eval_replaceFVars`): the holes take `M'`'s formers at the parameters
(`hsOf M'`), so the next domain is the next output read at the block frame of `M'`'s holes.  The
declared side reads the same there (`RunView.ftOf_walked`), so the two telescopes agree at every
prefix fit (`RunView.ftOf_fnOf`).
-/

namespace ConLeche.Unique

open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.Model
open ConLeche.SetTheory.Tower (TeleS FitsS teleNth)
open ConLeche (Env Expr Name Level ConstantInfo BlockShape ClassGen ClassCtor σ₀ ρ₀ pureOps mkFEnv
  BVarIdx)

universe u

variable {V : Type u} [SetTheory V]

/-- Abstracting `k` leaves the variables below `k + 1`, conversely. -/
theorem fvarsBelow_of_abstract1 {k : Nat} : ∀ {e : Expr} {c : Nat},
    Expr.fvarsBelow k (e.abstract1 k c) → Expr.fvarsBelow (k + 1) e
  | .bvar _, _, _ => by simp [Expr.fvarsBelow]
  | .fvar l _, _, h => by
    simp only [Expr.abstract1] at h
    split at h
    · simp only [Expr.fvarsBelow]; omega
    · simp only [Expr.fvarsBelow] at h ⊢; omega
  | .sort _, _, _ => by simp [Expr.fvarsBelow]
  | .const _ _, _, _ => by simp [Expr.fvarsBelow]
  | .lit _, _, _ => by simp [Expr.fvarsBelow]
  | .app f a, _, h => by
    simp only [Expr.abstract1, Expr.fvarsBelow] at h ⊢
    exact ⟨fvarsBelow_of_abstract1 h.1, fvarsBelow_of_abstract1 h.2⟩
  | .lam t b, _, h => by
    simp only [Expr.abstract1, Expr.fvarsBelow] at h ⊢
    exact ⟨fvarsBelow_of_abstract1 h.1, fvarsBelow_of_abstract1 h.2⟩
  | .forallE t b, _, h => by
    simp only [Expr.abstract1, Expr.fvarsBelow] at h ⊢
    exact ⟨fvarsBelow_of_abstract1 h.1, fvarsBelow_of_abstract1 h.2⟩
  | .letE t v b, _, h => by
    simp only [Expr.abstract1, Expr.fvarsBelow] at h ⊢
    exact ⟨fvarsBelow_of_abstract1 h.1, fvarsBelow_of_abstract1 h.2.1,
      fvarsBelow_of_abstract1 h.2.2⟩
  | .proj _ _ e, _, h => by
    simp only [Expr.abstract1, Expr.fvarsBelow] at h ⊢
    exact fvarsBelow_of_abstract1 h

/-- A closed telescope of bvar-closed pieces scoped below its first binder's variable closes as
`evalTele_closeTelescope` asks. -/
theorem closeOk_of_fvarsBelow : ∀ {i : Nat} {bs : List Expr} {body : Expr},
    (∀ b ∈ bs, b.looseBVarsBounded 0 = true) → body.looseBVarsBounded 0 = true →
    Expr.fvarsBelow i (ConLeche.closeTelescope bs i body) →
    CloseOk ConLeche.closeTelescope i bs body
  | _, [], _, _, _, _ => trivial
  | i, b :: bs, body, hbs, hbody, hf => by
    simp only [ConLeche.closeTelescope, Expr.fvarsBelow] at hf
    have hf' := fvarsBelow_of_abstract1 hf.2
    refine ⟨?_, hf', closeOk_of_fvarsBelow (fun x hx => hbs x (List.mem_cons_of_mem _ hx)) hbody
      (Expr.fvarsBelow_mono (by omega) hf')⟩
    exact ConLeche.closeTelescope_bounded _ _ _ (fun x hx => hbs x (List.mem_cons_of_mem _ hx)) hbody

variable {M : Name → List Nat → V} {φ : Name → Nat}

/-- The opened telescope's `k`-th field set at a prefix of length `k` is the `k`-th piece read
at the prefix. -/
theorem teleNth_openTele (ρ : BVarIdx → V) :
    ∀ (bs : List Expr) (σ : Nat → V) (i : Nat) (as : List V) (nd : Expr),
      bs[as.length]? = some nd →
      teleNth (openTele M φ ρ σ i bs) as.length as = eval M φ (setFs σ i as) ρ nd
  | [], _, _, _, _, h => by simp at h
  | b :: bs, σ, i, [], nd, h => by
    simp only [List.length_nil, List.getElem?_cons_zero, Option.some.injEq] at h
    subst h; rfl
  | b :: bs, σ, i, a :: as, nd, h => by
    simp only [List.length_cons, List.getElem?_cons_succ] at h
    exact teleNth_openTele ρ bs (setF σ i a) (i + 1) as nd h

/-- **A closed telescope's next field set at a prefix** is the next piece read at the prefix. -/
theorem teleNth_evalTele_closeTelescope (ρ : BVarIdx → V) {σ : Nat → V} {i n : Nat}
    {bs : List Expr} {body : Expr} (hn : bs.length = n) (hok : CloseOk ConLeche.closeTelescope i bs body)
    (as : List V) (nd : Expr) (hnd : bs[as.length]? = some nd) :
    teleNth (evalTele M φ σ n ρ (ConLeche.closeTelescope bs i body)) as.length as =
      eval M φ (setFs σ i as) ρ nd := by
  subst hn
  rw [(evalTele_closeTelescope ρ bs hok).1]
  exact teleNth_openTele ρ bs σ i as nd hnd

/-- **Replacing free variables by closed terms, in a telescope**, is a change of valuation. -/
theorem evalTele_replaceFVars {f : Nat → Option Expr}
    (hf : ∀ i x, f i = some x → x.looseBVarsBounded 0 = true) (σ : Nat → V) :
    ∀ (n : Nat) (ρ : BVarIdx → V) (e : Expr), (e.stripPis n).isSome = true →
      evalTele M φ σ n ρ (e.replaceFVars f) = evalTele M φ (replVal M φ f σ) n ρ e
  | 0, _, _, _ => rfl
  | n + 1, ρ, .forallE A B, h => by
    simp only [Expr.stripPis, Option.isSome_map] at h
    simp only [ConLeche.Expr.replaceFVars, evalTele]
    rw [eval_replaceFVars hf]
    congr 1; funext a
    exact evalTele_replaceFVars hf σ n _ B h
  | n + 1, _, .bvar _, h | n + 1, _, .fvar _ _, h | n + 1, _, .sort _, h
  | n + 1, _, .const _ _, h | n + 1, _, .app _ _, h | n + 1, _, .lam _ _, h
  | n + 1, _, .letE _ _ _, h | n + 1, _, .lit _, h | n + 1, _, .proj _ _ _, h => by
    simp [Expr.stripPis] at h

variable {env env₂ : Env} {block : List ConstantInfo} {p₀ : BlockShape}

/-- **The member holes read back at `M'`**: at the parameters' valuation, member hole `nP + c`
(replaced by its member's application to the parameters) reads as `M'`'s former at the
parameters, and the parameter variables as the parameters; past them nothing changes. -/
theorem _root_.ConLeche.RunView.replVal_holes (v : RunView env block p₀ env₂)
    (hSF : ConLeche.Verify.StoredFacts env)
    (R : ConLeche.GenStageRun .verified
      (mkFEnv (ConLeche.consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁)) v.p₁
      (ConLeche.blockNestedBit v.p₁ v.kinds) v.ctx.params v.st.ctorNfs.toList v.rd v.Ms block
      v.out) (M' : Name → List Nat → V)
    (φ : Name → Nat) {ps : List V} (hps : ps.length = v.p₁.nP) (as : List V) :
    ∀ l, l < v.p₁.nP + v.p₁.k + as.length →
      setFs (replVal M' φ (ConLeche.nestHoleImg v.ctx []) (setFs σ₀ 0 ps)) (v.p₁.nP + v.p₁.k) as l =
        blockFrame v.p₁.nP v.p₁.k ps (hsOf M' φ v.p₁ ps) as l := by
  obtain ⟨cvTa0, fvsP, rest, -, -, hctx, -⟩ := ConLeche.blockNestCtx_inv v.hctx
  have hW' := (v.specWF (v.genRunAt hSF R) hSF).params_fvars
  simp only [ConLeche.RunView.specAt_eq] at hW'
  obtain ⟨hpl, hpv⟩ := hW'
  have hnP : v.ctx.nP = v.p₁.nP := by rw [hctx]; rfl
  have hk : v.ctx.hiAt 0 = v.p₁.nP + v.p₁.k := by
    rw [hctx]; simp [ConLeche.NestCtx.hiAt, BlockShape.nestCtx, BlockShape.memberNames, BlockShape.k]
  have hps0 : ∀ l, l < v.p₁.nP → setFs σ₀ 0 ps l = ps.getD l empty := fun l hl => by
    have := setFs_at ps (σ := σ₀) (i := 0) (k := l) (by omega)
    rwa [Nat.zero_add] at this
  intro l hl
  unfold blockFrame
  by_cases hlP : l < v.p₁.nP
  · rw [setFs_lt as (by omega)]
    simp only [hlP, ↓reduceIte]
    simp only [replVal, ConLeche.nestHoleImg_root_lt_nP (ctx := v.ctx) (by rw [hnP]; omega)]
    exact hps0 l hlP
  by_cases hlk : l < v.p₁.nP + v.p₁.k
  · rw [setFs_lt as (by omega)]
    simp only [hlP, hlk, ↓reduceIte]
    have himg : ConLeche.nestHoleImg v.ctx [] l = some (Expr.mkAppN
        (.const (v.ctx.names.getD (l - v.ctx.nP) .anonymous) (v.ctx.lps.map .param)) v.ctx.params) := by
      simp only [ConLeche.nestHoleImg]; rw [ite_eq_left_iff.mpr (by intro h; exact absurd ⟨by omega, by omega⟩ h)]
    simp only [replVal, himg]
    have hc : l - v.p₁.nP < v.p₁.k := by omega
    have hnm : v.ctx.names.getD (l - v.ctx.nP) .anonymous = (blkMem v.p₁ (l - v.p₁.nP)).cvT.name := by
      rw [hnP, ← memberNames_getD hc, hctx]; rfl
    have hlps : v.ctx.lps = v.p₁.lps := by rw [hctx]; rfl
    rw [eval_mkAppN_appList, eval_const, hnm, hlps]
    simp only [hsOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc,
      Option.map_some, Option.getD_some]
    congr 1
    refine List.ext_getElem (by simp [hps]; exact hpl) fun q hq _ => ?_
    simp only [List.length_map] at hq
    obtain ⟨ty, hx⟩ := hpv q _ (List.getElem?_eq_getElem hq)
    simp only [List.getElem_map, hx, eval_fvar]
    rw [hps0 q (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    rfl
  · simp only [hlP, hlk, ↓reduceIte]
    have := setFs_at as (σ := replVal M' φ (ConLeche.nestHoleImg v.ctx []) (setFs σ₀ 0 ps))
      (i := v.p₁.nP + v.p₁.k) (k := l - (v.p₁.nP + v.p₁.k)) (by omega)
    rwa [show v.p₁.nP + v.p₁.k + (l - (v.p₁.nP + v.p₁.k)) = l by omega] at this

/-- **Declared = walked at a plain block, field by field** (5′(e′)): at a prefix fit of the
declared telescope `ftOf M'`, its next field set is the walked telescope's (`fnOf M'`).  `mF` a
model of the formers' environment agreeing with `M'` there (`SpecWF.formersModel`). -/
theorem _root_.ConLeche.RunView.ftOf_fnOf (v : RunView env block p₀ env₂)
    (hSF : ConLeche.Verify.StoredFacts env)
    (R : ConLeche.GenStageRun .verified
      (mkFEnv (ConLeche.consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁)) v.p₁
      (ConLeche.blockNestedBit v.p₁ v.kinds) v.ctx.params v.st.ctorNfs.toList v.rd v.Ms block
      v.out)
    (hplainB : ∀ M ∈ R.g.cls, M.member.isSome = true)
    (m : EnvModel V env) (hoff : OffBase env m.M) (hN : NatFacts env) {M' : Name → List Nat → V}
    (hag : AgreeOn env m.M M')
    (mF : EnvModel V v.env₁) (hagF : AgreeOn env m.M mF.M) (hoffF : OffBase v.env₁ mF.M)
    (hcovF : LfpCover mF v.p₁.memberNames) (hagF₁ : AgreeOn v.env₁ mF.M M')
    {φ : Name → Nat} {ps : List V} (hps : ps.length = R.g.nP)
    (hpf : FitsS ((BlockData.ofRun m.M v.p₁ v.isorts).params φ) ps)
    (hH : ∀ i, i < v.p₁.k → (hsOf M' φ v.p₁ ps).getD i empty ∈ˢ
      (BlockData.ofRun m.M v.p₁ v.isorts).toLfp.holeTy φ ps i)
    {t j : Nat} (ht : t < R.g.cls.length) (hts : t < R.g.slots.length)
    (hj : j < (R.g.ctors.getD t []).length) (as : List V)
    (hfa : FitsP (ftOf M' φ R.g ps t j) as) (hlt : as.length < (ctorAt R.g t j).nF) :
    teleNth (ftOf M' φ R.g ps t j) as.length as = teleNth (fnOf M' φ R.g ps t j) as.length as := by
  obtain ⟨i, -, hmi, -, hnF, nds, cur, he, hlen, hcur, hfr, -, hnds, hO⟩ :=
    v.ftOf_walked hSF R hplainB m hoff hN hag mF hagF hoffF hcovF hps hpf hH ht hts hj
  obtain ⟨nd, hnd⟩ : ∃ nd, nds[as.length]? = some nd :=
    ⟨_, List.getElem?_eq_getElem (by rw [hlen, ← hnF]; exact hlt)⟩
  rw [hO as hfa nd hnd]
  have hW' := (v.specWF (v.genRunAt hSF R) hSF).memberAt hplainB ht
  simp only [ConLeche.RunView.specAt_eq] at hW'
  obtain ⟨ms, -, -, -, -, hcct, i', hmi', hmsi, -⟩ := hW'
  obtain rfl : i = i' := Option.some.inj (hmi.symm.trans hmi')
  have htyN := v.tyN_root R (ctorAt_getElem? hts hj) hcct hmsi
  rw [he] at htyN
  have hps₁ : ps.length = v.p₁.nP := hps
  obtain ⟨hndB, hndW, hndR⟩ := hnds _ nd hnd
  -- the hole images are closed
  have hW' := (v.specWF (v.genRunAt hSF R) hSF).params_fvars
  simp only [ConLeche.RunView.specAt_eq] at hW'
  obtain ⟨-, hpv⟩ := hW'
  have himg : ∀ l x, ConLeche.nestHoleImg v.ctx [] l = some x → x.looseBVarsBounded 0 = true := by
    intro l x h
    simp only [ConLeche.nestHoleImg] at h
    split at h
    · cases h
      refine ConLeche.looseBVarsBounded_mkAppN rfl fun y hy => ?_
      obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hy
      obtain ⟨ty, hx⟩ := hpv q _ (List.getElem?_eq_getElem hq)
      rw [hx]; rfl
    · cases h
  have hbs : ∀ b ∈ nds, b.looseBVarsBounded 0 = true := by
    intro b hb
    obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hb
    exact (hnds q _ (List.getElem?_eq_getElem hq)).1
  have hok : CloseOk ConLeche.closeTelescope (v.p₁.nP + v.p₁.k) nds cur :=
    closeOk_of_fvarsBelow hbs hcur (he ▸ hfr.1.fvarsBelow)
  have hstrip : ((ConLeche.closeTelescope nds (v.p₁.nP + v.p₁.k) cur).stripPis
      (ctorAt R.g t j).nF).isSome = true := by
    rw [hnF, ← hlen]; exact stripPis_closeTelescope nds _ cur
  unfold fnOf
  rw [htyN, evalTele_replaceFVars himg _ _ _ _ hstrip,
    teleNth_evalTele_closeTelescope ρ₀ (by rw [hlen, hnF]) hok as nd hnd]
  unfold evalF
  rw [eval_congr_M hagF₁ ρ₀ hndR]
  exact (eval_congr_σ (d := v.p₁.nP + v.p₁.k + as.length) (v.replVal_holes hSF R M' φ hps₁ as)
    ρ₀ (Expr.WScoped.fvarsBelow hndW)).symm

/-- **`M'`'s formers at the parameters lie in their hole types** (`ftOf_walked`'s `hH`), by the
formers' clauses `hF`, at parameters fitting the block's. -/
theorem _root_.ConLeche.RunView.hsOf_mem (v : RunView env block p₀ env₂)
    (m : EnvModel V env) (hoff : OffBase env m.M) {M' : Name → List Nat → V}
    (hag : AgreeOn env m.M M')
    (hF : ∀ c, c < v.p₁.k → ∀ vals : List Nat, vals.length = v.p₁.lps.length →
      M' (blkMem v.p₁ c).cvT.name vals ∈ˢ
        eval M' (Level.assign v.p₁.lps vals) σ₀ ρ₀ (blkMem v.p₁ c).declared.type)
    {φ : Name → Nat} {ps : List V}
    (hpf : FitsS ((BlockData.ofRun m.M v.p₁ v.isorts).params φ) ps) :
    ∀ i, i < v.p₁.k → (hsOf M' φ v.p₁ ps).getD i empty ∈ˢ
      (BlockData.ofRun m.M v.p₁ v.isorts).toLfp.holeTy φ ps i := by
  intro i hik
  have hbody : ∀ t, t < v.p₁.k → ∃ (s : Level) (bs : List Expr),
      (blkMem v.p₁ t).cvT.type.stripPis (v.p₁.nP + (blkMem v.p₁ t).nIdx) = some (bs, .sort s) ∧
      ∀ ψ : Name → Nat, s.eval ψ = v.p₁.resSort.eval ψ := fun t ht => by
    obtain ⟨s, -, ⟨bs, hst⟩, hs⟩ := blockFormer_run v.hInd ht
    exact ⟨s, bs, hst, hs⟩
  rw [← holeTy_eval m m v.isorts (fun _ _ => rfl) hbody
    (fun t ht => (blockFormer_facts v.hInd v.hAt v.hlps ht).1) hik φ ps]
  simp only [hsOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hik,
    Option.map_some, Option.getD_some]
  obtain ⟨-, -, -, hlpd, ⟨s, bs, hst, -⟩, hresD, -, -⟩ :=
    blockFormer_facts v.hInd v.hAt v.hlps hik
  have hψ : ∀ n ∈ v.p₁.lps,
      Level.assign v.p₁.lps ((v.p₁.lps.map Level.param).map (Level.eval φ)) n = φ n := by
    intro n hn
    rw [List.map_map, show (Level.eval φ ∘ Level.param) = φ from rfl]
    exact assign_map_self φ _ hn
  have hFm := hF i hik ((v.p₁.lps.map Level.param).map (Level.eval φ)) (by simp)
  rw [← eval_congr_M hag ρ₀ hresD,
    (blockFormer_sem m hoff v.hInd v.hAt hik
      (Level.assign v.p₁.lps ((v.p₁.lps.map Level.param).map (Level.eval φ)))).2.2.1,
    eval_congr_φ hψ ρ₀ hlpd] at hFm
  have hsP := (stripPis_add_isSome v.p₁.nP _ (e := (blkMem v.p₁ i).cvT.type)
    (by rw [hst]; rfl)).1
  rw [eval_piTele v.p₁.nP ρ₀ hsP] at hFm
  have hpar := (blockFormers_parsFit m hoff v.hInd v.hAt v.isorts i hik φ ps).mpr hpf
  exact appList_mem _ hFm hpar

/-- **Declared = walked at a plain block, at the run** (`RunView.ftOf_fnOf` with its model-side
hypotheses discharged): `M'` satisfying the formers' clauses `hF`, agreeing with `m` on `env`,
at parameters fitting the block's. -/
theorem _root_.ConLeche.RunView.ftOf_fnOf_run (v : RunView env block p₀ env₂)
    (hSF : ConLeche.Verify.StoredFacts env)
    (R : ConLeche.GenStageRun .verified
      (mkFEnv (ConLeche.consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁)) v.p₁
      (ConLeche.blockNestedBit v.p₁ v.kinds) v.ctx.params v.st.ctorNfs.toList v.rd v.Ms block
      v.out)
    (hplainB : ∀ M ∈ R.g.cls, M.member.isSome = true)
    (m : EnvModel V env) (hoff : OffBase env m.M) (hcov : LfpCover m []) (hN : NatFacts env)
    {M' : Name → List Nat → V} (hag : AgreeOn env m.M M')
    (hF : ∀ c, c < v.p₁.k → ∀ vals : List Nat, vals.length = v.p₁.lps.length →
      M' (blkMem v.p₁ c).cvT.name vals ∈ˢ
        eval M' (Level.assign v.p₁.lps vals) σ₀ ρ₀ (blkMem v.p₁ c).declared.type)
    {φ : Name → Nat} {ps : List V} (hps : ps.length = R.g.nP)
    (hpf : FitsS (evalTele m.M φ σ₀ v.p₁.nP ρ₀ (blkMem v.p₁ 0).cvT.type) ps)
    {t j : Nat} (ht : t < R.g.cls.length) (hts : t < R.g.slots.length)
    (hj : j < (R.g.ctors.getD t []).length) (as : List V)
    (hfa : FitsP (ftOf M' φ R.g ps t j) as) (hlt : as.length < (ctorAt R.g t j).nF) :
    teleNth (ftOf M' φ R.g ps t j) as.length as = teleNth (fnOf M' φ R.g ps t j) as.length as := by
  have hFM := (v.specWF (v.genRunAt hSF R) hSF).formersModel m hoff hcov M' hag hF
  rw [v.spec_env₁] at hFM
  obtain ⟨mF, hagF, hoffF, hcovF, -, hagF₁⟩ := hFM
  have hpf' : FitsS ((BlockData.ofRun m.M v.p₁ v.isorts).params φ) ps := hpf
  exact v.ftOf_fnOf hSF R hplainB m hoff hN hag mF hagF hoffF hcovF hagF₁ hps hpf'
    (v.hsOf_mem m hoff hag hF hpf') ht hts hj as hfa hlt

end ConLeche.Unique
