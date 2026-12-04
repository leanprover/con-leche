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
# The walked side of "declared = walked" at a plain block (tasks #643, #646)

Constructor `(t, j)`'s WALKED telescope `tyN` is, by the spec (`SpecWF.walked`), the walk's
outputs closed over the rest, `closeTelescope nds (nP + k) cur`, with every member hole replaced
by its member's application to the parameters.  Read in `M'` (`fnOf`), the replacement is a
change of valuation (`eval_replaceFVars`): the holes take `M'`'s formers at the parameters
(`hsOf M'`, `SpecWF.replVal_holes`), so the next domain is the next output read at the block
frame of `M'`'s holes.  The declared side reads the same there (`SpecWF.ftOf_walked`), so the two
telescopes agree at every prefix fit (`SpecWF.ftOf_fnOf`).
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

variable {env : Env} {s : ConLeche.BlockSpec}

/-- **The member holes read back at `M'`**: at the parameters' valuation, member hole `nP + c`
(replaced by its member's application to the parameters) reads as `M'`'s former at the
parameters, and the parameter variables as the parameters; past them nothing changes. -/
theorem _root_.ConLeche.SpecWF.replVal_holes (W : ConLeche.SpecWF env s)
    (M' : Name → List Nat → V) (φ : Name → Nat) {ps : List V} (hps : ps.length = s.p.nP)
    (as : List V) :
    ∀ l, l < s.p.nP + s.p.k + as.length →
      setFs (replVal M' φ (ConLeche.nestHoleImg (rootCtx s.p (s.env₁ env)) []) (setFs σ₀ 0 ps))
          (s.p.nP + s.p.k) as l =
        blockFrame s.p.nP s.p.k ps (hsOf M' φ s.p ps) as l := by
  obtain ⟨-, -, hrf⟩ := W.canonParams
  obtain ⟨hpl, hpv⟩ := W.params_fvars
  have hnP : (rootCtx s.p (s.env₁ env)).nP = s.p.nP := rfl
  have hps0 : ∀ l, l < s.p.nP → setFs σ₀ 0 ps l = ps.getD l empty := fun l hl => by
    have := setFs_at ps (σ := σ₀) (i := 0) (k := l) (by omega)
    rwa [Nat.zero_add] at this
  intro l hl
  unfold blockFrame
  by_cases hlP : l < s.p.nP
  · rw [setFs_lt as (by omega)]
    simp only [hlP, ↓reduceIte]
    simp only [replVal, ConLeche.nestHoleImg_root_lt_nP (ctx := rootCtx s.p (s.env₁ env))
      (by rw [hnP]; omega)]
    exact hps0 l hlP
  by_cases hlk : l < s.p.nP + s.p.k
  · rw [setFs_lt as (by omega)]
    simp only [hlP, hlk, ↓reduceIte]
    have hhi := rootCtx_hiAt s.p (s.env₁ env)
    have himg : ConLeche.nestHoleImg (rootCtx s.p (s.env₁ env)) [] l = some (Expr.mkAppN
        (.const ((rootCtx s.p (s.env₁ env)).names.getD (l - s.p.nP) .anonymous)
          (s.p.lps.map .param)) s.g.params) := by
      simp only [ConLeche.nestHoleImg]
      rw [ite_eq_left_iff.mpr (by intro h; exact absurd ⟨by rw [hnP]; omega, by omega⟩ h)]
      rw [hnP]; simp only [rootCtx, BlockShape.nestCtx, hrf]
    simp only [replVal, himg]
    have hc : l - s.p.nP < s.p.k := by omega
    have hnm : (rootCtx s.p (s.env₁ env)).names.getD (l - s.p.nP) .anonymous =
        (blkMem s.p (l - s.p.nP)).cvT.name := memberNames_getD hc
    rw [eval_mkAppN_appList, eval_const, hnm]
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
    have := setFs_at as
      (σ := replVal M' φ (ConLeche.nestHoleImg (rootCtx s.p (s.env₁ env)) []) (setFs σ₀ 0 ps))
      (i := s.p.nP + s.p.k) (k := l - (s.p.nP + s.p.k)) (by omega)
    rwa [show s.p.nP + s.p.k + (l - (s.p.nP + s.p.k)) = l by omega] at this

/-- **The walked telescope read in any model, field by field**: constructor `(t, j)`'s walked
telescope (`tyN`, the walk's outputs `nds` closed over the rest `cur`, the holes read back), read
in `M` at `φ`, has as next field set at a prefix `as` the next output read at the block frame of
`M`'s holes and `as`. -/
theorem _root_.ConLeche.SpecWF.fnOf_read (W : ConLeche.SpecWF env s) {t j : Nat}
    {nds : List Expr} {cur : Expr}
    (htyN : (ctorAt s.g t j).tyN = (ConLeche.closeTelescope nds (s.p.nP + s.p.k) cur).replaceFVars
      (ConLeche.nestHoleImg (rootCtx s.p (s.env₁ env)) []))
    (hlen : nds.length = (ctorAt s.g t j).nF) (hcur : Frame (s.p.nP + s.p.k + nds.length) cur)
    (hnds : ∀ l nd, nds[l]? = some nd → Frame (s.p.nP + s.p.k + l) nd)
    (M : Name → List Nat → V) (φ : Name → Nat) {ps : List V} (hps : ps.length = s.p.nP)
    (as : List V) (nd : Expr) (hnd : nds[as.length]? = some nd) :
    teleNth (fnOf M φ s.g ps t j) as.length as =
      eval M φ (blockFrame s.p.nP s.p.k ps (hsOf M φ s.p ps) as) ρ₀ nd := by
  obtain ⟨hndW, -, -⟩ := hnds _ nd hnd
  -- the hole images are closed
  obtain ⟨-, -, hrf⟩ := W.canonParams
  obtain ⟨-, hpv⟩ := W.params_fvars
  have himg : ∀ l x, ConLeche.nestHoleImg (rootCtx s.p (s.env₁ env)) [] l = some x →
      x.looseBVarsBounded 0 = true := by
    intro l x h
    simp only [ConLeche.nestHoleImg] at h
    split at h
    · cases h
      refine ConLeche.looseBVarsBounded_mkAppN rfl fun y hy => ?_
      have hy' : y ∈ s.g.params := by rw [← hrf]; exact hy
      obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hy'
      obtain ⟨ty, hx⟩ := hpv q _ (List.getElem?_eq_getElem hq)
      rw [hx]; rfl
    · cases h
  have hbs : ∀ b ∈ nds, b.looseBVarsBounded 0 = true := by
    intro b hb
    obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hb
    exact (hnds q _ (List.getElem?_eq_getElem hq)).2.1
  have hfr : Expr.WScoped (s.p.nP + s.p.k) (ConLeche.closeTelescope nds (s.p.nP + s.p.k) cur) :=
    ConLeche.closeTelescope_wscoped nds _ cur (fun k nd h => (hnds k nd h).1) hcur.1
  have hok : CloseOk ConLeche.closeTelescope (s.p.nP + s.p.k) nds cur :=
    closeOk_of_fvarsBelow hbs hcur.2.1 hfr.fvarsBelow
  have hstrip : ((ConLeche.closeTelescope nds (s.p.nP + s.p.k) cur).stripPis
      (ctorAt s.g t j).nF).isSome = true := by
    rw [← hlen]; exact stripPis_closeTelescope nds _ cur
  unfold fnOf
  rw [htyN, evalTele_replaceFVars himg _ _ _ _ hstrip,
    teleNth_evalTele_closeTelescope ρ₀ hlen hok as nd hnd]
  exact eval_congr_σ (d := s.p.nP + s.p.k + as.length) (W.replVal_holes M φ hps as)
    ρ₀ (Expr.WScoped.fvarsBelow hndW)

/-- **Declared = walked at a plain block, field by field**: at a prefix fit of the declared
telescope `ftOf M'`, its next field set is the walked telescope's (`fnOf M'`).  `mF` a model of
the formers' environment agreeing with `M'` there (`SpecWF.formersModel`). -/
theorem _root_.ConLeche.SpecWF.ftOf_fnOf (W : ConLeche.SpecWF env s)
    (hplainB : ∀ M ∈ s.g.cls, M.member.isSome = true)
    (m : EnvModel V env) (hoff : OffBase env m.M) {M' : Name → List Nat → V}
    (mF : EnvModel V (s.env₁ env)) (hagF : AgreeOn env m.M mF.M)
    (hoffF : OffBase (s.env₁ env) mF.M) (hagF₁ : AgreeOn (s.env₁ env) mF.M M')
    {φ : Name → Nat} {ps : List V} (hps : ps.length = s.g.nP)
    (hpf : FitsS ((BlockData.ofRun m.M s.p []).params φ) ps)
    (hH : ∀ i, i < s.p.k → (hsOf M' φ s.p ps).getD i empty ∈ˢ
      (BlockData.ofRun m.M s.p []).toLfp.holeTy φ ps i)
    {t j : Nat} (ht : t < s.g.cls.length) (hts : t < s.g.slots.length)
    (hj : j < (s.g.ctors.getD t []).length) (as : List V)
    (hfa : FitsP (ftOf M' φ s.g ps t j) as) (hlt : as.length < (ctorAt s.g t j).nF) :
    teleNth (ftOf M' φ s.g ps t j) as.length as = teleNth (fnOf M' φ s.g ps t j) as.length as := by
  obtain ⟨-, nds, cur, -, htyN, hlen, hcur, hnds, -, -, -, hO⟩ :=
    W.ftOf_walked hplainB m hoff mF hagF hoffF hagF₁ hps hpf hH ht hts hj
  obtain ⟨nd, hnd⟩ : ∃ nd, nds[as.length]? = some nd :=
    ⟨_, List.getElem?_eq_getElem (by rw [hlen]; exact hlt)⟩
  rw [hO as hfa nd hnd, W.fnOf_read htyN hlen hcur (fun l nd h => (hnds l nd h).1) M' φ
    (by rw [hps, W.gnP]) as nd hnd]
  exact eval_congr_M hagF₁ ρ₀ (hnds _ nd hnd).2

/-- **`M'`'s formers at the parameters lie in their hole types** (`ftOf_walked`'s `hH`), by the
formers' clauses `hF`, at parameters fitting the block's. -/
theorem _root_.ConLeche.SpecWF.hsOf_mem (W : ConLeche.SpecWF env s)
    (m : EnvModel V env) (hoff : OffBase env m.M) {M' : Name → List Nat → V}
    (hag : AgreeOn env m.M M')
    (hF : ∀ c, c < s.p.k → ∀ vals : List Nat, vals.length = s.p.lps.length →
      M' (blkMem s.p c).cvT.name vals ∈ˢ
        eval M' (Level.assign s.p.lps vals) σ₀ ρ₀ (blkMem s.p c).declared.type)
    {φ : Name → Nat} {ps : List V}
    (hpf : FitsS ((BlockData.ofRun m.M s.p []).params φ) ps) :
    ∀ i, i < s.p.k → (hsOf M' φ s.p ps).getD i empty ∈ˢ
      (BlockData.ofRun m.M s.p []).toLfp.holeTy φ ps i := by
  intro i hik
  have hbody : ∀ t, t < s.p.k → ∃ (u : Level) (bs : List Expr),
      (blkMem s.p t).cvT.type.stripPis (s.p.nP + (blkMem s.p t).nIdx) = some (bs, .sort u) ∧
      ∀ ψ : Name → Nat, u.eval ψ = s.p.resSort.eval ψ :=
    fun t ht => (W.formerFacts ht).2.2.2.2
  rw [← holeTy_eval m m [] (fun _ _ => rfl) hbody (fun t ht => (W.formerFacts ht).1) hik φ ps]
  simp only [hsOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hik,
    Option.map_some, Option.getD_some]
  obtain ⟨-, -, -, hlpd, ⟨u, bs, hst, -⟩⟩ := W.formerFacts hik
  have hresD := (W.declared _ (blkMem_mem hik)).2.2.1.resolves
  have hψ : ∀ n ∈ s.p.lps,
      Level.assign s.p.lps ((s.p.lps.map Level.param).map (Level.eval φ)) n = φ n := by
    intro n hn
    rw [List.map_map, show (Level.eval φ ∘ Level.param) = φ from rfl]
    exact assign_map_self φ _ hn
  have hFm := hF i hik ((s.p.lps.map Level.param).map (Level.eval φ)) (by simp)
  rw [← eval_congr_M hag ρ₀ hresD,
    (W.formerSem m hoff hik (Level.assign s.p.lps ((s.p.lps.map Level.param).map
      (Level.eval φ)))).1,
    eval_congr_φ hψ ρ₀ hlpd] at hFm
  have hsP := (stripPis_add_isSome s.p.nP _ (e := (blkMem s.p i).cvT.type)
    (by rw [hst]; rfl)).1
  rw [eval_piTele s.p.nP ρ₀ hsP] at hFm
  have hpar := (W.formerParsFit m hoff hik φ ps).mpr hpf
  exact appList_mem _ hFm hpar

/-- **Declared = walked at a plain block** (`SpecWF.ftOf_fnOf` with its model-side hypotheses
discharged): `M'` satisfying the formers' clauses `hF`, agreeing with `m` on `env`, at
parameters fitting the block's. -/
theorem _root_.ConLeche.SpecWF.ftOf_fnOf_run (W : ConLeche.SpecWF env s)
    (hplainB : ∀ M ∈ s.g.cls, M.member.isSome = true)
    (m : EnvModel V env) (hoff : OffBase env m.M) (hcov : LfpCover m [])
    {M' : Name → List Nat → V} (hag : AgreeOn env m.M M')
    (hF : ∀ c, c < s.p.k → ∀ vals : List Nat, vals.length = s.p.lps.length →
      M' (blkMem s.p c).cvT.name vals ∈ˢ
        eval M' (Level.assign s.p.lps vals) σ₀ ρ₀ (blkMem s.p c).declared.type)
    {φ : Name → Nat} {ps : List V} (hps : ps.length = s.g.nP)
    (hpf : FitsS (evalTele m.M φ σ₀ s.p.nP ρ₀ (blkMem s.p 0).cvT.type) ps)
    {t j : Nat} (ht : t < s.g.cls.length) (hts : t < s.g.slots.length)
    (hj : j < (s.g.ctors.getD t []).length) (as : List V)
    (hfa : FitsP (ftOf M' φ s.g ps t j) as) (hlt : as.length < (ctorAt s.g t j).nF) :
    teleNth (ftOf M' φ s.g ps t j) as.length as = teleNth (fnOf M' φ s.g ps t j) as.length as := by
  obtain ⟨mF, hagF, hoffF, -, -, hagF₁⟩ := W.formersModel m hoff hcov M' hag hF
  have hpf' : FitsS ((BlockData.ofRun m.M s.p []).params φ) ps := hpf
  exact W.ftOf_fnOf hplainB m hoff mF hagF hoffF hagF₁ hps hpf'
    (W.hsOf_mem m hoff hag hF hpf') ht hts hj as hfa hlt

end ConLeche.Unique
