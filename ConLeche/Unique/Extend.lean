module

public import ConLeche.Model.Inductives.BlockInstall
public import ConLeche.Verify.Inductives.BlockSpec
import ConLeche.Verify.Inductives.BlockFind
import ConLeche.Model.Inductives.StoredRecs
import ConLeche.Model.Inductives.StructBody
import ConLeche.Semantics.Inductives.BlockConsFind

public section

/-!
# The pre-block model extended by another model's block (task #643)

The uniqueness theorem compares the constructed model with an arbitrary model `M'` that agrees
with the pre-block `EnvModel` `m` off the block and satisfies the block's own clauses.  To read
the block's recursor type (and rules) through definitional-equality soundness at `M'`, it needs
an `EnvModel` valued by `M'` at the block: this module builds it at the constructors'
environment (`SpecWF.ctorsModel`), from the formers' and constructors' typing in `M'` alone,
reading the block's spec (`SpecWF`).

It is `blockCtors_model` (the constructed install) without the lfp record: the formers by
`consBlockInds_leaves` at `M'`'s formers (`SpecWF.formersModel`), the constructors by `consCtors`
at `M'`'s constructors, the point off their level count.  No block is recorded, so the model
covers the environment but at the members (`LfpCover … s.p.memberNames`).  A constructor's
parameters fit where the block's do (`SpecWF.ctorParsFit`: `SpecWF.ctorPars` and `formerPars`
read by `ParsDefEq.fitsS`).
-/

namespace ConLeche.Unique
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.Model
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal BlockShape MemberShape BlockSpec SpecWF
  σ₀ ρ₀)
open ConLeche.SetTheory.Tower (FitsS)

universe w

variable {V : Type w} [SetTheory V]

variable {env : Env} {s : BlockSpec}

/-- A constructor's leaf from `M'`: its value at its level count, the point off it. -/
noncomputable def ctorLeafOf (M' : Name → List Nat → V) (p₁ : BlockShape) (c j : Nat)
    (vals : List Nat) : V :=
  if vals.length = p₁.lps.length then M' (blkCtor p₁ c j).1.name vals else pt

/-- **Member `c` is stored at the formers' environment** as declared, with the block's capability
record. -/
theorem _root_.ConLeche.SpecWF.formerFind (h : SpecWF env s) {c : Nat} (hc : c < s.p.k) :
    (s.env₁ env).find? (blkMem s.p c).cvT.name =
      some (.indInfo (blkMem s.p c).declared (ConLeche.blockCapsAt s.p c s.isRec)) := by
  have hnames : (s.p.members.map (·.declared)).map (·.name) = s.p.memberNames := by
    show _ = s.p.members.map (·.cvT.name)
    rw [List.map_map]
    exact List.map_congr_left fun ms hms => (h.declared ms hms).1
  have hj : (s.p.members.map (·.declared))[c]? = some (blkMem s.p c).declared := by
    rw [List.getElem?_map, blkMem_getElem? hc]; rfl
  have hf := consBlockInds_find_self s.p s.isRec _ 0 env (by rw [hnames]; exact h.nodup) c _ hj
  rw [Nat.zero_add, (h.declared _ (blkMem_mem hc)).1] at hf
  exact hf

/-- **The formers' environment valued by `M'`**: `M'` agrees with the pre-block model `m` and
holds every former in its declared type (read in `M'`).  Then the formers' environment has a
model that agrees with `m` before the block, is `M'` at the formers, and so is `M'` on the whole
formers' environment. -/
theorem _root_.ConLeche.SpecWF.formersModel (h : SpecWF env s) (m : EnvModel V env)
    (hoff : OffBase env m.M) (hcov : LfpCover m []) (M' : Name → List Nat → V)
    (hag : AgreeOn env m.M M')
    (hF : ∀ c, c < s.p.k → ∀ vals : List Nat, vals.length = s.p.lps.length →
      M' (blkMem s.p c).cvT.name vals ∈ˢ
        eval M' (Level.assign s.p.lps vals) σ₀ ρ₀ (blkMem s.p c).declared.type) :
    ∃ mF : EnvModel V (s.env₁ env), AgreeOn env m.M mF.M ∧ OffBase (s.env₁ env) mF.M ∧
      LfpCover mF s.p.memberNames ∧
      (∀ c, c < s.p.k → mF.M (blkMem s.p c).cvT.name = M' (blkMem s.p c).cvT.name) ∧
      AgreeOn (s.env₁ env) mF.M M' := by
  have hD : ∀ (j : Nat) (cv : ConstantVal), (s.p.members.map (·.declared))[j]? = some cv →
      j < s.p.k ∧ cv = (blkMem s.p j).declared := by
    intro j cv hj
    rw [List.getElem?_map] at hj
    obtain ⟨ms, hms, rfl⟩ := Option.map_eq_some_iff.mp hj
    have hjk : j < s.p.k := (List.getElem?_eq_some_iff.mp hms).1
    exact ⟨hjk, by rw [Option.some.inj ((blkMem_getElem? hjk).symm.trans hms)]⟩
  have hDF := fun j (hj : j < s.p.k) => h.declared _ (blkMem_mem hj)
  have hnames : (s.p.members.map (·.declared)).map (·.name) = s.p.memberNames := by
    show _ = s.p.members.map (·.cvT.name)
    rw [List.map_map]
    exact List.map_congr_left fun ms hms => (h.declared ms hms).1
  obtain ⟨mF, hagF, -, hoffF, hcovF, hvalF⟩ := consBlockInds_leaves s.p s.isRec m
    (decl := s.p.members.map (·.declared)) (fun c => M' (blkMem s.p c).cvT.name)
    (by rw [hnames]; exact h.nodup)
    (fun j cv hj => by
      obtain ⟨hjk, rfl⟩ := hD j cv hj
      rw [(hDF j hjk).1]; exact h.unresM _ (blkMem_mem hjk))
    (fun j cv hj => by
      obtain ⟨hjk, rfl⟩ := hD j cv hj
      rw [(hDF j hjk).1]; exact h.opM _ (blkMem_mem hjk))
    (fun j cv hj => by obtain ⟨hjk, rfl⟩ := hD j cv hj; exact (hDF j hjk).2.2.1.resolves)
    (fun j cv hj vals hl => by
      obtain ⟨hjk, rfl⟩ := hD j cv hj
      obtain ⟨-, hlps, hok, -⟩ := hDF j hjk
      have hlps' : (blkMem s.p j).declared.levelParams = s.p.lps := by
        rw [hlps]; exact h.lps _ (blkMem_mem hjk)
      refine ⟨hok.wdTy m hoff _, ?_⟩
      rw [hlps'] at hl ⊢
      rw [eval_congr_M hag ρ₀ hok.resolves]
      exact hF j hjk vals hl)
    (fun j cv hj env' henv hres => by
      have hf := consBlockInds_find_self s.p s.isRec _ 0 env (by rw [hnames]; exact h.nodup) j cv hj
      rw [Nat.zero_add] at hf
      exact ConLeche.EnvWF.cons_of_mem h.wf₁ (ConLeche.Env.find?_mem hf)
        (fun _ _ _ he => nomatch he) (fun _ _ _ _ _ he => nomatch he) henv hres)
    _ 0 env m [] (fun j => by rw [Nat.zero_add])
    (fun j cv hj => by obtain ⟨hjk, rfl⟩ := hD j cv hj; exact (hDF j hjk).2.2.1.resolves)
    (fun j cv _ hj => by obtain ⟨hjk, rfl⟩ := hD j cv hj; exact (hDF j hjk).2.2.1.fresh)
    (fun _ _ => rfl) (fun _ h => h) hoff hcov
  have hval : ∀ c, c < s.p.k → mF.M (blkMem s.p c).cvT.name = M' (blkMem s.p c).cvT.name := by
    intro c hc
    have hj : (s.p.members.map (·.declared))[c]? = some (blkMem s.p c).declared := by
      rw [List.getElem?_map, blkMem_getElem? hc]; rfl
    have := hvalF c _ (Nat.zero_le _) (by rw [Nat.zero_add, List.length_map]; exact hc) hj
    rwa [(hDF c hc).1] at this
  refine ⟨mF, hagF, hoffF, by rw [List.nil_append, hnames] at hcovF; exact hcovF, hval, ?_⟩
  intro n hn
  by_cases hmem : n ∈ s.p.memberNames
  · obtain ⟨c, hc, hce⟩ := List.getElem_of_mem hmem
    have hck : c < s.p.k := by simpa [BlockShape.memberNames, BlockShape.k] using hc
    have : n = (blkMem s.p c).cvT.name := by
      rw [← hce, ← memberNames_getD hck, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]
      rfl
    subst this
    exact hval c hck
  · have hfind : (s.env₁ env).find? n = env.find? n :=
      ConLeche.Semantics.consBlockInds_find?_of_ne fun cv hcv hcn =>
        hmem (by rw [← hnames, ← hcn]; exact List.mem_map_of_mem hcv)
    rw [hfind] at hn
    exact (hagF n hn).symm.trans (hag n hn)

/-- **The formers' and constructors' environment valued by `M'`** (see the module docstring):
`M'` agrees with the pre-block model on its environment, and holds the block's formers and
constructors in their declared types (read in `M'` itself).  The result is an `EnvModel` of
the constructors' environment that agrees with `m` before the block, is `M'` at the formers,
and is `M'` at the constructors at their level count. -/
theorem _root_.ConLeche.SpecWF.ctorsModel (h : SpecWF env s) (m : EnvModel V env)
    (hoff : OffBase env m.M) (hcov : LfpCover m []) (M' : Name → List Nat → V)
    (hag : AgreeOn env m.M M')
    (hF : ∀ c, c < s.p.k → ∀ vals : List Nat, vals.length = s.p.lps.length →
      M' (blkMem s.p c).cvT.name vals ∈ˢ
        eval M' (Level.assign s.p.lps vals) σ₀ ρ₀ (blkMem s.p c).declared.type)
    (hC : ∀ c, c < s.p.k → ∀ j, j < (blkMem s.p c).ctors.length → ∀ vals : List Nat,
      vals.length = s.p.lps.length →
      M' (blkCtor s.p c j).1.name vals ∈ˢ
        eval M' (Level.assign s.p.lps vals) σ₀ ρ₀ (blkCtor s.p c j).1.type) :
    ∃ mC : EnvModel V (s.envC env),
      AgreeOn env m.M mC.M ∧
      (∀ c, c < s.p.k → mC.M (blkMem s.p c).cvT.name = M' (blkMem s.p c).cvT.name) ∧
      (∀ c, c < s.p.k → ∀ j, j < (blkMem s.p c).ctors.length → ∀ vals : List Nat,
        vals.length = s.p.lps.length →
          mC.M (blkCtor s.p c j).1.name vals = M' (blkCtor s.p c j).1.name vals) ∧
      OffBase (s.envC env) mC.M ∧
      ((∀ c, c < s.p.k → ∀ j, j < (blkMem s.p c).ctors.length → ∀ vals : List Nat,
        vals.length ≠ s.p.lps.length → M' (blkCtor s.p c j).1.name vals = pt) →
        AgreeOn (s.envC env) mC.M M') := by
  have hCt := fun c (hc : c < s.p.k) j (hj : j < (blkMem s.p c).ctors.length) =>
    h.ctor c j _ _ (blkMem_getElem? hc) (blkCtor_getElem? hj)
  have hClps : ∀ c, c < s.p.k → ∀ j, j < (blkMem s.p c).ctors.length →
      (blkCtor s.p c j).1.levelParams = s.p.lps := fun c hc j hj =>
    h.ctorLps _ (blkCtor_mem_allCtors hc hj)
  -- the pre-block names stay stored at the formers' environment
  have henv₁ : ∀ n, (env.find? n).isSome = true → (s.env₁ env).find? n = env.find? n := by
    intro n hn
    refine ConLeche.Semantics.consBlockInds_find?_of_ne fun cv hcv hcn => ?_
    obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp hcv
    have hfr := (h.declared ms hms).2.2.1.fresh
    rw [hcn] at hfr; rw [hfr] at hn; exact nomatch hn
  obtain ⟨mF, hagF, hoffF, hcovF, hvalF, hagF'⟩ := h.formersModel m hoff hcov M' hag hF
  -- the constructors, valued by `M'` at their level count
  let ι := {x : Nat × Nat // x ∈ ctorIx s.p}
  let ci : ι → ConstantInfo := fun x => ctorCI s.p x.1
  let L : ι → List Nat → V := fun x => ctorLeafOf M' s.p x.1.1 x.1.2
  have hx : ∀ x : ι, x.1.1 < s.p.k ∧ x.1.2 < (blkMem s.p x.1.1).ctors.length :=
    fun x => mem_ctorIx.mp x.2
  have hattach : (ctorIx s.p).attach.map ci = (ctorIx s.p).map (ctorCI s.p) :=
    List.attach_map_val
  obtain ⟨m₂, hag₂, -, hoff₂, -, hval₂⟩ := consCtors ci L mF.M
    (fun x => ⟨_, _, _, _, rfl⟩)
    (fun x => h.unresC _ (blkCtor_mem_allCtors (hx x).1 (hx x).2))
    (fun x => h.opC _ (blkCtor_mem_allCtors (hx x).1 (hx x).2))
    (fun x => (hCt _ (hx x).1 _ (hx x).2).1.resolves)
    (fun x vals hl => by
      obtain ⟨hc, hj⟩ := hx x
      have hok := (hCt _ hc _ hj).1
      have hlC := hClps _ hc _ hj
      show WellDenotedTy mF.M (Level.assign (blkCtor s.p x.1.1 x.1.2).1.levelParams vals) σ₀ ρ₀
          (blkCtor s.p x.1.1 x.1.2).1.type ∧
        L x vals ∈ˢ eval mF.M (Level.assign (blkCtor s.p x.1.1 x.1.2).1.levelParams vals) σ₀ ρ₀
          (blkCtor s.p x.1.1 x.1.2).1.type
      change vals.length = (blkCtor s.p x.1.1 x.1.2).1.levelParams.length at hl
      rw [hlC] at hl ⊢
      refine ⟨hok.wdTy mF hoffF _, ?_⟩
      show (if vals.length = s.p.lps.length then _ else pt) ∈ˢ _
      simp only [hl, ↓reduceIte]
      rw [eval_congr_M hagF' ρ₀ hok.resolves]
      exact hC _ hc _ hj vals hl)
    (fun x vals hl => by
      show (if vals.length = s.p.lps.length then _ else pt) = pt
      have hl' : vals.length ≠ s.p.lps.length := by
        rw [← hClps _ (hx x).1 _ (hx x).2]; exact hl
      simp only [hl', ↓reduceIte])
    (fun x env'' henv hcr => by
      obtain ⟨hc, hj⟩ := hx x
      have hf := h.ctorFind _ (blkMem_mem hc) _ (blkCtor_mem hj)
      exact ConLeche.EnvWF.cons_of_mem h.wfC (ConLeche.Env.find?_mem hf)
        (fun _ _ _ he => nomatch he) (fun _ _ _ _ _ he => nomatch he) henv hcr)
    s.p.memberNames
    (fun x C hC => by
      obtain ⟨hc, hj⟩ := hx x
      obtain ⟨-, bs, es, hst⟩ := hCt _ hc _ hj
      rw [ctorEntry_head rfl hst (by rw [ConLeche.Expr.getAppFn_mkAppN]; rfl) hC]
      exact List.mem_map_of_mem (blkMem_mem hc))
    (ctorIx s.p).attach (s.env₁ env) mF
    (by
      rw [show ((ctorIx s.p).attach.map fun x => (ci x).name) =
        (ctorIx s.p).map (fun x => (ctorCI s.p x).name) from
          List.attach_map_val (f := fun x => (ctorCI s.p x).name),
        ctorIx_names]
      exact h.nodupC)
    (fun x _ => (hCt _ (hx x).1 _ (hx x).2).1.fresh)
    (fun _ h => h) (fun _ _ => rfl) hoffF hcovF
  rw [ConLeche.BlockSpec.envC, consBlockCtors_eq_list, ← hattach]
  refine ⟨m₂, fun n hn => (hagF n hn).trans (hag₂ n (by rw [henv₁ n hn]; exact hn)),
    fun c hc => ?_, fun c hc j hj vals hl => ?_, hoff₂, fun harity n hn => ?_⟩
  · rw [← hag₂ _ (by rw [h.formerFind hc]; rfl), hvalF c hc]
  · have := hval₂ ⟨(c, j), mem_ctorIx.mpr ⟨hc, hj⟩⟩ (List.mem_attach _ _)
    rw [show (ci ⟨(c, j), mem_ctorIx.mpr ⟨hc, hj⟩⟩).name = (blkCtor s.p c j).1.name from rfl] at this
    rw [this]
    show (if vals.length = s.p.lps.length then _ else pt) = _
    simp only [hl, ↓reduceIte]
  · -- the whole constructors' environment, given `M'` is the point off the count
    by_cases hxn : ∃ x : ι, (ci x).name = n
    · obtain ⟨x, rfl⟩ := hxn
      rw [hval₂ x (List.mem_attach _ _)]
      funext vals
      show (if vals.length = s.p.lps.length then _ else pt) = _
      by_cases hl : vals.length = s.p.lps.length
      · simp only [hl, ↓reduceIte]; rfl
      · simp only [hl, ↓reduceIte]
        exact (harity _ (hx x).1 _ (hx x).2 vals hl).symm
    · have hn₁ : ((s.env₁ env).find? n).isSome = true := by
        change (List.find? _ (((ctorIx s.p).attach.map ci).reverse ++ (s.env₁ env).consts)).isSome
          = true at hn
        rw [List.find?_append] at hn
        have hnone : (((ctorIx s.p).attach.map ci).reverse).find? (·.name == n) = none := by
          refine List.find?_eq_none.mpr fun c₀ hc₀ hb => hxn ?_
          obtain ⟨x, -, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hc₀)
          exact ⟨x, beq_iff_eq.mp hb⟩
        rw [hnone, Option.none_or] at hn
        exact hn
      exact (hag₂ n hn₁).symm.trans (hagF' n hn₁)

/-- **Member `c`'s former types on values** at a model of the pre-block environment: the declared
type's value is the checked one's (`SpecWF.declared`), the function space over the member's
parameters and indices into the block's universe (`SpecWF.former`). -/
theorem _root_.ConLeche.SpecWF.formerSem (h : SpecWF env s) (m : EnvModel V env)
    (hoff : OffBase env m.M) {c : Nat} (hc : c < s.p.k) (φ : Name → Nat) :
    eval m.M φ σ₀ ρ₀ (blkMem s.p c).declared.type = eval m.M φ σ₀ ρ₀ (blkMem s.p c).cvT.type ∧
      eval m.M φ σ₀ ρ₀ (blkMem s.p c).cvT.type =
        piTele (teleS m.M φ (s.p.nP + (blkMem s.p c).nIdx) (blkMem s.p c).cvT.type)
          fun _ => (univ (s.p.resSort.eval φ) : V) := by
  obtain ⟨hok, u, bs, hst, hu⟩ := h.former c _ (blkMem_getElem? hc)
  obtain ⟨-, -, hokD, hd⟩ := h.declared _ (blkMem_mem hc)
  refine ⟨hokD.eval_defEq m hoff hok hd φ, ?_⟩
  rw [eval_piTele _ ρ₀ (by rw [hst]; rfl)]
  refine piTele_congr _ fun as _ => ?_
  rw [← stripPis_snd_eq_piBody _ hst, eval_sort, hu]

/-- **The members' parameters have member 0's fits** (`SpecWF.formerPars`), at a model of the
pre-block environment. -/
theorem _root_.ConLeche.SpecWF.formerParsFit (h : SpecWF env s) (m : EnvModel V env)
    (hoff : OffBase env m.M) {c : Nat} (hc : c < s.p.k) (ψ : Name → Nat) (ps : List V) :
    FitsS (teleS m.M ψ s.p.nP (blkMem s.p c).cvT.type) ps ↔
      FitsS (teleS m.M ψ s.p.nP (blkMem s.p 0).cvT.type) ps := by
  have hF := fun c (hc : c < s.p.k) => (h.former c _ (blkMem_getElem? hc)).1
  rcases c with _ | c
  · exact Iff.rfl
  · have h0 : 0 < s.p.k := by omega
    have hP := h.formerPars c _ (blkMem_getElem? hc)
    exact hP.fitsS m hoff (hF _ hc).noFvar (hF _ hc).closed (hF 0 h0).noFvar (hF 0 h0).closed ψ
      ((hF _ hc).wdTy m hoff ψ).1 ((hF 0 h0).wdTy m hoff ψ).1 s.p.nP (Nat.le_refl _) ps

/-- **A constructor's parameters fit where the block's do**: at a model `mF` of the formers'
environment agreeing with the pre-block model `m`, parameters fitting member 0's parameter
telescope (at `m`) fit constructor `j` of member `c`'s (member `c`'s by `formerPars`, the
constructor's by `ctorPars`). -/
theorem _root_.ConLeche.SpecWF.ctorParsFit (h : SpecWF env s) (m : EnvModel V env)
    (hoff : OffBase env m.M) (mF : EnvModel V (s.env₁ env)) (hagF : AgreeOn env m.M mF.M)
    (hoffF : OffBase (s.env₁ env) mF.M) {c j : Nat} (hc : c < s.p.k)
    (hj : j < (blkMem s.p c).ctors.length) (ψ : Name → Nat) (ps : List V)
    (hps : FitsS (teleS m.M ψ s.p.nP (blkMem s.p 0).cvT.type) ps) :
    FitsS (teleS mF.M ψ s.p.nP (blkCtor s.p c j).1.type) ps := by
  have hF := fun c (hc : c < s.p.k) => (h.former c _ (blkMem_getElem? hc)).1
  -- member `c`'s parameters, at `m`
  have hpc : FitsS (teleS m.M ψ s.p.nP (blkMem s.p c).cvT.type) ps :=
    (h.formerParsFit m hoff hc ψ ps).mpr hps
  -- the constructor's, at `mF`
  have hok := (h.ctor c j _ _ (blkMem_getElem? hc) (blkCtor_getElem? hj)).1
  have hP := h.ctorPars _ (blkMem_mem hc) _ (blkCtor_mem hj)
  have hwT : WellDenoted mF.M ψ σ₀ ρ₀ (blkMem s.p c).cvT.type :=
    (WD_congr_M hagF ρ₀ (hF c hc).resolves).mp ((hF c hc).wdTy m hoff ψ).1
  refine ((hP.fitsS mF hoffF hok.noFvar hok.closed (hF c hc).noFvar (hF c hc).closed ψ
    (hok.wdTy mF hoffF ψ).1 hwT) s.p.nP (Nat.le_refl _) ps).mpr ?_
  change FitsS (teleS m.M ψ s.p.nP (blkMem s.p c).cvT.type) ps at hpc
  rwa [teleS, evalTele_congr_M hagF _ _ (hF c hc).resolves] at hpc

end ConLeche.Unique
