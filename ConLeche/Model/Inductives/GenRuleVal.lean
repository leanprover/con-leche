module

public import ConLeche.Model.Inductives.GenRuleSyn
public import ConLeche.Semantics.EvalGen

public section

/-!
# The stored generated rule on values (task NOTERM, wave B, L5 Gen bulk F1)

The value of a generated rule (`classGenRule`, stored as generated) applied to a spine fitting
its λ-telescope — the prefix `xs` (a fit of the shared prefix's opened telescope) and the
declared fields `fs` (a fit of the constructor's declared type `x.tyD` at the prefix's values):
the minor premise's slot value applied to the fields and, per recursive field, the `ih` λ over
`genIhd`'s telescope of the callee's value applied to the prefix, the `ih`'s index arguments
and the applied field (`appList_classGenRule`).  The callee's value is `N` at the callee's
family position (`genRecIdx`), given by `hN`: at the recursors' model it is the family leaf.

* `scoped_classGenRule` — the pieces of the rule are scoped (`CloseOk` of both closings);
* `appList_classGenRule` — the rule's value at a fitting spine.

This replaces the old readings `genIhdR`/`genIhsR`/`readLamBs` (`GenRuleSyn.lean`) and the
λ-tower spellings of `GenRecRules.lean`.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory ConLeche.Verify
open ConLeche.SetTheory.Tower (TeleS FitsS)
open ConLeche (Expr Name Level ClassGen ClassGenScoped ClassRead ClassCtor classGenRule
  closeLams ScB ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]

/-- `genMinorSlot` is the generator's slot search. -/
theorem genMinorSlot_eq (g : ClassGen) (rd : ClassRead) (c j : Nat) :
    genMinorSlot g rd c j = (genSlotOf g (genClsOf rd c) (genCtorAt g rd c j).cv.name).getD 0 :=
  rfl

/-- An `ih` λ of the generated rule is scoped at the rule frame, and closes as `eval_closeLams`
asks. -/
theorem ih_scoped {g : ClassGen} (hg : ClassGenScoped g) {x : ClassCtor} {fvs ws : List Expr}
    (hfvs : ∀ k, k < x.nF → ∃ ty, fvs.getD k default = .fvar (g.pre.length + k) ty ∧
      ScB (g.pre.length + k) ty)
    {q : Nat × Nat × Nat} (hq : q.1 < x.nF) (hw : ScB (g.pre.length + x.nF) (ws.getD q.1 default))
    {r : Name} {rlvls : List Level} {xs idx : List Expr}
    (hparts : g.ihParts q.2.1 q.2.2 (ws.getD q.1 default) (g.pre.length + x.nF) = some (xs, idx)) :
    CloseOk closeLams (g.pre.length + x.nF) (xs.map g.binder)
      (Expr.mkAppN (.const r rlvls) (genPvars g ++ idx ++
        [Expr.mkAppN (fvs.getD q.1 default) xs])) ∧
    ScB (g.pre.length + x.nF) (closeLams (xs.map g.binder) (g.pre.length + x.nF)
      (Expr.mkAppN (.const r rlvls) (genPvars g ++ idx ++
        [Expr.mkAppN (fvs.getD q.1 default) xs]))) := by
  obtain ⟨hxl, hxs, hidx⟩ := ConLeche.ClassGen.ihParts_scoped hw (Nat.le_refl _) hparts
  have hbs : ∀ (k : Nat) (nd : Expr), (xs.map g.binder)[k]? = some nd →
      ScB (g.pre.length + x.nF + k) nd := by
    intro k nd hk
    rw [List.getElem?_map] at hk
    cases hx : xs[k]? with
    | none => rw [hx] at hk; exact nomatch hk
    | some y =>
      rw [hx] at hk
      obtain rfl := (Option.some.inj hk).symm
      obtain ⟨ty, hye, hty⟩ := hxs k y hx
      exact ScB.binder g hye hty
  have hbody : ScB (g.pre.length + x.nF + (xs.map g.binder).length)
      (Expr.mkAppN (.const r rlvls) (genPvars g ++ idx ++
        [Expr.mkAppN (fvs.getD q.1 default) xs])) := by
    rw [List.length_map, hxl]
    refine ScB.mkAppN (ScB.const _ _ _) fun a ha => ?_
    rcases List.mem_append.mp ha with ha | ha
    · rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
        obtain ⟨T, hT, hTs⟩ := genPvars_scoped hg k _ (List.getElem?_eq_getElem hk)
        rw [hT]
        have := genPvars_length g
        exact ScB.fvar (by omega) hTs
      · exact hidx a ha
    · simp only [List.mem_singleton] at ha
      subst ha
      obtain ⟨ty, hf, hty⟩ := hfvs q.1 hq
      rw [hf]
      refine ScB.mkAppN (ScB.fvar (by omega) hty) fun b hb => ?_
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
      obtain ⟨ty', hye, hty'⟩ := hxs k _ (List.getElem?_eq_getElem hk)
      rw [hye]
      exact ScB.fvar (by omega) hty'
  exact ⟨closeOk_closeLams_of_scoped hbs hbody, ScB.of_closeLams hbs hbody⟩

private theorem lamTele_heq {V : Type w} [SetTheory V] {n m : Nat} (hn : n = m)
    {T : TeleS V n} {T' : TeleS V m} {f : List V → V} {f' : List V → V}
    {hT : ConLeche.SetTheory.Tower.HasTele T} {hT' : ConLeche.SetTheory.Tower.HasTele T'}
    {hf : ConLeche.SetTheory.Tower.HasListFun n f} {hf' : ConLeche.SetTheory.Tower.HasListFun m f'}
    (hTeq : HEq T T') (hfeq : ∀ bs, FitsS T' bs → f bs = f' bs) :
    lamTele T f hT hf = lamTele T' f' hT' hf' := by
  subst hn
  obtain rfl := eq_of_heq hTeq
  exact lamTele_congr T fun bs hbs => hfeq bs hbs

/-- **The stored generated rule's value at a fitting spine** (`classGenRule` at recursor `c`'s
class and `j`-th constructor `x`): at a prefix `xs` fitting the shared prefix and fields `fs`
fitting `x`'s declared type at the prefix's values, the rule applied to `xs ++ fs` is the minor
premise's slot value applied to the fields and the `ih` λs of `genIhd`, each calling `N` at its
callee's family position. -/
theorem appList_classGenRule {M : Name → List Nat → V} {φ : Name → Nat} {g : ClassGen}
    (hg : ClassGenScoped g) {rd : ClassRead} {recOf : Nat → Option Name} {rlvls : List Level}
    {c j : Nat} (hx : genCtorAt g rd c j ∈ g.ctors.getD (genClsOf rd c) []) {rhs : Expr}
    (h : classGenRule g recOf rlvls (genClsOf rd c) (genCtorAt g rd c j) = some rhs)
    (N : Nat → V)
    (hN : ∀ t r, recOf t = some r → M r (rlvls.map (Level.eval φ)) = N (genRecIdx rd t))
    {xs fs : List V} (hxs : FitsS (openTele M φ ρ₀ σ₀ 0 g.pre) xs)
    (hfs : FitsS (evalTele M φ (setFs σ₀ 0 xs) (genCtorAt g rd c j).nF ρ₀
      (genCtorAt g rd c j).tyD) fs) :
    appList (eval M φ σ₀ ρ₀ rhs) (xs ++ fs) =
      appList (xs.getD (g.nP + genMinorSlot g rd c j) empty)
        (fs ++ (genIhd M φ g rd xs c j fs).map fun q =>
          lamTele q.tele fun bs => appList (N q.t) (xs ++ q.is bs ++ [q.x bs])) := by
  generalize hxe : genCtorAt g rd c j = x at hx h hfs
  obtain ⟨s, fvs, res, ws, ihs, hslot, hsl, hop, hws, rfl, hlen, hihs⟩ := classGenRule_spec h
  obtain ⟨hpl, hpre⟩ := ConLeche.ClassGen.prefixBinders_scoped hg hg.pre
  have htyD : ScB g.pre.length x.tyD := (hg.tyD _ x hx).mono (by omega)
  obtain ⟨hfl, hfvs0, -⟩ := ScB.openPis hop htyD
  have hfvs : ∀ k, k < x.nF → ∃ ty, fvs.getD k default = .fvar (g.pre.length + k) ty ∧
      ScB (g.pre.length + k) ty := by
    intro k hk
    obtain ⟨ty, hye, hty⟩ := hfvs0 k _ (List.getElem?_eq_getElem (by omega))
    exact ⟨ty, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
      Option.getD_some, hye], hty⟩
  have hwsB : ∀ i, i < x.nF → ScB (g.pre.length + x.nF) (ws.getD i default) := by
    intro i hi
    refine ScB.targetPiDomsWith_getD hws ((hg.tyN _ x hx).mono (by omega)) (fun a ha => ?_)
      (by omega)
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
    obtain ⟨ty, hye, hty⟩ := hfvs0 k _ (List.getElem?_eq_getElem hk)
    rw [hye]
    exact ScB.fvar (by omega) hty
  have hrecs : ∀ q ∈ x.recs, q.1 < x.nF := fun q hq => (ConLeche.ClassGen.recs_mem hq).1
  have hxl : xs.length = g.pre.length := by
    have := hxs.length_eq; simpa using this
  -- the rule's closing
  have hbs : ∀ (k : Nat) (nd : Expr), (g.pre ++ fvs.map g.binder)[k]? = some nd →
      ScB (0 + k) nd := by
    intro k nd hk
    rw [Nat.zero_add]
    rcases Nat.lt_or_ge k g.pre.length with h1 | h1
    · rw [List.getElem?_append_left h1] at hk; exact hpre k nd hk
    · rw [List.getElem?_append_right h1, List.getElem?_map] at hk
      cases hy : fvs[k - g.pre.length]? with
      | none => rw [hy] at hk; exact nomatch hk
      | some y =>
        rw [hy] at hk
        obtain rfl := (Option.some.inj hk).symm
        obtain ⟨ty, hye, hty⟩ := hfvs0 _ y hy
        rw [show g.pre.length + (k - g.pre.length) = k by omega] at hty
        exact ScB.binder g hye hty
  have hihsS : ∀ ih ∈ ihs, ScB (g.pre.length + x.nF) ih := by
    intro ih hih
    obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hih
    obtain ⟨q, hq⟩ : ∃ q, x.recs[l]? = some q :=
      ⟨_, List.getElem?_eq_getElem (by rw [← hlen]; exact hl)⟩
    obtain ⟨xs', idx, r, ih, hih', hparts, -, hihe⟩ := hihs l q hq
    rw [List.getElem?_eq_getElem hl] at hih'
    rw [Option.some.inj hih', hihe]
    have hq1 := hrecs q (List.mem_of_getElem? hq)
    exact (ih_scoped hg hfvs hq1 (hwsB _ hq1) hparts).2
  have hbody : ScB (0 + (g.pre ++ fvs.map g.binder).length)
      (Expr.mkAppN (g.slotVar s) (fvs ++ ihs)) := by
    have hL : 0 + (g.pre ++ fvs.map g.binder).length = g.pre.length + x.nF := by simp [hfl]
    rw [hL, show g.slotVar s = .fvar (g.nP + s) (.sort .zero) from rfl]
    refine ScB.mkAppN (ScB.fvar (by omega) (ScB.sort _ _))
      fun a ha => ?_
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
      obtain ⟨ty, hye, hty⟩ := hfvs0 k _ (List.getElem?_eq_getElem hk)
      rw [hye]; exact ScB.fvar (by omega) hty
    · exact hihsS a ha
  rw [eval_closeLams ρ₀ _ σ₀ 0 _ (closeOk_closeLams_of_scoped hbs hbody)]
  -- the spine fits the rule's telescope
  obtain ⟨-, hheq, -⟩ := openTele_openPisAtFvars (M := M) (φ := φ) ρ₀ x.nF (setFs σ₀ 0 xs) hop
    htyD.1.fvarsBelow
  have hfit : FitsS (openTele M φ ρ₀ σ₀ 0 (g.pre ++ fvs.map g.binder)) (xs ++ fs) := by
    refine (FitsS_openTele_append ρ₀ g.pre _ σ₀ 0 hxl).mpr ⟨hxs, ?_⟩
    rw [Nat.zero_add]
    exact (FitsS_of_heq (by simp [hfl]) hheq fs).mpr hfs
  rw [appList_lamTele _ hfit, eval_mkAppN_appList, List.map_append]
  have hfl' : fs.length = x.nF := by
    have := (FitsS_of_heq (by simp [hfl]) hheq fs).mpr hfs
    simpa [hfl] using this.length_eq
  congr 1
  · -- the minor's slot
    show setFs σ₀ 0 (xs ++ fs) (g.nP + s) = _
    rw [genMinorSlot_eq, hxe, hslot, Option.getD_some]
    have := setFs_at (xs ++ fs) (σ := σ₀) (i := 0) (k := g.nP + s) (by simp; omega)
    rw [Nat.zero_add] at this
    rw [this, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega)]
  congr 1
  · -- the fields
    rw [eval_fvars_setFs σ₀ ρ₀ (i := g.pre.length) (fun k y hy => by
      obtain ⟨ty, hye, -⟩ := hfvs0 k y hy; exact ⟨ty, hye⟩) (by simp; omega)]
    rw [List.drop_left' hxl, List.take_of_length_le (by omega)]
  · -- the inductive hypotheses
    subst hxe
    unfold genIhd
    refine List.ext_getElem? fun l => ?_
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_map]
    cases hq : (genCtorAt g rd c j).recs[l]? with
    | none =>
      have : ihs[l]? = none := List.getElem?_eq_none (by
        have := List.getElem?_eq_none_iff.mp hq; omega)
      simp [this]
    | some q =>
      obtain ⟨xs', idx, r, ih, hih', hparts, hr, hihe⟩ := hihs l q hq
      have hq1 := hrecs q (List.mem_of_getElem? hq)
      rw [hih', Option.map_some, Option.map_some, Option.map_some, Option.some.injEq]
      dsimp only
      have hfvq : (((ConLeche.openPisAtFvars (genCtorAt g rd c j).nF (genCtorAt g rd c j).tyD
            g.pre.length).map (·.1)).getD []).getD q.1 default = fvs.getD q.1 default := by
        rw [hop, Option.map_some, Option.getD_some]
      have hbi : (g.ihParts q.2.1 q.2.2
          (((ConLeche.targetPiDomsWith (((ConLeche.openPisAtFvars (genCtorAt g rd c j).nF
            (genCtorAt g rd c j).tyD g.pre.length).map (·.1)).getD [])
            (genCtorAt g rd c j).tyN).getD []).getD q.1 default)
          (g.pre.length + (genCtorAt g rd c j).nF)).getD ([], []) = (xs', idx) := by
        rw [hop, Option.map_some, Option.getD_some, hws, Option.getD_some, hparts, Option.getD_some]
      have hn : (((g.ihParts q.2.1 q.2.2
          (((ConLeche.targetPiDomsWith (((ConLeche.openPisAtFvars (genCtorAt g rd c j).nF
            (genCtorAt g rd c j).tyD g.pre.length).map (·.1)).getD [])
            (genCtorAt g rd c j).tyN).getD []).getD q.1 default)
          (g.pre.length + (genCtorAt g rd c j).nF)).getD ([], [])).1.map g.binder).length =
          (xs'.map g.binder).length := by
        rw [hbi]
      rw [hihe, eval_closeLams ρ₀ _ _ _ _ (ih_scoped hg hfvs hq1 (hwsB _ hq1) hparts).1]
      refine lamTele_heq (V := V) hn.symm ?_ fun bs _ => ?_
      · rw [congrArg Prod.fst hbi]
      · rw [congrArg Prod.fst hbi, congrArg Prod.snd hbi, hfvq, eval_mkAppN_appList, eval_const,
          hN _ _ hr, List.map_append, List.map_append, List.map_singleton]
        congr 2
        have hpv := genPvars_scoped hg
        rw [List.map_congr_left (g := eval M φ (setFs σ₀ 0 (xs ++ fs)) ρ₀) fun a ha => by
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
          obtain ⟨T, hT, -⟩ := hpv k _ (List.getElem?_eq_getElem hk)
          rw [hT, eval_fvar, eval_fvar, setFs_lt bs (by have := genPvars_length g; omega)]]
        rw [eval_fvars_setFs σ₀ ρ₀ (i := 0) (fun k a ha => by
          obtain ⟨T, hT, -⟩ := hpv k a ha; exact ⟨T, by rw [Nat.zero_add]; exact hT⟩)
          (by simp [genPvars_length]; omega)]
        rw [List.drop_zero, genPvars_length, List.take_left' hxl]

end ConLeche.Model
