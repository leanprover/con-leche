module

public import ConLeche.Model.Inductives.GenRuleVal
import ConLeche.Verify.Inductives.GenDepth

public section

/-!
# The minor premise on values (task NOTERM, wave B, L5 Gen bulk F6)

The minor premise of recursor `c`'s `j`-th constructor `x` sits in the shared prefix at its
slot `nP + s`, its type the generator's `ClassGen.minorTy` built at `nP + s`.  That term does
not depend on the depth it is built at (`ClassGen.minorTy_depth`, `ClassGen.ihTy_depth`), so it
IS the one built at the rule prefix `rP` — whose pieces are the rule frame's, the ones
`genIhd` and the stored rule (`classGenRule`) are built from:

* `genIh_close` — an `ih` binder's type at the rule frame `rP + nF` is scoped there and closes
  as `eval_closeTelescope` asks;
* `genMinor_syn` — the prefix entry of the minor premise, spelled out at the rule prefix: the
  declared fields opened at `rP`, one `ih` binder type per recursive field over `genIhd`'s
  `ihParts` at `rP + nF`, the conclusion over the declared result, with its `CloseOk`;
* `genMinor_mem` — **the minor premise's typing on values** (`GenFam.good_of`'s `hminor`, the
  old `GenPreSem.minor`): a minor in its prefix domain, applied to fields fitting the declared
  field telescope and to values of `genIhd`'s `ih` binder types (`piTele q.tele` of the
  callee class's motive at the call), lies in the class's motive at the declared result
  indices and the constructor application.

This replaces the old `genMinorSetup`, `genIhDomAV`, `denote_closeTelescope_read` and the Term
reading of the minor premise.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory ConLeche.Verify
open ConLeche.SetTheory.Tower (TeleS FitsS)
open ConLeche (Expr Name Level ClassGen ClassGenScoped ClassRead ClassCtor ClassField ClassSlot
  classGenRule closeTelescope ScB ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]

/-- A motive variable is the prefix variable at the class's motive position. -/
theorem motVar_eq_genMotPos (g : ClassGen) (t : Nat) :
    g.motVar t = .fvar (genMotPos g t) (.sort .zero) := rfl

/-- **An `ih` binder's type at the rule frame** is scoped there and closes as
`eval_closeTelescope` asks (`ih_scoped`'s twin, with the callee class's motive at the head). -/
theorem genIh_close {g : ClassGen} {x : ClassCtor} {fvs ws : List Expr}
    (hfvs : ∀ k, k < x.nF → ∃ ty, fvs.getD k default = .fvar (g.pre.length + k) ty ∧
      ScB (g.pre.length + k) ty)
    {q : Nat × Nat × Nat} (hq : q.1 < x.nF) (hw : ScB (g.pre.length + x.nF) (ws.getD q.1 default))
    (hmot : genMotPos g q.2.1 < g.pre.length) {bs idx : List Expr}
    (hparts : g.ihParts q.2.1 q.2.2 (ws.getD q.1 default) (g.pre.length + x.nF) = some (bs, idx)) :
    CloseOk closeTelescope (g.pre.length + x.nF) (bs.map g.binder)
      (Expr.mkAppN (g.motVar q.2.1) (idx ++ [Expr.mkAppN (fvs.getD q.1 default) bs])) ∧
    ScB (g.pre.length + x.nF) (closeTelescope (bs.map g.binder) (g.pre.length + x.nF)
      (Expr.mkAppN (g.motVar q.2.1) (idx ++ [Expr.mkAppN (fvs.getD q.1 default) bs]))) := by
  obtain ⟨hxl, hxs, hidx⟩ := ConLeche.ClassGen.ihParts_scoped hw (Nat.le_refl _) hparts
  have hbs : ∀ (k : Nat) (nd : Expr), (bs.map g.binder)[k]? = some nd →
      ScB (g.pre.length + x.nF + k) nd := by
    intro k nd hk
    rw [List.getElem?_map] at hk
    cases hx : bs[k]? with
    | none => rw [hx] at hk; exact nomatch hk
    | some y =>
      rw [hx] at hk
      obtain rfl := (Option.some.inj hk).symm
      obtain ⟨ty, hye, hty⟩ := hxs k y hx
      exact ScB.binder g hye hty
  have hbody : ScB (g.pre.length + x.nF + (bs.map g.binder).length)
      (Expr.mkAppN (g.motVar q.2.1) (idx ++ [Expr.mkAppN (fvs.getD q.1 default) bs])) := by
    rw [List.length_map, hxl, motVar_eq_genMotPos]
    refine ScB.mkAppN (ScB.fvar (by omega) (ScB.sort _ _)) fun a ha => ?_
    rcases List.mem_append.mp ha with ha | ha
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
  exact ⟨closeOk_closeTelescope_of_scoped hbs hbody, ScB.of_closeTelescope hbs hbody⟩

/-- **The generator's slot search finds a minor slot** of the class and the constructor's name. -/
theorem genSlotOf_spec {g : ClassGen} {cls s : Nat} {C : Name}
    (h : genSlotOf g cls C = some s) :
    ∃ ihs0, g.slots[s]? = some (.minor cls C ihs0) := by
  unfold genSlotOf at h
  have hpr := List.find?_some h
  have hsl : s < g.slots.length := by
    have := List.mem_of_find?_eq_some h
    simpa using this
  rw [List.getElem?_eq_getElem hsl]
  have hgd : g.slots.getD s default = g.slots[s] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsl]; rfl
  rw [hgd] at hpr
  revert hpr
  cases g.slots[s] with
  | minor c' C' ihs0 =>
    intro hpr
    simp only [Bool.and_eq_true, beq_iff_eq] at hpr
    obtain ⟨rfl, rfl⟩ := hpr
    exact ⟨ihs0, rfl⟩
  | motive _ => intro hpr; exact nomatch hpr

/-- `genMinorSlot` at a found slot. -/
theorem genMinorSlot_of {g : ClassGen} {rd : ClassRead} {c j cls s : Nat} {x : ClassCtor}
    (hcls : genClsOf rd c = cls) (hxe : genCtorAt g rd c j = x)
    (h : genSlotOf g cls x.cv.name = some s) : genMinorSlot g rd c j = s := by
  rw [genMinorSlot_eq, hcls, hxe, h]; rfl

set_option maxHeartbeats 800000 in
-- the unfolding of `minorTy` at the rule prefix and of every `ih` binder is one long proof
/-- **The minor premise's prefix entry, spelled out at the rule prefix** (`minorTy_depth`): the
minor slot `s` of class `cls`'s constructor `x` (its first constructor of that name, the one
the slot's binder is built for) holds the closed telescope of `x`'s declared fields opened at
`rP` and one `ih` binder type per recursive field — over the `ihParts` the stored rule opens at
`rP + nF` — over the class's motive at the declared result and the constructor applied. -/
theorem genMinor_syn {g : ClassGen} (hg : ClassGenScoped g) {s cls : Nat} {C : Name}
    {ihs0 : List (Nat × Nat)} (hs : g.slots[s]? = some (.minor cls C ihs0)) {x : ClassCtor}
    (hx : x ∈ g.ctors.getD cls []) (hxC : x.cv.name = C)
    (hfind : (g.ctors.getD cls []).find? (·.cv.name == C) = some x)
    {recOf : Nat → Option Name} {rlvls : List Level} {rhs : Expr}
    (hrule : classGenRule g recOf rlvls cls x = some rhs)
    {fvs : List Expr} {res : Expr}
    (hop : ConLeche.openPisAtFvars x.nF x.tyD g.pre.length = some (fvs, res)) :
    ∃ (T : Expr) (ws ihs : List Expr),
      g.pre[g.nP + s]? = some T ∧ ScB (g.nP + s) T ∧
      ConLeche.targetPiDomsWith fvs x.tyN = some ws ∧
      ihs.length = x.recs.length ∧
      (∀ (l : Nat) (q : Nat × Nat × Nat), x.recs[l]? = some q →
        ∃ bs idx, g.ihParts q.2.1 q.2.2 (ws.getD q.1 default) (g.pre.length + x.nF)
            = some (bs, idx) ∧
          genMotPos g q.2.1 < g.pre.length ∧
          ihs[l]? = some (closeTelescope (bs.map g.binder) (g.pre.length + x.nF)
            (Expr.mkAppN (g.motVar q.2.1) (idx ++ [Expr.mkAppN (fvs.getD q.1 default) bs])))) ∧
      (∀ b ∈ ihs, Expr.fvarsBelow (g.pre.length + x.nF) b) ∧
      genMotPos g cls < g.pre.length ∧
      T = closeTelescope (fvs.map g.binder ++ ihs) g.pre.length
        (Expr.mkAppN (g.motVar cls) (res.getAppArgs.drop (g.cls.getD cls default).nPc ++
          [Expr.mkAppN (.const x.cv.name (g.cls.getD cls default).lvls)
            ((g.cls.getD cls default).ds ++ fvs)])) ∧
      CloseOk closeTelescope g.pre.length (fvs.map g.binder ++ ihs)
        (Expr.mkAppN (g.motVar cls) (res.getAppArgs.drop (g.cls.getD cls default).nPc ++
          [Expr.mkAppN (.const x.cv.name (g.cls.getD cls default).lvls)
            ((g.cls.getD cls default).ds ++ fvs)])) := by
  obtain ⟨x', T, hfx, hmin, hpreT⟩ := ConLeche.ClassGen.prefixBinders_minor hg hs
  obtain rfl : x = x' := Option.some.inj (hfind.symm.trans hfx)
  have hTs : ScB (g.nP + s) T := ConLeche.ClassGen.minorTy_scoped hg hs hx hxC hmin
  obtain ⟨⟨sc, hsc, hmc⟩, hmt⟩ := hg.order s cls C ihs0 hs
  have hpl : g.pre.length = g.nP + g.slots.length :=
    (ConLeche.ClassGen.prefixBinders_scoped hg hg.pre).1
  have hsl : s < g.slots.length := (List.getElem?_eq_some_iff.mp hs).1
  have htyD : ScB g.nP x.tyD := hg.tyD cls x hx
  have htyN : ScB g.nP x.tyN := hg.tyN cls x hx
  -- the minor premise's type at the rule prefix
  have hmin' : g.minorTy cls x g.pre.length = some T := by
    have hd := ConLeche.ClassGen.minorTy_depth (d₀ := g.nP + s)
      (ConLeche.Expr.fvarsBelow_mono (by omega) htyD.1.fvarsBelow)
      (ConLeche.Expr.fvarsBelow_mono (by omega) htyN.1.fvarsBelow)
      (fun e he => ConLeche.Expr.fvarsBelow_mono (by omega) (hg.ds cls e he).1.fvarsBelow)
      (fun t ht => by
        rcases ht with rfl | ⟨i, tele, hmem⟩
        · rw [hmc]; simp only [Option.getD_some]; omega
        · obtain ⟨-, hk⟩ := ConLeche.ClassGen.recs_mem hmem
          obtain ⟨st, hst, hmt'⟩ := hmt x hx hxC t tele (ClassField.mem_of_getD hk)
          rw [hmt']; simp only [Option.getD_some]; omega)
      hTs.1.fvarsBelow hmin (g.pre.length - (g.nP + s))
    rwa [show g.nP + s + (g.pre.length - (g.nP + s)) = g.pre.length by omega] at hd
  obtain ⟨fvs', res', ws, ihs, hop', hws, hihl, hih, hTE⟩ :=
    ConLeche.ClassGen.minorTy_unfold hmin'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hop.symm.trans hop'))
  -- the stored rule's `ih` parts
  obtain ⟨sR, fvsG, resG, wsG, ihsG, -, -, hopG, hwsG, -, -, hihsG⟩ := classGenRule_spec hrule
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (hop.symm.trans hopG))
  obtain rfl : ws = wsG := Option.some.inj (hws.symm.trans hwsG)
  have htyD' : ScB g.pre.length x.tyD := htyD.mono (by omega)
  obtain ⟨hfl, hfvs0, hres⟩ := ScB.openPis hop htyD'
  have hfvs : ∀ k, k < x.nF → ∃ ty, fvs.getD k default = .fvar (g.pre.length + k) ty ∧
      ScB (g.pre.length + k) ty := by
    intro k hk
    obtain ⟨ty, hye, hty⟩ := hfvs0 k _ (List.getElem?_eq_getElem (by omega))
    exact ⟨ty, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
      Option.getD_some, hye], hty⟩
  have hwsB : ∀ i, i < x.nF → ScB (g.pre.length + x.nF) (ws.getD i default) := by
    intro i hi
    refine ScB.targetPiDomsWith_getD hws (htyN.mono (by omega)) (fun a ha => ?_) (by omega)
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
    obtain ⟨ty, hye, hty⟩ := hfvs0 k _ (List.getElem?_eq_getElem hk)
    rw [hye]
    exact ScB.fvar (by omega) hty
  have hmotR : ∀ q ∈ x.recs, genMotPos g q.2.1 < g.pre.length := by
    intro q hq
    obtain ⟨i, t, tele⟩ := q
    obtain ⟨-, hk⟩ := ConLeche.ClassGen.recs_mem hq
    obtain ⟨st, hst, hmt'⟩ := hmt x hx hxC t tele (ClassField.mem_of_getD hk)
    simp only [genMotPos, hmt', Option.getD_some]; omega
  -- each `ih` binder type is the one built at the rule frame
  have hihE : ∀ (l : Nat) (q : Nat × Nat × Nat), x.recs[l]? = some q →
      ∃ bs idx, g.ihParts q.2.1 q.2.2 (ws.getD q.1 default) (g.pre.length + x.nF)
          = some (bs, idx) ∧
        genMotPos g q.2.1 < g.pre.length ∧
        ihs[l]? = some (closeTelescope (bs.map g.binder) (g.pre.length + x.nF)
          (Expr.mkAppN (g.motVar q.2.1) (idx ++ [Expr.mkAppN (fvs.getD q.1 default) bs]))) ∧
        ScB (g.pre.length + x.nF) (closeTelescope (bs.map g.binder) (g.pre.length + x.nF)
          (Expr.mkAppN (g.motVar q.2.1) (idx ++ [Expr.mkAppN (fvs.getD q.1 default) bs]))) := by
    intro l q hq
    obtain ⟨i, t, tele⟩ := q
    obtain ⟨bs, idx, r, ih, -, hparts, -, -⟩ := hihsG l (i, t, tele) hq
    have hq1 := (ConLeche.ClassGen.recs_mem (List.mem_of_getElem? hq)).1
    have hm := hmotR _ (List.mem_of_getElem? hq)
    obtain ⟨-, hS⟩ := genIh_close hfvs hq1 (hwsB i hq1) hm hparts
    obtain ⟨ty, hty, hihl'⟩ := hih l i t tele hq
    have h0 : g.ihTy t tele (ws.getD i default) (fvs.getD i default) (g.pre.length + x.nF)
        = some (closeTelescope (bs.map g.binder) (g.pre.length + x.nF)
          (Expr.mkAppN (g.motVar t) (idx ++ [Expr.mkAppN (fvs.getD i default) bs]))) := by
      unfold ClassGen.ihTy; rw [hparts]; rfl
    obtain ⟨tyf, hf, htyf⟩ := hfvs i hq1
    have hm2 : g.nP + (ClassRead.motiveSlot ⟨g.slots, []⟩ t).getD 0 < g.pre.length + x.nF := by
      have := hm; simp only [genMotPos] at this; omega
    have hfb : Expr.fvarsBelow (g.pre.length + x.nF) (fvs.getD i default) := by
      rw [hf]; exact (ScB.fvar (by omega) htyf).1.fvarsBelow
    have hd := ConLeche.ClassGen.ihTy_depth (hwsB i hq1).1.fvarsBelow hfb hm2
      hS.1.fvarsBelow h0 l
    rw [hd] at hty
    obtain rfl := Option.some.inj hty
    exact ⟨bs, idx, hparts, hm, hihl', hS⟩
  have hihS : ∀ (l : Nat) (b : Expr), ihs[l]? = some b → ScB (g.pre.length + x.nF) b := by
    intro l b hb
    have hl : l < ihs.length := (List.getElem?_eq_some_iff.mp hb).1
    obtain ⟨q, hq⟩ : ∃ q, x.recs[l]? = some q :=
      ⟨_, List.getElem?_eq_getElem (by rw [← hihl]; exact hl)⟩
    obtain ⟨bs, idx, -, -, hb', hS⟩ := hihE l q hq
    rw [hb] at hb'
    rw [Option.some.inj hb']; exact hS
  have hmc' : genMotPos g cls < g.pre.length := by
    simp only [genMotPos, hmc, Option.getD_some]; omega
  -- the closing
  have hbs : ∀ (k : Nat) (nd : Expr), (fvs.map g.binder ++ ihs)[k]? = some nd →
      ScB (g.pre.length + k) nd := by
    intro k nd hk
    rcases Nat.lt_or_ge k x.nF with h1 | h1
    · rw [List.getElem?_append_left (by simp [hfl]; exact h1)] at hk
      exact ScB.openPis_binders (fun _ => rfl) hop htyD' k nd hk
    · rw [List.getElem?_append_right (by simp [hfl]; exact h1)] at hk
      simp only [List.length_map, hfl] at hk
      exact (hihS _ nd hk).mono (by omega)
  have hbody : ScB (g.pre.length + (fvs.map g.binder ++ ihs).length)
      (Expr.mkAppN (g.motVar cls) (res.getAppArgs.drop (g.cls.getD cls default).nPc ++
        [Expr.mkAppN (.const x.cv.name (g.cls.getD cls default).lvls)
          ((g.cls.getD cls default).ds ++ fvs)])) := by
    rw [motVar_eq_genMotPos]
    refine ScB.mkAppN (ScB.fvar (by simp; omega) (ScB.sort _ _)) fun a ha => ?_
    rcases List.mem_append.mp ha with ha | ha
    · exact (ScB.getAppArgs hres a (List.mem_of_mem_drop ha)).mono (by simp [hfl])
    · simp only [List.mem_singleton] at ha
      subst ha
      refine ScB.mkAppN (ScB.const _ _ _) fun b hb => ?_
      rcases List.mem_append.mp hb with hb | hb
      · exact (hg.ds cls b hb).mono (by simp; omega)
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
        obtain ⟨ty, hye, hty⟩ := hfvs0 k _ (List.getElem?_eq_getElem hk)
        rw [hye]
        exact ScB.fvar (by simp; omega) hty
  refine ⟨T, ws, ihs, hpreT, hTs, hws, hihl, fun l q hq => ?_,
    fun b hb => ?_, hmc', hTE, closeOk_closeTelescope_of_scoped hbs hbody⟩
  · obtain ⟨bs, idx, h1, h2, h3, -⟩ := hihE l q hq
    exact ⟨bs, idx, h1, h2, h3⟩
  · obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hb
    exact (hihS l _ (List.getElem?_eq_getElem hl)).1.fvarsBelow

private theorem genIh_mk_heq {V : Type w} [SetTheory V] {t1 t2 n1 n2 : Nat}
    {tele1 : TeleS V n1} {tele2 : TeleS V n2}
    {is1 is2 : List V → List V} {x1 x2 : List V → V}
    {ht1 : ConLeche.SetTheory.Tower.HasTele tele1}
    {ht2 : ConLeche.SetTheory.Tower.HasTele tele2}
    {hl1 : ∀ bs, (is1 bs).length = (is1 []).length}
    {hl2 : ∀ bs, (is2 bs).length = (is2 []).length}
    {hi1 : DefList n1 (is1 []).length fun v => is1 (List.ofFn v)}
    {hi2 : DefList n2 (is2 []).length fun v => is2 (List.ofFn v)}
    {hx1 : ConLeche.SetTheory.Tower.HasListFun n1 x1}
    {hx2 : ConLeche.SetTheory.Tower.HasListFun n2 x2}
    (ht : t1 = t2) (hn : n1 = n2) (htele : HEq tele1 tele2) (his : is1 = is2) (hx : x1 = x2) :
    GenIh.mk t1 n1 tele1 is1 x1 ht1 hl1 hi1 hx1 =
      GenIh.mk t2 n2 tele2 is2 x2 ht2 hl2 hi2 hx2 := by
  subst ht; subst hn
  obtain rfl := eq_of_heq htele
  subst his; subst hx; rfl

/-- **`genIhd` at one recursive field**, its pieces named. -/
theorem genIhdS_getElem {M : Name → List Nat → V} {φ : Name → Nat} {g : ClassGen}
    {rd : ClassRead} {xs : List V} {c j : Nat} {fs : List V} {l : Nat} {q : Nat × Nat × Nat}
    {x : ClassCtor} (hxe : genCtorAt g rd c j = x)
    {fvs ws bs idx : List Expr} {res : Expr}
    (hq : x.recs[l]? = some q)
    (hop : ConLeche.openPisAtFvars x.nF x.tyD g.pre.length = some (fvs, res))
    (hws : ConLeche.targetPiDomsWith fvs x.tyN = some ws)
    (hparts : g.ihParts q.2.1 q.2.2 (ws.getD q.1 default) (g.pre.length + x.nF) = some (bs, idx)) :
    (genIhd M φ g rd xs c j fs)[l]? = some
      { t := genRecIdx rd q.2.1, n := (bs.map g.binder).length
        tele := openTele M φ ρ₀ (setFs σ₀ 0 (xs ++ fs)) (g.pre.length + x.nF) (bs.map g.binder)
        is := fun as => idx.map (eval M φ (setFs (setFs σ₀ 0 (xs ++ fs))
          (g.pre.length + x.nF) as) ρ₀)
        x := fun as => eval M φ (setFs (setFs σ₀ 0 (xs ++ fs)) (g.pre.length + x.nF) as) ρ₀
          (Expr.mkAppN (fvs.getD q.1 default) bs)
        tele_def := ConLeche.Sem.DefTeleS.openTele_apply M φ (bs.map g.binder)
          (g.pre.length + x.nF) DefFrame.ρ₀_const (DefFrame.const (setFs σ₀ 0 (xs ++ fs)))
        is_len := fun _ => by simp
        is_def :=
          have hm := DefList.map idx fun e _ =>
            DefFun.eval_frame M φ e
              (defFrame_setFs_list (g.pre.length + x.nF) (DefFrame.const (setFs σ₀ 0 (xs ++ fs)))
                (DefList.ofFn (V := V) (n := (bs.map g.binder).length) fun i => DefFun.proj i))
              DefFrame.ρ₀_const
          (by simp : idx.length = (idx.map (eval M φ (setFs (setFs σ₀ 0 (xs ++ fs))
            (g.pre.length + x.nF) []) ρ₀)).length) ▸ hm
        x_def := ConLeche.Sem.DefListFun.eval_setFs M φ
          (Expr.mkAppN (fvs.getD q.1 default) bs) (bs.map g.binder) (g.pre.length + x.nF)
          (DefFrame.const (setFs σ₀ 0 (xs ++ fs))) DefFrame.ρ₀_const } := by
  subst hxe
  unfold genIhd
  rw [List.getElem?_map, hq, Option.map_some, Option.some.injEq]
  dsimp only
  have hfvq : (((ConLeche.openPisAtFvars (genCtorAt g rd c j).nF (genCtorAt g rd c j).tyD
        g.pre.length).map (·.1)).getD []).getD q.1 default = fvs.getD q.1 default := by
    rw [hop, Option.map_some, Option.getD_some]
  have hbi : (g.ihParts q.2.1 q.2.2
      (((ConLeche.targetPiDomsWith (((ConLeche.openPisAtFvars (genCtorAt g rd c j).nF
        (genCtorAt g rd c j).tyD g.pre.length).map (·.1)).getD [])
        (genCtorAt g rd c j).tyN).getD []).getD q.1 default)
      (g.pre.length + (genCtorAt g rd c j).nF)).getD ([], []) = (bs, idx) := by
    rw [hop, Option.map_some, Option.getD_some, hws, Option.getD_some, hparts, Option.getD_some]
  refine genIh_mk_heq rfl (by rw [congrArg Prod.fst hbi]) ?_ ?_ ?_
  · rw [congrArg Prod.fst hbi]
  · funext as; rw [congrArg Prod.snd hbi]
  · funext as; rw [congrArg Prod.fst hbi, hfvq]

set_option maxHeartbeats 800000 in
-- one reading of the minor premise's whole telescope
/-- **The minor premise's typing, on values** (`GenFam.good_of`'s `hminor`): at a prefix spine
`xs`, a minor `xs[nP + s]` in its prefix domain, applied to fields `fs` fitting the declared
field telescope and to values `hs` of the `ih` binders' types — `piTele q.tele` of the callee
class's motive at the call, for `q` the `genIhd` data — lies in the class's motive at the
declared result indices and the constructor applied to the class's parameters and the fields.
`hrt`: each recursive field's callee recursor is at the field's class. -/
theorem genMinor_mem {M : Name → List Nat → V} {φ : Name → Nat} {g : ClassGen}
    (hg : ClassGenScoped g) {rd : ClassRead} {c j s cls : Nat} {C : Name}
    (hslot : genSlotOf g cls C = some s) {x : ClassCtor}
    (hxe : genCtorAt g rd c j = x)
    (hx : x ∈ g.ctors.getD cls []) (hxC : x.cv.name = C)
    (hfind : (g.ctors.getD cls []).find? (·.cv.name == C) = some x)
    {recOf : Nat → Option Name} {rlvls : List Level} {rhs : Expr}
    (hrule : classGenRule g recOf rlvls cls x = some rhs)
    (hrt : ∀ q ∈ x.recs, genClsOf rd (genRecIdx rd q.2.1) = q.2.1)
    {fvs : List Expr} {res : Expr}
    (hop : ConLeche.openPisAtFvars x.nF x.tyD g.pre.length = some (fvs, res))
    {xs fs hv : List V} (hxl : xs.length = g.pre.length)
    (hm : xs.getD (g.nP + s) empty ∈ˢ
      eval M φ (setFs σ₀ 0 xs) ρ₀ (g.pre.getD (g.nP + s) default))
    (hfs : FitsS (evalTele M φ (setFs σ₀ 0 xs) x.nF ρ₀ x.tyD) fs)
    (hhl : hv.length = (genIhd M φ g rd xs c j fs).length)
    (hhs : ∀ (l : Nat) (q : GenIh V) (h : V), (genIhd M φ g rd xs c j fs)[l]? = some q →
      hv[l]? = some h →
      h ∈ˢ piTele q.tele (fun bs =>
        appList (xs.getD (genMotPos g (genClsOf rd q.t)) empty) (q.is bs ++ [q.x bs]))
        q.tele_def (ConLeche.SetTheory.Tower.DefListFun.of_defList fun _ _ _ _ hL => by fo_def)) :
    appList (xs.getD (g.nP + s) empty) (fs ++ hv) ∈ˢ
      appList (xs.getD (genMotPos g cls) empty)
        ((res.getAppArgs.drop (g.cls.getD cls default).nPc).map
            (eval M φ (setFs σ₀ 0 (xs ++ fs)) ρ₀) ++
          [appList (M x.cv.name ((g.cls.getD cls default).lvls.map (Level.eval φ)))
            ((g.cls.getD cls default).ds.map (eval M φ (setFs σ₀ 0 xs) ρ₀) ++ fs)]) := by
  obtain ⟨ihs0, hs⟩ := genSlotOf_spec hslot
  obtain ⟨T, ws, ihs, hpreT, hTs, hws, hihl, hihE, hihB, hmc, hTE, hok⟩ :=
    genMinor_syn hg hs hx hxC hfind hrule hop
  have htyD' : ScB g.pre.length x.tyD := (hg.tyD cls x hx).mono (by
    have := (ConLeche.ClassGen.prefixBinders_scoped hg hg.pre).1; omega)
  obtain ⟨hfl, hfvs0, hres⟩ := ScB.openPis hop htyD'
  have hT' : g.pre.getD (g.nP + s) default = T := by
    rw [List.getD_eq_getElem?_getD, hpreT]; rfl
  rw [hT', hTE,
    eval_closeTelescope ρ₀ _ (setFs σ₀ 0 xs) _ _ hok] at hm
  -- the fields' fit
  obtain ⟨-, hheq, -⟩ := openTele_openPisAtFvars (M := M) (φ := φ) ρ₀ x.nF (setFs σ₀ 0 xs) hop
    htyD'.1.fvarsBelow
  have hfs' : FitsS (openTele M φ ρ₀ (setFs σ₀ 0 xs) g.pre.length (fvs.map g.binder)) fs :=
    (FitsS_of_heq (by simp [hfl]) hheq fs).mpr hfs
  have hfl' : fs.length = x.nF := by simpa [hfl] using hfs'.length_eq
  -- the `ih` values' fit
  have hτ : setFs (setFs σ₀ 0 xs) g.pre.length fs = setFs σ₀ 0 (xs ++ fs) := by
    rw [setFs_append, Nat.zero_add, hxl]
  have hgl : (genIhd M φ g rd xs c j fs).length = ihs.length := by
    simp [genIhd, hxe, hihl]
  have hhv : FitsS (openTele M φ ρ₀ (setFs (setFs σ₀ 0 xs) g.pre.length fs)
      (g.pre.length + (fvs.map g.binder).length) ihs) hv := by
    rw [List.length_map, hfl]
    refine (FitsS_openTele_indep ρ₀ ihs (Nat.le_refl _) hihB).mpr
      ⟨by rw [hhl, hgl], fun l h b hh hb => ?_⟩
    have hl : l < ihs.length := (List.getElem?_eq_some_iff.mp hb).1
    obtain ⟨q, hq⟩ : ∃ q, x.recs[l]? = some q :=
      ⟨_, List.getElem?_eq_getElem (by rw [← hihl]; exact hl)⟩
    obtain ⟨bs, idx, hparts, hmq, hb'⟩ := hihE l q hq
    rw [hb] at hb'
    obtain rfl := Option.some.inj hb'
    have hq1 := (ConLeche.ClassGen.recs_mem (List.mem_of_getElem? hq)).1
    obtain ⟨ty, hf, hty⟩ : ∃ ty, fvs.getD q.1 default = .fvar (g.pre.length + q.1) ty ∧
        ScB (g.pre.length + q.1) ty := by
      obtain ⟨ty, hye, hty⟩ := hfvs0 q.1 _ (List.getElem?_eq_getElem (by have := hfl; omega))
      exact ⟨ty, by rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by have := hfl; omega),
        Option.getD_some, hye], hty⟩
    have hwq : ScB (g.pre.length + x.nF) (ws.getD q.1 default) :=
      ScB.targetPiDomsWith_getD hws ((hg.tyN cls x hx).mono (by
          have := (ConLeche.ClassGen.prefixBinders_scoped hg hg.pre).1; omega)) (fun a ha => by
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
        obtain ⟨ty, hye, hty⟩ := hfvs0 k _ (List.getElem?_eq_getElem hk)
        rw [hye]; exact ScB.fvar (by have := hfl; omega) hty) (by have := hfl; omega)
    have hfvsk : ∀ k, k < x.nF → ∃ ty, fvs.getD k default = .fvar (g.pre.length + k) ty ∧
        ScB (g.pre.length + k) ty := by
      intro k hk
      obtain ⟨ty, hye, hty⟩ := hfvs0 k _ (List.getElem?_eq_getElem (by omega))
      exact ⟨ty, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
        Option.getD_some, hye], hty⟩
    obtain ⟨hokq, -⟩ := genIh_close hfvsk hq1 hwq hmq hparts
    have hq' := genIhdS_getElem (M := M) (φ := φ) (xs := xs) (fs := fs) hxe hq hop hws hparts
    have hmem := hhs l _ h hq' hh
    rw [hτ, eval_closeTelescope ρ₀ _ _ _ _ hokq]
    have hat := setFs_at (xs ++ fs) (σ := σ₀) (i := 0) (k := genMotPos g q.2.1)
      (by simp; omega)
    rw [Nat.zero_add] at hat
    have hget : (xs ++ fs).getD (genMotPos g q.2.1) empty = xs.getD (genMotPos g q.2.1) empty := by
      simp only [List.getD_eq_getElem?_getD,
        List.getElem?_append_left (show genMotPos g q.2.1 < xs.length by omega)]
    have key : ∀ as : List V, eval M φ (setFs (setFs σ₀ 0 (xs ++ fs)) (g.pre.length + x.nF) as)
        ρ₀ (Expr.mkAppN (g.motVar q.2.1) (idx ++ [Expr.mkAppN (fvs.getD q.1 default) bs])) =
        appList (xs.getD (genMotPos g q.2.1) empty)
          (idx.map (eval M φ (setFs (setFs σ₀ 0 (xs ++ fs)) (g.pre.length + x.nF) as) ρ₀) ++
            [eval M φ (setFs (setFs σ₀ 0 (xs ++ fs)) (g.pre.length + x.nF) as) ρ₀
              (Expr.mkAppN (fvs.getD q.1 default) bs)]) := by
      intro as
      rw [eval_mkAppN_appList, motVar_eq_genMotPos, eval_fvar,
        setFs_lt as (by omega), hat, hget, List.map_append, List.map_singleton]
    refine (congrArg (h ∈ˢ ·) (piTele_congr _ fun as _ => ?_)).mp hmem
    dsimp only
    rw [hrt q (List.mem_of_getElem? hq), key as]
  have hfit : FitsS (openTele M φ ρ₀ (setFs σ₀ 0 xs) g.pre.length (fvs.map g.binder ++ ihs))
      (fs ++ hv) :=
    (FitsS_openTele_append ρ₀ _ ihs (setFs σ₀ 0 xs) g.pre.length (by simp [hfl, hfl'])).mpr
      ⟨hfs', hhv⟩
  have hmem := appList_mem _ hm hfit
  -- the conclusion's value
  have hσ' : setFs (setFs σ₀ 0 xs) g.pre.length (fs ++ hv) = setFs σ₀ 0 (xs ++ fs ++ hv) := by
    rw [List.append_assoc, setFs_append xs (fs ++ hv), Nat.zero_add, hxl]
  have hat := setFs_at (xs ++ fs ++ hv) (σ := σ₀) (i := 0) (k := genMotPos g cls)
    (by simp; omega)
  rw [Nat.zero_add] at hat
  have hds : (g.cls.getD cls default).ds.map (eval M φ (setFs σ₀ 0 (xs ++ fs ++ hv)) ρ₀) =
      (g.cls.getD cls default).ds.map (eval M φ (setFs σ₀ 0 xs) ρ₀) := by
    refine List.map_congr_left fun a ha => eval_congr_σ (d := g.nP)
      (fun l hl => ?_) ρ₀ (hg.ds cls a ha).1.fvarsBelow
    have := (ConLeche.ClassGen.prefixBinders_scoped hg hg.pre).1
    rw [List.append_assoc, setFs_append xs (fs ++ hv), setFs_lt (fs ++ hv) (by omega)]
  have hres' : (res.getAppArgs.drop (g.cls.getD cls default).nPc).map
        (eval M φ (setFs σ₀ 0 (xs ++ fs ++ hv)) ρ₀) =
      (res.getAppArgs.drop (g.cls.getD cls default).nPc).map
        (eval M φ (setFs σ₀ 0 (xs ++ fs)) ρ₀) := by
    refine List.map_congr_left fun a ha => eval_congr_σ (d := g.pre.length + x.nF)
      (fun l hl => ?_) ρ₀ ?_
    · rw [setFs_append (xs ++ fs) hv, setFs_lt hv (by simp; omega)]
    · exact (ScB.getAppArgs hres a (List.mem_of_mem_drop ha)).1.fvarsBelow
  have hfv : fvs.map (eval M φ (setFs σ₀ 0 (xs ++ fs ++ hv)) ρ₀) = fs := by
    rw [eval_fvars_setFs σ₀ ρ₀ (i := g.pre.length) (fun k y hy => by
      obtain ⟨ty, hye, -⟩ := hfvs0 k y hy; exact ⟨ty, hye⟩) (by simp; omega)]
    rw [List.append_assoc, List.drop_left' hxl, hfl, ← hfl', List.take_left' rfl]
  have hget : (xs ++ fs ++ hv).getD (genMotPos g cls) empty = xs.getD (genMotPos g cls) empty := by
    simp only [List.getD_eq_getElem?_getD, List.append_assoc,
      List.getElem?_append_left (show genMotPos g cls < xs.length by omega)]
  rw [hσ', eval_mkAppN_appList, motVar_eq_genMotPos, eval_fvar, hat, hget,
    List.map_append, List.map_singleton, eval_mkAppN_appList, eval_const,
    List.map_append, hds, hres', hfv] at hmem
  exact hmem

end ConLeche.Model
