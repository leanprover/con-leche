module

public import ConLeche.Model.Inductives.GenClsMinor
import ConLeche.Model.Inductives.GenRecTyping

public section

/-!
# The stored generated rule is graded (task NOTERM, wave B, L5 Gen bulk F6)

The grading half of a new rule's row (`GenRows.rules`, `GenRecFinal.lean`): the stored rule
`classGenRule` — `λ (prefix) (fields), minor fields ih⃗` with `ih_l = λ a⃗, rec_t p⃗ e⃗ (f a⃗)` —
is `WellDenoted` (`WD_closeLams` + `WD_mkAppN_iff`):

* the prefix domains are graded along their fits (`hpre`, the stored recursor type's prefix:
  `wdOpen_of_WDTy_closeTelescope` + `wdOpen_append` on its grading);
* the declared fields are the minor premise's first binders (`genMinor_syn`), graded where the
  minor premise is (its prefix domain, `wdOpen_dom_at`);
* every `ih` λ is graded over the `ih` binder type's telescope, its body the callee leaf `N t`
  applied along the call, `SpineOk` by `hcall`;
* the body's head (the minor variable) applied to the fields and the `ih` λs has `SpineOk`
  (`spineOk_of_mem`: the minor lies in its domain, whose telescope the fields and the `ih`
  values fit — each `ih` λ lies in its binder type by `hcall`).

Premises left to the callers (see `WD_classGenRule`): `hihTy`, the `ih` binder types graded at
every frame fit (the minor premise's `ih` domains need not be reached by its own grading: a
`WDOpen` reaches a domain only past members of the earlier ones; the old route had it from the
stored type's inference, `GenClsFrame`), and `hcall`, the call's spine and its value in the
callee's motive (the family's `leaf_mem` at the `hcall` fit row).

This replaces the old `genRhs`/`genArgs_graded` (`mkLamsAV_wellDenoted`, `mkLamsAV_mem`).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory ConLeche.Verify
open ConLeche.SetTheory.Tower (TeleS FitsS)
open ConLeche (Expr Name Level ClassGen ClassGenScoped ClassRead ClassCtor ClassField ClassSlot
  classGenRule closeTelescope closeLams ScB ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]

omit [SetTheory V] in
/-- Below the length of a prefix, setting the prefix or the whole list agrees (any base). -/
theorem setFs_take_agree_at {σ : Nat → V} {i : Nat} {xs : List V} {k l : Nat} (hl : l < i + k) :
    setFs σ i (xs.take k) l = setFs σ i xs l := by
  have h : setFs σ i xs l = setFs σ i (xs.take k ++ xs.drop k) l := by
    rw [List.take_append_drop]
  rw [h, setFs_append]
  by_cases hk : k ≤ xs.length
  · rw [setFs_lt (xs.drop k) (by simp; omega)]
  · rw [List.drop_eq_nil_of_le (by omega), setFs_nil]

/-- A fit of an opened telescope fits its first `k` pieces on the first `k` values. -/
theorem FitsS_openTele_take {M : Name → List Nat → V} {φ : Name → Nat} (ρ : BVarIdx → V)
    {bs : List Expr} {σ : Nat → V} {i : Nat} {as : List V}
    (h : FitsS (openTele M φ ρ σ i bs) as) (k : Nat) :
    FitsS (openTele M φ ρ σ i (bs.take k)) (as.take k) := by
  have hl : as.length = bs.length := by simpa using h.length_eq
  rw [← List.take_append_drop k bs, ← List.take_append_drop k as] at h
  exact ((FitsS_openTele_append ρ _ _ σ i (by simp [hl])).mp h).1

theorem wdOpen_fvar {M : Name → List Nat → V} {φ : Name → Nat} {ρ : BVarIdx → V}
    {P : (Nat → V) → Prop} {σ τ : Nat → V} {i : Nat} {bs : List Expr} {xs : List V}
    (h : WDOpen M φ ρ P σ i bs) (hf : FitsS (openTele M φ ρ σ i bs) xs)
    (hs : ∀ k b, bs[k]? = some b → ScB (i + k) b)
    (hag : ∀ l, l < i + bs.length → τ l = setFs σ i xs l) {k : Nat} (hk : k < bs.length) :
    τ (i + k) ∈ˢ eval M φ τ ρ (bs.getD k default) ∧
      WellDenotedTy M φ τ ρ (bs.getD k default) := by
  have hlen : xs.length = bs.length := hf.length_eq
  have hb : bs[k]? = some (bs.getD k default) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
  have hsc := (hs k _ hb).1.fvarsBelow
  have ha : ∀ l, l < i + k → setFs σ i xs l = τ l := fun l hl => (hag l (by omega)).symm
  have hp : ∀ l, l < i + k → setFs σ i (xs.take k) l = τ l :=
    fun l hl => (setFs_take_agree_at hl).trans (ha l hl)
  have hw := wdOpen_dom_at h hk (FitsS_openTele_take ρ hf k)
  refine ⟨?_, (WD_congr_σ hp ρ hsc).mp hw.1, ?_⟩
  · rw [hag _ (by omega), setFs_at xs (by omega), ← eval_congr_σ ha ρ hsc]
    exact FitsS_openTele_mem ρ bs (fun j b hj => (hs j b hj).1.fvarsBelow) hf k _ _
      (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl) hb
  · rw [← eval_congr_σ hp ρ hsc]
    exact hw.2

theorem wdOpen_prefix {M : Name → List Nat → V} {φ : Name → Nat}
    {P : (Nat → V) → Prop} {bs : List Expr} {xs : List V}
    (h : WDOpen M φ ρ₀ P σ₀ 0 bs) (hf : FitsS (openTele M φ ρ₀ σ₀ 0 bs) xs)
    (hs : ∀ k b, bs[k]? = some b → ScB k b) {k : Nat} (hk : k < bs.length) :
    setFs σ₀ 0 xs k ∈ˢ eval M φ (setFs σ₀ 0 xs) ρ₀ (bs.getD k default) ∧
      WellDenotedTy M φ (setFs σ₀ 0 xs) ρ₀ (bs.getD k default) := by
  simpa using wdOpen_fvar h hf (by simpa using hs) (τ := setFs σ₀ 0 xs) (fun _ _ => rfl) hk

set_option maxHeartbeats 1600000 in
-- one proof through the rule's whole λ-telescope, the minor premise and every `ih`
/-- **The stored generated rule is graded** (the rule's grading row, before the level
instantiation: apply `WD_instLevels`).  At recursor `c`'s class `cls` and `j`-th constructor
`x` (the slot's first constructor of its name), with `N t` the callee value at family position
`t` (`hN`), the prefix domains graded along their fits (`hpre`), the `ih` binder types graded at
every frame fit (`hihTy`) and every call's spine ok and landing in the callee class's motive
(`hcall`). -/
theorem WD_classGenRule {M : Name → List Nat → V} {φ : Name → Nat} {g : ClassGen}
    (hg : ClassGenScoped g) {rd : ClassRead} {c j s cls : Nat} {C : Name}
    (hslot : genSlotOf g cls C = some s) {x : ClassCtor}
    (hxe : genCtorAt g rd c j = x)
    (hx : x ∈ g.ctors.getD cls []) (hxC : x.cv.name = C)
    (hfind : (g.ctors.getD cls []).find? (·.cv.name == C) = some x)
    {recOf : Nat → Option Name} {rlvls : List Level} {rhs : Expr}
    (hrule : classGenRule g recOf rlvls cls x = some rhs)
    (hrt : ∀ q ∈ x.recs, genClsOf rd (genRecIdx rd q.2.1) = q.2.1)
    (N : Nat → V)
    (hN : ∀ t r, recOf t = some r → M r (rlvls.map (Level.eval φ)) = N (genRecIdx rd t))
    {P : (Nat → V) → Prop} (hpre : WDOpen M φ ρ₀ P σ₀ 0 g.pre)
    (hihTy : ∀ xs fs, FitsS (openTele M φ ρ₀ σ₀ 0 g.pre) xs →
      FitsS (evalTele M φ (setFs σ₀ 0 xs) x.nF ρ₀ x.tyD) fs →
      ∀ (l : Nat) (q : Nat × Nat × Nat) (fvs ws bs idx : List Expr) (res : Expr),
        x.recs[l]? = some q →
        ConLeche.openPisAtFvars x.nF x.tyD g.pre.length = some (fvs, res) →
        ConLeche.targetPiDomsWith fvs x.tyN = some ws →
        g.ihParts q.2.1 q.2.2 (ws.getD q.1 default) (g.pre.length + x.nF) = some (bs, idx) →
        WellDenotedTy M φ (setFs σ₀ 0 (xs ++ fs)) ρ₀
          (closeTelescope (bs.map g.binder) (g.pre.length + x.nF)
            (Expr.mkAppN (g.motVar q.2.1) (idx ++ [Expr.mkAppN (fvs.getD q.1 default) bs]))))
    (hcall : ∀ xs fs, FitsS (openTele M φ ρ₀ σ₀ 0 g.pre) xs →
      FitsS (evalTele M φ (setFs σ₀ 0 xs) x.nF ρ₀ x.tyD) fs →
      ∀ q ∈ genIhd M φ g rd xs c j fs, ∀ bs, FitsS q.tele bs →
        SpineOk (N q.t) (xs ++ q.is bs ++ [q.x bs]) ∧
        appList (N q.t) (xs ++ q.is bs ++ [q.x bs]) ∈ˢ
          appList (xs.getD (genMotPos g (genClsOf rd q.t)) empty) (q.is bs ++ [q.x bs])) :
    WellDenoted M φ σ₀ ρ₀ rhs := by
  obtain ⟨ihs0, hs⟩ := genSlotOf_spec hslot
  obtain ⟨sR, fvs, res, ws, ihsR, hslotR, -, hop, hws, rfl, hlenR, hihsR⟩ :=
    classGenRule_spec hrule
  rw [hxC, hslot] at hslotR
  obtain rfl : s = sR := Option.some.inj hslotR
  obtain ⟨T, ws', ihsM, hpreT, hTs, hws', hihlM, hihE, hihB, hmc, hTE, hokM⟩ :=
    genMinor_syn hg hs hx hxC hfind hrule hop
  obtain rfl : ws = ws' := Option.some.inj (hws.symm.trans hws')
  -- scoping
  obtain ⟨hpl, hpre0⟩ := ConLeche.ClassGen.prefixBinders_scoped hg hg.pre
  have hsl : s < g.slots.length := (List.getElem?_eq_some_iff.mp hs).1
  have htyD' : ScB g.pre.length x.tyD := (hg.tyD cls x hx).mono (by omega)
  obtain ⟨hfl, hfvs0, hres⟩ := ScB.openPis hop htyD'
  have hfvs : ∀ k, k < x.nF → ∃ ty, fvs.getD k default = .fvar (g.pre.length + k) ty ∧
      ScB (g.pre.length + k) ty := by
    intro k hk
    obtain ⟨ty, hye, hty⟩ := hfvs0 k _ (List.getElem?_eq_getElem (by omega))
    exact ⟨ty, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
      Option.getD_some, hye], hty⟩
  have hwsB : ∀ i, i < x.nF → ScB (g.pre.length + x.nF) (ws.getD i default) := by
    intro i hi
    refine ScB.targetPiDomsWith_getD hws ((hg.tyN cls x hx).mono (by omega)) (fun a ha => ?_)
      (by omega)
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
    obtain ⟨ty, hye, hty⟩ := hfvs0 k _ (List.getElem?_eq_getElem hk)
    rw [hye]
    exact ScB.fvar (by omega) hty
  have hrecs : ∀ q ∈ x.recs, q.1 < x.nF := fun q hq => (ConLeche.ClassGen.recs_mem hq).1
  have hbs : ∀ (k : Nat) (nd : Expr), (g.pre ++ fvs.map g.binder)[k]? = some nd →
      ScB (0 + k) nd := by
    intro k nd hk
    rw [Nat.zero_add]
    rcases Nat.lt_or_ge k g.pre.length with h1 | h1
    · rw [List.getElem?_append_left h1] at hk; exact hpre0 k nd hk
    · rw [List.getElem?_append_right h1, List.getElem?_map] at hk
      cases hy : fvs[k - g.pre.length]? with
      | none => rw [hy] at hk; exact nomatch hk
      | some y =>
        rw [hy] at hk
        obtain rfl := (Option.some.inj hk).symm
        obtain ⟨ty, hye, hty⟩ := hfvs0 _ y hy
        rw [show g.pre.length + (k - g.pre.length) = k by omega] at hty
        exact ScB.binder g hye hty
  have hihsS : ∀ ih ∈ ihsR, ScB (g.pre.length + x.nF) ih := by
    intro ih hih
    obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hih
    obtain ⟨q, hq⟩ : ∃ q, x.recs[l]? = some q :=
      ⟨_, List.getElem?_eq_getElem (by rw [← hlenR]; exact hl)⟩
    obtain ⟨xs', idx, r, ih, hih', hparts, -, hihe⟩ := hihsR l q hq
    rw [List.getElem?_eq_getElem hl] at hih'
    rw [Option.some.inj hih', hihe]
    have hq1 := hrecs q (List.mem_of_getElem? hq)
    exact (ih_scoped hg hfvs hq1 (hwsB _ hq1) hparts).2
  have hbody : ScB (0 + (g.pre ++ fvs.map g.binder).length)
      (Expr.mkAppN (g.slotVar s) (fvs ++ ihsR)) := by
    have hL : 0 + (g.pre ++ fvs.map g.binder).length = g.pre.length + x.nF := by simp [hfl]
    rw [hL, show g.slotVar s = .fvar (g.nP + s) (.sort .zero) from rfl]
    refine ScB.mkAppN (ScB.fvar (by omega) (ScB.sort _ _)) fun a ha => ?_
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
      obtain ⟨ty, hye, hty⟩ := hfvs0 k _ (List.getElem?_eq_getElem hk)
      rw [hye]; exact ScB.fvar (by omega) hty
    · exact hihsS a ha
  rw [WD_closeLams ρ₀ _ _ σ₀ 0 (closeOk_closeLams_of_scoped hbs hbody), wdOpen_append,
    Nat.zero_add]
  refine WDOpen.mono_fit _ hpre fun xs hxs _ => ?_
  have hxl : xs.length = g.pre.length := by simpa using hxs.length_eq
  -- the minor premise's domain, graded and holding the minor, at the prefix's values
  have hk : g.nP + s < g.pre.length := by omega
  have ⟨hm, hTy⟩ := wdOpen_prefix hpre hxs hpre0 hk
  have hv := setFs_at xs (σ := σ₀) (i := 0) (k := g.nP + s) (by omega)
  rw [Nat.zero_add] at hv
  rw [hv] at hm
  have hT' : g.pre.getD (g.nP + s) default = T := by
    rw [List.getD_eq_getElem?_getD, hpreT]; rfl
  rw [hT'] at hm hTy
  rw [hTE] at hTy hm
  rw [eval_closeTelescope ρ₀ _ _ _ _ hokM] at hm
  have hW := wdOpen_of_WDTy_closeTelescope ρ₀ _ _ _ _ hokM hTy
  have hTT := teleTy_of_wdOpen _ hW
  rw [wdOpen_append] at hW
  refine WDOpen.mono_fit _ hW fun fs hfs hQ => ?_
  have hτ : setFs (setFs σ₀ 0 xs) g.pre.length fs = setFs σ₀ 0 (xs ++ fs) := by
    rw [setFs_append, Nat.zero_add, hxl]
  rw [hτ] at hQ ⊢
  -- the fields' fit, as the declared telescope's
  obtain ⟨-, hheq, -⟩ := openTele_openPisAtFvars (M := M) (φ := φ) ρ₀ x.nF (setFs σ₀ 0 xs) hop
    htyD'.1.fvarsBelow
  have hfsE : FitsS (evalTele M φ (setFs σ₀ 0 xs) x.nF ρ₀ x.tyD) fs :=
    (FitsS_of_heq (by simp [hfl]) hheq fs).mp hfs
  have hfl' : fs.length = x.nF := by simpa [hfl] using hfs.length_eq
  -- each `ih`: the rule's λ graded and in the minor premise's `ih` domain
  have hih : ∀ (l : Nat) (ih ihM : Expr), ihsR[l]? = some ih → ihsM[l]? = some ihM →
      WellDenoted M φ (setFs σ₀ 0 (xs ++ fs)) ρ₀ ih ∧
      eval M φ (setFs σ₀ 0 (xs ++ fs)) ρ₀ ih ∈ˢ eval M φ (setFs σ₀ 0 (xs ++ fs)) ρ₀ ihM := by
    intro l ih ihM hl hlM
    have hll : l < x.recs.length := by
      have := (List.getElem?_eq_some_iff.mp hl).1; omega
    obtain ⟨q, hq⟩ : ∃ q, x.recs[l]? = some q := ⟨_, List.getElem?_eq_getElem hll⟩
    obtain ⟨bs, idx, r, ih', hih', hparts, hr, hihe⟩ := hihsR l q hq
    rw [hl] at hih'
    obtain rfl := Option.some.inj hih'
    obtain ⟨bs', idx', hparts', hmq, hlM'⟩ := hihE l q hq
    rw [hparts] at hparts'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hparts')
    rw [hlM] at hlM'
    obtain rfl := Option.some.inj hlM'
    have hq1 := hrecs q (List.mem_of_getElem? hq)
    obtain ⟨hokR, -⟩ := ih_scoped (r := r) (rlvls := rlvls) hg hfvs hq1 (hwsB _ hq1) hparts
    obtain ⟨hokI, -⟩ := genIh_close hfvs hq1 (hwsB _ hq1) hmq hparts
    have hIT := hihTy xs fs hxs hfsE l q fvs ws bs idx res hq hop hws hparts
    have hWI := wdOpen_of_WDTy_closeTelescope ρ₀ _ _ _ _ hokI hIT
    have hq' := genIhdS_getElem (M := M) (φ := φ) (xs := xs) (fs := fs) hxe hq hop hws hparts
    have hqm := List.mem_of_getElem? hq'
    -- the values of the two bodies
    have hat := setFs_at (xs ++ fs) (σ := σ₀) (i := 0) (k := genMotPos g q.2.1)
      (by simp; omega)
    rw [Nat.zero_add] at hat
    have hget : (xs ++ fs).getD (genMotPos g q.2.1) empty =
        xs.getD (genMotPos g q.2.1) empty := by
      simp only [List.getD_eq_getElem?_getD,
        List.getElem?_append_left (show genMotPos g q.2.1 < xs.length by omega)]
    have hpv := genPvars_scoped hg
    have hvM : ∀ as : List V, eval M φ (setFs (setFs σ₀ 0 (xs ++ fs)) (g.pre.length + x.nF) as)
        ρ₀ (Expr.mkAppN (g.motVar q.2.1) (idx ++ [Expr.mkAppN (fvs.getD q.1 default) bs])) =
        appList (xs.getD (genMotPos g q.2.1) empty)
          (idx.map (eval M φ (setFs (setFs σ₀ 0 (xs ++ fs)) (g.pre.length + x.nF) as) ρ₀) ++
            [eval M φ (setFs (setFs σ₀ 0 (xs ++ fs)) (g.pre.length + x.nF) as) ρ₀
              (Expr.mkAppN (fvs.getD q.1 default) bs)]) := by
      intro as
      rw [eval_mkAppN_appList, motVar_eq_genMotPos, eval_fvar,
        setFs_lt as (by omega), hat, hget, List.map_append, List.map_singleton]
    have hvR : ∀ as : List V, eval M φ (setFs (setFs σ₀ 0 (xs ++ fs)) (g.pre.length + x.nF) as)
        ρ₀ (Expr.mkAppN (.const r rlvls) (genPvars g ++ idx ++
          [Expr.mkAppN (fvs.getD q.1 default) bs])) =
        appList (N (genRecIdx rd q.2.1))
          (xs ++ idx.map (eval M φ (setFs (setFs σ₀ 0 (xs ++ fs)) (g.pre.length + x.nF) as) ρ₀) ++
            [eval M φ (setFs (setFs σ₀ 0 (xs ++ fs)) (g.pre.length + x.nF) as) ρ₀
              (Expr.mkAppN (fvs.getD q.1 default) bs)]) := by
      intro as
      rw [eval_mkAppN_appList, eval_const, hN _ _ hr, List.map_append, List.map_append,
        List.map_singleton]
      congr 2
      rw [List.map_congr_left (g := eval M φ (setFs σ₀ 0 (xs ++ fs)) ρ₀) fun a ha => by
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
        obtain ⟨T, hT, -⟩ := hpv k _ (List.getElem?_eq_getElem hk)
        rw [hT, eval_fvar, eval_fvar, setFs_lt as (by have := genPvars_length g; omega)]]
      rw [eval_fvars_setFs σ₀ ρ₀ (i := 0) (fun k a ha => by
        obtain ⟨T, hT, -⟩ := hpv k a ha; exact ⟨T, by rw [Nat.zero_add]; exact hT⟩)
        (by simp [genPvars_length]; omega)]
      rw [List.drop_zero, genPvars_length, List.take_left' hxl]
    refine ⟨?_, ?_⟩
    · rw [hihe, WD_closeLams ρ₀ _ _ _ _ hokR]
      refine WDOpen.mono_fit _ hWI fun as has hWm => ?_
      rw [WD_mkAppN_iff]
      obtain ⟨-, hWargs, -⟩ := (WD_mkAppN_iff _ _).mp hWm.1
      refine ⟨by simp, fun a ha => ?_, ?_⟩
      · rcases List.mem_append.mp ha with ha | ha
        · rcases List.mem_append.mp ha with ha | ha
          · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
            obtain ⟨T, hT, -⟩ := hpv k _ (List.getElem?_eq_getElem hk)
            rw [hT]; simp
          · exact hWargs a (List.mem_append_left _ ha)
        · exact hWargs a (List.mem_append_right _ ha)
      · have h := (hcall xs fs hxs hfsE _ hqm as has).1
        have hv := hvR as
        rw [eval_mkAppN_appList] at hv
        rw [show eval M φ (setFs (setFs σ₀ 0 (xs ++ fs)) (g.pre.length + x.nF) as) ρ₀
            (.const r rlvls) = N (genRecIdx rd q.2.1) by rw [eval_const, hN _ _ hr]]
        rw [List.map_append, List.map_append, List.map_singleton]
        have hpvs : (genPvars g).map
            (eval M φ (setFs (setFs σ₀ 0 (xs ++ fs)) (g.pre.length + x.nF) as) ρ₀) = xs := by
          rw [List.map_congr_left (g := eval M φ (setFs σ₀ 0 (xs ++ fs)) ρ₀) fun a ha => by
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
            obtain ⟨T, hT, -⟩ := hpv k _ (List.getElem?_eq_getElem hk)
            rw [hT, eval_fvar, eval_fvar, setFs_lt as (by have := genPvars_length g; omega)]]
          rw [eval_fvars_setFs σ₀ ρ₀ (i := 0) (fun k a ha => by
            obtain ⟨T, hT, -⟩ := hpv k a ha; exact ⟨T, by rw [Nat.zero_add]; exact hT⟩)
            (by simp [genPvars_length]; omega)]
          rw [List.drop_zero, genPvars_length, List.take_left' hxl]
        rw [hpvs]
        exact h
    · rw [hihe, eval_closeLams ρ₀ _ _ _ _ hokR, eval_closeTelescope ρ₀ _ _ _ _ hokI]
      refine lamTele_mem _ (fun as has => ?_) fun as has => ?_
      · rw [hvR, hvM]
        have h := (hcall xs fs hxs hfsE _ hqm as has).2
        rw [hrt q (List.mem_of_getElem? hq)] at h
        exact h
      · exact (wdOpen_at_fit _ hWI has).2
  -- the body
  rw [WD_mkAppN_iff]
  refine ⟨by simp [ClassGen.slotVar], fun a ha => ?_, ?_⟩
  · rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
      obtain ⟨ty, hye, -⟩ := hfvs0 k _ (List.getElem?_eq_getElem hk)
      rw [hye]; simp
    · obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem ha
      obtain ⟨ihM, hlM⟩ : ∃ ihM, ihsM[l]? = some ihM :=
        ⟨_, List.getElem?_eq_getElem (by omega)⟩
      exact (hih l _ ihM (List.getElem?_eq_getElem hl) hlM).1
  · -- the minor's spine: its value lies in its domain, whose telescope the arguments fit
    have hslv : eval M φ (setFs σ₀ 0 (xs ++ fs)) ρ₀ (g.slotVar s) = xs.getD (g.nP + s) empty := by
      have hat := setFs_at (xs ++ fs) (σ := σ₀) (i := 0) (k := g.nP + s) (by simp; omega)
      rw [Nat.zero_add] at hat
      rw [show g.slotVar s = .fvar (g.nP + s) (.sort .zero) from rfl, eval_fvar, hat]
      simp only [List.getD_eq_getElem?_getD,
        List.getElem?_append_left (show g.nP + s < xs.length by omega)]
    have hfvv : fvs.map (eval M φ (setFs σ₀ 0 (xs ++ fs)) ρ₀) = fs := by
      rw [eval_fvars_setFs σ₀ ρ₀ (i := g.pre.length) (fun k y hy => by
        obtain ⟨ty, hye, -⟩ := hfvs0 k y hy; exact ⟨ty, hye⟩) (by simp; omega)]
      rw [List.drop_left' hxl, hfl, ← hfl', List.take_length]
    rw [hslv, List.map_append, hfvv]
    refine spineOk_of_mem _ hm hTT ?_
    refine (FitsS_openTele_append ρ₀ _ ihsM (setFs σ₀ 0 xs) g.pre.length
      (by simp [hfl, hfl'])).mpr ⟨hfs, ?_⟩
    rw [hτ, List.length_map, hfl]
    refine (FitsS_openTele_indep ρ₀ ihsM (Nat.le_refl _) hihB).mpr
      ⟨by simp [hihlM, hlenR], fun l h b hh hb => ?_⟩
    rw [List.getElem?_map] at hh
    cases hlr : ihsR[l]? with
    | none => rw [hlr] at hh; exact nomatch hh
    | some ih =>
      rw [hlr] at hh
      obtain rfl := (Option.some.inj hh).symm
      exact (hih l ih b hlr hb).2

/-- **The stored rule is a closed λ-telescope** over the prefix and the declared fields, with
its closing syntax (`CloseOk`): the reading `eval_closeLams`/`WD_closeLams` consume. -/
theorem classGenRule_closeOk {g : ClassGen} (hg : ClassGenScoped g) {cls : Nat} {x : ClassCtor}
    (hx : x ∈ g.ctors.getD cls []) {recOf : Nat → Option Name} {rlvls : List Level}
    {gen : Expr} (hrule : classGenRule g recOf rlvls cls x = some gen) :
    ∃ (fvs : List Expr) (res body : Expr),
      ConLeche.openPisAtFvars x.nF x.tyD g.pre.length = some (fvs, res) ∧
      fvs.length = x.nF ∧
      gen = closeLams (g.pre ++ fvs.map g.binder) 0 body ∧
      CloseOk closeLams 0 (g.pre ++ fvs.map g.binder) body := by
  obtain ⟨s, fvs, res, ws, ihsR, -, hsl, hop, hws, rfl, hlenR, hihsR⟩ := classGenRule_spec hrule
  obtain ⟨hpl, hpre0⟩ := ConLeche.ClassGen.prefixBinders_scoped hg hg.pre
  have htyD' : ScB g.pre.length x.tyD := (hg.tyD cls x hx).mono (by omega)
  obtain ⟨hfl, hfvs0, -⟩ := ScB.openPis hop htyD'
  have hfvs : ∀ k, k < x.nF → ∃ ty, fvs.getD k default = .fvar (g.pre.length + k) ty ∧
      ScB (g.pre.length + k) ty := by
    intro k hk
    obtain ⟨ty, hye, hty⟩ := hfvs0 k _ (List.getElem?_eq_getElem (by omega))
    exact ⟨ty, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
      Option.getD_some, hye], hty⟩
  have hwsB : ∀ i, i < x.nF → ScB (g.pre.length + x.nF) (ws.getD i default) := by
    intro i hi
    refine ScB.targetPiDomsWith_getD hws ((hg.tyN cls x hx).mono (by omega)) (fun a ha => ?_)
      (by omega)
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
    obtain ⟨ty, hye, hty⟩ := hfvs0 k _ (List.getElem?_eq_getElem hk)
    rw [hye]
    exact ScB.fvar (by omega) hty
  have hrecs : ∀ q ∈ x.recs, q.1 < x.nF := fun q hq => (ConLeche.ClassGen.recs_mem hq).1
  have hbs : ∀ (k : Nat) (nd : Expr), (g.pre ++ fvs.map g.binder)[k]? = some nd →
      ScB (0 + k) nd := by
    intro k nd hk
    rw [Nat.zero_add]
    rcases Nat.lt_or_ge k g.pre.length with h1 | h1
    · rw [List.getElem?_append_left h1] at hk; exact hpre0 k nd hk
    · rw [List.getElem?_append_right h1, List.getElem?_map] at hk
      cases hy : fvs[k - g.pre.length]? with
      | none => rw [hy] at hk; exact nomatch hk
      | some y =>
        rw [hy] at hk
        obtain rfl := (Option.some.inj hk).symm
        obtain ⟨ty, hye, hty⟩ := hfvs0 _ y hy
        rw [show g.pre.length + (k - g.pre.length) = k by omega] at hty
        exact ScB.binder g hye hty
  have hihsS : ∀ ih ∈ ihsR, ScB (g.pre.length + x.nF) ih := by
    intro ih hih
    obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hih
    obtain ⟨q, hq⟩ : ∃ q, x.recs[l]? = some q :=
      ⟨_, List.getElem?_eq_getElem (by rw [← hlenR]; exact hl)⟩
    obtain ⟨xs', idx, r, ih, hih', hparts, -, hihe⟩ := hihsR l q hq
    rw [List.getElem?_eq_getElem hl] at hih'
    rw [Option.some.inj hih', hihe]
    have hq1 := hrecs q (List.mem_of_getElem? hq)
    exact (ih_scoped hg hfvs hq1 (hwsB _ hq1) hparts).2
  have hbody : ScB (0 + (g.pre ++ fvs.map g.binder).length)
      (Expr.mkAppN (g.slotVar s) (fvs ++ ihsR)) := by
    have hL : 0 + (g.pre ++ fvs.map g.binder).length = g.pre.length + x.nF := by simp [hfl]
    rw [hL, show g.slotVar s = .fvar (g.nP + s) (.sort .zero) from rfl]
    refine ScB.mkAppN (ScB.fvar (by omega) (ScB.sort _ _)) fun a ha => ?_
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
      obtain ⟨ty, hye, hty⟩ := hfvs0 k _ (List.getElem?_eq_getElem hk)
      rw [hye]; exact ScB.fvar (by omega) hty
    · exact hihsS a ha
  exact ⟨fvs, res, _, hop, hfl, rfl, closeOk_closeLams_of_scoped hbs hbody⟩

end ConLeche.Model
