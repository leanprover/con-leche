module

public import ConLeche.Unique.Pres
public import ConLeche.Unique.Avoid
public import ConLeche.Model.Inductives.GenClsMinor

public section

/-!
# The generated prefix read on values (task #643)

The shared prefix of the generated recursors (parameters, then the motive and minor slots) read
in any valuation `M`, as `Pres` presents it:

* `eval_minorSlot` — a minor slot's domain (`genMinor_syn`, read as an equality where
  `genMinor_mem` reads one direction): the function space over the declared field telescope
  of the function space over the `ih` types (`genIhd`'s records, non-dependent) into the
  class's motive at the declared result and the constructor application;
* `fitsS_openTele_of_mem` — the converse of `FitsS_openTele_mem`: a list of members of the
  scoped binders, each read at the whole list, fits the opened telescope.
-/

namespace ConLeche.Unique

open ConLeche.SetTheory ConLeche.Sem ConLeche.SetModel ConLeche.Model
open ConLeche.SetTheory.Tower (TeleS FitsS)
open ConLeche (Expr Name Level ClassGen ClassGenScoped ClassRead ClassCtor ClassSlot
  classGenRule closeTelescope ScB ρ₀ σ₀)

universe u

variable {V : Type u} [SetTheory V] {M : Name → List Nat → V} {φ : Name → Nat}

/-! ## Telescopes -/

/-- **A telescope of pieces that read no opened level** is the non-dependent telescope of
their values. -/
theorem openTele_nd (ρ : ConLeche.BVarIdx → V) :
    ∀ (bs : List Expr) {σ : Nat → V} {i : Nat}, (∀ b ∈ bs, Expr.fvarsBelow i b) →
      HEq (openTele M φ ρ σ i bs) (ndTele (bs.map (eval M φ σ ρ)))
  | [], _, _, _ => HEq.rfl
  | b :: bs, σ, i, hb => by
    simp only [openTele]
    refine heq_cons (by simp) _ fun x => ?_
    have hb' : ∀ b' ∈ bs, Expr.fvarsBelow (i + 1) b' :=
      fun b' h => Expr.fvarsBelow_mono (by omega) (hb b' (List.mem_cons_of_mem _ h))
    refine (openTele_nd ρ bs hb').trans ?_
    have : bs.map (eval M φ (setF σ i x) ρ) = bs.map (eval M φ σ ρ) :=
      List.map_congr_left fun b' h => eval_congr_σ (d := i) (fun l hl => setF_lt x hl) ρ
        (hb b' (List.mem_cons_of_mem _ h))
    rw [this]

/-- **The converse of `FitsS_openTele_mem`**: members of the scoped binders, each read at the
whole list, fit the opened telescope. -/
theorem fitsS_openTele_of_mem (ρ : ConLeche.BVarIdx → V) :
    ∀ (bs : List Expr) {σ : Nat → V} {i : Nat} {as : List V},
      (∀ (k : Nat) (b : Expr), bs[k]? = some b → Expr.fvarsBelow (i + k) b) →
      as.length = bs.length →
      (∀ (k : Nat) (a : V) (b : Expr), as[k]? = some a → bs[k]? = some b →
        a ∈ˢ eval M φ (setFs σ i as) ρ b) →
      FitsS (openTele M φ ρ σ i bs) as
  | [], _, _, [], _, _, _ => trivial
  | [], _, _, _ :: _, _, h, _ => by simp at h
  | _ :: _, _, _, [], _, h, _ => by simp at h
  | b :: bs, σ, i, a :: as, hs, hl, h => by
    refine FitsS_cons.mpr ⟨?_, ?_⟩
    · have ha := h 0 a b rfl rfl
      have hb0 := hs 0 b rfl
      rw [Nat.add_zero] at hb0
      rwa [eval_congr_σ (σ' := σ) (fun l hl => by
        rw [setFs_cons, setFs_lt as (by omega), setF_lt _ hl]) ρ hb0] at ha
    · refine fitsS_openTele_of_mem ρ bs (fun k b' hb' => ?_) (by simpa using hl)
        fun k a' b' ha' hb' => ?_
      · have := hs (k + 1) b' (by simpa using hb')
        rwa [show i + (k + 1) = i + 1 + k by omega] at this
      · have := h (k + 1) a' b' (by simpa using ha') (by simpa using hb')
        rwa [setFs_cons] at this


/-! ## What the prefix's slots do not reach -/

theorem Avoid.default' {lo hi : Nat} : Avoid lo hi (default : Expr) := by
  show Avoid lo hi (.bvar 0); trivial

theorem Avoid.getD' {lo hi : Nat} {l : List Expr} (h : ∀ e ∈ l, Avoid lo hi e) (k : Nat) :
    Avoid lo hi (l.getD k default) := by
  rw [List.getD_eq_getElem?_getD]
  cases hk : l[k]? with
  | none => exact Avoid.default'
  | some e => exact h e (List.mem_of_getElem? hk)

/-- **`genIhd` reads no slot**: at two prefix spines that agree off the slots
`[nP, pre.length)` (with the same fields), the `ih` data agree. -/
theorem genIhd_congr_xs {g : ClassGen} (hg : ClassGenScoped g) {rd : ClassRead} {c j : Nat}
    (hx : genCtorAt g rd c j ∈ g.ctors.getD (genClsOf rd c) []) {xs xs' fs : List V}
    (hag : AgreeOff g.nP g.pre.length (setFs σ₀ 0 (xs ++ fs)) (setFs σ₀ 0 (xs' ++ fs))) :
    genIhd M φ g rd xs c j fs = genIhd M φ g rd xs' c j fs := by
  have hpl := (ConLeche.ClassGen.prefixBinders_scoped hg hg.pre).1
  unfold genIhd
  dsimp only
  generalize genCtorAt g rd c j = x at hx ⊢
  have htyD : Avoid g.nP g.pre.length x.tyD := Avoid.of_fvarsBelow (hg.tyD _ x hx).1.fvarsBelow
  have htyN : Avoid g.nP g.pre.length x.tyN := Avoid.of_fvarsBelow (hg.tyN _ x hx).1.fvarsBelow
  generalize hO : ConLeche.openPisAtFvars x.nF x.tyD g.pre.length = O
  have hfvs : ∀ f ∈ (O.map (·.1)).getD [], AvoidF g.nP g.pre.length f := by
    cases O with
    | none => simp
    | some p => exact (Avoid.openPisAtFvars x.nF hO (Nat.le_refl _) htyD).1
  generalize (O.map (·.1)).getD [] = fvs at hfvs ⊢
  have hws : ∀ w ∈ (ConLeche.targetPiDomsWith fvs x.tyN).getD [], Avoid g.nP g.pre.length w := by
    cases hW : ConLeche.targetPiDomsWith fvs x.tyN with
    | none => simp
    | some ws => exact Avoid.targetPiDomsWith hW (fun f hf => (hfvs f hf).1) htyN
  generalize (ConLeche.targetPiDomsWith fvs x.tyN).getD [] = ws at hws ⊢
  refine List.map_congr_left fun q _ => ?_
  have hbi : (∀ b ∈ ((g.ihParts q.2.1 q.2.2 (ws.getD q.1 default) (g.pre.length + x.nF)).getD
        ([], [])).1, AvoidF g.nP g.pre.length b) ∧
      ∀ a ∈ ((g.ihParts q.2.1 q.2.2 (ws.getD q.1 default) (g.pre.length + x.nF)).getD
        ([], [])).2, Avoid g.nP g.pre.length a := by
    cases hP : g.ihParts q.2.1 q.2.2 (ws.getD q.1 default) (g.pre.length + x.nF) with
    | none => simp
    | some p => exact Avoid.ihParts hP (by omega) (Avoid.getD' hws q.1)
  generalize (g.ihParts q.2.1 q.2.2 (ws.getD q.1 default) (g.pre.length + x.nF)).getD
    ([], []) = bi at hbi ⊢
  obtain ⟨hb1, hb2⟩ := hbi
  have hag' : ∀ as : List V, AgreeOff g.nP g.pre.length
      (setFs (setFs σ₀ 0 (xs ++ fs)) (g.pre.length + x.nF) as)
      (setFs (setFs σ₀ 0 (xs' ++ fs)) (g.pre.length + x.nF) as) :=
    fun as => hag.setMany _ as
  have hfq : Avoid g.nP g.pre.length (fvs.getD q.1 default) := by
    rw [List.getD_eq_getElem?_getD]
    cases hk : fvs[q.1]? with
    | none => exact Avoid.default'
    | some e => exact (hfvs e (List.mem_of_getElem? hk)).1
  congr 1
  · exact openTele_congr_avoid ρ₀ _ (i := g.pre.length + x.nF) hag (by omega) fun b hb => by
      obtain ⟨b', hb', rfl⟩ := List.mem_map.mp hb
      exact (hb1 b' hb').2
  · funext as
    exact List.map_congr_left fun a ha => eval_congr_avoid (hag' as) ρ₀ (hb2 a ha)
  · funext as
    exact eval_congr_avoid (hag' as) ρ₀
      (Avoid.mkAppN _ _ hfq fun b hb => (hb1 b hb).1)

/-! ## A minor slot's domain -/

set_option maxHeartbeats 800000 in
-- one reading of the minor premise's whole telescope (as `genMinor_mem`)
/-- **A minor slot's domain, on values** (`genMinor_mem` as an equality): at a prefix spine
`xs`, the function space over the declared field telescope, of the function space over the
`ih` types (`genIhd`'s records at the callee class's motive), into the class's motive at the
declared result indices and the constructor applied to the class's parameters and the fields.
-/
theorem eval_minorSlot {g : ClassGen} (hg : ClassGenScoped g) {rd : ClassRead}
    {c j s cls : Nat} {C : Name} {ihs0 : List (Nat × Nat)}
    (hs : g.slots[s]? = some (.minor cls C ihs0)) {x : ClassCtor}
    (hxe : genCtorAt g rd c j = x)
    (hx : x ∈ g.ctors.getD cls []) (hxC : x.cv.name = C)
    (hfind : (g.ctors.getD cls []).find? (·.cv.name == C) = some x)
    {recOf : Nat → Option Name} {rlvls : List Level} {rhs : Expr}
    (hrule : classGenRule g recOf rlvls cls x = some rhs)
    (hrt : ∀ q ∈ x.recs, genClsOf rd (genRecIdx rd q.2.1) = q.2.1)
    {fvs : List Expr} {res : Expr}
    (hop : ConLeche.openPisAtFvars x.nF x.tyD g.pre.length = some (fvs, res))
    {xs : List V} (hxl : xs.length = g.pre.length) :
    eval M φ (setFs σ₀ 0 xs) ρ₀ (g.pre.getD (g.nP + s) default) =
      piTele (evalTele M φ (setFs σ₀ 0 xs) x.nF ρ₀ x.tyD) fun fs =>
        piTele (ndTele ((genIhd M φ g rd xs c j fs).map fun q =>
            piTele q.tele fun bs =>
              appList (xs.getD (genMotPos g (genClsOf rd q.t)) empty) (q.is bs ++ [q.x bs])))
          fun _ => appList (xs.getD (genMotPos g cls) empty)
            ((res.getAppArgs.drop (g.cls.getD cls default).nPc).map
                (eval M φ (setFs σ₀ 0 (xs ++ fs)) ρ₀) ++
              [appList (M x.cv.name ((g.cls.getD cls default).lvls.map (Level.eval φ)))
                ((g.cls.getD cls default).ds.map (eval M φ (setFs σ₀ 0 xs) ρ₀) ++ fs)]) := by
  obtain ⟨T, ws, ihs, hpreT, hTs, hws, hihl, hihE, hihB, hmc, hTE, hok⟩ :=
    genMinor_syn hg hs hx hxC hfind hrule hop
  have hpl := (ConLeche.ClassGen.prefixBinders_scoped hg hg.pre).1
  have htyD' : ScB g.pre.length x.tyD := (hg.tyD cls x hx).mono (by omega)
  obtain ⟨hfl, hfvs0, hres⟩ := ScB.openPis hop htyD'
  have hT' : g.pre.getD (g.nP + s) default = T := by
    rw [List.getD_eq_getElem?_getD, hpreT]; rfl
  rw [hT', hTE, eval_closeTelescope ρ₀ _ (setFs σ₀ 0 xs) _ _ hok,
    piTele_openTele_append]
  obtain ⟨-, hheq, -⟩ := openTele_openPisAtFvars (M := M) (φ := φ) ρ₀ x.nF (setFs σ₀ 0 xs) hop
    htyD'.1.fvarsBelow
  have hheq' : HEq (openTele M φ ρ₀ (setFs σ₀ 0 xs) g.pre.length (fvs.map g.binder))
      (evalTele M φ (setFs σ₀ 0 xs) x.nF ρ₀ x.tyD) := hheq
  rw [piTele_of_heq (by simp [hfl]) hheq']
  refine piTele_congr _ fun fs hfs => ?_
  have hfl' : fs.length = x.nF := hfs.length_eq
  have hτ : setFs (setFs σ₀ 0 xs) g.pre.length fs = setFs σ₀ 0 (xs ++ fs) := by
    rw [setFs_append, Nat.zero_add, hxl]
  rw [List.length_map, hfl, hτ]
  -- the `ih` telescope is non-dependent
  rw [piTele_of_heq (by simp) (openTele_nd ρ₀ ihs (fun b hb => hihB b hb))]
  have hihv : ihs.map (eval M φ (setFs σ₀ 0 (xs ++ fs)) ρ₀) =
      (genIhd M φ g rd xs c j fs).map fun q => piTele q.tele fun bs =>
        appList (xs.getD (genMotPos g (genClsOf rd q.t)) empty) (q.is bs ++ [q.x bs]) := by
    refine List.ext_getElem? fun l => ?_
    rw [List.getElem?_map, List.getElem?_map]
    cases hq : x.recs[l]? with
    | none =>
      have h1 : ihs[l]? = none := by
        rw [List.getElem?_eq_none_iff, hihl]; exact List.getElem?_eq_none_iff.mp hq
      have h2 : (genIhd M φ g rd xs c j fs)[l]? = none := by
        rw [List.getElem?_eq_none_iff]
        simp only [genIhd, hxe, List.length_map]
        exact List.getElem?_eq_none_iff.mp hq
      rw [h1, h2]; rfl
    | some q =>
      obtain ⟨bs, idx, hparts, hmq, hb'⟩ := hihE l q hq
      have hq1 := (ConLeche.ClassGen.recs_mem (List.mem_of_getElem? hq)).1
      have hwq : ScB (g.pre.length + x.nF) (ws.getD q.1 default) :=
        ScB.targetPiDomsWith_getD hws ((hg.tyN cls x hx).mono (by omega)) (fun a ha => by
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
      rw [hb', hq', Option.map_some, Option.map_some, eval_closeTelescope ρ₀ _ _ _ _ hokq]
      simp only [hrt q (List.mem_of_getElem? hq)]
      congr 1
      refine piTele_congr _ fun as _ => ?_
      have hat := setFs_at (xs ++ fs) (σ := σ₀) (i := 0) (k := genMotPos g q.2.1)
        (by simp; omega)
      rw [Nat.zero_add] at hat
      have hget : (xs ++ fs).getD (genMotPos g q.2.1) empty =
          xs.getD (genMotPos g q.2.1) empty := by
        simp only [List.getD_eq_getElem?_getD,
          List.getElem?_append_left (show genMotPos g q.2.1 < xs.length by omega)]
      rw [eval_mkAppN_appList, motVar_eq_genMotPos, eval_fvar,
        setFs_lt as (by omega), hat, hget, List.map_append, List.map_singleton]
  rw [hihv]
  refine piTele_congr _ fun hv _ => ?_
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
  have hget : (xs ++ fs ++ hv).getD (genMotPos g cls) empty =
      xs.getD (genMotPos g cls) empty := by
    simp only [List.getD_eq_getElem?_getD, List.append_assoc,
      List.getElem?_append_left (show genMotPos g cls < xs.length by omega)]
  rw [hσ', eval_mkAppN_appList, motVar_eq_genMotPos, eval_fvar, hat, hget,
    List.map_append, List.map_singleton, eval_mkAppN_appList, eval_const,
    List.map_append, hds, hres', hfv]

end ConLeche.Unique
