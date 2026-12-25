module

public import ConLeche.Verify.Locality.Positivity
import ConLeche.Kernel.Inductives.GenRec
import ConLeche.Verify.CheckerF

public section

/-!
# The recursors' classes, at two environments

The class readout of the stream's recursors (`classRead`), and each class resolved to a major premise
(`checkBlockClasses`).
-/

namespace ConLeche.Verify

variable {lim : Nat}

open ConLeche

variable {N : Name → Prop} {env₁ env₂ : Env}

/-- A resolved major premise. -/
structure ScMajor (N : Name → Prop) (M : TargetMajor) : Prop where
  ind : N M.ind
  ds : ScAll N M.ds
  ctors : ScCtors N M.ctors
  nfs : ∀ e ∈ M.nfs, ScNf N e
  pfvs : ScAll N M.pfvs

/-- A recursor of the block, as the stream states it. -/
@[expose] def ScRec (N : Name → Prop) (rc : RecShape) : Prop :=
  ScCV N rc.cvR ∧ ∀ r ∈ rc.rules, N r.ctor ∧ Sc N r.rhs

@[expose] def ScClassKey (N : Name → Prop) (k : ClassKey) : Prop := N k.ind ∧ ScAll N k.ds

/-! ## Reading the classes -/

theorem classReadSlots_ext {f g : Name → Nat} (hfg : ∀ I, N I → f I = g I) (np : Nat) :
    ∀ (n : Nat) (mp : List Nat) (d : Nat) {e : Expr}, Sc N e →
      classReadSlots f np n mp d e = classReadSlots g np n mp d e ∧
      ∀ r, classReadSlots g np n mp d e = some r → ∀ k, ClassSlot.motive k ∈ r → ScClassKey N k
  | 0, _, _, _, _ => ⟨rfl, fun r h k hk => by
      simp only [classReadSlots, Option.some.injEq] at h; subst h; exact nomatch hk⟩
  | n + 1, mp, d, e, he => by
    cases e with
    | forallE dom body =>
      have ih := fun mp' => classReadSlots_ext hfg np n mp' (d + 1)
        (res_instantiate1 (v := .fvar d dom) he.1 body 0 he.2)
      have hrest : ∀ (slot : ClassSlot) mp' (r : List ClassSlot),
          (∀ k, slot = .motive k → ScClassKey N k) →
          ((classReadSlots g np n mp' (d + 1) (body.instantiate1 (.fvar d dom))).bind
            fun rest => some (slot :: rest)) = some r →
          ∀ k, ClassSlot.motive k ∈ r → ScClassKey N k := by
        intro slot mp' r hs h k hk
        obtain ⟨rest, hr, h⟩ := Option.bind_eq_some_iff.mp h
        cases h
        rcases List.mem_cons.mp hk with h | hk
        · exact hs k h.symm
        · exact (ih _).2 rest hr k hk
      simp only [classReadSlots, bind, pure]
      split
      · cases hl : dom.piBinders.1.getLast? with
        | none => exact ⟨rfl, fun _ h => nomatch h⟩
        | some mdom =>
          have hm := (sc_piBinders he.1).1 _ (List.mem_of_getLast? hl)
          simp only [Option.bind_some]
          split
          · rename_i hfn
            have hI := res_head hm hfn
            rw [hfg _ hI, (ih _).1]
            exact ⟨rfl, fun r h => hrest _ _ r
              (fun k hk => by cases hk; exact ⟨hI, ScAll.take (res_getAppArgs hm) _⟩) h⟩
          · exact ⟨rfl, fun _ h => nomatch h⟩
      · cases hs : classReadMinor np mp d dom with
        | none => exact ⟨rfl, fun _ h => nomatch h⟩
        | some slot =>
          simp only [Option.bind_some]
          rw [(ih _).1]
          refine ⟨rfl, fun r h => hrest _ _ r (fun k hk => ?_) h⟩
          subst hk
          simp only [classReadMinor, bind, pure, Option.bind_eq_some_iff] at hs
          obtain ⟨_, -, hs⟩ := hs
          split at hs
          · simp only [Option.bind_eq_some_iff] at hs
            obtain ⟨_, -, _, -, hs⟩ := hs
            split at hs
            · simp at hs
            · exact nomatch hs
          · exact nomatch hs
    | _ => exact ⟨rfl, fun _ h => nomatch h⟩

theorem classRead_ext {f g : Name → Nat} (hfg : ∀ I, N I → f I = g I) (nP : Nat)
    {recs : List RecShape} (h : ∀ rc ∈ recs, ScRec N rc) :
    classRead nP f recs = classRead nP g recs ∧
      ∀ rd, classRead nP g recs = some rd → ∀ k ∈ rd.classes, ScClassKey N k := by
  cases recs with
  | nil => exact ⟨rfl, fun _ h => nomatch h⟩
  | cons rc0 recs =>
    have hty := (h rc0 List.mem_cons_self).1.2
    unfold classRead
    simp only [List.head?_cons, bind, Option.bind]
    cases hq : openPisAtFvars nP rc0.cvR.type 0 with
    | none => exact ⟨rfl, fun _ h => nomatch h⟩
    | some q =>
      have key := classReadSlots_ext hfg nP (rc0.rP - nP) [] nP (sc_openPis hty hq).2
      dsimp only
      rw [key.1]
      refine ⟨rfl, fun rd hrd k hk => ?_⟩
      cases hs : classReadSlots g nP (rc0.rP - nP) [] nP q.2 with
      | none => rw [hs] at hrd; exact nomatch hrd
      | some slots =>
        rw [hs] at hrd
        dsimp only at hrd
        split at hrd
        · exact nomatch hrd
        · simp only [pure, Option.some.injEq] at hrd
          subst hrd
          refine key.2 slots hs k ?_
          simp only [ClassRead.classes, List.mem_filterMap] at hk
          obtain ⟨s, hsm, hk⟩ := hk
          cases s with
          | motive k' => cases hk; exact hsm
          | minor => exact nomatch hk

/-! ## Resolving them -/

section
variable (hx : Agree N env₁ env₂)
include hx

theorem classNPcOf_ext (p : BlockShape) {I : Name} (hI : N I) :
    classNPcOf p (mkFEnv env₂) I = classNPcOf p (mkFEnv env₁) I := by
  unfold classNPcOf
  simp only [mkFEnv_find?, hx.find hI]

theorem targetPinTys_sim (d : Nat) : ∀ {xs : List Expr}, ScAll N xs →
    Sim TT (targetPinTys (pureOps (.verified lim)) env₂ d xs) (targetPinTys (pureOps (.verified lim)) env₁ d xs)
  | [], _ => Sim.unit
  | _ :: _, h => SimR.bind (inferType_sim hx d (scAll_cons.mp h).1) fun _ _ =>
      targetPinTys_sim d (scAll_cons.mp h).2

theorem targetMajorPins_sim (rP : Nat) {M : TargetMajor} (hM : ScMajor N M) :
    Sim TT (targetMajorPins (pureOps (.verified lim)) (mkFEnv env₂) rP M)
      (targetMajorPins (pureOps (.verified lim)) (mkFEnv env₁) rP M) := by
  unfold targetMajorPins
  rw [mkFEnv_find?_fun, mkFEnv_find?_fun]
  refine SimR.ite (fun _ => ?_) fun _ => Sim.unit
  exact SimR.bind (targetPinTys_sim hx rP hM.ds) fun _ _ => familyKeyCheck_sim hx rP hM.ind _ hM.ds

theorem targetOutsideInst_sim {I : Name} (hI : N I) (us : List Level) (ds : List Expr) :
    Sim TT (targetOutsideInst (pureOps (.verified lim)) (mkFEnv env₂) I us ds)
      (targetOutsideInst (pureOps (.verified lim)) (mkFEnv env₁) I us ds) := by
  unfold targetOutsideInst
  rw [mkFEnv_find?, mkFEnv_find?, hx.find hI]
  cases hf : env₁.find? I with
  | none => exact SimR.err
  | some ci =>
    cases ci <;> try exact SimR.err
    rename_i cv caps
    refine SimR.bind (familyTelescope_sim hx (hx.type hI hf) caps) fun ty hty => ?_
    dsimp only
    split
    · split
      · exact Sim.pure trivial
      · exact SimR.err
    · exact SimR.err

theorem targetMajorOf_sim {p : BlockShape} (hp : ∀ ms ∈ p.members, ScMember N ms)
    {pfvs fvs : List Expr} (hpf : ScAll N pfvs) (hfv : ScAll N fvs) {mty : Expr} (hm : Sc N mty) :
    Sim (ScMajor N) (targetMajorOf (pureOps (.verified lim)) (mkFEnv env₂) p pfvs fvs mty)
      (targetMajorOf (pureOps (.verified lim)) (mkFEnv env₁) p pfvs fvs mty) := by
  unfold targetMajorOf
  dsimp only
  split
  · rename_i I us hfn
    have hI := res_head hm hfn
    split
    · refine SimR.bind Sim.unwrap fun ms hms => ?_
      sim
      exact Sim.pure (show ScMajor N _ from ⟨hI, hfv.take _, (hp ms (List.mem_of_getElem? hms)).2.2,
        fun _ h => (nomatch h), hpf⟩)
    · have hc := nestContainer_ext hx ⟨[], [], 0, [], [], .zero, env₂.find?, [], false⟩ hI
      unfold targetCtorsOf
      simp only [mkFEnv_find?_fun]
      sim
      rw [show nestContainer ⟨[], [], 0, [], [], .zero, env₂.find?, [], false⟩ I =
        nestContainer ⟨[], [], 0, [], [], .zero, env₁.find?, [], false⟩ I from hc.1]
      split
      · rename_i nPc ctors hq
        have hds := ScAll.take (res_getAppArgs hm) nPc
        sim
        refine SimR.bind (targetOutsideInst_sim hx hI us _) fun r _ => ?_
        sim
        exact Sim.pure (show ScMajor N _ from ⟨hI, hds, hc.2 _ hq, fun _ h => (nomatch h), hpf⟩)
      · exact SimR.err
  · exact SimR.err

theorem classMajors_sim {p : BlockShape} (hp : ∀ ms ∈ p.members, ScMember N ms)
    {pfvs : List Expr} (hpf : ScAll N pfvs) : ∀ {keys : List ClassKey},
    (∀ k ∈ keys, ScClassKey N k) →
    Sim (fun Ms => Ms.length = keys.length ∧ ∀ M ∈ Ms, ScMajor N M)
      (classMajors (pureOps (.verified lim)) (mkFEnv env₂) p pfvs keys)
      (classMajors (pureOps (.verified lim)) (mkFEnv env₁) p pfvs keys)
  | [], _ => Sim.pure ⟨rfl, fun _ h => nomatch h⟩
  | key :: keys, h => by
    have hk := h key List.mem_cons_self
    simp only [classMajors]
    refine SimR.bind (targetMajorOf_sim hx hp hpf hpf (res_mkAppN (res_const.mpr hk.1) hk.2))
      fun M hM => ?_
    refine SimR.bind (targetMajorPins_sim hx _ hM) fun _ _ => ?_
    refine SimR.bind (classMajors_sim hp hpf fun k hk => h k (List.mem_cons_of_mem _ hk))
      fun Ms hMs => Sim.pure ⟨by simp [hMs.1], fun M' hM' => ?_⟩
    rcases List.mem_cons.mp hM' with rfl | hM'
    · exact hM
    · exact hMs.2 M' hM'

omit hx in
theorem classKeyOf_sc (nP : Nat) {params : List Expr} (hp : ScAll N params) {k k' : ClassKey}
    (hk : ScClassKey N k) (h : classKeyOf (m := CheckM) nP params k = .ok k') : ScClassKey N k' := by
  unfold classKeyOf at h
  dsimp only at h
  split at h
  · cases h
    exact ⟨hk.1, scAll_map.mpr fun d hd => sc_canonParams hp (hk.2 d hd)⟩
  · exact nomatch h

omit hx in
theorem mapM_length {α β : Type} {f : α → CheckM β} : ∀ {l : List α} {r : List β},
    l.mapM f = .ok r → r.length = l.length
  | [], r, h => by cases h; rfl
  | a :: l, r, h => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | error e => rw [ha] at h; exact nomatch h
    | ok b =>
      cases hl : l.mapM f with
      | error e => rw [ha, hl] at h; exact nomatch h
      | ok bs => rw [ha, hl] at h; cases h; simp [mapM_length hl]

/-- **The classes the stream's recursors eliminate.** -/
theorem checkBlockClasses_sim {p : BlockShape} (hp : ∀ ms ∈ p.members, ScMember N ms)
    (hr : ∀ rc ∈ p.recs, ScRec N rc) {params : List Expr} (hpf : ScAll N params) :
    Sim (fun q => classRead p.nP (classNPcOf p (mkFEnv env₁)) p.recs = some q.1 ∧
        q.2.length = q.1.classes.length ∧ ∀ M ∈ q.2, ScMajor N M)
      (checkBlockClasses (pureOps (.verified lim)) (mkFEnv env₂) p params)
      (checkBlockClasses (pureOps (.verified lim)) (mkFEnv env₁) p params) := by
  have hc := classRead_ext (fun I hI => classNPcOf_ext hx p hI) p.nP hr
  unfold checkBlockClasses
  rw [hc.1]
  refine SimR.bind Sim.unwrap fun rd hrd => ?_
  refine SimR.bind (P := fun ks => ks.length = rd.classes.length ∧ ∀ k ∈ ks, ScClassKey N k) ?_
    fun keys hk => ?_
  · refine Sim.self fun ks hks => ⟨mapM_length hks, ?_⟩
    have := Sim.mapM (P := ScClassKey N) (f₂ := classKeyOf (m := CheckM) p.nP params)
      (f₁ := classKeyOf (m := CheckM) p.nP params) (l := rd.classes)
      fun k hkm => Sim.self fun k' h => classKeyOf_sc _ hpf (hc.2 rd hrd k hkm) h
    rw [hks] at this
    exact this.2
  · refine SimR.bind (classMajors_sim hx hp hpf hk.2) fun Ms hMs => ?_
    sim
    exact Sim.pure ⟨hrd, hMs.1.trans hk.1, hMs.2⟩

end

end ConLeche.Verify
