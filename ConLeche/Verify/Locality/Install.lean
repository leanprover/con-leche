module

public import ConLeche.Verify.Locality.Sim

public section

/-!
# The block's formers and constructors, at two environments
-/

namespace ConLeche.Verify

variable {lim : Nat}

open ConLeche

variable {N : Name → Prop} {env₁ env₂ : Env}

/-- A declared constant's name and type are in `N`. -/
@[expose] def ScCV (N : Name → Prop) (cv : ConstantVal) : Prop := N cv.name ∧ Sc N cv.type

/-- Constructors with their field counts. -/
@[expose] def ScCtors (N : Name → Prop) (cs : List (ConstantVal × Nat)) : Prop :=
  ∀ c ∈ cs, ScCV N c.1

theorem ScCtors.nil : ScCtors N [] := fun _ h => nomatch h

theorem scCtors_cons {c : ConstantVal × Nat} {cs : List (ConstantVal × Nat)} :
    ScCtors N (c :: cs) ↔ ScCV N c.1 ∧ ScCtors N cs := by simp [ScCtors]

section
variable (hx : Agree N env₁ env₂)
include hx

theorem checkStructDomsAt_sim (off : Nat) {fvs doms : List Expr} (hf : ScAll N fvs)
    (hd : ScAll N doms) : ∀ n, Sim TT
      (checkStructDomsAt (pureOps (.verified lim)) env₂ off fvs doms n)
      (checkStructDomsAt (pureOps (.verified lim)) env₁ off fvs doms n)
  | 0 => Sim.unit
  | j + 1 => by
    simp only [checkStructDomsAt]
    refine SimR.bind Sim.unwrap fun a ha => SimR.bind Sim.unwrap fun b hb => ?_
    refine SimR.bind (isDefEq_sim hx _ (sc_fvarTypeD (hf.get? ha)) (hd.get? hb)) fun v _ => ?_
    sim
    exact checkStructDomsAt_sim off hf hd j

theorem checkBlockDomsAt_sim (off : Nat) {fvs doms : List Expr} (hf : ScAll N fvs)
    (hd : ScAll N doms) : ∀ n, Sim TT
      (checkBlockDomsAt (pureOps (.verified lim)) env₂ off fvs doms n)
      (checkBlockDomsAt (pureOps (.verified lim)) env₁ off fvs doms n)
  | 0 => Sim.unit
  | j + 1 => by
    simp only [checkBlockDomsAt]
    refine SimR.bind Sim.unwrap fun a ha => SimR.bind Sim.unwrap fun b hb => ?_
    refine SimR.bind (isDefEq_sim hx _ (sc_fvarTypeD (hf.get? ha)) (hd.get? hb)) fun v _ => ?_
    sim
    exact checkBlockDomsAt_sim off hf hd j

theorem checkStructFieldSortsI_sim (isProp large : Bool) (s : Level) (nP : Nat) {fvs : List Expr}
    (idx : List Expr) (hf : ScAll N fvs) : ∀ n, Sim TT
      (checkStructFieldSortsI (pureOps (.verified lim)) env₂ isProp large s nP fvs idx n)
      (checkStructFieldSortsI (pureOps (.verified lim)) env₁ isProp large s nP fvs idx n)
  | 0 => Sim.unit
  | j + 1 => by
    simp only [checkStructFieldSortsI]
    refine SimR.bind Sim.unwrap fun a ha => ?_
    refine SimR.bind (inferType_sim hx _ (sc_fvarTypeD (hf.get? ha))) fun t ht => ?_
    refine SimR.bind (ensureSort_sim hx _ ht) fun u _ => ?_
    sim
    all_goals exact checkStructFieldSortsI_sim isProp large s nP idx hf j

theorem checkStructProjTable_sim {t : ProjTable} (hn : N t.structName)
    (hb : ScAll N t.bodies.toList) :
    Sim TT (checkStructProjTable (m := CheckM) t env₂) (checkStructProjTable t env₁) := by
  unfold checkStructProjTable
  have hr : (t.bodies.all fun b => !b.hasFvar && b.allLevelParamsDefined t.levelParams &&
        b.constsResolve env₂ && b.looseBVarsBounded (t.numParams + 1)) =
      t.bodies.all fun b => !b.hasFvar && b.allLevelParamsDefined t.levelParams &&
        b.constsResolve env₁ && b.looseBVarsBounded (t.numParams + 1) := by
    rw [← Array.all_toList, ← Array.all_toList]
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    exact forall₂_congr fun b hm => by rw [constsResolve_ext hx (hb b hm)]
  rw [hr, hx.find hn, hx.table hn]
  sim

theorem checkSumCtor_sim {env₀₁ env₀₂ : Env} (hx₀ : Agree N env₀₁ env₀₂) (T : Name) (lps : List Name)
    (nP nIdx : Nat) (s : Level) (isProp large : Bool) {cvC : ConstantVal} (nF : Nat)
    {cvT : ConstantVal} (hC : ScCV N cvC) (hT : Sc N cvT.type) :
    Sim TT (checkSumCtor (pureOps (.verified lim)) env₀₂ env₂ T lps nP nIdx s isProp large cvC nF cvT)
      (checkSumCtor (pureOps (.verified lim)) env₀₁ env₁ T lps nP nIdx s isProp large cvC nF cvT) := by
  unfold checkSumCtor
  refine SimR.bind (checkConstantVal_sim hx _ _ _ hC.1 hC.2) fun _ _ => ?_
  refine SimR.bind Sim.unwrap fun q _ => ?_
  sim
  rename_i _ cq hcq tq htq
  have ⟨hcf, hcb⟩ := sc_openPis hC.2 hcq
  have ⟨htf, _⟩ := sc_openPis hT htq
  refine SimR.bind (checkStructDomsAt_sim hx 0 hcf
    (scAll_map.mpr fun a ha => sc_fvarTypeD (htf a ha)) nP) fun _ _ => ?_
  refine SimR.bind Sim.unwrap fun xq hxq => ?_
  have ⟨hxf, hxb⟩ := sc_openPis hcb hxq
  have h1 : (xq.1.all fun x => x.fvarTypeD.constsResolve env₀₂) =
      xq.1.all fun x => x.fvarTypeD.constsResolve env₀₁ := by
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    exact forall₂_congr fun a ha => by rw [constsResolve_ext hx₀ (sc_fvarTypeD (hxf a ha))]
  have h2 : ((xq.2.getAppArgs.drop nP).all fun e => e.constsResolve env₀₂) =
      (xq.2.getAppArgs.drop nP).all fun e => e.constsResolve env₀₁ := by
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    exact forall₂_congr fun a ha => by
      rw [constsResolve_ext hx₀ (ScAll.drop (res_getAppArgs hxb) nP a ha)]
  rw [h1, h2]
  sim
  exact checkStructFieldSortsI_sim hx _ _ _ _ _ hxf _

theorem checkSumCtors_sim {env₀₁ env₀₂ : Env} (hx₀ : Agree N env₀₁ env₀₂) (T : Name) (lps : List Name)
    (nP nIdx : Nat) (s : Level) (isProp large : Bool) {cvT : ConstantVal} (hT : Sc N cvT.type) :
    ∀ {cs : List (ConstantVal × Nat)}, ScCtors N cs →
    Sim TT (checkSumCtors (pureOps (.verified lim)) env₀₂ env₂ T lps nP nIdx s isProp large cvT cs)
      (checkSumCtors (pureOps (.verified lim)) env₀₁ env₁ T lps nP nIdx s isProp large cvT cs)
  | [], _ => Sim.unit
  | c :: cs, h => by
    have ⟨hc, hcs⟩ := scCtors_cons.mp h
    exact SimR.bind (checkSumCtor_sim hx hx₀ T lps nP nIdx s isProp large c.2 hc hT) fun _ _ =>
      checkSumCtors_sim hx₀ T lps nP nIdx s isProp large hT hcs

/-- A member of the block: its former, as declared and as checked, and its constructors. -/
@[expose] def ScMember (N : Name → Prop) (ms : MemberShape) : Prop :=
  ScCV N ms.cvT ∧ ScCV N ms.declared ∧ ScCtors N ms.ctors

omit hx in
theorem checkSumTele_type {n : Nat} {cv : ConstantVal} {q : ConstantVal × Level}
    (h : checkSumTele (m := CheckM) n cv = .ok q) : q.1 = cv := by
  unfold checkSumTele at h
  split at h
  · cases h; rfl
  · exact nomatch h

theorem checkBlockTele_sim (nP : Nat) {ms : MemberShape} (hm : ScCV N ms.cvT) :
    Sim (fun q => ScCV N q.1) (checkBlockTele (pureOps (.verified lim)) env₂ nP ms)
      (checkBlockTele (pureOps (.verified lim)) env₁ nP ms) := by
  unfold checkBlockTele
  refine SimR.bind (checkConstantVal_sim hx _ _ _ hm.1 hm.2) fun _ _ => ?_
  refine SimR.bind (Sim.self fun a h => checkSumTele_type h) fun q hq => ?_
  sim
  exact Sim.pure (show ScCV N q.1 from hq ▸ hm)

theorem checkBlockTeles_sim (nP : Nat) : ∀ {mss : List MemberShape}, (∀ ms ∈ mss, ScCV N ms.cvT) →
    Sim (fun qs => ∀ q ∈ qs, ScCV N q.1) (checkBlockTeles (pureOps (.verified lim)) env₂ nP mss)
      (checkBlockTeles (pureOps (.verified lim)) env₁ nP mss)
  | [], _ => Sim.pure fun _ h => nomatch h
  | ms :: mss, h => by
    simp only [checkBlockTeles]
    refine SimR.bind (checkBlockTele_sim hx nP (h ms List.mem_cons_self)) fun q hq => ?_
    refine SimR.bind (checkBlockTeles_sim nP fun m hm => h m (List.mem_cons_of_mem _ hm))
      fun qs hqs => Sim.pure fun r hr => ?_
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hq
    · exact hqs r hr

theorem checkBlockAgree_sim (nP : Nat) {cv0 : ConstantVal} (h0 : ScCV N cv0) (s0 : Level) :
    ∀ {cvs : List (ConstantVal × Level)}, (∀ q ∈ cvs, ScCV N q.1) →
    Sim TT (checkBlockAgree (pureOps (.verified lim)) env₂ nP cv0 s0 cvs)
      (checkBlockAgree (pureOps (.verified lim)) env₁ nP cv0 s0 cvs)
  | [], _ => Sim.unit
  | (cv, s) :: cvs, h => by
    simp only [checkBlockAgree]
    refine SimR.bind Sim.unwrap fun q0 hq0 => SimR.bind Sim.unwrap fun q hq => ?_
    have ⟨hf0, _⟩ := sc_openPis h0.2 hq0
    have ⟨hf, _⟩ := sc_openPis (h (cv, s) List.mem_cons_self).2 hq
    sim
    refine SimR.bind (checkBlockDomsAt_sim hx 0 hf
      (scAll_map.mpr fun a ha => sc_fvarTypeD (hf0 a ha)) nP) fun _ _ => ?_
    sim
    exact checkBlockAgree_sim nP h0 s0 fun q hq => h q (List.mem_cons_of_mem _ hq)

theorem checkBlockCtors_sim {env₀₁ env₀₂ : Env} (hx₀ : Agree N env₀₁ env₀₂) (p : BlockShape) :
    ∀ {mss : List MemberShape}, (∀ ms ∈ mss, ScMember N ms) →
    Sim TT (checkBlockCtors (pureOps (.verified lim)) env₀₂ env₂ p mss)
      (checkBlockCtors (pureOps (.verified lim)) env₀₁ env₁ p mss)
  | [], _ => Sim.unit
  | ms :: mss, h => by
    have hm := h ms List.mem_cons_self
    exact SimR.bind (checkSumCtors_sim hx hx₀ _ _ _ _ _ _ _ hm.1.2 hm.2.2) fun _ _ =>
      checkBlockCtors_sim hx₀ p fun m hm => h m (List.mem_cons_of_mem _ hm)

theorem checkBlockBound_sim {p : BlockShape} (h : ∀ ms ∈ p.members, ScMember N ms) :
    Sim TT (checkBlockBound (pureOps (.verified lim)) env₂ p) (checkBlockBound (pureOps (.verified lim)) env₁ p) := by
  unfold checkBlockBound
  sim
  exact checkBlockCtors_sim hx hx _ h

theorem checkBlockIdxSorts_sim (p : BlockShape) :
    ∀ {mss : List MemberShape}, (∀ ms ∈ mss, ScMember N ms) →
    Sim TT (checkBlockIdxSorts (pureOps (.verified lim)) env₂ p mss)
      (checkBlockIdxSorts (pureOps (.verified lim)) env₁ p mss)
  | [], _ => Sim.unit
  | ms :: mss, h => by
    simp only [checkBlockIdxSorts]
    refine SimR.bind Sim.unwrap fun q hq => ?_
    have ⟨hf, _⟩ := sc_openPis (h ms List.mem_cons_self).1.2 hq
    exact SimR.bind (checkStructFieldSortsI_sim hx _ _ _ _ _ (hf.drop _) _) fun _ _ =>
      checkBlockIdxSorts_sim p fun m hm => h m (List.mem_cons_of_mem _ hm)

/-! ## A former at its telescope -/

theorem whnfTelescope_sim : ∀ (n i : Nat) {e : Expr}, Sc N e →
    Sim (fun q => ScAll N q.1) (whnfTelescope (pureOps (.verified lim)) env₂ i n e)
      (whnfTelescope (pureOps (.verified lim)) env₁ i n e)
  | 0, i, e, he => by
    simp only [whnfTelescope]
    refine SimR.bind (whnf_sim hx i he) fun w _ => ?_
    cases w <;> first | exact SimR.err | exact Sim.pure scAll_nil
  | n + 1, i, e, he => by
    simp only [whnfTelescope]
    refine SimR.bind (whnf_sim hx i he) fun w hw => ?_
    cases w <;> try exact SimR.err
    exact SimR.bind (whnfTelescope_sim n (i + 1) (res_open hw.1 hw.2)) fun q hq =>
      Sim.pure (scAll_cons.mpr ⟨hw.1, hq⟩)

theorem reducedFormer_sim {cv : ConstantVal} (h : ScCV N cv) (n : Nat) :
    Sim (ScCV N) (reducedFormer (pureOps (.verified lim)) env₂ cv n)
      (reducedFormer (pureOps (.verified lim)) env₁ cv n) := by
  unfold reducedFormer
  exact SimR.bind (whnfTelescope_sim hx n 0 h.2) fun q hq =>
    Sim.pure (show ScCV N _ from ⟨h.1, sc_closeTelescope hq res_sort⟩)

theorem familyTelescope_sim {cv : ConstantVal} (h : Sc N cv.type) (caps : IndCaps) :
    Sim (Sc N) (familyTelescope (pureOps (.verified lim)) env₂ cv caps)
      (familyTelescope (pureOps (.verified lim)) env₁ cv caps) := by
  unfold familyTelescope reducedFormer
  refine SimR.ite (fun _ => ?_) fun _ => Sim.pure h
  refine SimR.bind (P := fun c : ConstantVal => Sc N c.type) ?_ fun c hc => Sim.pure hc
  exact SimR.bind (whnfTelescope_sim hx _ 0 h) fun q hq =>
    Sim.pure (show Sc N _ from sc_closeTelescope hq res_sort)

theorem reduceMember_sim {ms : MemberShape} (h : ScMember N ms) (nP : Nat) :
    Sim (ScMember N) (reduceMember (pureOps (.verified lim)) env₂ ms nP)
      (reduceMember (pureOps (.verified lim)) env₁ ms nP) := by
  unfold reduceMember
  refine SimR.ite (fun _ => SimR.ite (fun _ => SimR.err) fun _ => ?_) fun _ => Sim.pure h
  refine SimR.bind (checkConstantVal_sim hx _ _ _ h.1.1 h.1.2) fun _ _ => ?_
  refine SimR.bind (reducedFormer_sim hx h.1 _) fun c hc => ?_
  refine SimR.bind (isDefEq_sim hx 0 h.1.2 hc.2) fun v _ => ?_
  sim
  exact Sim.pure (show ScMember N _ from ⟨hc, h.2⟩)

theorem reduceMembers_sim (nP : Nat) : ∀ {mss : List MemberShape}, (∀ ms ∈ mss, ScMember N ms) →
    Sim (fun r => ∀ ms ∈ r, ScMember N ms) (reduceMembers (pureOps (.verified lim)) env₂ nP mss)
      (reduceMembers (pureOps (.verified lim)) env₁ nP mss)
  | [], _ => Sim.pure fun _ h => nomatch h
  | ms :: mss, h => by
    simp only [reduceMembers]
    refine SimR.bind (reduceMember_sim hx (h ms List.mem_cons_self) nP) fun q hq => ?_
    refine SimR.bind (reduceMembers_sim nP fun m hm => h m (List.mem_cons_of_mem _ hm))
      fun qs hqs => Sim.pure fun r hr => ?_
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hq
    · exact hqs r hr

end

end ConLeche.Verify
