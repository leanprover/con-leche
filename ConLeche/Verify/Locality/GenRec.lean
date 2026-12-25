module

public import ConLeche.Verify.Locality.Classes
import ConLeche.Verify.CheckerF
import ConLeche.Verify.Inductives.RecStage
import ConLeche.Verify.Inductives.RunInversions
import ConLeche.Verify.Inductives.GenRecScoped

public section

/-!
# The generated recursors, at two environments

What the generator writes mentions names of `N` only, when the classes and the constructors it writes
from do (`ScGen`), so its checks run alike.
-/

namespace ConLeche.Verify

variable {lim : Nat}

open ConLeche

variable {N : Name → Prop} {env₁ env₂ : Env}

/-! ## What the generator writes -/

structure ScClassCtor (N : Name → Prop) (x : ClassCtor) : Prop where
  name : N x.cv.name
  tyD : Sc N x.tyD
  tyN : Sc N x.tyN

/-- The generator's data. -/
structure ScGen (N : Name → Prop) (g : ClassGen) : Prop where
  params : ScAll N g.params
  cls : ∀ M ∈ g.cls, ScMajor N M
  formerTys : ScAll N g.formerTys
  ctors : ∀ xs ∈ g.ctors, ∀ x ∈ xs, ScClassCtor N x
  pre : ScAll N g.pre
  bound : g.cls.length = (ClassRead.classes ⟨g.slots, []⟩).length

namespace ScGen

variable {g : ClassGen} (h : ScGen N g)
include h

theorem cls_ds (c : Nat) : ScAll N (g.cls.getD c default).ds := by
  rw [List.getD_eq_getElem?_getD]
  cases hc : g.cls[c]? with
  | none => exact scAll_nil
  | some M => exact (h.cls M (List.mem_of_getElem? hc)).ds

theorem cls_ind {c : Nat} (hc : c < g.cls.length) : N (g.cls.getD c default).ind := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]
  exact (h.cls _ (List.getElem_mem hc)).ind

omit h in
theorem slotVar (s : Nat) : Sc N (g.slotVar s) := trivial

omit h in
theorem motVar (s : Nat) : Sc N (g.motVar s) := trivial

theorem major {c d : Nat} (hc : c < g.cls.length) {q : List Expr × Expr}
    (hq : g.major c d = some q) : ScAll N q.1 ∧ Sc N q.2 := by
  simp only [ClassGen.major, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at hq
  obtain ⟨ty, hty, ⟨ifs, b⟩, hop, rfl⟩ := hq
  have hds := h.cls_ds c
  have hifs := (sc_openPis (sc_instPisWith hds (h.formerTys.getD c) hty) hop).1
  exact ⟨hifs, res_mkAppN (res_const.mpr (h.cls_ind hc)) (scAll_append.mpr ⟨hds, hifs⟩)⟩

omit h in
theorem binders {l : List Expr} (hl : ScAll N l) : ScAll N (l.map g.binder) :=
  scAll_map.mpr fun e he => sc_fvarTypeD (hl e he)

theorem motiveTy {c d : Nat} (hc : c < g.cls.length) {t : Expr} (ht : g.motiveTy c d = some t) :
    Sc N t := by
  simp only [ClassGen.motiveTy, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at ht
  obtain ⟨q, hq, rfl⟩ := ht
  have := h.major hc hq
  exact sc_closeTelescope (binders (g := g) this.1) ⟨this.2, trivial⟩

omit h in
theorem ihParts {t tele : Nat} {w : Expr} {d : Nat} (hw : Sc N w) {q : List Expr × List Expr}
    (hq : g.ihParts t tele w d = some q) : ScAll N q.1 ∧ ScAll N q.2 := by
  simp only [ClassGen.ihParts, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at hq
  obtain ⟨⟨xs, leaf⟩, hop, rfl⟩ := hq
  have := sc_openPis hw hop
  exact ⟨this.1, ScAll.drop (res_getAppArgs this.2) _⟩

theorem minorTy {c d : Nat} {x : ClassCtor} (hx : ScClassCtor N x) {t : Expr}
    (ht : g.minorTy c x d = some t) : Sc N t := by
  simp only [ClassGen.minorTy, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at ht
  obtain ⟨⟨fvs, res⟩, hop, ws, hws, ihs, hihs, rfl⟩ := ht
  have ⟨hf, hr⟩ := sc_openPis hx.tyD hop
  have hw := sc_piDomsWith hf hx.tyN hws
  refine sc_closeTelescope (scAll_append.mpr ⟨binders (g := g) hf, fun e he => ?_⟩)
    (res_mkAppN (motVar _) (scAll_append.mpr ⟨ScAll.drop (res_getAppArgs hr) _,
      scAll_cons.mpr ⟨res_mkAppN (res_const.mpr hx.name) (scAll_append.mpr ⟨h.cls_ds c, hf⟩),
        scAll_nil⟩⟩))
  obtain ⟨l, -, hl⟩ := mem_mapM_some hihs e he
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at hl
  obtain ⟨⟨xs, idx⟩, hq, rfl⟩ := hl
  have ⟨hxs, hidx⟩ := ihParts (g := g) (hw.getD _) hq
  exact sc_closeTelescope (binders (g := g) hxs) (res_mkAppN (motVar _) (scAll_append.mpr ⟨hidx,
    scAll_cons.mpr ⟨res_mkAppN (hf.getD _) hxs, scAll_nil⟩⟩))

omit h in
theorem motives_before {slots : List ClassSlot} {s : Nat} {k : ClassKey}
    (hs : slots.getD s default = .motive k) (hlt : s < slots.length) :
    ((List.range s).filter fun s' =>
      match slots.getD s' default with | .motive _ => true | _ => false).length <
      (ClassRead.classes ⟨slots, []⟩).length := by
  rw [← ClassRead.motPosOf_length]
  have hsp : slots = slots.take s ++ slots.drop s := (List.take_append_drop s slots).symm
  have hd : slots.drop s = slots[s] :: slots.drop (s + 1) := List.drop_eq_getElem_cons hlt
  have hs' : slots[s] = .motive k := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt] at hs; exact hs
  have h1 : ((List.range s).filter fun s' =>
      match slots.getD s' default with | .motive _ => true | _ => false) =
      ClassRead.motPosOf (slots.take s) := by
    unfold ClassRead.motPosOf
    rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt)]
    refine List.filter_congr fun x hx => ?_
    have hx := List.mem_range.mp hx
    rw [List.getElem?_take_of_lt hx, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (Nat.lt_trans hx hlt), Option.getD_some]
    cases slots[x] <;> rfl
  refine Nat.lt_of_le_of_lt (Nat.le_of_eq (congrArg List.length h1)) ?_
  conv => rhs; rw [hsp, hd, hs']
  rw [show ClassSlot.motive k :: slots.drop (s + 1) = [.motive k] ++ slots.drop (s + 1) from rfl,
    ClassRead.motPosOf_append, ClassRead.motPosOf_append]
  simp [ClassRead.motPosOf]

theorem ctorsAt (c : Nat) : ∀ x ∈ g.ctors.getD c [], ScClassCtor N x := by
  intro x hx
  rw [List.getD_eq_getElem?_getD] at hx
  cases hc : g.ctors[c]? with
  | none => rw [hc] at hx; exact nomatch hx
  | some xs => rw [hc] at hx; exact h.ctors xs (List.mem_of_getElem? hc) x hx

theorem prefixBinders {bs : List Expr} (hb : g.prefixBinders = some bs) : ScAll N bs := by
  simp only [ClassGen.prefixBinders, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at hb
  obtain ⟨sb, hsb, rfl⟩ := hb
  refine scAll_append.mpr ⟨binders (g := g) h.params, fun e he => ?_⟩
  obtain ⟨s, hs, hl⟩ := mem_mapM_some hsb e he
  have hlt := List.mem_range.mp hs
  split at hl
  · rename_i k hk
    exact h.motiveTy (h.bound ▸ motives_before hk hlt) hl
  · simp only [Option.bind_eq_some_iff] at hl
    obtain ⟨x, hf, hl⟩ := hl
    exact h.minorTy (h.ctorsAt _ x (List.mem_of_find?_eq_some hf)) hl

theorem recTy {c : Nat} (hc : c < g.cls.length) {t : Expr} (ht : classGenRecTy g c = some t) :
    Sc N t := by
  simp only [classGenRecTy, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at ht
  obtain ⟨⟨ifs, maj⟩, hq, rfl⟩ := ht
  have ⟨hi, hm⟩ := h.major hc hq
  exact sc_closeTelescope (scAll_append.mpr ⟨scAll_append.mpr ⟨h.pre, binders (g := g) hi⟩,
    scAll_cons.mpr ⟨hm, scAll_nil⟩⟩) (res_mkAppN (motVar _) (scAll_append.mpr ⟨hi,
      scAll_cons.mpr ⟨hm, scAll_nil⟩⟩))

omit h in
theorem mem_filterMapM {α β : Type} {f : α → Option (Option β)} : ∀ {l : List α} {r : List β},
    l.filterMapM f = some r → ∀ b ∈ r, ∃ a ∈ l, f a = some (some b)
  | [], r, h, b, hb => by simp at h; subst h; exact nomatch hb
  | a :: l, r, h, b, hb => by
    simp only [List.filterMapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨c, hc, h⟩ := h
    cases c with
    | none =>
      obtain ⟨a', ha', h'⟩ := mem_filterMapM h b hb
      exact ⟨a', List.mem_cons_of_mem _ ha', h'⟩
    | some c =>
      simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨cs, hcs, rfl⟩ := h
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨a, List.mem_cons_self, hc⟩
      · obtain ⟨a', ha', h'⟩ := mem_filterMapM hcs b hb
        exact ⟨a', List.mem_cons_of_mem _ ha', h'⟩

theorem rule {recOf : Nat → Option Name} (hr : ∀ t n, recOf t = some n → N n) {ls : List Level}
    {c : Nat} {x : ClassCtor} (hx : ScClassCtor N x) {t : Expr}
    (ht : classGenRule g recOf ls c x = some t) : Sc N t := by
  simp only [classGenRule, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at ht
  obtain ⟨⟨s, _⟩, -, ⟨fvs, _⟩, hop, ws, hws, ihs, hihs, rfl⟩ := ht
  have hf := (sc_openPis hx.tyD hop).1
  have hw := sc_piDomsWith hf hx.tyN hws
  have hpv : ScAll N ((List.range g.pre.length).map fun i =>
      if i < g.nP then g.params.getD i default else g.slotVar (i - g.nP)) :=
    scAll_map.mpr fun i _ => by
      split
      · exact h.params.getD i
      · exact slotVar _
  refine sc_closeLams (scAll_append.mpr ⟨h.pre, binders (g := g) hf⟩) (res_mkAppN (slotVar _)
    (scAll_append.mpr ⟨hf, fun e he => ?_⟩))
  obtain ⟨i, -, hl⟩ := mem_filterMapM hihs e he
  split at hl
  · exact nomatch hl
  · simp only [Option.bind_eq_some_iff, Option.some.injEq] at hl
    obtain ⟨⟨xs, idx⟩, hq, r, hrec, rfl⟩ := hl
    have ⟨hxs, hidx⟩ := ihParts (g := g) (hw.getD _) hq
    exact sc_closeLams (binders (g := g) hxs) (res_mkAppN (res_const.mpr (hr _ _ hrec))
      (scAll_append.mpr ⟨scAll_append.mpr ⟨hpv, hidx⟩,
        scAll_cons.mpr ⟨res_mkAppN (hf.getD _) hxs, scAll_nil⟩⟩))

end ScGen

/-! ## The classes' matches -/

section
variable (hx : Agree N env₁ env₂)
include hx

theorem targetParamsDefEq_sim (d : Nat) {absM : Expr → Expr} (ha : ∀ e, Sc N e → Sc N (absM e))
    {pfvs : List Expr} (hp : ScAll N pfvs) : ∀ {as bs : List Expr}, ScAll N as → ScAll N bs →
    Sim TT (targetParamsDefEq (pureOps (.verified lim)) env₂ d absM pfvs as bs)
      (targetParamsDefEq (pureOps (.verified lim)) env₁ d absM pfvs as bs)
  | [], [], _, _ => by simp only [targetParamsDefEq]; exact Sim.pure trivial
  | [], _ :: _, _, _ => by simp only [targetParamsDefEq]; exact Sim.pure trivial
  | _ :: _, [], _, _ => by simp only [targetParamsDefEq]; exact Sim.pure trivial
  | a :: as, b :: bs, h, h' => by
    have ⟨h1, h2⟩ := scAll_cons.mp h
    have ⟨h1', h2'⟩ := scAll_cons.mp h'
    have ca := ha _ (sc_canonParams hp h1)
    have cb := ha _ (sc_canonParams hp h1')
    simp only [targetParamsDefEq]
    refine SimR.ite (fun _ => ?_) fun _ => Sim.pure trivial
    refine SimR.ite (fun _ => targetParamsDefEq_sim d ha hp h2 h2') fun _ => ?_
    refine SimR.bind (inferType_sim hx d ca) fun _ _ => ?_
    refine SimR.bind (inferType_sim hx d cb) fun _ _ => ?_
    refine SimR.bind (isDefEq_sim hx d ca cb) fun v _ => ?_
    exact SimR.ite (fun _ => targetParamsDefEq_sim d ha hp h2 h2') fun _ => Sim.pure trivial

theorem targetClassMatch_sim (p : BlockShape) {tys pfvs ds eds : List Expr} (ht : ScAll N tys)
    (hp : ScAll N pfvs) (us : List Level) (hd : ScAll N ds) (ls : List Level) (he : ScAll N eds) :
    Sim TT (targetClassMatch (pureOps (.verified lim)) env₂ p tys pfvs us ds ls eds)
      (targetClassMatch (pureOps (.verified lim)) env₁ p tys pfvs us ds ls eds) := by
  unfold targetClassMatch
  split
  · exact targetParamsDefEq_sim hx _ (fun _ h => sc_targetAbs (sc_targetHoles ht _) h) hp hd he
  · exact Sim.pure trivial

theorem targetMajorNfs_sim (p : BlockShape) {tys pfvs ds : List Expr} (ht : ScAll N tys)
    (hp : ScAll N pfvs) (us : List Level) (hd : ScAll N ds) (cs : List (ConstantVal × Nat)) :
    ∀ {es : List NestCtorNf}, (∀ e ∈ es, ScNf N e) →
    Sim (fun r => ∀ e ∈ r, ScNf N e) (targetMajorNfs (pureOps (.verified lim)) env₂ p tys pfvs us ds cs es)
      (targetMajorNfs (pureOps (.verified lim)) env₁ p tys pfvs us ds cs es)
  | [], _ => Sim.pure fun _ h => nomatch h
  | e :: es, h => by
    have h1 := h e List.mem_cons_self
    simp only [targetMajorNfs]
    refine SimR.bind (targetMajorNfs_sim p ht hp us hd cs fun e he => h e (List.mem_cons_of_mem _ he))
      fun r hr => ?_
    refine SimR.ite (fun _ => ?_) fun _ => Sim.pure hr
    refine SimR.bind (targetClassMatch_sim hx p ht hp us hd e.lvls h1.1) fun v _ => ?_
    refine SimR.ite (fun _ => Sim.pure fun e' he' => ?_) fun _ => Sim.pure hr
    rcases List.mem_cons.mp he' with rfl | he'
    · exact h1
    · exact hr e' he'

theorem classesNfs_sim (p : BlockShape) {tys : List Expr} (ht : ScAll N tys)
    {tbl : List NestCtorNf} (hb : ∀ e ∈ tbl, ScNf N e) : ∀ {Ms : List TargetMajor},
    (∀ M ∈ Ms, ScMajor N M) →
    Sim (fun r => r.length = Ms.length ∧ ∀ M ∈ r, ScMajor N M)
      (classesNfs (pureOps (.verified lim)) env₂ p tys tbl Ms)
      (classesNfs (pureOps (.verified lim)) env₁ p tys tbl Ms)
  | [], _ => Sim.pure ⟨rfl, fun _ h => nomatch h⟩
  | M :: Ms, h => by
    have hM := h M List.mem_cons_self
    simp only [classesNfs]
    refine SimR.bind (targetMajorNfs_sim hx p ht hM.pfvs _ hM.ds _ hb) fun es hes => ?_
    refine SimR.bind (classesNfs_sim p ht hb fun M hM => h M (List.mem_cons_of_mem _ hM))
      fun r hr => Sim.pure ⟨by simp [hr.1], fun M' hM' => ?_⟩
    rcases List.mem_cons.mp hM' with rfl | hM'
    · exact ⟨hM.ind, hM.ds, hM.ctors, hes, hM.pfvs⟩
    · exact hr.2 M' hM'

theorem targetK53_sim (p : BlockShape) {tys : List Expr} (ht : ScAll N tys) {Mc : TargetMajor}
    (hd : ScAll N Mc.ds) (hp : ScAll N Mc.pfvs) (tele : List Expr) (dom : Expr) {f : Expr}
    (hf : Sc N f) :
    Sim TT (targetK53 (pureOps (.verified lim)) env₂ p tys Mc tele dom f)
      (targetK53 (pureOps (.verified lim)) env₁ p tys Mc tele dom f) := by
  unfold targetK53
  split
  · exact Sim.pure trivial
  · rename_i q hq
    refine SimR.ite (fun _ => Sim.pure trivial) fun _ => ?_
    split
    · refine SimR.ite (fun _ => ?_) fun _ => Sim.pure trivial
      exact targetClassMatch_sim hx p ht hp _ hd _ (ScAll.take (res_getAppArgs (sc_stripPis hf hq).2) _)
    · exact Sim.pure trivial

theorem classNodesAgree_sim (p : BlockShape) {tys : List Expr} (ht : ScAll N tys) {Mc : TargetMajor}
    (hd : ScAll N Mc.ds) (hp : ScAll N Mc.pfvs) (tele : List Expr) (leaf : Expr) {fvs : List Expr}
    (hf : ScAll N fvs) (i : Nat) (ctor : Name) : ∀ {es : List NestCtorNf}, (∀ e ∈ es, ScNf N e) →
    Sim TT (classNodesAgree (pureOps (.verified lim)) env₂ p tys Mc tele leaf fvs i ctor es)
      (classNodesAgree (pureOps (.verified lim)) env₁ p tys Mc tele leaf fvs i ctor es)
  | [], _ => Sim.unit
  | e :: es, h => by
    simp only [classNodesAgree]
    split
    · rename_i f hfe
      have hsc : Sc N f := by
        cases hw : targetPiDomsWith fvs e.ty with
        | none => rw [hw] at hfe; exact nomatch hfe
        | some ws =>
          rw [hw] at hfe
          exact (sc_piDomsWith hf (h e List.mem_cons_self).2 hw).get? hfe
      refine SimR.bind (targetK53_sim hx p ht hd hp tele leaf hsc) fun v _ => ?_
      sim
      exact classNodesAgree_sim p ht hd hp tele leaf hf i ctor fun e he =>
        h e (List.mem_cons_of_mem _ he)
    · exact SimR.err

theorem classFieldsAgree_sim (p : BlockShape) {tys : List Expr} (ht : ScAll N tys)
    {Ms : List TargetMajor} (hM : ∀ M ∈ Ms, ScMajor N M) {fvs : List Expr} (hf : ScAll N fvs)
    (ctor : Name) {E : List NestCtorNf} (hE : ∀ e ∈ E, ScNf N e) : ∀ (i : Nat) (ks : List ClassField),
    Sim TT (classFieldsAgree (pureOps (.verified lim)) env₂ p tys Ms fvs ctor E i ks)
      (classFieldsAgree (pureOps (.verified lim)) env₁ p tys Ms fvs ctor E i ks)
  | _, [] => Sim.unit
  | i, .ordinary :: ks => classFieldsAgree_sim p ht hM hf ctor hE (i + 1) ks
  | i, .recursive t tele :: ks => by
    have hMt : ScAll N (Ms.getD t default).ds ∧ ScAll N (Ms.getD t default).pfvs := by
      rw [List.getD_eq_getElem?_getD]
      cases hc : Ms[t]? with
      | none => exact ⟨scAll_nil, scAll_nil⟩
      | some M => exact ⟨(hM M (List.mem_of_getElem? hc)).ds, (hM M (List.mem_of_getElem? hc)).pfvs⟩
    simp only [classFieldsAgree]
    sim
    exact SimR.bind (classNodesAgree_sim hx p ht hMt.1 hMt.2 _ _ hf i ctor hE) fun _ _ =>
      classFieldsAgree_sim p ht hM hf ctor hE (i + 1) ks

/-! ## The constructors of the classes -/

theorem classCtorOf_sim (p : BlockShape) {tys : List Expr} (ht : ScAll N tys) (rd : ClassRead)
    {Ms : List TargetMajor} (hM : ∀ M ∈ Ms, ScMajor N M) (c : Nat) {ctor : ConstantVal × Nat}
    (hc : ScCV N ctor.1) :
    Sim (ScClassCtor N) (classCtorOf (pureOps (.verified lim)) env₂ p tys rd Ms c ctor)
      (classCtorOf (pureOps (.verified lim)) env₁ p tys rd Ms c ctor) := by
  have hMc : ScAll N (Ms.getD c default).ds ∧ ∀ e ∈ (Ms.getD c default).nfs, ScNf N e := by
    rw [List.getD_eq_getElem?_getD]
    cases hc : Ms[c]? with
    | none => exact ⟨scAll_nil, fun _ h => nomatch h⟩
    | some M => exact ⟨(hM M (List.mem_of_getElem? hc)).ds, (hM M (List.mem_of_getElem? hc)).nfs⟩
  have hE : ∀ e ∈ (Ms.getD c default).nfs.filter (·.ctor == ctor.1.name), ScNf N e :=
    fun e he => hMc.2 e (List.mem_filter.mp he).1
  unfold classCtorOf
  dsimp only
  refine SimR.bind Sim.unwrap fun e0 he0 => ?_
  have h0 := hE e0 (List.mem_of_mem_head? he0)
  refine SimR.bind (P := TT) (Sim.self fun _ _ => trivial) fun q _ => ?_
  refine SimR.bind Sim.unwrap fun fq hfq => ?_
  have hf := (sc_openPis h0.2 hfq).1
  refine SimR.bind (P := TT) (Sim.self fun _ _ => trivial) fun kinds _ => ?_
  refine SimR.bind (classFieldsAgree_sim hx p ht hM hf _ hE 0 kinds) fun _ _ => ?_
  refine SimR.bind Sim.unwrap fun tyD htyD => ?_
  refine Sim.pure (show ScClassCtor N _ from ⟨hc.1, sc_instPisWith hMc.1 ?_ htyD, h0.2⟩)
  unfold targetCtorAt
  split
  · exact hc.2
  · exact res_inst _ _ hc.2

theorem classCtorsOf_sim (p : BlockShape) {tys : List Expr} (ht : ScAll N tys) (rd : ClassRead)
    {Ms : List TargetMajor} (hM : ∀ M ∈ Ms, ScMajor N M) (c : Nat) :
    ∀ {cs : List (ConstantVal × Nat)}, ScCtors N cs →
    Sim (fun r => ∀ x ∈ r, ScClassCtor N x) (classCtorsOf (pureOps (.verified lim)) env₂ p tys rd Ms c cs)
      (classCtorsOf (pureOps (.verified lim)) env₁ p tys rd Ms c cs)
  | [], _ => Sim.pure fun _ h => nomatch h
  | a :: cs, h => by
    have ⟨ha, hcs⟩ := scCtors_cons.mp h
    simp only [classCtorsOf]
    refine SimR.bind (classCtorOf_sim hx p ht rd hM c ha) fun x hx' => ?_
    refine SimR.bind (classCtorsOf_sim p ht rd hM c hcs) fun r hr => Sim.pure fun y hy => ?_
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx'
    · exact hr y hy

theorem classesCtors_sim (p : BlockShape) {tys : List Expr} (ht : ScAll N tys) (rd : ClassRead)
    {Ms : List TargetMajor} (hM : ∀ M ∈ Ms, ScMajor N M) : ∀ (c : Nat) {Ms' : List TargetMajor},
    (∀ M ∈ Ms', ScMajor N M) →
    Sim (fun r => ∀ xs ∈ r, ∀ x ∈ xs, ScClassCtor N x)
      (classesCtors (pureOps (.verified lim)) env₂ p tys rd Ms c Ms')
      (classesCtors (pureOps (.verified lim)) env₁ p tys rd Ms c Ms')
  | _, [], _ => Sim.pure fun _ h => nomatch h
  | c, M :: Ms', h => by
    simp only [classesCtors]
    refine SimR.bind (classCtorsOf_sim hx p ht rd hM c (h M List.mem_cons_self).ctors) fun x hx' => ?_
    refine SimR.bind (classesCtors_sim p ht rd hM (c + 1) fun M hM => h M (List.mem_cons_of_mem _ hM))
      fun r hr => Sim.pure fun y hy => ?_
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx'
    · exact hr y hy

theorem classFormerTy_sim {fs : List ConstantVal} (hfs : ∀ cv ∈ fs, Sc N cv.type) {M : TargetMajor}
    (hM : ScMajor N M) :
    Sim (Sc N) (classFormerTy (pureOps (.verified lim)) (mkFEnv env₂) fs M)
      (classFormerTy (pureOps (.verified lim)) (mkFEnv env₁) fs M) := by
  unfold classFormerTy
  split
  · rename_i t _
    refine Sim.pure ?_
    rw [List.getD_eq_getElem?_getD]
    cases ht : fs[t]? with
    | none => exact trivial
    | some cv => exact hfs cv (List.mem_of_getElem? ht)
  · rw [mkFEnv_find?, mkFEnv_find?, hx.find hM.ind]
    cases hf : env₁.find? M.ind with
    | none => exact SimR.err
    | some ci =>
      cases ci <;> try exact SimR.err
      exact SimR.bind (familyTelescope_sim hx (hx.type hM.ind hf) _) fun ty hty =>
        Sim.pure (res_inst _ _ hty)

/-! ## The recursors' types and rules -/

theorem classConstOk_sim {cv : ConstantVal} (h : ScCV N cv) :
    Sim TT (classConstOk (pureOps (.verified lim)) (mkFEnv env₂) cv)
      (classConstOk (pureOps (.verified lim)) (mkFEnv env₁) cv) := by
  unfold classConstOk
  simp only [constsResolveF_eq, mkFEnv_find?, hx.find h.1, constsResolve_ext hx h.2, mkFEnv_env]
  sim
  refine SimR.bind (inferType_sim hx 0 h.2) fun s hs => ?_
  exact SimR.bind (ensureSort_sim hx 0 hs) fun _ _ => Sim.unit

theorem classRecTyOk_sim {g : ClassGen} (hg : ScGen N g) (k : Nat) {rc : RecShape}
    (hrc : ScRec N rc) {cvRi : ConstantVal} (hi : Sc N cvRi.type) {c : Nat}
    (hc : c < g.cls.length) :
    Sim (ScCV N) (classRecTyOk (pureOps (.verified lim)) (mkFEnv env₂) g k rc cvRi c)
      (classRecTyOk (pureOps (.verified lim)) (mkFEnv env₁) g k rc cvRi c) := by
  unfold classRecTyOk classRecTyCheck
  sim
  rename_i gty hgty
  have hcv : ScCV N { rc.cvR with type := gty } := ⟨hrc.1.1, hg.recTy hc hgty⟩
  refine SimR.bind (P := TT) ?_ fun _ _ => Sim.pure hcv
  refine SimR.bind (classConstOk_sim hx hcv) fun _ _ => ?_
  refine SimR.bind (isDefEq_sim hx 0 hi hcv.2) fun v _ => ?_
  sim

theorem classRecTysOk_sim {g : ClassGen} (hg : ScGen N g) (k : Nat) : ∀ {rcs : List RecShape}
    {cvs : List ConstantVal} {cs : List Nat}, (∀ rc ∈ rcs, ScRec N rc) → (∀ cv ∈ cvs, Sc N cv.type) →
    (∀ c ∈ cs, c < g.cls.length) →
    Sim (fun r => ∀ cv ∈ r, ScCV N cv) (classRecTysOk (pureOps (.verified lim)) (mkFEnv env₂) g k rcs cvs cs)
      (classRecTysOk (pureOps (.verified lim)) (mkFEnv env₁) g k rcs cvs cs)
  | [], _, _, _, _, _ => by simp only [classRecTysOk]; exact Sim.pure fun _ h => nomatch h
  | _ :: _, [], _, _, _, _ => by simp only [classRecTysOk]; exact SimR.err
  | _ :: _, _ :: _, [], _, _, _ => by simp only [classRecTysOk]; exact SimR.err
  | rc :: rcs, cv :: cvs, c :: cs, h1, h2, h3 => by
    simp only [classRecTysOk]
    refine SimR.bind (classRecTyOk_sim hx hg k (h1 rc List.mem_cons_self)
      (h2 cv List.mem_cons_self) (h3 c List.mem_cons_self)) fun x hx' => ?_
    refine SimR.bind (classRecTysOk_sim hg k (fun a h => h1 a (List.mem_cons_of_mem _ h))
      (fun a h => h2 a (List.mem_cons_of_mem _ h)) fun a h => h3 a (List.mem_cons_of_mem _ h))
      fun r hr => Sim.pure fun y hy => ?_
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx'
    · exact hr y hy

omit hx in
/-- The recursors without their rules, installed on both sides. -/
theorem Agree.consBlockRecsBare (p : BlockShape) : ∀ (m : Nat) {cvs : List (ConstantVal × Nat)}
    {env₁ env₂ : Env}, Agree N env₁ env₂ → (∀ q ∈ cvs, Sc N q.1.type) →
    Agree N (consBlockRecsBare p m cvs env₁) (consBlockRecsBare p m cvs env₂)
  | _, [], _, _, h, _ => h
  | m, q :: _, _, _, h, hc =>
    Agree.consBlockRecsBare p (m + 1)
      (h.cons ⟨hc q List.mem_cons_self, fun _ hr => nomatch hr⟩)
      fun r hr => hc r (List.mem_cons_of_mem _ hr)

theorem classRuleOk_sim {envR₁ envR₂ : Env} (hR : Agree N envR₁ envR₂) (cvR : ConstantVal) (n : Nat)
    {gen : Expr} (hg : Sc N gen) :
    Sim (Sc N) (classRuleOk (pureOps (.verified lim)) (mkFEnv env₂) (mkFEnv envR₂) cvR n gen)
      (classRuleOk (pureOps (.verified lim)) (mkFEnv env₁) (mkFEnv envR₁) cvR n gen) := by
  unfold classRuleOk classRuleCheck
  simp only [constsResolveF_eq, constsResolve_ext hR hg, mkFEnv_env]
  refine SimR.bind (P := TT) ?_ fun _ _ => Sim.pure hg
  sim
  refine SimR.bind (inferType_sim hR 0 hg) fun _ _ => ?_
  refine SimR.bind Sim.unwrap fun q hq => ?_
  have hd := (sc_stripLams hg hq).1
  have : (q.1.all fun b => b.constsResolve env₂) = q.1.all fun b => b.constsResolve env₁ := by
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    exact forall₂_congr fun b hb => by rw [constsResolve_ext hx (hd b hb)]
  rw [this]
  sim

theorem classRulesOk_sim {envR₁ envR₂ : Env} (hR : Agree N envR₁ envR₂) {g : ClassGen}
    (hg : ScGen N g) {recOf : Nat → Option Name} (hr : ∀ t n, recOf t = some n → N n)
    (cvR : ConstantVal) (c : Nat) : ∀ {xs : List ClassCtor}, (∀ x ∈ xs, ScClassCtor N x) →
    Sim (ScAll N) (classRulesOk (pureOps (.verified lim)) (mkFEnv env₂) (mkFEnv envR₂) g recOf cvR c xs)
      (classRulesOk (pureOps (.verified lim)) (mkFEnv env₁) (mkFEnv envR₁) g recOf cvR c xs)
  | [], _ => Sim.pure scAll_nil
  | x :: xs, h => by
    simp only [classRulesOk]
    refine SimR.bind Sim.unwrap fun gen hgen => ?_
    refine SimR.bind (classRuleOk_sim hx hR cvR _ (hg.rule hr (h x List.mem_cons_self) hgen))
      fun r hr' => ?_
    exact SimR.bind (classRulesOk_sim hR hg hr cvR c fun x hx => h x (List.mem_cons_of_mem _ hx))
      fun rs hrs => Sim.pure (scAll_cons.mpr ⟨hr', hrs⟩)

/-- One recursor of the generator's output: its type, its class and its rules. -/
@[expose] def ScOut (N : Name → Prop) (t : ConstantVal × TargetMajor × List Expr) : Prop :=
  ScCV N t.1 ∧ ScAll N t.2.2

theorem classRecsRulesOk_sim {envR₁ envR₂ : Env} (hR : Agree N envR₁ envR₂) {g : ClassGen}
    (hg : ScGen N g) {recOf : Nat → Option Name} (hr : ∀ t n, recOf t = some n → N n) :
    ∀ {cvs : List ConstantVal} {cs : List Nat}, (∀ cv ∈ cvs, ScCV N cv) →
    Sim (fun r => ∀ t ∈ r, ScOut N t)
      (classRecsRulesOk (pureOps (.verified lim)) (mkFEnv env₂) (mkFEnv envR₂) g recOf cvs cs)
      (classRecsRulesOk (pureOps (.verified lim)) (mkFEnv env₁) (mkFEnv envR₁) g recOf cvs cs)
  | [], _, _ => by simp only [classRecsRulesOk]; exact Sim.pure fun _ h => nomatch h
  | _ :: _, [], _ => by simp only [classRecsRulesOk]; exact Sim.pure fun _ h => nomatch h
  | cv :: cvs, c :: cs, h => by
    simp only [classRecsRulesOk]
    refine SimR.bind (classRulesOk_sim hx hR hg hr cv c (hg.ctorsAt c)) fun rhss hrh => ?_
    refine SimR.bind (classRecsRulesOk_sim hR hg hr fun a ha => h a (List.mem_cons_of_mem _ ha))
      fun xs hxs => Sim.pure fun t ht => ?_
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨h cv List.mem_cons_self, hrh⟩
    · exact hxs t ht

theorem classStreamRecs_sim : ∀ {rcs : List RecShape}, (∀ rc ∈ rcs, ScRec N rc) →
    Sim (fun r => ∀ cv ∈ r, Sc N cv.type) (classStreamRecs (pureOps (.verified lim)) (mkFEnv env₂) rcs)
      (classStreamRecs (pureOps (.verified lim)) (mkFEnv env₁) rcs)
  | [], _ => Sim.pure fun _ h => nomatch h
  | rc :: rcs, h => by
    have h1 := h rc List.mem_cons_self
    simp only [classStreamRecs, checkConstantValF_eq]
    refine SimR.bind (checkConstantVal_sim hx _ _ _ h1.1.1 h1.1.2) fun _ _ => ?_
    refine SimR.bind (classStreamRecs_sim fun a ha => h a (List.mem_cons_of_mem _ ha))
      fun r hr => Sim.pure fun t ht => ?_
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h1.1.2
    · exact hr t ht

omit hx in
theorem classRecOf_sc {recCls : List Nat} {cvs : List ConstantVal} (h : ∀ cv ∈ cvs, ScCV N cv) :
    ∀ t n, classRecOf recCls cvs t = some n → N n := by
  intro t n hn
  simp only [classRecOf, Option.map_eq_some_iff] at hn
  obtain ⟨r, hr, rfl⟩ := hn
  have hlt := List.mem_range.mp (List.mem_of_find?_eq_some hr)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  exact (h _ (List.getElem_mem hlt)).1

/-- **The block's recursors against the generated ones.** -/
theorem genRecCheck_sim {p : BlockShape} (hp : ∀ ms ∈ p.members, ScMember N ms)
    (hr : ∀ rc ∈ p.recs, ScRec N rc) (nb : Bool) {params : List Expr} (hpa : ScAll N params)
    {tbl : List NestCtorNf} (hb : ∀ e ∈ tbl, ScNf N e) {rd : ClassRead} {f : Name → Nat}
    (hrd : classRead p.nP f p.recs = some rd) {Ms : List TargetMajor}
    (hl : Ms.length = rd.classes.length) (hM : ∀ M ∈ Ms, ScMajor N M) (block : List ConstantInfo) :
    Sim (fun r => ∀ t ∈ r, ScOut N t)
      (genRecCheck (pureOps (.verified lim)) (mkFEnv env₂) p nb params tbl rd Ms block)
      (genRecCheck (pureOps (.verified lim)) (mkFEnv env₁) p nb params tbl rd Ms block) := by
  have hfs : ∀ cv ∈ p.formers, Sc N cv.type := fun cv hcv => by
    obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp hcv
    exact (hp ms hms).1.2
  have htys : ScAll N (p.formers.map (·.type)) := scAll_map.mpr hfs
  unfold genRecCheck
  refine SimR.bind (P := TT) (Sim.self fun _ _ => trivial) fun _ _ => ?_
  refine SimR.bind (classStreamRecs_sim hx hr) fun cvRis hcv => ?_
  sim
  refine SimR.bind (classesNfs_sim hx p htys hb hM) fun Ms' hM' => ?_
  refine SimR.bind (classesCtors_sim hx p htys rd hM'.2 0 hM'.2) fun ctors hct => ?_
  sim
  refine SimR.bind (Sim.mapM fun M hm => classFormerTy_sim hx hfs (hM'.2 M hm)) fun tysC htysC => ?_
  refine SimR.bind Sim.unwrap fun pre hpre => ?_
  have hbd : Ms'.length = (ClassRead.classes ⟨rd.slots, []⟩).length := hM'.1.trans hl
  have hg0 : ScGen N ⟨p.nP, params, Ms', tysC, rd.slots, ctors, structElimLevel p.elim p.large, []⟩ :=
    ⟨hpa, hM'.2, htysC, hct, scAll_nil, hbd⟩
  have hg : ScGen N ⟨p.nP, params, Ms', tysC, rd.slots, ctors, structElimLevel p.elim p.large, pre⟩ :=
    ⟨hpa, hM'.2, htysC, hct, hg0.prefixBinders hpre, hbd⟩
  refine SimR.bind (classRecTysOk_sim hx hg _ hr hcv fun c hc => ?_) fun cvGs hG => ?_
  · show c < Ms'.length
    rw [hM'.1, hl]; exact classRead_recCls_lt hrd c hc
  · unfold classFeR
    rw [consBlockRecsBareF_mkFEnv, consBlockRecsBareF_mkFEnv]
    refine classRecsRulesOk_sim hx (Agree.consBlockRecsBare p 0 hx fun q hq => ?_) hg
      (classRecOf_sc hG) hG
    obtain ⟨⟨cv, c⟩, hz, rfl⟩ := List.mem_map.mp hq
    exact (hG cv (List.of_mem_zip hz).1).2

end

end ConLeche.Verify
