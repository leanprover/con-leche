module

public import ConLeche.Model.Modular.RestrictBase
import ConLeche.Model.Env.CanonCrestS

public section

/-!
# A context's recorded blocks, read from their sources

The fifth part of `ctxModel` (`Model/Modular/Restrict.lean`): the context records, for every
type former it stores, the blocks its source records that list it (`CtxSrc.lfpList`).  A block's
members are its former's group (`IndCaps.all`) and their constructors (`CtxRead.ctors`), all read
alike from that source and stored identically, and what the block's clauses read of their types
is read alike (`CtxRead.deep`), so each clause is the source's (`CtxSrc.lfp_ok`), and so is the
constructor ownership (`CtxSrc.lfpOwn`).
-/

namespace ConLeche.Model.Modular

open ConLeche ConLeche.Modular ConLeche.Model ConLeche.Verify ConLeche.Sem SetTheory
open ConLeche.SetTheory.Tower (FitsS)

universe w

/-! ## A container's constructors -/

theorem ctorEntry_some {T : Name} {ci : ConstantInfo} {t : ConstantVal × Nat × Nat}
    (h : ctorEntry T ci = some t) : ∃ iT, ci = .ctorInfo t.1 t.2.1 t.2.2 iT := by
  unfold ctorEntry at h
  split at h
  · split at h
    · split at h
      · split at h
        · obtain rfl := Option.some.inj h; exact ⟨_, rfl⟩
        · exact nomatch h
      · exact nomatch h
    · exact nomatch h
  · exact nomatch h

/-- **A container's constructor list comes from its member's record.** -/
theorem nestContainer_some {E : Env} {T : Name} {nP' : Nat} {L : List (ConstantVal × Nat)}
    (h : nestContainer (envCtx E) T = some (nP', L)) :
    ∃ cv caps, E.find? T = some (.indInfo cv caps) ∧
      ∀ e ∈ L, ∃ x ∈ caps.ctors, ∃ nPc iT, E.find? x = some (.ctorInfo e.1 nPc e.2 iT) := by
  rw [nestContainer_eq] at h
  change (match E.find? T with
    | some (.indInfo _ caps) => nestPick caps (caps.ctors.filterMap (ctorLook E.find? T))
    | _ => none) = _ at h
  split at h
  · rename_i cv caps hf
    refine ⟨cv, caps, hf, fun e he => ?_⟩
    have key : ∀ c ∈ caps.ctors.filterMap (ctorLook E.find? T), ∃ x ∈ caps.ctors, ∃ iT,
        E.find? x = some (.ctorInfo c.1 c.2.1 c.2.2 iT) := by
      intro c hc
      obtain ⟨x, hx, hl⟩ := List.mem_filterMap.mp hc
      unfold ctorLook at hl
      cases hfx : E.find? x with
      | none => rw [hfx] at hl; exact nomatch hl
      | some ci =>
        rw [hfx] at hl
        obtain ⟨iT, hci⟩ := ctorEntry_some hl
        exact ⟨x, hx, iT, by rw [hfx, hci]⟩
    revert h
    generalize caps.ctors.filterMap (ctorLook E.find? T) = cs at key
    intro h
    cases cs with
    | nil =>
      simp only [nestPick, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2] at he; exact absurd he List.not_mem_nil
    | cons c cs' =>
      simp only [nestPick, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2] at he
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp he
      obtain ⟨x, hx, iT, hfx⟩ := key c' hc'
      exact ⟨x, hx, c'.2.1, iT, hfx⟩
  · exact nomatch h

theorem ctorLook_alike {f g : Option ConstantInfo} (h : LookAlike f g) (T : Name) :
    f.bind (ctorEntry T) = g.bind (ctorEntry T) := by
  obtain ⟨a, b, rfl, rfl, hab⟩ := h
  rcases hab with rfl | ⟨-, h1, h2⟩
  · rfl
  · cases a <;> cases b <;> simp_all [ConstantInfo.isStmtKind, ctorEntry]

/-- An inductive type former. -/
@[expose] def _root_.ConLeche.ConstantInfo.isFormer : ConstantInfo → Bool
  | .indInfo .. => true
  | _ => false

/-- A name of a recorded block, read alike and stored identically. -/
@[expose] def BlockName (C : Env) (E R : Name → Env) (n d : Name) : Prop :=
  ((R n).find? d).isSome = true ∧ C.find? d = (E n).find? d

namespace CtxSrc

variable {V : Type w} [SetTheory V] {C : Env} {E R : Name → Env}
  {MC : Name → List Nat → V} (S : CtxSrc V C E R MC)
include S

/-! ## The recorded blocks -/

/-- **The context's recorded blocks**: each stored type former's source's blocks that list it. -/
noncomputable def lfpList : List (LfpDatumS V) :=
  C.consts.flatMap fun c =>
    (S.m c.name).lfpBlocks.filter fun D => c.isFormer && D.names.contains c.name

theorem mem_lfpList {D : LfpDatumS V} (h : D ∈ S.lfpList) :
    ∃ n cv caps, C.find? n = some (.indInfo cv caps) ∧ D ∈ (S.m n).lfpBlocks ∧ n ∈ D.names := by
  obtain ⟨c, hc, hD⟩ := List.mem_flatMap.mp h
  obtain ⟨hD, hn⟩ := List.mem_filter.mp hD
  simp only [Bool.and_eq_true] at hn
  have hf := S.find_of_mem hc
  have hk := hn.1
  cases c with
  | indInfo cv caps => exact ⟨_, cv, caps, hf, hD, List.contains_iff_mem.mp hn.2⟩
  | _ => simp [ConstantInfo.isFormer] at hk

theorem lfpList_of {D : LfpDatumS V} {n : Name} {cv : ConstantVal} {caps : IndCaps}
    (hn : C.find? n = some (.indInfo cv caps)) (hD : D ∈ (S.m n).lfpBlocks)
    (hmem : n ∈ D.names) : D ∈ S.lfpList := by
  have hname : (ConstantInfo.indInfo cv caps).name = n := Env.find?_name hn
  refine List.mem_flatMap.mpr ⟨_, Env.find?_mem hn, List.mem_filter.mpr ⟨?_, ?_⟩⟩
  · rw [hname]; exact hD
  · simp only [Bool.and_eq_true]
    exact ⟨rfl, by rw [hname]; exact List.contains_iff_mem.mpr hmem⟩


theorem member_getD {D : LfpDatumS V} {n : Name} (hD : D ∈ (S.m n).lfpBlocks) {mm : Nat}
    (hmm : mm < D.k) : D.member mm ∈ D.names := by
  have hl : mm < D.names.length := by rw [(S.cover n).len D hD]; exact hmm
  simp only [LfpDatumS.member, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl,
    Option.getD_some]
  exact List.getElem_mem _

/-- **A recorded block's members and constructors are block names.** -/
theorem blockNames {n : Name} {cvn : ConstantVal} {capsn : IndCaps}
    (hfn : C.find? n = some (.indInfo cvn capsn)) {D : LfpDatumS V}
    (hD : D ∈ (S.m n).lfpBlocks) (hmem : n ∈ D.names) :
    (∀ mm, mm < D.k → BlockName C E R n (D.member mm)) ∧
      ∀ c, c < D.k → ∀ j, j < D.nctors c → BlockName C E R n (D.ctorName c j) := by
  have hn := isSome_of hfn
  have hcov := S.cover n
  have hEn := S.src_ind hfn rfl
  obtain ⟨mm₀, hmm₀, hn₀⟩ := List.getElem_of_mem hmem
  have hk : mm₀ < D.k := by rw [← hcov.len D hD]; exact hmm₀
  have hmem₀ : D.member mm₀ = n := by
    simp [LfpDatumS.member, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmm₀, hn₀]
  have hall := hcov.all D hD mm₀ hk cvn capsn (by rw [hmem₀]; exact hEn)
  have hallR := ((S.scopeR hfn).2.2.2.1 cvn capsn rfl).1
  have hmR : ∀ mm, mm < D.k → ((R n).find? (D.member mm)).isSome = true := fun mm hmm =>
    hallR _ (by rw [hall]; exact S.member_getD hD hmm)
  have hm : ∀ mm, mm < D.k → BlockName C E R n (D.member mm) := by
    intro mm hmm
    obtain ⟨cv, caps, hf⟩ := LfpCover.member_find hD hmm
    exact ⟨hmR mm hmm, by rw [hf, S.findC hn (hmR mm hmm) hf rfl]⟩
  refine ⟨hm, fun c hc j hj => ?_⟩
  obtain ⟨nP', L, hL, hlen, hfj⟩ := (hcov.own D hD).ctors c hc
  have hjL : j < L.length := by rw [hlen]; exact hj
  obtain ⟨iTx, hfx⟩ := hfj j hjL
  obtain ⟨cvm, capsm, hfm, hents⟩ := nestContainer_some hL
  obtain ⟨x, hx, nPc, iT, hfxE⟩ := hents L[j] (List.getElem_mem _)
  have hxn : x = D.ctorName c j := by
    rw [← Env.find?_name hfxE, ← Env.find?_name hfx]; rfl
  subst hxn
  have hfmC := S.findC hn (hmR c hc) hfm rfl
  have hxR := S.read.ctors n _ cvm capsm hn (hmR c hc) hfmC _ hx
  exact ⟨hxR, by rw [hfxE, S.findC hn hxR hfxE rfl]⟩

omit [SetTheory V] S in
theorem bfwd {n d : Name} (h : BlockName C E R n d) {ci : ConstantInfo}
    (hf : (E n).find? d = some ci) : C.find? d = some ci := by rw [h.2]; exact hf

/-- A block name's type is read alike. -/
theorem btypeR {n d : Name} (hn : (C.find? n).isSome = true) (h : BlockName C E R n d)
    {ci : ConstantInfo} (hf : (E n).find? d = some ci) (hk : ci.isIndKind = true) :
    ci.toConstantVal.type.constsResolve (R n) = true :=
  S.deepType hn h.1 (bfwd h hf) hk

/-- **A recorded block's clauses hold at the context** (`LfpOkS.transport`'s restriction twin):
the clause reads the model at the block's names, read alike; the records read the stored
inductives, stored identically, and their types, read alike. -/
theorem lfp_ok : ∀ D ∈ S.lfpList, LfpOkS C MC D := by
  intro D hDl
  obtain ⟨n, cvn, capsn, hfn, hD, hmem⟩ := S.mem_lfpList hDl
  have hn := isSome_of hfn
  obtain ⟨hbm, hbc⟩ := S.blockNames hfn hD hmem
  have hwid := (S.cover n).wid D hD
  obtain ⟨hL, ⟨hst, hstC⟩, hrd, ⟨hnk, hrdC⟩, ⟨hcK, hcC⟩, ⟨hbk, hri⟩, hfp⟩ := (S.m n).lfp_ok D hD
  have hck : ∀ c, c < D.N → c < D.k := fun c hc => hwid ▸ hc
  have hM := S.agree hn
  refine ⟨hL.congr (fun mm hmm => S.leaf n hn _ (hbm mm hmm).1)
      (fun c hc j hj => S.leaf n hn _ (hbc c (hck c hc) j hj).1),
    ⟨fun mm hmm => ?_, fun c hc j hj => ?_⟩, fun mm hmm => ?_, ⟨hnk, fun c hc j hj => ?_⟩,
    ⟨fun mm hmm => ?_, fun c hc j hj => ?_⟩,
    ⟨fun c hc j hj cv iT hf' ψ ps hp => ?_, fun c hc j hj cv iT hf' ψ ps fs hp hfs => ?_⟩,
    fun mm hmm cv caps hf' hdh ψ ps hp => ?_⟩
  · obtain ⟨cv, caps, hf⟩ := hst mm hmm
    exact ⟨cv, caps, bfwd (hbm mm hmm) hf⟩
  · obtain ⟨cv, a, b, iT, hf⟩ := hstC c hc j hj
    exact ⟨cv, a, b, iT, bfwd (hbc c (hck c hc) j hj) hf⟩
  · obtain ⟨cv, caps, hf, hlps, hnI, hfl, hval, hw⟩ := hrd mm hmm
    have hty : cv.type.constsResolve (R n) = true := S.btypeR hn (hbm mm hmm) hf rfl
    refine ⟨cv, caps, bfwd (hbm mm hmm) hf, hlps, hnI, hfl, fun ψ => ?_, hw⟩
    rw [← hval ψ]
    exact S.eval_eq hn hty ψ σ₀ ρ₀
  · obtain ⟨cv, iT, hf, hcf, hlps, hpars, A, hA, hocc, hsA, ⟨ty, args, hbody, hres'⟩, hrdA⟩ :=
      hrdC c hc j hj
    have hbcj := hbc c hc j hj
    have hty : cv.type.constsResolve (R n) = true := S.btypeR hn hbcj hf rfl
    have hAr := nestCanonCrest_constsResolve hty hA
    have hargs : ∀ a ∈ args, a.constsResolve (R n) = true := by
      have := piBody_constsResolve (D.nF c j) hAr
      rw [hbody] at this
      exact (constsResolve_mkAppN args this).2
    refine ⟨cv, iT, bfwd hbcj hf, hcf, hlps, fun ψ ps hp hs => ?_, A, hA, hocc, hsA,
      ⟨ty, args, hbody, fun ψ ps hs fs hp => by
        rw [hres' ψ ps hs fs hp]
        exact List.map_congr_left fun a ha => eval_congr_M hM _ (hargs a ha)⟩,
      fun ψ ps hs hp hl hmem' => ?_⟩
    · show FitsS (evalTele MC ψ σ₀ D.nP ρ₀ cv.type) ps
      rw [← evalTele_congr_M hM _ _ hty]; exact hpars ψ ps hp hs
    · obtain ⟨hT, hb⟩ := hrdA ψ ps hs hp hl hmem'
      refine ⟨by rw [← evalTele_congr_M hM _ _ hAr]; exact hT, fun fs hfs => ?_⟩
      rw [← eval_congr_M hM _ (piBody_constsResolve _ hAr)]
      exact hb fs hfs
  · obtain ⟨cv, caps, hf, hz⟩ := hcK mm hmm
    exact ⟨cv, caps, bfwd (hbm mm hmm) hf, hz⟩
  · obtain ⟨cv, nPc, nF, iT, hf, hsh⟩ := hcC c hc j hj
    exact ⟨cv, nPc, nF, iT, bfwd (hbc c hc j hj) hf, hsh⟩
  · have hf : (E n).find? (D.ctorName c j) = some (.ctorInfo cv D.nP (D.nF c j) iT) := by
      rw [← (hbc c hc j hj).2]; exact hf'
    refine hbk c hc j hj cv iT hf ψ ps ?_
    show FitsS (evalTele (S.m n).M ψ σ₀ D.nP ρ₀ cv.type) ps
    rw [evalTele_congr_M hM _ _
      (show cv.type.constsResolve (R n) = true from S.btypeR hn (hbc c hc j hj) hf rfl)]
    exact hp
  · have hf : (E n).find? (D.ctorName c j) = some (.ctorInfo cv D.nP (D.nF c j) iT) := by
      rw [← (hbc c hc j hj).2]; exact hf'
    rw [← hri c hc j hj cv iT hf ψ ps fs hp hfs]
    refine List.map_congr_left fun a ha => (eval_congr_M hM _ ?_).symm
    exact constsResolve_getAppArgs _ (piBody_constsResolve _ (piBody_constsResolve _
      (S.btypeR hn (hbc c hc j hj) hf rfl))) a (List.mem_of_mem_drop ha)
  · have hf : (E n).find? (D.member mm) = some (.indInfo cv caps) := by
      rw [← (hbm mm hmm).2]; exact hf'
    refine hfp mm hmm cv caps hf hdh ψ ps ?_
    show FitsS (evalTele (S.m n).M ψ σ₀ D.nP ρ₀ cv.type) ps
    rw [evalTele_congr_M hM _ _
      (show cv.type.constsResolve (R n) = true from S.btypeR hn (hbm mm hmm) hf rfl)]
    exact hp

/-- **The context owns its recorded blocks' constructors**, as the source does. -/
theorem lfpOwn {D : LfpDatumS V} (hDl : D ∈ S.lfpList) : LfpOwn C D := by
  obtain ⟨n, cvn, capsn, hfn, hD, hmem⟩ := S.mem_lfpList hDl
  have hn := isSome_of hfn
  obtain ⟨hbm, hbc⟩ := S.blockNames hfn hD hmem
  refine (S.cover n).own D hD |>.monoOn (fun c hc => (hbm c hc).2) (fun c hc j hj => (hbc c hc j hj).2)
    (fun c hc => ?_)
  obtain ⟨cvm, capsm, hfm⟩ := LfpCover.member_find hD hc
  have hfmC := bfwd (hbm c hc) hfm
  rw [nestContainer_eq, nestContainer_eq]
  show (match C.find? (D.member c) with
      | some (.indInfo _ caps) => nestPick caps (caps.ctors.filterMap (ctorLook C.find? (D.member c)))
      | _ => none) = (match (E n).find? (D.member c) with
      | some (.indInfo _ caps) =>
        nestPick caps (caps.ctors.filterMap (ctorLook (E n).find? (D.member c)))
      | _ => none)
  rw [hfmC, hfm]
  dsimp only
  have hpt : ∀ x ∈ capsm.ctors,
      ctorLook C.find? (D.member c) x = ctorLook (E n).find? (D.member c) x := fun x hx =>
    ctorLook_alike (S.look hn (S.read.ctors n _ cvm capsm hn (hbm c hc).1 hfmC x hx)) _
  congr 1
  clear hfmC hfm
  revert hpt
  generalize capsm.ctors = l
  intro hpt
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filterMap_cons, List.filterMap_cons, hpt x List.mem_cons_self,
      ih fun y hy => hpt y (List.mem_cons_of_mem _ hy)]

end CtxSrc

end ConLeche.Model.Modular
