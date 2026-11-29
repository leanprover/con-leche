module

public import ConLeche.Model.Cover
public import ConLeche.Model.Inductives.TargetClassS
public import ConLeche.Verify.Inductives.RecCheckRun
import ConLeche.Verify.EnvBound

public section

/-!
# The recursor's outside classes on values: the canonical block, the records from a run

The value-level port of `TargetClass.lean` (the record `TgtOutClsS` itself lives in
`TargetClassS.lean`):

* `targetCtorsOf_mkFEnv` — the target check's constructor reading is coverage's
  (`nestContainer` at `envCtx`, model-free);
* `targetOutsideInst_find` — an outside major's inductive is stored (model-free);
* `lfpSel` — the recorded block holding a name, canonically (one block per members' list), and
  `lfpSel_spec`/`lfpSel_eq_of_mem`/`lfpSel_mem_blocks`: two members of one recorded block
  select the same block (`LfpCover.all`);
* `tgtOutCls_atR`/`tgtOutCls_ofR`/`tgtOutCls_selR` — an outside class's record `TgtOutClsS`,
  from the entry's `TargetMajorRun.outside` and coverage (`LfpCover` over `EnvModelS`).
-/

namespace ConLeche.Model
open ConLeche.Verify
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal FEnv BlockShape TargetMajor RecShape
  CheckMode)

universe w

variable {V : Type w} [SetTheory V]

/-- **The target check's constructor reading is coverage's.** -/
theorem targetCtorsOf_mkFEnv (env : Env) (I : Name) :
    ConLeche.targetCtorsOf (mkFEnv env) I = ConLeche.nestContainer (envCtx env) I := by
  have hf : (mkFEnv env).find? = env.find? := funext (mkFEnv_find? env)
  simp only [ConLeche.targetCtorsOf, envCtx, hf]

/-- **An outside major's inductive is stored** (`targetOutsideInst`,
inverted at its first step). -/
theorem targetOutsideInst_find {ops : ConLeche.CheckerOps ConLeche.CheckM} {fe : FEnv} {I : Name}
    {us : List Level} {ds : List Expr} {r : Nat × Level}
    (h : ConLeche.targetOutsideInst ops fe I us ds = .ok r) :
    ∃ cvI caps, fe.find? I = some (.indInfo cvI caps) := by
  unfold ConLeche.targetOutsideInst at h
  split at h
  · next cvI caps hf => exact ⟨cvI, caps, hf⟩
  · exact absurd h (by simp [throw, throwThe, MonadExceptOf.throw])

section Sel

variable {env : Env} (mp : EnvModelS V env)

/-- The members' list of a recorded block holding `n` (`[]` if none). -/
@[expose] noncomputable def lfpNamesOf (n : Name) : List Name :=
  open Classical in
  if h : ∃ D ∈ mp.lfpBlocks, n ∈ D.names then (Classical.choose h).names else []

/-- **The recorded block holding `n`, canonically**: one block per
members' list (`D0` if none). -/
@[expose] noncomputable def lfpSel (D0 : LfpDatumS V) (n : Name) : LfpDatumS V :=
  open Classical in
  if h : ∃ D ∈ mp.lfpBlocks, D.names = lfpNamesOf mp n then Classical.choose h else D0

variable {mp}

/-- A recorded block's names are its members. -/
theorem lfp_mem_names {ex : List Name} (hcov : LfpCover mp ex) {D : LfpDatumS V}
    (hD : D ∈ mp.lfpBlocks) {n : Name} (hn : n ∈ D.names) :
    ∃ mm, mm < D.k ∧ D.member mm = n := by
  obtain ⟨mm, hmm, rfl⟩ := List.getElem_of_mem hn
  refine ⟨mm, by rw [← hcov.len D hD]; exact hmm, ?_⟩
  unfold LfpDatumS.member
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmm, Option.getD_some]

/-- A recorded block's names, read at any of its members: the stored
`IndCaps.all`. -/
theorem lfp_names_all {ex : List Name} (hcov : LfpCover mp ex) {D : LfpDatumS V}
    (hD : D ∈ mp.lfpBlocks) {n : Name} (hn : n ∈ D.names) {cv : ConstantVal}
    {caps : ConLeche.IndCaps} (hf : env.find? n = some (.indInfo cv caps)) :
    D.names = caps.all := by
  obtain ⟨mm, hmm, rfl⟩ := lfp_mem_names hcov hD hn
  exact (hcov.all D hD mm hmm cv caps hf).symm

/-- The members' list of an inductive some recorded block holds is its
stored `all`. -/
theorem lfpNamesOf_of_mem {ex : List Name} (hcov : LfpCover mp ex) {D : LfpDatumS V}
    (hD : D ∈ mp.lfpBlocks) {n : Name} (hnD : n ∈ D.names) {cv : ConstantVal}
    {caps : ConLeche.IndCaps} (hf : env.find? n = some (.indInfo cv caps)) :
    lfpNamesOf mp n = caps.all := by
  classical
  have hex : ∃ D ∈ mp.lfpBlocks, n ∈ D.names := ⟨D, hD, hnD⟩
  unfold lfpNamesOf
  rw [dite_eq_left hex]
  obtain ⟨hD', hn'⟩ := Classical.choose_spec hex
  exact lfp_names_all hcov hD' hn' hf

/-- A covered inductive is held by a recorded block. -/
theorem lfp_cover_mem {ex : List Name} (hcov : LfpCover mp ex) {n : Name} {cv : ConstantVal}
    {caps : ConLeche.IndCaps} (hf : env.find? n = some (.indInfo cv caps)) (hn : n ∉ ex)
    (hq : n ≠ ConLeche.quotName) : ∃ D ∈ mp.lfpBlocks, n ∈ D.names := by
  obtain ⟨D, hD, mm, hmm, hmem⟩ := hcov.cover n cv caps hf hn hq
  refine ⟨D, hD, ?_⟩
  rw [← hmem]; unfold LfpDatumS.member
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hcov.len D hD]; exact hmm),
    Option.getD_some]
  exact List.getElem_mem _

/-- **The selected block** of an inductive some recorded block holds:
recorded, its names the stored `all` (so it holds `n`). -/
theorem lfpSel_spec {ex : List Name} (hcov : LfpCover mp ex) (D0 : LfpDatumS V) {D : LfpDatumS V}
    (hD : D ∈ mp.lfpBlocks) {n : Name} (hnD : n ∈ D.names) {cv : ConstantVal}
    {caps : ConLeche.IndCaps} (hf : env.find? n = some (.indInfo cv caps)) :
    lfpSel mp D0 n ∈ mp.lfpBlocks ∧ (lfpSel mp D0 n).names = caps.all ∧
      n ∈ (lfpSel mp D0 n).names := by
  classical
  have hDn : D.names = caps.all := lfp_names_all hcov hD hnD hf
  have hex : ∃ D ∈ mp.lfpBlocks, D.names = lfpNamesOf mp n :=
    ⟨D, hD, by rw [lfpNamesOf_of_mem hcov hD hnD hf, hDn]⟩
  unfold lfpSel
  rw [dite_eq_left hex]
  obtain ⟨hD', hnm⟩ := Classical.choose_spec hex
  have hnm : (Classical.choose hex).names = caps.all := hnm.trans (lfpNamesOf_of_mem hcov hD hnD hf)
  exact ⟨hD', hnm, by rw [hnm, ← hDn]; exact hnD⟩

/-- **Two members of one recorded block select the same block.** -/
theorem lfpSel_eq_of_mem {ex : List Name} (hcov : LfpCover mp ex) (D0 : LfpDatumS V)
    {D : LfpDatumS V} (hD : D ∈ mp.lfpBlocks) {n n' : Name} (hnD : n ∈ D.names)
    (hnD' : n' ∈ D.names) : lfpSel mp D0 n' = lfpSel mp D0 n := by
  obtain ⟨mm, hmm, rfl⟩ := lfp_mem_names hcov hD hnD
  obtain ⟨mm', hmm', rfl⟩ := lfp_mem_names hcov hD hnD'
  obtain ⟨cv, caps, hf⟩ := LfpCover.member_find hD hmm
  obtain ⟨cv', caps', hf'⟩ := LfpCover.member_find hD hmm'
  have h1 := lfpNamesOf_of_mem hcov hD hnD hf
  have h2 := lfpNamesOf_of_mem hcov hD hnD' hf'
  rw [← lfp_names_all hcov hD hnD hf] at h1
  rw [← lfp_names_all hcov hD hnD' hf'] at h2
  unfold lfpSel
  rw [h1, h2]

/-- The selected block is recorded, if `D0` is. -/
theorem lfpSel_mem_blocks {D0 : LfpDatumS V} (hD0 : D0 ∈ mp.lfpBlocks) (n : Name) :
    lfpSel mp D0 n ∈ mp.lfpBlocks := by
  classical
  unfold lfpSel
  split
  · rename_i h; exact (Classical.choose_spec h).1
  · exact hD0

end Sel

/-- **The outside class at a given recorded block**, from the major's
run (`TargetMajorRun.outside`) and coverage: the major's inductive is
stored and not the block's, and the block owns its constructors — the
ones `targetMajorOf` read. -/
theorem tgtOutCls_atR {env : Env} {mp : EnvModelS V env} (hcov : LfpCover mp [])
    {mode : CheckMode}
    {p : BlockShape} {pfvs fvs : List Expr}
    {mty : Expr} {M : TargetMajor}
    (Rm : ConLeche.TargetMajorRun (ConLeche.pureOps mode) (mkFEnv env) p pfvs fvs mty M)
    (hM : M.member = none) {D : LfpDatumS V} (hD : D ∈ mp.lfpBlocks) {mm : Nat} (hmm : mm < D.k)
    (hmem : D.member mm = M.ind) :
    ∃ cvI, TgtOutClsS mp M D mm cvI := by
  obtain ⟨sI, -, -, hnq, hct, -, -, -, hinst, -⟩ := Rm.outside_facts hM
  obtain ⟨cvI, caps, hf⟩ := targetOutsideInst_find hinst
  rw [mkFEnv_find?] at hf
  obtain ⟨nP', L, hL, hlen, hj⟩ := (hcov.own D hD).ctors mm hmm
  rw [hmem, ← targetCtorsOf_mkFEnv, hct] at hL
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hL)
  obtain ⟨cv', caps', hf', hnd⟩ := (hcov.own D hD).lvlNodup mm hmm
  rw [hmem, hf] at hf'
  obtain ⟨rfl, rfl⟩ : cvI = cv' ∧ caps = caps' := by simpa using hf'
  exact ⟨cvI, hD, hmm, hmem, ⟨caps, hf⟩, hnd, hcov.nodup D hD, hcov.len D hD, hlen, hj⟩

/-- **The outside class, from the major's run and coverage**: the
carrier's coverage records the major's (stored, not the block's)
inductive as a member of some block, which owns its constructors. -/
theorem tgtOutCls_ofR {env : Env} {mp : EnvModelS V env} (hcov : LfpCover mp [])
    {mode : CheckMode}
    {p : BlockShape} {pfvs fvs : List Expr}
    {mty : Expr} {M : TargetMajor}
    (Rm : ConLeche.TargetMajorRun (ConLeche.pureOps mode) (mkFEnv env) p pfvs fvs mty M)
    (hM : M.member = none) :
    ∃ D mm cvI, TgtOutClsS mp M D mm cvI := by
  obtain ⟨sI, -, -, hnq, -, -, -, -, hinst, -⟩ := Rm.outside_facts hM
  obtain ⟨cvI, caps, hf⟩ := targetOutsideInst_find hinst
  rw [mkFEnv_find?] at hf
  obtain ⟨D, hD, mm, hmm, hmem⟩ := hcov.cover M.ind cvI caps hf (by simp) hnq
  obtain ⟨cv, h⟩ := tgtOutCls_atR hcov Rm hM hD hmm hmem
  exact ⟨D, mm, cv, h⟩

/-- **The outside class at the SELECTED block** (`lfpSel`), from the
major's run. -/
theorem tgtOutCls_selR {env : Env} {mp : EnvModelS V env} (hcov : LfpCover mp [])
    {mode : CheckMode} (D0 : LfpDatumS V) {p : BlockShape}
    {pfvs fvs : List Expr} {mty : Expr} {M : TargetMajor}
    (Rm : ConLeche.TargetMajorRun (ConLeche.pureOps mode) (mkFEnv env) p pfvs fvs mty M)
    (hM : M.member = none) :
    ∃ mm cvI, TgtOutClsS mp M (lfpSel mp D0 M.ind) mm cvI := by
  obtain ⟨sI, -, -, hnq, -, -, -, -, hinst, -⟩ := Rm.outside_facts hM
  obtain ⟨cvI, caps, hf⟩ := targetOutsideInst_find hinst
  rw [mkFEnv_find?] at hf
  obtain ⟨D, hD, hnD⟩ := lfp_cover_mem hcov hf (by simp) hnq
  obtain ⟨hS, -, hnS⟩ := lfpSel_spec hcov D0 hD hnD hf
  obtain ⟨mm, hmm, hmem⟩ := lfp_mem_names hcov hS hnS
  obtain ⟨cv, h⟩ := tgtOutCls_atR hcov Rm hM hS hmm hmem
  exact ⟨mm, cv, h⟩

end ConLeche.Model
