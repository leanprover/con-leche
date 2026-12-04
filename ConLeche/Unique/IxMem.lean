module

public import ConLeche.Unique.IhRead
import ConLeche.Model.Inductives.BlockCtors
import ConLeche.Model.Inductives.BlockAcc
import ConLeche.Model.Inductives.PosOcc
import ConLeche.Model.Inductives.WalkTeleSem
import ConLeche.Model.Inductives.GenWalkRun
import ConLeche.Model.Capstone
import ConLeche.Model.Rules.Sound
import ConLeche.Model.Rules.InferSound
import ConLeche.Model.Rules.SpineSound
import ConLeche.Unique.Walked
import ConLeche.Unique.WalkedN
import ConLeche.Unique.OrdDom
import ConLeche.Unique.RunSide
import ConLeche.Unique.Extend
import ConLeche.Unique.Ctor
import ConLeche.Verify.Inductives.CrestRes
import ConLeche.Verify.Inductives.NestCallSyn
import ConLeche.Verify.Inductives.NestPosOut
import ConLeche.Verify.IndFrame
import ConLeche.Verify.InferLeaves
import ConLeche.Verify.Leaves

public section

/-!
# The typing lemma's callee indices (task #646)

`SigTyping.ix_mem`: a recursive field's callee indices fit its class's index telescope.  The
fit is a typing fact: the walked field domain `Π B⃗, h is` is inferred to a type
(`CtorWalk.sorts`), so its body opened at the binders `B⃗` is an inferred application spine of
the member's hole `h` (`Infer.openPis`), and the spine's arguments fit the hole's type's
telescope (`Infer.spine_fits`), the member's index telescope at the parameters.

The valuation places only the leaves of the walked domains: the parameters and holes (the
crest's, `crest_frameDomAt`), and the earlier fields' variables, which are ordinary (U4,
`CtorWalk.u4_ment`), at the signature's ordinary prefix (`walk_fvarsOk`).  No recursive field
is read, so none needs a value in its domain.
-/

namespace ConLeche.Unique

open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.Model
open ConLeche.SetTheory.Tower (TeleS FitsS teleNth)
open ConLeche (Env Expr Name Level ConstantInfo BlockShape ClassGen ClassCtor σ₀ ρ₀ BVarIdx
  closeTelescope openPisAtFvars)

universe u

variable {V : Type u} [SetTheory V]

/-! ## Leaves -/

omit [SetTheory V] in
/-- **A leaf is a top-level occurrence, or inside a top-level leaf's annotation.** -/
theorem leaf_top : ∀ (e : Expr) {q : Nat × Expr}, q ∈ e.fvarLeaves →
    e.nestOcc [] q.1 (q.1 + 1) = true ∨
      ∃ x ∈ e.fvarLeaves, e.nestOcc [] x.1 (x.1 + 1) = true ∧ q ∈ x.2.fvarLeaves
  | .fvar i ty, q, h => by
    simp only [Expr.fvarLeaves, List.mem_cons] at h
    rcases h with rfl | h
    · left; simp [Expr.nestOcc]
    · right; exact ⟨(i, ty), by simp [Expr.fvarLeaves], by simp [Expr.nestOcc], h⟩
  | .app f a, q, h => by
    simp only [Expr.fvarLeaves, List.mem_append] at h
    rcases h with h | h
    · rcases leaf_top f h with h' | ⟨x, hx, hn, hq⟩
      · left; simp [Expr.nestOcc, h']
      · right; exact ⟨x, by simp [Expr.fvarLeaves, hx], by simp [Expr.nestOcc, hn], hq⟩
    · rcases leaf_top a h with h' | ⟨x, hx, hn, hq⟩
      · left; simp [Expr.nestOcc, h']
      · right; exact ⟨x, by simp [Expr.fvarLeaves, hx], by simp [Expr.nestOcc, hn], hq⟩
  | .lam ty b, q, h | .forallE ty b, q, h => by
    simp only [Expr.fvarLeaves, List.mem_append] at h
    rcases h with h | h
    · rcases leaf_top ty h with h' | ⟨x, hx, hn, hq⟩
      · left; simp [Expr.nestOcc, h']
      · right; exact ⟨x, by simp [Expr.fvarLeaves, hx], by simp [Expr.nestOcc, hn], hq⟩
    · rcases leaf_top b h with h' | ⟨x, hx, hn, hq⟩
      · left; simp [Expr.nestOcc, h']
      · right; exact ⟨x, by simp [Expr.fvarLeaves, hx], by simp [Expr.nestOcc, hn], hq⟩
  | .letE ty v b, q, h => by
    simp only [Expr.fvarLeaves, List.mem_append] at h
    rcases h with (h | h) | h
    · rcases leaf_top ty h with h' | ⟨x, hx, hn, hq⟩
      · left; simp [Expr.nestOcc, h']
      · right; exact ⟨x, by simp [Expr.fvarLeaves, hx], by simp [Expr.nestOcc, hn], hq⟩
    · rcases leaf_top v h with h' | ⟨x, hx, hn, hq⟩
      · left; simp [Expr.nestOcc, h']
      · right; exact ⟨x, by simp [Expr.fvarLeaves, hx], by simp [Expr.nestOcc, hn], hq⟩
    · rcases leaf_top b h with h' | ⟨x, hx, hn, hq⟩
      · left; simp [Expr.nestOcc, h']
      · right; exact ⟨x, by simp [Expr.fvarLeaves, hx], by simp [Expr.nestOcc, hn], hq⟩
  | .proj _ _ e, q, h => by
    simp only [Expr.fvarLeaves] at h
    rcases leaf_top e h with h' | ⟨x, hx, hn, hq⟩
    · left; simp [Expr.nestOcc, h']
    · right; exact ⟨x, by simp [Expr.fvarLeaves, hx], by simp [Expr.nestOcc, hn], hq⟩
  | .bvar _, _, h | .sort _, _, h | .const _ _, _, h | .lit _, _, h => by
    simp [Expr.fvarLeaves] at h

omit [SetTheory V] in
/-- A closed telescope's leaves are its domains' and its body's. -/
theorem fvarLeaves_closeTelescope : ∀ (nds : List Expr) (b : Nat) (cur : Expr) {q : Nat × Expr},
    q ∈ (closeTelescope nds b cur).fvarLeaves → (∃ nd ∈ nds, q ∈ nd.fvarLeaves) ∨ q ∈ cur.fvarLeaves
  | [], _, _, _, h => .inr h
  | nd :: nds, b, cur, q, h => by
    simp only [closeTelescope, Expr.fvarLeaves, List.mem_append] at h
    rcases h with h | h
    · exact .inl ⟨nd, List.mem_cons_self .., h⟩
    · rcases fvarLeaves_closeTelescope nds (b + 1) cur (Expr.fvarLeaves_abstract1_sub _ 0 h) with
        ⟨nd', hnd', h'⟩ | h'
      · exact .inl ⟨nd', List.mem_cons_of_mem _ hnd', h'⟩
      · exact .inr h'

/-! ## The walked domains, placed -/

/-- **The walked domains read by a field, placed** (in a model `mF` of the walk's environment):
a walked telescope `nds` of `C` from `base`, opened at its walked domains (`fvs`), each a type
(`hsorts`, `CtorWalk.sorts`).  Where no field reads an earlier field outside `ord` (U4,
`hU4`), the valuation `σ` places `C`'s leaves, and the `ord` fields before `fi` lie in their
walked domains, each opened domain up to `fi` is placed: its leaves below `base` are `C`'s, those
from `base` are `ord` fields', and they are placed and the domain a graded type. -/
theorem walk_fvarsOk {env₁ : Env} (mF : EnvModel V env₁) {φ : Name → Nat}
    (hin : Rules.RulesInputs mF φ) {base n : Nat} {C cur : Expr} {nds : List Expr}
    (hW : ConLeche.WalkTele env₁ base n C nds cur) (hfrC : Frame base C)
    (hcur : Frame (base + nds.length) cur) (hnds : ∀ l nd, nds[l]? = some nd → Frame (base + l) nd)
    {fvs : List Expr} {rest : Expr}
    (hop : openPisAtFvars n (closeTelescope nds base cur) base = some (fvs, rest))
    (hsorts : ∀ i, i < n → ∃ fv ty u, fvs[i]? = some fv ∧
      Rules.Infer env₁ .full (base + i) fv.fvarTypeD ty ∧ Rules.Red env₁ (base + i) ty (.sort u))
    (ord : Nat → Prop)
    (hU4 : ∀ f l nd ndl, nds[f]? = some nd → nds[l]? = some ndl → l < f → ¬ ord l →
      nd.nestOcc [] (base + l) (base + l + 1) = false)
    {σ : Nat → V} (hσC : FvarsOk mF.M φ σ C) {fi : Nat} (hfi : fi < n)
    (hfit : ∀ l nd, l < fi → ord l → nds[l]? = some nd → σ (base + l) ∈ˢ eval mF.M φ σ ρ₀ nd) :
    ∀ l, l ≤ fi → ∃ D nd, fvs[l]? = some (.fvar (base + l) D) ∧ nds[l]? = some nd ∧
      Expr.ErasedEq D nd ∧ Frame (base + l) D ∧
      (∀ q ∈ D.fvarLeaves, q.1 < base → q ∈ C.fvarLeaves) ∧
      (∀ q ∈ D.fvarLeaves, base ≤ q.1 → ord (q.1 - base)) ∧
      FvarsOk mF.M φ σ D ∧ WellDenotedTy mF.M φ σ ρ₀ D := by
  have hlen : nds.length = n := hW.length
  have hWc : Expr.WScoped base (closeTelescope nds base cur) :=
    ConLeche.closeTelescope_wscoped nds base cur (fun k nd h => (hnds k nd h).1) hcur.1
  have hndb : ∀ nd ∈ nds, nd.looseBVarsBounded 0 = true := fun nd hnd => by
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hnd
    exact (hnds i nd hi).2.1
  have hbc := ConLeche.closeTelescope_bounded nds base cur hndb hcur.2.1
  obtain ⟨-, hvx⟩ := openPisAtFvars_vars n hop
  have hwx := (ConLeche.openPisAtFvars_WScoped n _ base hop hWc).1
  have hbx := (ConLeche.Verify.openPisAtFvars_bounded n hop hbc).2
  obtain ⟨xs, rest', hop', -, hdomE⟩ := open_of_erasedEq_closeTelescope nds base cur
    (closeTelescope nds base cur) hndb hcur.2.1 (Expr.ErasedEq.rfl _)
  rw [hlen, hop] at hop'
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hop')
  obtain ⟨hLn, hLc⟩ := WalkTele.leaves (fun h => Rules.red_sound mF hin h) hW hfrC
  have hCl : ∀ q ∈ (closeTelescope nds base cur).fvarLeaves, q ∈ C.fvarLeaves := by
    intro q hq
    have hlt := (Expr.WScoped_leaves _ hWc q hq).1
    rcases fvarLeaves_closeTelescope nds base cur hq with ⟨nd, hnd, h⟩ | h
    · obtain ⟨i, hi⟩ := List.getElem?_of_mem hnd
      rcases hLn i nd hi q h with h | h
      · exact h
      · omega
    · rcases hLc q h with h | h
      · exact h
      · omega
  have hCb : ∀ q ∈ C.fvarLeaves, q.1 < base := fun q hq => (Expr.WScoped_leaves _ hfrC.1 q hq).1
  intro l
  induction l using Nat.strongRecOn with
  | _ l ih =>
  intro hl
  obtain ⟨fv, tyI, uI, hfv, hinf, hrd⟩ := hsorts l (by omega)
  obtain ⟨D, rfl⟩ := hvx l fv hfv
  obtain ⟨nd, hnd⟩ : ∃ nd, nds[l]? = some nd := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hE : Expr.ErasedEq D nd := hdomE l _ nd hfv hnd
  have hwD : Expr.WScoped (base + l) D := by
    have := hwx _ (List.mem_of_getElem? hfv)
    simp only [Expr.WScoped] at this
    exact this.2
  have hbD : D.looseBVarsBounded 0 = true := hbx _ (List.mem_of_getElem? hfv)
  have hleaf : ∀ q ∈ D.fvarLeaves, q ∈ C.fvarLeaves ∨ ∃ l', l' < l ∧
      fvs[l']? = some (.fvar q.1 q.2) ∧ q.1 = base + l' := by
    intro q hq
    rcases ConLeche.Verify.openPisAtFvars_leaves n hop q
        (Or.inr ⟨_, List.mem_of_getElem? hfv, by simp [Expr.fvarLeaves, hq]⟩) with h | h
    · exact .inl (hCl q h)
    · obtain ⟨l', hl'⟩ := List.getElem?_of_mem h
      obtain ⟨ty', hty'⟩ := hvx l' _ hl'
      simp only [Expr.fvar.injEq] at hty'
      have hlt := (Expr.WScoped_leaves D hwD q hq).1
      exact .inr ⟨l', by omega, hl', hty'.1⟩
  -- a top-level opener is an `ord` field
  have htop : ∀ q ∈ D.fvarLeaves, base ≤ q.1 → D.nestOcc [] q.1 (q.1 + 1) = true →
      ∃ l', l' < l ∧ fvs[l']? = some (.fvar q.1 q.2) ∧ q.1 = base + l' ∧ ord l' := by
    intro q hq hb hn
    rcases hleaf q hq with h | ⟨l', hl', hq', hqi⟩
    · exact absurd (hCb q h) (by omega)
    refine ⟨l', hl', hq', hqi, Classical.byContradiction fun hno => ?_⟩
    obtain ⟨ndl, hndl⟩ : ∃ ndl, nds[l']? = some ndl := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have h4 := hU4 l l' nd ndl hnd hndl hl' hno
    rw [← erasedEq_nestOcc _ _ hE, ← hqi] at h4
    rw [hn] at h4; exact absurd h4 (by simp)
  have hord : ∀ q ∈ D.fvarLeaves, base ≤ q.1 → ord (q.1 - base) := by
    intro q hq hb
    rcases leaf_top D hq with hn | ⟨x, hx, hn, hqx⟩
    · obtain ⟨l', -, -, hqi, ho⟩ := htop q hq hb hn
      rw [hqi, Nat.add_sub_cancel_left]; exact ho
    · have hxq := (Expr.WScoped_leaves D hwD x hx).2
      have hqlt := (Expr.WScoped_leaves _ hxq q hqx).1
      obtain ⟨l', hl', hx', hxi, -⟩ := htop x hx (by omega) hn
      obtain ⟨D', nd', hD', -, -, -, -, hord', -⟩ := ih l' hl' (by omega)
      rw [hx'] at hD'
      obtain rfl : x.2 = D' := by
        simp only [Option.some.injEq, Expr.fvar.injEq] at hD'; exact hD'.2
      exact hord' q hqx hb
  have hfrD : Frame (base + l) D := ⟨hwD, hbD, fun q hq => by
    rcases hleaf q hq with h | ⟨l', -, hl', -⟩
    · exact hfrC.2.2 q h
    · have := hbx _ (List.mem_of_getElem? hl')
      simpa [Expr.fvarTypeD] using this⟩
  have hσD : FvarsOk mF.M φ σ D := by
    intro q hq
    rcases hleaf q hq with h | ⟨l', hl', hq', hqi⟩
    · exact hσC q h
    have ho : ord l' := by
      have := hord q hq (by omega)
      rwa [hqi, Nat.add_sub_cancel_left] at this
    obtain ⟨D', nd', hD', hnd', hE', -, -, -, -, hT'⟩ := ih l' hl' (by omega)
    rw [hq'] at hD'
    obtain ⟨q1, q2⟩ := q
    obtain ⟨rfl, rfl⟩ : q1 = base + l' ∧ q2 = D' := by simpa using (Option.some.inj hD')
    refine ⟨?_, hT'⟩
    rw [eval_erasedEqP _ _ _ hE']
    exact hfit l' nd' (by omega) ho hnd'
  obtain ⟨hwdD, hmD⟩ := Rules.sortSem_of (Rules.infer_sound mF hin hinf : Rules.InferSemFull mF.M φ
    (base + l) D tyI) (Rules.red_sound mF hin hrd) hfrD σ hσD
  exact ⟨D, nd, hfv, hnd, hE, hfrD, fun q hq hb => by
    rcases hleaf q hq with h | ⟨l', -, -, hqi⟩
    · exact h
    · omega, hord, hσD, hwdD, IsTy_of_mem_univ hmD⟩

omit [SetTheory V] in
/-- An application spine's head variable is a leaf. -/
theorem mem_fvarLeaves_getAppFn : ∀ (e : Expr) {i : Nat} {ty : Expr}, e.getAppFn = .fvar i ty →
    (i, ty) ∈ e.fvarLeaves
  | .app f _, _, _, h => by
    simp only [Expr.getAppFn] at h
    simp [Expr.fvarLeaves, mem_fvarLeaves_getAppFn f h]
  | .fvar _ _, _, _, h => by
    simp only [Expr.getAppFn, Expr.fvar.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [Expr.fvarLeaves]
  | .bvar _, _, _, h | .sort _, _, _, h | .const _ _, _, _, h | .lam _ _, _, _, h
  | .forallE _ _, _, _, h | .letE _ _ _, _, _, h | .lit _, _, _, h | .proj _ _ _, _, _, h => by
    simp [Expr.getAppFn] at h

/-! ## The ordinary prefix, by position -/

/-- The weave holds the ordinary fields at the ordinary positions. -/
theorem wenc_getD_ord : ∀ (ks : List Bool) (sv rs : List V) (i : Nat), ks[i]? = some false →
    (wenc ks sv rs).getD i empty = sv.getD ((ks.take i).count false) empty
  | [], _, _, _, h => by simp at h
  | false :: ks, sv, rs, 0, _ => by cases sv <;> simp [wenc]
  | false :: ks, sv, rs, i + 1, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [wenc, List.getD_cons_succ, List.take_succ_cons, List.count_cons_self,
      wenc_getD_ord ks sv.tail rs i h]
    cases sv <;> simp
  | true :: ks, sv, rs, 0, h => by simp at h
  | true :: ks, sv, rs, i + 1, h => by
    simp only [List.getElem?_cons_succ] at h
    have ih := wenc_getD_ord ks sv rs.tail i h
    simp only [List.getD_eq_getElem?_getD] at ih
    simp [wenc, List.take_succ_cons, ih]

/-- The fill of a prefix holds the prefix's fields at the ordinary positions it covers. -/
theorem fillW_getD_ord {ks : List Bool} {sv : List V} {n i : Nat} (h : ks[i]? = some false)
    (hc : (ks.take i).count false < n) :
    (fillW ks (sv.take n)).getD i empty = sv.getD ((ks.take i).count false) empty := by
  rw [fillW, wenc_getD_ord ks _ _ i h, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_take_of_lt hc]

/-- The ordinary fields fit their domains, by position. -/
theorem oFits_mem {od : List V → V} : ∀ (ks : List Bool) (so sv : List V) (i : Nat),
    OFits od ks so sv → ks[i]? = some false →
    sv.getD ((ks.take i).count false) empty ∈ˢ od (so ++ sv.take ((ks.take i).count false))
  | [], _, _, _, _, h => by simp at h
  | false :: ks, so, sv, 0, ⟨a, s', he, ha, _⟩, _ => by subst he; simpa using ha
  | false :: ks, so, sv, i + 1, ⟨a, s', he, _, hf⟩, h => by
    subst he
    simp only [List.getElem?_cons_succ] at h
    have ih := oFits_mem ks (so ++ [a]) s' i hf h
    simpa [List.take_succ_cons] using ih
  | true :: ks, so, sv, 0, _, h => by simp at h
  | true :: ks, so, sv, i + 1, hf, h => by
    simp only [List.getElem?_cons_succ] at h
    simpa [List.take_succ_cons] using oFits_mem ks so sv i hf h

omit [SetTheory V] in
/-- The ordinary positions before an ordinary one are fewer than all. -/
theorem count_take_lt {ks : List Bool} {i : Nat} (h : ks[i]? = some false) :
    (ks.take i).count false < ks.count false := by
  have hi : i < ks.length := (List.getElem?_eq_some_iff.mp h).1
  have e : ks.take (i + 1) = ks.take i ++ [false] := by
    rw [List.take_add_one, h]; rfl
  have h1 : (ks.take (i + 1)).count false ≤ ks.count false :=
    (List.take_sublist _ _).count_le _
  rw [e, List.count_append] at h1
  simp at h1; omega

section Spec

variable {env : Env} {s : ConLeche.BlockSpec}

omit [SetTheory V] in
/-- **A crest's leaf past the parameters is a hole**: member `t`'s variable, annotated by its
former's type at the parameter variables. -/
theorem _root_.ConLeche.SpecWF.crestHole (W : ConLeche.SpecWF env s) {i j : Nat}
    (hik : i < s.p.k) (hj : j < (blkMem s.p i).ctors.length) {nds : List Expr} {cur : Expr}
    (CW : ConLeche.CtorWalk (s.env₁ env) s.p i j (blkCtor s.p i j) nds cur) :
    ∀ q ∈ (rootCrest s.p (s.env₁ env) i j).fvarLeaves, s.p.nP ≤ q.1 →
      ∃ t, t < s.p.k ∧ q.1 = s.p.nP + t ∧
        ConLeche.instPisWith (rootFvs s.p) (blkMem s.p t).cvT.type = some q.2 := by
  intro q hq hq0
  obtain ⟨hokC, -⟩ := W.ctor i j _ _ (blkMem_getElem? hik) (blkCtor_getElem? hj)
  obtain ⟨rest, hop0, -⟩ := W.canonParams
  have hk0 : 0 < s.p.k := by omega
  have hcv0 : s.p.formers.head? = some (blkMem s.p 0).cvT := by
    rw [List.head?_eq_getElem?]
    simp only [ConLeche.BlockShape.formers, List.getElem?_map, blkMem_getElem? hk0, Option.map_some]
  have hcl : ∀ ms ∈ s.p.members, ms.cvT.type.hasFvar = false ∧
      ms.cvT.type.looseBVarsBounded 0 = true := fun ms hms => by
    obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hms
    have h := (W.former c _ (List.getElem?_eq_getElem hc)).1
    exact ⟨h.noFvar, h.closed⟩
  obtain ⟨hlenH, -, -, hlf⟩ := walkCtx_syntax hcl hcv0 hop0 CW.holes
  have hk : s.p.memberNames.length = s.p.k := by
    simp [ConLeche.BlockShape.memberNames, ConLeche.BlockShape.k]
  obtain ⟨a, ha, hqa⟩ := ConLeche.fvarLeaves_nestCrest hokC.noFvar
    (by rw [hk, hlenH]; exact Nat.le_refl _) CW.crest q hq
  have hx := hlf a ha q hqa
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨-, hvx⟩ := openPisAtFvars_vars s.p.nP hop0
    obtain ⟨l, hl⟩ := List.getElem?_of_mem hx
    obtain ⟨ty, hty⟩ := hvx l _ hl
    simp only [Expr.fvar.injEq] at hty
    have := (List.getElem?_eq_some_iff.mp hl).1
    rw [(openPisAtFvars_vars s.p.nP hop0).1] at this
    omega
  · obtain ⟨t, cv, ty, hcvi, hty, hxe⟩ := ConLeche.nestHoles_mem CW.holes _ hx
    simp only [Expr.fvar.injEq] at hxe
    obtain ⟨h1, rfl⟩ := hxe
    have hcvi' : (s.p.members.map (·.cvT))[t]? = some cv := hcvi
    rw [List.getElem?_map] at hcvi'
    obtain ⟨ms, hmsi, rfl⟩ := Option.map_eq_some_iff.mp hcvi'
    refine ⟨t, (List.getElem?_eq_some_iff.mp hmsi).1, h1, ?_⟩
    rw [blkMem_of_getElem? hmsi]
    exact hty

/-- **An ordinary field's value at the fill lies in its walked domain** (in any model `M''`
agreeing with the pre-block one): the signature's ordinary prefix `sv` fits its domains
(`TSig.sig.S`), which are the walked outputs read in the pre-block model (`SpecWF.fnOf_read`);
the output names no member (the field is ordinary), and of the earlier fields only ordinary ones
(U4), which the two fills hold alike. -/
theorem _root_.ConLeche.SpecWF.ordFit (W : ConLeche.SpecWF env s) {t j i₀ : Nat}
    {nds : List Expr} {cur : Expr}
    (CW : ConLeche.CtorWalk (s.env₁ env) s.p i₀ j (blkCtor s.p i₀ j) nds cur)
    (htyN : (ctorAt s.g t j).tyN = (ConLeche.closeTelescope nds (s.p.nP + s.p.k) cur).replaceFVars
      (ConLeche.nestHoleImg (rootCtx s.p (s.env₁ env)) []))
    (hlen : nds.length = (ctorAt s.g t j).nF) (hcur : Frame (s.p.nP + s.p.k + nds.length) cur)
    (hnds : ∀ l nd, nds[l]? = some nd → Frame (s.p.nP + s.p.k + l) nd ∧
      nd.constsResolve (s.env₁ env) = true)
    (hkind : ∀ l nd, nds[l]? = some nd → ((ctorAt s.g t j).kinds.getD l .ordinary = .ordinary ↔
      nd.nestOcc s.p.memberNames s.p.nP (s.p.nP + s.p.k) = false))
    (m : EnvModel V env) {M'' : Name → List Nat → V} (hag : AgreeOn env m.M M'') {φ₀ : Name → Nat}
    {ps : List V} (hps₁ : ps.length = s.p.nP) (hs : List V) {sv : List V}
    (hS : OFits ((runTSig m.M φ₀ s.g ps).od t j) (kindsB (ctorAt s.g t j)) [] sv) {n₀ l : Nat}
    {nd : Expr} (hnd : nds[l]? = some nd) (hkl : (kindsB (ctorAt s.g t j))[l]? = some false)
    (hlo : ((kindsB (ctorAt s.g t j)).take l).count false < n₀) :
    (fillW (kindsB (ctorAt s.g t j)) (sv.take n₀)).getD l empty ∈ˢ
      eval M'' φ₀ (blockFrame s.p.nP s.p.k ps hs (fillW (kindsB (ctorAt s.g t j)) (sv.take n₀)))
        ρ₀ nd := by
  have hlK : l < (kindsB (ctorAt s.g t j)).length := (List.getElem?_eq_some_iff.mp hkl).1
  have hkl' : (kindsB (ctorAt s.g t j))[l] = false := by
    rw [List.getElem?_eq_getElem hlK] at hkl; exact Option.some.inj hkl
  have hsl := oFits_length hS
  have hol := count_take_lt hkl
  have hmem := oFits_mem _ [] sv l hS hkl
  rw [List.nil_append] at hmem
  rw [fillW_getD_ord hkl hlo]
  have hso : (sv.take (((kindsB (ctorAt s.g t j)).take l).count false)).length =
      ((kindsB (ctorAt s.g t j)).take l).count false := by
    simp only [List.length_take]; omega
  have hGl : ((fillW (kindsB (ctorAt s.g t j)) (sv.take (((kindsB (ctorAt s.g t j)).take l).count
      false))).take l).length = l := by
    simp only [List.length_take, fillW, wenc_length]; omega
  change _ ∈ˢ teleNth (fnOf m.M φ₀ s.g ps t j) (posO (kindsB (ctorAt s.g t j)) _) _ at hmem
  have fnr := W.fnOf_read htyN hlen hcur (fun l nd h => (hnds l nd h).1) m.M φ₀ hps₁ _ nd
    (by rw [hGl]; exact hnd)
  rw [hGl] at fnr
  rw [hso, posO_count_take _ l hlK hkl', teleNth_take, fnr] at hmem
  obtain ⟨⟨hndW, -, -⟩, hndR⟩ := hnds _ nd hnd
  have hord : nd.nestOcc s.p.memberNames s.p.nP (s.p.nP + s.p.k) = false :=
    (hkind _ nd hnd).mp ((kindsB_getElem_false hlK).mp hkl')
  rw [eval_congr_off (W.agreeOff hag) ρ₀ hndR hord] at hmem
  refine (eval_congr_ment (M := M'') (φ := φ₀) nd ρ₀ fun l' hlo' => ?_) ▸ hmem
  obtain ⟨z, hz, hzl⟩ := leaf_of_nestOcc' hlo'
  have hlt' : l' < s.p.nP + s.p.k + l := hzl ▸ Expr.fvarLeaves_lt_of_wscoped hndW z hz
  unfold blockFrame
  by_cases h1 : l' < s.p.nP
  · simp [h1]
  by_cases h2 : l' < s.p.nP + s.p.k
  · have := nestOcc_of_ment (names := s.p.memberNames) (Nat.le_of_not_lt h1) h2 nd hlo'
    rw [hord] at this; exact absurd this (by simp)
  simp only [h1, h2, ↓reduceIte]
  obtain ⟨i, rfl⟩ : ∃ i, l' = s.p.nP + s.p.k + i := ⟨l' - (s.p.nP + s.p.k), by omega⟩
  rw [show s.p.nP + s.p.k + i - (s.p.nP + s.p.k) = i by omega]
  have hi : i < l := by omega
  have hiK : i < (kindsB (ctorAt s.g t j)).length := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi, ← List.getD_eq_getElem?_getD]
  cases hki : (kindsB (ctorAt s.g t j))[i]
  · have hki' : (kindsB (ctorAt s.g t j))[i]? = some false := by
      rw [List.getElem?_eq_getElem hiK, hki]
    have hci : ((kindsB (ctorAt s.g t j)).take i).count false <
        ((kindsB (ctorAt s.g t j)).take l).count false := by
      have := count_take_lt (ks := (kindsB (ctorAt s.g t j)).take l) (i := i)
        (by rw [List.getElem?_take_of_lt hi]; exact hki')
      rwa [List.take_take, Nat.min_eq_left (Nat.le_of_lt hi)] at this
    rw [fillW_getD_ord hki' hci, fillW_getD_ord hki' (by omega)]
  · exfalso
    obtain ⟨ndi, hndi⟩ : ∃ ndi, nds[i]? = some ndi :=
      ⟨_, List.getElem?_eq_getElem (by rw [hlen, ← kindsB_length]; omega)⟩
    have hoc : ndi.nestOcc s.p.memberNames s.p.nP (s.p.nP + s.p.k) = true := by
      cases h : ndi.nestOcc s.p.memberNames s.p.nP (s.p.nP + s.p.k) with
      | true => rfl
      | false =>
        have := (kindsB_getElem_false hiK).mpr ((hkind i ndi hndi).mpr h)
        rw [hki] at this; exact absurd this (by simp)
    have hno := CW.u4_ment hcur (fun l nd h => (hnds l nd h).1) hnd hndi hi hoc
    rw [hlo'] at hno
    exact absurd hno (by simp)

omit [SetTheory V] in
theorem setFList_eq_setFs : ∀ (zs : List V) (σ : Nat → V) (i : Nat),
    Rules.setFList σ i zs = setFs σ i zs
  | [], σ, i => Rules.setFList_nil σ i
  | z :: zs, σ, i => by rw [Rules.setFList_cons, setFList_eq_setFs zs]; rfl

/-- **A recursive field's callee indices fit its class's index telescope**
(`SigTyping.ix_mem` for the run's signature, read in the pre-block model `m.M` at `φ₀`), from a
model `M'` of the formers' clauses (`hF`) agreeing with `m`: the walked field domain is inferred
to a type (`CtorWalk.sorts`), placed at the fill of the ordinary prefix (`walk_fvarsOk`,
`SpecWF.ordFit`), its body opened at the position `a` an inferred spine of the member's hole
(`Infer.openPis`), whose arguments fit the hole's type's telescope (`Infer.spine_fits`), the
member's index telescope (`SpecWF.crestHole`, `SpecWF.clsTy_eval`). -/
theorem _root_.ConLeche.SpecWF.ixMem (W : ConLeche.SpecWF env s)
    (hplainB : ∀ M ∈ s.g.cls, M.member.isSome = true)
    (m : EnvModel V env) (hoff : OffBase env m.M) (hcov : LfpCover m [])
    {M' : Name → List Nat → V} (hag : AgreeOn env m.M M')
    (hF : ∀ c, c < s.p.k → ∀ vals : List Nat, vals.length = s.p.lps.length →
      M' (blkMem s.p c).cvT.name vals ∈ˢ
        eval M' (Level.assign s.p.lps vals) σ₀ ρ₀ (blkMem s.p c).declared.type)
    {φ₀ : Name → Nat} {ps : List V} (hps : ps.length = s.g.nP)
    (hpf : FitsS (evalTele m.M φ₀ σ₀ s.p.nP ρ₀ (blkMem s.p 0).cvT.type) ps)
    {rof : Nat → Option Name} {rlvls : List Level}
    (L : Layout s.g (runTSig m.M φ₀ s.g ps).sig rof rlvls) :
    ∀ c j sv r a, c < (runTSig m.M φ₀ s.g ps).K → j < (runTSig m.M φ₀ s.g ps).nC c →
      (runTSig m.M φ₀ s.g ps).sig.S c j sv → r < (runTSig m.M φ₀ s.g ps).sig.nR c j →
      (runTSig m.M φ₀ s.g ps).sig.P c j sv r a →
      (runTSig m.M φ₀ s.g ps).sig.I ((runTSig m.M φ₀ s.g ps).sig.tg c j r)
        ((runTSig m.M φ₀ s.g ps).sig.ix c j sv r a) := by
  intro t j sv r a ht hj hS hr hP
  change OFits ((runTSig m.M φ₀ s.g ps).od t j) (kindsB (ctorAt s.g t j)) [] sv at hS
  change r < (kindsB (ctorAt s.g t j)).count true at hr
  change FitsS ((runTSig m.M φ₀ s.g ps).pt t j r
    (sv.take (ordBefore (kindsB (ctorAt s.g t j)) r))) a at hP
  change FitsS ((runTSig m.M φ₀ s.g ps).IT ((runTSig m.M φ₀ s.g ps).tg t j r))
    ((runTSig m.M φ₀ s.g ps).ix t j r (sv.take (ordBefore (kindsB (ctorAt s.g t j)) r)) a)
  change t < s.g.cls.length at ht
  change j < (s.g.ctors.getD t []).length at hj
  have hts : t < s.g.slots.length := L.lt_slots ht
  have hps₁ : ps.length = s.p.nP := by rw [hps, W.gnP]
  obtain ⟨mF, hagF, hoffF, -, -, hagF₁⟩ := W.formersModel m hoff hcov M' hag hF
  have hin := rulesInputsS_of mF hoffF φ₀
  have hpf' : FitsS ((BlockData.ofRun m.M s.p []).params φ₀) ps := hpf
  have hH := W.hsOf_mem m hoff hag hF hpf'
  obtain ⟨i₀, nds, cur, hmi₀, CW, htyN, hlen, hcur, hnds, hkind, htie, -⟩ :=
    W.ftOf_walked hplainB m hoff mF hagF hoffF hagF₁ hps hpf' hH ht hts hj
  obtain ⟨i, -, -, hmi, hik, hj', hnF, -, -⟩ := W.resOf_es (V := V) hplainB ht hts hj
  obtain rfl : i = i₀ := Option.some.inj (hmi.symm.trans hmi₀)
  -- the recursive field
  have hrl : r < (ctorAt s.g t j).recs.length := by rw [recs_length]; exact hr
  obtain ⟨⟨fi, t', tele⟩, hqr⟩ : ∃ e, (ctorAt s.g t j).recs[r]? = some e :=
    ⟨_, List.getElem?_eq_getElem hrl⟩
  have ht' : t' < s.g.cls.length := L.rec_lt ht hj (List.mem_of_getElem? hqr)
  obtain ⟨rhs, hrule⟩ := L.rule t ht j hj
  obtain ⟨-, fvs₀, res₀, ws, -, -, -, hop, hws, -⟩ := classGenRule_spec hrule
  obtain ⟨bs, w, ty, t₀, nd, hnd, rfl, hmt₀, hfn, ht₀, hwlen, hbsc, hwc, hPb, hPw, hBl, HR⟩ :=
    W.recField hplainB CW htyN hlen hcur hnds hkind htie hop hws hqr ht' hps
  have hpos := congrArg (·[r]?) (recs_fst (ctorAt s.g t j))
  simp only [List.getElem?_map, hqr, Option.map_some] at hpos
  obtain ⟨hkt, hcnt⟩ := recPos_of_filter _ r fi hpos.symm
  have hfiK : fi < (kindsB (ctorAt s.g t j)).length := (List.getElem?_eq_some_iff.mp hkt).1
  rw [ordBefore_of_recPos _ fi r hkt hcnt] at hP ⊢
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, ((kindsB (ctorAt s.g t j)).take fi).count false = n₀ := ⟨_, rfl⟩
  rw [hn₀] at hP ⊢
  -- the fill, and the shape at the block frame in `mF`
  have hFl : (fillW (kindsB (ctorAt s.g t j)) (sv.take n₀)).length = (ctorAt s.g t j).nF := by
    simp [fillW, wenc_length, kindsB_length]
  have R₂ := HR m.M φ₀ _ (hsOf M' φ₀ s.p ps) hFl
  have SW := shape_switch hPb hPw (W.agreeOff hagF) (φ₁ := φ₀) (φ₂ := φ₀) (fun _ _ => rfl) (ps := ps)
    (hs₁ := hsOf M' φ₀ s.p ps) (hs₂ := hsOf M' φ₀ s.p ps)
    (v₁ := fillW (kindsB (ctorAt s.g t j)) (sv.take n₀)) (v₂ := fillW (kindsB (ctorAt s.g t j)) (sv.take n₀)) (fun _ _ _ => rfl)
  have hP' := (FitsS_of_heq (by rw [List.length_map, hBl]) R₂.1 a).mp hP
  rw [SW.1] at hP'
  have hal : a.length = bs.length := hP'.length_eq
  have htg : (runTSig m.M φ₀ s.g ps).tg t j r = t' := by
    show genRecIdx (idRd s.g) (((ctorAt s.g t j).recs.getD _ default).2.1) = t'
    rw [List.getD_eq_getElem?_getD, hqr, Option.getD_some]
    exact genRecIdx_idRd (L.lt_slots ht')
  rw [htg]
  show FitsS _ ((ihB s.g t j r).2.map (eval m.M φ₀ (setFs (setFs σ₀ 0 (xs0 s.g ps ++ _))
    (s.g.pre.length + (ctorAt s.g t j).nF) a) ρ₀))
  rw [R₂.2 a hal, SW.2 a hal]
  -- the class's index telescope: member `t₀`'s former's body at the parameters
  obtain ⟨i', -, hmi', hnI, key⟩ := W.clsTy_eval hplainB hps ht'
  obtain rfl : t₀ = i' := Option.some.inj (hmt₀.symm.trans hmi')
  change FitsS (evalTele m.M φ₀ (setFs σ₀ 0 ps) (s.g.cls.getD t' default).nIdx ρ₀ (clsTy s.g t')) _
  rw [key m.M φ₀, hnI]
  obtain ⟨hTres, hTf, -, -, ⟨uT, bsT, hstT, -⟩⟩ := W.formerFacts ht₀
  rw [evalTele_congr_M hagF _ _ (piBody_constsResolve _ hTres)]
  -- the crest, placed at the fill's frame
  generalize hFdef : fillW (kindsB (ctorAt s.g t j)) (sv.take n₀) = F at hP' hFl ⊢
  have hok : ∀ ms ∈ s.p.members, ConLeche.ConstOk env ms.cvT := fun ms hms => by
    obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hms
    exact (W.former c _ (List.getElem?_eq_getElem hc)).1
  have hbody : ∀ t, t < s.p.k → ∃ (u : Level) (bs : List Expr),
      (blkMem s.p t).cvT.type.stripPis (s.p.nP + (blkMem s.p t).nIdx) = some (bs, .sort u) ∧
      ∀ ψ : Name → Nat, u.eval ψ = s.p.resSort.eval ψ :=
    fun t ht => (W.former t _ (blkMem_getElem? ht)).2
  obtain ⟨hokC, -⟩ := W.ctor i j _ _ (blkMem_getElem? hik) (blkCtor_getElem? hj')
  obtain ⟨rest0, hop0, -⟩ := W.canonParams
  obtain ⟨tyC, uC, hinfC, hsortC⟩ := CW.isType
  obtain ⟨hfrC, hdom⟩ := crest_frameDomAt m mF hoff hagF hoffF hok hbody
    (fun t ht ψ ps => W.formerParsFit m hoff ht ψ ps) (by omega) hop0 CW.holes hokC.noFvar
    hokC.closed CW.crest hinfC hsortC φ₀ hpf' hH
  have hσC : FvarsOk mF.M φ₀ (blockFrame s.p.nP s.p.k ps (hsOf M' φ₀ s.p ps) F)
      (rootCrest s.p (s.env₁ env) i j) := by
    have h0 := (hdom _ rfl).1
    refine Rules.FvarsOk.congr_below (fun z hz => ?_) hfrC.1 h0
    unfold blockFrame
    by_cases h1 : z < s.p.nP
    · simp [h1]
    · simp [h1, hz]
  -- the walked domains up to the field, placed
  obtain ⟨fvs, restW, hopW, hsorts⟩ := CW.sorts
  have hfiN : fi < (blkCtor s.p i j).2 := by rw [← hnF, ← kindsB_length]; exact hfiK
  have hfit : ∀ l nd', l < fi → (ctorAt s.g t j).kinds.getD l .ordinary = .ordinary →
      nds[l]? = some nd' → blockFrame s.p.nP s.p.k ps (hsOf M' φ₀ s.p ps) F
        (s.p.nP + s.p.k + l) ∈ˢ eval mF.M φ₀ (blockFrame s.p.nP s.p.k ps (hsOf M' φ₀ s.p ps) F)
          ρ₀ nd' := by
    intro l nd' hl ho hnd'
    have hlK : l < (kindsB (ctorAt s.g t j)).length := by omega
    have hkl : (kindsB (ctorAt s.g t j))[l]? = some false := by
      rw [List.getElem?_eq_getElem hlK, (kindsB_getElem_false hlK).mpr ho]
    have hlo : ((kindsB (ctorAt s.g t j)).take l).count false < n₀ := by
      rw [← hn₀]
      have := count_take_lt (ks := (kindsB (ctorAt s.g t j)).take fi) (i := l)
        (by rw [List.getElem?_take_of_lt hl]; exact hkl)
      rwa [List.take_take, Nat.min_eq_left (Nat.le_of_lt hl)] at this
    have h := W.ordFit CW htyN hlen hcur hnds hkind m hagF hps₁ (hsOf M' φ₀ s.p ps) hS hnd' hkl hlo
    rw [hFdef] at h
    have hfr : blockFrame s.p.nP s.p.k ps (hsOf M' φ₀ s.p ps) F (s.p.nP + s.p.k + l) =
        F.getD l empty := by
      simp [blockFrame, show ¬ (s.p.nP + s.p.k + l < s.p.nP) by omega,
        show ¬ (s.p.nP + s.p.k + l < s.p.nP + s.p.k) by omega]
    rw [hfr]; exact h
  have hU4 : ∀ f l nd' ndl, nds[f]? = some nd' → nds[l]? = some ndl → l < f →
      ¬ (ctorAt s.g t j).kinds.getD l .ordinary = .ordinary →
      nd'.nestOcc [] (s.p.nP + s.p.k + l) (s.p.nP + s.p.k + l + 1) = false := by
    intro f l nd' ndl hf hl hlt ho
    have hoc : ndl.nestOcc s.p.memberNames s.p.nP (s.p.nP + s.p.k) = true := by
      cases h : ndl.nestOcc s.p.memberNames s.p.nP (s.p.nP + s.p.k) with
      | true => rfl
      | false => exact absurd ((hkind l ndl hl).mpr h) ho
    exact CW.u4_ment hcur (fun l nd h => (hnds l nd h).1) hf hl hlt hoc
  obtain ⟨D, nd', hfvD, hnd', hE, hfrD, hDlow, -, hσD, hWD⟩ :=
    walk_fvarsOk mF hin CW.walk hfrC hcur (fun l nd h => (hnds l nd h).1) hopW
      (fun i hi => by
        obtain ⟨fv, ty, u, h1, h2, h3, -⟩ := hsorts i hi
        exact ⟨fv, ty, u, h1, h2, h3⟩)
      _ hU4 hσC hfiN hfit fi (Nat.le_refl _)
  rw [hnd] at hnd'
  obtain rfl := Option.some.inj hnd'
  -- the walked field's body, opened at the position, is an inferred spine of the hole
  obtain ⟨fv, tyI, uI, hfv, hinfI, hrdI, -⟩ := hsorts fi hfiN
  rw [hfvD] at hfv
  obtain rfl := Option.some.inj hfv
  change Rules.Infer _ _ _ D tyI at hinfI
  have hok' : CloseOk closeTelescope (s.p.nP + s.p.k + fi) bs w :=
    closeOk_of_fvarsBelow hbsc hwc (hnds _ _ hnd).1.1.fvarsBelow
  obtain ⟨xsB, restB, hopB, hErest, -⟩ := open_of_erasedEq_closeTelescope bs _ w D hbsc hwc hE
  obtain ⟨S', v, hinfR, -⟩ := Rules.Infer.openPis bs.length hinfI hrdI hopB
  have hstD : (D.stripPis bs.length).isSome = true := by
    rw [stripPis_isSome_erasedEq _ hE]; exact stripPis_closeTelescope bs _ w
  have hfitD : FitsS (evalTele mF.M φ₀ (blockFrame s.p.nP s.p.k ps (hsOf M' φ₀ s.p ps) F)
      bs.length ρ₀ D) a := by
    rw [evalTele_erasedEq _ _ _ _ hE, (evalTele_closeTelescope ρ₀ bs hok').1]; exact hP'
  obtain ⟨hfrR, hσR, -⟩ := Rules.openPisAtFvars_sem bs.length a _ hopB hfrD hstD hal hσD hWD.1 hfitD
  obtain ⟨hfnE, hlenE, hargE⟩ := erasedEq_getApp restB w hErest
  rw [hfn] at hfnE
  obtain ⟨ty'', hfnR⟩ : ∃ ty'', restB.getAppFn = .fvar (s.p.nP + t₀) ty'' := by
    cases h : restB.getAppFn <;> rw [h] at hfnE <;> simp [Expr.ErasedEq] at hfnE
    exact ⟨_, by rw [hfnE]⟩
  -- the hole's annotation: its former's type at the parameter variables
  have hinD : (s.p.nP + t₀, ty'') ∈ D.fvarLeaves := by
    rcases ConLeche.Verify.openPisAtFvars_leaves bs.length hopB _
        (Or.inl (mem_fvarLeaves_getAppFn restB hfnR)) with h | h
    · exact h
    · exfalso
      obtain ⟨l, hl⟩ := List.getElem?_of_mem h
      obtain ⟨ty3, h3⟩ := (openPisAtFvars_vars _ hopB).2 l _ hl
      simp only [Expr.fvar.injEq] at h3
      omega
  obtain ⟨t'', -, ht'', hinst⟩ := W.crestHole hik hj' CW _
    (hDlow _ hinD (by simp only; omega)) (by simp only; omega)
  obtain rfl : t₀ = t'' := by simp only at ht''; omega
  simp only at hinst
  obtain ⟨hfvl, hvP⟩ := openPisAtFvars_vars s.p.nP hop0
  have hn : restB.getAppArgs.length = (blkMem s.p t₀).nIdx := by
    rw [hlenE, hwlen]
    simp only [ConLeche.BlockShape.nIdxs, blkMem, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem ht₀, Option.map_some, Option.getD_some]
  have hstT' : ((blkMem s.p t₀).cvT.type.stripPis ((rootFvs s.p).length +
      (blkMem s.p t₀).nIdx)).isSome = true := by rw [hfvl, hstT]; rfl
  have hfb : ∀ x ∈ rootFvs s.p, x.looseBVarsBounded 0 = true := fun x hx => by
    obtain ⟨l, hl⟩ := List.getElem?_of_mem hx
    obtain ⟨ty4, rfl⟩ := hvP l x hl
    rfl
  obtain ⟨hstty, htele, -⟩ := evalTele_instPisWith (M := mF.M) (φ := φ₀)
    (σ := Rules.setFList (blockFrame s.p.nP s.p.k ps (hsOf M' φ₀ s.p ps) F)
      (s.p.nP + s.p.k + fi) a) (rootFvs s.p) (n := (blkMem s.p t₀).nIdx) ρ₀ hfb hstT' hinst
  have hrestE : Expr.mkAppN (.fvar (s.p.nP + t₀) ty'') restB.getAppArgs = restB := by
    rw [← hfnR]; exact Expr.mkAppN_getApp restB
  generalize restB.getAppArgs = args at hrestE hn hargE hlenE
  subst hrestE
  have hfitsA := Rules.Infer.spine_fits mF hin args (h := .fvar (s.p.nP + t₀) ty'')
    (T := ty'') hinfR hfrR (fun tf h => Rules.Infer.fvar_eq h)
    (by rw [hn]; exact hstty) _ hσR
  rw [hn, htele] at hfitsA
  -- at the parameters' values, and the arguments read at the position
  have hpsE : (rootFvs s.p).map (eval mF.M φ₀ (Rules.setFList (blockFrame s.p.nP s.p.k ps
      (hsOf M' φ₀ s.p ps) F) (s.p.nP + s.p.k + fi) a) ρ₀) = ps := by
    refine List.ext_getElem (by rw [List.length_map, hfvl, hps₁]) fun l h1 h2 => ?_
    rw [List.length_map, hfvl] at h1
    obtain ⟨ty4, h4⟩ := hvP l _ (List.getElem?_eq_getElem (by rw [hfvl]; exact h1))
    rw [List.getElem_map, h4, Nat.zero_add, eval_fvar, Rules.setFList_lt _ _ (by omega)]
    simp [blockFrame, h1, List.getElem?_eq_getElem h2]
  rw [hpsE, hfvl, evalTele_fvar_irrel _ σ₀ _ _ (hasFvar_piBody _ hTf)] at hfitsA
  rwa [List.ext_getElem (l₁ := args.map (eval mF.M φ₀ (Rules.setFList (blockFrame s.p.nP s.p.k ps
    (hsOf M' φ₀ s.p ps) F) (s.p.nP + s.p.k + fi) a) ρ₀)) (l₂ := w.getAppArgs.map (eval mF.M φ₀ (setFs (blockFrame s.p.nP s.p.k ps
    (hsOf M' φ₀ s.p ps) F) (s.p.nP + s.p.k + fi) a) ρ₀)) (by simp [hlenE]) fun l h1 h2 => by
      simp only [List.getElem_map, setFList_eq_setFs]
      exact eval_erasedEqP _ _ _ (hargE l _ _ (List.getElem?_eq_getElem (by simpa using h1))
        (List.getElem?_eq_getElem (by simpa using h2)))] at hfitsA

end Spec

end ConLeche.Unique
