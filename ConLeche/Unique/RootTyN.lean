module

import ConLeche.Verify.Inductives.BlockRunView
public import ConLeche.Model.Inductives.BlockStep
public import ConLeche.Unique.ReadPres
import ConLeche.Unique.Head
import ConLeche.Unique.Ctor
import ConLeche.Model.Inductives.BlockFormers
import ConLeche.Model.Inductives.BlockInstall
import ConLeche.Verify.Inductives.GenRecRun
import ConLeche.Verify.Inductives.GenRecScoped
import ConLeche.Verify.Inductives.BlockWF

public section

/-!
# A plain class's walked telescope is the root walk's output (task #643)

`classCtorOf` reads constructor `(t, j)`'s walked telescope `tyN` off the first entry of the
class's table under the constructor's name.  The constructors' names are fresh in `env₁`, so no
container frame records one (`Head.lean`), and the entry is the root frame's: the root walk's
normal form `v.nfs[i][j]` of the class's member `i`, read back (`RunView.tyN_root`).
-/

namespace ConLeche.Unique
open ConLeche.Model
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal BlockShape TargetMajor NestCtorNf
  pureOps mkFEnv)

/-- Positions in a list of lists whose flattening has distinct keys are determined by the key. -/
theorem getD_getElem?_inj {α β : Type} (f : α → β) :
    ∀ {L : List (List α)}, (L.flatten.map f).Nodup → ∀ {i j i' j' : Nat} {x x' : α},
      (L.getD i [])[j]? = some x → (L.getD i' [])[j']? = some x' → f x = f x' → i = i' ∧ j = j'
  | [], _, i, _, _, _, _, _, hx, _, _ => by simp at hx
  | l :: L, hnd, i, j, i', j', x, x', hx, hx', he => by
    rw [List.flatten_cons, List.map_append, List.nodup_append] at hnd
    obtain ⟨hl, hL, hdis⟩ := hnd
    have hout : ∀ {a : α} {i j : Nat}, (L.getD i [])[j]? = some a → f a ∈ L.flatten.map f := fun {a i j} h => by
      rw [List.getD_eq_getElem?_getD] at h
      cases hLi : L[i]? with
      | none => rw [hLi] at h; simp at h
      | some l' =>
        rw [hLi] at h
        exact List.mem_map_of_mem
          (List.mem_flatten.mpr ⟨l', List.mem_of_getElem? hLi, List.mem_of_getElem? h⟩)
    cases i with
    | zero =>
      cases i' with
      | zero =>
        simp only [List.getD_cons_zero] at hx hx'
        refine ⟨rfl, ?_⟩
        obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hx
        obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.mp hx'
        refine (List.Nodup.getElem?_inj (by simpa using hj) hl).mp ?_
        simp only [List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj',
          Option.map_some, he]
      | succ i' =>
        simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hx'
        exact absurd rfl (hdis _ (List.mem_map_of_mem (List.mem_of_getElem? hx)) _
          (he ▸ hout hx'))
    | succ i =>
      cases i' with
      | zero =>
        simp only [List.getD_cons_zero, List.getD_cons_succ] at hx hx'
        exact absurd rfl (hdis _ (List.mem_map_of_mem (List.mem_of_getElem? hx')) _
          (he ▸ hout hx))
      | succ i' =>
        simp only [List.getD_cons_succ] at hx hx'
        obtain ⟨h1, h2⟩ := getD_getElem?_inj f hL hx hx' he
        exact ⟨congrArg (· + 1) h1, h2⟩

theorem getD_map_snd {α β : Type} [Inhabited α] [Inhabited β] (L : List (List (α × β)))
    (i j : Nat) :
    ((L.getD i []).getD j default).2 = ((L.map (·.map (·.2))).getD i []).getD j default := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases L[i]? with
  | none => rfl
  | some o =>
    simp only [Option.map_some, Option.getD_some, List.getElem?_map]
    cases o[j]? <;> rfl

variable {env env₂ : Env} {block : List ConstantInfo} {p₀ : BlockShape}

/-- **Constructor `(t, j)`'s walked telescope is an entry of the final table** under the
constructor's name (`classCtorOf`'s datum). -/
theorem _root_.ConLeche.RunView.tyN_entry (v : RunView env block p₀ env₂)
    (R : ConLeche.GenStageRun .verified
      (mkFEnv (ConLeche.consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁)) v.p₁
      (ConLeche.blockNestedBit v.p₁ v.kinds) v.ctx.params v.st.ctorNfs.toList v.rd v.Ms block
      v.out)
    {t j : Nat} (hts : t < R.g.slots.length) (hj : j < (R.g.ctors.getD t []).length) :
    ∃ ctor e0, (R.g.cls.getD t default).ctors[j]? = some ctor ∧ e0 ∈ v.st.ctorNfs.toList ∧
      e0.ctor = ctor.1.name ∧ (ctorAt R.g t j).tyN = e0.ty := by
  have hx : (R.g.ctors.getD t [])[j]? = some (ctorAt R.g t j) := by
    unfold ctorAt genCtorAt
    rw [genClsOf_idRd hts, List.getD_eq_getElem?_getD (l := R.g.ctors.getD t []) (i := j),
      List.getElem?_eq_getElem hj]
    rfl
  generalize ctorAt R.g t j = x at hx ⊢
  obtain ⟨hlx, hallx⟩ := ConLeche.classesCtors_run R.hctors
  have htl : t < R.Ms.length := by
    refine Nat.lt_of_not_ge fun hge => ?_
    have : (R.g.ctors.getD t []) = [] := by
      show (R.ctors.getD t []) = []
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    rw [this] at hx; simp at hx
  obtain ⟨xs, hxs, hcs⟩ := hallx t (R.Ms[t]) (List.getElem?_eq_getElem htl)
  obtain ⟨hlc, hallc⟩ := ConLeche.classCtorsOf_run hcs
  have hxs' : R.g.ctors.getD t [] = xs := by
    show R.ctors.getD t [] = xs; rw [List.getD_eq_getElem?_getD, hxs]; rfl
  rw [hxs'] at hx
  have hjc : j < (R.Ms[t]).ctors.length := by
    have := (List.getElem?_eq_some_iff.mp hx).1
    rw [hlc] at this; exact this
  obtain ⟨x', hx', ⟨CR⟩⟩ := hallc j _ (List.getElem?_eq_getElem hjc)
  obtain rfl : x' = x := Option.some.inj (hx'.symm.trans hx)
  have hgc : R.g.cls.getD t default = R.Ms[t] := by
    show R.Ms.getD t default = _; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htl]; rfl
  have hE : CR.e0 ∈ CR.E := List.mem_of_getElem? (List.head?_eq_getElem?.symm.trans CR.he0)
  rw [CR.hE] at hE
  simp only [Nat.zero_add] at hE
  obtain ⟨hmem, hname⟩ := List.mem_filter.mp hE
  -- the class's table is a sub-list of the walk's
  obtain ⟨hlN, hallN⟩ := ConLeche.classesNfs_run R.hMs
  have htl' : t < v.Ms.length := by omega
  obtain ⟨nfs, hMt, hnfs⟩ := hallN t _ (List.getElem?_eq_getElem htl')
  have hMs : R.Ms.getD t default = { v.Ms[t] with nfs := nfs } := by
    rw [List.getD_eq_getElem?_getD, hMt]; rfl
  rw [hMs] at hmem
  refine ⟨(R.Ms[t]).ctors[j], CR.e0, by rw [hgc]; exact List.getElem?_eq_getElem hjc,
    ConLeche.targetMajorNfs_sub hnfs _ hmem, by simpa using hname, congrArg ConLeche.ClassCtor.tyN CR.hx⟩

/-- **The walk's final table at a block constructor's name is the root frame's entry**: member
`i`'s constructor `j`, at the root walk's normal form, read back. -/
theorem _root_.ConLeche.RunView.entry_root (v : RunView env block p₀ env₂) {e : NestCtorNf}
    (he : e ∈ v.st.ctorNfs.toList) (hA : e.ctor ∈ v.p₁.allCtors.map (·.1.name)) :
    ∃ i j x, (v.p₁.memberCtors.getD i [])[j]? = some x ∧ e.ctor = x.1.name ∧
      e.ty = ((v.nfs.getD i []).getD j default).replaceFVars (ConLeche.nestHoleImg v.ctx []) := by
  obtain ⟨hkm, -, -, -, -, -⟩ := blockInds_keeps v.hInd
  have hS : NoStoredCtor v.ctx (· ∈ v.p₁.allCtors.map (·.1.name)) := by
    intro n cv nPc nF T hf hA
    obtain ⟨c, hc, hcn⟩ := List.mem_map.mp hA
    have hfind : v.ctx.find? = v.env₁.find? := by
      have := ConLeche.blockNestCtx_inv v.hctx
      obtain ⟨_, _, _, _, _, h, -⟩ := this
      rw [h]; rfl
    rw [hfind] at hf
    have hn : cv.name = n := ConLeche.Env.find?_name hf
    have hc' : c ∈ v.p.allCtors := by unfold BlockShape.allCtors at hc ⊢; rwa [hkm] at hc
    unfold BlockShape.allCtors at hc'
    obtain ⟨l, hl, hcl⟩ := List.mem_flatten.mp hc'
    have hfr := ConLeche.checkBlockCtors_fresh v.hCtors l (by rw [hkm]; exact hl) c hcl
    rw [hcn, hn, hf] at hfr
    exact nomatch hfr
  obtain ⟨outs, hrun, -, hn⟩ := v.hPos
  unfold ConLeche.checkBlockPositivity at hrun
  rw [v.hctx] at hrun
  simp only [bind, Except.bind] at hrun
  split at hrun
  · simp at hrun
  split at hrun
  · simp at hrun
  rename_i r hr
  obtain ⟨outs₁, pos₁⟩ := r
  split at hrun
  · simp at hrun
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hrun
  obtain ⟨rfl, rfl⟩ := hrun
  rcases nestSeeds_grow hS _ _ _ v.hst e he with he | hn'
  · rcases nestRoot_new hS _ _ _ _ hr e he hA with he | ⟨i, j, x, hx, hc, ht⟩
    · simp at he
    · refine ⟨i, j, x, hx, hc, ?_⟩
      rw [ht, hn]
      congr 1
      exact getD_map_snd outs₁ i j
  · exact absurd hA hn'

/-- **A plain class's walked telescope is the root walk's output** (see the module docstring):
constructor `(t, j)` of the class of member `i` reads, as `tyN`, member `i`'s constructor `j`'s
root normal form, read back. -/
theorem _root_.ConLeche.RunView.tyN_root (v : RunView env block p₀ env₂)
    (R : ConLeche.GenStageRun .verified
      (mkFEnv (ConLeche.consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁)) v.p₁
      (ConLeche.blockNestedBit v.p₁ v.kinds) v.ctx.params v.st.ctorNfs.toList v.rd v.Ms block
      v.out)
    (hplainB : ∀ M ∈ v.Ms, M.member.isSome = true)
    {t j : Nat} (ht : t < R.g.cls.length) (hts : t < R.g.slots.length)
    (hj : j < (R.g.ctors.getD t []).length) {i : Nat}
    (hmi : (R.g.cls.getD t default).member = some i) :
    (ctorAt R.g t j).tyN =
      ((v.nfs.getD i []).getD j default).replaceFVars (ConLeche.nestHoleImg v.ctx []) := by
  obtain ⟨ctor, e0, hctor, he0, hn, hty⟩ := v.tyN_entry R hts hj
  obtain ⟨ms, -, -, -, -, hcctors, i', hmi', hmsi, -, -⟩ := v.memberAt R hplainB ht
  obtain rfl : i = i' := Option.some.inj (hmi.symm.trans hmi')
  obtain ⟨hkm, -, -, -, -, -⟩ := blockInds_keeps v.hInd
  have hL : (v.p₁.memberCtors.getD i [])[j]? = some ctor := by
    unfold BlockShape.memberCtors
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, hmsi]
    rw [hcctors] at hctor; exact hctor
  have hA : e0.ctor ∈ v.p₁.allCtors.map (·.1.name) := by
    rw [hn]
    refine List.mem_map_of_mem (List.mem_flatten.mpr ⟨ms.ctors, ?_, List.mem_of_getElem? (hcctors ▸ hctor)⟩)
    exact List.mem_map_of_mem (List.mem_of_getElem? hmsi)
  obtain ⟨i₂, j₂, x, hx, hn₂, hty₂⟩ := v.entry_root he0 hA
  have hnd : (v.p₁.memberCtors.flatten.map (·.1.name)).Nodup := by
    have := v.hndC
    unfold BlockShape.allCtors at this
    unfold BlockShape.memberCtors
    rwa [hkm]
  obtain ⟨rfl, rfl⟩ := getD_getElem?_inj (·.1.name) hnd hx hL (hn₂.symm.trans hn)
  rw [hty, hty₂]

end ConLeche.Unique
