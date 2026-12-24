module

public import ConLeche.Model.Inductives.ClassIndices
public import ConLeche.Verify.Inductives.PosDerivInv
import ConLeche.Verify.Inductives.NestContInv

public section

/-!
# A container frame sits at a recorded block

At a nested field the positivity walk opens a container frame: a group `grp` of members of a
container block, at the levels `us` and the parameters `ds`, each member with its instance
type.  `FrameAt` collects what the support proof reads about such a frame: the model's
recorded block `D` whose members are the group, `D`'s ownership and shape, and the checks the
walk ran on the key (`nestInstType`, `familyKeyCheck`).  `frameAt` finds `D` through the
model's coverage (`LfpCover`); `install` reads `D`'s constructors off the environment.  The
other `Support*` files state their results at a `FrameAt`.
-/

namespace ConLeche.Model

variable {lim : Nat}
open Sem SetTheory SetModel Tower

universe w
variable {V : Type w} [SetTheory V] {E : Env} {m : EnvModel V E} {D : LfpDatum V}
  {ctx : NestCtx} {prog : List NestHole} {us : List Level} {ds : List Expr} {grp : List (Name × Expr)}

/-- **The frame `(us, ds, grp)` sits at the recorded block `D`**: `D` is one of the model's blocks,
its members are the group's names, and every group member passed the walk's instance-type
and key checks. -/
structure FrameAt (lim : Nat) (m : EnvModel V E) (ctx : NestCtx) (prog : List NestHole)
    (us : List Level) (ds : List Expr) (grp : List (Name × Expr)) (D : LfpDatum V) : Prop where
  stored : D ∈ m.lfpBlocks
  own : LfpOwn E D
  width : D.N = D.k
  count : D.names.length = D.k
  names : D.names.Nodup
  /-- The group's names are `D`'s members. -/
  members : ∀ n, n ∈ grp.map (·.1) ↔ n ∈ D.names
  /-- The walk context's lookup is the environment's. -/
  lookup : ∀ n, ctx.find? n = E.find? n
  /-- Every group member's instance type is the one the walk computed. -/
  inst : ∀ p ∈ grp, ∃ nI, nestInstType (m := CheckM) ctx (pureOps (.verified lim)) E
    (ctx.hiAt prog.length) ⟨p.1, us, ds⟩ = .ok (nI, p.2)
  /-- Every group member's key check passed. -/
  key : ∀ p ∈ grp, familyKeyCheck (pureOps (.verified lim)) E ctx.find?
    (ctx.hiAt prog.length) p.1 us ds = .ok ()
  levels : us.length = D.lps.length
  params : ds.length = D.nP
  nodup : (grp.map (·.1)).Nodup

namespace FrameAt lim

variable (F : FrameAt lim m ctx prog us ds grp D)
include F

theorem memberAt {c : Nat} (hc : c < D.k) :
    D.member c = D.names[c]'(F.count.symm ▸ hc) := by
  unfold LfpDatum.member
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (F.count.symm ▸ hc), Option.getD_some]

theorem member_mem {c : Nat} (hc : c < D.k) : D.member c ∈ grp.map (·.1) :=
  (F.members _).mpr (F.memberAt hc ▸ List.getElem_mem _)

theorem member_index {p : Name × Expr} (hp : p ∈ grp) :
    D.names.idxOf p.1 < D.k ∧ D.member (D.names.idxOf p.1) = p.1 := by
  have lt := List.idxOf_lt_length_of_mem ((F.members _).mp (List.mem_map_of_mem hp))
  have hi : D.names.idxOf p.1 < D.k := F.count ▸ lt
  exact ⟨hi, (F.memberAt hi).trans (List.getElem_idxOf lt)⟩

/-- Member `c`'s position in the group. -/
@[expose] def index (grp : List (Name × Expr)) (D : LfpDatum V) (c : Nat) :=
  (grp.map (·.1)).idxOf (D.member c)

theorem index_lt {c : Nat} (hc : c < D.k) : index grp D c < grp.length := by
  have h := List.idxOf_lt_length_of_mem (F.member_mem hc)
  rwa [List.length_map] at h

theorem index_name {c : Nat} (hc : c < D.k) :
    (grp[index grp D c]'(F.index_lt hc)).1 = D.member c := by
  have h := List.getElem_idxOf (xs := grp.map (·.1)) (x := D.member c)
    (by rw [List.length_map]; exact F.index_lt hc)
  rwa [List.getElem_map] at h

theorem index_member {c : Nat} (hc : c < D.k) :
    D.names.idxOf (grp[index grp D c]'(F.index_lt hc)).1 = c := by
  rw [F.index_name hc, F.memberAt hc]
  exact F.names.idxOf_getElem c (F.count.symm ▸ hc)

omit F in
/-- **A member's constructors, as its container lists them**: the container's parameter count
is `D.nP`, and its list has `D`'s constructors with their names and field counts. -/
theorem constructorRows (own : LfpOwn E D) (read : LfpCtorReads E m.M D)
    {c : Nat} (hc : c < D.k) {np : Nat} {cs : List (ConstantVal × Nat)}
    (ct : nestContainer (envCtx E) (D.member c) = some (np, cs)) :
    np = D.nP ∧ cs.length = D.nctors c ∧ ∀ j (hj : j < cs.length),
      ∃ dest, E.find? (D.ctorName c j) = some (.ctorInfo cs[j].1 D.nP (D.nF c j) dest) ∧
        D.ctorName c j = cs[j].1.name ∧ D.nF c j = cs[j].2 := by
  have ⟨p, L, eq, len, each⟩ := own.ctors c hc
  rw [ct, Option.some.injEq, Prod.mk.injEq] at eq
  obtain ⟨rfl, rfl⟩ := eq
  have ok := read.2 c hc
  have np' : np = D.nP := by
    cases cs with
    | nil =>
      have ⟨_, _, _, _, h, _⟩ := own.noCtors c hc np ct
      exact h.symm
    | cons a as =>
      have h : 0 < (a :: as).length := by simp
      have ⟨_, _, hf, _⟩ := ok 0 (len ▸ h)
      have ⟨_, he⟩ := each 0 h
      rw [hf, Option.some.injEq, ConstantInfo.ctorInfo.injEq] at he
      exact he.2.1.symm
  refine ⟨np', len, fun j hj => ?_⟩
  have ⟨cv, dest, hf, _⟩ := ok j (len ▸ hj)
  have ⟨_, h⟩ := each j hj
  rw [hf, Option.some.injEq, ConstantInfo.ctorInfo.injEq] at h
  obtain ⟨rfl, _, nf, _⟩ := h
  exact ⟨dest, hf, (Env.find?_name hf).symm, nf⟩

/-- `constructorRows` at the walk's context. -/
theorem install {c : Nat} (hc : c < D.k) {np : Nat} {cs : List (ConstantVal × Nat)}
    (ct : nestContainer ctx (D.member c) = some (np, cs)) :
    np = D.nP ∧ cs.length = D.nctors c ∧ ∀ j (hj : j < cs.length),
      ∃ dest, E.find? (D.ctorName c j) = some (.ctorInfo cs[j].1 D.nP (D.nF c j) dest) ∧
        D.ctorName c j = cs[j].1.name ∧ D.nF c j = cs[j].2 :=
  constructorRows F.own (m.lfp_ok D F.stored).2.2.2.1 hc ((nestContainer_ctx F.lookup _).symm.trans ct)

end FrameAt lim

/-- **Every container frame of the walk sits at a recorded block**, by the model's coverage. -/
theorem frameAt (cover : LfpCover m ctx.names) (lookup : ∀ n, ctx.find? n = E.find? n)
    (ne : grp ≠ [])
    (outside : ctx.names.contains (grp.headD default).1 = false ∧ (grp.headD default).1 ≠ quotName)
    (ct : ∃ cs, nestContainer ctx (grp.headD default).1 = some (ds.length, cs))
    (nd : (grp.map (·.1)).Nodup)
    (inst : ∀ p ∈ grp, ∃ nI, nestInstType (m := CheckM) ctx (pureOps (.verified lim)) E
      (ctx.hiAt prog.length) ⟨p.1, us, ds⟩ = .ok (nI, p.2))
    (mates : grp.map (·.1) = (grp.headD default).1 :: nestFrameMates ctx (grp.headD default).1)
    (key : ∀ p ∈ grp, familyKeyCheck (pureOps (.verified lim)) E ctx.find?
      (ctx.hiAt prog.length) p.1 us ds = .ok ()) :
    ∃ D, FrameAt lim m ctx prog us ds grp D := by
  have hh := headD_mem_of_ne_nil ne
  have ⟨_, h⟩ := inst _ hh
  have ⟨cv, caps, _, hf, _, facts⟩ := nestInstType_inv h
  have hf' : E.find? (grp.headD default).1 = some (.indInfo cv caps) := by
    rwa [lookup] at hf
  have ⟨D, hD, c, hc, he⟩ := cover.cover _ cv caps hf' (by simpa using outside.1) outside.2
  have ok := m.lfp_ok D hD
  have ⟨_, _, hd, levels, _⟩ := ok.2.2.1 c hc
  rw [he, hf', Option.some.injEq, ConstantInfo.indInfo.injEq] at hd
  have lb : nestBlockOf ctx (grp.headD default).1 = D.names := by
    unfold nestBlockOf
    rw [hf]
    exact cover.all _ hD _ hc cv caps (he.symm ▸ hf')
  have mem : (grp.headD default).1 ∈ D.names := by
    rw [← he]
    unfold LfpDatum.member
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ((cover.len D hD).symm ▸ hc)]
    exact List.getElem_mem _
  have members : ∀ n, n ∈ grp.map (·.1) ↔ n ∈ D.names := by
    intro n
    rw [mates]
    simp only [nestFrameMates, lb, List.mem_cons, List.mem_filter, List.mem_eraseDups, bne_iff_ne]
    constructor
    · rintro (rfl | ⟨hn, _⟩)
      · exact mem
      exact hn
    · intro hn
      by_cases h : n = (grp.headD default).1
      · exact Or.inl h
      exact .inr ⟨hn, h⟩
  have own := cover.own D hD
  have ⟨cs, hs⟩ := ct
  rw [← he, nestContainer_ctx lookup] at hs
  have params := (FrameAt.constructorRows own ok.2.2.2.1 hc hs).1
  exact ⟨D, hD, own, cover.wid D hD, cover.len D hD, cover.nodup D hD, members,
    lookup, inst, key, facts.lvls.trans (congrArg List.length (hd.1 ▸ levels)), params, nd⟩

end ConLeche.Model
