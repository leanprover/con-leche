module

public import ConLeche.Model.Inductives.Rules
import ConLeche.Verify.Inductives.BlockShapeInv

public section

/-!
# The block's projection tables

Every projection table the install pushes belongs to a structure-like member: one with one
constructor and no indices (`projected`).  At `env₂` every table is well-headed
(`Stored.projections`, `ProjOkT`): a new table's structure and constructor are stored, under
unreserved names, with the table's levels and arity (`Stored.head`).  `Stored.tower` reduces
the tower law `TowerOk` at `env₂` to the laws of the new tables, which `Stored.tableLaws`
(`Model/Inductives/Projection.lean`) proves.
-/

namespace ConLeche.Model.IndSig
open Sem SetTheory

universe w
variable {V : Type w} [SetTheory V] {env env₂ : Env} {block : List ConstantInfo}
  {raw : BlockShape} (I : IndSig env block raw env₂)

/-- **Every new table is a structure-like member's**: the member has one constructor and no
indices, and the table lists the projection bodies of that constructor's type. -/
theorem projected {t : ProjTable} (ht : t ∈ I.tables) :
    ∃ i : Fin I.p.members.length, ∃ c : ConstantVal × Nat,
      I.p.members[i.val].ctors = [c] ∧ I.p.members[i.val].nIdx = 0 ∧
      structProjBodies I.p.members[i.val].declared.name I.p.nP c.2 c.1.type = some t.bodies ∧
      t = ⟨I.p.members[i.val].declared.name, I.p.lps, I.p.nP, c.1.name, c.2, t.bodies⟩ := by
  have proj := I.projections
  have sub : ∀ m ∈ I.p.projMembers, m ∈ I.p.members := fun _ h => mem_projMembers h
  generalize I.p.projMembers = ms at proj sub
  generalize I.tables = ts at proj ht
  induction ms generalizing ts with
  | nil =>
    have eq : [] = ts := Option.some.inj proj
    rw [← eq] at ht
    exact nomatch ht
  | cons m ms ih =>
    have tail : ∀ a ∈ ms, a ∈ I.p.members := fun _ h => sub _ (List.mem_cons_of_mem _ h)
    cases hc : m.structCtor? with
    | none =>
      rw [blockTables_cons_none hc] at proj
      exact ih tail ts proj ht
    | some c =>
      obtain ⟨b, rest, hb, eq, rfl⟩ := blockTables_cons_some hc proj
      rcases List.mem_cons.mp ht with rfl | h
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (sub m List.mem_cons_self)
        refine ⟨⟨i, hi⟩, c, ?_, ?_, hb, rfl⟩ <;>
          unfold MemberShape.structCtor? at hc <;> split at hc <;> simp_all
      exact ih tail rest eq h

/-- A name outside the reserved basis names has its `rec` child outside them too. -/
theorem reservedRec {n : Name} (h : reservedBasisNames.contains n = false) :
    reservedBasisNames.contains (n.str "rec") = false := by
  simp +decide [reservedBasisNames, eqName, eqReflName, natName, natZeroName, natSuccName,
    emptyName, falseName, quotName, quotMkName, quotLiftName, quotIndName, quotSoundName] at h ⊢
  exact ⟨h.1, h.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩

variable {I} (S : I.Stored)
include S

theorem Stored.unreserved {n : Name} (h : n ∈ (blockConstants I.p).map (·.name)) :
    reservedBasisNames.contains n = false := by
  obtain ⟨ci, hc, rfl⟩ := List.mem_map.mp h
  exact S.reserved ci hc

/-- A new table's head data (`TableHead`) at `env₂`. -/
theorem Stored.head {t : ProjTable} (ht : t ∈ I.tables) : TableHead env₂ t := by
  have ⟨i, c, hc, _, _, eq⟩ := I.projected ht
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (show c ∈ I.p.members[i.val].ctors by simp [hc])
  let k : Fin I.p.members[i.val].ctors.length := ⟨j, hj⟩
  have free : reservedBasisNames.contains I.p.members[i.val].declared.name = false := by
    apply S.unreserved
    rw [Cached.blockConstants_names]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem _)))
  rw [eq]
  refine ⟨free, reservedRec free, ?_, ⟨_, I.caps i, ?_, I.declaredLevels i⟩,
    ⟨_, _, S.constructor i k, (I.ctor i k).levels, ?_⟩⟩
  · apply S.unreserved
    rw [Cached.blockConstants_names]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem
      (List.mem_flatten.mpr ⟨_, List.mem_map_of_mem (List.getElem_mem i.isLt), List.getElem_mem hj⟩)))
  · have h := S.former i
    rw [(I.memberAt i).name] at h
    exact h
  · have ⟨_, _, strip, _⟩ := (I.ctor i k).run.2.1
    exact Option.isSome_iff_exists.mpr ⟨_, strip⟩

/-- A table found at `env₂` is `env`'s or a new one. -/
theorem Stored.table {T : Name} {t : ProjTable} (wf : EnvWF env)
    (h : env₂.findTable? T = some t) : env.findTable? T = some t ∨ t ∈ I.tables := by
  have ext := (S.constants wf).table T
  rw [← ext]
  have ht : env₂.tables = I.tables.reverse ++ env.tables := congrArg Env.tables S.layout
  have hs := (Env.findTable?_mem h).2.2
  unfold Env.findTable? at h
  rw [ite_eq_left hs, ht, List.find?_append] at h
  cases e : I.tables.reverse.find? (·.structName == T) with
  | some x =>
    rw [e] at h
    obtain rfl := Option.some.inj h
    exact .inr (List.mem_reverse.mp (List.mem_of_find?_eq_some e))
  | none =>
    rw [e] at h
    exact .inl ((ite_eq_left hs).trans (show env.tables.find? (·.structName == T) = some t from h))

/-- **Every table at `env₂` is well-headed** (`ProjOkT`). -/
theorem Stored.projections (m : EnvModel V env) : ProjOkT env₂ := by
  intro T t h
  rcases S.table m.wf h with old | new
  · exact TableHead.mono (fun _ _ _ => S.keep _ _) (m.laws.proj_ok _ _ old)
  exact S.head new

/-- **The tower law at `env₂`** (`TowerOk`), given the table and entry laws of the new tables;
`env`'s tables keep theirs. -/
theorem Stored.tower (m : EnvModel V env) {N : Name → List Nat → V} (ag : AgreeOn env m.M N)
    (ψ : Name → Nat)
    (new : ∀ t ∈ I.tables, TowerTableLaw env₂ N ψ t.structName t ∧
      ∀ i, i < t.numFields → TowerEntryLaw env₂ N ψ t.structName i (t.entry i)) :
    TowerOk env₂ N ψ := by
  have ext := S.constants m.wf
  have old := towerOkS_ext ext m.wf m.laws.proj_ok ag (m.laws.tower_ok ψ)
  constructor
  · intro T t h
    rcases S.table m.wf h with prior | added
    · exact old.table _ _ ((ext.table T).trans prior)
    rw [← (Env.findTable?_mem h).2.1]
    exact (new t added).1
  intro T i e h
  obtain ⟨t, ht, hi, rfl⟩ := Env.findProj?_some h
  rcases S.table m.wf ht with prior | added
  · exact old.entry _ _ _ (Env.findProj?_of_table ((ext.table T).trans prior) hi)
  rw [← (Env.findTable?_mem ht).2.1]
  exact (new t added).2 _ hi

end ConLeche.Model.IndSig
