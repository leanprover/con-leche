module

public import ConLeche.Kernel.Inductives.BlockInstall

public section

/-!
# A block's members and constructors, by index (task #646)

`blkMem p c` is member `c` of a block shape and `blkCtor p c j` its constructor `j` (the stored
constant and its field count), read with defaults past the ends; `ctorIx p` lists the
constructors' index pairs in install order and `ctorCI p` gives the stored constant at a pair,
so the constructors' environment is a list (`consBlockCtors_eq_list`).  Syntax only: the run
facts (`Verify/Inductives/BlockRunView`) and the model's block datum read them.
-/

namespace ConLeche

/-- Member `c` of a block shape. -/
@[expose] def blkMem (p : BlockShape) (c : Nat) : MemberShape := p.members.getD c default

/-- Constructor `j` of member `c`: its constant and its field count. -/
@[expose] def blkCtor (p : BlockShape) (c j : Nat) : ConstantVal × Nat :=
  (blkMem p c).ctors.getD j default

theorem blkMem_getElem? {q : BlockShape} {c : Nat} (hc : c < q.k) :
    q.members[c]? = some (blkMem q c) := by
  unfold blkMem
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]; rfl

theorem blkMem_mem {q : BlockShape} {c : Nat} (hc : c < q.k) : blkMem q c ∈ q.members :=
  List.mem_of_getElem? (blkMem_getElem? hc)

theorem memberNames_getD {q : BlockShape} {c : Nat} (hc : c < q.k) :
    q.memberNames.getD c .anonymous = (blkMem q c).cvT.name := by
  show (q.members.map (·.cvT.name)).getD c .anonymous = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, blkMem_getElem? hc]; rfl

theorem blkMem_of_getElem? {p : BlockShape} {t : Nat} {ms : MemberShape}
    (h : p.members[t]? = some ms) : blkMem p t = ms := by
  simp [blkMem, List.getD_eq_getElem?_getD, h]

theorem memberCtors_blk {p : BlockShape} {c : Nat} (hc : c < p.k) :
    p.memberCtors[c]? = some (blkMem p c).ctors := by
  simp only [BlockShape.memberCtors, List.getElem?_map, blkMem, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem hc]
  rfl

theorem blkCtor_getElem? {p : BlockShape} {c j : Nat} (hj : j < (blkMem p c).ctors.length) :
    (blkMem p c).ctors[j]? = some (blkCtor p c j) := by
  rw [List.getElem?_eq_getElem hj]
  simp [blkCtor, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

/-- A constructor list of the block is a member's, and its constructors are `blkCtor`s. -/
theorem memberCtors_blkCtor {p₁ : BlockShape} {ctorList : List (ConstantVal × Nat)} (h : ctorList ∈ p₁.memberCtors)
    {ct : ConstantVal × Nat} (hct : ct ∈ ctorList) :
    ∃ c j, c < p₁.k ∧ j < (blkMem p₁ c).ctors.length ∧ blkCtor p₁ c j = ct := by
  obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp h
  obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hms
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hct
  have hbc : blkMem p₁ c = p₁.members[c] :=
    Option.some.inj ((blkMem_getElem? hc).symm.trans (List.getElem?_eq_getElem hc))
  refine ⟨c, j, hc, by rw [hbc]; exact hj, ?_⟩
  unfold blkCtor
  rw [hbc, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl

theorem blkCtor_mem {p : BlockShape} {c j : Nat} (hj : j < (blkMem p c).ctors.length) :
    blkCtor p c j ∈ (blkMem p c).ctors := by
  unfold blkCtor
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  exact List.getElem_mem hj

theorem consSumCtors_consts (nP : Nat) (T : Name) :
    ∀ (cs : List (ConstantVal × Nat)) (env : Env),
      (ConLeche.consSumCtors nP T cs env).consts
        = (cs.map fun c => ConstantInfo.ctorInfo c.1 nP c.2 T).reverse ++ env.consts
  | [], _ => rfl
  | c :: cs, env => by
    rw [show ConLeche.consSumCtors nP T (c :: cs) env
      = ConLeche.consSumCtors nP T cs ⟨.ctorInfo c.1 nP c.2 T :: env.consts, env.tables⟩ from rfl,
      consSumCtors_consts nP T cs]
    simp

theorem consBlockCtors_consts (nP : Nat) :
    ∀ (L : List (Name × List (ConstantVal × Nat))) (env : Env),
      (ConLeche.consBlockCtors nP L env).consts
        = (L.flatMap fun g => g.2.map fun c => ConstantInfo.ctorInfo c.1 nP c.2 g.1).reverse ++
          env.consts
  | [], _ => rfl
  | (T, l) :: L, env => by
    rw [show ConLeche.consBlockCtors nP ((T, l) :: L) env
      = ConLeche.consBlockCtors nP L (ConLeche.consSumCtors nP T l env) from rfl,
      consBlockCtors_consts nP L, consSumCtors_consts]
    simp

theorem consSumCtors_tables (nP : Nat) (T : Name) :
    ∀ (L : List (ConstantVal × Nat)) (env : Env),
      (ConLeche.consSumCtors nP T L env).tables = env.tables
  | [], _ => rfl
  | _ :: rest, _ => consSumCtors_tables nP T rest _

theorem consBlockCtors_tables (nP : Nat) :
    ∀ (L : List (Name × List (ConstantVal × Nat))) (env : Env),
      (ConLeche.consBlockCtors nP L env).tables = env.tables
  | [], _ => rfl
  | (T, l) :: L, env => by
    rw [show ConLeche.consBlockCtors nP ((T, l) :: L) env
      = ConLeche.consBlockCtors nP L (ConLeche.consSumCtors nP T l env) from rfl,
      consBlockCtors_tables nP L, consSumCtors_tables]

/-- The block's constructors as (member, constructor) pairs, in install order. -/
@[expose] def ctorIx (p : BlockShape) : List (Nat × Nat) :=
  (List.range p.k).flatMap fun c => (List.range (blkMem p c).ctors.length).map fun j => (c, j)

/-- The stored constructor at a pair. -/
@[expose] def ctorCI (p : BlockShape) (x : Nat × Nat) : ConstantInfo :=
  .ctorInfo (blkCtor p x.1 x.2).1 p.nP (blkCtor p x.1 x.2).2 (blkMem p x.1).cvT.name

theorem mem_ctorIx {p : BlockShape} {x : Nat × Nat} :
    x ∈ ctorIx p ↔ x.1 < p.k ∧ x.2 < (blkMem p x.1).ctors.length := by
  obtain ⟨c, j⟩ := x
  simp only [ctorIx, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨c', hc', j', hj', rfl, rfl⟩; exact ⟨hc', hj'⟩
  · rintro ⟨hc, hj⟩; exact ⟨c, hc, j, hj, rfl, rfl⟩

theorem map_eq_range_getD {α β : Type} [Inhabited α] (f : α → β) (l : List α) :
    l.map f = (List.range l.length).map fun j => f (l.getD j default) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < l.length by simpa using h1)]

theorem members_eq_range (p : BlockShape) : p.members = (List.range p.k).map (blkMem p) := by
  have := map_eq_range_getD id p.members
  rw [List.map_id] at this
  exact this

/-- The constructors the install conses, as the indexed list. -/
theorem ctorGroups_flat (p : BlockShape) :
    (p.ctorGroups.flatMap fun g => g.2.map fun c => ConstantInfo.ctorInfo c.1 p.nP c.2 g.1) =
      (ctorIx p).map (ctorCI p) := by
  unfold BlockShape.ctorGroups ctorIx
  rw [members_eq_range, List.map_map, List.flatMap_map, List.map_flatMap]
  congr 1; funext c
  simp only [Function.comp_apply]
  rw [map_eq_range_getD, List.map_map]
  rfl

/-- **The constructors' environment, as a list.** -/
theorem consBlockCtors_eq_list (p : BlockShape) (env : Env) :
    ConLeche.consBlockCtors p.nP p.ctorGroups env =
      ⟨((ctorIx p).map (ctorCI p)).reverse ++ env.consts, env.tables⟩ := by
  rw [← ctorGroups_flat, ← consBlockCtors_consts, ← consBlockCtors_tables p.nP p.ctorGroups env]

theorem ctorIx_names (p : BlockShape) :
    (ctorIx p).map (fun x => (ctorCI p x).name) = p.allCtors.map (·.1.name) := by
  have h := congrArg (List.map ConstantInfo.name) (ctorGroups_flat p)
  rw [List.map_map] at h
  rw [show (fun x => (ctorCI p x).name) = ConstantInfo.name ∘ ctorCI p from rfl, ← h]
  unfold BlockShape.ctorGroups BlockShape.allCtors
  rw [List.flatMap_map, List.map_flatMap, List.flatten_eq_flatMap, List.map_flatMap, List.flatMap_map]
  congr 1; funext ms
  simp only [Function.comp_def, List.map_map]
  rfl

theorem blkCtor_mem_allCtors {p : BlockShape} {c j : Nat} (hc : c < p.k)
    (hj : j < (blkMem p c).ctors.length) : blkCtor p c j ∈ p.allCtors := by
  unfold BlockShape.allCtors
  refine List.mem_flatten.mpr ⟨(blkMem p c).ctors, List.mem_map_of_mem (blkMem_mem hc), ?_⟩
  unfold blkCtor
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  exact List.getElem_mem hj

/-- A member is member `c` for some `c`. -/
theorem mem_members_ix {q : BlockShape} {ms : MemberShape} (h : ms ∈ q.members) :
    ∃ c, c < q.k ∧ blkMem q c = ms := by
  obtain ⟨c, hc⟩ := List.getElem?_of_mem h
  have hck : c < q.k := (List.getElem?_eq_some_iff.mp hc).1
  exact ⟨c, hck, Option.some.inj ((blkMem_getElem? hck).symm.trans hc)⟩

/-- A member's constructor is constructor `j` of member `c` for some `c`, `j`. -/
theorem mem_ctors_ix {q : BlockShape} {ms : MemberShape} {ct : ConstantVal × Nat}
    (hms : ms ∈ q.members) (hct : ct ∈ ms.ctors) :
    ∃ c j, c < q.k ∧ j < (blkMem q c).ctors.length ∧ blkMem q c = ms ∧ blkCtor q c j = ct := by
  obtain ⟨c, hc, rfl⟩ := mem_members_ix hms
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hct
  have hjl : j < (blkMem q c).ctors.length := (List.getElem?_eq_some_iff.mp hj).1
  exact ⟨c, j, hc, hjl, rfl, Option.some.inj ((blkCtor_getElem? hjl).symm.trans hj)⟩

/-- A constructor of the block is constructor `j` of member `c` for some `c`, `j`. -/
theorem mem_allCtors_ix {q : BlockShape} {ct : ConstantVal × Nat} (h : ct ∈ q.allCtors) :
    ∃ c j, c < q.k ∧ j < (blkMem q c).ctors.length ∧ blkCtor q c j = ct := by
  unfold BlockShape.allCtors at h
  obtain ⟨l, hl, hct⟩ := List.mem_flatten.mp h
  obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp hl
  obtain ⟨c, j, hc, hj, -, he⟩ := mem_ctors_ix hms hct
  exact ⟨c, j, hc, hj, he⟩

end ConLeche
