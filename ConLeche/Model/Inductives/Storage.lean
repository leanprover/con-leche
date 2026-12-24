module

public import ConLeche.Model.Inductives.Signature
public import ConLeche.Model.Env.LfpHoleOp
import ConLeche.Semantics.EvalTele
public import ConLeche.Model.Cover
public import ConLeche.Verify.Cached.PureRun
import ConLeche.Verify.Cached.PushChain
import ConLeche.Verify.Inductives.BlockShapeInv
import ConLeche.Model.StreamConsts

public section

/-!
# The block's carriers and where its constants are stored

The set-theoretic block built from a model `M` of the prefix, at a level list `ls`: the
parameter, index and field telescopes read from the stored types (`parameters`, `indices`,
`fields`), the constructors' result indices (`target`), the operator `step` whose least fixed
point is the tuple of carriers (`carrier`), and the formers' and constructors' values
(`former`, `constructor`).  `datum` packages them as the block's `LfpDatum`, the record the
environment model keeps.

`Stored` is how the installed environment `env₂` extends `env`: the block's constants pushed
in front, under fresh, unreserved names.  The `Stored.*` lemmas look the block's members and
constructors up in `env₂`.
-/

namespace ConLeche.Model.IndSig lim

variable {lim : Nat}

universe w

section

open Sem SetModel SetTheory Tower

variable {V : Type w} [SetTheory V]
  {env env₂ : Env} {block : List ConstantInfo} {raw : BlockShape}
  (I : IndSig lim env block raw env₂)

@[expose] def member (c : Nat) := I.p.members.getD c default

def entry (c j : Nat) := (I.member c).ctors.getD j default

def body (c j : Nat) : Expr :=
  if hc : c < I.p.members.length then
    if hj : j < I.p.members[c].ctors.length then
      (I.ctor ⟨c, hc⟩ ⟨j, hj⟩).abstracted
    else (I.entry c j).1.type
  else (I.entry c j).1.type

theorem body_eq {c j : Nat} (hc : c < I.p.members.length) (hj : j < I.p.members[c].ctors.length) :
    I.body c j = (I.ctor ⟨c, hc⟩ ⟨j, hj⟩).abstracted := by
  simp [body, hc, hj]

variable (M : Name → List Nat → V) (ls : List Nat)

/-- The level assignment that sends the block's level parameters to `ls`. -/
@[expose] def assign := Level.assign I.p.lps ls

/-- The block's universe level at `ls`: the level of its result sort (`0` for a block in
`Prop`). -/
@[expose] def height := I.p.resSort.eval (I.assign ls)

@[expose] def indexSort (c : Nat) :=
  ((I.isorts.getD c []).map (Level.eval (I.assign ls))).foldl max 0

@[expose] noncomputable def parameters (c : Nat) : TeleS V I.p.nP :=
  evalTele M (I.assign ls) σ₀ I.p.nP ρ₀ (I.member c).cvT.type

@[expose] noncomputable def indices (ps : List V) (c : Nat) : TeleS V (I.member c).nIdx :=
  evalTele M (I.assign ls) σ₀ _ (pushList ps ρ₀) (piBody I.p.nP (I.member c).cvT.type)

@[expose] noncomputable def fields (ps hs : List V) (c j : Nat) : TeleS V (I.entry c j).2 :=
  evalTele M (I.assign ls) (crestVal ps hs) _ ρ₀ (I.body c j)

@[expose] noncomputable def target (ps hs : List V) (c j : Nat) (fs : List V) : List V :=
  (piBody (I.entry c j).2 (I.body c j)).getAppArgs.map
    (eval M (I.assign ls) (crestVal ps hs) (pushList fs ρ₀))

@[expose] noncomputable def domain (ps : List V) (c : Nat) : V :=
  towerSet (I.indexSort ls c) (I.indices M ls ps c)

@[expose] noncomputable def family (ps : List V) (X : Nat → V) (c : Nat) : V :=
  lamTele (I.indices M ls ps c) fun xs =>
    SetTheory.app (X c) (ptAt (I.indexSort ls c) (mkTower xs))

@[expose] noncomputable def families (ps : List V) (X : Nat → V) : List V :=
  (List.range I.p.k).map (I.family M ls ps X)

@[expose] noncomputable def step (ps : List V) (X : Nat → V) (c : Nat) : V :=
  let hs := I.families M ls ps X
  let u := I.height ls
  famOf (fun t => sumSet u fun j =>
    if j < (I.member c).ctors.length then
      towerSetQ u (I.fields M ls ps hs c j) fun fs =>
        let args := I.target M ls ps hs c j fs
        towerSet u (.cons (truthVal (args.length = (I.member c).nIdx ∧
          ∀ i, i < (I.member c).nIdx → args.getD i empty = projS i t)) fun _ => .nil)
    else empty) (I.domain M ls ps c)

/-- The block's carriers at the parameters `ps`: the least fixed point of `step` in the tuple
space, one component per member. -/
@[expose] noncomputable def carrier (ps : List V) : Nat → V :=
  lfpTuple (I.height ls) I.p.k (I.domain M ls ps) (I.step M ls ps)

/-- Member `c`'s former: the function of the parameters and indices into the carrier. -/
@[expose] noncomputable def former (c : Nat) : V :=
  lamTele (I.parameters M ls 0) fun ps => I.family M ls ps (I.carrier M ls ps) c

/-- Constructor `j` of member `c`: the function of the parameters and fields to the encoded
value (`blockInj`). -/
@[expose] noncomputable def constructor (c j : Nat) : V :=
  lamTele (I.parameters M ls 0) fun ps =>
    lamTele (I.fields M ls ps (I.families M ls ps (I.carrier M ls ps)) c j)
      (blockInj (I.height ls) j)

/-- The block as the environment model records it: names, telescopes, the operator and the
encoding, as functions of the level assignment `ψ`. -/
@[expose] noncomputable def datum : LfpDatum V where
  names := I.p.memberNames
  lps := I.p.lps
  k := I.p.k
  N := I.p.k
  w ψ := I.height (I.p.lps.map ψ)
  nP := I.p.nP
  params ψ := I.parameters M (I.p.lps.map ψ) 0
  pars c ψ := I.parameters M (I.p.lps.map ψ) c
  nIdx c := (I.member c).nIdx
  ids c ψ ps := I.indices M (I.p.lps.map ψ) ps c
  u c ψ := I.indexSort (I.p.lps.map ψ) c
  Φ ψ := I.step M (I.p.lps.map ψ)
  inj ψ _ := blockInj (I.height (I.p.lps.map ψ))
  nctors c := (I.member c).ctors.length
  ctorName c j := (I.entry c j).1.name
  nF c j := (I.entry c j).2
  fields ψ c j ps hs := I.fields M (I.p.lps.map ψ) ps hs c j
  resIdx ψ c j ps hs := I.target M (I.p.lps.map ψ) ps hs c j

theorem former_app {c : Nat} {ps xs : List V} (hp : FitsS (I.parameters M ls 0) ps)
    (hx : FitsS (I.indices M ls ps c) xs) :
    appList (I.former M ls c) (ps ++ xs) =
      SetTheory.app (I.carrier M ls ps c) (ptAt (I.indexSort ls c) (mkTower xs)) := by
  unfold former family
  rw [appList_append, appList_lamTele _ hp, appList_lamTele _ hx]

theorem constructor_app {c j : Nat} {ps fs : List V} (hp : FitsS (I.parameters M ls 0) ps)
    (hf : FitsS (I.fields M ls ps (I.families M ls ps (I.carrier M ls ps)) c j) fs) :
    appList (I.constructor M ls c j) (ps ++ fs) = blockInj (I.height ls) j fs := by
  unfold constructor
  rw [appList_append, appList_lamTele _ hp, appList_lamTele _ hf]

theorem former_mem {c : Nat} (hc : c < I.p.k) :
    I.former M ls c ∈ˢ piTele (I.parameters M ls 0) fun ps =>
      piTele (I.indices M ls ps c) fun _ => univ (I.height ls) := by
  refine lamTele_mem _ (fun ps _ => lamTele_mem _ (fun xs hx => ?_)
    (fun _ _ => IsTy_univ _)) (fun _ _ => IsTy_piTele _ fun _ _ => IsTy_univ _)
  exact famSpace_app_univ (lfpTuple_mem _ _ (I.domain M ls ps) (I.step M ls ps) c hc)
    (ptAt_mkTower_mem hx)

end

section

open Semantics

variable {env env₂ : Env} {block : List ConstantInfo} {raw : BlockShape}
  (I : IndSig lim env block raw env₂)

/-- **Where the block is stored**: `env₂` is `env` with the block's constants (formers,
constructors, recursors) and its projection tables pushed, under names fresh in `env` and none
of them reserved for the basis. -/
structure Stored : Prop where
  layout : env₂ = env.pushDelta (blockConstants I.p) I.tables
  fresh : Cached.FreshNames env ((blockConstants I.p).map (·.name))
  reserved : ∀ ci ∈ blockConstants I.p, reservedBasisNames.contains ci.name = false

/-- An accepted run of a block whose names are unreserved stores it. -/
theorem stored {n : Nat} (read : readBlock n block = .ok raw)
    (run : BlockRun lim env block raw env₂)
    (free : ∀ ci ∈ block, reservedBasisNames.contains ci.name = false) : I.Stored := by
  have hd := readBlock_declared read
  have ⟨cs, ts⟩ := blockInstall_reduced hd I.reduced
  have ⟨_, _, _, u, _, _, eq, _⟩ := checkBlockInds_shape I.inds
  let q := {raw with members := I.ms}
  have same : blockConstants I.p = blockConstants raw := by
    rw [eq, ← cs]
    change blockConstants (q.withSort u) = blockConstants q
    have caps := blockCapsAt_congr (p := q.withSort u) (q := q) rfl rfl rfl rfl rfl rfl
    unfold blockConstants blockFormers
    simp only [caps, blockRecs_congr (p := q.withSort u) (q := q) rfl]
    rfl
  have proj : blockTables raw raw.projMembers = some I.tables := by
    rw [← ts, ← I.projections, eq]
    have hp := projAllowed_congr (p := q) (q := q.withSort u) rfl rfl rfl
    exact blockTables_congr (p := q) (q := q.withSort u) (l := q.projMembers)
      (l' := (q.withSort u).projMembers) rfl rfl
      (projMembersFrom_map _ hp 0 (l := q.members) rfl)
      (projMembersFrom_map _ hp 0 (l := q.members) rfl)
      (projMembersFrom_map _ hp 0 (l := q.members) rfl)
  constructor
  · refine (blockRun_env hd run).trans ?_
    rw [proj, same]; rfl
  · rw [same]
    exact Cached.blockRun_fresh hd run
  rw [same]
  intro ci hci
  have hh := List.mem_map_of_mem (f := ConstantInfo.name) hci
  rw [Cached.blockConstants_names] at hh
  have ⟨hm, hc, hr⟩ := readBlock_names read
  have source : ∃ c ∈ block, c.name = ci.name := by
    simp only [List.mem_append, List.mem_map] at hh
    rcases hh with ((⟨m, h, eq⟩ | ⟨c, h, eq⟩) | ⟨r, h, eq⟩)
    · rw [← eq]; exact hm m h
    · rw [← eq]; exact hc c h
    · rw [← eq]; exact hr r h
  have ⟨c, hc, eq⟩ := source
  rw [← eq]
  exact free c hc

theorem memberAt (i : Fin I.p.members.length) : MemberAt lim env I.p.nP I.p.members[i.val] := by
  have ⟨_, _, _, _, _, _, eq, _⟩ := checkBlockInds_shape I.inds
  have h := List.getElem_mem (l := I.p.members) i.isLt
  have hm := checkBlockInds_members I.inds
  have he : I.p.nP = raw.nP := by rw [eq]; rfl
  rw [he]
  change I.p.members = I.ms at hm
  exact I.atMember _ (hm ▸ h)

theorem member_eq (i : Fin I.p.members.length) : I.member i = I.p.members[i.val] := by
  simp [member, List.getD_eq_getElem?_getD]

theorem entry_eq (i : Fin I.p.members.length) (j : Fin I.p.members[i.val].ctors.length) :
    I.entry i j = I.p.members[i.val].ctors[j.val] := by
  simp [entry, I.member_eq i, List.getD_eq_getElem?_getD]

@[expose] def indInfo (i : Fin I.p.members.length) : ConstantInfo :=
  .indInfo I.p.members[i.val].declared (blockCapsAt I.p i (blockIsRec I.p))

@[expose] def ctorInfo (i : Fin I.p.members.length) (j : Fin I.p.members[i.val].ctors.length) : ConstantInfo :=
  let c := I.p.members[i.val].ctors[j.val]
  .ctorInfo c.1 I.p.nP c.2 I.p.members[i.val].cvT.name

/-- The block's constants: a member's former, a constructor, or a recursor. -/
inductive Entry : ConstantInfo → Prop where
  | member (i : Fin I.p.members.length) : Entry (I.indInfo i)
  | constructor (i : Fin I.p.members.length) (j : Fin I.p.members[i.val].ctors.length) :
      Entry (I.ctorInfo i j)
  | recursor {rc : RecShape} : rc ∈ I.p.recs →
      Entry (.recInfo rc.cvR rc.mI rc.rP rc.isK (rc.rules.map ({ · with fire := recFire I.p rc })))

theorem recEntry {rs : List RecShape} {ci : ConstantInfo} (h : ci ∈ blockRecs I.p rs) :
    ∃ rc ∈ rs, ci = .recInfo rc.cvR rc.mI rc.rP rc.isK
      (rc.rules.map ({ · with fire := recFire I.p rc })) := by
  induction rs with
  | nil => exact nomatch h
  | cons r rs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨r, List.mem_cons_self, rfl⟩
    have ⟨rc, hrc, e⟩ := ih h
    exact ⟨rc, List.mem_cons_of_mem _ hrc, e⟩

theorem formerEntry {ci : ConstantInfo} (h : ci ∈ blockFormers I.p (blockIsRec I.p)) :
    ∃ i, ci = I.indInfo i := by
  obtain ⟨⟨cv, i⟩, hi, rfl⟩ := List.mem_map.mp h
  rw [List.mem_zipIdx_iff_getElem?] at hi
  simp only [List.getElem?_map, Option.map_eq_some_iff] at hi
  obtain ⟨m, hm, rfl⟩ := hi
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp hm
  exact ⟨⟨i, lt⟩, rfl⟩

theorem ctorEntryOf {ci : ConstantInfo} (h : ci ∈ blockCtors I.p) :
    ∃ i j, ci = I.ctorInfo i j := by
  obtain ⟨g, hg, h⟩ := List.mem_flatMap.mp h
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hg
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
  exact ⟨⟨i, hi⟩, ⟨j, hj⟩, rfl⟩

theorem entry_of_mem {ci : ConstantInfo} (h : ci ∈ blockConstants I.p) : I.Entry ci := by
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨i, rfl⟩ := I.formerEntry h
      exact .member i
    obtain ⟨i, j, rfl⟩ := I.ctorEntryOf h
    exact .constructor i j
  obtain ⟨_, hr, rfl⟩ := I.recEntry h
  exact .recursor hr

variable {I} (S : I.Stored)
include S

theorem Stored.nat (h : NatFacts env) : NatFacts env₂ :=
  h.append (new := (blockConstants I.p).reverse) (congrArg Env.consts S.layout)
    fun c hc => nat_names_of_unreserved (S.reserved c (List.mem_reverse.mp hc))

theorem Stored.keep (n : Name) (ci : ConstantInfo) (h : env.find? n = some ci) :
    env₂.find? n = some ci := by
  rw [S.layout]
  change List.find? _ ((blockConstants I.p).reverse ++ env.consts) = _
  rw [List.find?_append, List.find?_eq_none.mpr]
  · exact h
  intro c hc eq
  have fresh := S.fresh.2 _ (List.mem_map_of_mem (List.mem_reverse.mp hc))
  rw [show c.name = n from beq_iff_eq.mp eq, h] at fresh
  exact nomatch fresh

theorem Stored.lookup {n : Name} {ci : ConstantInfo} (h : env₂.find? n = some ci) :
    env.find? n = some ci ∨ I.Entry ci := by
  rw [S.layout] at h
  change List.find? _ ((blockConstants I.p).reverse ++ env.consts) = _ at h
  rw [List.find?_append] at h
  cases e : (blockConstants I.p).reverse.find? (·.name == n) with
  | none => rw [e] at h; exact .inl h
  | some x =>
    rw [e] at h
    obtain rfl := Option.some.inj h
    exact .inr (I.entry_of_mem (List.mem_reverse.mp (List.mem_of_find?_eq_some e)))

theorem Stored.find {ci : ConstantInfo} (h : ci ∈ blockConstants I.p) :
    env₂.find? ci.name = some ci := by
  rw [S.layout]
  change List.find? _ ((blockConstants I.p).reverse ++ env.consts) = _
  rw [List.find?_append, Cached.find?_name_of_mem _ (List.mem_reverse.mpr h)]
  · rfl
  rw [List.map_reverse, (List.reverse_perm _).nodup_iff]
  exact S.fresh.1

theorem Stored.former (i : Fin I.p.members.length) :
    env₂.find? I.p.members[i.val].cvT.name = some (I.indInfo i) := by
  rw [(I.memberAt i).name]
  apply S.find (ci := I.indInfo i)
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr
    ⟨(I.p.members[i.val].declared, i.val), ?_, rfl⟩))
  rw [List.mem_zipIdx_iff_getElem?, List.getElem?_map, List.getElem?_eq_getElem i.isLt]
  rfl

theorem Stored.constructor (i : Fin I.p.members.length) (j : Fin I.p.members[i.val].ctors.length) :
    env₂.find? I.p.members[i.val].ctors[j.val].1.name = some (I.ctorInfo i j) := by
  apply S.find (ci := I.ctorInfo i j)
  refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨_, List.mem_map_of_mem (List.getElem_mem i.isLt), ?_⟩))
  exact List.mem_map_of_mem (List.getElem_mem j.isLt)

end

end ConLeche.Model.IndSig lim
