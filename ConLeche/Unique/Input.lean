module

import ConLeche.Verify.Inductives.BlockSpec
public import ConLeche.Model.Inductives.BlockStep
import ConLeche.IsModel
import ConLeche.Verify.Inductives.BlockShapeInv
import ConLeche.Model.Inductives.BlockInstall

public section

/-!
# The block's input clauses, read at the run's shapes (task #643)

A model `M'` of the block's own constants (`ModelOf` of every record of `block`) holds the
run's formers, constructors and stream recursors in their types, and the stream recursors'
rules (`SpecWF.inputs`): every member, constructor and recursor the recogniser reads is a
record of the block (`readBlock_records`), and the spec's shapes are the recogniser's
(`BlockSpec.Of`: the members at their telescopes keep the declared constants).
-/

namespace ConLeche.Unique
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.Model
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal BlockShape MemberShape RecRule
  σ₀ ρ₀ ModelOf RuleHolds)

theorem blockSplitRecs_mem : ∀ {l : List ConstantInfo}
    {rs : List (ConstantVal × Nat × Nat × Bool × List RecRule)},
    ConLeche.blockSplitRecs l = some rs →
      ∀ r ∈ rs, ConstantInfo.recInfo r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 ∈ l := by
  intro l
  induction l with
  | nil =>
    intro rs h r hr
    simp only [ConLeche.blockSplitRecs, Option.some.injEq] at h
    subst h; exact nomatch hr
  | cons c rest ih =>
    intro rs h r hr
    cases c with
    | recInfo cvR mI rP isK rules =>
      simp only [ConLeche.blockSplitRecs, Option.map_eq_some_iff] at h
      obtain ⟨rs', h', rfl⟩ := h
      rcases List.mem_cons.mp hr with rfl | hr
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h' r hr)
    | _ => simp [ConLeche.blockSplitRecs] at h

theorem blockSplitCtors_mem : ∀ {l : List ConstantInfo} {cs : List (ConstantVal × Nat × Nat)}
    {rs : List (ConstantVal × Nat × Nat × Bool × List RecRule)},
    ConLeche.blockSplitCtors l = some (cs, rs) →
      (∀ c ∈ cs, ∃ T, ConstantInfo.ctorInfo c.1 c.2.1 c.2.2 T ∈ l) ∧
      ∀ r ∈ rs, ConstantInfo.recInfo r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 ∈ l := by
  intro l
  induction l with
  | nil =>
    intro cs rs h
    simp only [ConLeche.blockSplitCtors, ConLeche.blockSplitRecs, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
  | cons c rest ih =>
    intro cs rs h
    cases c with
    | ctorInfo cvC nP nF T =>
      simp only [ConLeche.blockSplitCtors, Option.map_eq_some_iff] at h
      obtain ⟨⟨cs', rs'⟩, h', he⟩ := h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨hc, hr⟩ := ih h'
      refine ⟨fun c hc' => ?_, fun r hr' => List.mem_cons_of_mem _ (hr r hr')⟩
      rcases List.mem_cons.mp hc' with rfl | hc'
      · exact ⟨T, List.mem_cons_self⟩
      · obtain ⟨T', hT'⟩ := hc c hc'; exact ⟨T', List.mem_cons_of_mem _ hT'⟩
    | _ =>
      simp only [ConLeche.blockSplitCtors, Option.map_eq_some_iff] at h
      obtain ⟨rs', h', he⟩ := h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨fun _ h => (nomatch h), blockSplitRecs_mem h'⟩

theorem blockSplit_mem : ∀ {l : List ConstantInfo} {cvTs : List ConstantVal}
    {cs : List (ConstantVal × Nat × Nat)}
    {rs : List (ConstantVal × Nat × Nat × Bool × List RecRule)},
    ConLeche.blockSplit l = some (cvTs, cs, rs) →
      (∀ cv ∈ cvTs, ∃ caps, ConstantInfo.indInfo cv caps ∈ l) ∧
      (∀ c ∈ cs, ∃ T, ConstantInfo.ctorInfo c.1 c.2.1 c.2.2 T ∈ l) ∧
      ∀ r ∈ rs, ConstantInfo.recInfo r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 ∈ l := by
  intro l
  induction l with
  | nil =>
    intro cvTs cs rs h
    simp only [ConLeche.blockSplit, ConLeche.blockSplitCtors, ConLeche.blockSplitRecs,
      Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
  | cons c rest ih =>
    intro cvTs cs rs h
    cases c with
    | indInfo cvT caps =>
      simp only [ConLeche.blockSplit, Option.map_eq_some_iff] at h
      obtain ⟨⟨cvTs', cs', rs'⟩, h', he⟩ := h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      obtain ⟨hT, hc, hr⟩ := ih h'
      refine ⟨fun cv hcv => ?_, fun c hc' => ?_, fun r hr' => List.mem_cons_of_mem _ (hr r hr')⟩
      · rcases List.mem_cons.mp hcv with rfl | hcv
        · exact ⟨caps, List.mem_cons_self⟩
        · obtain ⟨k, hk⟩ := hT cv hcv; exact ⟨k, List.mem_cons_of_mem _ hk⟩
      · obtain ⟨T', hT'⟩ := hc c hc'; exact ⟨T', List.mem_cons_of_mem _ hT'⟩
    | _ =>
      simp only [ConLeche.blockSplit, Option.map_eq_some_iff] at h
      obtain ⟨⟨cs', rs'⟩, h', he⟩ := h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      exact ⟨fun _ h => (nomatch h), blockSplitCtors_mem h'⟩

/-- **Every member, constructor and recursor the recogniser reads is a record of the block.** -/
theorem readBlock_records {nPd : Nat} {block : List ConstantInfo} {p : BlockShape}
    (h : ConLeche.readBlock nPd block = .ok p) :
    (∀ ms ∈ p.members, ∃ caps, ConstantInfo.indInfo ms.cvT caps ∈ block) ∧
    (∀ c ∈ p.allCtors, ∃ nP nF T, ConstantInfo.ctorInfo c.1 nP nF T ∈ block) ∧
    (∀ rc ∈ p.recs, ConstantInfo.recInfo rc.cvR rc.mI rc.rP rc.isK rc.rules ∈ block) := by
  obtain ⟨-, -, -, -, -, -, -, cvTs, cs, rs, nIdxs, hsp, -, -, -, -, -, hmem, hrecs⟩ :=
    ConLeche.readBlock_inv h
  obtain ⟨hT, hc, hr⟩ := blockSplit_mem hsp
  refine ⟨fun ms hms => ?_, fun c hc' => ?_, fun rc hrc => ?_⟩
  · rw [hmem] at hms
    exact hT _ (ConLeche.blockMembers_mem hms).1
  · obtain ⟨g, hg, hcg⟩ := List.mem_flatten.mp hc'
    obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp hg
    rw [hmem] at hms
    obtain ⟨c', hc'', rfl⟩ :=
      List.mem_map.mp (ConLeche.mem_blockGroups (ConLeche.blockMembers_mem hms).2 hcg)
    obtain ⟨T, hT⟩ := hc c' hc''
    exact ⟨_, _, T, hT⟩
  · rw [hrecs] at hrc
    obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hrc
    exact hr r hr'

universe w

variable {V : Type w} [SetTheory V]

/-- **The block's input clauses at the spec's shapes** (see the module docstring): the formers
in their declared types, the constructors and the stream recursors in their types, and the
stream recursors' rules. -/
theorem _root_.ConLeche.SpecWF.inputs {env : Env} {s : ConLeche.BlockSpec} {block : List ConstantInfo}
    {p₀ : BlockShape} {nPd : Nat} (h : ConLeche.SpecWF env s) (hO : s.Of p₀)
    (hdp : ConLeche.readBlock nPd block = .ok p₀)
    (M' : Name → List Nat → V) (hM : ∀ c ∈ block, ModelOf M' c) :
    (∀ c, c < s.p.k → ∀ vals : List Nat, vals.length = s.p.lps.length →
      M' (blkMem s.p c).cvT.name vals ∈ˢ
        eval M' (Level.assign s.p.lps vals) σ₀ ρ₀ (blkMem s.p c).declared.type) ∧
    (∀ c, c < s.p.k → ∀ j, j < (blkMem s.p c).ctors.length → ∀ vals : List Nat,
      vals.length = s.p.lps.length →
      M' (blkCtor s.p c j).1.name vals ∈ˢ
        eval M' (Level.assign s.p.lps vals) σ₀ ρ₀ (blkCtor s.p c j).1.type) ∧
    (∀ rc ∈ s.p.recs, ∀ vals : List Nat, vals.length = rc.cvR.levelParams.length →
      M' rc.cvR.name vals ∈ˢ eval M' (Level.assign rc.cvR.levelParams vals) σ₀ ρ₀ rc.cvR.type ∧
      ∀ i rl, rc.rules[i]? = some rl →
        RuleHolds V M' (Level.assign rc.cvR.levelParams vals) rc.cvR rc.mI rc.rP i rl) := by
  obtain ⟨hrM, hrC, hrR⟩ := readBlock_records hdp
  have hd := ConLeche.readBlock_declared hdp
  refine ⟨fun c hc vals hvl => ?_, fun c hc j hj vals hvl => ?_, fun rc hrc vals hvl => ?_⟩
  · have hms := blkMem_mem hc
    have hdm : (blkMem s.p c).declared ∈ p₀.members.map (·.declared) := by
      rw [← hO.declared]; exact List.mem_map_of_mem hms
    obtain ⟨m₀, hm₀, he⟩ := List.mem_map.mp hdm
    obtain ⟨caps, hcaps⟩ := hrM m₀ hm₀
    obtain ⟨hn, hlD, -⟩ := h.declared _ hms
    have hl : m₀.cvT.levelParams = s.p.lps := by
      rw [← hd m₀ hm₀, he, hlD, h.lps _ hms]
    have := (hM _ hcaps vals (by show vals.length = m₀.cvT.levelParams.length; rw [hl]; exact hvl)).1
    rw [← hn, ← he, hd m₀ hm₀, ← hl]
    exact this
  · have hcm := blkCtor_mem_allCtors hc hj
    obtain ⟨nP, nF, T, hT⟩ := hrC _ (hO.allCtors ▸ hcm)
    have hl : (blkCtor s.p c j).1.levelParams = s.p.lps := h.ctorLps _ hcm
    have hvl' : vals.length = (blkCtor s.p c j).1.levelParams.length := by rw [hl]; exact hvl
    have := (hM _ hT vals hvl').1
    rw [← hl]
    exact this
  · exact hM _ (hrR rc (hO.recs ▸ hrc)) vals hvl

end ConLeche.Unique
