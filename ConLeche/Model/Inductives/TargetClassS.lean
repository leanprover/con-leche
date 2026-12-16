module

public import ConLeche.Model.Env.EnvModel
public import ConLeche.Model.Inductives.TargetClasses
public import ConLeche.Kernel.Inductives.RecCheck

public section

/-!
# The target check's classes on values: outside records and the class data of a run
(task NOTERM, wave B, L5 Target)

The value-level home of `TargetClass.lean`'s `TgtOutCls` and of `TargetClasses.lean`'s
definitions of the class data at a target check (`tgtClsD`/`tgtClsψ`/`tgtClsM`/`tgtClsFr`):

* `TgtOutCls` — an outside class's record: the recorded block `D` (a block of the model's
  `lfpBlocks`), the member `mm` that is the major's inductive, its constructors the major's,
  one for one; `TgtOutCls.ctor_at` — a major's constructor read off the clause (stored at the
  clause's parameter count and field count, at the clause's level parameters);
* `prefixVal` — the free-variable valuation of a prefix spine (the prefix's openers are the
  free variables `0 ..< rP`);
* `tgtClsOf` — the `TgtCls` of a target check's majors: a member major at the block's datum,
  the recursor's level assignment, the prefix's first `nP` values and the member; an outside
  major `I.{lvls} ds` at its recorded block, the positional assignment of the levels' values,
  the parameter expressions read at the prefix (`ds.map (eval M ψ (prefixVal xs) ρ₀)`: the old
  key frame `keyFrame (tgtOutDsa …)`) and the member;
* `tgtClsOf_ok` — the classes are clauses.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (FitsS)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal TargetMajor ρ₀)

universe w

variable {V : Type w} [SetTheory V]

/-! ## 1. An outside class's record -/

/-- **An outside class's record** (`TgtOutCls`): the recursor's major `Mj` is member `mm` of the
recorded block `D`, the inductive stored as `cvI`; `D`'s member `mm` has the major's
constructors, one for one, at the major's parameter count. -/
structure TgtOutCls {env : Env} (m : EnvModel V env) (Mj : TargetMajor) (D : LfpDatum V)
    (mm : Nat) (cvI : ConstantVal) : Prop where
  hD : D ∈ m.lfpBlocks
  hmm : mm < D.k
  hmem : D.member mm = Mj.ind
  hfind : ∃ caps, env.find? Mj.ind = some (.indInfo cvI caps)
  /-- the inductive's level parameters are distinct (`LfpOwn.lvlNodup`) -/
  hnd : cvI.levelParams.Nodup
  hnN : D.names.Nodup
  hkN : D.names.length = D.k
  hlen : Mj.ctors.length = D.nctors mm
  hctor : ∀ j (hj : j < Mj.ctors.length),
    ∃ iT, env.find? (D.ctorName mm j) = some (.ctorInfo Mj.ctors[j].1 Mj.nPc Mj.ctors[j].2 iT)

/-- **An outside class's constructor, read off the clause** (`TgtOutCls.ctor_at`): below the
clause's constructor count, stored at the major's parameter count — the clause's — and at the
clause's field count, at the clause's level parameters, which are the inductive's. -/
theorem TgtOutCls.ctor_at {env : Env} {m : EnvModel V env} {Mj : TargetMajor}
    {D : LfpDatum V} {mm : Nat} {cvI : ConstantVal} (hcl : TgtOutCls m Mj D mm cvI) {i : Nat}
    {ctor : ConstantVal × Nat} (hctor : Mj.ctors[i]? = some ctor) :
    i < D.nctors mm ∧
      (∃ iT, env.find? (D.ctorName mm i) = some (.ctorInfo ctor.1 Mj.nPc ctor.2 iT)) ∧
      Mj.nPc = D.nP ∧ ctor.2 = D.nF mm i ∧ ctor.1.levelParams = D.lps ∧
      cvI.levelParams = D.lps := by
  obtain ⟨hiL, hcAi⟩ := List.getElem?_eq_some_iff.mp hctor
  have hiD : i < D.nctors mm := by rw [← hcl.hlen]; exact hiL
  obtain ⟨iT, hfc0⟩ := hcl.hctor i hiL
  rw [hcAi] at hfc0
  obtain ⟨-, -, hrd, hcrd, -⟩ := m.lfp_ok D hcl.hD
  obtain ⟨cv', iT', hf', -, hlpsC, -⟩ := hcrd.2 mm hcl.hmm i hiD
  rw [hfc0] at hf'
  obtain ⟨rfl, h2, h3, -⟩ : ctor.1 = cv' ∧ Mj.nPc = D.nP ∧ ctor.2 = D.nF mm i ∧ iT = iT' := by
    injection hf' with h; injection h with h1 h2 h3 h4; exact ⟨h1, h2, h3, h4⟩
  refine ⟨hiD, ⟨iT, hfc0⟩, h2, h3, hlpsC, ?_⟩
  obtain ⟨caps, hfI⟩ := hcl.hfind
  obtain ⟨cvm, capsm, hfm, hlm, -⟩ := hrd mm hcl.hmm
  rw [hcl.hmem, hfI] at hfm
  injection hfm with h; injection h with h1 _
  rw [h1, hlm]

/-- **An outside class's former is the major's head** at the major's level values: the
recorded member at the class's levels is the inductive at `lvls.map (Level.eval ψ)`. -/
theorem TgtOutCls.former_eq {env : Env} {m : EnvModel V env} {Mj : TargetMajor}
    {D : LfpDatum V} {mm : Nat} {cvI : ConstantVal} (hcl : TgtOutCls m Mj D mm cvI)
    (hlps : cvI.levelParams = D.lps) (ψ : Name → Nat)
    (hl : Mj.lvls.length = cvI.levelParams.length) (M : Name → List Nat → V) :
    M (D.member mm) (D.lps.map (Level.assign cvI.levelParams (Mj.lvls.map (Level.eval ψ))))
      = M Mj.ind (Mj.lvls.map (Level.eval ψ)) := by
  rw [hcl.hmem, ← hlps, map_assign_self hcl.hnd (by simpa using hl)]

/-! ## 2. The class data of a target check -/

/-- **The free-variable valuation of a prefix spine**: the prefix's openers are the free
variables `0 ..< rP`. -/
@[expose] noncomputable def prefixVal (xs : List V) : Nat → V := fun l => xs.getD l empty

/-- **The classes of a target check's majors** (`tgtClsD`/`tgtClsψ`/`tgtClsM`/`tgtClsFr`): class
`c`'s major `Mj c` is a member of the block (datum `DB`, the member `memTgt c`) or an outside
container `I.{lvls} ds` (the recorded block `Dc c`, its member `mc c`, the inductive's level
parameters `(cvc c).levelParams`); `M`, `ψ` the model and level assignment the parameter
expressions are read at, `nP` the block's parameter count, `G` the classes' guard. -/
@[expose] noncomputable def tgtClsOf (M : Name → List Nat → V) (ψ : Name → Nat)
    (DB : LfpDatum V) (nP : Nat) (memTgt : Nat → Nat) (Mj : Nat → TargetMajor)
    (Dc : Nat → LfpDatum V) (mc : Nat → Nat) (cvc : Nat → ConstantVal)
    (G : Nat → List V → Prop) : TgtCls V where
  D := fun c => if (Mj c).member.isSome then DB else Dc c
  ψ := fun c => if (Mj c).member.isSome then ψ
    else Level.assign (cvc c).levelParams ((Mj c).lvls.map (Level.eval ψ))
  m := fun c => if (Mj c).member.isSome then memTgt c else mc c
  ps := fun c xs => if (Mj c).member.isSome then xs.take nP
    else (Mj c).ds.map (eval M ψ (prefixVal xs) ρ₀)
  G := G

section Of

variable {M : Name → List Nat → V} {ψ : Name → Nat} {DB : LfpDatum V} {nP : Nat}
  {memTgt : Nat → Nat} {Mj : Nat → TargetMajor} {Dc : Nat → LfpDatum V} {mc : Nat → Nat}
  {cvc : Nat → ConstantVal} {G : Nat → List V → Prop} {c : Nat}

/-- A member class is the block's datum at the recursor's levels and the prefix's parameters. -/
theorem tgtClsOf_mem (hm : (Mj c).member.isSome = true) :
    (tgtClsOf M ψ DB nP memTgt Mj Dc mc cvc G).D c = DB ∧
      (tgtClsOf M ψ DB nP memTgt Mj Dc mc cvc G).ψ c = ψ ∧
      (tgtClsOf M ψ DB nP memTgt Mj Dc mc cvc G).m c = memTgt c ∧
      ∀ xs, (tgtClsOf M ψ DB nP memTgt Mj Dc mc cvc G).ps c xs = xs.take nP := by
  simp [tgtClsOf, hm]

/-- An outside class is its recorded block at the major's levels and parameters. -/
theorem tgtClsOf_out (hm : (Mj c).member = none) :
    (tgtClsOf M ψ DB nP memTgt Mj Dc mc cvc G).D c = Dc c ∧
      (tgtClsOf M ψ DB nP memTgt Mj Dc mc cvc G).ψ c
        = Level.assign (cvc c).levelParams ((Mj c).lvls.map (Level.eval ψ)) ∧
      (tgtClsOf M ψ DB nP memTgt Mj Dc mc cvc G).m c = mc c ∧
      ∀ xs, (tgtClsOf M ψ DB nP memTgt Mj Dc mc cvc G).ps c xs
        = (Mj c).ds.map (eval M ψ (prefixVal xs) ρ₀) := by
  simp [tgtClsOf, hm]

/-- **The classes are clauses**: the block's own clause at its members, the recorded clauses
at the outside majors. -/
theorem tgtClsOf_ok {M' : Name → List Nat → V} {K : Nat} (hB : LfpClause M' DB)
    (hmB : ∀ c, c < K → (Mj c).member.isSome = true → memTgt c < DB.k)
    (hO : ∀ c, c < K → (Mj c).member = none → LfpClause M' (Dc c) ∧ mc c < (Dc c).k) :
    (tgtClsOf M ψ DB nP memTgt Mj Dc mc cvc G).Ok M' K := by
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩
  · cases hm : (Mj c).member with
    | some _ =>
      rw [(tgtClsOf_mem (by rw [hm]; rfl)).1]; exact hB
    | none => rw [(tgtClsOf_out hm).1]; exact (hO c hc hm).1
  · cases hm : (Mj c).member with
    | some _ =>
      have hs : (Mj c).member.isSome = true := by rw [hm]; rfl
      obtain ⟨h1, -, h3, -⟩ := tgtClsOf_mem (M := M) (ψ := ψ) (nP := nP) (Dc := Dc) (mc := mc)
        (cvc := cvc) (G := G) (DB := DB) (memTgt := memTgt) hs
      rw [h1, h3]; exact hmB c hc hs
    | none =>
      obtain ⟨h1, -, h3, -⟩ := tgtClsOf_out (M := M) (ψ := ψ) (nP := nP) (Dc := Dc) (mc := mc)
        (cvc := cvc) (G := G) (DB := DB) (memTgt := memTgt) hm
      rw [h1, h3]; exact (hO c hc hm).2

theorem _root_.ConLeche.SetTheory.DefFrame.prefixVal_apply {rP : Nat} :
    DefFrame (V := V) rP fun v => prefixVal (List.ofFn v) := by
  refine ⟨fun l => ?_⟩
  unfold prefixVal
  by_cases hl : l < rP
  · exact (DefFun.proj (V := V) ⟨l, hl⟩).congr fun v => by
      simp [List.getD_eq_getElem?_getD, hl]
  · exact (DefFun.empty (V := V)).congr fun v => by
      simp [List.getD_eq_getElem?_getD, Nat.not_lt.mp hl]

/-- **First-order definability of `tgtClsOf`**: when member classes read `nP ≤ rP` prefix
parameters (`DB.nP = nP`), outside classes have `(Mj c).ds.length = (Dc c).nP`, and the
guard `G` is `DefRel rP`. -/
theorem tgtClsOf_def {K rP : Nat} (hDB : DB.nP = nP) (hnP : nP ≤ rP)
    (hds : ∀ c, c < K → (Mj c).member = none → (Mj c).ds.length = (Dc c).nP)
    (hG : ∀ c, c < K → DefRel rP fun v => G c (List.ofFn v)) :
    (tgtClsOf M ψ DB nP memTgt Mj Dc mc cvc G).Def rP K := by
  refine ⟨fun c hc xs hxs => ?_, fun c hc => ?_, hG⟩
  · cases hm : (Mj c).member with
    | some _ =>
      have hs : (Mj c).member.isSome = true := by rw [hm]; rfl
      obtain ⟨hD, -, -, hps⟩ := tgtClsOf_mem (M := M) (ψ := ψ) (nP := nP) (Dc := Dc) (mc := mc)
        (cvc := cvc) (G := G) (DB := DB) (memTgt := memTgt) hs
      rw [hD, hps, List.length_take, hxs, Nat.min_eq_left hnP, hDB]
    | none =>
      obtain ⟨hD, -, -, hps⟩ := tgtClsOf_out (M := M) (ψ := ψ) (nP := nP) (Dc := Dc) (mc := mc)
        (cvc := cvc) (G := G) (DB := DB) (memTgt := memTgt) hm
      rw [hD, hps, List.length_map, hds c hc hm]
  · cases hm : (Mj c).member with
    | some _ =>
      have hs : (Mj c).member.isSome = true := by rw [hm]; rfl
      obtain ⟨hD, -, -, hps⟩ := tgtClsOf_mem (M := M) (ψ := ψ) (nP := nP) (Dc := Dc) (mc := mc)
        (cvc := cvc) (G := G) (DB := DB) (memTgt := memTgt) hs
      have htake : DefList rP (min nP rP) fun v => (List.ofFn v).take nP :=
        DefList.take nP (DefList.ofFn (V := V) fun i => DefFun.proj i)
      have hlen : min nP rP = ((tgtClsOf M ψ DB nP memTgt Mj Dc mc cvc G).D c).nP := by
        rw [hD, Nat.min_eq_left hnP, hDB]
      exact hlen ▸ ⟨fun v => by rw [hps, htake.length v],
        fun i hi => (htake.getD i hi).congr fun v => by rw [hps]⟩
    | none =>
      obtain ⟨hD, -, -, hps⟩ := tgtClsOf_out (M := M) (ψ := ψ) (nP := nP) (Dc := Dc) (mc := mc)
        (cvc := cvc) (G := G) (DB := DB) (memTgt := memTgt) hm
      have hmap : DefList rP (Mj c).ds.length fun v =>
          (Mj c).ds.map (eval M ψ (prefixVal (List.ofFn v)) ρ₀) :=
        DefList.map (Mj c).ds fun e _ =>
          DefFun.eval_frame M ψ e (DefFrame.prefixVal_apply (V := V) (rP := rP)) DefFrame.ρ₀_const
      have hlen : (Mj c).ds.length = ((tgtClsOf M ψ DB nP memTgt Mj Dc mc cvc G).D c).nP := by
        rw [hD, hds c hc hm]
      exact hlen ▸ ⟨fun v => by rw [hps, hmap.length v],
        fun i hi => (hmap.getD i hi).congr fun v => by rw [hps]⟩

end Of

end ConLeche.Model
