module

public import ConLeche.Model.Env.LfpS
public import ConLeche.SetModel.BasisTypes
import ConLeche.SetTheory.Derive.Universe

public section

/-!
# The pinned basis types' lfp clauses, on values (task NOTERM, L4)

`Model/BasisLfp.lean` on `LfpDatumS`: the pinned `Empty`, `False` and `Nat` are one component,
unparameterized and unindexed (`lfp0S`, `lfp0S_clause`); each contributes its fibre function
`F`, its carrier `C` and `C`'s leastness among the `F`-closed sets.  A field telescope is a
value telescope over the one hole (`flds j S`), so the hole reading is `FitsS`, not a `Term`
spine.  The block records (`LfpStoredS`, `LfpReadsS`, `LfpCtorReadsS`, `LfpCapsS`) of such a
block are `lfp0S_stored`, `lfp0S_reads`, `lfp0S_ctorReads`, `lfp0S_caps`.

| type | sort | leaf | fibre at `S` | carrier |
|---|---|---|---|---|
| `Empty` | `1` | `∅` | `∅` | `∅` |
| `False` | `0` | `∅` | `∅` | `∅` |
| `Nat` | `1` | `ω` | `{∅} ∪ {vsucc m ∣ m ∈ S}` | `ω` |
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetTheory ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS TeleEq towerSet mkTower ptAt projS)
open ConLeche (Name Level Env Expr ConstantVal ConstantInfo IndCaps σ₀ ρ₀)

universe w

variable {V : Type w} [SetTheory V]

/-! ## One component, no parameters, no indices -/

/-- **The datum of an unparameterized, unindexed one-member block** (`lfp0`): its operator's
only fibre (at the point) is `F` of the family's own fibre; constructor `j` has `nf j` fields
over the one hole (`flds j S`). -/
@[expose] noncomputable def lfp0S (nm : Name) (w : (Name → Nat) → Nat) (F : V → V)
    (inj : Nat → List V → V) (n : Nat) (cn : Nat → Name) (nf : Nat → Nat)
    (flds : (j : Nat) → V → TeleS V (nf j)) : LfpDatumS V where
  names := [nm]
  lps := []
  k := 1
  N := 1
  w := w
  nP := 0
  params := fun _ => .nil
  pars := fun _ _ => .nil
  nIdx := fun _ => 0
  ids := fun _ _ _ => .nil
  u := fun _ _ => 0
  Φ := fun _ _ X _ => famOf (fun _ => F (app (X 0) pt)) unitSet
  inj := fun _ _ j fs => inj j fs
  nctors := fun _ => n
  ctorName := fun _ j => cn j
  nF := fun _ j => nf j
  fields := fun _ _ j _ hs => flds j (hs.getD 0 empty)
  resIdx := fun _ _ _ _ _ _ => []

section Lfp0

variable {nm : Name} {w : (Name → Nat) → Nat} {F : V → V} {fits : V → Nat → List V → Prop}
  {inj : Nat → List V → V} {n : Nat} {cn : Nat → Name} {nf : Nat → Nat}
  {flds : (j : Nat) → V → TeleS V (nf j)}

theorem lfp0S_idx (ψ : Name → Nat) (ps : List V) (c : Nat) :
    (lfp0S nm w F inj n cn nf flds).idx ψ ps c = (unitSet : V) := by
  show towerSet 0 (TeleS.nil : TeleS V 0) = _
  rw [ConLeche.SetTheory.Tower.towerSet_nil, unitSetAt_zero]

theorem app_lfp0S_Φ (ψ : Name → Nat) (ps : List V) (X : Nat → V) (c : Nat) :
    app ((lfp0S nm w F inj n cn nf flds).Φ ψ ps X c) pt = F (app (X 0) pt) :=
  app_famOf pt_mem_unitSet

/-- The one hole is the family's only fibre. -/
theorem lfp0S_holes (ψ : Name → Nat) (ps : List V) (X : Nat → V) :
    ((lfp0S nm w F inj n cn nf flds).holes ψ ps X).getD 0 empty = app (X 0) pt := rfl

/-- **The carrier's only fibre is `C`**, the least `F`-closed set of the strict universe. -/
theorem lfp0S_carrier {ψ : Name → Nat} {ps : List V} {C : V}
    (hCu : C ∈ˢ (strictU (w ψ) : V)) (hC : F C ⊆ˢ C)
    (hleast : ∀ S, S ∈ˢ (strictU (w ψ) : V) → F S ⊆ˢ S → C ⊆ˢ S) :
    app ((lfp0S nm w F inj n cn nf flds).carrier ψ ps 0) pt = C := by
  let D := lfp0S nm w F inj n cn nf flds
  have hI : D.idx ψ ps = fun _ => (unitSet : V) := funext (lfp0S_idx ψ ps)
  have hclC : IsClosedTuple (D.w ψ) D.N (D.idx ψ ps) (D.Φ ψ ps)
      (fun _ => famOf (fun _ => C) unitSet) := by
    rw [hI]
    refine ⟨fun _ _ => famOf_mem_famSpace fun _ _ => hCu, fun m _ i hi x hx => ?_⟩
    obtain rfl := mem_unitSet_iff.mp hi
    rw [app_lfp0S_Φ, app_famOf pt_mem_unitSet] at hx
    rw [app_famOf pt_mem_unitSet]
    exact hC x hx
  refine Subset.antisymm ?_ ?_
  · have h := lfpTuple_le hclC 0 Nat.one_pos pt (by rw [hI]; exact pt_mem_unitSet)
    rwa [app_famOf pt_mem_unitSet] at h
  · have hpt : pt ∈ˢ D.idx ψ ps 0 := by rw [hI]; exact pt_mem_unitSet
    refine subset_app_lfpTuple ⟨_, hclC⟩ Nat.one_pos hpt hCu fun X hX => ?_
    refine hleast _ (famSpace_app (hX.1 0 Nat.one_pos) hpt) fun x hx => ?_
    refine hX.2 0 Nat.one_pos pt hpt x ?_
    show x ∈ˢ app (D.Φ ψ ps X 0) pt
    rw [app_lfp0S_Φ]
    exact hx

/-- `lfp0S`'s hole fit, unfolded. -/
theorem lfp0S_hfits {ψ : Name → Nat} {ps : List V} {X : Nat → V} {t : V} {c j : Nat}
    {fs : List V} :
    (lfp0S nm w F inj n cn nf flds).HFits ψ ps X t c j fs ↔
      j < n ∧ FitsS (flds j (app (X 0) pt)) fs :=
  ⟨fun ⟨h1, h2, _, _⟩ => ⟨h1, h2⟩,
    fun ⟨h1, h2⟩ => ⟨h1, h2, rfl, fun l hl => absurd hl (Nat.not_lt_zero l)⟩⟩

/-- **The lfp clause of an unparameterized, unindexed one-member block** (`lfp0_clause`). -/
theorem lfp0S_clause {M : Name → List Nat → V} {C : (Name → Nat) → V}
    (hmaps : ∀ (ψ : Name → Nat) S, S ∈ˢ (strictU (w ψ) : V) → F S ∈ˢ (strictU (w ψ) : V))
    (hfib : ∀ S x, x ∈ˢ F S ↔ ∃ j fs, fits S j fs ∧ x = inj j fs)
    (hCu : ∀ ψ, C ψ ∈ˢ (strictU (w ψ) : V)) (hC : ∀ ψ, F (C ψ) ⊆ˢ C ψ)
    (hleast : ∀ ψ S, S ∈ˢ (strictU (w ψ) : V) → F S ⊆ˢ S → C ψ ⊆ˢ S)
    (hleaf : ∀ ψ : Name → Nat, M nm [] = C ψ)
    (hholes : ∀ S j fs, fits S j fs ↔ j < n ∧ FitsS (flds j S) fs)
    (hzero : ∀ ψ, w ψ = 0 → ∀ j fs, inj j fs = pt)
    (hinjI : ∀ ψ, w ψ ≠ 0 → ∀ j fs j' fs', j < n → j' < n →
      fs.length = nf j → fs'.length = nf j' → inj j fs = inj j' fs' → j = j' ∧ fs = fs')
    (hne : ∀ ψ, w ψ ≠ 0 → ∀ j fs, inj j fs ≠ pt)
    (hctor : ∀ j, j < n → ∀ (ψ : Name → Nat) (fs : List V),
      FitsS (flds j (C ψ)) fs → appList (M (cn j) []) fs = inj j fs)
    (hfok : ∀ (ψ : Name → Nat) (S : V), w ψ ≠ 0 → S ∈ˢ (univ (w ψ) : V) →
      ∀ j, j < n → TeleIn (w ψ) (flds j S))
    (hFacc : ∀ ψ, ∃ A, (w ψ ≠ 0 → A ∈ˢ (tg (w ψ) : V)) ∧ ∀ S j fs, fits S j fs →
      ∃ (B : V) (g : V → V), B ⊆ˢ A ∧ (∀ b, b ∈ˢ B → g b ∈ˢ S) ∧
        ∀ S', (∀ b, b ∈ˢ B → g b ∈ˢ S') → fits S' j fs) :
    LfpClauseS M (lfp0S nm w F inj n cn nf flds) where
  kN := Nat.le_refl 1
  idxOk := fun _ _ _ _ _ => trivial
  maps := fun ψ ps _ => by
    have hI : (lfp0S nm w F inj n cn nf flds).idx ψ ps = fun _ => (unitSet : V) :=
      funext (lfp0S_idx ψ ps)
    rw [hI]
    intro X hX m _
    exact famOf_mem_famSpace fun _ _ =>
      hmaps ψ _ (famSpace_app (hX 0 Nat.one_pos) pt_mem_unitSet)
  fitAcc := fun ψ ps _ => by
    obtain ⟨A, hA, hF⟩ := hFacc ψ
    have hpt : (pt : V) ∈ˢ (lfp0S nm w F inj n cn nf flds).idx ψ ps 0 := by
      rw [lfp0S_idx]; exact pt_mem_unitSet
    refine ⟨A, hA, fun X _ c _ t j fs hf => ?_⟩
    obtain ⟨hj, hsp⟩ := lfp0S_hfits.mp hf
    obtain ⟨B, g, hB, hg, hs⟩ := hF _ j fs ((hholes (app (X 0) pt) j fs).mpr ⟨hj, hsp⟩)
    refine ⟨B, fun b => (0, pt, g b), hB, fun b hb => ⟨Nat.one_pos, hpt, hg b hb⟩,
      fun X' _ h' => lfp0S_hfits.mpr ?_⟩
    exact (hholes (app (X' 0) pt) j fs).mp (hs _ fun b hb => (h' b hb).2.2)
  fibre := fun ψ ps _ X _ c _ t ht x => by
    rw [lfp0S_idx] at ht
    obtain rfl := mem_unitSet_iff.mp ht
    rw [app_lfp0S_Φ, hfib _ x]
    refine exists_congr fun j => exists_congr fun fs => and_congr_left fun _ => ?_
    rw [lfp0S_hfits, hholes]
  leaf := fun mm hmm ψ ps is hp hi => by
    obtain rfl : mm = 0 := Nat.lt_one_iff.mp hmm
    obtain rfl : ps = [] := List.eq_nil_of_length_eq_zero hp.length_eq
    obtain rfl : is = [] := List.eq_nil_of_length_eq_zero hi.length_eq
    show M nm [] = app ((lfp0S nm w F inj n cn nf flds).carrier ψ [] 0) pt
    rw [hleaf ψ, lfp0S_carrier (hCu ψ) (hC ψ) (hleast ψ)]
  mkZero := fun ψ hw _ j fs => hzero ψ hw j fs
  mkInj := fun ψ hw _ _ j fs j' fs' hj hj' hl hl' h => hinjI ψ hw j fs j' fs' hj hj' hl hl' h
  ctor := fun c _ j ψ ps fs t hp _ hf => by
    obtain rfl : ps = [] := List.eq_nil_of_length_eq_zero hp.length_eq
    obtain ⟨hj, hsp⟩ := lfp0S_hfits.mp hf
    rw [lfp0S_carrier (hCu ψ) (hC ψ) (hleast ψ)] at hsp
    exact hctor j hj ψ fs hsp
  parsFit := fun _ _ _ _ => Iff.rfl
  resIdxFit := fun _ _ _ _ _ _ _ _ _ => trivial
  injNePt := fun ψ hw _ j fs => hne ψ hw j fs
  injFrame := fun _ _ _ _ _ _ _ => rfl
  fieldsOk := fun ψ ps _ hw X hX _ _ j hj =>
    hfok ψ _ hw (famSpace_app_univ (hX 0 Nat.one_pos)
      (by rw [lfp0S_idx]; exact pt_mem_unitSet)) j hj

/-! ### The records of a one-member unparameterized block -/

/-- A one-member block is stored at an environment holding its former and its
constructors. -/
theorem lfp0S_stored {env : Env}
    (hT : ∃ cv caps, env.find? nm = some (.indInfo cv caps))
    (hC : ∀ j, j < n → ∃ cv nP nF iT, env.find? (cn j) = some (.ctorInfo cv nP nF iT)) :
    LfpStoredS env (lfp0S nm w F inj n cn nf flds) := by
  refine ⟨fun mm hmm => ?_, fun _ _ j hj => hC j hj⟩
  obtain rfl : mm = 0 := Nat.lt_one_iff.mp hmm
  exact hT

/-- **A one-member unparameterized unindexed block's former reads as its sort.** -/
theorem lfp0S_reads {env : Env} {M : Name → List Nat → V} {cv : ConstantVal} {caps : IndCaps}
    {s : Level} (hf : env.find? nm = some (.indInfo cv caps)) (hlps : cv.levelParams = [])
    (hlen : caps.nparams + caps.nIdx = 0) (hty : cv.type = .sort s)
    (hw : ∀ ψ : Name → Nat, s.eval ψ = w ψ) (hwc : ∀ ψ₁ ψ₂ : Name → Nat, w ψ₁ = w ψ₂) :
    LfpReadsS env M (lfp0S nm w F inj n cn nf flds) := fun mm hmm => by
  obtain rfl : mm = 0 := Nat.lt_one_iff.mp hmm
  refine ⟨cv, caps, hf, hlps, hlen.symm, fun _ => ⟨?_, s, ?_⟩, fun ψ => ?_, fun ψ₁ ψ₂ _ => ?_⟩
  · rw [hlen, hty]; rfl
  · rw [hlen, hty]; rfl
  · show eval M ψ σ₀ ρ₀ cv.type = univ (w ψ)
    rw [hty, eval_sort, hw]
  · exact hwc ψ₁ ψ₂

/-- **A one-member unparameterized block's capability records** (`LfpCaps`). -/
theorem lfp0S_caps {env : Env} {cv : ConstantVal} {caps : IndCaps}
    (hf : env.find? nm = some (.indInfo cv caps))
    (hz : ∀ ψ : Name → Nat, w ψ = 0 → (ConLeche.formerZ cv).holds ψ = true)
    (hlen : caps.nparams + caps.nIdx = 0)
    (hC : ∀ j, j < n → ∃ cv' nPc nF iT, env.find? (cn j) = some (.ctorInfo cv' nPc nF iT) ∧
      ∃ (bs : List Expr) (es : List Expr),
        cv'.type.stripPis (nPc + nF)
          = some (bs, Expr.mkAppN (.const nm (cv'.levelParams.map .param))
              (ConLeche.structPsAt nF nPc ++ es))) :
    LfpCapsS env (lfp0S (V := V) nm w F inj n cn nf flds) := by
  refine ⟨fun mm hmm => ?_, fun c hc j hj => ?_⟩
  · obtain rfl : mm = 0 := Nat.lt_one_iff.mp hmm
    exact ⟨cv, caps, hf, hz, hlen.symm⟩
  · obtain rfl : c = 0 := Nat.lt_one_iff.mp hc
    exact hC j hj

/-- **A one-member unparameterized block's constructors read as their hole telescopes**
(`LfpCtorReads`): per constructor, its canonical abstraction `A` read at the one hole has the
field telescope `flds j` and the body the hole. -/
theorem lfp0S_ctorReads {env : Env} {M : Name → List Nat → V}
    (h : ∀ j, j < n → ∃ cv iT, env.find? (cn j) = some (.ctorInfo cv 0 (nf j) iT) ∧
      cv.type.hasFvar = false ∧ cv.levelParams = [] ∧
      ∃ A, ConLeche.nestCanonCrest [nm] [] 0 cv.type = some A ∧
        A.nestOcc [nm] 0 0 = false ∧ (A.stripPis (nf j)).isSome = true ∧
        (∃ ty, piBody (nf j) A = .fvar 0 ty) ∧
        ∀ (ψ : Name → Nat) (hs : List V),
          TeleEq (evalTele M ψ (crestVal [] hs) (nf j) ρ₀ A) (flds j (hs.getD 0 empty)) ∧
          ∀ fs : List V, FitsS (flds j (hs.getD 0 empty)) fs →
            eval M ψ (crestVal [] hs) (pushList fs ρ₀) (piBody (nf j) A) = hs.getD 0 empty) :
    LfpCtorReadsS env M (lfp0S (V := V) nm w F inj n cn nf flds) := by
  refine ⟨rfl, fun c hc j hj => ?_⟩
  obtain rfl : c = 0 := Nat.lt_one_iff.mp hc
  obtain ⟨cv, iT, hf, hcf, hl, A, hA, hocc, hstrip, ⟨ty, hbody⟩, hrd⟩ := h j hj
  refine ⟨cv, iT, hf, hcf, hl, fun ψ ps hp _ => ?_, A, by rw [hl]; exact hA, hocc, hstrip,
    ⟨ty, [], hbody, fun _ _ _ _ _ => rfl⟩, fun ψ ps hs hp _ _ => ?_⟩
  · obtain rfl : ps = [] := List.eq_nil_of_length_eq_zero hp.length_eq
    trivial
  · obtain rfl : ps = [] := List.eq_nil_of_length_eq_zero hp.length_eq
    obtain ⟨hte, hb⟩ := hrd ψ hs
    exact ⟨hte, fun fs hfs => hb fs hfs⟩

/-- **A one-member unparameterized block's constructors, read back** (`LfpCtorResS`): with no
parameters the converse is trivial; the result indices are none, as each stored constructor
type's conclusion has no argument. -/
theorem lfp0S_ctorRes {env : Env} {M : Name → List Nat → V}
    (h : ∀ j, j < n → ∀ cv iT, env.find? (cn j) = some (.ctorInfo cv 0 (nf j) iT) →
      (piBody (nf j) cv.type).getAppArgs = []) :
    LfpCtorResS env M (lfp0S (V := V) nm w F inj n cn nf flds) := by
  refine ⟨fun c _ j _ cv iT _ ψ ps hp => ?_, fun c hc j hj cv iT hf ψ ps fs _ _ => ?_⟩
  · obtain rfl : ps = [] := List.eq_nil_of_length_eq_zero hp.length_eq
    trivial
  · obtain rfl : c = 0 := Nat.lt_one_iff.mp hc
    show ((piBody (nf j) (piBody 0 cv.type)).getAppArgs.drop 0).map _ = []
    rw [show piBody 0 cv.type = cv.type from rfl, h j hj cv iT hf]
    rfl

/-- **The formers' converse parameter clause** (`LfpFamParsS`) of a parameterless block: trivial. -/
theorem lfp0S_famPars {env : Env} {M : Name → List Nat → V} :
    LfpFamParsS env M (lfp0S (V := V) nm w F inj n cn nf flds) := by
  intro _ _ _ _ _ _ ψ ps hp
  obtain rfl : ps = [] := List.eq_nil_of_length_eq_zero hp.length_eq
  trivial

end Lfp0

/-! ## `Empty` and `False`: no constructor -/

/-- The zero-constructor datum at sort level `w`. -/
@[expose] noncomputable def emptyLfpS (nm : Name) (w : Nat) : LfpDatumS V :=
  lfp0S nm (fun _ => w) (fun _ => empty) (fun _ _ => unitAt w) 0 (fun _ => nm) (fun _ => 0)
    (fun _ _ => .nil)

/-- **The clause of a zero-constructor type** whose leaf is the empty set — `Empty` at
`w = 1`, `False` at `w = 0`. -/
theorem emptyLfpS_clause {M : Name → List Nat → V} {nm : Name} (w : Nat)
    (hleaf : M nm [] = empty) : LfpClauseS M (emptyLfpS (V := V) nm w) :=
  lfp0S_clause (C := fun _ => empty) (fits := fun _ _ _ => False)
    (fun _ _ _ => empty_mem_strictU w)
    (fun _ x => ⟨fun h => absurd h (not_mem_empty x), fun ⟨_, _, h, _⟩ => h.elim⟩)
    (fun _ => empty_mem_strictU w) (fun _ => Subset.refl _)
    (fun _ _ _ _ x hx => absurd hx (not_mem_empty x)) (fun _ => hleaf)
    (fun _ j _ => ⟨False.elim, fun h => absurd h.1 (Nat.not_lt_zero j)⟩)
    (fun _ hw _ _ => by show (unitAt w : V) = pt; rw [show w = 0 from hw, unitAt_zero])
    (fun _ _ j _ _ _ hj => absurd hj (Nat.not_lt_zero j))
    (fun _ hw _ _ => by
      show (unitAt w : V) ≠ pt
      rw [unitAt_pos hw]; exact pt_ne_empty.symm)
    (fun j hj => absurd hj (Nat.not_lt_zero j))
    (fun _ _ _ _ j hj => absurd hj (Nat.not_lt_zero j))
    (fun _ => ⟨empty, fun _ => empty_mem_tg w, fun _ _ _ h => h.elim⟩)

/-! ## `Nat`: zero and successor -/

/-- The zero/successor fibre: `{∅} ∪ {vsucc m ∣ m ∈ S}`. -/
@[expose] noncomputable def natFS (S : V) : V :=
  sUnion (upair (upair empty empty) (image vsucc S))

/-- `Nat`'s constructors' field counts. -/
@[expose] def natNF : Nat → Nat
  | 0 => 0
  | _ + 1 => 1

/-- `Nat`'s constructors' fields over the hole: `zero` none, `succ` the hole. -/
@[expose] def natFldsS : (j : Nat) → V → TeleS V (natNF j)
  | 0, _ => .nil
  | _ + 1, S => .cons S fun _ => .nil

/-- `Nat`'s constructors' fit at the hole `S`. -/
@[expose] def natFitsS (S : V) (j : Nat) (fs : List V) : Prop :=
  (j = 0 ∧ fs = []) ∨ (j = 1 ∧ ∃ m, fs = [m] ∧ m ∈ˢ S)

/-- `Nat`'s injections: `zero ↦ ∅`, `succ m ↦ vsucc m`. -/
@[expose] noncomputable def natInjS (j : Nat) (fs : List V) : V :=
  if j = 0 then empty else vsucc (fs.headD empty)

/-- The pinned `Nat`'s datum (sort level `1`), its constructors `zn` and `sn`. -/
@[expose] noncomputable def natLfpS (nm zn sn : Name) : LfpDatumS V :=
  lfp0S nm (fun _ => 1) natFS natInjS 2 (fun j => if j = 0 then zn else sn) natNF natFldsS

theorem mem_natFS {S x : V} : x ∈ˢ natFS S ↔ x = empty ∨ ∃ m, m ∈ˢ S ∧ x = vsucc m := by
  unfold natFS
  rw [mem_sUnion]
  constructor
  · rintro ⟨y, hy, hxy⟩
    rcases mem_upair.mp hy with rfl | rfl
    · rcases mem_upair.mp hxy with h | h <;> exact Or.inl h
    · obtain ⟨m, hm, rfl⟩ := mem_image.mp hxy
      exact Or.inr ⟨m, hm, rfl⟩
  · rintro (rfl | ⟨m, hm, rfl⟩)
    · exact ⟨_, mem_upair.mpr (Or.inl rfl), mem_upair.mpr (Or.inl rfl)⟩
    · exact ⟨_, mem_upair.mpr (Or.inr rfl), mem_image.mpr ⟨m, hm, rfl⟩⟩

theorem natFldsS_fits {S : V} {j : Nat} {fs : List V} (hj : j < 2) :
    FitsS (natFldsS j S) fs ↔ (j = 0 ∧ fs = []) ∨ (j = 1 ∧ ∃ m, fs = [m] ∧ m ∈ˢ S) := by
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · cases fs <;> simp [natFldsS, FitsS]
  · match fs with
    | [] => simp [natFldsS, FitsS]
    | [m] => simp [natFldsS, FitsS]
    | _ :: _ :: _ => simp [natFldsS, FitsS]

/-- **The pinned `Nat`'s clause**: `ω` is the least fixed point of the zero/successor operator,
its constructors `∅` and `natSuccV`. -/
theorem natLfpS_clause {M : Name → List Nat → V} {nm zn sn : Name}
    (hleaf : M nm [] = omega) (hzero : M zn [] = natzero) (hsucc : M sn [] = natSuccV V) :
    LfpClauseS M (natLfpS (V := V) nm zn sn) :=
  lfp0S_clause (C := fun _ => omega) (fits := natFitsS)
    (fun _ S hS => by
      have hS' := mem_tg_of_mem_strictU hS
      have hU : IsTGUniverse (Mem (V := V)) (tg 1) := tg_isTGUniverse (by decide)
      have h0 : (empty : V) ∈ˢ tg 1 := hU.empty_mem hS'
      refine (mem_strictU_pos (by decide)).mpr ⟨hU.sUnion_mem (hU.upair_mem hS'
        (hU.upair_mem hS' h0 h0) (hU.image_mem hS' ?_)), fun he => ?_, fun hp => ?_⟩
      · intro m hm
        have hmU : m ∈ˢ (tg 1 : V) := hU.transitive hS' hm
        exact hU.binUnion_mem hS' hmU (hU.sing_mem hS' hmU)
      · have h1 : (empty : V) ∈ˢ natFS S := mem_natFS.mpr (Or.inl rfl)
        rw [he] at h1
        have h2 := empty_mem_ptTag (V := V)
        rw [← mem_pt.mp h1] at h2
        exact not_mem_empty _ h2
      · rcases mem_natFS.mp hp with h | ⟨m, -, h⟩
        · exact pt_ne_empty h
        · exact vsucc_ne_pt' m h.symm)
    (fun S x => by
      rw [mem_natFS]
      constructor
      · rintro (rfl | ⟨m, hm, rfl⟩)
        · exact ⟨0, [], Or.inl ⟨rfl, rfl⟩, rfl⟩
        · exact ⟨1, [m], Or.inr ⟨rfl, m, rfl, hm⟩, rfl⟩
      · rintro ⟨j, fs, ⟨rfl, rfl⟩ | ⟨rfl, m, rfl, hm⟩, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨m, hm, rfl⟩)
    (fun _ => omega_mem_strictU_succ 0)
    (fun _ x hx => by
      rcases mem_natFS.mp hx with rfl | ⟨m, hm, rfl⟩
      · exact empty_mem_omega
      · exact vsucc_mem_omega hm)
    (fun _ S _ hS => by
      intro n hn
      have hI : Inductive (sep (omega : V) fun x => x ∈ˢ S) := by
        refine ⟨mem_sep.mpr ⟨empty_mem_omega, hS _ (mem_natFS.mpr (Or.inl rfl))⟩,
          fun m hm => ?_⟩
        obtain ⟨hmo, hmS⟩ := mem_sep.mp hm
        exact mem_sep.mpr ⟨vsucc_mem_omega hmo, hS _ (mem_natFS.mpr (Or.inr ⟨m, hmS, rfl⟩))⟩
      exact (mem_sep.mp (omega_subset_inductive hI n hn)).2)
    (fun _ => hleaf)
    (fun S j fs => by
      constructor
      · intro h
        have hj : j < 2 := by rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
        exact ⟨hj, (natFldsS_fits hj).mpr h⟩
      · rintro ⟨hj, h⟩; exact (natFldsS_fits hj).mp h)
    (fun _ h => absurd h (by decide))
    (fun _ _ j fs j' fs' hj hj' hl hl' h => by
      unfold natInjS at h
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;>
        rcases (show j' = 0 ∨ j' = 1 by omega) with rfl | rfl
      · rw [List.eq_nil_of_length_eq_zero hl, List.eq_nil_of_length_eq_zero hl']
        exact ⟨rfl, rfl⟩
      · simp only [ite_true, show (1 : Nat) ≠ 0 by decide, ite_false] at h
        exact absurd h.symm (vsucc_ne_empty _)
      · simp only [ite_true, show (1 : Nat) ≠ 0 by decide, ite_false] at h
        exact absurd h (vsucc_ne_empty _)
      · simp only [show (1 : Nat) ≠ 0 by decide, ite_false] at h
        match fs, fs', hl, hl' with
        | [m], [m'], _, _ =>
          have h' : vsucc m = vsucc m' := by simpa using h
          exact ⟨rfl, by rw [vsucc_inj' h']⟩)
    (fun _ _ j fs h => by
      unfold natInjS at h
      split at h
      · exact pt_ne_empty h.symm
      · exact vsucc_ne_pt' _ h)
    (fun j hj ψ fs hsp => by
      rcases (natFldsS_fits hj).mp hsp with ⟨rfl, rfl⟩ | ⟨rfl, m, rfl, hm⟩
      · show M (if (0 : Nat) = 0 then zn else sn) [] = natInjS 0 []
        rw [ite_eq_left rfl, hzero]; simp [natInjS, natzero]
      · show app (M (if (1 : Nat) = 0 then zn else sn) []) m = natInjS 1 [m]
        rw [ite_eq_right (by decide), hsucc, natSuccV_app V hm]
        simp [natInjS, natsucc])
    (fun _ S _ hS j hj => by
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · trivial
      · exact ⟨by simpa using hS, fun _ _ => trivial⟩)
    (fun _ => by
      refine ⟨unitSet, fun _ => unitSet_mem_tg 1, fun S j fs h => ?_⟩
      rcases h with h | ⟨hj, m, hfs, hm⟩
      · exact ⟨empty, fun _ => empty, empty_subset _, fun b hb => absurd hb (not_mem_empty b),
          fun _ _ => Or.inl h⟩
      · exact ⟨unitSet, fun _ => m, Subset.refl _, fun _ _ => hm,
          fun _ h' => Or.inr ⟨hj, m, hfs, h' pt pt_mem_unitSet⟩⟩)

/-! ## `Eq`: two parameters, one index, one field-less constructor

`Eq.{u} {α : Sort u} (a : α) : α → Prop`: its constructor `refl` has no field, so its
operator is constant in the tuple — at the parameters `[α, a]` the fibre over the index tuple
`t` is the truth value of `a = t.0` (`eqFibS`), and the least fixed point is that constant. -/

/-- `Eq`'s fibre at the parameters `ps = [α, a]` over the index tuple `t`. -/
@[expose] noncomputable def eqFibS (ps : List V) (t : V) : V :=
  truthVal (ps.getD 1 empty = projS 0 t)

/-- `Eq`'s index telescope at the parameters: one index in `α`. -/
@[expose] noncomputable def eqIdsS (ps : List V) : TeleS V 1 := .cons (ps.getD 0 empty) fun _ => .nil

/-- **`Eq`'s datum**: the former `nm` at the level parameters `lps`, parameters `α : Sort lv`
and `a : α`, the index `b : α`, the constructor `cn` with no field and the result index `a`. -/
@[expose] noncomputable def eqLfpS (nm cn : Name) (lps : List Name) (lv : (Name → Nat) → Nat) :
    LfpDatumS V where
  names := [nm]
  lps := lps
  k := 1
  N := 1
  w := fun _ => 0
  nP := 2
  params := fun ψ => .cons (univ (lv ψ)) fun A => .cons A fun _ => .nil
  pars := fun _ ψ => .cons (univ (lv ψ)) fun A => .cons A fun _ => .nil
  nIdx := fun _ => 1
  ids := fun _ _ ps => eqIdsS ps
  u := fun _ ψ => lv ψ
  Φ := fun ψ ps _ _ => famOf (eqFibS ps) (towerSet (lv ψ) (eqIdsS ps))
  inj := fun _ _ _ _ => pt
  nctors := fun _ => 1
  ctorName := fun _ _ => cn
  nF := fun _ _ => 0
  fields := fun _ _ _ _ _ => .nil
  resIdx := fun _ _ _ ps _ _ => [ps.getD 1 empty]

section EqLfp

variable {nm cn : Name} {lps : List Name} {lv : (Name → Nat) → Nat}

/-- `Eq`'s operator is constant, so its carrier is the operator's value. -/
theorem app_eqLfpS_carrier {ψ : Name → Nat} {ps : List V} {t : V}
    (ht : t ∈ˢ towerSet (lv ψ) (eqIdsS ps)) :
    app ((eqLfpS (V := V) nm cn lps lv).carrier ψ ps 0) t = eqFibS ps t := by
  let D := eqLfpS (V := V) nm cn lps lv
  let K : Nat → V := fun _ => famOf (eqFibS ps) (towerSet (lv ψ) (eqIdsS ps))
  have hK : InTupleSpace (D.w ψ) D.N (D.idx ψ ps) K := fun _ _ =>
    famOf_mem_famSpace fun _ _ => by
      show _ ∈ˢ (strictU 0 : V); rw [strictU_zero]; exact truthVal_mem_univZero _
  have hcl : IsClosedTuple (D.w ψ) D.N (D.idx ψ ps) (D.Φ ψ ps) K :=
    ⟨hK, TupleLe.refl _ _ _⟩
  have hmono : MonoTuple (D.w ψ) D.N (D.idx ψ ps) (D.Φ ψ ps) :=
    fun _ _ _ _ _ => TupleLe.refl _ _ _
  have h1 := lfpTuple_le hcl 0 Nat.one_pos t ht
  have h2 := lfpTuple_closed ⟨K, hcl⟩ hmono (fun _ _ => hK) 0 Nat.one_pos t ht
  have hKt : app (K 0) t = eqFibS ps t := app_famOf ht
  rw [← hKt]
  exact Subset.antisymm h1 h2

/-- The index tuple's first projection is the index — at `Prop` both are the point. -/
theorem eqFibS_ptAt {u : Nat} {A a b : V}
    (hA : A ∈ˢ (univ u : V)) (ha : a ∈ˢ A) (hb : b ∈ˢ A) :
    eqFibS [A, a] (ptAt u (mkTower [b])) = eqv a b := by
  unfold eqFibS eqv
  refine truthVal_congr ?_
  show a = projS 0 (ptAt u (mkTower [b])) ↔ a = b
  by_cases hu : u = 0
  · subst hu
    rw [univ_zero] at hA
    rw [ConLeche.SetTheory.Tower.ptAt_zero, eq_pt_of_mem_univZero hA ha,
      eq_pt_of_mem_univZero hA hb]
    show pt = sfst pt ↔ pt = pt
    rw [sfst_pt]
  · rw [ConLeche.SetTheory.Tower.ptAt_pos hu]
    show a = sfst (spair b (mkTower [])) ↔ a = b
    rw [sfst_spair]

/-- **`Eq`'s clause**, from its former's value at a fitting spine (the truth value of the
equation) and its constructor's (the point). -/
theorem eqLfpS_clause {M : Name → List Nat → V}
    (hleaf : ∀ (ψ : Name → Nat) (A a b : V), A ∈ˢ (univ (lv ψ) : V) →
      a ∈ˢ A → b ∈ˢ A → appList (M nm (lps.map ψ)) [A, a, b] = eqv a b)
    (hctor : ∀ ψ : Name → Nat, M cn (lps.map ψ) = pt) :
    LfpClauseS M (eqLfpS (V := V) nm cn lps lv) where
  kN := Nat.le_refl 1
  idxOk := fun ψ ps hp _ _ => by
    match ps, hp with
    | [A, a], ⟨hA, _, _⟩ => exact ⟨hA, fun _ _ => trivial⟩
  maps := fun ψ ps _ X _ _ _ =>
    famOf_mem_famSpace fun _ _ => by
      show _ ∈ˢ (strictU 0 : V); rw [strictU_zero]; exact truthVal_mem_univZero _
  fitAcc := fun ψ ps _ => ⟨empty, fun hw => absurd rfl hw, fun X _ c _ t j fs hf =>
    ⟨empty, fun _ => (0, pt, pt), empty_subset _, fun b hb => absurd hb (not_mem_empty b),
      fun Y _ _ => by
        obtain ⟨hj, hfs, hl, hidx⟩ := hf
        exact ⟨hj, hfs, hl, hidx⟩⟩⟩
  fibre := fun ψ ps _ X _ c _ t ht x => by
    show x ∈ˢ app (famOf (eqFibS ps) _) t ↔ _
    rw [app_famOf (show t ∈ˢ towerSet (lv ψ) (eqIdsS ps) from ht)]
    unfold eqFibS
    rw [mem_truthVal]
    constructor
    · rintro ⟨h, hx⟩
      refine ⟨0, [], ⟨Nat.one_pos, trivial, rfl, fun l hl => ?_⟩, hx⟩
      obtain rfl : l = 0 := Nat.lt_one_iff.mp hl
      exact h
    · rintro ⟨j, fs, ⟨_, _, _, hidx⟩, hx⟩
      exact ⟨hidx 0 Nat.one_pos, hx⟩
  leaf := fun mm hmm ψ ps is hp hi => by
    obtain rfl : mm = 0 := Nat.lt_one_iff.mp hmm
    match ps, is, hp, hi with
    | [A, a], [b], ⟨hA, ha, _⟩, ⟨hb, _⟩ =>
      show appList (M nm (lps.map ψ)) [A, a, b] =
        app ((eqLfpS (V := V) nm cn lps lv).carrier ψ [A, a] 0) (ptAt (lv ψ) (mkTower [b]))
      rw [app_eqLfpS_carrier (ConLeche.SetTheory.Tower.ptAt_mkTower_mem
        (show FitsS (eqIdsS [A, a]) [b] from ⟨hb, trivial⟩)), eqFibS_ptAt hA ha hb]
      exact hleaf ψ A a b hA ha hb
  mkZero := fun _ _ _ _ _ => rfl
  mkInj := fun _ hw => absurd rfl hw
  injNePt := fun _ hw => absurd rfl hw
  injFrame := fun _ _ hw => absurd rfl hw
  fieldsOk := fun _ _ _ hw => absurd rfl hw
  ctor := fun _ _ _ ψ ps fs _ _ _ _ => by
    show appList (M cn (lps.map ψ)) (ps ++ fs) = pt
    rw [hctor]
    induction ps ++ fs with
    | nil => rfl
    | cons a as ih => rw [appList_cons, app_pt]; exact ih
  parsFit := fun _ _ _ _ => Iff.rfl
  resIdxFit := fun ψ ps hp _ _ _ _ fs _ => by
    match ps, hp with
    | [A, a], ⟨_, ha, _⟩ => exact ⟨ha, trivial⟩

/-- **`Eq`'s constructor, read back** (`LfpCtorResS`), its stored type
`∀ {α : Sort p} (a : α), nm α a a` (any level arguments): its parameter binders are the
block's, its conclusion's index argument the parameter `a`. -/
theorem eqLfpS_ctorRes {env : Env} {M : Name → List Nat → V} {p : Name}
    (hR : ∀ cv iT, env.find? cn = some (.ctorInfo cv 2 0 iT) → ∃ us, cv.type =
      .forallE (.sort (.param p)) (.forallE (.bvar 0)
        (.app (.app (.app (.const nm us) (.bvar 1)) (.bvar 0)) (.bvar 0)))) :
    LfpCtorResS env M (eqLfpS (V := V) nm cn lps fun ψ => ψ p) := by
  refine ⟨fun c _ j _ cv iT hf ψ ps hp => ?_, fun c _ j _ cv iT hf ψ ps fs hp hfs => ?_⟩
  · obtain ⟨us, hty⟩ := hR cv iT hf
    have hp' : FitsS (teleS M ψ 2 (.forallE (.sort (.param p)) (.forallE (.bvar 0)
        (.app (.app (.app (.const nm us) (.bvar 1)) (.bvar 0)) (.bvar 0))))) ps := hty ▸ hp
    match ps, hp' with
    | [A, a], ⟨hA, ha, _⟩ => exact ⟨hA, ha, trivial⟩
  · obtain ⟨us, hty⟩ := hR cv iT hf
    obtain rfl : fs = [] := List.eq_nil_of_length_eq_zero hfs.length_eq
    match ps, hp with
    | [A, a], _ =>
      show ((piBody 0 (piBody 2 cv.type)).getAppArgs.drop 2).map _ = [a]
      rw [hty]
      rfl

/-- **`Eq`'s formers' converse parameter clause** (`LfpFamParsS`): the stored former's two
parameter binders read as the datum's. -/
theorem eqLfpS_famPars {env : Env} {M : Name → List Nat → V} {p : Name}
    (hE : ∀ cv caps, env.find? nm = some (.indInfo cv caps) → cv.type =
      .forallE (.sort (.param p)) (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))) :
    LfpFamParsS env M (eqLfpS (V := V) nm cn lps fun ψ => ψ p) := by
  intro mm hmm cv caps hf _ ψ ps hp
  obtain rfl : mm = 0 := Nat.lt_one_iff.mp hmm
  have hp' : FitsS (teleS M ψ 2 (.forallE (.sort (.param p)) (.forallE (.bvar 0)
      (.forallE (.bvar 1) (.sort .zero))))) ps := hE cv caps hf ▸ hp
  match ps, hp' with
  | [A, a], ⟨hA, ha, _⟩ => exact ⟨hA, ha, trivial⟩

end EqLfp

end ConLeche.Model
