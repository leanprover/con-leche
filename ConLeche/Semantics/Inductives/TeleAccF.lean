module

public import ConLeche.Semantics.Inductives.HoleAcc

@[expose] public section

/-!
# A field telescope over frames, accessible; onto hole lists (task NOTERM, L5 Nest)

The value form of `TeleAccP` (`Semantics/Inductives/TeleAcc.lean`) and of the step between the
walk's accessibility and the block datum's (`BlockAccRun.teleAccP_of_piAccThen`):

* `TeleAccF`: every field of a flat telescope over frames — field `l`'s domain `Dom l σ`, read at
  a frame holding the earlier fields at the levels `base ..< base + l` — accessible under the
  earlier ones (`underBoth` at the field's own level);
* `blockFrame nP k ps hs pre`: a constructor's frame — the parameters at `0 ..< nP`, the holes
  at `nP ..< nP + k`, the earlier fields from `nP + k` (the old crest frame `crestVal`, extended
  by the fields; `setF` at the next level appends a field, `blockFrame_snoc`), with
  `@[fo_def] DefFrame.blockFrame_apply`;
* `liftRel`: a relation on hole lists (`SetModel/TeleAcc.lean`'s `HoleRel`) seen on the frames
  of fixed parameters and earlier fields, with `liftRel_def` and `liftRel_ptHitStable`;
* **the bridge** `teleAccS_of_teleAccF`: accessibility over frames along the lifted relation is
  `TeleAcc` over hole lists, shifting encoded support items `occEncItem i vs y ↦ occEncItem (i - nP) vs y`
  via `shiftOccTag nP` in a definable graph map;
* the side conditions of `LfpDatum.fitAcc_holes` from the readings: a bound or an ordinary
  domain reading only the parameters and the ordinary earlier fields (`TMent`, `InvOnF`) reads
  alike at frames agreeing there (`invOnF_tagr`), and a result index constant along the
  relation under the fields reads alike at two hole lists both fits reach (`underTeleF_fit`).
-/

namespace ConLeche.Sem

open SetTheory ConLeche.SetModel
open ConLeche.SetTheory.Tower (TeleS FitsS)

universe u

variable {V : Type u} [SetTheory V]

/-! ## The telescope over frames -/

/-- **Every field accessible under the earlier ones**, field `l` at level `base + l`, with its own
bound `Af l` of the level, its domain small. -/
def TeleAccF (w : Nat) (Af : Nat → (Nat → V) → V) (Q : Nat → Nat → Prop)
    (Dom : Nat → (Nat → V) → V) (base : Nat) : Nat → Nat → FrameRel V → Prop
  | _, 0, _ => True
  | l, n + 1, R => AccOnF w Q R (Af l) (Dom l) ∧ SizeOnF w R (Af l) ∧
      (∀ σ σ₀, R σ σ₀ → SmallAt w (Dom l σ)) ∧
      TeleAccF w Af Q Dom base (l + 1) n (R.underBoth (base + l) (Dom l))

/-- `TeleAccF` is antitone in the relation. -/
theorem TeleAccF.anti {w : Nat} {Af : Nat → (Nat → V) → V} {Q : Nat → Nat → Prop}
    {Dom : Nat → (Nat → V) → V} {base : Nat} :
    ∀ (l n : Nat) {R R' : FrameRel V}, TeleAccF w Af Q Dom base l n R → R'.Sub R →
      TeleAccF w Af Q Dom base l n R'
  | _, 0, _, _, _, _ => trivial
  | l, n + 1, _, _, ⟨h1, h2, h3, h4⟩, hs =>
    ⟨h1.anti hs, h2.anti hs, fun σ σ₀ hR => h3 σ σ₀ (hs σ σ₀ hR),
      TeleAccF.anti (l + 1) n h4 (hs.underBoth _ _)⟩

/-- `TeleAccF` reads the bounds from field `l` on only. -/
theorem TeleAccF.congrAf {w : Nat} {Af Af' : Nat → (Nat → V) → V} {Q : Nat → Nat → Prop}
    {Dom : Nat → (Nat → V) → V} {base : Nat} :
    ∀ (l n : Nat) {R : FrameRel V}, (∀ l', l ≤ l' → Af l' = Af' l') →
      TeleAccF w Af Q Dom base l n R → TeleAccF w Af' Q Dom base l n R
  | _, 0, _, _, _ => trivial
  | l, n + 1, _, h, ⟨h1, h2, h3, h4⟩ => by
    rw [h l (Nat.le_refl _)] at h1 h2
    exact ⟨h1, h2, h3, TeleAccF.congrAf (l + 1) n (fun l' hl' => h l' (by omega)) h4⟩

/-- The relation under `n` fields from field `l`. -/
def underTeleF (Dom : Nat → (Nat → V) → V) (base : Nat) : Nat → Nat → FrameRel V → FrameRel V
  | _, 0, R => R
  | l, n + 1, R => underTeleF Dom base (l + 1) n (R.underBoth (base + l) (Dom l))

/-! ## A constructor's frame -/

/-- **A constructor's frame**: the parameters at `0 ..< nP`, the holes at `nP ..< nP + k`, the
fields from `nP + k`. -/
noncomputable def blockFrame (nP k : Nat) (ps hs pre : List V) : Nat → V := fun l =>
  if l < nP then ps.getD l empty else if l < nP + k then hs.getD (l - nP) empty
  else pre.getD (l - (nP + k)) empty

/-- **Opening the next field appends it.** -/
theorem blockFrame_snoc (nP k : Nat) (ps hs pre : List V) (a : V) :
    setF (blockFrame nP k ps hs pre) (nP + k + pre.length) a = blockFrame nP k ps hs (pre ++ [a]) := by
  funext l
  unfold setF blockFrame
  by_cases hl : l = nP + k + pre.length
  · subst hl
    have e1 : ¬ nP + k + pre.length < nP := by omega
    have e2 : ¬ nP + k + pre.length < nP + k := by omega
    simp only [↓reduceIte, e1, e2]
    rw [show nP + k + pre.length - (nP + k) = pre.length by
      omega, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  · simp only [hl, ↓reduceIte]
    split
    · rfl
    split
    · rfl
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    by_cases hlt : l - (nP + k) < pre.length
    · rw [List.getElem?_append_left hlt]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]

/-- A hole level reads the hole. -/
theorem blockFrame_hole {nP k : Nat} {ps hs pre : List V} {i : Nat} (h1 : nP ≤ i)
    (h2 : i < nP + k) : blockFrame nP k ps hs pre i = hs.getD (i - nP) empty := by
  have e1 : ¬ i < nP := by omega
  unfold blockFrame; simp only [e1, h2, ↓reduceIte]

/-- Slots from `nP + k + pre.length` on read `empty`. -/
theorem blockFrame_ge_empty {nP k : Nat} {ps hs pre : List V} {j : Nat}
    (hj : nP + k + pre.length ≤ j) : blockFrame nP k ps hs pre j = empty := by
  unfold blockFrame
  have e1 : ¬ j < nP := by omega
  have e2 : ¬ j < nP + k := by omega
  simp only [e1, e2, ↓reduceIte, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_none (by omega)]
  rfl

@[fo_def] theorem DefFrame.blockFrame_apply {m nPs nH l : Nat} {nP k : Nat}
    {ps hs pre : (Fin m → V) → List V}
    (hps : DefList m nPs ps) (hhs : DefList m nH hs) (hpre : DefList m l pre) :
    DefFrame m fun env => blockFrame nP k (ps env) (hs env) (pre env) :=
  ⟨fun i => by
    unfold blockFrame
    by_cases h1 : i < nP
    · simp only [h1, ↓reduceIte]
      exact DefFun.list_getD_apply i hps DefFun.empty
    · by_cases h2 : i < nP + k
      · simp only [h1, h2, ↓reduceIte]
        exact DefFun.list_getD_apply (i - nP) hhs DefFun.empty
      · simp only [h1, h2, ↓reduceIte]
        exact DefFun.list_getD_apply (i - (nP + k)) hpre DefFun.empty⟩

/-- **A relation on hole lists, on the frames** of the parameters `ps` and the earlier fields
`pre`. -/
def liftRel (nP k : Nat) (ps pre : List V) (R : HoleRel V) : FrameRel V :=
  fun σ σ' => ∃ hs hs', R hs hs' ∧ σ = blockFrame nP k ps hs pre ∧ σ' = blockFrame nP k ps hs' pre

theorem liftRel_emptyAbove (nP k : Nat) (ps pre : List V) (R : HoleRel V) :
    ∀ σ σ', liftRel nP k ps pre R σ σ' → ∀ j, nP + k + pre.length ≤ j → σ j = empty := by
  rintro _ _ ⟨_, _, _, rfl, rfl⟩ j hj
  exact blockFrame_ge_empty hj

theorem liftRel_ptHitStable {nP k : Nat} {ps pre : List V} {R : HoleRel V}
    {Q Q' : Nat → Nat → Prop} (hQ : ∀ i n, Q i n → nP ≤ i ∧ i < nP + k ∧ Q' (i - nP) n)
    (hR : R.PtHitStable Q') : (liftRel nP k ps pre R).PtHitStable Q := by
  rintro _ _ ⟨hs, hs', hR', rfl, rfl⟩ i vs hq hnp
  obtain ⟨h1, h2, hq'⟩ := hQ i vs.length hq
  rw [blockFrame_hole h1 h2] at hnp ⊢
  exact hR hs hs' hR' (i - nP) vs hq' hnp

theorem liftRel_def {nP k : Nat} (ps pre : List V) {R : HoleRel V}
    (hRlen : ∀ hs hs', R hs hs' → hs.length = k ∧ hs'.length = k)
    (hRdef : DefRelCtx fun p : (Fin k → V) × (Fin k → V) => R (List.ofFn p.1) (List.ofFn p.2)) :
    (liftRel nP k ps pre R).Def (nP + k + pre.length) := by
  let D := nP + k + pre.length
  refine ⟨fun _ _ ⟨hs, hs', _, h1, h2⟩ j hj => by
      rw [h1, h2, blockFrame_ge_empty hj, blockFrame_ge_empty hj], fun tail => ?_⟩
  by_cases htail : ∀ j, D ≤ j → tail j = empty
  · have hR_comp : DefRel (D + D) fun v =>
        R (List.ofFn fun t : Fin k => (ftake v) ⟨nP + t.val, by omega⟩)
          (List.ofFn fun t : Fin k => (fdrop v) ⟨nP + t.val, by omega⟩) :=
      DefRelCtx.comp (α := (Fin k → V) × (Fin k → V)) hRdef
        (T := fun v => (fun t : Fin k => (ftake v) ⟨nP + t.val, by omega⟩,
                        fun t : Fin k => (fdrop v) ⟨nP + t.val, by omega⟩))
        (fun idx => by fo_def)
    have hPs : DefRel (D + D) fun v =>
        (∀ i : Fin nP, (ftake v) ⟨i.val, by omega⟩ = ps.getD i.val empty ∧
          (fdrop v) ⟨i.val, by omega⟩ = ps.getD i.val empty) := by
      refine DefRel.finForall fun i => ?_
      fo_def
    have hPre : DefRel (D + D) fun v =>
        (∀ i : Fin pre.length, (ftake v) ⟨nP + k + i.val, by omega⟩ = pre.getD i.val empty ∧
          (fdrop v) ⟨nP + k + i.val, by omega⟩ = pre.getD i.val empty) := by
      refine DefRel.finForall fun i => ?_
      fo_def
    refine (by fo_def [hPs, hPre, hR_comp] :
        DefRelCtx fun p : (Fin D → V) × (Fin D → V) =>
          (∀ i : Fin nP, p.1 ⟨i.val, by omega⟩ = ps.getD i.val empty ∧
            p.2 ⟨i.val, by omega⟩ = ps.getD i.val empty) ∧
          (∀ i : Fin pre.length, p.1 ⟨nP + k + i.val, by omega⟩ = pre.getD i.val empty ∧
            p.2 ⟨nP + k + i.val, by omega⟩ = pre.getD i.val empty) ∧
          R (List.ofFn fun t : Fin k => p.1 ⟨nP + t.val, by omega⟩)
            (List.ofFn fun t : Fin k => p.2 ⟨nP + t.val, by omega⟩)).congr fun p => ?_
    have heq_of : ∀ (xs : Fin D → V) (hs : List V), hs.length = k →
        (patch D xs tail = blockFrame nP k ps hs pre ↔
          (∀ i : Fin nP, xs ⟨i.val, by omega⟩ = ps.getD i.val empty) ∧
          (∀ i : Fin pre.length, xs ⟨nP + k + i.val, by omega⟩ = pre.getD i.val empty) ∧
          hs = List.ofFn fun t : Fin k => xs ⟨nP + t.val, by omega⟩) := by
      intro xs hs hlen
      constructor
      · intro h
        refine ⟨fun i => ?_, fun i => ?_, ?_⟩
        · have := congrFun h i.val
          simpa [patch, blockFrame, i.isLt, show i.val < D by omega] using this
        · have := congrFun h (nP + k + i.val)
          simpa [patch, blockFrame, show ¬ nP + k + i.val < nP by omega,
            show ¬ nP + k + i.val < nP + k by omega, show nP + k + i.val < D by omega] using this
        · refine List.ext_getElem (by simp [hlen]) fun t ht1 ht2 => ?_
          have := congrFun h (nP + t)
          simp only [patch, show nP + t < D by omega, ↓reduceDIte, blockFrame,
            show ¬ nP + t < nP by omega, show nP + t < nP + k by omega,
            Nat.add_sub_cancel_left, ite_false, ite_true, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem ht1, Option.getD_some] at this
          simpa using this.symm
      · rintro ⟨h1, h2, rfl⟩
        funext l
        by_cases hl1 : l < nP
        · simp [patch, blockFrame, hl1, show l < D by omega, h1 ⟨l, hl1⟩]
        · by_cases hl2 : l < nP + k
          · simp only [patch, show l < D by omega, ↓reduceDIte, blockFrame, hl1, hl2,
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega : l - nP < (List.ofFn fun t : Fin k => xs ⟨nP + t.val, by omega⟩).length),
              Option.getD_some, List.getElem_ofFn]
            exact congrArg xs (Fin.ext (by dsimp; omega))
          · by_cases hl3 : l < D
            · simp only [patch, hl3, ↓reduceDIte, blockFrame, hl1, hl2]
              have h := h2 ⟨l - (nP + k), by omega⟩
              simpa [show nP + k + (l - (nP + k)) = l by omega] using h
            · rw [show patch D xs tail l = tail l by simp [patch, hl3]]
              rw [htail l (Nat.le_of_not_lt hl3), blockFrame_ge_empty (Nat.le_of_not_lt hl3)]
    constructor
    · rintro ⟨h1, h2, hR⟩
      exact ⟨_, _, hR, (heq_of p.1 _ (by simp)).mpr ⟨fun i => (h1 i).1, fun i => (h2 i).1, rfl⟩,
        (heq_of p.2 _ (by simp)).mpr ⟨fun i => (h1 i).2, fun i => (h2 i).2, rfl⟩⟩
    · rintro ⟨hs, hs', hR, h1, h2⟩
      obtain ⟨hl1, hl2⟩ := hRlen hs hs' hR
      obtain ⟨a1, b1, c1⟩ := (heq_of p.1 hs hl1).mp h1
      obtain ⟨a2, b2, c2⟩ := (heq_of p.2 hs' hl2).mp h2
      subst c1 c2
      exact ⟨fun i => ⟨a1 i, a2 i⟩, fun i => ⟨b1 i, b2 i⟩, hR⟩
  · refine (by fo_def : DefRelCtx fun _ : (Fin D → V) × (Fin D → V) => False).congr fun p =>
      ⟨False.elim, fun ⟨hs, hs', _, h1, _⟩ => htail fun j hj => ?_⟩
    have := congrFun h1 j
    dsimp only [D] at hj
    simp only [patch, show ¬ j < nP + k + pre.length by omega, ↓reduceDIte,
      blockFrame_ge_empty hj] at this
    exact this

/-! ## The bridge onto hole lists -/

/-- **Accessibility over frames is accessibility over hole lists** (see the module docstring):
every admissible level is a hole level `nP + t`, and `Q'` admits member `t` there. -/
theorem teleAccS_of_teleAccF {w nP k : Nat} {ps : List V} {Af : Nat → (Nat → V) → V}
    {Q : Nat → Nat → Prop} {Q' : Nat → Nat → Prop} {Dom : Nat → (Nat → V) → V}
    (hQ : ∀ i n, Q i n → nP ≤ i ∧ i < nP + k ∧ Q' (i - nP) n) :
    ∀ (l n : Nat) (pre : List V) (R : HoleRel V), pre.length = l →
      TeleAccF w Af Q Dom (nP + k) l n (liftRel nP k ps pre R) →
      TeleAcc w (fun l pre hs => Af l (blockFrame nP k ps hs pre)) Q'
        (fun l pre hs => Dom l (blockFrame nP k ps hs pre)) l n pre R
  | _, 0, _, _, _, _ => trivial
  | l, n + 1, pre, R, hl, ⟨hacc, hsz, hdom, hrest⟩ => by
    refine ⟨fun hs hs₀ hR x hxw hx => ?_, fun hs hs₀ hR => hsz _ _ ⟨hs, hs₀, hR, rfl, rfl⟩,
      fun hs hs₀ hR => hdom _ _ ⟨hs, hs₀, hR, rfl, rfl⟩, fun a => ?_⟩
    · obtain ⟨B, g, hB, ⟨S, hg⟩, hitems, ht⟩ :=
        hacc _ _ ⟨hs, hs₀, hR, rfl, rfl⟩ x hxw hx
      let g' := graph (fun b => shiftOccTag nP (app g b)) B
      refine ⟨B, g', hB, fun b hb => ?_,
        ⟨image (shiftOccTag nP) S (by fo_def), graph_mem_piSet fun b hb =>
          mem_image.mpr ⟨app g b, app_mem_of_mem_piSet hg hb, rfl⟩⟩,
        fun hs' hR' hh => ht _ ⟨hs, hs', hR', rfl, rfl⟩ fun b hb => ?_⟩
      · obtain ⟨i, vs, y, heq, hq, hy, hnp⟩ := hitems b hb
        obtain ⟨h1, h2, hq'⟩ := hQ _ _ hq
        dsimp only [g']
        rw [app_graph hb, heq, shiftOccTag_occEncItem h1]
        rw [blockFrame_hole h1 h2] at hy hnp
        exact ⟨i - nP, vs, y, rfl, hq', hy, hnp⟩
      · obtain ⟨i, vs, y, heq, hq, -, -⟩ := hitems b hb
        obtain ⟨h1, h2, -⟩ := hQ _ _ hq
        have hheld := hh b hb
        dsimp only [g'] at hheld
        rw [app_graph hb, heq, shiftOccTag_occEncItem h1] at hheld
        obtain ⟨i', vs', y', heq', hy'⟩ := hheld
        obtain ⟨rfl, rfl, rfl⟩ := occEncItem_inj heq'
        refine ⟨i, vs, y, heq, ?_⟩
        rwa [blockFrame_hole h1 h2]
    · refine teleAccS_of_teleAccF hQ (l + 1) n (pre ++ [a]) _ (by simp [hl])
        (TeleAccF.anti (l + 1) n hrest ?_)
      rintro _ _ ⟨hs, hs', ⟨hR, ha, ha'⟩, rfl, rfl⟩
      refine ⟨a, blockFrame nP k ps hs pre, blockFrame nP k ps hs' pre, ?_, ?_,
        ⟨hs, hs', hR, rfl, rfl⟩, ha, ha'⟩
      · rw [← blockFrame_snoc, hl]
      · rw [← blockFrame_snoc, hl]

/-! ## Readings of the parameters and the ordinary fields -/

/-- **The levels a uniform bound may read** under field `l`: a parameter, or an ordinary earlier
field. -/
def TMent (nP k : Nat) (ord : Nat → Bool) (l i : Nat) : Prop :=
  i < nP ∨ (nP + k ≤ i ∧ i < nP + k + l ∧ ord (i - (nP + k)) = true)

/-- **A reading of the parameters and the ordinary earlier fields reads alike** at two hole lists
and two field lists agreeing at the ordinary slots (`fitAcc_holes`'s `hAf`/`hF`). -/
theorem invOnF_tagr {nP k : Nat} {ord : Nat → Bool} {l : Nat} {a : (Nat → V) → V}
    (h : InvOnF (TMent nP k ord l) a) (ps : List V) :
    ∀ pre pre' hs hs', pre.length = l → TAgr ord pre pre' →
      a (blockFrame nP k ps hs pre) = a (blockFrame nP k ps hs' pre') := by
  intro pre pre' hs hs' hl hag
  refine h _ _ fun i hi => ?_
  unfold blockFrame
  rcases hi with hi | ⟨h1, h2, h3⟩
  · simp only [hi, ↓reduceIte]
  · have e1 : ¬ i < nP := by omega
    have e2 : ¬ i < nP + k := by omega
    simp only [e1, e2, ↓reduceIte]
    exact hag.2 _ (by omega) h3

/-- **The frames two fitting field lists reach are related under the fields**: the lifted
relation, under `n` fields of the flat telescope read at the frames. -/
theorem underTeleF_fit {nP k : Nat} {ps : List V} {Dom : Nat → (Nat → V) → V}
    {R : FrameRel V} :
    ∀ (l n : Nat) (pre fs : List V) (hs hs' : List V), pre.length = l →
      R (blockFrame nP k ps hs pre) (blockFrame nP k ps hs' pre) →
      FitsS (teleOfDom (fun l pre hs => Dom l (blockFrame nP k ps hs pre)) hs l n pre) fs →
      FitsS (teleOfDom (fun l pre hs => Dom l (blockFrame nP k ps hs pre)) hs' l n pre) fs →
      underTeleF Dom (nP + k) l n R (blockFrame nP k ps hs (pre ++ fs))
        (blockFrame nP k ps hs' (pre ++ fs))
  | _, 0, pre, [], _, _, _, hR, _, _ => by simpa [underTeleF] using hR
  | _, 0, _, _ :: _, _, _, _, _, h, _ => h.elim
  | _, _ + 1, _, [], _, _, _, _, h, _ => h.elim
  | l, n + 1, pre, a :: fs, hs, hs', hl, hR, ⟨ha, hf⟩, ⟨ha', hf'⟩ => by
    have hR' : R.underBoth (nP + k + l) (Dom l) (blockFrame nP k ps hs (pre ++ [a]))
        (blockFrame nP k ps hs' (pre ++ [a])) := by
      refine ⟨a, _, _, ?_, ?_, hR, ha, ha'⟩ <;> rw [← blockFrame_snoc, hl]
    have := underTeleF_fit (R := R.underBoth (nP + k + l) (Dom l)) (l + 1) n (pre ++ [a]) fs
      hs hs' (by simp [hl]) hR' hf hf'
    simpa [underTeleF] using this

end ConLeche.Sem
