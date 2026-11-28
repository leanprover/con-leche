module

public import ConLeche.Semantics.Inductives.HoleAccS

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
  by the fields; `setF` at the next level appends a field, `blockFrame_snoc`);
* `liftRel`: a relation on hole lists (`SetModel/TeleAccS.lean`'s `HoleRel`) seen on the frames
  of fixed parameters and earlier fields;
* **the bridge** `teleAccS_of_teleAccF`: accessibility over frames along the lifted relation is
  `TeleAccS` over hole lists, items at a hole level `nP + t` becoming items of member `t`;
* the side conditions of `LfpDatumS.fitAcc_holes` from the readings: a bound or an ordinary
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
    (Dom : Nat → (Nat → V) → V) (base : Nat) : Nat → Nat → FrameRelS V → Prop
  | _, 0, _ => True
  | l, n + 1, R => AccOnF w Q R (Af l) (Dom l) ∧ SizeOnF w R (Af l) ∧
      (∀ σ σ₀, R σ σ₀ → SmallAtS w (Dom l σ)) ∧
      TeleAccF w Af Q Dom base (l + 1) n (R.underBoth (base + l) (Dom l))

/-- `TeleAccF` is antitone in the relation. -/
theorem TeleAccF.anti {w : Nat} {Af : Nat → (Nat → V) → V} {Q : Nat → Nat → Prop}
    {Dom : Nat → (Nat → V) → V} {base : Nat} :
    ∀ (l n : Nat) {R R' : FrameRelS V}, TeleAccF w Af Q Dom base l n R → R'.Sub R →
      TeleAccF w Af Q Dom base l n R'
  | _, 0, _, _, _, _ => trivial
  | l, n + 1, _, _, ⟨h1, h2, h3, h4⟩, hs =>
    ⟨h1.anti hs, h2.anti hs, fun σ σ₀ hR => h3 σ σ₀ (hs σ σ₀ hR),
      TeleAccF.anti (l + 1) n h4 (hs.underBoth _ _)⟩

/-- `TeleAccF` reads the bounds from field `l` on only. -/
theorem TeleAccF.congrAf {w : Nat} {Af Af' : Nat → (Nat → V) → V} {Q : Nat → Nat → Prop}
    {Dom : Nat → (Nat → V) → V} {base : Nat} :
    ∀ (l n : Nat) {R : FrameRelS V}, (∀ l', l ≤ l' → Af l' = Af' l') →
      TeleAccF w Af Q Dom base l n R → TeleAccF w Af' Q Dom base l n R
  | _, 0, _, _, _ => trivial
  | l, n + 1, _, h, ⟨h1, h2, h3, h4⟩ => by
    rw [h l (Nat.le_refl _)] at h1 h2
    exact ⟨h1, h2, h3, TeleAccF.congrAf (l + 1) n (fun l' hl' => h l' (by omega)) h4⟩

/-- The relation under `n` fields from field `l`. -/
def underTeleF (Dom : Nat → (Nat → V) → V) (base : Nat) : Nat → Nat → FrameRelS V → FrameRelS V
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

/-- **A relation on hole lists, on the frames** of the parameters `ps` and the earlier fields
`pre`. -/
def liftRel (nP k : Nat) (ps pre : List V) (R : HoleRel V) : FrameRelS V :=
  fun σ σ' => ∃ hs hs', R hs hs' ∧ σ = blockFrame nP k ps hs pre ∧ σ' = blockFrame nP k ps hs' pre

/-! ## The bridge onto hole lists -/

/-- **Accessibility over frames is accessibility over hole lists** (see the module docstring):
every admissible level is a hole level `nP + t`, and `Q'` admits member `t` there. -/
theorem teleAccS_of_teleAccF {w nP k : Nat} {ps : List V} {Af : Nat → (Nat → V) → V}
    {Q : Nat → Nat → Prop} {Q' : Nat → Nat → Prop} {Dom : Nat → (Nat → V) → V}
    (hQ : ∀ i n, Q i n → nP ≤ i ∧ i < nP + k ∧ Q' (i - nP) n) :
    ∀ (l n : Nat) (pre : List V) (R : HoleRel V), pre.length = l →
      TeleAccF w Af Q Dom (nP + k) l n (liftRel nP k ps pre R) →
      TeleAccS w (fun l pre hs => Af l (blockFrame nP k ps hs pre)) Q'
        (fun l pre hs => Dom l (blockFrame nP k ps hs pre)) l n pre R
  | _, 0, _, _, _, _ => trivial
  | l, n + 1, pre, R, hl, ⟨hacc, hsz, hdom, hrest⟩ => by
    have hholds : ∀ (hs : List V) (o : OccS V), Q o.1 o.2.1.length →
        (HoldsF (blockFrame nP k ps hs pre) o ↔ HoldsS hs (o.1 - nP, o.2)) := by
      intro hs o hq
      obtain ⟨h1, h2, -⟩ := hQ _ _ hq
      unfold HoldsF HoldsS
      rw [blockFrame_hole h1 h2]
    refine ⟨fun hs hs₀ hR x hxw hx => ?_, fun hs hs₀ hR => hsz _ _ ⟨hs, hs₀, hR, rfl, rfl⟩,
      fun hs hs₀ hR => hdom _ _ ⟨hs, hs₀, hR, rfl, rfl⟩, fun a => ?_⟩
    · obtain ⟨B, g, hB, hg, ht⟩ := hacc _ _ ⟨hs, hs₀, hR, rfl, rfl⟩ x hxw hx
      refine ⟨B, fun b => ((g b).1 - nP, (g b).2), hB, fun b hb => ⟨?_, ?_⟩,
        fun hs' hR' hh => ht _ ⟨hs, hs', hR', rfl, rfl⟩ fun b hb => ?_⟩
      · exact (hQ _ _ (hg b hb).1).2.2
      · exact (hholds hs (g b) (hg b hb).1).mp (hg b hb).2
      · exact (hholds hs' (g b) (hg b hb).1).mpr (hh b hb)
    · refine teleAccS_of_teleAccF hQ (l + 1) n (pre ++ [a]) _ (by simp [hl]) (TeleAccF.anti (l + 1) n hrest ?_)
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
    ∀ pre pre' hs hs', pre.length = l → TAgrS ord pre pre' →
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
    {R : FrameRelS V} :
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
