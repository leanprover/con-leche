module

public import ConLeche.Model.Env.Laws

public section

/-!
# The old string-literal rule's two laws: moving them, and the rule's law (task #662)

`StrOfListLaw` and `CharOfNatLaw` (`Model/Env/Laws.lean`) read the model only at their name and
its `ofListFootprint`, which each stores: a model agreeing on the stored names keeps them
(`StrOfListBody.agree`, `CharOfNatBody.agree`).  Together they give the rule `Red.strOfList`'s
law (`ofListLaw_of`): `Char.ofNat` turns a string's characters into characters of the right code
points, and `String.ofList` of those is the literal.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (Env Name)

universe w

variable {V : Type w} [SetTheory V] {env : Env} {M M' : Name → List Nat → V}

/-- What a name certified for the old string-literal rule reads is in its `pinFootprint`. -/
theorem ofListFoot_pin {c : Name} (hc : ConLeche.ofListGateNames.contains c = true) {d : Name}
    (hd : d ∈ ConLeche.ofListFootprint c) : d ∈ ConLeche.pinFootprint c := by
  unfold ConLeche.pinFootprint
  exact List.mem_append_right _ (by simp only [hc, ↓reduceIte]; exact hd)

/-! ## Moving the bodies along an agreement -/

theorem charListV_congr (hC : M ConLeche.charName = M' ConLeche.charName)
    (hLN : M ConLeche.listNilName = M' ConLeche.listNilName)
    (hLC : M ConLeche.listConsName = M' ConLeche.listConsName) (xs : List V) :
    charListV M xs = charListV M' xs := by
  simp only [charListV, hC, hLN, hLC]

theorem charListVOk_congr (hC : M ConLeche.charName = M' ConLeche.charName)
    (hLN : M ConLeche.listNilName = M' ConLeche.listNilName)
    (hLC : M ConLeche.listConsName = M' ConLeche.listConsName) :
    ∀ xs : List V, CharListVOk M xs ↔ CharListVOk M' xs
  | [] => by simp only [CharListVOk, hC, hLN]
  | x :: xs => by
    simp only [CharListVOk, hC, hLC, charListV_congr hC hLN hLC xs,
      charListVOk_congr hC hLN hLC xs]

theorem charsFit_congr (hC : M ConLeche.charName = M' ConLeche.charName)
    (hn : ∀ k, natLitVal M k = natLitVal M' k) :
    ∀ (xs : List V) (cs : List Char), CharsFit M xs cs → CharsFit M' xs cs
  | [], [], _ => trivial
  | x :: xs, c :: cs, ⟨⟨h1, h2⟩, h3⟩ =>
    ⟨⟨by rw [← hC]; exact h1, by rw [h2, hn]⟩, charsFit_congr hC hn xs cs h3⟩
  | [], _ :: _, h | _ :: _, [], h => nomatch h

/-- **`String.ofList`'s meaning moves** to a model agreeing on the stored names, where its
footprint is stored. -/
theorem StrOfListBody.agree
    (hfp : ∀ d ∈ ConLeche.ofListFootprint ConLeche.stringOfListName,
      (env.find? d).isSome = true)
    (hM : AgreeOn env M M') {f : V} (h : StrOfListBody M f) : StrOfListBody M' f := by
  have g : ∀ d, d ∈ ConLeche.ofListFootprint ConLeche.stringOfListName → M d = M' d :=
    fun d hd => hM d (hfp d hd)
  have hb : ConLeche.byteLitStored env = true := ConLeche.byteLitStored_iff.mpr
    ⟨hfp _ (by decide), hfp _ (by decide), hfp _ (by decide), hfp _ (by decide),
      hfp _ (by decide), hfp _ (by decide), hfp _ (by decide), hfp _ (by decide),
      hfp _ (by decide), hfp _ (by decide), hfp _ (by decide), hfp _ (by decide)⟩
  have hC := g ConLeche.charName (by decide)
  have hLN := g ConLeche.listNilName (by decide)
  have hLC := g ConLeche.listConsName (by decide)
  have hn := natLitOk_congr hM (hfp _ (by decide)) (hfp _ (by decide))
  intro s xs hxs
  obtain ⟨h1, h2, h3⟩ := h s xs (charsFit_congr hC.symm (fun k => ((hn k).2).symm) _ _ hxs)
  rw [← charListV_congr hC hLN hLC, ← (charListVOk_congr hC hLN hLC xs)]
  refine ⟨h1, h2, ?_⟩
  rw [h3, strLitVal_eq, strLitVal_eq,
    g ConLeche.stringOfByteArrayName (by decide), (byteLitOk_congr hM hb _).2]

/-- **`Char.ofNat`'s meaning moves** to a model agreeing on the stored names, where its footprint
is stored. -/
theorem CharOfNatBody.agree
    (hfp : ∀ d ∈ ConLeche.ofListFootprint ConLeche.charOfNatName, (env.find? d).isSome = true)
    (hM : AgreeOn env M M') {g : V} (h : CharOfNatBody M g) : CharOfNatBody M' g := by
  have hC := hM _ (hfp ConLeche.charName (by decide))
  have hn := natLitOk_congr hM (hfp _ (by decide)) (hfp _ (by decide))
  intro n hv
  obtain ⟨h1, h2, h3, h4⟩ := h n hv
  rw [← (hn n).2, ← hC]
  exact ⟨(hn n).1.mp h1, h2, h3, h4⟩

/-! ## The rule's law -/

/-- **The old string-literal rule's law** (task #662): where `ofListOn` holds, both names are
stored as level-free definitions, so both laws hold; every character of a Lean string is a
valid code point, so `Char.ofNat` gives characters of the string's code points
(`CharOfNatLaw`), and `String.ofList` of them is the literal (`StrOfListLaw`). -/
theorem ofListLaw_of (h₁ : StrOfListLaw env M) (h₂ : CharOfNatLaw env M)
    (hon : ConLeche.ofListOn env = true) (s : String) :
    StrOfListOk M s ∧
      SetTheory.app (M ConLeche.stringOfListName []) (charListVal M s.toList) =
        ConLeche.strLitVal M s := by
  simp only [ConLeche.ofListOn, Bool.and_eq_true] at hon
  obtain ⟨⟨⟨-, hO⟩, hN⟩, -⟩ := hon
  obtain ⟨-, hS⟩ := h₁ hO
  obtain ⟨-, hG⟩ := h₂ hN
  have hv : ∀ c : Char, c.toNat < 0xd800 ∨ 0xdfff < c.toNat ∧ c.toNat < 0x110000 :=
    fun c => c.valid
  let G : Char → V := fun c => SetTheory.app (M ConLeche.charOfNatName []) (natLitVal M c.toNat)
  have hlist : ∀ cs : List Char, charListV M (cs.map G) = charListVal M cs := by
    intro cs
    induction cs with
    | nil => rfl
    | cons c cs ih => simp only [List.map_cons, charListV, List.foldr_cons] at ih ⊢; rw [ih]; rfl
  have hfit : ∀ cs : List Char, CharsFit M (cs.map G) cs := by
    intro cs
    induction cs with
    | nil => trivial
    | cons c cs ih =>
      obtain ⟨-, -, h3, h4⟩ := hG c.toNat (hv c)
      exact ⟨⟨h3, h4⟩, ih⟩
  have hok : ∀ cs : List Char, CharListVOk M (cs.map G) → CharListOk M cs := by
    intro cs
    induction cs with
    | nil => exact id
    | cons c cs ih =>
      intro hc
      obtain ⟨a1, a2, a3, a4⟩ := hc
      obtain ⟨g1, g2, -, -⟩ := hG c.toNat (hv c)
      rw [hlist] at a4
      exact ⟨⟨a1, ⟨g1, g2⟩, a2⟩, ih a3, a4⟩
  obtain ⟨k1, k2, k3⟩ := hS s _ (hfit s.toList)
  rw [hlist] at k2 k3
  exact ⟨⟨hok _ k1, k2⟩, k3⟩

end ConLeche.Model
