module

public import ConLeche.Unique.Pres

public section

/-!
# A signature from woven telescopes, and faithful presentations (task #643)

Step 5's set-level half, with no syntax.  A constructor's field telescope **weaves** ordinary
fields and recursive fields (`weave`, along a kind list `ks`, `true` = recursive): an ordinary
field's domain `od so` reads the ordinary fields before it (`so`) only, a recursive field's
domain `rd r so` is a function space over a position telescope into a carrier, read at the
ordinary fields before it.  That the field telescope of a constructor read in a model *is* such a
weave, with `od` and the position data the same in every model of the block, is the
ordinary-field independence (the typing lemma); this module takes it as the hypothesis `hFT`.

A **telescope signature** `TSig` holds the shared data (index telescopes, kinds, ordinary
domains, position telescopes, callee classes and indices, result indices); `TSig.sig` is its
`Sig`.  `TSig.faithful`: a presentation whose field telescopes are the weaves at the algebra's
carriers, and whose constructor values, result indices and `ih` data read the encoding
`TSig.enc`, is faithful.
-/

namespace ConLeche.Unique

open ConLeche.SetTheory ConLeche.SetModel
open ConLeche.SetTheory.Tower (TeleS FitsS)

universe u

variable {V : Type u} [SetTheory V]

/-! ## Woven telescopes -/

/-- The number of ordinary fields before the `r`-th recursive field. -/
@[expose] def ordBefore : List Bool → Nat → Nat
  | [], _ => 0
  | false :: ks, r => ordBefore ks r + 1
  | true :: _, 0 => 0
  | true :: ks, r + 1 => ordBefore ks r

/-- The field tuple of ordinary fields `s` and recursive fields `rs`. -/
@[expose] noncomputable def wenc : List Bool → List V → List V → List V
  | [], _, _ => []
  | false :: ks, s, rs => s.headD empty :: wenc ks s.tail rs
  | true :: ks, s, rs => rs.headD empty :: wenc ks s rs.tail

/-- The ordinary fields of a field tuple. -/
@[expose] noncomputable def ordOf : List Bool → List V → List V
  | [], _ => []
  | false :: ks, fs => fs.headD empty :: ordOf ks fs.tail
  | true :: ks, fs => ordOf ks fs.tail

/-- The recursive fields of a field tuple. -/
@[expose] noncomputable def recOf : List Bool → List V → List V
  | [], _ => []
  | false :: ks, fs => recOf ks fs.tail
  | true :: ks, fs => fs.headD empty :: recOf ks fs.tail

/-- **The woven telescope**: ordinary domains `od` at the ordinary prefix, recursive domains
`rd r` at the ordinary prefix. -/
@[expose] def weave (od : List V → V) (rd : Nat → List V → V) :
    (ks : List Bool) → List V → Nat → TeleS V ks.length
  | [], _, _ => .nil
  | false :: ks, so, r => .cons (od so) fun a => weave od rd ks (so ++ [a]) r
  | true :: ks, so, r => .cons (rd r so) fun _ => weave od rd ks so (r + 1)

/-- The ordinary fields fit their domains. -/
@[expose] def OFits (od : List V → V) : List Bool → List V → List V → Prop
  | [], _, s => s = []
  | false :: ks, so, s => ∃ a s', s = a :: s' ∧ a ∈ˢ od so ∧ OFits od ks (so ++ [a]) s'
  | true :: ks, so, s => OFits od ks so s

/-- The recursive fields fit their domains, read at the ordinary prefix. -/
@[expose] def RFits (rd : Nat → List V → V) : List Bool → List V → Nat → List V → List V → Prop
  | [], _, _, _, rs => rs = []
  | false :: ks, so, r, s, rs => RFits rd ks (so ++ [s.headD empty]) r s.tail rs
  | true :: ks, so, r, s, rs =>
    ∃ x rs', rs = x :: rs' ∧ x ∈ˢ rd r so ∧ RFits rd ks so (r + 1) s rs'

variable {od : List V → V} {rd : Nat → List V → V}

theorem fitsS_weave : ∀ (ks : List Bool) (so : List V) (r : Nat) (fs : List V),
    FitsS (weave od rd ks so r) fs ↔
      ∃ s rs, OFits od ks so s ∧ RFits rd ks so r s rs ∧ fs = wenc ks s rs
  | [], so, r, fs => by
    cases fs <;> simp [weave, FitsS, OFits, RFits, wenc]
  | false :: ks, so, r, [] => by
    simp [weave, FitsS, wenc]
  | false :: ks, so, r, a :: fs => by
    simp only [weave, FitsS, fitsS_weave ks]
    constructor
    · rintro ⟨ha, s, rs, ho, hr, rfl⟩
      exact ⟨a :: s, rs, ⟨a, s, rfl, ha, ho⟩, hr, rfl⟩
    · rintro ⟨_, rs, ⟨a', s, rfl, ha, ho⟩, hr, he⟩
      simp only [wenc, List.headD_cons, List.tail_cons, List.cons.injEq] at he hr
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨ha, s, rs, ho, hr, rfl⟩
  | true :: ks, so, r, [] => by
    simp [weave, FitsS, wenc]
  | true :: ks, so, r, x :: fs => by
    simp only [weave, FitsS, fitsS_weave ks]
    constructor
    · rintro ⟨hx, s, rs, ho, hr, rfl⟩
      exact ⟨s, x :: rs, ho, ⟨x, rs, rfl, hx, hr⟩, rfl⟩
    · rintro ⟨s, _, ho, ⟨x', rs, rfl, hx, hr⟩, he⟩
      simp only [wenc, List.headD_cons, List.tail_cons, List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨hx, s, rs, ho, hr, rfl⟩

/-- **A fill fits the woven telescope**: the ordinary fields fit, and every recursive field holds
the point, a member of its domain at the ordinary prefix before it. -/
theorem fitsS_weave_fill : ∀ (ks : List Bool) (so s rs : List V) (r : Nat),
    OFits od ks so s → ks.count true ≤ rs.length → (∀ x ∈ rs, x = pt) →
    (∀ r', r ≤ r' → r' < r + ks.count true →
      (pt : V) ∈ˢ rd r' (so ++ s.take (ordBefore ks (r' - r)))) →
    FitsS (weave od rd ks so r) (wenc ks s rs)
  | [], _, _, _, _, _, _, _, _ => trivial
  | false :: ks, so, _, rs, r, ⟨a, s', rfl, ha, ho⟩, hl, hp, hr => by
    simp only [weave, wenc, List.headD_cons, List.tail_cons, FitsS_cons]
    refine ⟨ha, fitsS_weave_fill ks (so ++ [a]) s' rs r ho (by simpa using hl) hp
      fun r' h1 h2 => ?_⟩
    have := hr r' h1 (by simpa using h2)
    simpa [ordBefore, List.take_succ_cons] using this
  | true :: ks, so, s, rs, r, ho, hl, hp, hr => by
    obtain ⟨x, rs', rfl⟩ : ∃ x rs', rs = x :: rs' := by
      cases rs with
      | nil => simp at hl
      | cons x rs' => exact ⟨x, rs', rfl⟩
    obtain rfl := hp x (List.mem_cons_self ..)
    simp only [weave, wenc, List.headD_cons, List.tail_cons, FitsS_cons]
    refine ⟨by simpa [ordBefore] using hr r (Nat.le_refl _) (by simp), fitsS_weave_fill ks so s rs'
      (r + 1) ho (by simpa using hl) (fun y hy => hp y (List.mem_cons_of_mem _ hy))
      fun r' h1 h2 => ?_⟩
    have := hr r' (by omega) (by simp at h2 ⊢; omega)
    rwa [show r' - r = r' - (r + 1) + 1 by omega] at this

theorem oFits_length : ∀ {ks : List Bool} {so s : List V}, OFits od ks so s →
    s.length = ks.count false
  | [], _, _, h => by simp [OFits] at h; simp [h]
  | false :: ks, _, _, ⟨a, s', rfl, _, h⟩ => by simp [oFits_length h]
  | true :: ks, _, _, h => by simpa using oFits_length (ks := ks) h

theorem ordOf_wenc : ∀ {ks : List Bool} {s rs : List V}, s.length = ks.count false →
    ordOf ks (wenc ks s rs) = s
  | [], s, _, h => by simp at h; subst h; rfl
  | false :: ks, [], _, h => by simp at h
  | false :: ks, a :: s, rs, h => by
    simp only [wenc, ordOf, List.headD_cons, List.tail_cons]
    rw [ordOf_wenc (by simpa using h)]
  | true :: ks, s, rs, h => by
    simp only [wenc, ordOf, List.tail_cons]
    exact ordOf_wenc (by simpa using h)

theorem recOf_wenc : ∀ {ks : List Bool} {s rs : List V}, rs.length = ks.count true →
    recOf ks (wenc ks s rs) = rs
  | [], _, rs, h => by simp at h; subst h; rfl
  | false :: ks, s, rs, h => by
    simp only [wenc, recOf, List.tail_cons]
    exact recOf_wenc (by simpa using h)
  | true :: ks, _, [], h => by simp at h
  | true :: ks, s, x :: rs, h => by
    simp only [wenc, recOf, List.headD_cons, List.tail_cons]
    rw [recOf_wenc (by simpa using h)]

/-- `RFits`, index by index. -/
theorem rFits_iff : ∀ {ks : List Bool} {so : List V} {r₀ : Nat} {s rs : List V},
    OFits od ks so s → (RFits rd ks so r₀ s rs ↔ rs.length = ks.count true ∧
      ∀ r, r < ks.count true → rs.getD r empty ∈ˢ rd (r₀ + r) (so ++ s.take (ordBefore ks r)))
  | [], _, _, _, rs, _ => by
    simp only [RFits, List.count_nil, Nat.not_lt_zero, false_imp_iff, implies_true, and_true]
    exact ⟨fun h => by simp [h], fun h => List.length_eq_zero_iff.mp h⟩
  | false :: ks, so, r₀, _, rs, ⟨a, s', rfl, _, ho⟩ => by
    simp only [RFits, List.headD_cons, List.tail_cons, rFits_iff ho, ordBefore,
      List.take_succ_cons, List.append_assoc, List.singleton_append]
    simp
  | true :: ks, so, r₀, s, rs, ho => by
    simp only [OFits] at ho
    simp only [RFits, rFits_iff ho]
    cases rs with
    | nil => simp
    | cons x rs =>
      simp only [List.length_cons, List.count_cons_self, Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨x', rs', he, hx, hl, h⟩
        obtain ⟨rfl, rfl⟩ := List.cons.inj he
        refine ⟨hl, fun r hr => ?_⟩
        cases r with
        | zero => simpa [ordBefore] using hx
        | succ r =>
          have := h r (by omega)
          simpa [ordBefore, Nat.add_assoc, Nat.add_comm 1 r] using this
      · rintro ⟨hl, h⟩
        refine ⟨x, rs, rfl, by simpa [ordBefore] using h 0 (by omega), hl, fun r hr => ?_⟩
        have := h (r + 1) (by omega)
        simpa [ordBefore, Nat.add_assoc, Nat.add_comm 1 r] using this

/-! ## Telescope signatures -/

/-- **A telescope signature**: the data of a `Sig` as telescopes and domains (see the module
docstring). -/
structure TSig (V : Type u) where
  K : Nat
  nI : Nat → Nat
  IT : (c : Nat) → TeleS V (nI c)
  nC : Nat → Nat
  /-- the field kinds, `true` = recursive -/
  ks : Nat → Nat → List Bool
  /-- the ordinary domains, at the ordinary prefix -/
  od : Nat → Nat → List V → V
  pn : Nat → Nat → Nat → Nat
  /-- recursive field `r`'s position telescope, at the ordinary prefix -/
  pt : (c j r : Nat) → List V → TeleS V (pn c j r)
  tg : Nat → Nat → Nat → Nat
  /-- recursive field `r`'s callee index, at the ordinary prefix and a position -/
  ix : Nat → Nat → Nat → List V → List V → List V
  res : Nat → Nat → List V → List V

namespace TSig

variable (T : TSig V)

/-- The signature of a telescope signature. -/
@[expose] def sig : Sig V where
  K := T.K
  I c i := FitsS (T.IT c) i
  nC := T.nC
  S c j s := OFits (T.od c j) (T.ks c j) [] s
  res := T.res
  nR c j := (T.ks c j).count true
  P c j s r a := FitsS (T.pt c j r (s.take (ordBefore (T.ks c j) r))) a
  tg := T.tg
  ix c j s r a := T.ix c j r (s.take (ordBefore (T.ks c j) r)) a

/-- Recursive field `r`'s domain at the carriers `X`. -/
@[expose] noncomputable def rdX (X : Nat → List V → V) (c j r : Nat) (so : List V) : V :=
  piTele (T.pt c j r so) fun a => X (T.tg c j r) (T.ix c j r so a)

/-- The recursive fields' values of `rv`. -/
@[expose] noncomputable def recVals (c j : Nat) (s : List V) (rv : Nat → List V → V) : List V :=
  (List.range ((T.ks c j).count true)).map fun r =>
    lamTele (T.pt c j r (s.take (ordBefore (T.ks c j) r))) (rv r)

/-- **The encoding** of a shape and recursive field values as a field tuple. -/
@[expose] noncomputable def enc (c j : Nat) (s : List V) (rv : Nat → List V → V) : List V :=
  wenc (T.ks c j) s (T.recVals c j s rv)

theorem recVals_getD {c j : Nat} {s : List V} {rv : Nat → List V → V} {r : Nat}
    (hr : r < (T.ks c j).count true) :
    (T.recVals c j s rv).getD r empty =
      lamTele (T.pt c j r (s.take (ordBefore (T.ks c j) r))) (rv r) := by
  simp only [recVals, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hr,
    Option.map_some, Option.getD_some]

variable {T}

/-- **A presentation whose field telescopes are the weaves is faithful.** -/
theorem faithful {A : Alg T.sig} (Q : Pres T.sig A) (hW : T.sig.WF)
    (hXty : ∀ c, c < T.K → ∀ i, FitsS (T.IT c) i → IsTy (A.X c i))
    (hIT : ∀ c i, c < T.K → (FitsS (T.IT c) i ↔ FitsS (Q.IT c) i))
    (hFT : ∀ c j fs, c < T.K → j < T.nC c →
      (FitsS (Q.FT c j) fs ↔ FitsS (weave (T.od c j) (T.rdX A.X c j) (T.ks c j) [] 0) fs))
    (hctor : ∀ c j s rv, c < T.K → j < T.nC c → T.sig.S c j s → T.sig.RecOk A.X c j s rv →
      A.ctor c j s rv = appList (Q.cv c j) (T.enc c j s rv))
    (hres : ∀ c j s rv, c < T.K → j < T.nC c → T.sig.S c j s → T.sig.RecOk A.X c j s rv →
      Q.resv c j (T.enc c j s rv) = T.res c j s)
    (hlen : ∀ c j s rv, c < T.K → j < T.nC c → T.sig.S c j s → T.sig.RecOk A.X c j s rv →
      (Q.ihd c j (T.enc c j s rv)).length = (T.ks c j).count true)
    (hat : ∀ c j s rv, c < T.K → j < T.nC c → T.sig.S c j s → T.sig.RecOk A.X c j s rv →
      ∀ r (h : r < (Q.ihd c j (T.enc c j s rv)).length),
        (Q.ihd c j (T.enc c j s rv))[r].t = T.tg c j r ∧
        (∀ a, FitsS (Q.ihd c j (T.enc c j s rv))[r].tele a ↔ T.sig.P c j s r a) ∧
        (∀ a, T.sig.P c j s r a → (Q.ihd c j (T.enc c j s rv))[r].is a = T.sig.ix c j s r a ∧
          (Q.ihd c j (T.enc c j s rv))[r].x a =
            appList ((recOf (T.ks c j) (T.enc c j s rv)).getD r empty) a)) :
    Nonempty Q.Faithful := by
  have hty : ∀ c j s r a, c < T.K → j < T.nC c → T.sig.S c j s → r < T.sig.nR c j →
      T.sig.P c j s r a → IsTy (A.X (T.tg c j r) (T.sig.ix c j s r a)) :=
    fun c j s r a hc hj hs hr ha =>
      hXty _ (hW.tg_lt c j r hc hj hr) _ (hW.ix_mem c j s r a hc hj hs hr ha)
  have hlenV : ∀ c j s rv, (T.recVals c j s rv).length = (T.ks c j).count true := by
    intro c j s rv; simp [recVals]
  have hrecOf : ∀ c j s rv r a, T.sig.S c j s → r < T.sig.nR c j → T.sig.P c j s r a →
      appList ((recOf (T.ks c j) (T.enc c j s rv)).getD r empty) a = rv r a := by
    intro c j s rv r a _ hr ha
    rw [enc, recOf_wenc (hlenV c j s rv), T.recVals_getD hr]
    exact appList_lamTele _ ha
  refine ⟨⟨T.enc, fun c i hc => hIT c i hc, ?_, ?_, ?_, hctor, hres, hlen, ?_⟩⟩
  · -- enc_fits
    intro c j s rv hc hj hs hrv
    refine (hFT c j _ hc hj).2 ((fitsS_weave _ _ _ _).2 ⟨s, _, hs, ?_, rfl⟩)
    refine (rFits_iff hs).2 ⟨hlenV c j s rv, fun r hr => ?_⟩
    rw [T.recVals_getD hr, Nat.zero_add, List.nil_append]
    exact lamTele_mem _ (fun a ha => hrv r hr a ha) (fun a ha => hty c j s r a hc hj hs hr ha)
  · -- dec
    intro c j fs hc hj hfs
    obtain ⟨s, rs, hs, hr, rfl⟩ := (fitsS_weave _ _ _ _).1 ((hFT c j fs hc hj).1 hfs)
    obtain ⟨hl, hmem⟩ := (rFits_iff hs).1 hr
    have hmem' : ∀ r, r < (T.ks c j).count true → (rs.getD r empty) ∈ˢ
        rdX T A.X c j r (s.take (ordBefore (T.ks c j) r)) := by
      intro r hr; simpa using hmem r hr
    refine ⟨s, fun r a => appList (rs.getD r empty) a, hs, fun r hr a ha => ?_, ?_⟩
    · exact appList_mem _ (hmem' r hr) ha
    · show wenc (T.ks c j) s rs = wenc (T.ks c j) s _
      congr 1
      apply List.ext_getElem (by rw [hlenV, hl])
      intro r h1 h2
      have hr : r < (T.ks c j).count true := hl ▸ h1
      have := T.recVals_getD (s := s) (rv := fun r a => appList (rs.getD r empty) a) hr
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some] at this
      rw [this, lamTele_eta _ (hmem' r hr) (fun a ha => hty c j s r a hc hj hs hr ha),
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]
  · -- enc_inj
    intro c j s rv s' rv' hc hj hs hrv hs' hrv' he
    have hss : s = s' := by
      have := congrArg (ordOf (T.ks c j)) he
      rwa [enc, enc, ordOf_wenc (oFits_length hs), ordOf_wenc (oFits_length hs')] at this
    subst hss
    refine ⟨rfl, fun r hr a ha => ?_⟩
    rw [← hrecOf c j s rv r a hs hr ha, ← hrecOf c j s rv' r a hs hr ha, he]
  · -- ihd_at
    intro c j s rv hc hj hs hrv r h
    obtain ⟨h1, h2, h3⟩ := hat c j s rv hc hj hs hrv r h
    refine ⟨h1, h2, fun a ha => ⟨(h3 a ha).1, ?_⟩⟩
    rw [(h3 a ha).2]
    exact hrecOf c j s rv r a hs (by have := hlen c j s rv hc hj hs hrv; simp only [TSig.sig]; omega) ha

end TSig

end ConLeche.Unique
