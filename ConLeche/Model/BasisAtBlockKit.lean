module

public import ConLeche.Verify.PinRenKit
public import ConLeche.Semantics.Decl

public section

/-!
# A pinned block at the record's names: the model-free kit

The two environments a pinned block's two installs reach — at the pins' own level-parameter
names and at the record's (`RenRel`, `renRel_chain`) — and what a record's agreement with its
pins says (`pinPairs_of_ok`, `pinAgrees_cv`, `pinRulesLF`).  Model-free; moved out of
`Model/BasisAtBlock.lean` so that its value form (`Model/BasisAtBlock.lean`) shares it (task
NOTERM, L4).
-/

namespace ConLeche.Model

open ConLeche.Verify ConLeche.Semantics
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal RecRule reservedBasisNames pinnedInfo)

/-! ## The two environments -/

/-- A list of pins and its copies; under `κ`, what is no recursor is unchanged. -/
inductive PinPairs (κ : Prop) : List ConstantInfo → List ConstantInfo → Prop where
  | nil : PinPairs κ [] []
  | cons {p p' : ConstantInfo} {ps ps' : List ConstantInfo} :
      reservedBasisNames.contains p.name = true → PinCopy p (pinnedInfo p.name) →
      PinCopy p' (pinnedInfo p.name) →
      (κ → (∀ cv mI rP isK rules, p ≠ .recInfo cv mI rP isK rules) → p' = p) →
      PinPairs κ ps ps' → PinPairs κ (p :: ps) (p' :: ps')

/-- **The environments a block's two installs reach**, from the prefix `E`. -/
structure RenRel (κ : Prop) (L₀ : List ConstantInfo) (E env env' : Env) : Prop where
  ren : RenEnv env env'
  mem : ∀ c' ∈ env'.consts, ∃ c ∈ env.consts,
    (c' = c ∧ env'.find? c.name = env.find? c.name) ∨
    (env.find? c.name = some c ∧ env'.find? c.name = some c' ∧
      reservedBasisNames.contains c.name = true ∧
      ∃ b, PinCopy c (pinnedInfoAt b c.name) ∧ PinCopy c' (pinnedInfoAt b c.name))
  stE : ∀ n, (E.find? n).isSome = true → env.find? n = E.find? n ∧ env'.find? n = E.find? n
  keep : κ → ∀ n ci ci', env.find? n = some ci → env'.find? n = some ci' →
    (∀ cv mI rP isK rules, ci ≠ .recInfo cv mI rP isK rules) → ci' = ci
  blk : ∀ n ci, env.find? n = some ci → (E.find? n).isSome = false → ci ∈ L₀

theorem constsRen_refl : ∀ cs : List ConstantInfo, ConstsRen cs cs
  | [] => .nil
  | _ :: cs => .cons (.inl rfl) (constsRen_refl cs)

theorem RenRel.refl (κ : Prop) (L₀ : List ConstantInfo) (E : Env) : RenRel κ L₀ E E E where
  ren := ⟨constsRen_refl _, rfl⟩
  mem := fun c' hc' => ⟨c', hc', .inl ⟨rfl, rfl⟩⟩
  stE := fun _ _ => ⟨rfl, rfl⟩
  keep := fun _ n ci ci' h h' _ => by
    rw [h] at h'; exact (Option.some.inj h').symm
  blk := fun n ci hf hn => by
    rw [hf] at hn; exact nomatch hn

theorem name_ne_of_mem_of_none {env : Env} {c₀ : ConstantInfo} {n : Name} (hm : c₀ ∈ env.consts)
    (hn : env.find? n = none) : c₀.name ≠ n := by
  intro he
  have := List.find?_eq_none.mp hn c₀ hm
  simp [he] at this

theorem RenRel.cons {κ : Prop} {L₀ : List ConstantInfo} {E env env' : Env} (R : RenRel κ L₀ E env env')
    {p p' : ConstantInfo} {b : Bool} (hres : reservedBasisNames.contains p.name = true)
    (hc : PinCopy p (pinnedInfoAt b p.name)) (hc' : PinCopy p' (pinnedInfoAt b p.name))
    (hk : κ → (∀ cv mI rP isK rules, p ≠ .recInfo cv mI rP isK rules) → p' = p)
    (hL : p ∈ L₀) (hf : env.find? p.name = none) :
    RenRel κ L₀ E ⟨p :: env.consts, env.tables⟩ ⟨p' :: env'.consts, env'.tables⟩ := by
  have hnm : p'.name = p.name := by rw [hc'.name, pinnedInfoAt_name b hres]
  have hf' : env'.find? p.name = none := by
    have := R.ren.isSome p.name
    rw [hf] at this
    exact Option.isNone_iff_eq_none.mp (by simpa using this)
  have hp1 : (⟨p :: env.consts, env.tables⟩ : Env).find? p.name = some p :=
    Env.find?_cons_self _ _
  have hp2 : (⟨p' :: env'.consts, env'.tables⟩ : Env).find? p.name = some p' := by
    rw [← hnm]; exact Env.find?_cons_self _ _
  have hne1 : ∀ {n}, p.name ≠ n →
      (⟨p :: env.consts, env.tables⟩ : Env).find? n = env.find? n := fun hne => by
    rw [Env.find?_cons, ite_eq_right hne]
  have hne2 : ∀ {n}, p.name ≠ n →
      (⟨p' :: env'.consts, env'.tables⟩ : Env).find? n = env'.find? n := fun hne => by
    rw [Env.find?_cons, hnm, ite_eq_right hne]
  refine ⟨⟨.cons (.inr ⟨hres, b, hc, hc'⟩) R.ren.consts, R.ren.tables⟩, fun c' hm => ?_, fun n hn => ?_,
    fun hκ n ci ci' h1 h2 hnr => ?_, fun n ci h1 hn => ?_⟩
  · rcases List.mem_cons.mp hm with rfl | hm'
    · exact ⟨p, List.mem_cons_self, .inr ⟨hp1, hp2, hres, b, hc, hc'⟩⟩
    · obtain ⟨c, hcm, hp⟩ := R.mem c' hm'
      have hne : p.name ≠ c.name := (name_ne_of_mem_of_none hcm hf).symm
      refine ⟨c, List.mem_cons_of_mem _ hcm, ?_⟩
      rw [hne1 hne, hne2 hne]
      exact hp
  · have hne : p.name ≠ n := by
      intro he
      have := (R.stE n hn).1
      rw [← he, hf] at this
      rw [← he, ← this] at hn
      exact nomatch hn
    rw [hne1 hne, hne2 hne]
    exact R.stE n hn
  · by_cases hne : p.name = n
    · subst hne
      rw [hp1] at h1
      rw [hp2] at h2
      obtain rfl := Option.some.inj h1
      obtain rfl := Option.some.inj h2
      exact hk hκ hnr
    · rw [hne1 hne] at h1
      rw [hne2 hne] at h2
      exact R.keep hκ n ci ci' h1 h2 hnr
  · by_cases hne : p.name = n
    · subst hne
      rw [hp1] at h1
      obtain rfl := Option.some.inj h1
      exact hL
    · rw [hne1 hne] at h1
      exact R.blk n ci h1 hn

/-- **The install at the pins, from the install at the copies.** -/
theorem renRel_chain {κ : Prop} {L₀ : List ConstantInfo} {E : Env} :
    ∀ {L L' : List ConstantInfo}, PinPairs κ L L' → (∀ p ∈ L, p ∈ L₀) →
      ∀ {env env' env₂' : Env}, RenRel κ L₀ E env env' → BasisInstallRun env' L' env₂' →
      ∃ env₂, BasisInstallRun env L env₂ ∧ RenRel κ L₀ E env₂ env₂'
  | [], [], .nil, _, env, env', env₂', R, hr => by
    obtain rfl : env₂' = env' := hr
    exact ⟨env, rfl, R⟩
  | p :: ps, p' :: ps', .cons hres hc hc' hk ht, hL, env, env', env₂', R, hr => by
    obtain ⟨hf', hrest⟩ := hr
    have hnm : p'.name = p.name := by rw [hc'.name, pinnedInfo_name hres]
    have hf : (env.find? p.name).isNone = true := by
      rw [hnm] at hf'
      have := R.ren.isSome p.name
      simp only [Option.isNone_iff_eq_none] at hf' ⊢
      rw [hf'] at this
      exact Option.isNone_iff_eq_none.mp (by simpa using this.symm)
    obtain ⟨env₂, h₂, R₂⟩ := renRel_chain ht (fun x hx => hL x (List.mem_cons_of_mem _ hx))
      (R.cons hres hc hc' hk (hL p List.mem_cons_self) (Option.isNone_iff_eq_none.mp hf)) hrest
    exact ⟨env₂, ⟨hf, h₂⟩, R₂⟩

/-- A record's copies of the installed pins, position by position: the comparison is with the pins
(`pins`), the copies are of the installed ones (`ins`), at the same level parameters. -/
theorem pinPairs_of_ok {κ : Prop} :
    ∀ {block pins ins : List ConstantInfo}, ConLeche.listBeqBy ConLeche.pinCopyOk block pins = true →
      pins.map (·.toConstantVal.levelParams) = ins.map (·.toConstantVal.levelParams) →
      (∀ p ∈ ins, reservedBasisNames.contains p.name = true ∧ pinnedInfo p.name = p ∧
        (κ → (∀ cv mI rP isK rules, p ≠ .recInfo cv mI rP isK rules) →
          p.toConstantVal.levelParams = [] ∧ p.atLps [] = p)) →
      PinPairs κ ins (List.zipWith (fun pin c => pin.atLps c.toConstantVal.levelParams) ins block)
  | [], [], [], _, _, _ => .nil
  | c :: cs, q :: qs, p :: ps, h, hl, hp => by
    simp only [ConLeche.listBeqBy, Bool.and_eq_true] at h
    simp only [List.map_cons, List.cons.injEq] at hl
    obtain ⟨hok, hrest⟩ := h
    obtain ⟨hres, hpi, hkp⟩ := hp p List.mem_cons_self
    simp only [ConLeche.pinCopyOk, Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨hnd, hlen⟩, -⟩ := hok
    rw [hl.1] at hlen
    have hlps : (p.atLps c.toConstantVal.levelParams).toConstantVal.levelParams
        = c.toConstantVal.levelParams := by
      rw [atLps_cv]; rfl
    refine .cons hres (by rw [hpi]; exact hpi ▸ PinCopy.self hres) ?_ (fun hκ hnr => ?_)
      (pinPairs_of_ok hrest hl.2 fun x hx => hp x (List.mem_cons_of_mem _ hx))
    · rw [hpi]
      exact ⟨by rw [hlps], by rw [hlps]; exact nodup_of_nameNodup hnd, by rw [hlps]; exact hlen⟩
    · obtain ⟨h0, h1⟩ := hkp hκ hnr
      have hps : c.toConstantVal.levelParams = [] :=
        List.eq_nil_of_length_eq_zero (by rw [hlen, h0]; rfl)
      show p.atLps c.toConstantVal.levelParams = p
      rw [hps]; exact h1
  | [], _ :: _, _, h, _, _ => nomatch h
  | _ :: _, [], _, h, _, _ => nomatch h
  | [], [], _ :: _, _, hl, _ => nomatch hl
  | _ :: _, _ :: _, [], _, hl, _ => nomatch hl

/-! ## What a record's pins say -/

/-- What a pin's rules read of their constructors' parameters: nothing. -/
@[expose] def pinRulesLF : ConstantInfo → Bool
  | .recInfo _ _ _ _ rules => rules.all fun r =>
    (pinnedInfo (RecRule.ctor r)).toConstantVal.levelParams.isEmpty
  | _ => true

theorem hlf_of {L₀ : List ConstantInfo} (h : ∀ p ∈ L₀, pinRulesLF p = true) :
    ∀ p ∈ L₀, ∀ cv mI rP isK rules, p = .recInfo cv mI rP isK rules →
      ∀ r ∈ rules, (pinnedInfo (RecRule.ctor r)).toConstantVal.levelParams = [] := by
  intro p hp cv mI rP isK rules he r hr
  have := h p hp
  subst he
  simp only [pinRulesLF, List.all_eq_true, List.isEmpty_iff] at this
  exact this r hr

/-- What a record's agreement with its pin says. -/
theorem pinAgrees_cv {c c' : ConstantInfo} (h : ConLeche.pinAgrees c c' = true) :
    c.toConstantVal = c'.toConstantVal ∧ conKind c = conKind c' := by
  unfold ConLeche.pinAgrees at h
  split at h
  · exact ⟨ConLeche.ConstantVal.eq_of_beqP h, rfl⟩
  · have he := ConLeche.ConstantInfo.eq_of_beqP h
    rw [he]; exact ⟨rfl, rfl⟩

end ConLeche.Model
