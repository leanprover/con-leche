module

public import ConLeche.Verify.PinRen
public import ConLeche.Verify.InstallGuards

public section

/-!
# Two copies of the pins, model-free (task NOTERM, L4)

The syntactic half of `Model/BasisRename.lean`, moved out so that the value form
(`Model/BasisRename.lean`) reads it without the `Term` reading: what a copy of a pin has of its
pin (`PinCopy.cv`/`type_eq`/`inst`/`kind`/`ctor`/`ind`/`recr`), the relation on one constant
(`ConstRen.len`/`inst`/`ctor`/`ind`), the positional level assignments (`substFn_pos`,
`substFn_map_param_agree`), and the stored data a renaming keeps (`ProjOkT.ren`,
`RecCtorsStored.ren`, `natOpGuard_ren`, `natOpDepsOk_ren`).
-/

namespace ConLeche.Verify

open ConLeche (Env Expr Name Level ConstantInfo ConstantVal RecRule IndCaps
  reservedBasisNames pinnedInfo)

variable {env env' : Env}

/-- **Two instantiations agree at one list of names iff at another**:
the assignment is positional. -/
theorem substFn_pos {φ : Name → Nat} :
    ∀ {ks ks' : List Name} {a b : List Level}, ks.Nodup → ks'.Nodup →
      ks.length = ks'.length → a.length = ks.length → b.length = ks.length →
      (∀ q ∈ ks, Level.substFn φ ks a q = Level.substFn φ ks b q) →
      Level.substFn φ ks' a = Level.substFn φ ks' b
  | [], [], [], [], _, _, _, _, _, _ => rfl
  | k :: ks, k' :: ks', x :: a, y :: b, hn, hn', hl, ha, hb, h => by
    obtain ⟨hk, hnt⟩ := List.nodup_cons.mp hn
    have hhd : Level.eval φ x = Level.eval φ y := by
      have := h k List.mem_cons_self
      simpa [Level.substFn] using this
    have htl := substFn_pos (φ := φ) (a := a) (b := b) hnt (List.nodup_cons.mp hn').2
      (Nat.succ.inj hl) (Nat.succ.inj ha) (Nat.succ.inj hb) (fun q hq => by
        have := h q (List.mem_cons_of_mem _ hq)
        have hne : k ≠ q := fun he => hk (he ▸ hq)
        simpa [Level.substFn, hne] using this)
    funext q
    simp only [Level.substFn]
    by_cases hq : k' = q
    · rw [ite_eq_left hq, ite_eq_left hq, hhd]
    · rw [ite_eq_right hq, ite_eq_right hq, htl]

section Pair

variable {pin : ConstantInfo} {c c' : ConstantInfo}

/-- A copy's common data, spelled out. -/
theorem PinCopy.cv (h : PinCopy c pin) :
    c.toConstantVal = pin.toConstantVal.atLps c.toConstantVal.levelParams := by
  have := congrArg ConstantInfo.toConstantVal h.1
  rwa [atLps_cv] at this

/-- One copy is the other renamed. -/
theorem PinCopy.type_eq (h : PinCopy c pin) (h' : PinCopy c' pin)
    (hwf : pin.toConstantVal.type.allLevelParamsDefined pin.toConstantVal.levelParams = true) :
    c'.toConstantVal.type = c.toConstantVal.type.instantiateLevelParams
      c.toConstantVal.levelParams (c'.toConstantVal.levelParams.map Level.param) := by
  have e : ∀ {d : ConstantInfo}, PinCopy d pin → d.toConstantVal.type
      = pin.toConstantVal.type.instantiateLevelParams pin.toConstantVal.levelParams
          (d.toConstantVal.levelParams.map Level.param) := fun hd =>
    congrArg ConstantVal.type hd.cv
  rw [e h, inst_ren h.2.1 h.2.2.symm (by rw [List.length_map, h.2.2, h'.2.2]) _ hwf]
  exact e h'

/-- Two copies instantiate alike. -/
theorem PinCopy.inst (h : PinCopy c pin) (h' : PinCopy c' pin)
    (hwf : pin.toConstantVal.type.allLevelParamsDefined pin.toConstantVal.levelParams = true)
    {us : List Level} (hus : us.length = c.toConstantVal.levelParams.length) :
    c'.toConstantVal.type.instantiateLevelParams c'.toConstantVal.levelParams us
      = c.toConstantVal.type.instantiateLevelParams c.toConstantVal.levelParams us := by
  have e : ∀ {d : ConstantInfo}, PinCopy d pin → d.toConstantVal.type
      = pin.toConstantVal.type.instantiateLevelParams pin.toConstantVal.levelParams
          (d.toConstantVal.levelParams.map Level.param) := fun hd =>
    congrArg ConstantVal.type hd.cv
  rw [e h', e h,
    inst_ren h'.2.1 h'.2.2.symm (by rw [hus, h.2.2, h'.2.2]) _ hwf,
    inst_ren h.2.1 h.2.2.symm hus _ hwf]

/-- Which kind of constant. -/
@[expose] def conKind : ConstantInfo → Nat
  | .axiomInfo .. => 0
  | .defnInfo .. => 1
  | .thmInfo .. => 2
  | .indInfo .. => 3
  | .ctorInfo .. => 4
  | .recInfo .. => 5

theorem conKind_atLps (ci : ConstantInfo) (ps : List Name) : conKind (ci.atLps ps) = conKind ci := by
  cases ci <;> rfl

theorem PinCopy.kind (h : PinCopy c pin) : conKind c = conKind pin := by
  rw [h.1, conKind_atLps]

/-- A copy of a pin is no definition. -/
theorem PinCopy.not_defn (h : PinCopy c pin) (hs : pinShapeOk pin = true)
    (cv : ConstantVal) (v : Expr) (hint : ConLeche.ReducibilityHint) :
    c ≠ .defnInfo cv v hint := by
  intro he
  have hk := h.kind
  rw [he] at hk
  cases pin with
  | defnInfo _ _ _ => simp [pinShapeOk] at hs
  | _ => exact nomatch hk

/-- A copy of a constructor's pin is a constructor. -/
theorem PinCopy.ctor {cv : ConstantVal} {nP nF : Nat} {T : Name}
    (h : PinCopy (.ctorInfo cv nP nF T) pin) (h' : PinCopy c' pin) :
    ∃ cv', c' = .ctorInfo cv' nP nF T := by
  have h1 := h.1
  have h2 := h'.1
  generalize c'.toConstantVal.levelParams = ps' at h2
  cases pin with
  | ctorInfo cvp a b t =>
    simp only [ConstantInfo.atLps] at h1 h2
    injection h1 with _ e1 e2 e3
    subst e1; subst e2; subst e3
    exact ⟨_, h2⟩
  | _ => exact nomatch h.kind

/-- A copy of an inductive's pin is an inductive. -/
theorem PinCopy.ind {cv : ConstantVal} {caps : IndCaps}
    (h : PinCopy (.indInfo cv caps) pin) (h' : PinCopy c' pin) :
    ∃ cv' caps', c' = .indInfo cv' caps' ∧ caps' = caps := by
  have h1 := h.1
  have h2 := h'.1
  generalize c'.toConstantVal.levelParams = ps' at h2
  have hps : (ConstantInfo.indInfo cv caps).toConstantVal.levelParams = cv.levelParams := rfl
  rw [hps] at h1
  cases pin with
  | indInfo cvp cp =>
    simp only [ConstantInfo.atLps] at h1 h2
    injection h1 with _ e2
    subst e2
    exact ⟨_, _, h2, rfl⟩
  | _ => exact nomatch h.kind

/-- What a recursor's copy has of the rules. -/
theorem PinCopy.recr {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule}
    (h : PinCopy (.recInfo cv mI rP isK rules) pin) (h' : PinCopy c' pin)
    (hs : pinShapeOk pin = true) :
    ∃ cv' rules', c' = .recInfo cv' mI rP isK rules' ∧ ∀ rl' ∈ rules', ∃ rl ∈ rules,
      RecRule.ctor rl' = RecRule.ctor rl ∧ RecRule.nfields rl' = RecRule.nfields rl ∧
      ((RecRule.fire rl' = .plain ∧ RecRule.fire rl = .plain) ∨
        ∃ ls, RecRule.fire rl = .levels ls ∧
          RecRule.fire rl' = .levels (ls.map (Level.subst cv.levelParams
            (cv'.levelParams.map Level.param))) ∧
          (∀ l ∈ ls, l.allParamsDefined cv.levelParams = true) ∧
          ls.length = (pinnedInfo (RecRule.ctor rl)).toConstantVal.levelParams.length) ∧
      RecRule.rhs rl' = (RecRule.rhs rl).instantiateLevelParams cv.levelParams
        (cv'.levelParams.map Level.param) := by
  have hnd : cv.levelParams.Nodup := h.2.1
  have hl : cv.levelParams.length = pin.toConstantVal.levelParams.length := h.2.2
  have hl' := h'.2.2
  have h1 := h.1
  have h2 := h'.1
  generalize c'.toConstantVal.levelParams = ps' at h2 hl'
  have hps : (ConstantInfo.recInfo cv mI rP isK rules).toConstantVal.levelParams = cv.levelParams := rfl
  rw [hps] at h1
  cases pin with
  | recInfo cvp a b k rs =>
    simp only [ConstantInfo.atLps] at h1 h2
    injection h1 with _ e1 e2 e3 e4
    subst e1; subst e2; subst e3; subst e4
    refine ⟨_, _, h2, fun rl' hrl' => ?_⟩
    obtain ⟨rp, hrp, rfl⟩ := List.mem_map.mp hrl'
    simp only [pinShapeOk, List.all_eq_true, Bool.and_eq_true] at hs
    obtain ⟨hdef, hpl⟩ := hs rp hrp
    have hlcv : cvp.levelParams.length = cv.levelParams.length := hl.symm
    have hlps : ps'.length = cv.levelParams.length := hl'.trans hl.symm
    refine ⟨_, List.mem_map_of_mem hrp, rfl, rfl, ?_, ?_⟩
    · cases hf : RecRule.fire rp with
      | plain =>
        exact .inl ⟨rfl, rfl⟩
      | nested l ps =>
        rw [hf] at hpl
        exact nomatch hpl
      | levels ls =>
        rw [hf] at hpl
        simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hpl
        obtain ⟨hdefs, hlen⟩ := hpl
        refine .inr ⟨ls.map (Level.subst cvp.levelParams (cv.levelParams.map Level.param)), ?_, ?_, ?_, ?_⟩
        · rfl
        · show ConLeche.RecRuleFire.levels (ls.map (Level.subst cvp.levelParams (ps'.map Level.param))) = _
          rw [List.map_map]
          congr 1
          refine List.map_congr_left fun l hl₀ => ?_
          exact (level_subst_ren (ks := cvp.levelParams) (ps := cv.levelParams)
            (us := ps'.map Level.param) hnd hlcv (by rw [List.length_map]; exact hlps) l (hdefs l hl₀)).symm
        · intro l hl₀
          obtain ⟨l₀, hl₁, rfl⟩ := List.mem_map.mp hl₀
          exact level_defined_ren hlcv l₀ (hdefs l₀ hl₁)
        · rw [List.length_map]; exact hlen
    · show (RecRule.rhs rp).instantiateLevelParams cvp.levelParams (ps'.map Level.param) =
        ((RecRule.rhs rp).instantiateLevelParams cvp.levelParams (cv.levelParams.map Level.param)).instantiateLevelParams
          cv.levelParams (ps'.map Level.param)
      exact (inst_ren (ks := cvp.levelParams) (ps := cv.levelParams) (us := ps'.map Level.param) hnd
        hl.symm (by rw [List.length_map]; exact hlps) _ hdef).symm
  | _ => exact nomatch h.kind

end Pair
theorem ConstRen.len {c c' : ConstantInfo} (h : ConstRen c c') :
    c'.toConstantVal.levelParams.length = c.toConstantVal.levelParams.length := by
  rcases h with rfl | ⟨-, _, h1, h2⟩
  · rfl
  · rw [h1.2.2, h2.2.2]

theorem ConstRen.inst {c c' : ConstantInfo} (h : ConstRen c c') {us : List Level}
    (hus : us.length = c.toConstantVal.levelParams.length) :
    c'.toConstantVal.type.instantiateLevelParams c'.toConstantVal.levelParams us
      = c.toConstantVal.type.instantiateLevelParams c.toConstantVal.levelParams us := by
  rcases h with rfl | ⟨hr, b, h1, h2⟩
  · rfl
  · exact PinCopy.inst h1 h2 (pinnedInfoAt_wf b hr).1 hus

theorem ConstRen.ctor {cv : ConstantVal} {nP nF : Nat} {T : Name}
    {c' : ConstantInfo}
    (h : ConstRen (.ctorInfo cv nP nF T) c') : ∃ cv', c' = .ctorInfo cv' nP nF T := by
  rcases h with rfl | ⟨-, _, h1, h2⟩
  · exact ⟨_, rfl⟩
  · exact h1.ctor h2

theorem ConstRen.ind {cv : ConstantVal} {caps : IndCaps} {c' : ConstantInfo}
    (h : ConstRen (.indInfo cv caps) c') : ∃ cv' caps', c' = .indInfo cv' caps' := by
  rcases h with rfl | ⟨-, _, h1, h2⟩
  · exact ⟨_, _, rfl⟩
  · obtain ⟨cv', caps', he, -⟩ := h1.ind h2
    exact ⟨cv', caps', he⟩

/-- A renamed list's values read the new names only. -/
theorem substFn_map_param_agree {ψ₁ ψ₂ : Name → Nat} :
    ∀ {ks ps : List Name}, ks.length = ps.length → (∀ q ∈ ps, ψ₁ q = ψ₂ q) →
      ∀ p ∈ ks, Level.substFn ψ₁ ks (ps.map Level.param) p
        = Level.substFn ψ₂ ks (ps.map Level.param) p
  | k :: ks, q :: ps, hl, hag, p, hp => by
    simp only [List.map_cons, Level.substFn]
    by_cases h : k = p
    · rw [ite_eq_left h, ite_eq_left h]
      simpa [Level.eval] using hag q List.mem_cons_self
    · rw [ite_eq_right h, ite_eq_right h]
      have hp' : p ∈ ks := by
        rcases List.mem_cons.mp hp with rfl | h'
        · exact absurd rfl h
        · exact h'
      exact substFn_map_param_agree (Nat.succ.inj hl)
        (fun x hx => hag x (List.mem_cons_of_mem _ hx)) p hp'
  | [], _, _, _, _, hp => absurd hp List.not_mem_nil
  | _ :: _, [], hl, _, _, _ => nomatch hl

theorem find_ctor_ren (h : RenEnv env env') {x : Name} {cvj : ConstantVal} {a b : Nat} {T : Name}
    (hf : env.find? x = some (.ctorInfo cvj a b T)) :
    ∃ cvj', env'.find? x = some (.ctorInfo cvj' a b T) := by
  rcases h.find x with ⟨h1, -⟩ | ⟨c, c', h1, h2, hr⟩
  · rw [h1] at hf; exact nomatch hf
  · rw [h1] at hf
    obtain rfl := Option.some.inj hf
    obtain ⟨cv', rfl⟩ := hr.ctor
    exact ⟨cv', h2⟩

theorem natOpDeps_nonres : ∀ c ∈ ConLeche.natOpNames ++ ConLeche.natDivModNames,
    ∀ n ∈ ConLeche.natOpDeps c, reservedBasisNames.contains n = false := by decide

theorem natOpNames_nonres : ∀ c ∈ ConLeche.natOpNames ++ ConLeche.natDivModNames,
    reservedBasisNames.contains c = false := by decide

theorem natOpGuard_ren (h : RenEnv env env') {c : Name}
    (hc : c ∈ ConLeche.natOpNames ++ ConLeche.natDivModNames) :
    ConLeche.natOpGuard env' c = ConLeche.natOpGuard env c := by
  unfold ConLeche.natOpGuard
  rw [h.natLit, h.find_nonres (n := ConLeche.boolTrueName) (by decide),
    h.find_nonres (n := ConLeche.boolFalseName) (by decide)]
  refine congrArg (· && _) (congrArg (_ && ·) ?_)
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  exact forall₂_congr fun n hn => by rw [h.find_nonres (natOpDeps_nonres c hc n hn)]

/-- The byte array operations are no basis names. -/
theorem byteOpNames_nonres : ∀ c ∈ ConLeche.byteOpNames,
    reservedBasisNames.contains c = false := by decide

/-- The dependencies' pins, across the renaming (no dependency is a basis name). -/
theorem natOpDepsOk_ren (h : RenEnv env env') {c : Name}
    (hc : c ∈ ConLeche.natOpNames ++ ConLeche.natDivModNames)
    (hp : (ConLeche.natOpDeps c).all (ConLeche.natOpPinnedOk env) = true) :
    (ConLeche.natOpDeps c).all (ConLeche.natOpPinnedOk env') = true :=
  natOpDepsOk_of_find
    (fun ci hf => ⟨ci, by rw [h.find_nonres (n := ConLeche.boolName) (by decide)]; exact hf, rfl⟩)
    (fun n hn ci hf => ⟨ci, by rw [h.find_nonres (natOpDeps_nonres c hc n hn)]; exact hf, rfl⟩) hp


/-- The stored projection tables' heads, across the renaming. -/
theorem ProjOkT.ren (hp : ProjOkT env) (h : RenEnv env env') : ProjOkT env' := by
  intro T tbl hf
  rw [h.findTable] at hf
  obtain ⟨h2, h3, h4, ⟨cvT, caps, hT, hlT⟩, ⟨cvC, iT, hC, hlC, hs⟩⟩ := hp T tbl hf
  exact ⟨h2, h3, h4, ⟨cvT, caps, (h.find_nonres h2).trans hT, hlT⟩,
    ⟨cvC, iT, (h.find_nonres h4).trans hC, hlC, hs⟩⟩

/-- The stored recursors' constructors, across the renaming. -/
theorem RecCtorsStored.ren (hrc : RecCtorsStored env) (h : RenEnv env env') :
    RecCtorsStored env' := by
  intro n cv' mI rP isK rules' hf' r' hr'
  rcases h.find n with ⟨-, h2⟩ | ⟨c, c', h1, h2, hr⟩
  · rw [h2] at hf'; exact nomatch hf'
  · rw [h2] at hf'
    obtain rfl := Option.some.inj hf'
    rcases hr with rfl | ⟨hrs, bf, h3, h4⟩
    · obtain ⟨cvj, a, b, iT, hj⟩ := hrc n cv' mI rP isK rules' h1 r' hr'
      obtain ⟨cvj', hj'⟩ := find_ctor_ren h hj
      exact ⟨cvj', a, b, iT, hj'⟩
    · cases c with
      | recInfo cv mI0 rP0 isK0 rules =>
        obtain ⟨cv₂, rules₂, he, hrl⟩ := h3.recr h4 (pinnedInfoAt_wf bf hrs).2
        injection he with e0 e1 e2 e3 e4
        subst e0; subst e1; subst e2; subst e3; subst e4
        obtain ⟨rl, hrl0, hct, -⟩ := hrl r' hr'
        obtain ⟨cvj, a, b, iT, hj⟩ := hrc n _ _ _ _ _ h1 rl hrl0
        obtain ⟨cvj', hj'⟩ := find_ctor_ren h hj
        exact ⟨cvj', a, b, iT, by rw [hct]; exact hj'⟩
      | _ => exact nomatch h3.kind.trans h4.kind.symm

end ConLeche.Verify
