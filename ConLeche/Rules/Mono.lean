module

public import ConLeche.Rules.Rel

@[expose] public section

/-!
# The rules hold in every extension of the environment (tasks #647, #652)

`Ext env env'`: every constant stored in `env` is stored in `env'` with the same record, and
every projection table `env` has is `env'`'s.  Every rule reads the environment POSITIVELY: a
premise is a lookup that succeeds (`find? = some`, `findTable? = some`, `findProj? = some`), or a
Boolean or `Option` reader that answers `true`/`some` only through such lookups
(`unfoldDefinition`, `natLitStored`, `isProofFast`, `unitLikeShape`, `iotaNoCert`,
`projGuardRows`, `andRescueSlots`, `etaRescueTable?`).  The one reader with a fallback at a
failed lookup, `unwrapIdDefs` (it stops at a head it cannot unfold), is read only where its
result is a sort or a `∀`, which a stopped walk never is.  So every derivation at `env` is one
at `env'` (`Red.mono`, `DefEq.mono`, `Infer.mono`, …), by a structural induction that rebuilds
each rule.
-/

namespace ConLeche.Rules

/-- **`env'` extends `env`**: every stored record kept, every stored table kept. -/
structure Ext (env env' : Env) : Prop where
  find : ∀ n ci, env.find? n = some ci → env'.find? n = some ci
  table : ∀ T t, env.findTable? T = some t → env'.findTable? T = some t

variable {env env' : Env}

namespace Ext

theorem findProj (h : Ext env env') {T : Name} {i : Nat} {e : ProjEntry}
    (he : env.findProj? T i = some e) : env'.findProj? T i = some e := by
  unfold Env.findProj? at he ⊢
  cases ht : env.findTable? T with
  | none => rw [ht] at he; exact nomatch he
  | some t => rw [ht] at he; rw [h.table T t ht]; exact he

theorem unfold (h : Ext env env') {e e' : Expr} (he : unfoldDefinition env e = some e') :
    unfoldDefinition env' e = some e' := by
  unfold unfoldDefinition at he ⊢
  split at he
  · rename_i n us _
    cases hf : env.find? n with
    | none => rw [hf] at he; exact nomatch he
    | some ci => rw [hf] at he; rw [h.find n ci hf]; exact he
  · exact nomatch he

theorem isSome (h : Ext env env') {n : Name} (hn : (env.find? n).isSome = true) :
    (env'.find? n).isSome = true := by
  obtain ⟨ci, hc⟩ := Option.isSome_iff_exists.mp hn
  rw [h.find n ci hc]; rfl

theorem natLit (h : Ext env env') (hn : natLitStored env = true) : natLitStored env' = true := by
  simp only [natLitStored, Bool.and_eq_true] at hn ⊢
  exact ⟨⟨h.isSome hn.1.1, h.isSome hn.1.2⟩, h.isSome hn.2⟩

theorem strLit (h : Ext env env') (hn : strLitStored env = true) : strLitStored env' = true :=
  strLitStored_of_find (fun _ hf => h.isSome hf) hn

theorem strTable (h : Ext env env') (hn : strTableOk env = true) : strTableOk env' = true := by
  unfold strTableOk at hn ⊢
  cases he : env.findProj? stringName 1 with
  | none => rw [he] at hn; exact nomatch hn
  | some e => rw [he] at hn; rw [h.findProj he]; exact hn

theorem byteTable (h : Ext env env') (hn : byteTableOk env = true) : byteTableOk env' = true := by
  unfold byteTableOk at hn ⊢
  cases he : env.findProj? byteArrayName 0 with
  | none => rw [he] at hn; exact nomatch hn
  | some e => rw [he] at hn; rw [h.findProj he]; exact hn

/-- The old string-literal rule's guard (task #662) holds on: what it reads is stored. -/
theorem ofListOn (h : Ext env env') (hn : ConLeche.ofListOn env = true) :
    ConLeche.ofListOn env' = true := by
  have hk : ∀ {n : Name} {f : Option ConstantInfo → Bool}, f none = false →
      f (env.find? n) = true → f (env'.find? n) = true := by
    intro n f h0 hf
    cases hc : env.find? n with
    | none => rw [hc, h0] at hf; exact nomatch hf
    | some ci => rw [hc] at hf; rw [h.find n ci hc]; exact hf
  unfold ConLeche.ofListOn at hn ⊢
  simp only [Bool.and_eq_true] at hn ⊢
  exact ⟨⟨⟨h.strTable hn.1.1.1, hk rfl hn.1.1.2⟩, hk rfl hn.1.2⟩, hk rfl hn.2⟩

theorem byteLit (h : Ext env env') (hn : byteLitStored env = true) :
    byteLitStored env' = true := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := byteLitStored_iff.mp hn
  exact byteLitStored_iff.mpr ⟨h.isSome h0, h.isSome h1, h.isSome h2, h.isSome h3, h.isSome h4,
    h.isSome h5, h.isSome h6, h.isSome h7, h.isSome h8, h.isSome h9, h.isSome h10, h.isSome h11⟩

end Ext

/-! ## The readers, at a lookup that keeps every answer -/

section Readers

variable {f f' : Name → Option ConstantInfo} (hf : ∀ n ci, f n = some ci → f' n = some ci)
include hf

/-- `unwrapIdDefs` stops at a head it cannot unfold; a result whose head is not a constant is
the same at an extension. -/
theorem unwrapIdDefs_mono : ∀ (k : Nat) (e : Expr),
    (∀ c us, (unwrapIdDefs f k e).getAppFn ≠ .const c us) →
    unwrapIdDefs f' k e = unwrapIdDefs f k e
  | 0, _, _ => rfl
  | k + 1, e, hr => by
    unfold unwrapIdDefs at hr ⊢
    cases hfe : e.getAppFn with
    | const c us =>
      simp only [hfe] at hr ⊢
      cases hfc : f c with
      | none => simp only [hfc] at hr; exact absurd hfe (hr c us)
      | some ci =>
        rw [hf c ci hfc]
        simp only [hfc] at hr ⊢
        cases ci with
        | defnInfo _ v _ =>
          simp only at hr ⊢
          cases hl : lamProj? 0 v with
          | none => rfl
          | some p =>
            obtain ⟨k', j⟩ := p
            simp only [hl] at hr ⊢
            split
            · rename_i hle
              simp only [hle, ↓reduceIte] at hr
              exact unwrapIdDefs_mono k _ hr
            · rfl
        | _ => rfl
    | _ => rfl

theorem peelPisW_mono : ∀ (k : Nat) (e r : Expr), peelPisW f k e = some r →
    (∀ c us, r.getAppFn ≠ .const c us) → peelPisW f' k e = some r
  | 0, e, r, h, hr => by
    simp only [peelPisW, Option.some.injEq] at h ⊢
    subst h
    exact unwrapIdDefs_mono hf 4 e hr
  | k + 1, .forallE _ b, r, h, hr => by
    simp only [peelPisW] at h ⊢
    exact peelPisW_mono k b r h hr
  | k + 1, e, r, h, hr => by
    cases e with
    | forallE _ b =>
      simp only [peelPisW] at h ⊢
      exact peelPisW_mono k b r h hr
    | _ =>
      simp only [peelPisW] at h ⊢
      split at h
      · rename_i a b hu
        rw [unwrapIdDefs_mono hf 4 _ (by rw [hu]; simp [Expr.getAppFn]), hu]
        exact peelPisW_mono k b r h hr
      · exact nomatch h

theorem residualPW_peel_mono {k : Nat} {e : Expr} {pw : PropWhen}
    (h : residualPW (peelPisW f k e) = some pw) : residualPW (peelPisW f' k e) = some pw := by
  cases hp : peelPisW f k e with
  | none => rw [hp] at h; exact nomatch h
  | some r =>
    rw [hp] at h
    cases r with
    | sort u => rw [peelPisW_mono hf k e _ hp (by simp [Expr.getAppFn])]; exact h
    | _ => exact nomatch h

theorem headTypePW_mono {root : Expr} {d : Nat} {h : Expr} {n : Nat} {pw : PropWhen}
    (hp : headTypePW f root d h n = some pw) : headTypePW f' root d h n = some pw := by
  cases h with
  | const I us =>
    simp only [headTypePW] at hp ⊢
    cases hI : f I with
    | none => rw [hI] at hp; exact nomatch hp
    | some ci =>
      rw [hI] at hp; rw [hf I ci hI]
      simp only at hp ⊢
      split at hp
      · rename_i hl
        simp only [hl, ↓reduceIte]
        cases hr : residualPW (peelPisW f n ci.toConstantVal.type) with
        | none => rw [hr] at hp; exact nomatch hp
        | some q => rw [hr] at hp; rw [residualPW_peel_mono hf hr]; exact hp
      · exact nomatch hp
  | fvar _ ty =>
    simp only [headTypePW] at hp ⊢
    exact residualPW_peel_mono hf hp
  | bvar i =>
    simp only [headTypePW] at hp ⊢
    split at hp
    · rename_i hi
      simp only [hi, ↓reduceIte]
      split at hp
      · rename_i D hD
        exact residualPW_peel_mono hf hp
      · exact nomatch hp
    · exact nomatch hp
  | _ => simp [headTypePW] at hp

theorem typeSortPWGo_mono {root : Expr} : ∀ (T : Expr) (d : Nat) {pw : PropWhen},
    typeSortPWGo f root T d = some pw → typeSortPWGo f' root T d = some pw
  | .forallE _ b, d, _, hp => by
    simp only [typeSortPWGo] at hp ⊢
    exact typeSortPWGo_mono b (d + 1) hp
  | .sort _, _, _, hp => by simpa [typeSortPWGo] using hp
  | .bvar _, _, _, hp | .fvar _ _, _, _, hp | .const _ _, _, _, hp | .app _ _, _, _, hp
  | .lam _ _, _, _, hp | .letE _ _ _, _, _, hp | .lit _, _, _, hp | .proj _ _ _, _, _, hp => by
    simp only [typeSortPWGo] at hp ⊢
    exact headTypePW_mono hf hp

theorem typeSortPW_mono {T : Expr} {pw : PropWhen} (hp : typeSortPW f T = some pw) :
    typeSortPW f' T = some pw :=
  typeSortPWGo_mono hf T 0 hp

variable {g g' : Name → Option ProjTable} (hg : ∀ n t, g n = some t → g' n = some t)
include hg

theorem headProofPW_mono {e : Expr} {pw : PropWhen} (hp : headProofPW f g e = some pw) :
    headProofPW f' g' e = some pw := by
  cases e with
  | const c us =>
    simp only [headProofPW] at hp ⊢
    cases hc : f c with
    | none => rw [hc] at hp; exact nomatch hp
    | some ci =>
      rw [hc] at hp; rw [hf c ci hc]
      simp only at hp ⊢
      split at hp
      · rename_i hl
        simp only [hl, ↓reduceIte]
        cases ht : typeSortPW f ci.toConstantVal.type with
        | none => rw [ht] at hp; exact nomatch hp
        | some q => rw [ht] at hp; rw [typeSortPW_mono hf ht]; exact hp
      · exact nomatch hp
  | fvar _ ty =>
    simp only [headProofPW] at hp ⊢
    exact typeSortPW_mono hf hp
  | proj S i _ =>
    simp only [headProofPW] at hp ⊢
    cases hS : g S with
    | none => rw [hS] at hp; exact nomatch hp
    | some tbl =>
      rw [hS] at hp; rw [hg S tbl hS]
      simp only at hp ⊢
      split at hp
      · rename_i hi
        simp only [hi, ↓reduceIte]
        cases ht : typeSortPW f (tbl.entry i).body with
        | none => rw [ht] at hp; exact nomatch hp
        | some q => rw [ht] at hp; rw [typeSortPW_mono hf ht]; exact hp
      · exact nomatch hp
  | _ => revert hp; simp [headProofPW]

theorem proofPW_mono : ∀ (e : Expr) {pw : PropWhen}, proofPW f g e = some pw →
    proofPW f' g' e = some pw
  | .lam _ b, _, hp => by simp only [proofPW] at hp ⊢; exact proofPW_mono b hp
  | .letE _ _ b, _, hp => by simp only [proofPW] at hp ⊢; exact proofPW_mono b hp
  | .app fn _, _, hp => by simp only [proofPW] at hp ⊢; exact proofPW_mono fn hp
  | .bvar _, _, hp | .fvar _ _, _, hp | .const _ _, _, hp | .sort _, _, hp
  | .forallE _ _, _, hp | .lit _, _, hp | .proj _ _ _, _, hp => by
    simp only [proofPW] at hp ⊢
    exact headProofPW_mono hf hg hp

theorem isProofFast_mono {e : Expr} (hp : isProofFast f g e = true) :
    isProofFast f' g' e = true := by
  unfold isProofFast at hp ⊢
  cases hq : proofPW f g e with
  | none => rw [hq] at hp; exact nomatch hp
  | some q => rw [hq] at hp; rw [proofPW_mono hf hg e hq]; exact hp

end Readers

namespace Ext

theorem proofFast (h : Ext env env') {e : Expr}
    (hp : isProofFast env.find? env.findTable? e = true) :
    isProofFast env'.find? env'.findTable? e = true :=
  isProofFast_mono h.find h.table hp

theorem ctorFamily (h : Ext env env') {I : Name} {r : ConstantVal × IndCaps}
    (hc : ctorFamily env.find? I = some r) : ctorFamily env'.find? I = some r := by
  unfold ConLeche.ctorFamily at hc ⊢
  cases hI : env.find? I with
  | none => rw [hI] at hc; exact nomatch hc
  | some ci => rw [hI] at hc; rw [h.find I ci hI]; exact hc

theorem iotaNoCert (h : Ext env env') {isK : Bool} {I : Name} {n : Nat}
    (hc : iotaNoCert env.find? isK I n = true) : iotaNoCert env'.find? isK I n = true := by
  unfold ConLeche.iotaNoCert at hc ⊢
  cases isK with
  | true => rfl
  | false =>
    simp only [Bool.false_or] at hc ⊢
    cases hI : ConLeche.ctorFamily env.find? I with
    | none => rw [hI] at hc; exact nomatch hc
    | some r => rw [hI] at hc; rw [h.ctorFamily hI]; exact hc

theorem projGuardRows (h : Ext env env') {entry : ProjEntry} {us : List Level}
    {rows : List (Nat × Expr)} (hc : projGuardRows env.find? entry us = some rows) :
    projGuardRows env'.find? entry us = some rows := by
  unfold ConLeche.projGuardRows at hc ⊢
  cases hI : env.find? entry.ctor with
  | none => rw [hI] at hc; exact nomatch hc
  | some ci => rw [hI] at hc; rw [h.find _ ci hI]; exact hc

theorem andRescueSlots (h : Ext env env') {c : Name} {nP : Nat}
    (hc : andRescueSlots env c nP = true) : andRescueSlots env' c nP = true := by
  simp only [ConLeche.andRescueSlots, andRescueSlotsOf, List.all_eq_true] at hc ⊢
  intro j hj
  have := hc j hj
  split at this
  · rename_i e he
    rw [h.findProj he]; exact this
  · exact nomatch this

theorem unitLikeShape (h : Ext env env') {w : Expr} {r : Expr × Nat}
    (hc : unitLikeShape env w = some r) : unitLikeShape env' w = some r := by
  unfold ConLeche.unitLikeShape at hc ⊢
  split at hc
  · rename_i S us _
    cases hS : env.find? S with
    | none => rw [hS] at hc; exact nomatch hc
    | some ci =>
      rw [hS] at hc; rw [h.find S ci hS]
      cases ci with
      | indInfo cvS caps =>
        simp only at hc ⊢
        split at hc
        · rename_i hcond
          simp only [hcond]
          cases ht : env.findTable? S with
          | none => rw [ht] at hc; exact nomatch hc
          | some tbl =>
            rw [ht] at hc; rw [h.table S tbl ht]
            simp only at hc ⊢
            split at hc
            · rename_i hl
              simp only [hl, ↓reduceIte]
              cases hC : env.find? tbl.ctor with
              | none => rw [hC] at hc; exact nomatch hc
              | some cc => rw [hC] at hc; rw [h.find _ cc hC]; exact hc
            · exact nomatch hc
        · exact nomatch hc
      | _ => exact nomatch hc
  · exact nomatch hc

end Ext

theorem Ext.etaRescue (h : Ext env env') {T c : Name} {cvj cvT : ConstantVal} {caps : IndCaps}
    {tbl : ProjTable} (hc : etaRescueTable? (env.findTable? T) c cvj cvT caps = some tbl) :
    etaRescueTable? (env'.findTable? T) c cvj cvT caps = some tbl := by
  have ht := (etaRescueTable?_inv hc).1
  rw [h.table T tbl ht]; rw [ht] at hc; exact hc

/-! ## The rules, at an extension -/

mutual

theorem Red.mono (hx : Ext env env') : ∀ {d : Nat} {e e' : Expr}, Red env d e e' → Red env' d e e'
  | _, _, _, .refl => .refl
  | _, _, _, .trans h₁ h₂ => .trans (Red.mono hx h₁) (Red.mono hx h₂)
  | _, _, _, .appFn h => .appFn (Red.mono hx h)
  | _, _, _, .projArg h => .projArg (Red.mono hx h)
  | _, _, _, .beta => .beta
  | _, _, _, .zeta => .zeta
  | _, _, _, .delta h => .delta (hx.unfold h)
  | _, _, _, .natLit h => .natLit (hx.natLit h)
  | _, _, _, .strProj h ht => .strProj (hx.strLit h) (hx.strTable ht)
  | _, _, _, .strOfList h => .strOfList (hx.ofListOn h)
  | _, _, _, .byteProj h ht => .byteProj (hx.byteLit h) (hx.byteTable ht)
  | _, _, _, .natSucc h r l => .natSucc (hx.natLit h) (Red.mono hx r) l
  | _, _, _, .natOp m r₁ l₁ r₂ l₂ o => .natOp m (Red.mono hx r₁) l₁ (Red.mono hx r₂) l₂ o
  | _, _, _, .byteSize h r l => .byteSize (hx.byteLit h) (Red.mono hx r) l
  | _, _, _, .byteGet h r₁ l₁ r₂ l₂ => .byteGet (hx.byteLit h) (Red.mono hx r₁) l₁ (Red.mono hx r₂) l₂
  | _, _, _, .proj hp hfn hi hl hu hc hpeel =>
    .proj (hx.findProj hp) hfn hi hl hu (hx.find _ _ hc) hpeel
  | _, _, _, .iota h₁ h₂ h₃ h₄ r h₆ h₇ h₈ h₉ ic lv dl peel certs res dl₂ =>
    .iota h₁ (hx.find _ _ h₂) h₃ h₄ (Red.mono hx r) h₆ (hx.find _ _ h₇) h₈ h₉
      (IotaCaseS.mono hx ic) lv (fun hc => DefEqList.mono hx (dl hc)) peel
      (fun hc => CertsF.mono hx (certs hc)) res (fun hc hm => DefEqList.mono hx (dl₂ hc hm))
  | _, _, _, .rescueK h₁ h₂ h₃ h₄ i₁ r₁ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ i₂ e₁ i₃ i₄ r₂ h₁₉ =>
    .rescueK (hx.find _ _ h₁) h₂ (hx.find _ _ h₃) (hx.find _ _ h₄) (Infer.mono hx i₁)
      (Red.mono hx r₁) h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ (Infer.mono hx i₂) (DefEq.mono hx e₁)
      (Infer.mono hx i₃) (Infer.mono hx i₄) (Red.mono hx r₂) h₁₉
  | _, _, _, .rescueEta h₁ h₂ h₃ h₄ i₁ r₁ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ =>
    .rescueEta (hx.find _ _ h₁) (hx.find _ _ h₂) (hx.find _ _ h₃) (hx.etaRescue h₄)
      (Infer.mono hx i₁) (Red.mono hx r₁) h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃
  | _, _, _, .rescueAnd h₁ h₂ h₃ i₁ r₁ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ i₂ e₁ i₃ i₄ r₂ h₁₉ =>
    .rescueAnd (hx.find _ _ h₁) (hx.find _ _ h₂) (hx.find _ _ h₃) (Infer.mono hx i₁)
      (Red.mono hx r₁) h₆ h₇ h₈ (hx.andRescueSlots h₉) h₁₀ h₁₁ h₁₂ h₁₃ (Infer.mono hx i₂)
      (DefEq.mono hx e₁) (Infer.mono hx i₃) (Infer.mono hx i₄) (Red.mono hx r₂) h₁₉

theorem DefEq.mono (hx : Ext env env') :
    ∀ {d : Nat} {a b : Expr}, DefEq env d a b → DefEq env' d a b
  | _, _, _, .refl => .refl
  | _, _, _, .symm h => .symm (DefEq.mono hx h)
  | _, _, _, .redL r h => .redL (Red.mono hx r) (DefEq.mono hx h)
  | _, _, _, .sort h => .sort h
  | _, _, _, .fvar => .fvar
  | _, _, _, .const h => .const h
  | _, _, _, .natZero => .natZero
  | _, _, _, .natSucc h => .natSucc (DefEq.mono hx h)
  | _, _, _, .forallE h₁ h₂ => .forallE (DefEq.mono hx h₁) (DefEq.mono hx h₂)
  | _, _, _, .lams h => .lams (DefEqLams.mono hx h)
  | _, _, _, .app h₁ h₂ => .app (DefEq.mono hx h₁) (DefEq.mono hx h₂)
  | _, _, _, .proj h => .proj (DefEq.mono hx h)
  | _, _, _, .eta hn i₁ r e₁ e₂ i₂ e₃ =>
    .eta hn (Infer.mono hx i₁) (Red.mono hx r) (DefEq.mono hx e₁) (DefEq.mono hx e₂)
      (Infer.mono hx i₂) (DefEq.mono hx e₃)
  | _, _, _, .proofFast h₁ h₂ => .proofFast (hx.proofFast h₁) (hx.proofFast h₂)
  | _, _, _, .proofIrrel i₁ i₂ r₁ h₁ i₃ i₄ r₂ h₂ =>
    .proofIrrel (Infer.mono hx i₁) (Infer.mono hx i₂) (Red.mono hx r₁) h₁ (Infer.mono hx i₃)
      (Infer.mono hx i₄) (Red.mono hx r₂) h₂
  | _, _, _, .structEta i r h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ dl₁ dl₂ =>
    .structEta (Infer.mono hx i) (Red.mono hx r) h₃ (hx.find _ _ h₄) h₅ h₆ (hx.find _ _ h₇)
      (hx.table _ _ h₈) h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ (DefEqList.mono hx dl₁) (DefEqList.mono hx dl₂)
  | _, _, _, .unitLike i₁ r₁ h₃ u i₂ r₂ h₇ e =>
    .unitLike (Infer.mono hx i₁) (Red.mono hx r₁) h₃ (UnitLike.mono hx u) (Infer.mono hx i₂)
      (Red.mono hx r₂) h₇ (DefEq.mono hx e)
  | _, _, _, .etaExpand h₁ h₂ i₁ i₂ e x =>
    .etaExpand h₁ h₂ (Infer.mono hx i₁) (Infer.mono hx i₂) (DefEq.mono hx e)
      (DefEqExpand.mono hx x)
  | _, _, _, .recEta hn i t e =>
    .recEta hn (Infer.mono hx i) (RecEtaTele.mono hx t) (DefEq.mono hx e)

theorem RecEtaTele.mono (hx : Ext env env') :
    ∀ {d : Nat} {f T e : Expr}, RecEtaTele env d f T e → RecEtaTele env' d f T e
  | _, _, _, _, .done r i e => .done (Red.mono hx r) (Infer.mono hx i) (DefEq.mono hx e)
  | _, _, _, _, .step r t => .step (Red.mono hx r) (RecEtaTele.mono hx t)

theorem DefEqExpand.mono (hx : Ext env env') :
    ∀ {d : Nat} {a b T : Expr}, DefEqExpand env d a b T → DefEqExpand env' d a b T
  | _, _, _, _, .done h => .done (DefEq.mono hx h)
  | _, _, _, _, .step h => .step (DefEqExpand.mono hx h)

theorem UnitLike.mono (hx : Ext env env') :
    ∀ {d : Nat} {T : Expr}, UnitLike env d T → UnitLike env' d T
  | _, _, .pi r u => .pi (Red.mono hx r) (UnitLike.mono hx u)
  | _, _, .struct r hs uf => .struct (Red.mono hx r) (hx.unitLikeShape hs) (UnitFields.mono hx uf)

theorem UnitFields.mono (hx : Ext env env') :
    ∀ {d : Nat} {tele : Expr} {n : Nat}, UnitFields env d tele n → UnitFields env' d tele n
  | _, _, _, .nil => .nil
  | _, _, _, .prop i r h uf => .prop (Infer.mono hx i) (Red.mono hx r) h (UnitFields.mono hx uf)
  | _, _, _, .unit u uf => .unit (UnitLike.mono hx u) (UnitFields.mono hx uf)

theorem DefEqLams.mono (hx : Ext env env') :
    ∀ {d : Nat} {a b : Expr}, DefEqLams env d a b → DefEqLams env' d a b
  | _, _, _, .refl => .refl
  | _, _, _, .inner e₁ e₂ i₁ i₂ e₃ =>
    .inner (DefEq.mono hx e₁) (DefEq.mono hx e₂) (Infer.mono hx i₁) (Infer.mono hx i₂)
      (DefEq.mono hx e₃)
  | _, _, _, .outer e l => .outer (DefEq.mono hx e) (DefEqLams.mono hx l)

theorem Infer.mono (hx : Ext env env') :
    ∀ {g : Grade} {d : Nat} {e t : Expr}, Infer env g d e t → Infer env' g d e t
  | _, _, _, _, .sort => .sort
  | _, _, _, _, .fvar h => .fvar h
  | _, _, _, _, .const h₁ h₂ => .const (hx.find _ _ h₁) h₂
  | _, _, _, _, .natLit h => .natLit (hx.natLit h)
  | _, _, _, _, .strLit h ht => .strLit (hx.strLit h) (hx.strTable ht)
  | _, _, _, _, .byteLit h ht => .byteLit (hx.byteLit h) (hx.byteTable ht)
  | _, _, _, _, .forallE i₁ r₁ i₂ r₂ =>
    .forallE (Infer.mono hx i₁) (Red.mono hx r₁) (Infer.mono hx i₂) (Red.mono hx r₂)
  | _, _, _, _, .lam i₁ r i₂ =>
    .lam (fun hg => Infer.mono hx (i₁ hg)) (fun hg => Red.mono hx (r hg)) (Infer.mono hx i₂)
  | _, _, _, _, .letE i₁ r i₂ e i₃ =>
    .letE (fun hg => Infer.mono hx (i₁ hg)) (fun hg => Red.mono hx (r hg))
      (fun hg => Infer.mono hx (i₂ hg)) (fun hg => DefEq.mono hx (e hg)) (Infer.mono hx i₃)
  | _, _, _, _, .app i₁ r i₂ e =>
    .app (Infer.mono hx i₁) (Red.mono hx r) (fun hg => Infer.mono hx (i₂ hg))
      (fun hg => DefEq.mono hx (e hg))
  | _, _, _, _, .proj i r h₃ h₄ h₅ h₆ pg =>
    .proj (Infer.mono hx i) (Red.mono hx r) h₃ (hx.findProj h₄) h₅ h₆ (ProjGuard.mono hx pg)

theorem FormerSort.mono (hx : Ext env env') :
    ∀ {d n : Nat} {e : Expr} {s : Level}, FormerSort env d n e s → FormerSort env' d n e s
  | _, _, _, _, .sort r => .sort (Red.mono hx r)
  | _, _, _, _, .pi r f => .pi (Red.mono hx r) (FormerSort.mono hx f)

theorem IotaCase.mono (hx : Ext env env') :
    ∀ {isK : Bool} {I : Name} {us : List Level} {c3 : Bool},
      IotaCase env isK I us c3 → IotaCase env' isK I us c3
  | _, _, _, _, .three => .three
  | _, _, _, _, .k => .k
  | _, _, _, _, .never h₁ h₂ h₃ => .never (hx.ctorFamily h₁) h₂ h₃
  | _, _, _, _, .walk h₁ h₂ h₃ f h₅ => .walk (hx.ctorFamily h₁) h₂ h₃ (FormerSort.mono hx f) h₅

theorem IotaCaseS.mono (hx : Ext env env') :
    ∀ {isK : Bool} {I : Name} {us : List Level} {c3 : Bool},
      IotaCaseS env isK I us c3 → IotaCaseS env' isK I us c3
  | _, _, _, _, .stored h => .stored (hx.iotaNoCert h)
  | _, _, _, _, .use h => .use (IotaCase.mono hx h)

theorem GuardRows.mono (hx : Ext env env') :
    ∀ {s : Level} {rows : List (Nat × Expr)}, GuardRows env s rows → GuardRows env' s rows
  | _, _, .nil => .nil
  | _, _, .row i r h gr => .row (Infer.mono hx i) (Red.mono hx r) h (GuardRows.mono hx gr)

theorem ProjGuard.mono (hx : Ext env env') :
    ∀ {entry : ProjEntry} {us : List Level}, ProjGuard env entry us → ProjGuard env' entry us
  | _, _, .notProp h₁ h₂ h₃ => .notProp (hx.find _ _ h₁) h₂ h₃
  | _, _, .prop h₁ h₂ h₃ h₄ gr =>
    .prop (hx.find _ _ h₁) h₂ h₃ (hx.projGuardRows h₄) (GuardRows.mono hx gr)
  | _, _, .never h₁ h₂ f h₄ => .never (hx.find _ _ h₁) h₂ (FormerSort.mono hx f) h₄
  | _, _, .mayVanish h₁ h₂ f h₄ h₅ gr =>
    .mayVanish (hx.find _ _ h₁) h₂ (FormerSort.mono hx f) h₄ (hx.projGuardRows h₅)
      (GuardRows.mono hx gr)

theorem CertsF.mono (hx : Ext env env') :
    ∀ {d : Nat} {T : Expr} {args : List Expr}, CertsF env d T args → CertsF env' d T args
  | _, _, _, .nil => .nil
  | _, _, _, .cert i e c => .cert (Infer.mono hx i) (DefEq.mono hx e) (CertsF.mono hx c)

theorem DefEqList.mono (hx : Ext env env') :
    ∀ {d : Nat} {as bs : List Expr}, DefEqList env d as bs → DefEqList env' d as bs
  | _, _, _, .nil => .nil
  | _, _, _, .cons e l => .cons (DefEq.mono hx e) (DefEqList.mono hx l)

end

end ConLeche.Rules
