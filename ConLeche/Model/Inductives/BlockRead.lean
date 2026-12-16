module

public import ConLeche.Model.Inductives.BlockRep

public section

/-!
# A uniform block's value datum read off its stored types (task NOTERM, L5 Block)

The reading half of `Model/Inductives/{BlockData, BlockCtorReads, BlockHoleRead, BlockAbsRead}`
and `BlockDatum`'s `blockMembers_read`, without `denote`: the datum's telescopes ARE the values of
the stored types at a model `M₀` holding the environment the block is checked in
(`BlockData.ofStored`):

* the parameters and a member's indices are the value telescopes of its former's stored type
  (`teleS`, then `evalTele` under the parameters);
* a constructor's fields with holes are the value telescope of its canonical crest (`crest c j`,
  the stored type with the parameters at the canonical variables and every member application
  at the canonical hole, `nestCanonCrest`), read at `crestVal ps hs`;
* its result indices are the crest body's arguments of the hole, read there.

Its records: **the formers read as the block's telescope** (`ofStored_former_eval`, the value
clause of `LfpReads`); **the constructors read as their hole telescopes** (`ofStored_ctor_reads`,
the value clauses of `LfpCtorReads`), in every model agreeing with `M₀` on a part of the
environment where the crests resolve; **the datum is level-local** (`ofStored_lvLocal`).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower
open ConLeche (Env Expr Name Level σ₀ ρ₀)

universe w

variable {V : Type w} [SetTheory V]

/-! ## Telescope arithmetic -/

theorem piBody_add : ∀ (a b : Nat) (e : Expr), piBody (a + b) e = piBody b (piBody a e)
  | 0, b, e => by simp [piBody]
  | a + 1, b, .forallE _ B => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    exact piBody_add a b B
  | a + 1, b, .bvar _ | a + 1, b, .fvar _ _ | a + 1, b, .sort _ | a + 1, b, .const _ _
  | a + 1, b, .app _ _ | a + 1, b, .lam _ _ | a + 1, b, .letE _ _ _ | a + 1, b, .lit _
  | a + 1, b, .proj _ _ _ => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    cases b <;> rfl

theorem stripPis_add_isSome : ∀ (a b : Nat) {e : Expr}, (e.stripPis (a + b)).isSome = true →
    (e.stripPis a).isSome = true ∧ ((piBody a e).stripPis b).isSome = true
  | 0, b, e, h => by simpa [ConLeche.Expr.stripPis, piBody] using h
  | a + 1, b, .forallE _ B, h => by
    rw [show a + 1 + b = (a + b) + 1 by omega] at h
    simp only [ConLeche.Expr.stripPis, Option.isSome_map] at h ⊢
    exact stripPis_add_isSome a b h
  | a + 1, b, .bvar _, h | a + 1, b, .fvar _ _, h | a + 1, b, .sort _, h
  | a + 1, b, .const _ _, h | a + 1, b, .app _ _, h | a + 1, b, .lam _ _, h
  | a + 1, b, .letE _ _ _, h | a + 1, b, .lit _, h | a + 1, b, .proj _ _ _, h => by
    rw [show a + 1 + b = (a + b) + 1 by omega] at h
    simp [ConLeche.Expr.stripPis] at h

/-- **A term's value telescope reads the level parameters only at the declared ones.** -/
theorem evalTele_congr_φ {M : Name → List Nat → V} {ps : List Name} {φ φ' : Name → Nat}
    (hφ : ∀ p ∈ ps, φ p = φ' p) {σ : Nat → V} :
    ∀ (n : Nat) (ρ : Nat → V) {e : Expr}, e.allLevelParamsDefined ps = true →
      evalTele M φ σ n ρ e = evalTele M φ' σ n ρ e
  | 0, _, _, _ => rfl
  | n + 1, ρ, .forallE A B, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [evalTele]
    rw [eval_congr_φ hφ ρ h.1]
    congr 1; funext a
    exact evalTele_congr_φ hφ n (push a ρ) h.2
  | n + 1, ρ, .bvar _, _ | n + 1, ρ, .fvar _ _, _ | n + 1, ρ, .sort _, _
  | n + 1, ρ, .const _ _, _ | n + 1, ρ, .app _ _, _ | n + 1, ρ, .lam _ _, _
  | n + 1, ρ, .letE _ _ _, _ | n + 1, ρ, .lit _, _ | n + 1, ρ, .proj _ _ _, _ => by
    simp only [evalTele]
    congr 1; funext _
    exact evalTele_congr_φ hφ n ρ (e := .bvar 0) rfl

theorem piBody_allLevelParamsDefined {ps : List Name} :
    ∀ (n : Nat) {e : Expr}, e.allLevelParamsDefined ps = true →
      (piBody n e).allLevelParamsDefined ps = true
  | 0, _, h => h
  | n + 1, .forallE _ B, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    exact piBody_allLevelParamsDefined n h.2
  | _ + 1, .bvar _, h | _ + 1, .fvar _ _, h | _ + 1, .sort _, h | _ + 1, .const _ _, h
  | _ + 1, .app _ _, h | _ + 1, .lam _ _, h | _ + 1, .letE _ _ _, h | _ + 1, .lit _, h
  | _ + 1, .proj _ _ _, h => h

/-! ## Reading alike off a block's members

The block's datum is read at the pre-block model `M₀`, its records at a model `M` of an
environment that also stores the members (with other values).  The stored terms the datum reads
(crests, result indices, parameter domains) resolve where the members are stored and name no
member, so they read alike in the two models wherever the models agree off the members — and at
the literal names, which `eval` reads although the term does not name them. -/

/-- **Two models reading alike off a block's members**: at every name `env` stores but the
members, and at the names a literal reads, where `env` stores what a literal needs. -/
structure AgreeOff (env : Env) (names : List Name) (M M' : Name → List Nat → V) : Prop where
  off : ∀ n, (env.find? n).isSome = true → names.contains n = false → M n = M' n
  nat : ConLeche.natLitStored env = true →
    M ConLeche.natZeroName = M' ConLeche.natZeroName ∧
      M ConLeche.natSuccName = M' ConLeche.natSuccName
  str : ConLeche.strLitStored env = true →
    M ConLeche.stringOfByteArrayName = M' ConLeche.stringOfByteArrayName
  bytes : ConLeche.byteLitStored env = true →
    M ConLeche.byteArrayMkName = M' ConLeche.byteArrayMkName ∧
      M ConLeche.arrayMkName = M' ConLeche.arrayMkName ∧
      M ConLeche.uint8Name = M' ConLeche.uint8Name ∧
      M ConLeche.uint8OfNatName = M' ConLeche.uint8OfNatName ∧
      M ConLeche.listNilName = M' ConLeche.listNilName ∧
      M ConLeche.listConsName = M' ConLeche.listConsName

omit [SetTheory V] in
theorem AgreeOff.symm {env : Env} {names : List Name} {M M' : Name → List Nat → V}
    (h : AgreeOff env names M M') : AgreeOff env names M' M where
  off n hn ho := (h.off n hn ho).symm
  nat hs := ⟨(h.nat hs).1.symm, (h.nat hs).2.symm⟩
  str hs := (h.str hs).symm
  bytes hs := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.bytes hs
    exact ⟨h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm⟩

omit [SetTheory V] in
theorem AgreeOff.trans {env : Env} {names : List Name} {M M' M'' : Name → List Nat → V}
    (h : AgreeOff env names M M') (h' : AgreeOff env names M' M'') :
    AgreeOff env names M M'' where
  off n hn ho := (h.off n hn ho).trans (h'.off n hn ho)
  nat hs := ⟨(h.nat hs).1.trans (h'.nat hs).1, (h.nat hs).2.trans (h'.nat hs).2⟩
  str hs := (h.str hs).trans (h'.str hs)
  bytes hs := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.bytes hs
    obtain ⟨h1', h2', h3', h4', h5', h6'⟩ := h'.bytes hs
    exact ⟨h1.trans h1', h2.trans h2', h3.trans h3', h4.trans h4', h5.trans h5', h6.trans h6'⟩

omit [SetTheory V] in
/-- Agreement on all of `env` is agreement off any names. -/
theorem AgreeOn.agreeOff {env : Env} {names : List Name} {M M' : Name → List Nat → V}
    (h : AgreeOn env M M') : AgreeOff env names M M' where
  off n hn _ := h n hn
  nat hs := by
    simp only [ConLeche.natLitStored, Bool.and_eq_true] at hs
    exact ⟨h _ hs.1.2, h _ hs.2⟩
  str hs := h _ (ConLeche.strLitStored_iff.mp hs).2.2
  bytes hs := by
    obtain ⟨-, -, -, -, h5, -, h7, h8, h9, -, h11, h12⟩ := ConLeche.byteLitStored_iff.mp hs
    exact ⟨h _ h5, h _ h7, h _ h8, h _ h9, h _ h11, h _ h12⟩

/-- **Reading alike off the members**: a term resolving in `env` and naming no member reads
alike in two models agreeing off the members (`eval` reads no annotation and no projection's
structure name, `nestOcc` neither). -/
theorem eval_congr_off {env : Env} {names : List Name} {M M' : Name → List Nat → V}
    (hM : AgreeOff env names M M') {φ : Name → Nat} {σ : Nat → V} {lo hi : Nat} :
    ∀ {e : Expr} (ρ : Nat → V), e.constsResolve env = true → e.nestOcc names lo hi = false →
      eval M φ σ ρ e = eval M' φ σ ρ e := by
  intro e
  induction e with
  | bvar | fvar | sort => intro _ _ _; rfl
  | const n us =>
    intro ρ h ho
    simp only [ConLeche.Expr.constsResolve] at h
    simp only [ConLeche.Expr.nestOcc] at ho
    simp only [eval_const, hM.off n h ho]
  | lit l =>
    intro ρ h _
    have hnat : ConLeche.natLitStored env = true → ∀ n, natLitVal M n = natLitVal M' n := by
      intro hs n
      obtain ⟨hz, hs⟩ := hM.nat hs
      induction n with
      | zero => simp [natLitVal, hz]
      | succ n ih => simp [natLitVal, hs, ih]
    cases l with
    | natVal n =>
      exact hnat (by simpa [ConLeche.natLitStored, ConLeche.Expr.constsResolve] using h) n
    | strVal s =>
      have hst : ConLeche.strLitStored env = true := by
        simpa [ConLeche.Expr.constsResolve] using h
      have hbt := (ConLeche.strLitStored_iff.mp hst).1
      have hns : ConLeche.natLitStored env = true := by
        simp only [ConLeche.byteLitStored, Bool.and_eq_true] at hbt
        exact hbt.1.1.1.1.1.1.1.1.1
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hM.bytes hbt
      simp only [eval_strLit, strLitVal, ConLeche.byteLitVal, hnat hns, hM.str hst, h1, h2, h3,
        h4, h5, h6]
    | byteArrayVal b =>
      have hbt : ConLeche.byteLitStored env = true := by
        simpa [ConLeche.Expr.constsResolve] using h
      have hns : ConLeche.natLitStored env = true := by
        simp only [ConLeche.byteLitStored, Bool.and_eq_true] at hbt
        exact hbt.1.1.1.1.1.1.1.1.1
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hM.bytes hbt
      simp only [eval_byteLit, ConLeche.byteLitVal, hnat hns, h1, h2, h3, h4, h5, h6]
  | app f a ihf iha =>
    intro ρ h ho
    simp only [ConLeche.Expr.constsResolve, Bool.and_eq_true] at h
    simp only [ConLeche.Expr.nestOcc, Bool.or_eq_false_iff] at ho
    simp only [eval_app, ihf ρ h.1 ho.1, iha ρ h.2 ho.2]
  | lam ty b iht ihb =>
    intro ρ h ho
    simp only [ConLeche.Expr.constsResolve, Bool.and_eq_true] at h
    simp only [ConLeche.Expr.nestOcc, Bool.or_eq_false_iff] at ho
    simp only [eval_lam, iht ρ h.1 ho.1]; congr 1; funext x; exact ihb _ h.2 ho.2
  | forallE ty b iht ihb =>
    intro ρ h ho
    simp only [ConLeche.Expr.constsResolve, Bool.and_eq_true] at h
    simp only [ConLeche.Expr.nestOcc, Bool.or_eq_false_iff] at ho
    simp only [eval_forallE, iht ρ h.1 ho.1]; congr 1; funext x; exact ihb _ h.2 ho.2
  | letE ty v b _ ihv ihb =>
    intro ρ h ho
    simp only [ConLeche.Expr.constsResolve, Bool.and_eq_true] at h
    simp only [ConLeche.Expr.nestOcc, Bool.or_eq_false_iff] at ho
    simp only [eval_letE, ihv ρ h.1.2 ho.1.2]; exact ihb _ h.2 ho.2
  | proj s i e ih =>
    intro ρ h ho
    simp only [ConLeche.Expr.constsResolve, Bool.and_eq_true] at h
    simp only [ConLeche.Expr.nestOcc] at ho
    simp only [eval_proj, ih ρ h.2 ho]

/-- **A telescope reads alike off the members**, where its first `n` domains name no member
(`piDomsOcc`, the parameters' check of `nestUniformOk`). -/
theorem evalTele_congr_off_doms {env : Env} {names : List Name} {M M' : Name → List Nat → V}
    (hM : AgreeOff env names M M') {φ : Name → Nat} {σ : Nat → V} {lo hi : Nat} :
    ∀ (n : Nat) (ρ : Nat → V) {e : Expr}, e.constsResolve env = true →
      e.piDomsOcc names lo hi n = false → evalTele M φ σ n ρ e = evalTele M' φ σ n ρ e
  | 0, _, _, _, _ => rfl
  | n + 1, ρ, .forallE A B, h, ho => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [ConLeche.Expr.piDomsOcc, Bool.or_eq_false_iff] at ho
    simp only [evalTele]
    rw [eval_congr_off hM _ h.1 ho.1]
    congr 1; funext a
    exact evalTele_congr_off_doms hM n (push a ρ) h.2 ho.2
  | n + 1, ρ, .bvar _, _, _ | n + 1, ρ, .fvar _ _, _, _ | n + 1, ρ, .sort _, _, _
  | n + 1, ρ, .const _ _, _, _ | n + 1, ρ, .app _ _, _, _ | n + 1, ρ, .lam _ _, _, _
  | n + 1, ρ, .letE _ _ _, _, _ | n + 1, ρ, .lit _, _, _ | n + 1, ρ, .proj _ _ _, _, _ => by
    simp only [evalTele]
    congr 1; funext _
    exact evalTele_congr_off_doms (lo := lo) (hi := hi) hM n ρ (e := .bvar 0) rfl
      (by cases n <;> rfl)

/-- The first `n` domains of a member-free term are member-free. -/
theorem piDomsOcc_of_nestOcc {names : List Name} {lo hi : Nat} :
    ∀ (n : Nat) {e : Expr}, e.nestOcc names lo hi = false → e.piDomsOcc names lo hi n = false
  | 0, _, _ => rfl
  | n + 1, .forallE A B, h => by
    simp only [ConLeche.Expr.nestOcc, Bool.or_eq_false_iff] at h
    simp only [ConLeche.Expr.piDomsOcc, Bool.or_eq_false_iff]
    exact ⟨h.1, piDomsOcc_of_nestOcc n h.2⟩
  | _ + 1, .bvar _, _ | _ + 1, .fvar _ _, _ | _ + 1, .sort _, _ | _ + 1, .const _ _, _
  | _ + 1, .app _ _, _ | _ + 1, .lam _ _, _ | _ + 1, .letE _ _ _, _ | _ + 1, .lit _, _
  | _ + 1, .proj _ _ _, _ => rfl

/-- **A member-free telescope reads alike off the members.** -/
theorem evalTele_congr_off {env : Env} {names : List Name} {M M' : Name → List Nat → V}
    (hM : AgreeOff env names M M') {φ : Name → Nat} {σ : Nat → V} {lo hi : Nat}
    (n : Nat) (ρ : Nat → V) {e : Expr} (h : e.constsResolve env = true)
    (ho : e.nestOcc names lo hi = false) : evalTele M φ σ n ρ e = evalTele M' φ σ n ρ e :=
  evalTele_congr_off_doms (lo := lo) (hi := hi) hM n ρ h (piDomsOcc_of_nestOcc n ho)

theorem nestOcc_piBody {names : List Name} {lo hi : Nat} :
    ∀ (n : Nat) {e : Expr}, e.nestOcc names lo hi = false →
      (piBody n e).nestOcc names lo hi = false
  | 0, _, h => h
  | n + 1, .forallE _ B, h => by
    simp only [ConLeche.Expr.nestOcc, Bool.or_eq_false_iff] at h
    exact nestOcc_piBody n h.2
  | _ + 1, .bvar _, h | _ + 1, .fvar _ _, h | _ + 1, .sort _, h | _ + 1, .const _ _, h
  | _ + 1, .app _ _, h | _ + 1, .lam _ _, h | _ + 1, .letE _ _ _, h | _ + 1, .lit _, h
  | _ + 1, .proj _ _ _, h => h

theorem nestOcc_mkAppN_fn {names : List Name} {lo hi : Nat} :
    ∀ (as : List Expr) {f : Expr}, (Expr.mkAppN f as).nestOcc names lo hi = false →
      f.nestOcc names lo hi = false
  | [], _, h => h
  | _ :: bs, _, h => by
    have := nestOcc_mkAppN_fn bs h
    simp only [ConLeche.Expr.nestOcc, Bool.or_eq_false_iff] at this
    exact this.1

theorem nestOcc_mkAppN_args {names : List Name} {lo hi : Nat} :
    ∀ (as : List Expr) {f : Expr}, (Expr.mkAppN f as).nestOcc names lo hi = false →
      ∀ a ∈ as, a.nestOcc names lo hi = false
  | [], _, _, _, ha => nomatch ha
  | b :: bs, _, h, a, ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · have := nestOcc_mkAppN_fn bs h
      simp only [ConLeche.Expr.nestOcc, Bool.or_eq_false_iff] at this
      exact this.2
    · exact nestOcc_mkAppN_args bs h a ha

/-! ## The datum -/

private theorem defListTeleS_congr' : ∀ {n m k : Nat} {F F' : (Fin k → V) → List V → TeleS V m},
    DefListTeleS k n m F → (∀ env as, as.length = n → F env as = F' env as) →
    DefListTeleS k n m F'
  | 0, _, _, _, _, hF, heq => DefTeleS.congr hF fun env => heq env [] rfl
  | n + 1, _, _, _, _, hF, heq =>
    defListTeleS_congr' (n := n) hF fun v as hl => heq (ftail v) (v 0 :: as) (by simp [hl])

private theorem defListTeleS_of_defList_aux {m : Nat} (F : List V → TeleS V m) :
    ∀ (n r p : Nat) (pre : (Fin p → V) → List V), DefList p r pre →
      (∀ (q : Nat) (L : (Fin q → V) → List V), DefList q (r + n) L →
        DefTeleS q m fun env => F (L env)) →
      DefListTeleS p n m fun env as => F (pre env ++ as)
  | 0, _, p, pre, hpre, hq => (hq p pre hpre).congr fun env => by simp
  | n + 1, r, p, pre, hpre, hq => by
    show DefListTeleS (p + 1) n m fun v as => F (pre (ftail v) ++ (v 0 :: as))
    have hpre' : DefList (p + 1) (r + 1) fun v => pre (ftail v) ++ [v 0] :=
      DefList.append
        ⟨fun v => hpre.length (ftail v),
         fun i hi => DefFun.comp_tuple (hpre.getD i hi) fun j => DefFun.proj j.succ⟩
        (DefList.cons (DefFun.proj 0) DefList.nil)
    refine defListTeleS_congr'
      (defListTeleS_of_defList_aux F n (r + 1) (p + 1) (fun v => pre (ftail v) ++ [v 0]) hpre'
        fun q L hL => hq q L (by rwa [show r + (n + 1) = r + 1 + n by omega]))
      fun v as _ => by simp [List.append_assoc]

theorem defListTeleS_of_defList {n m : Nat} {F : List V → TeleS V m}
    (hF : ∀ (p : Nat) (L : (Fin p → V) → List V), DefList p n L →
      DefTeleS p m fun env => F (L env)) :
    DefListTeleS 0 n m fun _ as => F as :=
  defListTeleS_congr'
    (defListTeleS_of_defList_aux F n 0 0 (fun _ => []) DefList.nil
      fun q L hL => hF q L (by simpa using hL))
    fun _ as _ => by simp

/-- **A uniform block's value datum, read off its stored types at the model `M₀`** (see the
module docstring). -/
@[expose] noncomputable def BlockData.ofStored (M₀ : Name → List Nat → V)
    (names lps : List Name) (k nP : Nat) (resSort : Level) (nIdx : Nat → Nat)
    (formerTy : Nat → Expr) (u : Nat → (Name → Nat) → Nat) (nctors : Nat → Nat)
    (ctorName : Nat → Nat → Name) (nF : Nat → Nat → Nat) (crest : Nat → Nat → Expr)
    (idxArgs : Nat → Nat → List Expr) : BlockData V where
  names := names
  lps := lps
  k := k
  w := fun ψ => resSort.eval ψ
  nP := nP
  params := fun ψ => teleS M₀ ψ nP (formerTy 0)
  pars := fun m ψ => teleS M₀ ψ nP (formerTy m)
  nIdx := nIdx
  ids := fun c ψ ps => evalTele M₀ ψ σ₀ (nIdx c) (pushList ps ρ₀) (piBody nP (formerTy c))
  u := u
  nctors := nctors
  ctorName := ctorName
  nF := nF
  fields := fun ψ c j ps hs => evalTele M₀ ψ (crestVal ps hs) (nF c j) ρ₀ (crest c j)
  resIdx := fun ψ c j ps hs fs => (idxArgs c j).map (eval M₀ ψ (crestVal ps hs) (pushList fs ρ₀))
  params_def := fun ψ =>
    DefTeleS.evalTele_apply M₀ ψ nP (formerTy 0) (DefFrame.const _) (DefFrame.const _)
  pars_def := fun m ψ =>
    DefTeleS.evalTele_apply M₀ ψ nP (formerTy m) (DefFrame.const _) (DefFrame.const _)
  ids_def_at := fun c ψ ps =>
    DefTeleS.evalTele_apply M₀ ψ (nIdx c) (piBody nP (formerTy c))
      (DefFrame.const _) (DefFrame.const _)
  ids_def := fun c ψ => defListTeleS_of_defList fun _ _ hPs =>
    DefTeleS.evalTele_apply M₀ ψ (nIdx c) (piBody nP (formerTy c))
      (DefFrame.const _) (DefFrame.pushList_apply hPs (DefFrame.const _))
  fields_def_at := fun ψ c j ps => defListTeleS_of_defList fun _ _ hHs =>
    DefTeleS.evalTele_apply M₀ ψ (nF c j) (crest c j)
      (DefFrame.crestVal_apply_constPs ps hHs) (DefFrame.const _)
  fields_def := fun ψ c j =>
    DefTeleS.evalTele_apply M₀ ψ (nF c j) (crest c j)
      (DefFrame.crestVal_apply
        (DefList.ofFn fun i => DefFun.ftake_proj i)
        (DefList.ofFn fun i => DefFun.fdrop_proj i))
      (DefFrame.const _)
  resIdx_len := fun _ _ _ _ _ _ => by simp
  resIdx_def_at := fun ψ c j ps l =>
    DefFun.list_getD_apply l
      (DefList.map (idxArgs c j) fun a _ =>
        DefFun.eval_frame M₀ ψ a
          (DefFrame.crestVal_apply_constPs ps (DefList.ofFn fun i => DefFun.ftake_proj i))
          (DefFrame.pushList_apply (DefList.ofFn fun i => DefFun.fdrop_proj i) (DefFrame.const _)))
      DefFun.empty
  resIdx_def := fun ψ c j l =>
    DefFun.list_getD_apply l
      (DefList.map (idxArgs c j) fun a _ =>
        DefFun.eval_frame M₀ ψ a
          (DefFrame.crestVal_apply
            (DefList.ofFn fun i => DefFun.comp_tuple (DefFun.ftake_proj i) fun _ =>
              DefFun.ftake_proj _)
            (DefList.ofFn fun i => DefFun.comp_tuple (DefFun.fdrop_proj i) fun _ =>
              DefFun.ftake_proj _))
          (DefFrame.pushList_apply (DefList.ofFn fun i => DefFun.fdrop_proj i) (DefFrame.const _)))
      DefFun.empty

variable {M₀ : Name → List Nat → V} {names lps : List Name} {k nP : Nat} {resSort : Level}
  {nIdx : Nat → Nat} {formerTy : Nat → Expr} {u : Nat → (Name → Nat) → Nat}
  {nctors : Nat → Nat} {ctorName : Nat → Nat → Name} {nF : Nat → Nat → Nat}
  {crest : Nat → Nat → Expr} {idxArgs : Nat → Nat → List Expr}

/-- **A member's former type reads as the block's telescope** into the block's universe (the
value clause of `LfpReads`), when it shows its parameters and indices over a sort of the result
sort's value (a member's own sort is only `Level.isEquiv` to member 0's). -/
theorem ofStored_former_eval {mm : Nat}
    (hstrip : ((formerTy mm).stripPis (nP + nIdx mm)).isSome = true)
    {s : Level} (hbody : piBody (nP + nIdx mm) (formerTy mm) = .sort s)
    (hs : ∀ ψ : Name → Nat, s.eval ψ = resSort.eval ψ) (ψ : Name → Nat) :
    let d := BlockData.ofStored (V := V) M₀ names lps k nP resSort nIdx formerTy u nctors
      ctorName nF crest idxArgs
    evalS M₀ ψ (formerTy mm) =
      piTele (d.pars mm ψ) fun ps => piTele (d.ids mm ψ ps) fun _ => (univ (d.w ψ) : V) := by
  intro d
  obtain ⟨h1, h2⟩ := stripPis_add_isSome nP (nIdx mm) hstrip
  rw [evalS, eval_piTele nP ρ₀ h1]
  refine piTele_congr _ fun ps _ => ?_
  rw [eval_piTele (nIdx mm) _ h2]
  refine piTele_congr _ fun is _ => ?_
  rw [← piBody_add, hbody, eval_sort, hs ψ]
  rfl

/-- **A constructor's crest reads as its hole telescope** in every model agreeing with `M₀` off
the members (`AgreeOff`) where the crest and its result indices resolve and the crest names no
member (the value clauses of `LfpCtorReads`): its domains are
the datum's fields, and its body — the hole `nP + c` applied to the result indices — is the
hole's value at the result index values. -/
theorem ofStored_ctor_reads {env₀ : Env} {M : Name → List Nat → V}
    (hM : AgreeOff env₀ names M₀ M)
    {c j : Nat} (hA : (crest c j).constsResolve env₀ = true)
    (hocc : (crest c j).nestOcc names 0 0 = false)
    (hargs : ∀ a ∈ idxArgs c j, a.constsResolve env₀ = true) {ty : Expr}
    (hbody : piBody (nF c j) (crest c j) = Expr.mkAppN (.fvar (nP + c) ty) (idxArgs c j))
    (ψ : Name → Nat) (ps hs : List V) (hps : ps.length = nP) :
    let d := BlockData.ofStored (V := V) M₀ names lps k nP resSort nIdx formerTy u nctors
      ctorName nF crest idxArgs
    TeleEq (evalTele M ψ (crestVal ps hs) (nF c j) ρ₀ (crest c j)) (d.fields ψ c j ps hs) ∧
      ∀ fs : List V,
        eval M ψ (crestVal ps hs) (pushList fs ρ₀) (piBody (nF c j) (crest c j)) =
          appList (hs.getD c empty) (d.resIdx ψ c j ps hs fs) := by
  intro d
  refine ⟨?_, fun fs => ?_⟩
  · rw [← evalTele_congr_off hM _ _ hA hocc]; exact TeleEq.refl _
  · rw [hbody, eval_mkAppN_appList, eval_fvar]
    show appList ((ps ++ hs).getD (nP + c) empty) _ =
      appList (hs.getD c empty) ((idxArgs c j).map (eval M₀ ψ (crestVal ps hs) (pushList fs ρ₀)))
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), ← hps,
      Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
    congr 1
    have hocc' := nestOcc_mkAppN_args _ (hbody ▸ nestOcc_piBody (nF c j) hocc)
    exact List.map_congr_left fun a ha => (eval_congr_off hM _ (hargs a ha) (hocc' a ha)).symm

/-- **The read datum is level-local**, where its stored terms and sorts read only the block's
level parameters. -/
theorem ofStored_lvLocal
    (hres : ∀ ψ ψ' : Name → Nat, (∀ p ∈ lps, ψ p = ψ' p) → resSort.eval ψ = resSort.eval ψ')
    (hu : ∀ c (ψ ψ' : Name → Nat), (∀ p ∈ lps, ψ p = ψ' p) → u c ψ = u c ψ')
    (hT : ∀ m, (formerTy m).allLevelParamsDefined lps = true)
    (hC : ∀ c j, (crest c j).allLevelParamsDefined lps = true)
    (hI : ∀ c j, ∀ a ∈ idxArgs c j, a.allLevelParamsDefined lps = true) :
    (BlockData.ofStored (V := V) M₀ names lps k nP resSort nIdx formerTy u nctors ctorName nF
      crest idxArgs).LvLocal := by
  intro ψ ψ' hag
  refine ⟨hres ψ ψ' hag, evalTele_congr_φ hag nP ρ₀ (hT 0),
    fun m => evalTele_congr_φ hag nP ρ₀ (hT m), fun c => ?_, fun c => hu c ψ ψ' hag, ?_, ?_⟩
  · funext ps
    exact evalTele_congr_φ hag _ _ (piBody_allLevelParamsDefined nP (hT c))
  · funext c j ps hs
    exact evalTele_congr_φ hag _ _ (hC c j)
  · funext c j ps hs fs
    exact List.map_congr_left fun a ha => eval_congr_φ hag _ (hI c j a ha)

/-! ## Free variables of a conclusion -/

omit [SetTheory V] in
/-- A closed term's telescope body is closed. -/
theorem hasFvar_piBody : ∀ (n : Nat) {e : Expr}, e.hasFvar = false → (piBody n e).hasFvar = false
  | 0, _, h => h
  | n + 1, .forallE _ B, h => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    exact hasFvar_piBody n h.2
  | n + 1, .bvar _, h | n + 1, .fvar _ _, h | n + 1, .sort _, h | n + 1, .const _ _, h
  | n + 1, .app _ _, h | n + 1, .lam _ _, h | n + 1, .letE _ _ _, h | n + 1, .lit _, h
  | n + 1, .proj _ _ _, h => h

omit [SetTheory V] in
theorem hasFvar_getAppArgs : ∀ (e : Expr), e.hasFvar = false → ∀ x ∈ e.getAppArgs,
    x.hasFvar = false
  | .app f a, h, x, hx => by
    simp only [Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hasFvar_getAppArgs f h.1 x hx
    · exact h.2
  | .bvar _, _, _, hx | .fvar _ _, _, _, hx | .sort _, _, _, hx | .const _ _, _, _, hx
  | .lam _ _, _, _, hx | .forallE _ _, _, _, hx | .letE _ _ _, _, _, hx | .lit _, _, _, hx
  | .proj _ _ _, _, _, hx => by simp [Expr.getAppArgs] at hx

end ConLeche.Model
