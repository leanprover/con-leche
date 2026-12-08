module

import ConLeche.Verify.EnvWF
public import ConLeche.Model.BasisCons
import ConLeche.Verify.InferLemmas

public section

/-!
# The value laws across an environment extension (task NOTERM, wave B)

`Model/RecRulesCons.lean`'s transports, on values (RECIPE deviation 2: `EnvModel.agree` takes
the laws for the new model; the installs carry them over).  An extension `env ⊆ env'` keeps
every stored constant and adds no table (`EnvExtS`), and the new model agrees with the old one
on the stored names (`AgreeOn`).  Every law mentions the model only at stored names and at
stored terms, which resolve in `env` (`EnvWF`), so it reads alike in the two models
(`eval_congr_M`, `WD_congr_M`, `evalTele_congr_M`); its lookups are prefix lookups, forward
(`EnvExtS.find`) or, at a name the prefix stores, backward (`EnvExtS.back`).

This file carries the tower projection law (`towerOkS_ext`) and the fired ι contract
(`recRulesS_ext`).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal ProjEntry ProjTable BVarIdx push
  ρ₀ σ₀)
open ConLeche.SetTheory.Tower (TeleS FitsS)

universe w

variable {V : Type w} [SetTheory V]

/-- **An environment extension**: every stored constant kept, no table added. -/
structure EnvExtS (env env' : Env) : Prop where
  find : ∀ n ci, env.find? n = some ci → env'.find? n = some ci
  table : ∀ T, env'.findTable? T = env.findTable? T

/-- **A fresh cons is an extension**: every lookup kept, and no table added (a table is of a
stored structure, `TableWF`, so none is at the fresh name). -/
theorem EnvExtS.consC {env : Env} (hwf : ConLeche.EnvWF env) {c₀ : ConstantInfo}
    (hfresh : env.find? c₀.name = none) : EnvExtS env (env.consC c₀) where
  find n ci hf := ConLeche.Env.find?_cons_of_fresh hfresh hf
  table T := by
    by_cases hT : c₀.name = T
    · subst hT
      have h₀ : env.findTable? c₀.name = none := by
        unfold Env.findTable?; rw [hfresh]; rfl
      rw [h₀]
      unfold Env.findTable?
      split
      · refine List.find?_eq_none.mpr fun t ht he => ?_
        have hs := (hwf.tables t ht).1
        rw [show t.structName = c₀.name from by simpa using he, hfresh] at hs
        exact nomatch hs
      · rfl
    · unfold Env.findTable?
      rw [find?_consC_ne hT]

/-- The identity extension. -/
theorem EnvExtS.refl (env : Env) : EnvExtS env env := ⟨fun _ _ h => h, fun _ => rfl⟩

/-- The string literal's table is kept by an extension. -/
theorem EnvExtS.strTableOk {env env' : Env} (hx : EnvExtS env env') :
    ConLeche.strTableOk env' = ConLeche.strTableOk env := by
  unfold ConLeche.strTableOk Env.findProj?; rw [hx.table]

/-- **The string literal's law along an extension and an agreement** (task #657): it reads the
model at stored names only. -/
theorem strLawS_ext {env env' : Env} {M M' : Name → List Nat → V} (hx : EnvExtS env env')
    (hag : AgreeOn env M M') (h : StrLaw env M) : StrLaw env' M' := by
  intro ht
  rw [hx.strTableOk] at ht
  obtain ⟨hs, hv, hval⟩ := h ht
  obtain ⟨hb, -, -⟩ := ConLeche.strLitStored_iff.mp hs
  have hfind : ∀ n, (env.find? n).isSome = true → (env'.find? n).isSome = true := fun n hn => by
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hn
    rw [hx.find n ci hci]; rfl
  have hV : (env.find? ConLeche.byteArrayIsValidUTF8Name).isSome = true := by
    revert hv; cases env.find? ConLeche.byteArrayIsValidUTF8Name <;> simp [ConLeche.isValidUTF8TyOk]
  obtain ⟨ciV, hciV⟩ := Option.isSome_iff_exists.mp hV
  refine ⟨ConLeche.strLitStored_of_find hfind hs, by rw [hx.find _ _ hciV, ← hciV]; exact hv,
    fun s => ?_⟩
  rw [← hag _ hV, ← (ConLeche.Sem.byteLitOk_congr hag hb s.toUTF8).2]
  exact hval s

/-- **The string literal's law at the same model across two environments that answer alike** where
it reads: which names are stored, `String`'s table entry, and the (level-free) stored
`ByteArray.IsValidUTF8` (copies of an environment, renamed pins). -/
theorem strLawS_of_lookups {env env' : Env} {M : Name → List Nat → V}
    (hs : ∀ n, (env'.find? n).isSome = (env.find? n).isSome)
    (hp : env'.findProj? ConLeche.stringName 1 = env.findProj? ConLeche.stringName 1)
    (hV : ∀ ci, env.find? ConLeche.byteArrayIsValidUTF8Name = some ci →
      ci.toConstantVal.levelParams = [] → env'.find? ConLeche.byteArrayIsValidUTF8Name = some ci)
    (h : StrLaw env M) : StrLaw env' M := by
  intro ht
  have ht' : ConLeche.strTableOk env = true := by
    unfold ConLeche.strTableOk at ht ⊢; rwa [hp] at ht
  obtain ⟨hstr, hv, hval⟩ := h ht'
  refine ⟨ConLeche.strLitStored_of_find (fun n hn => by rw [hs n]; exact hn) hstr, ?_, hval⟩
  cases hf : env.find? ConLeche.byteArrayIsValidUTF8Name with
  | none => rw [hf] at hv; exact nomatch hv
  | some ci =>
    rw [hf] at hv
    rw [hV ci hf (ConLeche.isValidUTF8TyOk_inv hv).1]
    exact hv

/-! ## The old string-literal rule's law (task #662) -/

/-- `ofListOn`, as a conjunction of propositions. -/
theorem ofListOn_iff {env : Env} :
    ConLeche.ofListOn env = true ↔
      ConLeche.strTableOk env = true ∧
      ConLeche.stringOfListOk (env.find? ConLeche.stringOfListName) = true ∧
      ConLeche.charOfNatOk (env.find? ConLeche.charOfNatName) = true ∧
      ConLeche.charTyOk (env.find? ConLeche.charName) = true := by
  simp only [ConLeche.ofListOn, Bool.and_eq_true, and_assoc]

/-- Where `ofListOn` holds, the three names it reads are stored. -/
theorem ofListOn_stored {env : Env} (h : ConLeche.ofListOn env = true) :
    (env.find? ConLeche.stringOfListName).isSome = true ∧
      (env.find? ConLeche.charOfNatName).isSome = true ∧
      (env.find? ConLeche.charName).isSome = true := by
  obtain ⟨-, h1, h2, h3⟩ := ofListOn_iff.mp h
  refine ⟨?_, ?_, ?_⟩
  · revert h1; cases env.find? ConLeche.stringOfListName <;> simp [ConLeche.stringOfListOk]
  · revert h2; cases env.find? ConLeche.charOfNatName <;> simp [ConLeche.charOfNatOk]
  · revert h3; cases env.find? ConLeche.charName <;> simp [ConLeche.charTyOk]

/-- **The old constructor form's constants resolve** where `ofListOn` holds and the string
literal's constants are stored. -/
theorem strLitOfList_constsResolve {env : Env} (hon : ConLeche.ofListOn env = true)
    (hstr : ConLeche.strLitStored env = true) (s : String) :
    (ConLeche.strLitOfList s).constsResolve env = true := by
  obtain ⟨hO, hN, hC⟩ := ofListOn_stored hon
  obtain ⟨hb, -, -⟩ := ConLeche.strLitStored_iff.mp hstr
  obtain ⟨h1, h2, h3, -, -, -, -, -, -, -, hLN, hLC⟩ := ConLeche.byteLitStored_iff.mp hb
  unfold ConLeche.strLitOfList
  simp only [ConLeche.Expr.constsResolve, hO, Bool.true_and]
  induction s.toList with
  | nil => simp [ConLeche.Expr.constsResolve, hLN, hC]
  | cons c cs ih =>
    simp only [List.foldr_cons, ConLeche.Expr.constsResolve, hLC, hC, hN, h1, h2, h3, ih,
      Bool.and_self]

/-- **The old string-literal rule's law, moved** to another environment whose `ofListOn` implies
this one's, and a model agreeing on the stored names: it reads the model only at the literal's
constants and the three names `ofListOn` reads, all stored. -/
theorem ofListLawS_move {env env' : Env} {M M' : Name → List Nat → V}
    (hon : ConLeche.ofListOn env' = true → ConLeche.ofListOn env = true)
    (hag : AgreeOn env M M') (hs : StrLaw env M) (h : OfListLaw env M) : OfListLaw env' M' := by
  intro hon' s
  have h0 := hon hon'
  obtain ⟨hstr, -, -⟩ := hs (ofListOn_iff.mp h0).1
  obtain ⟨h1, h2⟩ := h h0 s
  have hr := strLitOfList_constsResolve h0 hstr s
  have hrs : (Expr.lit (.strVal s)).constsResolve env = true := by
    simpa [ConLeche.Expr.constsResolve] using hstr
  have W := WD_strLitOfList (M := M) (φ := fun _ => 0) (σ := fun _ => pt) (ρ := ρ₀) s
  have W' := WD_strLitOfList (M := M') (φ := fun _ => 0) (σ := fun _ => pt) (ρ := ρ₀) s
  refine ⟨W'.1.mp ((WD_congr_M hag ρ₀ hr).mp (W.1.mpr h1)), ?_⟩
  rw [← W'.2, ← eval_congr_M hag ρ₀ hr, W.2, h2, ← eval_strLit M (fun _ => 0) (fun _ => pt) ρ₀,
    eval_congr_M hag ρ₀ hrs, eval_strLit]

/-- **`ofListOn` read back across two environments that answer alike** where it reads: `String`'s
table entry and the three (level-free) records (copies of an environment, renamed pins). -/
theorem ofListOn_of_lookups {env env' : Env}
    (hp : env'.findProj? ConLeche.stringName 1 = env.findProj? ConLeche.stringName 1)
    (hk : ∀ n ∈ [ConLeche.stringOfListName, ConLeche.charOfNatName, ConLeche.charName],
      ∀ ci, env'.find? n = some ci → ci.toConstantVal.levelParams = [] →
        env'.find? n = env.find? n)
    (h : ConLeche.ofListOn env' = true) : ConLeche.ofListOn env = true := by
  obtain ⟨ht, h1, h2, h3⟩ := ofListOn_iff.mp h
  have ht' : ConLeche.strTableOk env = true := by
    unfold ConLeche.strTableOk at ht ⊢; rwa [hp] at ht
  have move : ∀ n ∈ [ConLeche.stringOfListName, ConLeche.charOfNatName, ConLeche.charName],
      ∀ (t : Option ConstantInfo → Bool), t none = false →
      (∀ ci, t (some ci) = true → ci.toConstantVal.levelParams = []) →
      t (env'.find? n) = true → t (env.find? n) = true := by
    intro n hn t h0 hl ht
    cases hf : env'.find? n with
    | none => rw [hf, h0] at ht; exact nomatch ht
    | some ci => rw [hf] at ht; rw [← hk n hn ci hf (hl ci ht), hf]; exact ht
  refine ofListOn_iff.mpr ⟨ht', move _ (by simp) _ rfl (fun ci h => ?_) h1,
    move _ (by simp) _ rfl (fun ci h => ?_) h2, move _ (by simp) _ rfl (fun ci h => ?_) h3⟩
  · cases ci <;> simp_all [ConLeche.stringOfListOk, ConstantInfo.toConstantVal]
  · cases ci <;> simp_all [ConLeche.charOfNatOk, ConstantInfo.toConstantVal]
  · simp only [ConLeche.charTyOk, Bool.and_eq_true, List.isEmpty_iff] at h; exact h.1

/-- `String.ofList`'s stored record, where its test passes, names `Char` and `String` in its type:
both are stored (`EnvWF`). -/
theorem stringOfListOk_stored {env : Env} (hwf : ConLeche.EnvWF env) {ci : ConstantInfo}
    (hf : env.find? ConLeche.stringOfListName = some ci)
    (hO : ConLeche.stringOfListOk (some ci) = true) :
    (env.find? ConLeche.charName).isSome = true ∧
      (env.find? ConLeche.stringName).isSome = true := by
  cases ci with
  | defnInfo cv v hint =>
    simp only [ConLeche.stringOfListOk, Bool.and_eq_true, beq_iff_eq] at hO
    have hcr := (hwf.consts _ (ConLeche.Env.find?_mem hf)).2.2.1
    simp only [ConstantInfo.toConstantVal, hO.1.2, ConLeche.listCharTy,
      ConLeche.Expr.constsResolve, Bool.and_eq_true] at hcr
    exact ⟨hcr.1.2, hcr.2⟩
  | _ => exact nomatch hO

/-- One gate name's test, read back along an extension that stores it as a definition only where
it was stored before. -/
theorem ofListGate_back {env env' : Env}
    (hkeep : ∀ n ci, env.find? n = some ci → env'.find? n = some ci) {n : Name}
    (hdef : ∀ cv v hint, env'.find? n = some (.defnInfo cv v hint) → (env.find? n).isSome = true)
    {t : Option ConstantInfo → Bool}
    (hd : ∀ ci, t (some ci) = true → ∃ cv v hint, ci = .defnInfo cv v hint)
    (h : t (env'.find? n) = true) : t (env.find? n) = true := by
  cases hf : env'.find? n with
  | none =>
    rw [hf] at h
    cases hf₀ : env.find? n with
    | none => exact h
    | some ci₀ => rw [hkeep n ci₀ hf₀] at hf; exact nomatch hf
  | some ci =>
    rw [hf] at h
    obtain ⟨cv, v, hint, rfl⟩ := hd _ h
    obtain ⟨ci₀, hci₀⟩ := Option.isSome_iff_exists.mp (hdef cv v hint hf)
    rw [hci₀, Option.some.inj ((hkeep n ci₀ hci₀).symm.trans hf)]; exact h

/-- **An extension keeps `ofListOn` off** unless it stores a gate name as a new definition:
`strTableOk` reads the kept tables, a gate name's record is kept, and `Char` cannot be new where
`String.ofList` is old (its stored type names `Char`). -/
theorem ofListOn_ext_back {env env' : Env} (hwf : ConLeche.EnvWF env) (hx : EnvExtS env env')
    (hdef : ∀ n ∈ ConLeche.ofListGateNames, ∀ cv v hint,
      env'.find? n = some (.defnInfo cv v hint) → (env.find? n).isSome = true)
    (h : ConLeche.ofListOn env' = true) : ConLeche.ofListOn env = true := by
  obtain ⟨ht, h1, h2, h3⟩ := ofListOn_iff.mp h
  rw [hx.strTableOk] at ht
  have hO := ofListGate_back hx.find (hdef _ (by decide)) (t := ConLeche.stringOfListOk)
    (fun ci hc => by cases ci <;> simp_all [ConLeche.stringOfListOk]) h1
  have hN := ofListGate_back hx.find (hdef _ (by decide)) (t := ConLeche.charOfNatOk)
    (fun ci hc => by cases ci <;> simp_all [ConLeche.charOfNatOk]) h2
  obtain ⟨ciO, hfO⟩ : ∃ ci, env.find? ConLeche.stringOfListName = some ci := by
    revert hO; cases env.find? ConLeche.stringOfListName <;> simp [ConLeche.stringOfListOk]
  rw [hfO] at hO
  obtain ⟨ciC, hfC⟩ := Option.isSome_iff_exists.mp (stringOfListOk_stored hwf hfO hO).1
  rw [hx.find _ _ hfC] at h3
  exact ofListOn_iff.mpr ⟨ht, by rw [hfO]; exact hO, hN, by rw [hfC]; exact h3⟩

/-- **A fresh cons keeps `ofListOn` off** unless it is a definition at a gate name. -/
theorem ofListOn_consC_back {env : Env} (hwf : ConLeche.EnvWF env) {c₀ : ConstantInfo}
    (hfresh : env.find? c₀.name = none)
    (hgate : ∀ cv v hint, c₀ = .defnInfo cv v hint → c₀.name ∉ ConLeche.ofListGateNames)
    (h : ConLeche.ofListOn (env.consC c₀) = true) : ConLeche.ofListOn env = true := by
  refine ofListOn_ext_back hwf (EnvExtS.consC hwf hfresh) (fun n hn cv v hint hf => ?_) h
  by_cases hc : c₀.name = n
  · subst hc
    rw [ConLeche.Env.consC, ConLeche.Env.find?_cons_self] at hf
    exact absurd hn (hgate cv v hint (Option.some.inj hf))
  · rw [find?_consC_ne hc] at hf; rw [hf]; rfl

theorem EnvExtS.back {env env' : Env} (hx : EnvExtS env env') {n : Name} {ci : ConstantInfo}
    (hn : (env.find? n).isSome = true) (h : env'.find? n = some ci) : env.find? n = some ci := by
  obtain ⟨ci₀, h₀⟩ := Option.isSome_iff_exists.mp hn
  rw [h₀, ← Option.some.inj ((hx.find n ci₀ h₀).symm.trans h)]

theorem EnvExtS.findProj {env env' : Env} (hx : EnvExtS env env') (T : Name) (i : Nat) :
    env'.findProj? T i = env.findProj? T i := by
  unfold Env.findProj?; rw [hx.table]

/-! ## Reading alike in two agreeing models -/


theorem constsResolve_piBody {env : Env} : ∀ (n : Nat) {e : Expr}, e.constsResolve env = true →
    (piBody n e).constsResolve env = true
  | 0, _, h => h
  | n + 1, .forallE _ _, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    exact constsResolve_piBody n h.2
  | _ + 1, .bvar _, h | _ + 1, .fvar _ _, h | _ + 1, .sort _, h | _ + 1, .const _ _, h
  | _ + 1, .app _ _, h | _ + 1, .lam _ _, h | _ + 1, .letE _ _ _, h | _ + 1, .lit _, h
  | _ + 1, .proj _ _ _, h => h

theorem constsResolve_piDom {env : Env} (n : Nat) {e : Expr} (h : e.constsResolve env = true) :
    (piDom n e).constsResolve env = true := by
  have hb := constsResolve_piBody n h
  unfold piDom
  split
  · next A _ heq =>
    rw [heq] at hb
    simp only [Expr.constsResolve, Bool.and_eq_true] at hb
    exact hb.1
  · exact hb

/-- A stored constant's level-instantiated type resolves. -/
theorem constsResolve_storedType {env : Env} (hwf : ConLeche.EnvWF env) {n : Name}
    {ci : ConstantInfo} (hf : env.find? n = some ci) (us : List Level) :
    (ci.toConstantVal.type.instantiateLevelParams ci.toConstantVal.levelParams
      us).constsResolve env = true := by
  rw [ConLeche.Expr.constsResolve_instantiateLevelParams]
  exact (hwf.consts _ (ConLeche.Env.find?_mem hf)).2.2.1

/-! ## The tower projection law -/

section Tower

variable {env env' : Env} {M M' : Name → List Nat → V} {φ : Name → Nat}

theorem towerRowsAtS_back (hM : AgreeOn env M M') {u : Nat} {cty C : Expr} {nP idx : Nat}
    (hC : C.constsResolve env = true) (h : TowerRowsAt M' φ u cty C nP idx) :
    TowerRowsAt M φ u cty C nP idx := by
  intro j hj hc zs hfit
  unfold teleS at hfit
  rw [evalTele_congr_M hM _ _ hC] at hfit
  have := h j hj hc zs hfit
  rwa [← eval_congr_M hM _ (constsResolve_piDom _ hC)] at this

theorem towerGuardAtS_back (hx : EnvExtS env env') (hwf : ConLeche.EnvWF env)
    (hM : AgreeOn env M M') {entry : ProjEntry} {us : List Level} {cvC : ConstantVal}
    {nP nF : Nat} {iT : Name} (hfC : env.find? entry.ctor = some (.ctorInfo cvC nP nF iT))
    (hS : (env.find? entry.structName).isSome = true)
    (h : TowerGuardAt env' M' φ entry us cvC) : TowerGuardAt env M φ entry us cvC := by
  have hCr := constsResolve_storedType hwf hfC us
  simp only [ConstantInfo.toConstantVal] at hCr
  have hrows : ∀ u, RowsAt M' φ entry us cvC u → RowsAt M φ entry us cvC u :=
    fun u hr hs => towerRowsAtS_back hM hCr (hr hs)
  rcases h with ⟨cvT, caps, s, hf, hres, hz⟩ | hr | ⟨cvT, caps, u, hf, htow, hor⟩
  · exact .inl ⟨cvT, caps, s, hx.back hS hf, hres, hz⟩
  · exact .inr (.inl (hrows 0 hr))
  · have hf₀ := hx.back hS hf
    have hTr := constsResolve_storedType hwf hf₀ us
    simp only [ConstantInfo.toConstantVal] at hTr
    refine .inr (.inr ⟨cvT, caps, u, hf₀, ?_, hor.imp_right (hrows u)⟩)
    unfold evalS
    rw [eval_congr_M hM _ hTr]
    exact htow

theorem towerEntryLawS_ext (hx : EnvExtS env env') (hwf : ConLeche.EnvWF env)
    (hM : AgreeOn env M M') {T : Name} {i : Nat} {entry : ProjEntry}
    (hent : env.findProj? T i = some entry) (h : TowerEntryLaw env M φ T i entry) :
    TowerEntryLaw env' M' φ T i entry := by
  obtain ⟨h1, h2, h3, ⟨cvT, capsT, hT, hlT⟩, cvC, iT, hC, hlC, hlaw⟩ := h
  refine ⟨h1, h2, h3, ⟨cvT, capsT, hx.find _ _ hT, hlT⟩, cvC, iT, hx.find _ _ hC, hlC,
    fun us hus => ?_⟩
  obtain ⟨hA, hB⟩ := hlaw us hus
  have hTs : (env.find? T).isSome = true := by rw [hT]; rfl
  have hCs : (env.find? entry.ctor).isSome = true := by rw [hC]; rfl
  have hMT := hM T hTs
  have hMC := hM entry.ctor hCs
  have hbr : (entry.body.instantiateLevelParams entry.levelParams us).constsResolve env = true := by
    rw [ConLeche.Expr.constsResolve_instantiateLevelParams]
    exact (ConLeche.projEntry_body_wf hwf hent).2.2.1
  have hCr := constsResolve_storedType hwf hC us
  simp only [ConstantInfo.toConstantVal] at hCr
  refine ⟨fun vs x hl hsp hne hxm hg => ?_, fun ys hl hsp hfit hne => ?_⟩
  · rw [← hMT] at hsp hne hxm
    obtain ⟨hf, hw, hm⟩ := hA vs x hl hsp hne hxm
      (hg.imp_left (towerGuardAtS_back hx hwf hM hC (by rw [h1]; exact hTs)))
    refine ⟨hf, ⟨(WD_congr_M hM _ hbr).mp hw.1, ?_⟩, ?_⟩
    · rw [← eval_congr_M hM _ hbr]; exact hw.2
    · rw [← eval_congr_M hM _ hbr]; exact hm
  · rw [← hMC] at hsp hne ⊢
    unfold teleS at hfit
    rw [← evalTele_congr_M hM _ _ hCr] at hfit
    exact hB ys hl hsp hfit hne

theorem towerTableLawS_ext (hx : EnvExtS env env') (hwf : ConLeche.EnvWF env)
    (hpo : ConLeche.ProjOkT env) (hM : AgreeOn env M M') {T : Name} {tbl : ProjTable}
    (htbl : env.findTable? T = some tbl) (h : TowerTableLaw env M φ T tbl) :
    TowerTableLaw env' M' φ T tbl := by
  obtain ⟨⟨cvT, capsT, hT, hlT⟩, heta⟩ := h
  refine ⟨⟨cvT, capsT, hx.find _ _ hT, hlT⟩, fun cvT' capsT' hT' us hus => ?_⟩
  have hTs : (env.find? T).isSome = true := by rw [hT]; rfl
  obtain ⟨hl, hc⟩ := heta cvT' capsT' (hx.back hTs hT') us hus
  obtain ⟨-, -, -, -, cvC, iTc, hfC, -, -⟩ := hpo T tbl htbl
  have hCs : (env.find? tbl.ctor).isSome = true := by rw [hfC]; rfl
  have hMT := hM T hTs
  have hMC := hM tbl.ctor hCs
  refine ⟨fun ts x hlen hfam hxm => ?_, fun he cvC' nPc nFc iT hfC' ts x hlen hfam hxm hne => ?_⟩
  · rw [← hMT] at hfam hxm
    rw [← hMC]
    exact hl ts x hlen hfam hxm
  · rw [← hMT] at hfam hxm
    have hfC₀ := hx.back hCs hfC'
    have hCr := constsResolve_storedType hwf hfC₀ us
    simp only [ConstantInfo.toConstantVal] at hCr
    unfold teleS
    rw [← evalTele_congr_M hM _ _ hCr]
    exact hc he cvC' nPc nFc iT hfC₀ ts x hlen hfam hxm hne

/-- **The tower projection law at an extension.** -/
theorem towerOkS_ext (hx : EnvExtS env env') (hwf : ConLeche.EnvWF env)
    (hpo : ConLeche.ProjOkT env) (hM : AgreeOn env M M') (h : TowerOk env M φ) :
    TowerOk env' M' φ where
  table T tbl hf := by
    rw [hx.table] at hf
    exact towerTableLawS_ext hx hwf hpo hM hf (h.table T tbl hf)
  entry T i entry hf := by
    rw [hx.findProj] at hf
    exact towerEntryLawS_ext hx hwf hM hf (h.entry T i entry hf)

end Tower

/-! ## The fired ι contract -/

section Rec

variable {env env' : Env} {M M' : Name → List Nat → V} {φ : Name → Nat}

theorem constsResolve_mkAppN : ∀ (as : List Expr) {H : Expr},
    (Expr.mkAppN H as).constsResolve env = true →
      H.constsResolve env = true ∧ ∀ a ∈ as, a.constsResolve env = true
  | [], _, h => ⟨h, fun _ h' => nomatch h'⟩
  | a :: as, H, h => by
    obtain ⟨h1, h2⟩ := constsResolve_mkAppN as (H := .app H a) h
    simp only [Expr.constsResolve, Bool.and_eq_true] at h1
    exact ⟨h1.1, fun x hx => (List.mem_cons.mp hx).elim (· ▸ h1.2) (h2 x)⟩

theorem constsResolve_getD {as : List Expr} (h : ∀ a ∈ as, a.constsResolve env = true)
    (k : Nat) : (as.getD k default).constsResolve env = true := by
  rw [List.getD_eq_getElem?_getD]
  cases hk : as[k]? with
  | none => rfl
  | some a => exact h a (List.mem_of_getElem? hk)

theorem constsResolve_piResult : ∀ {e : Expr}, e.constsResolve env = true →
    e.piResult.constsResolve env = true
  | .forallE _ b, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    show (Expr.piResult b).constsResolve env = true
    exact constsResolve_piResult h.2
  | .bvar _, h | .fvar _ _, h | .sort _, h | .const _ _, h | .app _ _, h | .lam _ _, h
  | .letE _ _ _, h | .lit _, h | .proj _ _ _, h => h

theorem constsResolve_getAppFn : ∀ {e : Expr}, e.constsResolve env = true →
    e.getAppFn.constsResolve env = true
  | .app f _, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    show (Expr.getAppFn f).constsResolve env = true
    exact constsResolve_getAppFn h.1
  | .bvar _, h | .fvar _ _, h | .sort _, h | .const _ _, h | .forallE _ _, h | .lam _ _, h
  | .letE _ _ _, h | .lit _, h | .proj _ _ _, h => h

theorem iotaIndexPinS_iff (hM : AgreeOn env M M') {TC : Expr} (hTC : TC.constsResolve env = true)
    (n : Nat) (ys : List V) (cnP mI rP : Nat) (xs : List V) :
    (IotaIndexPin M φ TC n ys cnP mI rP xs ↔ IotaIndexPin M' φ TC n ys cnP mI rP xs) ∧
      (IotaIndexPinC M φ TC n ys cnP mI rP xs ↔ IotaIndexPinC M' φ TC n ys cnP mI rP xs) := by
  have key : ∀ (H : Expr) (cargs : List Expr), piBody n TC = Expr.mkAppN H cargs → ∀ k,
      eval M φ σ₀ (pushList ys ρ₀) (cargs.getD k default) =
        eval M' φ σ₀ (pushList ys ρ₀) (cargs.getD k default) := by
    intro H cargs he k
    have h := constsResolve_piBody n hTC
    rw [he] at h
    exact eval_congr_M hM _ (constsResolve_getD (constsResolve_mkAppN cargs h).2 k)
  constructor
  · constructor
    · rintro ⟨H, cargs, he, hl, hi⟩
      exact ⟨H, cargs, he, hl, fun i hi' => by rw [← key H cargs he]; exact hi i hi'⟩
    · rintro ⟨H, cargs, he, hl, hi⟩
      exact ⟨H, cargs, he, hl, fun i hi' => by rw [key H cargs he]; exact hi i hi'⟩
  · constructor
    · rintro ⟨H, cargs, he, hl, hi⟩
      exact ⟨H, cargs, he, hl, fun i hi' h1 h2 => by
        rw [← key H cargs he]; exact hi i hi' (by rw [key H cargs he]; exact h1) h2⟩
    · rintro ⟨H, cargs, he, hl, hi⟩
      exact ⟨H, cargs, he, hl, fun i hi' h1 h2 => by
        rw [key H cargs he]; exact hi i hi' (by rw [← key H cargs he]; exact h1) h2⟩

/-- The family a stored constructor concludes in is the prefix's. -/
theorem famNZS_back (hx : EnvExtS env env') (hwf : ConLeche.EnvWF env) (hM : AgreeOn env M M')
    {c : Name} {cvj : ConstantVal} {nP nF : Nat} {iT : Name}
    (hfc : env.find? c = some (.ctorInfo cvj nP nF iT)) {us : List Level}
    (h : FamNZ env' M' φ cvj us) : FamNZ env M φ cvj us := by
  obtain ⟨us₀, hh⟩ := hwf.ctorHead hfc
  have hcr : cvj.type.constsResolve env = true :=
    (hwf.consts _ (ConLeche.Env.find?_mem hfc)).2.2.1
  have hTs : (env.find? iT).isSome = true := by
    have := constsResolve_getAppFn (constsResolve_piResult hcr)
    rw [hh] at this; exact this
  obtain ⟨cvT, caps, hfam, hlen, hor⟩ := h
  have hfam₀ : ctorTypeFamily env.find? cvj = some (cvT, caps) := by
    unfold ctorTypeFamily ConLeche.ctorFamily at hfam ⊢
    rw [hh] at hfam ⊢
    dsimp only at hfam ⊢
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hTs
    rw [hx.find iT ci hci] at hfam
    rw [hci]; exact hfam
  refine ⟨cvT, caps, hfam₀, hlen, hor.imp_right fun ⟨h1, w, hw, htow⟩ => ⟨h1, w, hw, ?_⟩⟩
  have hTf : env.find? iT = some (.indInfo cvT caps) := by
    unfold ctorTypeFamily ConLeche.ctorFamily at hfam₀
    rw [hh] at hfam₀
    dsimp only at hfam₀
    split at hfam₀
    · next _ _ hf => cases Option.some.inj hfam₀; exact hf
    · exact nomatch hfam₀
  have hr := constsResolve_storedType hwf hTf us
  simp only [ConstantInfo.toConstantVal] at hr
  unfold evalS at htow ⊢
  rw [eval_congr_M hM _ hr]; exact htow

/-- **One stored rule's fired ι contract at an extension.** -/
theorem recRuleLawS_ext (hx : EnvExtS env env') (hwf : ConLeche.EnvWF env)
    (hrc : ConLeche.RecCtorsStored env) (hM : AgreeOn env M M') {n : Name} {cv : ConstantVal}
    {mI rP : Nat} {isK : Bool} {rules : List RecRule}
    (hrec : env.find? n = some (.recInfo cv mI rP isK rules)) {rl : RecRule} (hrl : rl ∈ rules)
    (h : RecRuleLaw env M φ n cv mI rP isK rl) : RecRuleLaw env' M' φ n cv mI rP isK rl := by
  obtain ⟨hrP, hL, hX, hLv, hF⟩ := h
  obtain ⟨cvj₀, cnP₀, cnF₀, iT₀, hfc₀⟩ := hrc n cv mI rP isK rules hrec rl hrl
  have hcs : (env.find? (RecRule.ctor rl)).isSome = true := by rw [hfc₀]; rfl
  have hns : (env.find? n).isSome = true := by rw [hrec]; rfl
  have hMn := hM n hns
  have hMc := hM _ hcs
  have hwfr := (hwf.consts _ (ConLeche.Env.find?_mem hrec)).2.2.2.2.2 cv mI rP isK rules rfl rl hrl
  have hTV : ∀ us, (cv.type.instantiateLevelParams cv.levelParams us).constsResolve env = true :=
    fun us => constsResolve_storedType hwf hrec us
  have hrhs : ∀ us,
      ((RecRule.rhs rl).instantiateLevelParams cv.levelParams us).constsResolve env = true :=
    fun us => by rw [ConLeche.Expr.constsResolve_instantiateLevelParams]; exact hwfr.2.2.1
  have hpin : ∀ lvls pins, RecRule.fire rl = .nested lvls pins → ∀ i us,
      ((pins.getD i default).instantiateLevelParams cv.levelParams us).constsResolve env
        = true := by
    intro lvls pins hn i us
    rw [ConLeche.Expr.constsResolve_instantiateLevelParams]
    obtain ⟨-, -, hp, -⟩ := hwfr.2.2.2.2 lvls pins hn
    exact constsResolve_getD (fun p hp' => (hp p hp').2.2.1) i
  have htv : ∀ us k, teleS M φ k (cv.type.instantiateLevelParams cv.levelParams us) =
      teleS M' φ k (cv.type.instantiateLevelParams cv.levelParams us) :=
    fun us k => evalTele_congr_M hM _ _ (hTV us)
  have hev : ∀ us, evalS M φ ((RecRule.rhs rl).instantiateLevelParams cv.levelParams us) =
      evalS M' φ ((RecRule.rhs rl).instantiateLevelParams cv.levelParams us) :=
    fun us => eval_congr_M hM _ (hrhs us)
  have hpv : ∀ lvls pins, RecRule.fire rl = .nested lvls pins → ∀ us i zs,
      pinVal M φ cv us pins i zs = pinVal M' φ cv us pins i zs :=
    fun lvls pins hn us i zs => eval_congr_M hM _ (hpin lvls pins hn i us)
  -- the constructor's stored type, at every level instantiation
  have hctor : ∀ {cvj cnP cnF iT}, env'.find? (RecRule.ctor rl) = some (.ctorInfo cvj cnP cnF iT) →
      env.find? (RecRule.ctor rl) = some (.ctorInfo cvj cnP cnF iT) ∧
      ∀ usj k, teleS M φ k (cvj.type.instantiateLevelParams cvj.levelParams usj) =
        teleS M' φ k (cvj.type.instantiateLevelParams cvj.levelParams usj) := by
    intro cvj cnP cnF iT hf'
    have hf := hx.back hcs hf'
    refine ⟨hf, fun usj k => evalTele_congr_M hM _ _ ?_⟩
    exact constsResolve_storedType hwf hf usj
  have hTVj : ∀ {cvj cnP cnF iT}, env.find? (RecRule.ctor rl) = some (.ctorInfo cvj cnP cnF iT) →
      ∀ usj, (cvj.type.instantiateLevelParams cvj.levelParams usj).constsResolve env = true :=
    fun hf usj => constsResolve_storedType hwf hf usj
  refine ⟨hrP, fun us hus => ?_, fun us hus => ?_, ?_, fun us hus => ?_⟩
  · -- the law
    obtain ⟨hwr, hpins, hlaw⟩ := hL us hus
    refine ⟨(WD_congr_M hM _ (hrhs us)).mp hwr, fun lvls pins hn i hi zs hzl hf => ?_,
      fun cvj cnP cnF iT hfc' usj xs ys hxl hyl hul hψ hsp hidx hf hfj hpa => ?_⟩
    · rw [← htv] at hf
      exact (WD_congr_M hM _ (hpin lvls pins hn i us)).mp (hpins lvls pins hn i hi zs hzl hf)
    · obtain ⟨hfc, htvj⟩ := hctor hfc'
      simp only [ctorApp] at hidx hf ⊢
      rw [← hMc] at hsp hidx hf ⊢
      rw [← htv] at hf
      rw [← htvj] at hfj
      rw [← hMn, ← hev]
      exact hlaw cvj cnP cnF iT hfc usj xs ys hxl hyl hul hψ hsp
        (fun h0 => ((iotaIndexPinS_iff hM (hTVj hfc usj) _ _ _ _ _ _).1).mpr (hidx h0)) hf hfj
        (by
          unfold ParamsAgree at hpa ⊢
          simp only [ctorApp] at hpa ⊢
          rw [← hMc] at hpa
          exact ⟨hpa.1, fun lvls pins hn h0 i hi hy hx => by
            rw [hpv lvls pins hn] at hx ⊢; exact hpa.2 lvls pins hn h0 i hi hy hx⟩)
  · -- the ι case split's facts
    obtain ⟨hK, hrest⟩ := hX us hus
    refine ⟨fun hk => ?_, fun cvj cnP cnF iT hfc' => ?_⟩
    · obtain ⟨h0, hk'⟩ := hK hk
      refine ⟨h0, fun xs a hl hf => ?_⟩
      rw [← htv] at hf
      rw [← hMn, ← hev]
      exact hk' xs a hl hf
    obtain ⟨hfc, htvj⟩ := hctor hfc'
    obtain ⟨hstrip, hNK⟩ := hrest cvj cnP cnF iT hfc
    refine ⟨hstrip, fun hk => ?_⟩
    obtain ⟨hS, hT, hPU⟩ := hNK hk
    refine ⟨fun hfam xs a hl hf => hS (famNZS_back hx hwf hM hfc hfam) xs a hl
        (by rw [htv]; exact hf),
      fun hfam usj hu xs ys hxl hyl hf hfj hsp hne => ?_, fun usj hu hψ => ?_⟩
    · simp only [ctorApp] at hf hne ⊢
      rw [← hMc] at hsp hne hf ⊢
      rw [← htv] at hf
      rw [← htvj] at hfj
      obtain ⟨usj', ys', h1, h2, h3, h4, h5, h6, h7⟩ :=
        hT (famNZS_back hx hwf hM hfc hfam) usj hu xs ys hxl hyl hf hfj hsp hne
      exact ⟨usj', ys', h1, h2, h3, h4, by rw [← htvj]; exact h5, h6, h7⟩
    · obtain ⟨hP, hU⟩ := hPU usj hu hψ
      refine ⟨fun xs a hl hf ha ys hfj hyl hsp => ?_,
        fun xs ys hxl hyl hf hfj hsp hplain hnest hidxC hpt => ?_⟩
      · simp only [ctorApp]
        rw [← hMc] at hsp ⊢
        rw [← htv] at hf
        rw [← htvj] at hfj
        exact hP xs a hl hf ha ys hfj hyl hsp
      · simp only [ctorApp] at hf hplain hnest hidxC hpt
        rw [← hMc] at hsp hf hplain hnest hidxC hpt
        rw [← htv] at hf
        rw [← htvj] at hfj
        have hidx' := hU xs ys hxl hyl hf hfj hsp hplain
          (fun lvls pins hn h0 i hi h1 h2 => by
            rw [hpv lvls pins hn] at h2 ⊢
            exact hnest lvls pins hn h0 i hi h1 h2)
          (fun h0 => ((iotaIndexPinS_iff hM (hTVj hfc usj) _ _ _ _ _ _).2).mpr (hidxC h0)) hpt
        exact ((iotaIndexPinS_iff hM (hTVj hfc usj) _ _ _ _ _ _).1).mp hidx'
  · -- the constructor's level count (model-free)
    intro cvj cnP cnF iT hfc'
    exact hLv cvj cnP cnF iT (hctor hfc').1
  · -- the forward typing
    dsimp only
    intro cvj cnP cnF iT hfc' usj hu hψ xs ps hxl hfx hps
    obtain ⟨hfc, htvj⟩ := hctor hfc'
    have hpsr : RuleParamsRead M φ cv cnP us rl xs ps := by
      refine ⟨hps.1, fun i hi => ?_⟩
      have := hps.2 i hi
      revert this
      cases hfire : RecRule.fire rl with
      | nested lvls pins => simp only []; rw [hpv lvls pins hfire]; exact id
      | _ => exact id
    rw [← htv] at hfx
    obtain ⟨hF1, hF2⟩ := hF us hus cvj cnP cnF iT hfc usj hu hψ xs ps hxl hfx hpsr
    have hbr := hTVj hfc usj
    refine ⟨fun fs hfl hsk => ?_, fun fs is hfl hil hfit hidx => ?_⟩
    · unfold TeleSkipFit at hsk
      rw [← evalTele_congr_M hM _ _ (constsResolve_piBody _ hbr)] at hsk
      rw [← htvj]
      exact hF1 fs hfl hsk
    · rw [← htvj] at hfit
      have h1 := hF2 fs is hfl hil hfit (((iotaIndexPinS_iff hM hbr _ _ _ _ _ _).1).mpr hidx)
      simp only [ctorApp] at h1 ⊢
      rw [← hMc, ← htv]
      exact h1

/-- **The fired ι contract at an extension**: every recursor the prefix stores keeps its rules'
laws; the new recursors' rules are the install's (`hnew`). -/
theorem recRulesS_ext (hx : EnvExtS env env') (hwf : ConLeche.EnvWF env)
    (hrc : ConLeche.RecCtorsStored env) (hM : AgreeOn env M M') (h : RecRules env M)
    (hnew : ∀ (φ : Name → Nat) (n : Name) (cv : ConstantVal) (mI rP : Nat) (isK : Bool)
      (rules : List RecRule), env'.find? n = some (.recInfo cv mI rP isK rules) →
      env.find? n = none → ∀ rl ∈ rules, RecRuleLaw env' M' φ n cv mI rP isK rl) :
    RecRules env' M' := by
  intro φ n cv mI rP isK rules hf rl hrl
  cases hn : env.find? n with
  | none => exact hnew φ n cv mI rP isK rules hf hn rl hrl
  | some ci =>
    have hf₀ := hx.back (by rw [hn]; rfl) hf
    exact recRuleLawS_ext hx hwf hrc hM hf₀ hrl (h φ n cv mI rP isK rules hf₀ rl hrl)

end Rec

end ConLeche.Model
