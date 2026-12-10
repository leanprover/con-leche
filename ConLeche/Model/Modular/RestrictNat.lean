module

public import ConLeche.Model.Modular.RestrictBase
import ConLeche.Model.DivMod
import ConLeche.Model.NatEqs
import ConLeche.Model.Env.OfListLaws
public import ConLeche.Verify.NatOpFrag

public section

/-!
# A context's certified `Nat` operations, read from their sources

The third part of `ctxModel` (`Model/Modular/Restrict.lean`): the context's `NatOps` and
`DivMod`, keyed on the stored name whatever its kind (a context may hold an operation as its
statement).  What an operation's guard, its dependencies' pins and its recurrences read is its
`pinFootprint` and itself, all read alike from its own source (`CtxRead.scope`), so the guard,
the pins and the values the laws read are its source's.
-/

namespace ConLeche.Model.Modular

open ConLeche ConLeche.Modular ConLeche.Model ConLeche.Verify ConLeche.Sem SetTheory

universe w

/-! ## What an operation's footprint lists -/

/-- The footprint facts one certified operation's laws use, by computation. -/
@[expose] def NatOpFoot (c : Name) : Prop :=
  (∀ d ∈ [natName, natZeroName, natSuccName], d ∈ pinFootprint c) ∧
  (∀ d ∈ natOpDeps c, d ∈ pinFootprint c) ∧
  ((decide (c = natBeqName) || decide (c = natBleName) || natDivModNames.contains c) = true →
    ∀ d ∈ [boolName, boolTrueName, boolFalseName], d ∈ pinFootprint c) ∧
  (∀ n ∈ natOpDeps c, (n = natBeqName ∨ n = natBleName) → boolName ∈ pinFootprint c) ∧
  (c ∈ natDivModNames → natBleName ∈ natOpDeps c)

instance (c : Name) : Decidable (NatOpFoot c) := by unfold NatOpFoot; infer_instance

theorem natOpFoot {c : Name} (hc : c ∈ natOpNames ∨ c ∈ natDivModNames) : NatOpFoot c := by
  have h1 : ∀ c ∈ natOpNames, NatOpFoot c := by decide
  have h2 : ∀ c ∈ natDivModNames, NatOpFoot c := by decide
  rcases hc with hc | hc
  · exact h1 c hc
  · exact h2 c hc

/-- `natOpTyPinned` reads `Bool`'s constant value only, and only at the comparisons. -/
theorem natOpTyPinned_congr {E E' : Env} {c : Name} {ty : Expr}
    (hb : (c = natBeqName ∨ c = natBleName) →
      (E.find? boolName).map (·.toConstantVal) = (E'.find? boolName).map (·.toConstantVal)) :
    natOpTyPinned E c ty = natOpTyPinned E' c ty := by
  have hcod : ∀ e, natOpCod E c e = natOpCod E' c e := by
    intro e
    unfold natOpCod
    split
    · rename_i hcond
      have hb' := hb (by simpa using hcond)
      cases hE : E.find? boolName <;> cases hE' : E'.find? boolName <;> rw [hE, hE'] at hb' <;>
        simp at hb' <;> simp [hb']
    · rfl
  unfold natOpTyPinned
  split
  · split <;> simp [hcod]
  · split <;> simp [hcod]

/-- A byte array operation's guard reads are in its footprint. -/
theorem byteOpReads_foot : ∀ c ∈ byteOpNames, ∀ d ∈ byteOpReads c, d ∈ pinFootprint c := by
  decide

namespace CtxSrc

variable {V : Type w} [SetTheory V] {C : Env} {E R : Name → Env}
  {MC : Name → List Nat → V} (S : CtxSrc V C E R MC)
include S

/-- What an operation's footprint lists is read alike from its source. -/
theorem footR {c : Name} {ci : ConstantInfo} (hf : C.find? c = some ci) {d : Name}
    (hd : d ∈ pinFootprint c) : ((R c).find? d).isSome = true :=
  (S.scopeR hf).2.2.2.2 d hd

theorem cvMap {n d : Name} (hn : (C.find? n).isSome = true) (hd : ((R n).find? d).isSome = true) :
    (C.find? d).map (·.toConstantVal) = ((E n).find? d).map (·.toConstantVal) :=
  (S.look hn hd).cv

/-- **The guard is the source's.** -/
theorem natOpGuard_eq {c : Name} {ci : ConstantInfo} (hf : C.find? c = some ci)
    (hc : c ∈ natOpNames ∨ c ∈ natDivModNames) :
    natOpGuard C c = natOpGuard (E c) c := by
  have hn := isSome_of hf
  obtain ⟨hb3, hdeps, hbool, -, -⟩ := natOpFoot hc
  have hR : ∀ d ∈ pinFootprint c, ((R c).find? d).isSome = true := fun d hd => S.footR hf hd
  unfold natOpGuard
  rw [natLitSupported_alike (S.look hn (hR _ (hb3 _ (by simp)))) (S.look hn (hR _ (hb3 _ (by simp))))
    (S.look hn (hR _ (hb3 _ (by simp))))]
  have hall : ((natOpDeps c).all fun n => (C.find? n).isSome) =
      (natOpDeps c).all fun n => ((E c).find? n).isSome := by
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    exact ⟨fun _ d hd => S.storedE (hR d (hdeps d hd)), fun _ d hd => S.storedC (hR d (hdeps d hd))⟩
  rw [hall]
  congr 1
  split
  · rename_i hcond
    have hcond' : (decide (c = natBeqName) || decide (c = natBleName) ||
        natDivModNames.contains c) = true := by simpa using hcond
    obtain ⟨a, b, e1, e2, h⟩ := S.look hn (hR _ (hbool hcond' boolTrueName (by simp)))
    obtain ⟨a', b', e1', e2', h'⟩ := S.look hn (hR _ (hbool hcond' boolFalseName (by simp)))
    rw [e1, e2, e1', e2']
    dsimp only
    rw [h.cv, h'.cv]
  · rfl

/-- **The dependencies' pins are the source's.** -/
theorem natOpPinned_eq {c : Name} {ci : ConstantInfo} (hf : C.find? c = some ci)
    (hc : c ∈ natOpNames ∨ c ∈ natDivModNames) :
    (natOpDeps c).all (natOpPinnedOk C) = (natOpDeps c).all (natOpPinnedOk (E c)) := by
  have hn := isSome_of hf
  obtain ⟨-, hdeps, -, hbq, -⟩ := natOpFoot hc
  have hR : ∀ d ∈ pinFootprint c, ((R c).find? d).isSome = true := fun d hd => S.footR hf hd
  have key : ∀ n ∈ natOpDeps c, natOpPinnedOk C n = natOpPinnedOk (E c) n := by
    intro n hnd
    obtain ⟨a, b, e1, e2, h⟩ := S.look hn (hR n (hdeps n hnd))
    unfold natOpPinnedOk
    rw [e1, e2]
    dsimp only
    rw [h.cv, natOpTyPinned_congr (fun hb => S.cvMap hn (hR _ (hbq n hnd hb)))]
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  exact ⟨fun h n hnd => (key n hnd) ▸ h n hnd, fun h n hnd => (key n hnd).symm ▸ h n hnd⟩

/-- The part read alike stores what the source does, at a name read alike. -/
theorem storedNoLevels_R {c d : Name} (hd : ((R c).find? d).isSome = true)
    (h : storedNoLevels (E c) d) : storedNoLevels (R c) d := by
  obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hd
  exact storedNoLevels_congr (by rw [hci, (S.read.R_sub c d ci hci).1]) h

theorem nat_ops : NatOps C MC := by
  intro c hcN ci hf
  have hc : c ∈ natOpNames ∨ c ∈ natDivModNames := .inl hcN
  have hn := isSome_of hf
  obtain ⟨ci', hf', -⟩ := S.src hf
  obtain ⟨hg, hpin, hlaws⟩ := (S.m c).laws.nat_ops c hcN ci' hf'
  obtain ⟨hb3, hdeps, hbool, -, -⟩ := natOpFoot hc
  have hR : ∀ d ∈ pinFootprint c, ((R c).find? d).isSome = true := fun d hd => S.footR hf hd
  obtain ⟨-, hsZ, hsS, hsD, hsB⟩ := natOpGuard_stored hg hpin
  have hcond : c = natBeqName ∨ c = natBleName →
      (decide (c = natBeqName) || decide (c = natBleName) || natDivModNames.contains c) = true := by
    rintro (rfl | rfl) <;> simp
  have hfrag := natOpEquations_frag (env := R c) (c := c)
    (S.storedNoLevels_R (hR _ (hb3 _ (by simp))) hsZ)
    (S.storedNoLevels_R (hR _ (hb3 _ (by simp))) hsS)
    (fun d hd _ => S.storedNoLevels_R (hR _ (hdeps d hd)) (hsD d hd))
    (fun hb => S.storedNoLevels_R (hR _ (hbool (hcond hb) _ (by simp))) (hsB (hcond hb)).1)
    (fun hb => S.storedNoLevels_R (hR _ (hbool (hcond hb) _ (by simp))) (hsB (hcond hb)).2)
  have hnatR := hR _ (hb3 natName (by simp))
  have hres : ∀ e, natFragOk (R c) c e = true → e.constsResolve (R c) = true :=
    fun e he => constsResolve_of_natFragOk (S.selfR hf) hnatR he
  refine ⟨by rw [S.natOpGuard_eq hf hc]; exact hg, by rw [S.natOpPinned_eq hf hc]; exact hpin,
    fun eq hq φ x y hx hy => ?_⟩
  obtain ⟨f1, f2⟩ := hfrag eq hq
  rw [S.leaf c hn _ hnatR] at hx hy
  rw [S.eval_eq hn (hres _ f1), S.eval_eq hn (hres _ f2)]
  exact hlaws eq hq φ x y hx hy

theorem byte_ops : ByteOps C MC := by
  intro c hcN ci hf
  have hn := isSome_of hf
  obtain ⟨ci', hf', -⟩ := S.src hf
  obtain ⟨hr, hpin, hlaws⟩ := (S.m c).laws.byte_ops c hcN ci' hf'
  have hR : ∀ d ∈ byteOpReads c, ((R c).find? d).isSome = true :=
    fun d hd => S.footR hf (byteOpReads_foot c hcN d hd)
  have hpinEq : byteOpPinnedOk C c = byteOpPinnedOk (E c) c :=
    byteOpPinnedOk_congr (S.look hn (S.selfR hf)).cv
  refine ⟨fun d hd => S.storedC (hR d hd), by rw [hpinEq]; exact hpin,
    fun eq hq φ x l i hx hl hi => ?_⟩
  obtain ⟨hnat, hU, -, harr, -⟩ := byteOpReads_stored hcN hR
  have hN : ((R c).find? natName).isSome = true := by
    simp only [natLitStored, Bool.and_eq_true] at hnat; exact hnat.1.1
  obtain ⟨f1, f2⟩ := byteOpEquations_frag hcN hR eq hq
  rw [S.leaf c hn _ hU] at hx
  rw [S.leaf c hn _ hN] at hi
  have hl' : c ≠ uint8OfNatName →
      l ∈ˢ SetTheory.app ((S.m c).M listName [0]) ((S.m c).M uint8Name []) := fun hc => by
    have h := hl hc
    rw [S.leaf c hn _ hU, S.leaf c hn _ (harr hc).2.2.1] at h
    exact h
  rw [S.eval_eq hn (constsResolve_of_byteFragOk (S.selfR hf) f1),
    S.eval_eq hn (constsResolve_of_byteFragOk (S.selfR hf) f2)]
  exact hlaws eq hq φ x l i hx hl' hi

/-- **The string literal's law, from `String`'s source** (task #657): `String`'s table is its
source's, and what the law reads (`strFootprint`) is read alike from it. -/
theorem str_law : StrLaw C MC := by
  intro ht
  have hS := strTableOk_stored ht
  obtain ⟨ci, hf⟩ := Option.isSome_iff_exists.mp hS
  have hR := S.selfR hf
  have hfp : ∀ d ∈ strFootprint, ((R stringName).find? d).isSome = true := fun d hd =>
    S.footR hf (by simp [pinFootprint, hd])
  have htE : strTableOk (E stringName) = true := by
    unfold strTableOk at ht ⊢; rwa [← S.findProj_eq hS hR]
  obtain ⟨-, hV, hval⟩ := (S.m stringName).laws.str_law htE
  have hR' : ∀ d, d ∈ strFootprint → (C.find? d).isSome = true := fun d hd => S.storedC (hfp d hd)
  have hbR : byteLitStored (R stringName) = true := byteLitStored_iff.mpr
    ⟨hfp _ (by simp [strFootprint]), hfp _ (by simp [strFootprint]),
      hfp _ (by simp [strFootprint]), hfp _ (by simp [strFootprint]),
      hfp _ (by simp [strFootprint]), hfp _ (by simp [strFootprint]),
      hfp _ (by simp [strFootprint]), hfp _ (by simp [strFootprint]),
      hfp _ (by simp [strFootprint]), hfp _ (by simp [strFootprint]),
      hfp _ (by simp [strFootprint]), hfp _ (by simp [strFootprint])⟩
  have hVR := hfp byteArrayIsValidUTF8Name (by simp [strFootprint])
  refine ⟨strLitStored_iff.mpr ⟨byteLitStored_iff.mpr ⟨hR' _ (by simp [strFootprint]),
      hR' _ (by simp [strFootprint]), hR' _ (by simp [strFootprint]),
      hR' _ (by simp [strFootprint]), hR' _ (by simp [strFootprint]),
      hR' _ (by simp [strFootprint]), hR' _ (by simp [strFootprint]),
      hR' _ (by simp [strFootprint]), hR' _ (by simp [strFootprint]),
      hR' _ (by simp [strFootprint]), hR' _ (by simp [strFootprint]),
      hR' _ (by simp [strFootprint])⟩, hS, hR' _ (by simp [strFootprint])⟩, ?_, fun s => ?_⟩
  · have hcv := (S.look hS hVR).cv
    have hmap : ∀ {o o' : Option ConstantInfo},
        o.map (·.toConstantVal) = o'.map (·.toConstantVal) →
        isValidUTF8TyOk o = isValidUTF8TyOk o' := fun {o o'} h => by
      cases o <;> cases o' <;> simp_all [isValidUTF8TyOk]
    rw [hmap hcv]; exact hV
  · rw [S.leaf stringName hS _ hVR, (byteLitOk_congr (S.agree hS) hbR s.toUTF8).2.symm]
    exact hval s

/-- **`String.ofList`'s law, from its own source** (task #662): a context storing it as a
level-free definition has it from a source storing it so, and what the law reads (its
`ofListFootprint`) is read alike from that source. -/
theorem str_of_list : StrOfListLaw C MC := by
  intro hO
  obtain ⟨ci, hf⟩ : ∃ ci, C.find? stringOfListName = some ci := by
    revert hO; cases C.find? stringOfListName <;> simp [stringOfListOk]
  rw [hf] at hO
  have hE := S.src_eq hf fun cv h => by subst h; simp [stringOfListOk] at hO
  obtain ⟨-, hbody⟩ := (S.m stringOfListName).laws.str_of_list (by rw [hE]; exact hO)
  have hR : ∀ d ∈ ofListFootprint stringOfListName,
      ((R stringOfListName).find? d).isSome = true := fun d hd =>
    S.footR hf (ConLeche.Model.ofListFoot_pin (by decide) hd)
  refine ⟨fun d hd => S.storedC (hR d hd), ?_⟩
  rw [S.leafSelf hf]
  exact hbody.agree hR (S.agree (isSome_of hf))

/-- **`Char.ofNat`'s law, from its own source** (task #662), as `str_of_list`. -/
theorem char_of_nat : CharOfNatLaw C MC := by
  intro hN
  obtain ⟨ci, hf⟩ : ∃ ci, C.find? charOfNatName = some ci := by
    revert hN; cases C.find? charOfNatName <;> simp [charOfNatOk]
  rw [hf] at hN
  have hE := S.src_eq hf fun cv h => by subst h; simp [charOfNatOk] at hN
  obtain ⟨-, hbody⟩ := (S.m charOfNatName).laws.char_of_nat (by rw [hE]; exact hN)
  have hR : ∀ d ∈ ofListFootprint charOfNatName,
      ((R charOfNatName).find? d).isSome = true := fun d hd =>
    S.footR hf (ConLeche.Model.ofListFoot_pin (by decide) hd)
  refine ⟨fun d hd => S.storedC (hR d hd), ?_⟩
  rw [S.leafSelf hf]
  exact hbody.agree hR (S.agree (isSome_of hf))

theorem div_mod : DivMod C MC := by
  intro c hcN ci hf
  have hc : c ∈ natOpNames ∨ c ∈ natDivModNames := .inr hcN
  have hn := isSome_of hf
  obtain ⟨ci', hf', -⟩ := S.src hf
  obtain ⟨hg, hpin, hlaw⟩ := (S.m c).laws.div_mod c hcN ci' hf'
  obtain ⟨hb3, hdeps, hbool, -, hble⟩ := natOpFoot hc
  have hR : ∀ d ∈ pinFootprint c, ((R c).find? d).isSome = true := fun d hd => S.footR hf hd
  have hcond : (decide (c = natBeqName) || decide (c = natBleName) ||
      natDivModNames.contains c) = true := by
    simp only [Bool.or_eq_true]; exact .inr (List.contains_iff_mem.mpr hcN)
  refine ⟨by rw [S.natOpGuard_eq hf hc]; exact hg, by rw [S.natOpPinned_eq hf hc]; exact hpin,
    fun x y hx hy => ?_⟩
  have hleaf : ∀ n ∈ dmValNames c, MC n [] = (S.m c).M n [] := by
    intro n hnm
    have hnR : ((R c).find? n).isSome = true := by
      simp only [dmValNames, List.mem_cons] at hnm
      rcases hnm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hnm
      · exact hR _ (hb3 _ (by simp))
      · exact hR _ (hbool hcond _ (by simp))
      · exact hR _ (hbool hcond _ (by simp))
      · exact hR _ (hb3 _ (by simp))
      · exact hR _ (hb3 _ (by simp))
      · exact hR _ (hdeps _ (hble hcN))
      · exact S.selfR hf
      · exact hR _ (hdeps _ hnm)
    rw [S.leaf c hn _ hnR]
  rw [hleaf natName (by simp [dmValNames])] at hx hy
  exact (divModClausesV_congr hcN (fun n hn => (hleaf n hn).symm)).mp (hlaw x y hx hy)

end CtxSrc

end ConLeche.Model.Modular
