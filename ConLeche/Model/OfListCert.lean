module

public import ConLeche.Model.StrCert
public import ConLeche.Model.Harvest
public import ConLeche.Model.Env.OfListLaws
import ConLeche.Model.ByteEqs
import ConLeche.Model.NatSem
import ConLeche.Model.NatStep
import ConLeche.Verify.Cached.Scoped
import ConLeche.Model.Utf8Chain
public import ConLeche.Verify.StrCertInv
import ConLeche.Verify.InferLeaves

public section

/-!
# The old string-literal rule's two laws, from their certificates (task #662)

The rule `Red.strOfList` reduces a string literal to `String.ofList [Char.ofNat c₁, …]`
(`strLitOfList`); `ofListLaw_of` (`Model/Env/OfListLaws.lean`) assembles its law from two, each
established here at its own name's definition from its own certificates, checked in the
environment before it with the name replaced by its value:

* `String.ofList`'s (`StrOfListLaw`, `strOfListLawS_install`): `String.ofList []` is the empty
  string's `String.ofByteArray`, and `String.ofList (c :: l)` puts the UTF-8 bytes of a
  character `c` in front of `String.ofList l`'s, `c`'s code point read through its projections
  (`charCode`) and bounded to one of the five ranges.  An induction over the characters chains
  them (`OLFrame.chain`): the equation hypothesis is the induction hypothesis, the proof binders
  are the point (the string literal's law `StrLaw` puts it in `ByteArray.IsValidUTF8` of every
  string's bytes).
* `Char.ofNat`'s (`CharOfNatLaw`, `charOfNatLawS_install`): `charCode (Char.ofNat n) = n` on the
  two valid ranges.

As for the UTF-8 certificates (`Model/StrCert.lean`), a certificate's two runs make its
conclusion's value inhabited at a valuation of its binders (`teleCertValue`); the conclusions are
equations.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (CheckMode Env Expr Name Level ConstantInfo ConstantVal ReducibilityHint ρ₀ σ₀
  eqName)

universe w

variable {V : Type w} [SetTheory V]
variable {env : Env}

/-! ## Telescopes: syntax and valuation -/

/-- Every free-variable leaf of `e` is a binder of `tys` at its type. -/
def LeavesIn (tys : List Expr) (e : Expr) : Prop :=
  ∀ l ∈ e.fvarLeaves, ∃ h : l.1 < tys.length, tys[l.1] = l.2

/-- **A telescope's syntax**: binder `k`'s type is scoped below `k`, has no loose bound
variable, and its leaves are binders. -/
def SynTele (tys : List Expr) : Prop :=
  ∀ k (h : k < tys.length), Expr.WScoped k tys[k] ∧ tys[k].looseBVarsBounded 0 = true ∧
    LeavesIn tys tys[k]

/-- **A telescope's valuation**: binder `k` holds a value of its graded type. -/
def SemTele (M : Name → List Nat → V) (φ : Name → Nat) (σ : Nat → V) (tys : List Expr) :
    Prop :=
  ∀ k (h : k < tys.length), σ k ∈ˢ eval M φ σ ρ₀ tys[k] ∧ WellDenotedTy M φ σ ρ₀ tys[k]

namespace LeavesIn

variable {tys : List Expr}

theorem app {f a : Expr} (hf : LeavesIn tys f) (ha : LeavesIn tys a) :
    LeavesIn tys (.app f a) := by
  intro l hl
  simp only [Expr.fvarLeaves, List.mem_append] at hl
  rcases hl with hl | hl
  · exact hf l hl
  · exact ha l hl

theorem fvar {i : Nat} {ty : Expr} (hi : i < tys.length) (he : tys[i] = ty)
    (hty : LeavesIn tys ty) : LeavesIn tys (.fvar i ty) := by
  intro l hl
  simp only [Expr.fvarLeaves, List.mem_cons] at hl
  rcases hl with rfl | hl
  · exact ⟨hi, he⟩
  · exact hty l hl

theorem closed {e : Expr} (h : e.hasFvar = false) : LeavesIn tys e := by
  intro l hl
  rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar h] at hl
  exact absurd hl List.not_mem_nil

theorem const {n : Name} {us : List Level} : LeavesIn tys (.const n us) :=
  closed rfl

theorem lit {k : Nat} : LeavesIn tys (.lit (.natVal k)) := closed rfl

theorem proj {s : Name} {i : Nat} {e : Expr} (h : LeavesIn tys e) : LeavesIn tys (.proj s i e) := by
  intro l hl
  simp only [Expr.fvarLeaves] at hl
  exact h l hl

theorem mono {e : Expr} (B : List Expr) (h : LeavesIn tys e) : LeavesIn (tys ++ B) e := by
  intro l hl
  obtain ⟨hi, he⟩ := h l hl
  exact ⟨by simp; omega, by rw [List.getElem_append_left hi]; exact he⟩

/-- Placed leaves, from a placed telescope. -/
theorem fvarsOk {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V}
    (hS : SemTele M φ σ tys) {e : Expr} (h : LeavesIn tys e) : FvarsOk M φ σ e := by
  intro l hl
  obtain ⟨hi, he⟩ := h l hl
  rw [← he]
  exact hS l.1 hi

/-- Bounded leaves, from the telescope's syntax. -/
theorem bounded (hY : SynTele tys) {e : Expr} (h : LeavesIn tys e) : Expr.LeavesBounded e := by
  intro l hl
  obtain ⟨hi, he⟩ := h l hl
  rw [← he]
  exact (hY l.1 hi).2.1

end LeavesIn

/-- A telescope extended by binders whose types are scoped, closed and placed in front. -/
theorem SynTele.append {A B : List Expr} (hA : SynTele A)
    (hB : ∀ j (h : j < B.length), Expr.WScoped (A.length + j) B[j] ∧
      B[j].looseBVarsBounded 0 = true ∧ LeavesIn (A ++ B) B[j]) : SynTele (A ++ B) := by
  intro k hk
  by_cases hkA : k < A.length
  · rw [List.getElem_append_left hkA]
    obtain ⟨h1, h2, h3⟩ := hA k hkA
    exact ⟨h1, h2, h3.mono B⟩
  · have hkB : k - A.length < B.length := by simp at hk; omega
    rw [List.getElem_append_right (by omega)]
    obtain ⟨h1, h2, h3⟩ := hB (k - A.length) hkB
    exact ⟨by rwa [show A.length + (k - A.length) = k by omega] at h1, h2, h3⟩

/-- A valuation of a telescope extended by binders. -/
theorem SemTele.append {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V}
    {A B : List Expr} (hA : SemTele M φ σ A)
    (hB : ∀ j (h : j < B.length), σ (A.length + j) ∈ˢ eval M φ σ ρ₀ B[j] ∧
      WellDenotedTy M φ σ ρ₀ B[j]) : SemTele M φ σ (A ++ B) := by
  intro k hk
  by_cases hkA : k < A.length
  · rw [List.getElem_append_left hkA]; exact hA k hkA
  · have hkB : k - A.length < B.length := by simp at hk; omega
    rw [List.getElem_append_right (by omega)]
    have h := hB (k - A.length) hkB
    rwa [show A.length + (k - A.length) = k by omega] at h

/-- **A proof applied to its telescope's binders**: framed at the telescope's depth, its leaves
the binders. -/
theorem teleApplied_syn {tys : List Expr} (hY : SynTele tys) :
    ∀ (rest : List Expr) (e : Expr) (i : Nat), i + rest.length = tys.length →
      (∀ k (hk : k < rest.length), tys[i + k]? = some rest[k]) →
      Expr.WScoped tys.length e → e.looseBVarsBounded 0 = true → LeavesIn tys e →
      Expr.WScoped tys.length (ConLeche.teleApplied e i rest) ∧
        (ConLeche.teleApplied e i rest).looseBVarsBounded 0 = true ∧
        LeavesIn tys (ConLeche.teleApplied e i rest)
  | [], e, _, _, _, hw, hb, hl => ⟨hw, hb, hl⟩
  | ty :: rest, e, i, hlen, hat, hw, hb, hl => by
    have hi : i < tys.length := by simp at hlen; omega
    have hti : tys[i] = ty := by
      have := hat 0 (by simp); simp only [Nat.add_zero, List.getElem_cons_zero] at this
      exact Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans this)
    obtain ⟨y1, y2, y3⟩ := hY i hi
    rw [hti] at y1 y2 y3
    refine teleApplied_syn hY rest (.app e (.fvar i ty)) (i + 1) (by simp at hlen; omega)
      (fun k hk => by
        have := hat (k + 1) (by simp; omega)
        simpa [show i + (k + 1) = i + 1 + k by omega] using this)
      ?_ ?_ (hl.app (.fvar hi hti y3))
    · simp only [Expr.WScoped]; exact ⟨hw, hi, y1⟩
    · simp [Expr.looseBVarsBounded, hb]

/-- The applied proof's frame and leaves. -/
theorem teleApplied_frame {tys : List Expr} (hY : SynTele tys) {proof : Expr}
    (hpf : proof.hasFvar = false) (hpb : proof.looseBVarsBounded 0 = true) :
    Frame tys.length (ConLeche.teleApplied proof 0 tys) ∧
      LeavesIn tys (ConLeche.teleApplied proof 0 tys) := by
  obtain ⟨h1, h2, h3⟩ := teleApplied_syn hY tys proof 0 (by simp) (fun k hk => by simp [hk])
    (Expr.WScoped.of_not_hasFvar hpf) hpb (LeavesIn.closed hpf)
  exact ⟨⟨h1, h2, h3.bounded hY⟩, h3⟩

/-- **One telescope certificate, extracted on values**: at a valuation placing the binders, the
applied proof's inferred type holds its value and is the conclusion's value, so the conclusion's
value is inhabited. -/
theorem teleCertValue {M : Name → List Nat → V} {φ : Name → Nat} (hwf : EnvWF env)
    (hinf : InferClaimV env M φ) (hde : DefEqClaimV env M φ)
    {tys : List Expr} {concl proof : Expr}
    (hfacts : ConLeche.TeleCertFacts .verified env (tys, concl) proof) (hY : SynTele tys)
    {σ : Nat → V} (hS : SemTele M φ σ tys)
    (hcw : Expr.WScoped tys.length concl) (hcb : concl.looseBVarsBounded 0 = true)
    (hcl : LeavesIn tys concl) (hE : WellDenotedTy M φ σ ρ₀ concl) :
    ∃ w : V, w ∈ˢ eval M φ σ ρ₀ concl := by
  obtain ⟨hg, tp, hinfr, hder⟩ := hfacts
  simp only [ConLeche.teleCertGuard, Bool.and_eq_true, Bool.not_eq_true'] at hg
  obtain ⟨⟨⟨⟨⟨hpb, hpf⟩, -⟩, -⟩, -⟩, -⟩ := hg
  obtain ⟨hFA, hlA⟩ := teleApplied_frame hY hpf hpb
  have hσA := hlA.fvarsOk hS
  obtain ⟨-, hT, hmem⟩ := hinf hinfr hFA σ hσA
  have hsub := ConLeche.inferTypeCore_fvarLeaves hwf hinfr hFA.1
  have hFT : Frame tys.length tp :=
    ⟨ConLeche.inferTypeCore_WScoped hwf hinfr hFA.1,
      ConLeche.inferTypeCore_looseBVars hwf hinfr hFA.1 hFA.2.1 hFA.2.2,
      fun l hl => hFA.2.2 l (hsub l hl)⟩
  have heq := hde hder hFT ⟨hcw, hcb, hcl.bounded hY⟩ σ (hσA.of_subset hsub) (hcl.fvarsOk hS)
    hT.1 hE.1 hT.2.ne_pt hE.2.ne_pt
  exact ⟨_, heq ▸ hmem⟩


/-! ## A character's code point -/

/-- **A character's code point is graded** (`c.val.toBitVec.toFin.val`): along the four tower
entries `charTowerOk` reads, a member of `Char` projects to a `UInt32`, that to a `BitVec`, that
to a `Fin`, that to a `Nat`. -/
theorem charCode_chain {M : Name → List Nat → V} {φ : Name → Nat} (ht : TowerOk env M φ)
    (hb : ConLeche.charTowerOk env = true) (hC : M ConLeche.charName [] ≠ pt) {x : V}
    (hx : x ∈ˢ M ConLeche.charName []) :
    FieldOk 1 x ∧ FieldOk 1 (ConLeche.field 1 x) ∧
      FieldOk 1 (ConLeche.field 1 (ConLeche.field 1 x)) ∧
      FieldOk 1 (ConLeche.field 1 (ConLeche.field 1 (ConLeche.field 1 x))) ∧
      charCodeV x ∈ˢ M ConLeche.natName [] := by
  simp only [ConLeche.charTowerOk, Bool.and_eq_true] at hb
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hb
  obtain ⟨b0, hb0, hf0, ⟨-, hty0⟩, hm0⟩ :=
    byteField_step ht h0 (vs := []) rfl trivial (by simpa using hC) (by simpa using hx)
  obtain rfl : b0 = .const ConLeche.uint32Name [] := by simpa using hb0
  simp only [eval_const, List.map_nil] at hty0 hm0
  obtain ⟨b1, hb1, hf1, ⟨hw1, hty1⟩, hm1⟩ :=
    byteField_step ht h1 (vs := []) rfl trivial (by simpa using hty0.ne_pt) (by simpa using hm0)
  obtain ⟨A, rfl⟩ := ConLeche.appOfConst_inv hb1
  rw [WD_app] at hw1
  obtain ⟨-, -, hap1⟩ := hw1
  simp only [eval_app, eval_const, List.map_nil] at hap1 hty1 hm1
  obtain ⟨b2, hb2, hf2, ⟨hw2, hty2⟩, hm2⟩ :=
    byteField_step ht h2 (vs := [_]) rfl ⟨hap1, trivial⟩ (by simpa using hty1.ne_pt)
      (by simpa using hm1)
  obtain ⟨B, rfl⟩ := ConLeche.appOfConst_inv hb2
  rw [WD_app] at hw2
  obtain ⟨-, -, hap2⟩ := hw2
  simp only [eval_app, eval_const, List.map_nil] at hap2 hty2 hm2
  obtain ⟨b3, hb3, hf3, -, hm3⟩ :=
    byteField_step ht h3 (vs := [_]) rfl ⟨hap2, trivial⟩ (by simpa using hty2.ne_pt)
      (by simpa using hm2)
  obtain rfl : b3 = .const ConLeche.natName [] := by simpa using hb3
  simp only [eval_const, List.map_nil] at hm3
  exact ⟨hf0, hf1, hf2, hf3, hm3⟩

/-- Field 0 of a graded term whose value has it. -/
theorem proj0_ok {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V} {s : Name} {e : Expr}
    {y : V} (he : WellDenoted M φ σ ρ₀ e ∧ eval M φ σ ρ₀ e = y) (hf : FieldOk 1 y) :
    WellDenoted M φ σ ρ₀ (.proj s 0 e) ∧ eval M φ σ ρ₀ (.proj s 0 e) = ConLeche.field 1 y := by
  rw [WD_proj, eval_proj, he.2]
  exact ⟨⟨he.1, hf⟩, rfl⟩

/-- `charCode e`, graded, at a member of `Char` along the chain. -/
theorem charCode_ok {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V} {e : Expr} {x : V}
    (he : WellDenoted M φ σ ρ₀ e ∧ eval M φ σ ρ₀ e = x)
    (hx : FieldOk 1 x ∧ FieldOk 1 (ConLeche.field 1 x) ∧
      FieldOk 1 (ConLeche.field 1 (ConLeche.field 1 x)) ∧
      FieldOk 1 (ConLeche.field 1 (ConLeche.field 1 (ConLeche.field 1 x))) ∧
      charCodeV x ∈ˢ M ConLeche.natName []) :
    WellDenoted M φ σ ρ₀ (ConLeche.charCode e) ∧
      eval M φ σ ρ₀ (ConLeche.charCode e) = charCodeV x := by
  obtain ⟨f0, f1, f2, f3, -⟩ := hx
  exact proj0_ok (proj0_ok (proj0_ok (proj0_ok he f0) f1) f2) f3

/-! ## The statements' pieces -/

namespace OL

/-- `Nat`. -/
def natTy : Expr := .const ConLeche.natName []
/-- `Char`. -/
def charTy : Expr := .const ConLeche.charName []
/-- `String`. -/
def strTy : Expr := .const ConLeche.stringName []
/-- `List.{0} UInt8`. -/
def listU8 : Expr := .app (.const ConLeche.listName [.zero]) (.const ConLeche.uint8Name [])
/-- The character `c`, binder `0`. -/
def c : Expr := .fvar 0 charTy
/-- Its code point `charCode c`. -/
def n : Expr := ConLeche.charCode c
/-- The character list `l`, binder `1`. -/
def l : Expr := .fvar 1 ConLeche.listCharTy
/-- The byte list `t`, binder `2`. -/
def t : Expr := .fvar 2 listU8
/-- `ByteArray.IsValidUTF8 ⟨⟨bs⟩⟩`. -/
def valid (bs : Expr) : Expr :=
  .app (.const ConLeche.byteArrayIsValidUTF8Name []) (ConLeche.byteArrayOfList bs)
/-- `String.ofByteArray ⟨⟨bs⟩⟩ h`. -/
def ofBA (bs h : Expr) : Expr :=
  .app (.app (.const ConLeche.stringOfByteArrayName []) (ConLeche.byteArrayOfList bs)) h
/-- `@Eq String a b`. -/
def eqS (a b : Expr) : Expr :=
  .app (.app (.app (.const eqName [.succ .zero]) strTy) a) b
/-- The proof `h'`, binder `3`. -/
def h' : Expr := .fvar 3 (valid t)
/-- The equation hypothesis, binder `4`. -/
def heq (F : Expr) : Expr := eqS (.app F l) (ofBA t h')
/-- `List.nil.{0} Char`. -/
def nilC : Expr := .app (.const ConLeche.listNilName [.zero]) (.const ConLeche.charName [])
/-- `List.cons.{0} Char c l`. -/
def consC : Expr :=
  .app (.app (.app (.const ConLeche.listConsName [.zero]) (.const ConLeche.charName [])) c) l
/-- The empty list's certificate. -/
def base (F : Expr) : List Expr × Expr :=
  ([valid ConLeche.byteListNil],
   eqS (.app F nilC) (ofBA ConLeche.byteListNil (.fvar 0 (valid ConLeche.byteListNil))))
/-- A code-point range's certificate, its range hypotheses `hyps`, its byte list `bt`. -/
def step (F : Expr) (hyps : List Expr) (bt : Expr) : List Expr × Expr :=
  ([charTy, ConLeche.listCharTy, listU8, valid t, heq F] ++ hyps ++ [valid bt],
   eqS (.app F consC) (ofBA bt (.fvar (5 + hyps.length) (valid bt))))
/-- `Nat.ble a b = true`. -/
def ble (a b : Expr) : Expr :=
  .app (.app (.app (.const eqName [.succ .zero]) (.const ConLeche.boolName []))
    (.app (.app (.const ConLeche.natBleName []) a) b)) (.const ConLeche.boolTrueName [])
/-- `UInt8.ofNat e`. -/
def u (e : Expr) : Expr := .app (.const ConLeche.uint8OfNatName []) e
/-- `(n / d) % m + k`. -/
def lead (d m k : Nat) : Expr :=
  .app (.app (.const ConLeche.natAddName [])
    (.app (.app (.const ConLeche.natModName [])
      (.app (.app (.const ConLeche.natDivName []) n) (.lit (.natVal d))))
      (.lit (.natVal m)))) (.lit (.natVal k))
/-- `n % 64 + 128`. -/
def tail : Expr :=
  .app (.app (.const ConLeche.natAddName [])
    (.app (.app (.const ConLeche.natModName []) n) (.lit (.natVal 64)))) (.lit (.natVal 128))
/-- A list of byte terms in front of `t`. -/
def bytes (bs : List Expr) : Expr := bs.foldr ConLeche.byteListCons t

/-- **The pinned `String.ofList` statements, by their pieces.** -/
theorem stmts_eq (F : Expr) :
    ConLeche.ofListCertStmts F =
      [base F,
       step F [ble n (.lit (.natVal 127))] (bytes [u n]),
       step F [ble (.lit (.natVal 128)) n, ble n (.lit (.natVal 2047))]
         (bytes [u (lead 64 32 192), u tail]),
       step F [ble (.lit (.natVal 2048)) n, ble n (.lit (.natVal 55295))]
         (bytes [u (lead 4096 16 224), u (lead 64 64 128), u tail]),
       step F [ble (.lit (.natVal 57344)) n, ble n (.lit (.natVal 65535))]
         (bytes [u (lead 4096 16 224), u (lead 64 64 128), u tail]),
       step F [ble (.lit (.natVal 65536)) n, ble n (.lit (.natVal 1114111))]
         (bytes [u (lead 262144 8 240), u (lead 4096 64 128), u (lead 64 64 128), u tail])] := by
  rfl

/-- The code point `m` of `Char.ofNat`'s certificates, binder `0`. -/
def m : Expr := .fvar 0 natTy
/-- `charCode (G m) = m`, `Char.ofNat` standing as `G`. -/
def concl (G : Expr) : Expr :=
  .app (.app (.app (.const eqName [.succ .zero]) natTy) (ConLeche.charCode (.app G m))) m

/-- **The pinned `Char.ofNat` statements, by their pieces.** -/
theorem stmtsN_eq (G : Expr) :
    ConLeche.charOfNatCertStmts G =
      [([natTy, ble m (.lit (.natVal 55295))], concl G),
       ([natTy, ble (.lit (.natVal 57344)) m, ble m (.lit (.natVal 1114111))], concl G)] := by
  rfl

end OL

/-- The value of `List.{0} Char`. -/
noncomputable abbrev charListN (M : Name → List Nat → V) : V :=
  SetTheory.app (M ConLeche.listName [0]) (M ConLeche.charName [])

/-- The bytes of the string of a character list. -/
def bytesOf (cs : List Char) : List UInt8 := (String.ofList cs).toUTF8.data.toList

theorem bytesOf_eq (cs : List Char) : bytesOf cs = cs.flatMap String.utf8EncodeChar := by
  simp [bytesOf, String.toUTF8, List.utf8Encode]

theorem bytesOf_cons (c : Char) (cs : List Char) :
    bytesOf (c :: cs) = String.utf8EncodeChar c ++ bytesOf cs := by
  rw [bytesOf_eq, bytesOf_eq, List.flatMap_cons]

/-- **The frame of the `String.ofList` certificates on values**: the UTF-8 certificates' frame,
`Char` and `String` types, `String.ofByteArray` at its pinned type, every string's bytes valid,
the value `f` of `String.ofList` at its pinned type, and a character's code point graded. -/
structure OLFrame (M : Name → List Nat → V) (f : V) : Prop where
  fr : StrFrame M
  charU : M ConLeche.charName [] ∈ˢ (univ 1 : V)
  strU : M ConLeche.stringName [] ∈ˢ (univ 1 : V)
  ofBA : M ConLeche.stringOfByteArrayName [] ∈ˢ
    piV (M ConLeche.byteArrayName []) fun b =>
      piV (SetTheory.app (M ConLeche.byteArrayIsValidUTF8Name []) b) fun _ =>
        M ConLeche.stringName []
  valid : ∀ s : String, (pt : V) ∈ˢ SetTheory.app (M ConLeche.byteArrayIsValidUTF8Name [])
    (ConLeche.byteLitVal M s.toUTF8)
  fMem : f ∈ˢ piV (charListN M) fun _ => M ConLeche.stringName []
  code : ∀ x, x ∈ˢ M ConLeche.charName [] →
    FieldOk 1 x ∧ FieldOk 1 (ConLeche.field 1 x) ∧
      FieldOk 1 (ConLeche.field 1 (ConLeche.field 1 x)) ∧
      FieldOk 1 (ConLeche.field 1 (ConLeche.field 1 (ConLeche.field 1 x))) ∧
      charCodeV x ∈ˢ M ConLeche.natName []

/-- Character values fitting a character list are characters. -/
theorem CharsFit.mem {M : Name → List Nat → V} :
    ∀ {xs : List V} {cs : List Char}, CharsFit M xs cs → ∀ x ∈ xs, x ∈ˢ M ConLeche.charName []
  | [], _, _, _, hx => nomatch hx
  | _ :: _, _ :: _, ⟨⟨h1, _⟩, h2⟩, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h1
    · exact CharsFit.mem h2 x hx
  | _ :: _, [], h, _, _ => nomatch h

namespace OLFrame

variable {M : Name → List Nat → V} {f : V} (o : OLFrame M f) {φ : Name → Nat} {σ : Nat → V}
include o

theorem charListTy : IsTy (charListN M) :=
  IsTy_of_mem_univ (app_mem_piV o.fr.supp.list o.charU)

theorem charListV_mem :
    ∀ xs : List V, (∀ x ∈ xs, x ∈ˢ M ConLeche.charName []) → charListV M xs ∈ˢ charListN M
  | [], _ => app_mem_piV o.fr.supp.nil o.charU
  | x :: xs, hx => by
    have h1 := app_mem_piV o.fr.supp.cons o.charU
    have h2 := app_mem_piV h1 (hx x List.mem_cons_self)
    exact app_mem_piV h2 (charListV_mem xs fun y hy => hx y (List.mem_cons_of_mem _ hy))

theorem charListVOk :
    ∀ xs : List V, (∀ x ∈ xs, x ∈ˢ M ConLeche.charName []) → CharListVOk M xs
  | [], _ => appliesTo_of_mem_piV o.fr.supp.nil (IsTy_univ 1) o.charU
  | x :: xs, hx => by
    have hx' : ∀ y ∈ xs, y ∈ˢ M ConLeche.charName [] := fun y hy =>
      hx y (List.mem_cons_of_mem _ hy)
    have h1 := app_mem_piV o.fr.supp.cons o.charU
    have h2 := app_mem_piV h1 (hx x List.mem_cons_self)
    exact ⟨appliesTo_of_mem_piV o.fr.supp.cons (IsTy_univ 1) o.charU,
      appliesTo_of_mem_piV h1 (IsTy_of_mem_univ o.charU) (hx x List.mem_cons_self),
      charListVOk xs hx', appliesTo_of_mem_piV h2 o.charListTy (o.charListV_mem xs hx')⟩

/-- The valid bytes of a character list's string. -/
theorem validOf (cs : List Char) : (pt : V) ∈ˢ SetTheory.app
    (M ConLeche.byteArrayIsValidUTF8Name []) (baVal M (byteListVal M (bytesOf cs))) := by
  have h := o.valid (String.ofList cs)
  rw [byteLitVal_eq] at h
  exact h

/-- `Char`, graded. -/
theorem charTyOk : WellDenotedTy M φ σ ρ₀ OL.charTy ∧
    eval M φ σ ρ₀ OL.charTy = M ConLeche.charName [] :=
  ⟨⟨by simp [OL.charTy], by simpa [OL.charTy] using IsTy_of_mem_univ o.charU⟩,
    by simp [OL.charTy]⟩

/-- `List.{0} Char`, graded. -/
theorem listCharTyOk : WellDenotedTy M φ σ ρ₀ ConLeche.listCharTy ∧
    eval M φ σ ρ₀ ConLeche.listCharTy = charListN M := by
  have hev : eval M φ σ ρ₀ ConLeche.listCharTy = charListN M := by
    simp [ConLeche.listCharTy, Level.eval]
  refine ⟨⟨?_, by rw [hev]; exact o.charListTy⟩, hev⟩
  simp only [ConLeche.listCharTy, WD_app, WD_const, eval_const, List.map_cons, List.map_nil,
    Level.eval, true_and]
  exact appliesTo_of_mem_piV o.fr.supp.list (IsTy_univ 1) o.charU

/-- `List.{0} UInt8`, graded. -/
theorem listU8Ok : WellDenotedTy M φ σ ρ₀ OL.listU8 ∧
    eval M φ σ ρ₀ OL.listU8 = byteListN M := by
  have hev : eval M φ σ ρ₀ OL.listU8 = byteListN M := by simp [OL.listU8, Level.eval]
  refine ⟨⟨?_, by rw [hev]; exact o.fr.supp.listTy⟩, hev⟩
  simp only [OL.listU8, WD_app, WD_const, eval_const, List.map_cons, List.map_nil,
    Level.eval, true_and]
  exact appliesTo_of_mem_piV o.fr.supp.list (IsTy_univ 1) o.fr.supp.u

/-- `String.ofList` (standing as `F`) applied to a character list. -/
theorem oflApp {F e : Expr} (hF : WellDenoted M φ σ ρ₀ F ∧ eval M φ σ ρ₀ F = f) {v : V}
    (he : WellDenoted M φ σ ρ₀ e ∧ eval M φ σ ρ₀ e = v) (hv : v ∈ˢ charListN M) :
    WellDenoted M φ σ ρ₀ (.app F e) ∧ eval M φ σ ρ₀ (.app F e) = SetTheory.app f v ∧
      SetTheory.app f v ∈ˢ M ConLeche.stringName [] := by
  refine ⟨?_, by simp [hF.2, he.2], app_mem_piV o.fMem hv⟩
  rw [WD_app, hF.2, he.2]
  exact ⟨hF.1, he.1, appliesTo_of_mem_piV o.fMem o.charListTy hv⟩

/-- The empty character list. -/
theorem nilOk : WellDenoted M φ σ ρ₀ OL.nilC ∧ eval M φ σ ρ₀ OL.nilC = charListV M [] := by
  refine ⟨?_, by simp [OL.nilC, charListV, Level.eval]⟩
  simp only [OL.nilC, WD_app, WD_const, eval_const, List.map_cons, List.map_nil, Level.eval,
    true_and]
  exact appliesTo_of_mem_piV o.fr.supp.nil (IsTy_univ 1) o.charU

/-- The code point of the character binder. -/
theorem codeOk (hx : σ 0 ∈ˢ M ConLeche.charName []) :
    WellDenoted M φ σ ρ₀ OL.n ∧ eval M φ σ ρ₀ OL.n = charCodeV (σ 0) :=
  charCode_ok ⟨by simp [OL.c], by simp [OL.c]⟩ (o.code _ hx)

/-- The character binder in front of the list binder. -/
theorem consOk {x : V} {xs : List V} (h0 : σ 0 = x) (h1 : σ 1 = charListV M xs)
    (hx : x ∈ˢ M ConLeche.charName []) (hxs : ∀ y ∈ xs, y ∈ˢ M ConLeche.charName []) :
    WellDenoted M φ σ ρ₀ OL.consC ∧ eval M φ σ ρ₀ OL.consC = charListV M (x :: xs) := by
  have hc1 := app_mem_piV o.fr.supp.cons o.charU
  have hc2 := app_mem_piV hc1 hx
  refine ⟨?_, by simp [OL.consC, OL.c, OL.l, charListV, Level.eval, h0, h1]⟩
  rw [OL.consC, WD_app, WD_app, WD_app]
  refine ⟨⟨⟨by simp, by simp, ?_⟩, by simp [OL.c], ?_⟩, by simp [OL.l], ?_⟩
  · simpa [Level.eval] using appliesTo_of_mem_piV o.fr.supp.cons (IsTy_univ 1) o.charU
  · simpa [Level.eval, OL.c, h0] using appliesTo_of_mem_piV hc1 (IsTy_of_mem_univ o.charU) hx
  · simpa [Level.eval, OL.c, OL.l, h0, h1] using
      appliesTo_of_mem_piV hc2 o.charListTy (o.charListV_mem xs hxs)

/-- `String.ofByteArray ⟨⟨bs⟩⟩ h` at a literal byte list and a proof valued the point. -/
theorem ofBAOk {bs h : Expr} {zs : List UInt8}
    (hbs : WellDenoted M φ σ ρ₀ bs ∧ eval M φ σ ρ₀ bs = byteListVal M zs)
    (hh : WellDenoted M φ σ ρ₀ h ∧ eval M φ σ ρ₀ h = pt)
    (hv : (pt : V) ∈ˢ SetTheory.app (M ConLeche.byteArrayIsValidUTF8Name [])
      (baVal M (byteListVal M zs))) :
    WellDenoted M φ σ ρ₀ (OL.ofBA bs h) ∧
      eval M φ σ ρ₀ (OL.ofBA bs h) = SetTheory.app (SetTheory.app
        (M ConLeche.stringOfByteArrayName []) (baVal M (byteListVal M zs))) pt ∧
      SetTheory.app (SetTheory.app (M ConLeche.stringOfByteArrayName [])
        (baVal M (byteListVal M zs))) pt ∈ˢ M ConLeche.stringName [] := by
  have hlm := byteListVal_mem o.fr.supp o.fr.ofNat zs
  have ha1 := app_mem_piV o.fr.supp.amk o.fr.supp.u
  have ha2 := app_mem_piV ha1 hlm
  have hba := app_mem_piV o.fr.supp.bmk ha2
  have hO1 := app_mem_piV o.ofBA hba
  have hVT : IsTy (SetTheory.app (M ConLeche.byteArrayIsValidUTF8Name [])
      (baVal M (byteListVal M zs))) := IsTy_of_mem_univ (app_mem_piV o.fr.validHead hba)
  refine ⟨?_, by simp [OL.ofBA, ConLeche.byteArrayOfList, Level.eval, hbs.2, hh.2],
    app_mem_piV hO1 hv⟩
  simp only [OL.ofBA, ConLeche.byteArrayOfList, WD_app, WD_const, eval_const, eval_app,
    List.map_cons, List.map_nil, Level.eval, true_and, hbs.2, hh.2]
  exact ⟨⟨⟨⟨appliesTo_of_mem_piV o.fr.supp.amk (IsTy_univ 1) o.fr.supp.u, hbs.1,
    appliesTo_of_mem_piV ha1 o.fr.supp.listTy hlm⟩,
    appliesTo_of_mem_piV o.fr.supp.bmk o.fr.supp.arrTy ha2⟩,
    appliesTo_of_mem_piV o.ofBA o.fr.supp.baTy hba⟩, hh.1,
    appliesTo_of_mem_piV hO1 hVT hv⟩

/-- **An equation of `String` values**, graded: a type, the equality of the two sides. -/
theorem eqSOk {a b : Expr} {x y : V}
    (ha : WellDenoted M φ σ ρ₀ a ∧ eval M φ σ ρ₀ a = x)
    (hb : WellDenoted M φ σ ρ₀ b ∧ eval M φ σ ρ₀ b = y)
    (hx : x ∈ˢ M ConLeche.stringName []) (hy : y ∈ˢ M ConLeche.stringName []) :
    WellDenotedTy M φ σ ρ₀ (OL.eqS a b) ∧ eval M φ σ ρ₀ (OL.eqS a b) = eqv x y := by
  obtain ⟨hlaw, hsp⟩ := o.fr.eqLaw _ _ _ o.strU hx hy
  have hev : eval M φ σ ρ₀ (OL.eqS a b) = eqv x y := by
    simp only [OL.eqS, OL.strTy, eval_app, eval_const, List.map_cons, List.map_nil, Level.eval,
      ha.2, hb.2]
    exact hlaw
  refine ⟨⟨?_, by rw [hev]; exact IsTy_eqv _ _⟩, hev⟩
  rw [show OL.eqS a b = Expr.mkAppN (.const eqName [.succ .zero]) [OL.strTy, a, b] from rfl,
    WD_mkAppN_iff]
  refine ⟨by simp, ?_, ?_⟩
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · simp [OL.strTy]
    · exact ha.1
    · exact hb.1
  · simpa [OL.strTy, Level.eval, ha.2, hb.2] using hsp

end OLFrame

/-! ## The fragment of the range hypotheses and the byte terms -/

/-- Applications, projections, constants, numerals, and the binders `ok` admits at their
(closed) types. -/
def olFrag (ok : Nat → Expr → Bool) : Expr → Bool
  | .app f a => olFrag ok f && olFrag ok a
  | .proj _ _ e => olFrag ok e
  | .const _ _ => true
  | .lit (.natVal _) => true
  | .fvar i ty => ok i ty
  | _ => false

/-- **The fragment's syntax**: scoped above the binders `ok` admits, no bound variable, its
leaves those binders wherever a telescope has them. -/
theorem olFrag_syn {ok : Nat → Expr → Bool} {tys : List Expr} {d : Nat}
    (hok : ∀ i ty, ok i ty = true →
      i < d ∧ ty.hasFvar = false ∧ ∃ h : i < tys.length, tys[i] = ty) :
    ∀ e : Expr, olFrag ok e = true →
      Expr.WScoped d e ∧ e.looseBVarsBounded 0 = true ∧ LeavesIn tys e
  | .app f a, h => by
    simp only [olFrag, Bool.and_eq_true] at h
    obtain ⟨wf, bf, lf⟩ := olFrag_syn hok f h.1
    obtain ⟨wa, ba, la⟩ := olFrag_syn hok a h.2
    exact ⟨by simp only [Expr.WScoped]; exact ⟨wf, wa⟩,
      by simp only [Expr.looseBVarsBounded, Bool.and_eq_true]; exact ⟨bf, ba⟩, lf.app la⟩
  | .proj _ _ e, h => by
    simp only [olFrag] at h
    obtain ⟨w, b, le⟩ := olFrag_syn hok e h
    exact ⟨by simp only [Expr.WScoped]; exact w, by simpa [Expr.looseBVarsBounded] using b,
      le.proj⟩
  | .const _ _, _ => ⟨by simp [Expr.WScoped], rfl, .const⟩
  | .lit (.natVal _), _ => ⟨by simp [Expr.WScoped], rfl, .lit⟩
  | .fvar i ty, h => by
    simp only [olFrag] at h
    obtain ⟨hid, hty, hi, he⟩ := hok i ty h
    exact ⟨by simp only [Expr.WScoped]; exact ⟨hid, Expr.WScoped.of_not_hasFvar hty⟩, rfl,
      .fvar hi he (.closed hty)⟩
  | .bvar _, h | .sort _, h | .lam _ _, h | .forallE _ _, h | .letE _ _ _, h
  | .lit (.strVal _), h | .lit (.byteArrayVal _), h => by simp [olFrag] at h

/-- The binders of `String.ofList`'s range certificates the fragment reads: `c` and `t`. -/
def olOk (i : Nat) (ty : Expr) : Bool := (i == 0 && ty == OL.charTy) || (i == 2 && ty == OL.listU8)

/-- The valuation of a range certificate's binders: `c` at the character, `l` at the tail's
characters, `t` at the tail's bytes, the point in the proof and hypothesis slots. -/
noncomputable def olσ (M : Name → List Nat → V) (x : V) (xs : List V) (cs : List Char) :
    Nat → V :=
  fun i => if i = 0 then x else if i = 1 then charListV M xs
    else if i = 2 then byteListVal M (bytesOf cs) else pt

/-! ## One certificate, on values -/

namespace OLFrame

variable {M : Name → List Nat → V} {f : V} (o : OLFrame M f) {φ : Name → Nat}
include o

/-- **The empty list's certificate, on values**: `String.ofList []` is the empty string. -/
theorem baseValue (hwf : EnvWF env) (hinf : InferClaimV env M φ) (hde : DefEqClaimV env M φ)
    {F proof : Expr} (hFf : F.hasFvar = false) (hFb : F.looseBVarsBounded 0 = true)
    (hF : ∀ σ : Nat → V, WellDenoted M φ σ ρ₀ F ∧ eval M φ σ ρ₀ F = f)
    (hfacts : ConLeche.TeleCertFacts .verified env (OL.base F) proof) :
    SetTheory.app f (charListV M []) = SetTheory.app (SetTheory.app
      (M ConLeche.stringOfByteArrayName []) (baVal M (byteListVal M (bytesOf [])))) pt := by
  let σ : Nat → V := fun _ => pt
  have hb0 : bytesOf [] = [] := by rw [bytesOf_eq]; rfl
  obtain ⟨wd, ev, uu⟩ := o.fr.valid (φ := φ) (σ := σ) o.fr.nil
  have hY : SynTele (OL.base F).1 := by
    intro k hk
    obtain rfl : k = 0 := by simp [OL.base] at hk; omega
    exact ⟨Expr.WScoped.of_not_hasFvar rfl, rfl, .closed rfl⟩
  have hS : SemTele M φ σ (OL.base F).1 := by
    intro k hk
    obtain rfl : k = 0 := by simp [OL.base] at hk; omega
    refine ⟨?_, wd, ?_⟩
    · show (pt : V) ∈ˢ eval M φ σ ρ₀ (OL.valid ConLeche.byteListNil)
      rw [OL.valid, ev, ← hb0]; exact o.validOf []
    · show IsTy (eval M φ σ ρ₀ (OL.valid ConLeche.byteListNil))
      rw [OL.valid, ev]; exact IsTy_of_mem_univ uu
  have hn := o.oflApp (σ := σ) (hF σ) o.nilOk (o.charListV_mem [] fun _ h => nomatch h)
  have hv0 : (pt : V) ∈ˢ SetTheory.app (M ConLeche.byteArrayIsValidUTF8Name [])
      (baVal M (byteListVal M [])) := by rw [← hb0]; exact o.validOf []
  have hO := o.ofBAOk (φ := φ) (σ := σ) (bs := ConLeche.byteListNil)
    (h := .fvar 0 (OL.valid ConLeche.byteListNil)) (zs := []) o.fr.nil
    ⟨by simp, by simp [σ]⟩ hv0
  obtain ⟨hE, hev⟩ := o.eqSOk ⟨hn.1, hn.2.1⟩ ⟨hO.1, hO.2.1⟩ hn.2.2 hO.2.2
  obtain ⟨w, hw⟩ := teleCertValue hwf hinf hde hfacts hY hS
    (by simp [OL.eqS, OL.strTy, OL.nilC, OL.ofBA, OL.valid, ConLeche.byteArrayOfList,
      ConLeche.byteListNil, Expr.WScoped, Expr.WScoped.of_not_hasFvar hFf])
    (by simp [OL.eqS, OL.strTy, OL.nilC, OL.ofBA, OL.valid, ConLeche.byteArrayOfList,
      ConLeche.byteListNil, Expr.looseBVarsBounded, hFb])
    (.app (.app (.app .const .const) (.app (.closed hFf) (.closed rfl)))
      (.app (.closed rfl) (.fvar (by simp) rfl (.closed rfl)))) hE
  rw [hev] at hw
  rw [hb0]
  exact eq_of_mem_eqv hw

/-- **A range certificate, on values**: at the valuation `olσ` (`c` the character, `l` the
tail's characters, `t` the tail's bytes), with the range hypotheses fired and the bytes `bt`
computed to `zs`, the tail's equation (the induction hypothesis) gives the extended list's. -/
theorem stepValue (hwf : EnvWF env) (hinf : InferClaimV env M φ) (hde : DefEqClaimV env M φ)
    {F proof : Expr} (hFf : F.hasFvar = false) (hFb : F.looseBVarsBounded 0 = true)
    (hF : ∀ σ : Nat → V, WellDenoted M φ σ ρ₀ F ∧ eval M φ σ ρ₀ F = f)
    {hyps : List Expr} {bt : Expr} (hhyps : ∀ h ∈ hyps, olFrag olOk h = true)
    (hbtF : olFrag olOk bt = true) {x : V} {xs : List V} (cs : List Char) {zs : List UInt8}
    (hx : x ∈ˢ M ConLeche.charName []) (hxs : ∀ y ∈ xs, y ∈ˢ M ConLeche.charName [])
    (hsem : ∀ h ∈ hyps, WellDenotedTy M φ (olσ M x xs cs) ρ₀ h ∧
      (pt : V) ∈ˢ eval M φ (olσ M x xs cs) ρ₀ h)
    (hbt : WellDenoted M φ (olσ M x xs cs) ρ₀ bt ∧
      eval M φ (olσ M x xs cs) ρ₀ bt = byteListVal M zs)
    (hzs : (pt : V) ∈ˢ SetTheory.app (M ConLeche.byteArrayIsValidUTF8Name [])
      (baVal M (byteListVal M zs)))
    (ih : SetTheory.app f (charListV M xs) = SetTheory.app (SetTheory.app
      (M ConLeche.stringOfByteArrayName []) (baVal M (byteListVal M (bytesOf cs)))) pt)
    (hfacts : ConLeche.TeleCertFacts .verified env (OL.step F hyps bt) proof) :
    SetTheory.app f (charListV M (x :: xs)) = SetTheory.app (SetTheory.app
      (M ConLeche.stringOfByteArrayName []) (baVal M (byteListVal M zs))) pt := by
  let σ := olσ M x xs cs
  let A : List Expr := [OL.charTy, ConLeche.listCharTy, OL.listU8, OL.valid OL.t, OL.heq F]
  have hbt' : WellDenoted M φ σ ρ₀ bt ∧ eval M φ σ ρ₀ bt = byteListVal M zs := hbt
  have hσ0 : σ 0 = x := rfl
  have hσ1 : σ 1 = charListV M xs := rfl
  have hσ2 : σ 2 = byteListVal M (bytesOf cs) := rfl
  have hσpt : ∀ i, 3 ≤ i → σ i = pt := fun i hi => by
    simp [σ, olσ, show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega]
  have hFw : ∀ d, Expr.WScoped d F := fun _ => Expr.WScoped.of_not_hasFvar hFf
  -- the fixed binders' syntax
  have hokA : ∀ B : List Expr, ∀ d, 3 ≤ d → ∀ i ty, olOk i ty = true →
      i < d ∧ ty.hasFvar = false ∧ ∃ h : i < (A ++ B).length, (A ++ B)[i] = ty := by
    intro B d hd i ty h
    simp only [olOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by omega, rfl, by simp [A], by simp [A]⟩
    · exact ⟨by omega, rfl, by simp [A], by simp [A]⟩
  have hYA : SynTele A := by
    intro k hk
    have hk5 : k < 5 := by simpa [A] using hk
    rcases k with _ | _ | _ | _ | _ | k
    · exact ⟨Expr.WScoped.of_not_hasFvar rfl, rfl, .closed rfl⟩
    · exact ⟨Expr.WScoped.of_not_hasFvar rfl, rfl, .closed rfl⟩
    · exact ⟨Expr.WScoped.of_not_hasFvar rfl, rfl, .closed rfl⟩
    · refine ⟨by simp [A, OL.valid, OL.t, OL.listU8, ConLeche.byteArrayOfList, Expr.WScoped],
        rfl, ?_⟩
      exact .app .const (.app .const (.app (.app .const .const)
        (.fvar (by simp [A]) rfl (.closed rfl))))
    · refine ⟨by simp [A, OL.heq, OL.eqS, OL.strTy, OL.l, OL.ofBA, OL.t, OL.h', OL.valid,
          OL.listU8, ConLeche.byteArrayOfList, ConLeche.listCharTy, Expr.WScoped, hFw],
        by simp [A, OL.heq, OL.eqS, OL.strTy, OL.l, OL.ofBA, OL.t, OL.h', OL.valid,
          OL.listU8, ConLeche.byteArrayOfList, ConLeche.listCharTy, Expr.looseBVarsBounded, hFb],
        ?_⟩
      have ht : LeavesIn A OL.t := .fvar (by simp [A]) rfl (.closed rfl)
      exact .app (.app (.app .const .const) (.app (.closed hFf)
          (.fvar (by simp [A]) rfl (.closed rfl))))
        (.app (.app .const (.app .const (.app (.app .const .const) ht)))
          (.fvar (by simp [A]) rfl (.app .const (.app .const (.app (.app .const .const) ht)))))
    · omega
  -- the fixed binders' values
  have hl : WellDenoted M φ σ ρ₀ OL.l ∧ eval M φ σ ρ₀ OL.l = charListV M xs :=
    ⟨by simp [OL.l], by simp [OL.l, hσ1]⟩
  have ht : WellDenoted M φ σ ρ₀ OL.t ∧ eval M φ σ ρ₀ OL.t = byteListVal M (bytesOf cs) :=
    ⟨by simp [OL.t], by simp [OL.t, hσ2]⟩
  obtain ⟨wdT, evT, uT⟩ := o.fr.valid ht
  have hx' := o.oflApp (hF σ) hl (o.charListV_mem xs hxs)
  have hy := o.ofBAOk (φ := φ) (σ := σ) (h := OL.h') ht
    ⟨by simp [OL.h'], by simp [OL.h', hσpt 3 (Nat.le_refl _)]⟩ (o.validOf cs)
  obtain ⟨hEq, hevEq⟩ := o.eqSOk ⟨hx'.1, hx'.2.1⟩ ⟨hy.1, hy.2.1⟩ hx'.2.2 hy.2.2
  have hSA : SemTele M φ σ A := by
    intro k hk
    have hk5 : k < 5 := by simpa [A] using hk
    rcases k with _ | _ | _ | _ | _ | k
    · obtain ⟨h1, h2⟩ := o.charTyOk (φ := φ) (σ := σ)
      refine ⟨?_, h1⟩
      show σ 0 ∈ˢ eval M φ σ ρ₀ OL.charTy
      rw [h2, hσ0]; exact hx
    · obtain ⟨h1, h2⟩ := o.listCharTyOk (φ := φ) (σ := σ)
      refine ⟨?_, h1⟩
      show σ 1 ∈ˢ eval M φ σ ρ₀ ConLeche.listCharTy
      rw [h2, hσ1]; exact o.charListV_mem xs hxs
    · obtain ⟨h1, h2⟩ := o.listU8Ok (φ := φ) (σ := σ)
      refine ⟨?_, h1⟩
      show σ 2 ∈ˢ eval M φ σ ρ₀ OL.listU8
      rw [h2, hσ2]; exact byteListVal_mem o.fr.supp o.fr.ofNat _
    · refine ⟨?_, wdT, ?_⟩
      · show σ 3 ∈ˢ eval M φ σ ρ₀ (OL.valid OL.t)
        rw [OL.valid, evT, hσpt 3 (Nat.le_refl _)]; exact o.validOf cs
      · show IsTy (eval M φ σ ρ₀ (OL.valid OL.t))
        rw [OL.valid, evT]; exact IsTy_of_mem_univ uT
    · refine ⟨?_, hEq⟩
      show σ 4 ∈ˢ eval M φ σ ρ₀ (OL.heq F)
      rw [OL.heq, hevEq, hσpt 4 (by omega), ih]; exact pt_mem_eqv_self _
    · omega
  -- the hypotheses and the last binder
  have hY : SynTele (OL.step F hyps bt).1 := by
    refine SynTele.append (SynTele.append hYA fun j hj => ?_) fun j hj => ?_
    · obtain ⟨w, b, li⟩ := olFrag_syn
        (hokA hyps (A.length + j) (by simp only [A, List.length_cons, List.length_nil]; omega))
        _ (hhyps _ (List.getElem_mem hj))
      exact ⟨w, b, li⟩
    · have hj0 : j = 0 := by simpa using hj
      subst hj0
      obtain ⟨w, b, li⟩ := olFrag_syn (tys := A ++ hyps ++ [OL.valid bt])
        (d := (A ++ hyps).length) (fun i ty h => by
          rw [List.append_assoc]
          exact hokA _ _ (by simp [A]) i ty h) bt hbtF
      refine ⟨?_, by simp [OL.valid, ConLeche.byteArrayOfList, Expr.looseBVarsBounded, b], ?_⟩
      · simp only [List.getElem_cons_zero, OL.valid, ConLeche.byteArrayOfList, Expr.WScoped,
          true_and, and_true, Nat.add_zero]
        exact w
      · exact .app .const (.app .const (.app (.app .const .const) li))
  have hS : SemTele M φ σ (OL.step F hyps bt).1 := by
    refine SemTele.append (SemTele.append hSA fun j hj => ?_) fun j hj => ?_
    · obtain ⟨hT, hp⟩ := hsem _ (List.getElem_mem hj)
      exact ⟨by rw [hσpt _ (by simp only [List.length_cons, List.length_nil]; omega)]; exact hp,
        hT⟩
    · have hj0 : j = 0 := by simpa using hj
      subst hj0
      obtain ⟨wdB, evB, uB⟩ := o.fr.valid hbt'
      refine ⟨?_, wdB, ?_⟩
      · show σ _ ∈ˢ eval M φ σ ρ₀ (OL.valid bt)
        rw [hσpt _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega),
          show eval M φ σ ρ₀ (OL.valid bt) = _ from evB]
        exact hzs
      · show IsTy (eval M φ σ ρ₀ (OL.valid bt))
        rw [show eval M φ σ ρ₀ (OL.valid bt) = _ from evB]; exact IsTy_of_mem_univ uB
  -- the conclusion
  have hlen : (OL.step F hyps bt).1.length = 6 + hyps.length := by
    simp [OL.step]; omega
  have hstep : (OL.step F hyps bt).1 = A ++ hyps ++ [OL.valid bt] := rfl
  have hlast : (OL.step F hyps bt).1[5 + hyps.length]'(by rw [hlen]; omega) =
      OL.valid bt := by
    simp only [hstep]
    rw [List.getElem_append_right
      (by simp only [A, List.length_append, List.length_cons, List.length_nil]; omega)]
    simp [A]
  obtain ⟨wB, bB, lB⟩ := olFrag_syn (tys := (OL.step F hyps bt).1) (d := 3)
    (fun i ty h => by rw [hstep, List.append_assoc]; exact hokA _ 3 (Nat.le_refl _) i ty h)
    bt hbtF
  have hcons := o.consOk (σ := σ) (φ := φ) hσ0 hσ1 hx hxs
  have hx'' := o.oflApp (hF σ) hcons (o.charListV_mem (x :: xs) fun y hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx
    · exact hxs y hy)
  have hy' := o.ofBAOk (φ := φ) (σ := σ) (h := .fvar (5 + hyps.length) (OL.valid bt)) hbt'
    ⟨by simp, by simp [hσpt _ (by omega : 3 ≤ 5 + hyps.length)]⟩ hzs
  obtain ⟨hE, hev⟩ := o.eqSOk ⟨hx''.1, hx''.2.1⟩ ⟨hy'.1, hy'.2.1⟩ hx''.2.2 hy'.2.2
  have hWv : ∀ d, 3 ≤ d → Expr.WScoped d (OL.valid bt) := fun d hd => by
    simp only [OL.valid, ConLeche.byteArrayOfList, Expr.WScoped, true_and, and_true]
    exact wB.mono hd
  obtain ⟨w, hw⟩ := teleCertValue hwf hinf hde hfacts hY hS
    (by
      simp only [List.length_append, List.length_cons, List.length_nil]
      simp only [OL.eqS, OL.strTy, OL.consC, OL.c, OL.l, OL.charTy, OL.ofBA,
        ConLeche.byteArrayOfList, ConLeche.listCharTy, Expr.WScoped, true_and, and_true, hFw]
      refine ⟨⟨by omega, by omega⟩, wB.mono (by omega), by omega, hWv _ (by omega)⟩)
    (by simp [OL.eqS, OL.strTy, OL.consC, OL.c, OL.l, OL.ofBA, OL.valid,
      ConLeche.byteArrayOfList, Expr.looseBVarsBounded, hFb, bB])
    (.app (.app (.app .const .const) (.app (.closed hFf)
        (.app (.app (.app .const .const) (.fvar (by simp <;> omega) (by simp) (.closed rfl)))
          (.fvar (by simp <;> omega) (by simp) (.closed rfl)))))
      (.app (.app .const (.app .const (.app (.app .const .const) lB)))
        (.fvar (by simp <;> omega) hlast (.app .const (.app .const (.app (.app .const .const)
          lB))))))
    hE
  rw [hev] at hw
  exact eq_of_mem_eqv hw

/-- **Every fitting list's equation**: an induction over the characters, the empty list's
certificate, then per character the certificate of its code point's range at `olσ`. -/
theorem chain (hwf : EnvWF env) (hinf : InferClaimV env M φ) (hde : DefEqClaimV env M φ)
    {F : Expr} (hFf : F.hasFvar = false) (hFb : F.looseBVarsBounded 0 = true)
    (hF : ∀ σ : Nat → V, WellDenoted M φ σ ρ₀ F ∧ eval M φ σ ρ₀ F = f)
    {p0 p1 p2 p3 p4 p5 : Expr}
    (f0 : ConLeche.TeleCertFacts .verified env (OL.base F) p0)
    (f1 : ConLeche.TeleCertFacts .verified env
      (OL.step F [OL.ble OL.n (.lit (.natVal 127))] (OL.bytes [OL.u OL.n])) p1)
    (f2 : ConLeche.TeleCertFacts .verified env
      (OL.step F [OL.ble (.lit (.natVal 128)) OL.n, OL.ble OL.n (.lit (.natVal 2047))]
        (OL.bytes [OL.u (OL.lead 64 32 192), OL.u OL.tail])) p2)
    (f3 : ConLeche.TeleCertFacts .verified env
      (OL.step F [OL.ble (.lit (.natVal 2048)) OL.n, OL.ble OL.n (.lit (.natVal 55295))]
        (OL.bytes [OL.u (OL.lead 4096 16 224), OL.u (OL.lead 64 64 128), OL.u OL.tail])) p3)
    (f4 : ConLeche.TeleCertFacts .verified env
      (OL.step F [OL.ble (.lit (.natVal 57344)) OL.n, OL.ble OL.n (.lit (.natVal 65535))]
        (OL.bytes [OL.u (OL.lead 4096 16 224), OL.u (OL.lead 64 64 128), OL.u OL.tail])) p4)
    (f5 : ConLeche.TeleCertFacts .verified env
      (OL.step F [OL.ble (.lit (.natVal 65536)) OL.n, OL.ble OL.n (.lit (.natVal 1114111))]
        (OL.bytes [OL.u (OL.lead 262144 8 240), OL.u (OL.lead 4096 64 128),
          OL.u (OL.lead 64 64 128), OL.u OL.tail])) p5) :
    ∀ (cs : List Char) (xs : List V), CharsFit M xs cs →
      SetTheory.app f (charListV M xs) = SetTheory.app (SetTheory.app
        (M ConLeche.stringOfByteArrayName []) (baVal M (byteListVal M (bytesOf cs)))) pt := by
  intro cs
  induction cs with
  | nil =>
    intro xs hfit
    cases xs with
    | nil => exact o.baseValue hwf hinf hde hFf hFb hF f0
    | cons _ _ => exact nomatch hfit
  | cons c cs ih =>
    intro xs hfit
    cases xs with
    | nil => exact nomatch hfit
    | cons x xs =>
    obtain ⟨⟨hxm, hxc⟩, hrest⟩ := hfit
    have hxs := hrest.mem
    have ih := ih xs hrest
    have hlt : c.toNat < 0xd800 ∨ (0xdfff < c.toNat ∧ c.toNat < 0x110000) := c.valid
    have hvz := o.validOf (c :: cs)
    rw [bytesOf_cons, Utf8Cert.enc] at hvz ⊢
    have hx : WellDenoted M φ (olσ M x xs cs) ρ₀ OL.n ∧
        eval M φ (olσ M x xs cs) ρ₀ OL.n = natLitVal M c.toNat := by
      have h := o.codeOk (φ := φ) (σ := olσ M x xs cs) (by simpa [olσ] using hxm)
      rw [show olσ M x xs cs 0 = x by simp [olσ], hxc] at h
      exact h
    have ht : WellDenoted M φ (olσ M x xs cs) ρ₀ OL.t ∧
        eval M φ (olσ M x xs cs) ρ₀ OL.t = byteListVal M (bytesOf cs) :=
      ⟨by simp [OL.t], by simp [OL.t, olσ]⟩
    by_cases h1 : c.toNat ≤ 0x7f
    · simp only [h1, ↓reduceIte] at hvz ⊢
      exact o.stepValue hwf hinf hde hFf hFb hF (by decide) (by decide) cs hxm hxs
        (by
          simp only [List.mem_singleton]
          rintro h rfl
          exact o.fr.hyp h1 hx (o.fr.lit 127))
        (o.fr.cons (by omega) hx ht) hvz ih f1
    simp only [h1, ↓reduceIte] at hvz ⊢
    by_cases h2 : c.toNat ≤ 0x7ff
    · simp only [h2, ↓reduceIte] at hvz ⊢
      exact o.stepValue hwf hinf hde hFf hFb hF (by decide) (by decide) cs hxm hxs
        (by
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro h (rfl | rfl)
          · exact o.fr.hyp (by omega) (o.fr.lit 128) hx
          · exact o.fr.hyp h2 hx (o.fr.lit 2047))
        (o.fr.cons (by omega) (o.fr.lead hx 64 32 192) (o.fr.cons (by omega) (o.fr.tail hx) ht))
        hvz ih f2
    simp only [h2, ↓reduceIte] at hvz ⊢
    by_cases h3 : c.toNat ≤ 0xffff
    · simp only [h3, ↓reduceIte] at hvz ⊢
      by_cases h4 : c.toNat ≤ 55295
      · exact o.stepValue hwf hinf hde hFf hFb hF (by decide) (by decide) cs hxm hxs
          (by
            simp only [List.mem_cons, List.not_mem_nil, or_false]
            rintro h (rfl | rfl)
            · exact o.fr.hyp (by omega) (o.fr.lit 2048) hx
            · exact o.fr.hyp h4 hx (o.fr.lit 55295))
          (o.fr.cons (by omega) (o.fr.lead hx 4096 16 224) (o.fr.cons (by omega)
            (o.fr.lead hx 64 64 128) (o.fr.cons (by omega) (o.fr.tail hx) ht)))
          hvz ih f3
      · exact o.stepValue hwf hinf hde hFf hFb hF (by decide) (by decide) cs hxm hxs
          (by
            simp only [List.mem_cons, List.not_mem_nil, or_false]
            rintro h (rfl | rfl)
            · exact o.fr.hyp (by omega) (o.fr.lit 57344) hx
            · exact o.fr.hyp (by omega) hx (o.fr.lit 65535))
          (o.fr.cons (by omega) (o.fr.lead hx 4096 16 224) (o.fr.cons (by omega)
            (o.fr.lead hx 64 64 128) (o.fr.cons (by omega) (o.fr.tail hx) ht)))
          hvz ih f4
    simp only [h3, ↓reduceIte] at hvz ⊢
    exact o.stepValue hwf hinf hde hFf hFb hF (by decide) (by decide) cs hxm hxs
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro h (rfl | rfl)
        · exact o.fr.hyp (by omega) (o.fr.lit 65536) hx
        · exact o.fr.hyp (by omega) hx (o.fr.lit 1114111))
      (o.fr.cons (by omega) (o.fr.lead hx 262144 8 240) (o.fr.cons (by omega)
        (o.fr.lead hx 4096 64 128) (o.fr.cons (by omega) (o.fr.lead hx 64 64 128)
        (o.fr.cons (by omega) (o.fr.tail hx) ht))))
      hvz ih f5

end OLFrame

/-! ## `Char.ofNat`'s certificates, on values -/

/-- **The frame of the `Char.ofNat` certificates on values**: the `Nat.ble` hypotheses' frame,
`Nat` a type of `Sort 1`, the value `g` of `Char.ofNat` at its pinned type, and a character's
code point graded. -/
structure CNFrame (M : Name → List Nat → V) (g : V) : Prop where
  fr : BleFrame M
  natU : M ConLeche.natName [] ∈ˢ (univ 1 : V)
  gMem : g ∈ˢ piV (natN M) fun _ => M ConLeche.charName []
  code : ∀ x, x ∈ˢ M ConLeche.charName [] →
    FieldOk 1 x ∧ FieldOk 1 (ConLeche.field 1 x) ∧
      FieldOk 1 (ConLeche.field 1 (ConLeche.field 1 x)) ∧
      FieldOk 1 (ConLeche.field 1 (ConLeche.field 1 (ConLeche.field 1 x))) ∧
      charCodeV x ∈ˢ M ConLeche.natName []

/-- The binder of `Char.ofNat`'s certificates the hypotheses read: `m`. -/
def cnOk (i : Nat) (ty : Expr) : Bool := i == 0 && ty == OL.natTy

/-- **One `Char.ofNat` certificate, on values**: at the code point `k` (binder `m`), with the
range hypotheses fired, `Char.ofNat k` (valued through `G`) has the code point `k`. -/
theorem CNFrame.certValue {M : Name → List Nat → V} {g : V} (o : CNFrame M g) {φ : Name → Nat}
    (hwf : EnvWF env) (hinf : InferClaimV env M φ) (hde : DefEqClaimV env M φ)
    {G proof : Expr} (hGf : G.hasFvar = false) (hGb : G.looseBVarsBounded 0 = true)
    (hG : ∀ σ : Nat → V, WellDenoted M φ σ ρ₀ G ∧ eval M φ σ ρ₀ G = g)
    {hyps : List Expr} (hhyps : ∀ h ∈ hyps, olFrag cnOk h = true) (k : Nat)
    (hsem : ∀ h ∈ hyps,
      WellDenotedTy M φ (fun i => if i = 0 then natLitVal M k else pt) ρ₀ h ∧
      (pt : V) ∈ˢ eval M φ (fun i => if i = 0 then natLitVal M k else pt) ρ₀ h)
    (hfacts : ConLeche.TeleCertFacts .verified env (OL.natTy :: hyps, OL.concl G) proof) :
    charCodeV (SetTheory.app g (natLitVal M k)) = natLitVal M k := by
  let σ : Nat → V := fun i => if i = 0 then natLitVal M k else pt
  have hkm := o.fr.natMem k
  have hok : ∀ d, 1 ≤ d → ∀ i ty, cnOk i ty = true →
      i < d ∧ ty.hasFvar = false ∧ ∃ h : i < (OL.natTy :: hyps).length,
        (OL.natTy :: hyps)[i] = ty := by
    intro d hd i ty h
    simp only [cnOk, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨by omega, rfl, by simp, by simp⟩
  have hY : SynTele (OL.natTy :: hyps) := by
    intro j hj
    rcases j with _ | j
    · exact ⟨Expr.WScoped.of_not_hasFvar rfl, rfl, .closed rfl⟩
    · have hj' : j < hyps.length := by simpa using hj
      exact olFrag_syn (hok (j + 1) (by omega)) _ (hhyps _ (by simp))
  have hS : SemTele M φ σ (OL.natTy :: hyps) := by
    intro j hj
    rcases j with _ | j
    · exact ⟨by simpa [σ, OL.natTy] using hkm, by simp [OL.natTy],
        by simpa [OL.natTy] using o.fr.natTy⟩
    · have hj' : j < hyps.length := by simpa using hj
      obtain ⟨hT, hp⟩ := hsem _ (List.getElem_mem hj')
      exact ⟨by simpa [σ] using hp, by simpa using hT⟩
  -- the conclusion
  have hm : WellDenoted M φ σ ρ₀ OL.m ∧ eval M φ σ ρ₀ OL.m = natLitVal M k :=
    ⟨by simp [OL.m], by simp [OL.m, σ]⟩
  have hgm := app_mem_piV o.gMem hkm
  have happ : WellDenoted M φ σ ρ₀ (.app G OL.m) ∧
      eval M φ σ ρ₀ (.app G OL.m) = SetTheory.app g (natLitVal M k) := by
    refine ⟨?_, by simp [(hG σ).2, hm.2]⟩
    rw [WD_app, (hG σ).2, hm.2]
    exact ⟨(hG σ).1, hm.1, appliesTo_of_mem_piV o.gMem o.fr.natTy hkm⟩
  have hch := o.code _ hgm
  have hcc := charCode_ok happ hch
  obtain ⟨hlaw, hsp⟩ := o.fr.eqLaw _ _ _ o.natU hch.2.2.2.2 hkm
  have hev : eval M φ σ ρ₀ (OL.concl G) =
      eqv (charCodeV (SetTheory.app g (natLitVal M k))) (natLitVal M k) := by
    simp only [OL.concl, OL.natTy, eval_app, eval_const, List.map_cons, List.map_nil, Level.eval,
      hcc.2, hm.2]
    exact hlaw
  have hE : WellDenotedTy M φ σ ρ₀ (OL.concl G) := by
    refine ⟨?_, by rw [hev]; exact IsTy_eqv _ _⟩
    rw [show OL.concl G = Expr.mkAppN (.const eqName [.succ .zero])
        [OL.natTy, ConLeche.charCode (.app G OL.m), OL.m] from rfl, WD_mkAppN_iff]
    refine ⟨by simp, ?_, ?_⟩
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · simp [OL.natTy]
      · exact hcc.1
      · exact hm.1
    · simpa [OL.natTy, Level.eval, hcc.2, hm.2] using hsp
  have hGw : ∀ d, Expr.WScoped d G := fun _ => Expr.WScoped.of_not_hasFvar hGf
  obtain ⟨w, hw⟩ := teleCertValue hwf hinf hde hfacts hY hS
    (by simp [OL.concl, OL.natTy, OL.m, ConLeche.charCode, Expr.WScoped, hGw])
    (by simp [OL.concl, OL.natTy, OL.m, ConLeche.charCode, Expr.looseBVarsBounded, hGb])
    (.app (.app (.app .const .const) (.proj (.proj (.proj (.proj
        (.app (.closed hGf) (.fvar (by simp) rfl (.closed rfl))))))))
      (.fvar (by simp) rfl (.closed rfl))) hE
  rw [hev] at hw
  exact eq_of_mem_eqv hw

/-! ## The establishment -/

/-- **A gate name's value in the certificates**: the declared value, closed, valued the grown
model's constant at every valuation, that value in the stored type `T`. -/
theorem gateTermS (m : EnvModel V env) {cv : ConstantVal} {value : Expr}
    {hint : ReducibilityHint} {M' : Name → List Nat → V}
    (hvf : value.hasFvar = false)
    (hvwd : ∀ φ, WellDenoted m.M φ σ₀ ρ₀ value)
    (hvmem : ∀ φ, eval m.M φ σ₀ ρ₀ value ∈ˢ eval m.M φ σ₀ ρ₀ cv.type)
    (hval : cv.levelParams = [] → ∀ φ, M' cv.name [] = eval m.M φ σ₀ ρ₀ value)
    {T : Expr} {cvn : ConstantVal} {vn : Expr} {hn : ReducibilityHint}
    (hf : (env.consC (defnC cv value hint)).find? cv.name = some (.defnInfo cvn vn hn))
    (hlp : cvn.levelParams = []) (hT : cvn.type = T) :
    (∀ σ : Nat → V, WellDenoted m.M (fun _ => 0) σ ρ₀ value ∧
        eval m.M (fun _ => 0) σ ρ₀ value = M' cv.name []) ∧
      M' cv.name [] ∈ˢ eval m.M (fun _ => 0) σ₀ ρ₀ T := by
  have hs : (env.consC (defnC cv value hint)).find? cv.name = some (defnC cv value hint) :=
    ConLeche.Env.find?_cons_self _ _
  have he := Option.some.inj (hs.symm.trans hf)
  injection he with hcv
  have hlp' : cv.levelParams = [] := by rw [← hlp, ← hcv]
  have hT' : cv.type = T := by rw [← hT, ← hcv]
  refine ⟨fun σ => ⟨(WD_fvar_irrel hvf σ₀ σ ρ₀).mp (hvwd _),
    (eval_fvar_irrel hvf σ σ₀ ρ₀).trans (hval hlp' _).symm⟩, ?_⟩
  rw [hval hlp' (fun _ => 0), ← hT']
  exact hvmem _

/-- What `String.ofList`'s and `Char.ofNat`'s certificates need stores their footprints, in the
environment before the definition (`ofListEnvOk_footprint`, `String`'s from the string
literal's law). -/
theorem ofListFootS (m : EnvModel V env) {E₂ : Env} {c : Name}
    (hc : ConLeche.ofListGateNames.contains c = true) (h : ConLeche.ofListEnvOk env E₂ c = true) :
    ∀ d ∈ ConLeche.ofListFootprint c, (env.find? d).isSome = true := by
  have hfp := ConLeche.Cached.ofListEnvOk_footprint (fun htab d hd => by
    obtain ⟨hstr, hV, -⟩ := m.laws.str_law htab
    obtain ⟨hb, -, hOB⟩ := ConLeche.strLitStored_iff.mp hstr
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
      ConLeche.byteLitStored_iff.mp hb
    simp only [ConLeche.strFootprint, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl
    all_goals first | assumption | skip
    revert hV; cases env.find? ConLeche.byteArrayIsValidUTF8Name <;>
      simp [ConLeche.isValidUTF8TyOk]) h hc
  exact fun d hd => hfp d (ofListFoot_pin hc hd)

/-- `Char`'s value is a type of `Sort 1`, from its pinned type. -/
theorem charU_of (m : EnvModel V env) (h : ConLeche.charTyOk (env.find? ConLeche.charName) = true) :
    m.M ConLeche.charName [] ∈ˢ (univ 1 : V) := by
  obtain ⟨ciC, hfC⟩ : ∃ ci, env.find? ConLeche.charName = some ci := by
    revert h; cases env.find? ConLeche.charName <;> simp [ConLeche.charTyOk]
  rw [hfC] at h
  simp only [ConLeche.charTyOk, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
  have hCm := (m.const_ty _ ciC hfC [] (by simp [h.1])).2
  rw [h.2] at hCm
  simpa [Level.eval] using hCm

/-- **`String.ofList`'s law at its definition** (task #662): its certificates, checked in the
environment before it with `String.ofList` replaced by its value (`StringOfListRun`), chained
over the characters (`OLFrame.chain`); in the grown model `String.ofList` is its value
(`hval`), and the other names keep the prefix model's values. -/
theorem strOfListLawS_install (m : EnvModel V env) (hoff : OffBase env m.M)
    {cv : ConstantVal} {value : Expr} {hint : ReducibilityHint} {M' : Name → List Nat → V}
    (hcn : cv.name = ConLeche.stringOfListName) (hfresh : env.find? cv.name = none)
    (hrun : ConLeche.Semantics.StringOfListRun env (env.consC (defnC cv value hint)) value)
    (hvf : value.hasFvar = false) (hvb : value.looseBVarsBounded 0 = true)
    (hvwd : ∀ φ, WellDenoted m.M φ σ₀ ρ₀ value)
    (hvmem : ∀ φ, eval m.M φ σ₀ ρ₀ value ∈ˢ eval m.M φ σ₀ ρ₀ cv.type)
    (hag : AgreeOn env m.M M')
    (hval : cv.levelParams = [] → ∀ φ, M' cv.name [] = eval m.M φ σ₀ ρ₀ value) :
    StrOfListLaw (env.consC (defnC cv value hint)) M' := by
  intro hO₂
  obtain ⟨hgE, ps, -, hchk⟩ := hrun
  have hfp := ofListFootS m (c := ConLeche.stringOfListName) (by decide) hgE
  have hkeep : ∀ d, (env.find? d).isSome = true →
      ((env.consC (defnC cv value hint)).find? d).isSome = true := fun d hd => by
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hd
    rw [(EnvExtS.consC (c₀ := defnC cv value hint) m.wf hfresh).find d ci hci]; rfl
  refine ⟨fun d hd => hkeep d (hfp d hd), ?_⟩
  unfold ConLeche.ofListEnvOk at hgE
  simp only [Bool.and_eq_true, ↓reduceIte] at hgE
  obtain ⟨⟨hCt, hTw⟩, ⟨-, ht⟩, hgS⟩ := hgE
  obtain ⟨hstr, -, hvalid⟩ := m.laws.str_law ht
  obtain ⟨-, hSs, hOBs⟩ := ConLeche.strLitStored_iff.mp hstr
  -- the gate record
  obtain ⟨cvO, vO, hiO, hfO⟩ : ∃ cvO vO hiO, (env.consC (defnC cv value hint)).find?
      ConLeche.stringOfListName = some (.defnInfo cvO vO hiO) := by
    revert hO₂
    cases (env.consC (defnC cv value hint)).find? ConLeche.stringOfListName with
    | none => simp [ConLeche.stringOfListOk]
    | some ci => cases ci <;> simp [ConLeche.stringOfListOk]
  rw [hfO] at hO₂
  simp only [ConLeche.stringOfListOk, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hO₂
  obtain ⟨hlpO, htyO⟩ := hO₂
  rw [← hcn] at hfO
  obtain ⟨hF, hfm⟩ := gateTermS m hvf hvwd hvmem hval hfO hlpO htyO
  simp only [ConLeche.listCharTy, eval_forallE, eval_app, eval_const, List.map_cons,
    List.map_nil, Level.eval] at hfm
  -- `String`, `String.ofByteArray`
  obtain ⟨ciS, hfS⟩ := Option.isSome_iff_exists.mp hSs
  obtain ⟨ciB, hfB⟩ := Option.isSome_iff_exists.mp hOBs
  have s₁ := m.wf.shapes _ (ConLeche.Env.find?_mem hfS)
  have s₂ := m.wf.shapes _ (ConLeche.Env.find?_mem hfB)
  simp (decide := true) only [ConLeche.litShapeOk, ConLeche.Env.find?_name hfS, ↓reduceIte] at s₁
  simp (decide := true) only [ConLeche.litShapeOk, ConLeche.Env.find?_name hfB,
    ↓reduceIte] at s₂
  obtain ⟨hlpS, hTS⟩ := ConLeche.stringTyOk_inv s₁
  obtain ⟨hlpB, hTB⟩ := ConLeche.stringOfByteArrayTyOk_inv s₂
  have hSm := (m.const_ty _ ciS hfS [] (by simp [hlpS])).2
  have hBm := (m.const_ty _ ciB hfB [] (by simp [hlpB])).2
  rw [hTS] at hSm
  rw [hTB] at hBm
  simp only [eval_sort, eval_forallE, eval_app, eval_const, eval_bvar, Level.eval, List.map_nil,
    push] at hSm hBm
  have hCU := charU_of m hCt
  have o : OLFrame m.M (M' cv.name []) :=
    { fr := strFrame_of m hgS
      charU := hCU
      strU := hSm
      ofBA := hBm
      valid := hvalid
      fMem := hfm
      code := fun _ hx =>
        charCode_chain (m.laws.tower_ok fun _ => 0) hTw (IsTy_of_mem_univ hCU).ne_pt hx }
  -- the certificates
  have hruns := ConLeche.checkTeleCerts_inv hchk
  rw [OL.stmts_eq] at hruns
  generalize ps.ofListProofs.map (Expr.substConstAll ConLeche.stringOfListName value) = prs
    at hruns
  cases hruns with | cons f0 r => cases r with | cons f1 r => cases r with | cons f2 r =>
    cases r with | cons f3 r => cases r with | cons f4 r => cases r with | cons f5 r =>
  have key := o.chain m.wf (inferClaimV m hoff _) (defEqClaimV m hoff _) hvf hvb hF
    f0 f1 f2 f3 f4 f5
  -- the body, at the prefix model, moved to the grown one
  have hbody : StrOfListBody m.M (M' cv.name []) := by
    intro s xs hfit
    have hxs := hfit.mem
    refine ⟨o.charListVOk xs hxs,
      appliesTo_of_mem_piV o.fMem o.charListTy (o.charListV_mem xs hxs), ?_⟩
    rw [key _ xs hfit, strLitVal_eq, byteLitVal_eq]
    simp [bytesOf]
  rw [← hcn]
  exact hbody.agree hfp hag

/-- **`Char.ofNat`'s law at its definition** (task #662): its two certificates, checked in the
environment before it with `Char.ofNat` replaced by its value (`CharOfNatRun`), at every valid
code point; in the grown model `Char.ofNat` is its value (`hval`). -/
theorem charOfNatLawS_install (m : EnvModel V env) (hoff : OffBase env m.M)
    {cv : ConstantVal} {value : Expr} {hint : ReducibilityHint} {M' : Name → List Nat → V}
    (hcn : cv.name = ConLeche.charOfNatName) (hfresh : env.find? cv.name = none)
    (hrun : ConLeche.Semantics.CharOfNatRun env (env.consC (defnC cv value hint)) value)
    (hvf : value.hasFvar = false) (hvb : value.looseBVarsBounded 0 = true)
    (hvwd : ∀ φ, WellDenoted m.M φ σ₀ ρ₀ value)
    (hvmem : ∀ φ, eval m.M φ σ₀ ρ₀ value ∈ˢ eval m.M φ σ₀ ρ₀ cv.type)
    (hag : AgreeOn env m.M M')
    (hval : cv.levelParams = [] → ∀ φ, M' cv.name [] = eval m.M φ σ₀ ρ₀ value) :
    CharOfNatLaw (env.consC (defnC cv value hint)) M' := by
  intro hN₂
  obtain ⟨hgE, ps, -, hchk⟩ := hrun
  have hfp := ofListFootS m (c := ConLeche.charOfNatName) (by decide) hgE
  have hkeep : ∀ d, (env.find? d).isSome = true →
      ((env.consC (defnC cv value hint)).find? d).isSome = true := fun d hd => by
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hd
    rw [(EnvExtS.consC (c₀ := defnC cv value hint) m.wf hfresh).find d ci hci]; rfl
  refine ⟨fun d hd => hkeep d (hfp d hd), ?_⟩
  unfold ConLeche.ofListEnvOk at hgE
  have hne : ConLeche.charOfNatName ≠ ConLeche.stringOfListName := by decide
  simp only [Bool.and_eq_true, hne, ↓reduceIte] at hgE
  obtain ⟨⟨hCt, hTw⟩, -, hgN⟩ := hgE
  unfold ConLeche.charOfNatEnvGuard at hgN
  simp only [Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true] at hgN
  obtain ⟨hs, hBle, hEq, hBo, -⟩ := hgN
  -- the gate record
  obtain ⟨cvN, vN, hiN, hfN⟩ : ∃ cvN vN hiN, (env.consC (defnC cv value hint)).find?
      ConLeche.charOfNatName = some (.defnInfo cvN vN hiN) := by
    revert hN₂
    cases (env.consC (defnC cv value hint)).find? ConLeche.charOfNatName with
    | none => simp [ConLeche.charOfNatOk]
    | some ci => cases ci <;> simp [ConLeche.charOfNatOk]
  rw [hfN] at hN₂
  simp only [ConLeche.charOfNatOk, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hN₂
  obtain ⟨hlpN, htyN⟩ := hN₂
  rw [← hcn] at hfN
  obtain ⟨hG, hgm⟩ := gateTermS m hvf hvwd hvmem hval hfN hlpN htyN
  simp only [eval_forallE, eval_const, List.map_nil] at hgm
  -- the frame
  have hct : ∀ n ci, env.find? n = some ci → ConstTy m.M ci := fun _ _ hf => m.constTyS hf
  obtain ⟨ciB, hfB⟩ := Option.isSome_iff_exists.mp hBle
  have hc : ConLeche.natBleName ∈ ConLeche.natOpNames ∨
      ConLeche.natBleName ∈ ConLeche.natDivModNames := .inl (by decide)
  obtain ⟨-, hpins⟩ := natOpGuardS m hc hfB
  obtain ⟨_, hfc, hlpc⟩ := ConLeche.natOpDepsOk_inv hpins _ (ConLeche.mem_natOpDeps_self hc)
  rw [hfB] at hfc
  obtain rfl := Option.some.inj hfc
  have hpinB := ConLeche.natOpTyPinned_of_deps hc hpins hfB
  have hmemB := (m.const_ty _ ciB hfB [] (by rw [hlpc]; rfl)).2
  obtain ⟨codB, htyB, hcodB⟩ := ConLeche.Semantics.natOpTyPinned_binaryE (by decide) hpinB
  obtain ⟨rfl, ciBo, hfBo, hlpBo, htyBo⟩ := ConLeche.Semantics.natOpCod_ble hcodB
  rw [htyB, hlpc] at hmemB
  obtain ⟨ciE, hfE, hlE⟩ := m.laws.basis_pinned.eqStored hEq
  have hnh := m.laws.nat_heads hs
  obtain ⟨cvNat, capsN, -, -, -, -, -, -, -, -, hfNat, -, -, hlpNat, -, -, hTNat, -, -⟩ :=
    ConLeche.natLitSupported_inv hs
  have hCU := charU_of m hCt
  have o : CNFrame m.M (M' cv.name []) :=
    { fr :=
        { natTy := hnh.2.2
          zero := hnh.1
          succ := hnh.2.1
          bleHead := by simpa using hmemB
          boolU := by
            have h := (m.const_ty _ ciBo hfBo [] (by rw [hlpBo]; rfl)).2
            rw [htyBo] at h
            simpa [Level.eval] using h
          ble := natOpS_ble m.laws.nat_ops m.laws.nat_heads hfB
          eqLaw := fun A a b hA ha hb => m.laws.eq_law ciE _ hfE hlE 1 A a b hA ha hb }
      natU := by
        have h := (m.const_ty _ _ hfNat [] (by simp [ConstantInfo.toConstantVal, hlpNat])).2
        simpa [ConstantInfo.toConstantVal, hTNat, Level.eval] using h
      gMem := hgm
      code := fun _ hx =>
        charCode_chain (m.laws.tower_ok fun _ => 0) hTw (IsTy_of_mem_univ hCU).ne_pt hx }
  -- the certificates
  have hruns := ConLeche.checkTeleCerts_inv hchk
  rw [OL.stmtsN_eq] at hruns
  generalize ps.charOfNatProofs.map (Expr.substConstAll ConLeche.charOfNatName value) = prs
    at hruns
  cases hruns with | cons f0 r => cases r with | cons f1 r =>
  have hinf : InferClaimV env m.M (fun _ => 0) := inferClaimV m hoff _
  have hde : DefEqClaimV env m.M (fun _ => 0) := defEqClaimV m hoff _
  have hfr := o.fr
  -- the body, at the prefix model, moved to the grown one
  have hbody : CharOfNatBody m.M (M' cv.name []) := by
    intro k hk
    have hkm := hfr.natMem k
    have hmk : WellDenoted m.M (fun _ => 0) (fun i => if i = 0 then natLitVal m.M k else pt) ρ₀
        OL.m ∧ eval m.M (fun _ => 0) (fun i => if i = 0 then natLitVal m.M k else pt) ρ₀ OL.m =
        natLitVal m.M k := ⟨by simp [OL.m], by simp [OL.m]⟩
    have hcode : charCodeV (SetTheory.app (M' cv.name []) (natLitVal m.M k)) =
        natLitVal m.M k := by
      by_cases h1 : k ≤ 55295
      · exact o.certValue m.wf hinf hde hvf hvb hG (by decide) k
          (by
            simp only [List.mem_singleton]
            rintro h rfl
            exact hfr.hyp h1 hmk (hfr.lit 55295)) f0
      · exact o.certValue m.wf hinf hde hvf hvb hG (by decide) k
          (by
            simp only [List.mem_cons, List.not_mem_nil, or_false]
            rintro h (rfl | rfl)
            · exact hfr.hyp (by omega) (hfr.lit 57344) hmk
            · exact hfr.hyp (by omega) hmk (hfr.lit 1114111)) f1
    exact ⟨(natLit_facts hfr.zero hfr.succ hfr.natTy k).1,
      appliesTo_of_mem_piV o.gMem hfr.natTy hkm, app_mem_piV o.gMem hkm, hcode⟩
  rw [← hcn]
  exact hbody.agree hfp hag

end ConLeche.Model
