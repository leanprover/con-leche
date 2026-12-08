module

public import ConLeche.Model.StrCert
public import ConLeche.Model.Harvest
import ConLeche.Model.Utf8Chain
public import ConLeche.Verify.StrCertInv
import ConLeche.Verify.InferLeaves

public section

/-!
# The old string-literal rule's law, from the `String.ofList` certificates (task #662)

The rule `Red.strOfList` reduces a string literal to `String.ofList [Char.ofNat c₁, …]`
(`strLitOfList`); the model law `OfListLaw` says that this application means the literal.  The
checker checks six certificates at the definition that turns `ofListOn` on (`OfListRun`), in the
environment before it, the declared constant replaced by its value: `String.ofList []` is the
empty string's `String.ofByteArray`, and `String.ofList (Char.ofNat n :: l)` puts one code
point's UTF-8 bytes in front of `String.ofList l`'s, for the five code-point ranges.  As for the
UTF-8 certificates (`Model/StrCert.lean`), a certificate's two runs make its conclusion's value
inhabited at a valuation of its binders (`teleCertValue`); the conclusion is an equation of
`String` values.  An induction over the characters chains them: the equation hypothesis is the
induction hypothesis, the proof binders are the point (the string literal's law `StrLaw` puts it
in `ByteArray.IsValidUTF8` of every string's bytes).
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

/-! ## The statements' pieces -/

namespace OL

/-- `Nat`. -/
def natTy : Expr := .const ConLeche.natName []
/-- `String`. -/
def strTy : Expr := .const ConLeche.stringName []
/-- `List.{0} UInt8`. -/
def listU8 : Expr := .app (.const ConLeche.listName [.zero]) (.const ConLeche.uint8Name [])
/-- The code point `n`, binder `0`. -/
def n : Expr := .fvar 0 natTy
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
/-- `List.cons.{0} Char (Char.ofNat n) l`, `Char.ofNat` standing as `G`. -/
def consC (G : Expr) : Expr :=
  .app (.app (.app (.const ConLeche.listConsName [.zero]) (.const ConLeche.charName []))
    (.app G n)) l
/-- The empty list's certificate. -/
def base (F : Expr) : List Expr × Expr :=
  ([valid ConLeche.byteListNil],
   eqS (.app F nilC) (ofBA ConLeche.byteListNil (.fvar 0 (valid ConLeche.byteListNil))))
/-- A code-point range's certificate, its range hypotheses `hyps`, its byte list `bt`. -/
def step (F G : Expr) (hyps : List Expr) (bt : Expr) : List Expr × Expr :=
  ([natTy, ConLeche.listCharTy, listU8, valid t, heq F] ++ hyps ++ [valid bt],
   eqS (.app F (consC G)) (ofBA bt (.fvar (5 + hyps.length) (valid bt))))
/-- `Nat.ble a b = true`. -/
def ble (a b : Expr) : Expr :=
  .app (.app (.app (.const eqName [.succ .zero]) (.const ConLeche.boolName []))
    (.app (.app (.const ConLeche.natBleName []) a) b)) (.const ConLeche.boolTrueName [])
/-- `UInt8.ofNat e`. -/
def u (e : Expr) : Expr := .app (.const ConLeche.uint8OfNatName []) e
/-- `(e / d) % m + k`. -/
def lead (d m k : Nat) : Expr :=
  .app (.app (.const ConLeche.natAddName [])
    (.app (.app (.const ConLeche.natModName [])
      (.app (.app (.const ConLeche.natDivName []) n) (.lit (.natVal d))))
      (.lit (.natVal m)))) (.lit (.natVal k))
/-- `e % 64 + 128`. -/
def tail : Expr :=
  .app (.app (.const ConLeche.natAddName [])
    (.app (.app (.const ConLeche.natModName []) n) (.lit (.natVal 64)))) (.lit (.natVal 128))
/-- A list of byte terms in front of `t`. -/
def bytes (bs : List Expr) : Expr := bs.foldr ConLeche.byteListCons t

/-- **The pinned statements, by their pieces.** -/
theorem stmts_eq (F G : Expr) :
    ConLeche.ofListCertStmts F G =
      [base F,
       step F G [ble n (.lit (.natVal 127))] (bytes [u n]),
       step F G [ble (.lit (.natVal 128)) n, ble n (.lit (.natVal 2047))]
         (bytes [u (lead 64 32 192), u tail]),
       step F G [ble (.lit (.natVal 2048)) n, ble n (.lit (.natVal 55295))]
         (bytes [u (lead 4096 16 224), u (lead 64 64 128), u tail]),
       step F G [ble (.lit (.natVal 57344)) n, ble n (.lit (.natVal 65535))]
         (bytes [u (lead 4096 16 224), u (lead 64 64 128), u tail]),
       step F G [ble (.lit (.natVal 65536)) n, ble n (.lit (.natVal 1114111))]
         (bytes [u (lead 262144 8 240), u (lead 4096 64 128), u (lead 64 64 128), u tail])] := by
  rfl

end OL

/-- The value of `List.{0} Char`. -/
noncomputable abbrev charListN (M : Name → List Nat → V) : V :=
  SetTheory.app (M ConLeche.listName [0]) (M ConLeche.charName [])

/-- A character list's value, `Char.ofNat` valued `g`. -/
noncomputable def clv (M : Name → List Nat → V) (g : V) (cs : List Char) : V :=
  cs.foldr (init := SetTheory.app (M ConLeche.listNilName [0]) (M ConLeche.charName []))
    fun c acc =>
      SetTheory.app (SetTheory.app (SetTheory.app (M ConLeche.listConsName [0])
        (M ConLeche.charName [])) (SetTheory.app g (natLitVal M c.toNat))) acc

/-- The bytes of the string of a character list. -/
def bytesOf (cs : List Char) : List UInt8 := (String.ofList cs).toUTF8.data.toList

theorem bytesOf_eq (cs : List Char) : bytesOf cs = cs.flatMap String.utf8EncodeChar := by
  simp [bytesOf, String.toUTF8, List.utf8Encode]

theorem bytesOf_cons (c : Char) (cs : List Char) :
    bytesOf (c :: cs) = String.utf8EncodeChar c ++ bytesOf cs := by
  rw [bytesOf_eq, bytesOf_eq, List.flatMap_cons]

/-- **The frame of the `String.ofList` certificates on values**: the UTF-8 certificates' frame,
`Char` and `String` types, `String.ofByteArray` at its pinned type, every string's bytes valid,
and the values `f` of `String.ofList` and `g` of `Char.ofNat` at their pinned types. -/
structure OLFrame (M : Name → List Nat → V) (f g : V) : Prop where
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
  gMem : g ∈ˢ piV (natN M) fun _ => M ConLeche.charName []

namespace OLFrame

variable {M : Name → List Nat → V} {f g : V} (o : OLFrame M f g) {φ : Name → Nat} {σ : Nat → V}
include o

theorem charListTy : IsTy (charListN M) :=
  IsTy_of_mem_univ (app_mem_piV o.fr.supp.list o.charU)

theorem clv_mem : ∀ cs : List Char, clv M g cs ∈ˢ charListN M
  | [] => app_mem_piV o.fr.supp.nil o.charU
  | c :: cs => by
    have h1 := app_mem_piV o.fr.supp.cons o.charU
    have h2 := app_mem_piV h1 (app_mem_piV o.gMem (o.fr.natMem c.toNat))
    exact app_mem_piV h2 (clv_mem cs)

/-- The valid bytes of a character list's string. -/
theorem validOf (cs : List Char) : (pt : V) ∈ˢ SetTheory.app
    (M ConLeche.byteArrayIsValidUTF8Name []) (baVal M (byteListVal M (bytesOf cs))) := by
  have h := o.valid (String.ofList cs)
  rw [byteLitVal_eq] at h
  exact h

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
theorem nilOk : WellDenoted M φ σ ρ₀ OL.nilC ∧ eval M φ σ ρ₀ OL.nilC = clv M g [] := by
  refine ⟨?_, by simp [OL.nilC, clv, Level.eval]⟩
  simp only [OL.nilC, WD_app, WD_const, eval_const, List.map_cons, List.map_nil, Level.eval,
    true_and]
  exact appliesTo_of_mem_piV o.fr.supp.nil (IsTy_univ 1) o.charU

/-- One character in front of a character list, `Char.ofNat` standing as `G`. -/
theorem consOk {G : Expr} (hG : WellDenoted M φ σ ρ₀ G ∧ eval M φ σ ρ₀ G = g) (c : Char)
    (cs : List Char) (h0 : σ 0 = natLitVal M c.toNat) (h1 : σ 1 = clv M g cs) :
    WellDenoted M φ σ ρ₀ (OL.consC G) ∧ eval M φ σ ρ₀ (OL.consC G) = clv M g (c :: cs) := by
  have hc1 := app_mem_piV o.fr.supp.cons o.charU
  have hgm := app_mem_piV o.gMem (o.fr.natMem c.toNat)
  have hc2 := app_mem_piV hc1 hgm
  refine ⟨?_, by simp [OL.consC, OL.n, OL.l, clv, Level.eval, hG.2, h0, h1]⟩
  rw [OL.consC, WD_app, WD_app, WD_app, WD_app]
  refine ⟨⟨⟨by simp, by simp, ?_⟩, ⟨hG.1, by simp [OL.n], ?_⟩, ?_⟩, by simp [OL.l], ?_⟩
  · simpa [Level.eval] using appliesTo_of_mem_piV o.fr.supp.cons (IsTy_univ 1) o.charU
  · simpa [OL.n, hG.2, h0] using
      appliesTo_of_mem_piV o.gMem o.fr.supp.natTy (o.fr.natMem c.toNat)
  · simpa [Level.eval, OL.n, hG.2, h0] using
      appliesTo_of_mem_piV hc1 (IsTy_of_mem_univ o.charU) hgm
  · simpa [Level.eval, OL.n, OL.l, hG.2, h0, h1] using
      appliesTo_of_mem_piV hc2 o.charListTy (o.clv_mem cs)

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

/-- Applications, constants, numerals, and the binders `n` and `t` at their types. -/
def olFrag : Expr → Bool
  | .app f a => olFrag f && olFrag a
  | .const _ _ => true
  | .lit (.natVal _) => true
  | .fvar i ty => (i == 0 && ty == OL.natTy) || (i == 2 && ty == OL.listU8)
  | _ => false

/-- **The fragment's syntax**: scoped above the binder `t`, no bound variable, its leaves `n`
and `t` wherever a telescope has them. -/
theorem olFrag_syn {tys : List Expr} (h0 : ∃ h : 0 < tys.length, tys[0] = OL.natTy)
    (h2 : ∃ h : 2 < tys.length, tys[2] = OL.listU8) :
    ∀ e : Expr, olFrag e = true →
      Expr.WScoped 3 e ∧ e.looseBVarsBounded 0 = true ∧ LeavesIn tys e
  | .app f a, h => by
    simp only [olFrag, Bool.and_eq_true] at h
    obtain ⟨wf, bf, lf⟩ := olFrag_syn h0 h2 f h.1
    obtain ⟨wa, ba, la⟩ := olFrag_syn h0 h2 a h.2
    exact ⟨by simp only [Expr.WScoped]; exact ⟨wf, wa⟩,
      by simp only [Expr.looseBVarsBounded, Bool.and_eq_true]; exact ⟨bf, ba⟩, lf.app la⟩
  | .const _ _, _ => ⟨by simp [Expr.WScoped], rfl, .const⟩
  | .lit (.natVal _), _ => ⟨by simp [Expr.WScoped], rfl, .lit⟩
  | .fvar i ty, h => by
    simp only [olFrag, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨hi, he⟩ := h0
      exact ⟨by simp [Expr.WScoped, OL.natTy], rfl, .fvar hi he (.closed rfl)⟩
    · obtain ⟨hi, he⟩ := h2
      exact ⟨by simp [Expr.WScoped, OL.listU8], rfl, .fvar hi he (.closed rfl)⟩
  | .bvar _, h | .sort _, h | .lam _ _, h | .forallE _ _, h | .letE _ _ _, h
  | .lit (.strVal _), h | .lit (.byteArrayVal _), h | .proj _ _ _, h => by simp [olFrag] at h

/-- The valuation of a range certificate's binders: `n` at the code point, `l` at the tail's
characters, `t` at the tail's bytes, the point in the proof and hypothesis slots. -/
noncomputable def olσ (M : Name → List Nat → V) (g : V) (c : Char) (cs : List Char) :
    Nat → V :=
  fun i => if i = 0 then natLitVal M c.toNat else if i = 1 then clv M g cs
    else if i = 2 then byteListVal M (bytesOf cs) else pt

/-! ## One certificate, on values -/

namespace OLFrame

variable {M : Name → List Nat → V} {f g : V} (o : OLFrame M f g) {φ : Name → Nat}
include o

/-- **The empty list's certificate, on values**: `String.ofList []` is the empty string. -/
theorem baseValue (hwf : EnvWF env) (hinf : InferClaimV env M φ) (hde : DefEqClaimV env M φ)
    {F proof : Expr} (hFf : F.hasFvar = false) (hFb : F.looseBVarsBounded 0 = true)
    (hF : ∀ σ : Nat → V, WellDenoted M φ σ ρ₀ F ∧ eval M φ σ ρ₀ F = f)
    (hfacts : ConLeche.TeleCertFacts .verified env (OL.base F) proof) :
    SetTheory.app f (clv M g []) = SetTheory.app (SetTheory.app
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
  have hn := o.oflApp (σ := σ) (hF σ) o.nilOk (o.clv_mem [])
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

/-- **A range certificate, on values**: at the valuation `olσ` (`n` the code point, `l` the
tail's characters, `t` the tail's bytes), with the range hypotheses fired and the bytes `bt`
computed to `zs`, the tail's equation (the induction hypothesis) gives the extended list's. -/
theorem stepValue (hwf : EnvWF env) (hinf : InferClaimV env M φ) (hde : DefEqClaimV env M φ)
    {F G proof : Expr} (hFf : F.hasFvar = false) (hFb : F.looseBVarsBounded 0 = true)
    (hF : ∀ σ : Nat → V, WellDenoted M φ σ ρ₀ F ∧ eval M φ σ ρ₀ F = f)
    (hGf : G.hasFvar = false) (hGb : G.looseBVarsBounded 0 = true)
    (hG : ∀ σ : Nat → V, WellDenoted M φ σ ρ₀ G ∧ eval M φ σ ρ₀ G = g)
    {hyps : List Expr} {bt : Expr} (hhyps : ∀ h ∈ hyps, olFrag h = true)
    (hbtF : olFrag bt = true) (c : Char) (cs : List Char) {zs : List UInt8}
    (hsem : ∀ h ∈ hyps, WellDenotedTy M φ (olσ M g c cs) ρ₀ h ∧
      (pt : V) ∈ˢ eval M φ (olσ M g c cs) ρ₀ h)
    (hbt : WellDenoted M φ (olσ M g c cs) ρ₀ bt ∧
      eval M φ (olσ M g c cs) ρ₀ bt = byteListVal M zs)
    (hzs : (pt : V) ∈ˢ SetTheory.app (M ConLeche.byteArrayIsValidUTF8Name [])
      (baVal M (byteListVal M zs)))
    (ih : SetTheory.app f (clv M g cs) = SetTheory.app (SetTheory.app
      (M ConLeche.stringOfByteArrayName []) (baVal M (byteListVal M (bytesOf cs)))) pt)
    (hfacts : ConLeche.TeleCertFacts .verified env (OL.step F G hyps bt) proof) :
    SetTheory.app f (clv M g (c :: cs)) = SetTheory.app (SetTheory.app
      (M ConLeche.stringOfByteArrayName []) (baVal M (byteListVal M zs))) pt := by
  let σ := olσ M g c cs
  let A : List Expr := [OL.natTy, ConLeche.listCharTy, OL.listU8, OL.valid OL.t, OL.heq F]
  have hbt' : WellDenoted M φ σ ρ₀ bt ∧ eval M φ σ ρ₀ bt = byteListVal M zs := hbt
  have hσ0 : σ 0 = natLitVal M c.toNat := rfl
  have hσ1 : σ 1 = clv M g cs := rfl
  have hσ2 : σ 2 = byteListVal M (bytesOf cs) := rfl
  have hσpt : ∀ i, 3 ≤ i → σ i = pt := fun i hi => by
    simp [σ, olσ, show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega]
  have hFw : ∀ d, Expr.WScoped d F := fun _ => Expr.WScoped.of_not_hasFvar hFf
  have hGw : ∀ d, Expr.WScoped d G := fun _ => Expr.WScoped.of_not_hasFvar hGf
  -- the fixed binders' syntax
  have hA0 : ∀ B : List Expr, ∃ h : 0 < (A ++ B).length, (A ++ B)[0] = OL.natTy :=
    fun B => ⟨by simp [A], by simp [A]⟩
  have hA2 : ∀ B : List Expr, ∃ h : 2 < (A ++ B).length, (A ++ B)[2] = OL.listU8 :=
    fun B => ⟨by simp [A], by simp [A]⟩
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
  have hl : WellDenoted M φ σ ρ₀ OL.l ∧ eval M φ σ ρ₀ OL.l = clv M g cs :=
    ⟨by simp [OL.l], by simp [OL.l, hσ1]⟩
  have ht : WellDenoted M φ σ ρ₀ OL.t ∧ eval M φ σ ρ₀ OL.t = byteListVal M (bytesOf cs) :=
    ⟨by simp [OL.t], by simp [OL.t, hσ2]⟩
  obtain ⟨wdT, evT, uT⟩ := o.fr.valid ht
  have hx := o.oflApp (hF σ) hl (o.clv_mem cs)
  have hy := o.ofBAOk (φ := φ) (σ := σ) (h := OL.h') ht
    ⟨by simp [OL.h'], by simp [OL.h', hσpt 3 (Nat.le_refl _)]⟩ (o.validOf cs)
  obtain ⟨hEq, hevEq⟩ := o.eqSOk ⟨hx.1, hx.2.1⟩ ⟨hy.1, hy.2.1⟩ hx.2.2 hy.2.2
  have hSA : SemTele M φ σ A := by
    intro k hk
    have hk5 : k < 5 := by simpa [A] using hk
    rcases k with _ | _ | _ | _ | _ | k
    · exact ⟨by simpa [A, OL.natTy, hσ0] using o.fr.natMem c.toNat, by simp [A, OL.natTy],
        by simpa [A, OL.natTy] using o.fr.supp.natTy⟩
    · obtain ⟨h1, h2⟩ := o.listCharTyOk (φ := φ) (σ := σ)
      refine ⟨?_, h1⟩
      show σ 1 ∈ˢ eval M φ σ ρ₀ ConLeche.listCharTy
      rw [h2, hσ1]; exact o.clv_mem cs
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
  have hY : SynTele (OL.step F G hyps bt).1 := by
    refine SynTele.append (SynTele.append hYA fun j hj => ?_) fun j hj => ?_
    · obtain ⟨w, b, li⟩ := olFrag_syn (hA0 hyps) (hA2 hyps) _ (hhyps _ (List.getElem_mem hj))
      exact ⟨w.mono (by simp only [List.length_cons, List.length_nil]; omega), b, li⟩
    · have hj0 : j = 0 := by simpa using hj
      subst hj0
      obtain ⟨w, b, li⟩ := olFrag_syn (tys := A ++ hyps ++ [OL.valid bt])
        (by rw [List.append_assoc]; exact hA0 _)
        (by rw [List.append_assoc]; exact hA2 _) bt hbtF
      refine ⟨?_, by simp [OL.valid, ConLeche.byteArrayOfList, Expr.looseBVarsBounded, b], ?_⟩
      · simp only [List.getElem_cons_zero, OL.valid, ConLeche.byteArrayOfList, Expr.WScoped,
          true_and, and_true]
        exact w.mono (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      · exact .app .const (.app .const (.app (.app .const .const) li))
  have hS : SemTele M φ σ (OL.step F G hyps bt).1 := by
    refine SemTele.append (SemTele.append hSA fun j hj => ?_) fun j hj => ?_
    · obtain ⟨hT, hp⟩ := hsem _ (List.getElem_mem hj)
      exact ⟨by rw [hσpt _ (by simp only [List.length_cons, List.length_nil]; omega)]; exact hp, hT⟩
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
  have hlen : (OL.step F G hyps bt).1.length = 6 + hyps.length := by
    simp [OL.step]; omega
  have hstep : (OL.step F G hyps bt).1 = A ++ hyps ++ [OL.valid bt] := rfl
  have hlast : (OL.step F G hyps bt).1[5 + hyps.length]'(by rw [hlen]; omega) =
      OL.valid bt := by
    simp only [hstep]
    rw [List.getElem_append_right
      (by simp only [A, List.length_append, List.length_cons, List.length_nil]; omega)]
    simp [A]
  obtain ⟨wB, bB, lB⟩ := olFrag_syn (tys := (OL.step F G hyps bt).1) ⟨by rw [hlen]; omega,
    by simp [OL.step]⟩ ⟨by rw [hlen]; omega, by simp [OL.step]⟩ bt hbtF
  have hcons := o.consOk (hG σ) c cs hσ0 hσ1
  have hx' := o.oflApp (hF σ) hcons (o.clv_mem (c :: cs))
  have hy' := o.ofBAOk (φ := φ) (σ := σ) (h := .fvar (5 + hyps.length) (OL.valid bt)) hbt'
    ⟨by simp, by simp [hσpt _ (by omega : 3 ≤ 5 + hyps.length)]⟩ hzs
  obtain ⟨hE, hev⟩ := o.eqSOk ⟨hx'.1, hx'.2.1⟩ ⟨hy'.1, hy'.2.1⟩ hx'.2.2 hy'.2.2
  have hWv : ∀ d, 3 ≤ d → Expr.WScoped d (OL.valid bt) := fun d hd => by
    simp only [OL.valid, ConLeche.byteArrayOfList, Expr.WScoped, true_and, and_true]
    exact wB.mono hd
  obtain ⟨w, hw⟩ := teleCertValue hwf hinf hde hfacts hY hS
    (by
      simp only [List.length_append, List.length_cons, List.length_nil]
      simp only [OL.eqS, OL.strTy, OL.consC, OL.n, OL.l, OL.natTy, OL.ofBA,
        ConLeche.byteArrayOfList, ConLeche.listCharTy, Expr.WScoped, true_and, and_true, hFw, hGw]
      refine ⟨⟨by omega, by omega⟩, wB.mono (by omega), by omega, hWv _ (by omega)⟩)
    (by simp [OL.eqS, OL.strTy, OL.consC, OL.n, OL.l, OL.ofBA, OL.valid,
      ConLeche.byteArrayOfList, Expr.looseBVarsBounded, hFb, hGb, bB])
    (.app (.app (.app .const .const) (.app (.closed hFf)
        (.app (.app (.app .const .const) (.app (.closed hGf)
          (.fvar (by simp <;> omega) (by simp) (.closed rfl))))
          (.fvar (by simp <;> omega) (by simp) (.closed rfl)))))
      (.app (.app .const (.app .const (.app (.app .const .const) lB)))
        (.fvar (by simp <;> omega) hlast (.app .const (.app .const (.app (.app .const .const)
          lB))))))
    hE
  rw [hev] at hw
  exact eq_of_mem_eqv hw

/-- **Every character list's equation**: an induction over the characters, the empty list's
certificate, then per character the certificate of its code point's range at `olσ`. -/
theorem chain (hwf : EnvWF env) (hinf : InferClaimV env M φ) (hde : DefEqClaimV env M φ)
    {F G : Expr} (hFf : F.hasFvar = false) (hFb : F.looseBVarsBounded 0 = true)
    (hF : ∀ σ : Nat → V, WellDenoted M φ σ ρ₀ F ∧ eval M φ σ ρ₀ F = f)
    (hGf : G.hasFvar = false) (hGb : G.looseBVarsBounded 0 = true)
    (hG : ∀ σ : Nat → V, WellDenoted M φ σ ρ₀ G ∧ eval M φ σ ρ₀ G = g)
    {p0 p1 p2 p3 p4 p5 : Expr}
    (f0 : ConLeche.TeleCertFacts .verified env (OL.base F) p0)
    (f1 : ConLeche.TeleCertFacts .verified env
      (OL.step F G [OL.ble OL.n (.lit (.natVal 127))] (OL.bytes [OL.u OL.n])) p1)
    (f2 : ConLeche.TeleCertFacts .verified env
      (OL.step F G [OL.ble (.lit (.natVal 128)) OL.n, OL.ble OL.n (.lit (.natVal 2047))]
        (OL.bytes [OL.u (OL.lead 64 32 192), OL.u OL.tail])) p2)
    (f3 : ConLeche.TeleCertFacts .verified env
      (OL.step F G [OL.ble (.lit (.natVal 2048)) OL.n, OL.ble OL.n (.lit (.natVal 55295))]
        (OL.bytes [OL.u (OL.lead 4096 16 224), OL.u (OL.lead 64 64 128), OL.u OL.tail])) p3)
    (f4 : ConLeche.TeleCertFacts .verified env
      (OL.step F G [OL.ble (.lit (.natVal 57344)) OL.n, OL.ble OL.n (.lit (.natVal 65535))]
        (OL.bytes [OL.u (OL.lead 4096 16 224), OL.u (OL.lead 64 64 128), OL.u OL.tail])) p4)
    (f5 : ConLeche.TeleCertFacts .verified env
      (OL.step F G [OL.ble (.lit (.natVal 65536)) OL.n, OL.ble OL.n (.lit (.natVal 1114111))]
        (OL.bytes [OL.u (OL.lead 262144 8 240), OL.u (OL.lead 4096 64 128),
          OL.u (OL.lead 64 64 128), OL.u OL.tail])) p5) :
    ∀ cs : List Char, SetTheory.app f (clv M g cs) = SetTheory.app (SetTheory.app
      (M ConLeche.stringOfByteArrayName []) (baVal M (byteListVal M (bytesOf cs)))) pt := by
  intro cs
  induction cs with
  | nil => exact o.baseValue hwf hinf hde hFf hFb hF f0
  | cons c cs ih =>
    have hlt : c.toNat < 0xd800 ∨ (0xdfff < c.toNat ∧ c.toNat < 0x110000) := c.valid
    have hvz := o.validOf (c :: cs)
    rw [bytesOf_cons, Utf8Cert.enc] at hvz ⊢
    have hx : WellDenoted M φ (olσ M g c cs) ρ₀ OL.n ∧
        eval M φ (olσ M g c cs) ρ₀ OL.n = natLitVal M c.toNat :=
      ⟨by simp [OL.n], by simp [OL.n, olσ]⟩
    have ht : WellDenoted M φ (olσ M g c cs) ρ₀ OL.t ∧
        eval M φ (olσ M g c cs) ρ₀ OL.t = byteListVal M (bytesOf cs) :=
      ⟨by simp [OL.t], by simp [OL.t, olσ]⟩
    by_cases h1 : c.toNat ≤ 0x7f
    · simp only [h1, ↓reduceIte] at hvz ⊢
      exact o.stepValue hwf hinf hde hFf hFb hF hGf hGb hG (by decide) (by decide) c cs
        (by
          simp only [List.mem_singleton]
          rintro h rfl
          exact o.fr.hyp h1 hx (o.fr.lit 127))
        (o.fr.cons (by omega) hx ht) hvz ih f1
    simp only [h1, ↓reduceIte] at hvz ⊢
    by_cases h2 : c.toNat ≤ 0x7ff
    · simp only [h2, ↓reduceIte] at hvz ⊢
      exact o.stepValue hwf hinf hde hFf hFb hF hGf hGb hG (by decide) (by decide) c cs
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
      · exact o.stepValue hwf hinf hde hFf hFb hF hGf hGb hG (by decide) (by decide) c cs
          (by
            simp only [List.mem_cons, List.not_mem_nil, or_false]
            rintro h (rfl | rfl)
            · exact o.fr.hyp (by omega) (o.fr.lit 2048) hx
            · exact o.fr.hyp h4 hx (o.fr.lit 55295))
          (o.fr.cons (by omega) (o.fr.lead hx 4096 16 224) (o.fr.cons (by omega)
            (o.fr.lead hx 64 64 128) (o.fr.cons (by omega) (o.fr.tail hx) ht)))
          hvz ih f3
      · exact o.stepValue hwf hinf hde hFf hFb hF hGf hGb hG (by decide) (by decide) c cs
          (by
            simp only [List.mem_cons, List.not_mem_nil, or_false]
            rintro h (rfl | rfl)
            · exact o.fr.hyp (by omega) (o.fr.lit 57344) hx
            · exact o.fr.hyp (by omega) hx (o.fr.lit 65535))
          (o.fr.cons (by omega) (o.fr.lead hx 4096 16 224) (o.fr.cons (by omega)
            (o.fr.lead hx 64 64 128) (o.fr.cons (by omega) (o.fr.tail hx) ht)))
          hvz ih f4
    simp only [h3, ↓reduceIte] at hvz ⊢
    exact o.stepValue hwf hinf hde hFf hFb hF hGf hGb hG (by decide) (by decide) c cs
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro h (rfl | rfl)
        · exact o.fr.hyp (by omega) (o.fr.lit 65536) hx
        · exact o.fr.hyp (by omega) hx (o.fr.lit 1114111))
      (o.fr.cons (by omega) (o.fr.lead hx 262144 8 240) (o.fr.cons (by omega)
        (o.fr.lead hx 4096 64 128) (o.fr.cons (by omega) (o.fr.lead hx 64 64 128)
        (o.fr.cons (by omega) (o.fr.tail hx) ht))))
      hvz ih f5

/-- **A character list's grading in a model agreeing on its constants**, `Char.ofNat` valued
`g`: its application clauses hold and its value is `clv`. -/
theorem charList_of {N : Name → List Nat → V}
    (hC : N ConLeche.charName [] = M ConLeche.charName [])
    (hnil : N ConLeche.listNilName [0] = M ConLeche.listNilName [0])
    (hcons : N ConLeche.listConsName [0] = M ConLeche.listConsName [0])
    (hg : N ConLeche.charOfNatName [] = g)
    (hnat : ∀ k, NatLitOk N k ∧ natLitVal N k = natLitVal M k) :
    ∀ cs, CharListOk N cs ∧ charListVal N cs = clv M g cs
  | [] => by
    refine ⟨?_, by simp [charListVal, clv, hnil, hC]⟩
    simp only [CharListOk, hnil, hC]
    exact appliesTo_of_mem_piV o.fr.supp.nil (IsTy_univ 1) o.charU
  | c :: cs => by
    obtain ⟨ih1, ih2⟩ := charList_of hC hnil hcons hg hnat cs
    have hc1 := app_mem_piV o.fr.supp.cons o.charU
    have hgm := app_mem_piV o.gMem (o.fr.natMem c.toNat)
    have hc2 := app_mem_piV hc1 hgm
    refine ⟨?_, by rw [charListVal_cons, ih2, hcons, hC, hg, (hnat _).2]; rfl⟩
    simp only [CharListOk, hcons, hC, hg, (hnat _).2, ih2]
    exact ⟨⟨appliesTo_of_mem_piV o.fr.supp.cons (IsTy_univ 1) o.charU, ⟨(hnat _).1,
      appliesTo_of_mem_piV o.gMem o.fr.supp.natTy (o.fr.natMem c.toNat)⟩,
      appliesTo_of_mem_piV hc1 (IsTy_of_mem_univ o.charU) hgm⟩, ih1,
      appliesTo_of_mem_piV hc2 o.charListTy (o.clv_mem cs)⟩

end OLFrame

/-! ## The establishment -/

/-- **A gate name's term in the certificates** — the declared value at the declared name, the
constant elsewhere: closed, valued the grown model's constant at every valuation, and that value
in the stored type `T`. -/
theorem gateTermS (m : EnvModel V env) {cv : ConstantVal} {value : Expr}
    {hint : ReducibilityHint} {M' : Name → List Nat → V}
    (hvf : value.hasFvar = false) (hvb : value.looseBVarsBounded 0 = true)
    (hvwd : ∀ φ, WellDenoted m.M φ σ₀ ρ₀ value)
    (hvmem : ∀ φ, eval m.M φ σ₀ ρ₀ value ∈ˢ eval m.M φ σ₀ ρ₀ cv.type)
    (hag : AgreeOn env m.M M')
    (hval : cv.levelParams = [] → ∀ φ, M' cv.name [] = eval m.M φ σ₀ ρ₀ value)
    {n : Name} {T : Expr} {cvn : ConstantVal} {vn : Expr} {hn : ReducibilityHint}
    (hf : (env.consC (defnC cv value hint)).find? n = some (.defnInfo cvn vn hn))
    (hlp : cvn.levelParams = []) (hT : cvn.type = T) :
    (if cv.name = n then value else .const n []).hasFvar = false ∧
      (if cv.name = n then value else .const n []).looseBVarsBounded 0 = true ∧
      (∀ σ : Nat → V, WellDenoted m.M (fun _ => 0) σ ρ₀
          (if cv.name = n then value else .const n []) ∧
        eval m.M (fun _ => 0) σ ρ₀ (if cv.name = n then value else .const n []) = M' n []) ∧
      ∃ ψ : Name → Nat, M' n [] ∈ˢ eval m.M ψ σ₀ ρ₀ T := by
  by_cases h : cv.name = n
  · subst h
    simp only [↓reduceIte]
    have hs : (env.consC (defnC cv value hint)).find? cv.name = some (defnC cv value hint) :=
      ConLeche.Env.find?_cons_self _ _
    have he := Option.some.inj (hs.symm.trans hf)
    injection he with hcv
    have hlp' : cv.levelParams = [] := by rw [← hlp, ← hcv]
    have hT' : cv.type = T := by rw [← hT, ← hcv]
    refine ⟨hvf, hvb, fun σ => ⟨(WD_fvar_irrel hvf σ₀ σ ρ₀).mp (hvwd _),
      (eval_fvar_irrel hvf σ σ₀ ρ₀).trans (hval hlp' _).symm⟩, fun _ => 0, ?_⟩
    rw [hval hlp' (fun _ => 0), ← hT']
    exact hvmem _
  · simp only [h, ↓reduceIte]
    have hf' : env.find? n = some (.defnInfo cvn vn hn) := by
      rwa [find?_consC_ne (c₀ := defnC cv value hint) h] at hf
    have hM := hag n (by rw [hf']; rfl)
    refine ⟨rfl, rfl, fun σ => ⟨by simp, by simp [hM]⟩, Level.assign cvn.levelParams [], ?_⟩
    have hm := (m.const_ty n _ hf' [] (by simp [ConstantInfo.toConstantVal, hlp])).2
    rw [← hM]
    exact hT ▸ hm

/-- **The old string-literal rule's law at the definition that turns it on** (task #662): the
certificates, checked in the environment before it with the declared constant replaced by its
value (`OfListRun`), chained over the characters (`OLFrame.chain`); in the grown model the
declared constant is its value (`hval`), the other gate name and the literal's constants keep
the prefix model's values. -/
theorem ofListLawS_install (m : EnvModel V env) (hoff : OffBase env m.M)
    {cv : ConstantVal} {value : Expr} {hint : ReducibilityHint} {M' : Name → List Nat → V}
    (hgate : cv.name ∈ ConLeche.ofListGateNames) (hfresh : env.find? cv.name = none)
    (hrun : ConLeche.ofListOn (env.consC (defnC cv value hint)) = true →
      ConLeche.Semantics.OfListRun env cv.name value)
    (hvf : value.hasFvar = false) (hvb : value.looseBVarsBounded 0 = true)
    (hvwd : ∀ φ, WellDenoted m.M φ σ₀ ρ₀ value)
    (hvmem : ∀ φ, eval m.M φ σ₀ ρ₀ value ∈ˢ eval m.M φ σ₀ ρ₀ cv.type)
    (hag : AgreeOn env m.M M')
    (hval : cv.levelParams = [] → ∀ φ, M' cv.name [] = eval m.M φ σ₀ ρ₀ value) :
    OfListLaw (env.consC (defnC cv value hint)) M' := by
  intro hon s
  have hcn : cv.name = ConLeche.stringOfListName ∨ cv.name = ConLeche.charOfNatName := by
    simpa [ConLeche.ofListGateNames] using hgate
  obtain ⟨hgE, ps, -, hchk⟩ := hrun hon
  obtain ⟨ht₂, hO₂, hN₂, hC₂⟩ := ofListOn_iff.mp hon
  have hx := EnvExtS.consC m.wf (c₀ := defnC cv value hint) hfresh
  have ht : ConLeche.strTableOk env = true := by rw [← hx.strTableOk]; exact ht₂
  obtain ⟨hstr, -, hvalid⟩ := m.laws.str_law ht
  obtain ⟨hb, hSs, hOBs⟩ := ConLeche.strLitStored_iff.mp hstr
  obtain ⟨-, hZ, hSu, -, -, -, -, -, -, -, hLN, hLC⟩ := ConLeche.byteLitStored_iff.mp hb
  -- the gate records
  obtain ⟨cvO, vO, hiO, hfO⟩ : ∃ cvO vO hiO, (env.consC (defnC cv value hint)).find?
      ConLeche.stringOfListName = some (.defnInfo cvO vO hiO) := by
    cases hf : (env.consC (defnC cv value hint)).find? ConLeche.stringOfListName with
    | none => rw [hf] at hO₂; exact nomatch hO₂
    | some ci =>
      rw [hf] at hO₂
      cases ci with
      | defnInfo cvO vO hiO => exact ⟨cvO, vO, hiO, rfl⟩
      | _ => exact nomatch hO₂
  obtain ⟨cvN, vN, hiN, hfN⟩ : ∃ cvN vN hiN, (env.consC (defnC cv value hint)).find?
      ConLeche.charOfNatName = some (.defnInfo cvN vN hiN) := by
    cases hf : (env.consC (defnC cv value hint)).find? ConLeche.charOfNatName with
    | none => rw [hf] at hN₂; exact nomatch hN₂
    | some ci =>
      rw [hf] at hN₂
      cases ci with
      | defnInfo cvN vN hiN => exact ⟨cvN, vN, hiN, rfl⟩
      | _ => exact nomatch hN₂
  rw [hfO] at hO₂
  rw [hfN] at hN₂
  simp only [ConLeche.stringOfListOk, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hO₂
  simp only [ConLeche.charOfNatOk, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hN₂
  obtain ⟨⟨hlpO, htyO⟩, -⟩ := hO₂
  obtain ⟨hlpN, htyN⟩ := hN₂
  obtain ⟨hFf, hFb, hF, ψF, hfm⟩ :=
    gateTermS m hvf hvb hvwd hvmem hag hval hfO hlpO htyO
  obtain ⟨hGf, hGb, hG, ψG, hgm⟩ :=
    gateTermS m hvf hvb hvwd hvmem hag hval hfN hlpN htyN
  simp only [ConLeche.listCharTy, eval_forallE, eval_app, eval_const, List.map_cons,
    List.map_nil, Level.eval] at hfm hgm
  -- `Char`, `String`, `String.ofByteArray`
  have hcC : cv.name ≠ ConLeche.charName := by rcases hcn with h | h <;> rw [h] <;> decide
  rw [find?_consC_ne (c₀ := defnC cv value hint) hcC] at hC₂
  obtain ⟨ciC, hfC⟩ : ∃ ci, env.find? ConLeche.charName = some ci := by
    revert hC₂; cases env.find? ConLeche.charName <;> simp [ConLeche.charTyOk]
  rw [hfC] at hC₂
  simp only [ConLeche.charTyOk, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hC₂
  have hCs : (env.find? ConLeche.charName).isSome = true := by rw [hfC]; rfl
  obtain ⟨ciS, hfS⟩ := Option.isSome_iff_exists.mp hSs
  obtain ⟨ciB, hfB⟩ := Option.isSome_iff_exists.mp hOBs
  have s₁ := m.wf.shapes _ (ConLeche.Env.find?_mem hfS)
  have s₂ := m.wf.shapes _ (ConLeche.Env.find?_mem hfB)
  simp (decide := true) only [ConLeche.litShapeOk, ConLeche.Env.find?_name hfS, ↓reduceIte] at s₁
  simp (decide := true) only [ConLeche.litShapeOk, ConLeche.Env.find?_name hfB,
    ↓reduceIte] at s₂
  obtain ⟨hlpS, hTS⟩ := ConLeche.stringTyOk_inv s₁
  obtain ⟨hlpB, hTB⟩ := ConLeche.stringOfByteArrayTyOk_inv s₂
  have hCm := (m.const_ty _ ciC hfC [] (by simp [hC₂.1])).2
  have hSm := (m.const_ty _ ciS hfS [] (by simp [hlpS])).2
  have hBm := (m.const_ty _ ciB hfB [] (by simp [hlpB])).2
  rw [hC₂.2] at hCm
  rw [hTS] at hSm
  rw [hTB] at hBm
  simp only [eval_sort, eval_forallE, eval_app, eval_const, eval_bvar, Level.eval, List.map_nil,
    push] at hCm hSm hBm
  have o : OLFrame m.M (M' ConLeche.stringOfListName []) (M' ConLeche.charOfNatName []) :=
    { fr := strFrame_of m hgE
      charU := hCm
      strU := hSm
      ofBA := hBm
      valid := hvalid
      fMem := hfm
      gMem := hgm }
  -- the certificates
  have hruns := ConLeche.checkTeleCerts_inv hchk
  rw [show ConLeche.ofListCertStmtsAt cv.name value = ConLeche.ofListCertStmts
      (if cv.name = ConLeche.stringOfListName then value
        else .const ConLeche.stringOfListName [])
      (if cv.name = ConLeche.charOfNatName then value
        else .const ConLeche.charOfNatName []) from rfl, OL.stmts_eq] at hruns
  generalize ConLeche.ofListProofsAt ps cv.name value = prs at hruns
  cases hruns with | cons f0 r => cases r with | cons f1 r => cases r with | cons f2 r =>
    cases r with | cons f3 r => cases r with | cons f4 r => cases r with | cons f5 r =>
  have key := o.chain m.wf (inferClaimV m hoff _) (defEqClaimV m hoff _) hFf hFb hF hGf hGb hG
    f0 f1 f2 f3 f4 f5
  -- the law
  have hnat : ∀ k, NatLitOk M' k ∧ natLitVal M' k = natLitVal m.M k := fun k => by
    obtain ⟨h1, h2⟩ := natLitOk_congr hag hZ hSu k
    exact ⟨h1.mp (natLit_facts o.fr.supp.zero o.fr.supp.succ o.fr.supp.natTy k).1, h2.symm⟩
  obtain ⟨hok, hcl⟩ := o.charList_of (N := M') (congrFun (hag _ hCs) []).symm
    (congrFun (hag _ hLN) [0]).symm (congrFun (hag _ hLC) [0]).symm rfl hnat s.toList
  have hrs : (Expr.lit (.strVal s)).constsResolve env = true := by
    simpa [ConLeche.Expr.constsResolve] using hstr
  have hsv := eval_congr_M hag ρ₀ hrs (φ := fun _ => 0) (σ := fun _ => pt)
  simp only [eval_strLit] at hsv
  refine ⟨⟨hok, ?_⟩, ?_⟩
  · rw [hcl]; exact appliesTo_of_mem_piV o.fMem o.charListTy (o.clv_mem _)
  · rw [hcl, key, ← hsv, strLitVal_eq, byteLitVal_eq]
    simp [bytesOf]

end ConLeche.Model
