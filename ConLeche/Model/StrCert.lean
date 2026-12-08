module

public import ConLeche.Model.Capstone
public import ConLeche.Model.ByteEqs
import ConLeche.Model.NatWf
import ConLeche.Model.NatStep
import ConLeche.Model.Utf8Chain
public import ConLeche.Verify.StrCertInv
import ConLeche.Verify.InferLeaves

public section

/-!
# The UTF-8 bytes of every Lean string are valid, from the certificates (task #657)

A string literal means `String.ofByteArray` of its UTF-8 bytes' byte array literal and the
point; the model law `StrLaw` needs the point in `ByteArray.IsValidUTF8`'s value at those bytes
(`strValidS_of_certs`).  The checker checks six certificates in the environment before
`String` (`checkStrCerts`, `StrCertRun`): the empty byte list is valid, and one code point's
encoding in front of a valid list keeps it valid, for the five code-point ranges.  As for the
`Nat.div`/`Nat.mod` certificates (`Model/DivModCert.lean`), a certificate's two runs become,
through the inference and definitional-equality claims, "the statement's value is inhabited"
(`strCertValue`) at a valuation of its variables; the statement's value is computed by hand.

The valuation puts `n` at a numeral and `l` at a literal byte list (`strVars`), the hypothesis
slots at the point: there the `Nat` operations compute (`natOpS_*`) and the `Nat.ble`
hypotheses are `Eq Bool true true`.  Every Lean string's bytes are a chain of the six shapes
(`Utf8Cert.chain_string`, `Model/Utf8Chain.lean`); the theorem is an induction on the chain.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (CheckMode Env Expr Name Level ConstantInfo ConstantVal ρ₀ σ₀ eqName)

universe w

variable {V : Type w} [SetTheory V]
variable {env : Env}

/-! ## One certificate, converted -/

/-- **One certificate, extracted on values**: the applied proof's inferred type holds its value
(the inference claim), and is the conclusion's value (the definitional-equality claim between
two types), so the conclusion's value is inhabited. -/
theorem strCertValue {M : Name → List Nat → V} {φ : Name → Nat} (hwf : EnvWF env)
    (hinf : InferClaimV env M φ) (hde : DefEqClaimV env M φ)
    {st : Nat × List Expr × Expr} {proof : Expr}
    (hfacts : ConLeche.StrCertFacts .verified env st proof) {σ : Nat → V}
    (hFA : Frame 4 (ConLeche.strCertApplied proof st.1 st.2.1))
    (hσA : FvarsOk M φ σ (ConLeche.strCertApplied proof st.1 st.2.1))
    (hFE : Frame 4 st.2.2) (hσE : FvarsOk M φ σ st.2.2)
    (hE : WellDenotedTy M φ σ ρ₀ st.2.2) :
    ∃ w : V, w ∈ˢ eval M φ σ ρ₀ st.2.2 := by
  obtain ⟨-, tp, hinfr, hder⟩ := hfacts
  obtain ⟨-, hT, hmem⟩ := hinf hinfr hFA σ hσA
  have hsub := ConLeche.inferTypeCore_fvarLeaves hwf hinfr hFA.1
  have hFT : Frame 4 tp :=
    ⟨ConLeche.inferTypeCore_WScoped hwf hinfr hFA.1,
      ConLeche.inferTypeCore_looseBVars hwf hinfr hFA.1 hFA.2.1 hFA.2.2,
      fun l hl => hFA.2.2 l (hsub l hl)⟩
  have heq := hde hder hFT hFE σ (hσA.of_subset hsub) hσE hT.1 hE.1 hT.2.ne_pt hE.2.ne_pt
  exact ⟨_, heq ▸ hmem⟩

/-! ## The statements' grammar (model-free) -/

/-- The annotation of the variable `n` (`0`) or `l` (`1`). -/
def strLeafTy (i : Nat) : Expr :=
  if i = 0 then .const ConLeche.natName []
  else .app (.const ConLeche.listName [.zero]) (.const ConLeche.uint8Name [])

/-- The statements' fragment: applications, binder-free `∀`, constants, numerals and the two
variables at their annotations. -/
def strFrag : Expr → Bool
  | .app f a => strFrag f && strFrag a
  | .forallE a b => strFrag a && strFrag b
  | .const _ _ => true
  | .lit (.natVal _) => true
  | .fvar i ty => (i == 0 || i == 1) && ty == strLeafTy i
  | _ => false

theorem strLeafTy_closed (i : Nat) :
    (strLeafTy i).hasFvar = false ∧ (strLeafTy i).looseBVarsBounded 0 = true := by
  unfold strLeafTy; split <;> exact ⟨rfl, rfl⟩

/-- **The fragment's syntax**: its leaves are the two variables at their annotations, it has no
bound variable, and it is scoped at every depth above `1`. -/
theorem strFrag_syntax :
    ∀ e : Expr, strFrag e = true →
      (∀ l ∈ e.fvarLeaves, (l.1 = 0 ∨ l.1 = 1) ∧ l.2 = strLeafTy l.1) ∧
      (∀ k, e.looseBVarsBounded k = true) ∧ ∀ d : Nat, 2 ≤ d → Expr.WScoped d e
  | .app f a, h => by
    simp only [strFrag, Bool.and_eq_true] at h
    obtain ⟨lf, bf, wf⟩ := strFrag_syntax f h.1
    obtain ⟨la, ba, wa⟩ := strFrag_syntax a h.2
    refine ⟨fun l hl => ?_, fun k => ?_, fun d hd => ?_⟩
    · simp only [Expr.fvarLeaves, List.mem_append] at hl
      rcases hl with hl | hl
      · exact lf l hl
      · exact la l hl
    · simp only [Expr.looseBVarsBounded, Bool.and_eq_true]; exact ⟨bf k, ba k⟩
    · simp only [Expr.WScoped]; exact ⟨wf d hd, wa d hd⟩
  | .forallE a b, h => by
    simp only [strFrag, Bool.and_eq_true] at h
    obtain ⟨la, ba, wa⟩ := strFrag_syntax a h.1
    obtain ⟨lb, bb, wb⟩ := strFrag_syntax b h.2
    refine ⟨fun l hl => ?_, fun k => ?_, fun d hd => ?_⟩
    · simp only [Expr.fvarLeaves, List.mem_append] at hl
      rcases hl with hl | hl
      · exact la l hl
      · exact lb l hl
    · simp only [Expr.looseBVarsBounded, Bool.and_eq_true]; exact ⟨ba k, bb (k + 1)⟩
    · simp only [Expr.WScoped]; exact ⟨wa d hd, wb d hd⟩
  | .const n us, _ => ⟨by simp [Expr.fvarLeaves], fun _ => rfl, fun _ _ =>
      Expr.WScoped.of_not_hasFvar (e := .const n us) rfl⟩
  | .lit (.natVal k), _ => ⟨by simp [Expr.fvarLeaves], fun _ => rfl, fun _ _ =>
      Expr.WScoped.of_not_hasFvar (e := .lit (.natVal k)) rfl⟩
  | .fvar i ty, h => by
    simp only [strFrag, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨hi, rfl⟩ := h
    have hc := strLeafTy_closed i
    refine ⟨fun l hl => ?_, fun _ => rfl, fun d hd => ?_⟩
    · simp only [Expr.fvarLeaves, List.mem_cons,
        Expr.fvarLeaves_eq_nil_of_not_hasFvar hc.1, List.not_mem_nil, or_false] at hl
      subst hl; exact ⟨hi, rfl⟩
    · simp only [Expr.WScoped]
      exact ⟨by omega, Expr.WScoped.of_not_hasFvar hc.1⟩
  | .bvar _, h | .sort _, h | .lam _ _, h | .letE _ _ _, h | .lit (.strVal _), h
  | .lit (.byteArrayVal _), h | .proj _ _ _, h => by simp [strFrag] at h

/-- A fragment term's frame. -/
theorem strFrag_frame {e : Expr} (h : strFrag e = true) : Frame 4 e := by
  obtain ⟨hl, hb, hw⟩ := strFrag_syntax e h
  refine ⟨hw 4 (by omega), hb 0, fun l hm => ?_⟩
  rw [(hl l hm).2]; exact (strLeafTy_closed _).2

/-! ## The frame on values -/

/-- **The certificates' frame on values**: the byte literal's support, `UInt8.ofNat` and
`ByteArray.IsValidUTF8` at their pinned types, the four `Nat` operations' heads in their pinned
types and their closed forms on numerals, `Bool` a type of `Sort 1`, and the pinned `Eq` at
`Sort 1` an equation. -/
structure StrFrame (M : Name → List Nat → V) : Prop where
  supp : ByteSupp M
  ofNat : M ConLeche.uint8OfNatName [] ∈ˢ piV (natN M) fun _ => M ConLeche.uint8Name []
  validHead : M ConLeche.byteArrayIsValidUTF8Name [] ∈ˢ
    piV (M ConLeche.byteArrayName []) fun _ => (univ 0 : V)
  binHead : ∀ c, c = ConLeche.natAddName ∨ c = ConLeche.natDivName ∨ c = ConLeche.natModName →
    M c [] ∈ˢ piV (natN M) fun _ => piV (natN M) fun _ => natN M
  bleHead : M ConLeche.natBleName [] ∈ˢ
    piV (natN M) fun _ => piV (natN M) fun _ => M ConLeche.boolName []
  boolU : M ConLeche.boolName [] ∈ˢ (univ 1 : V)
  add : ∀ a b : Nat, SetTheory.app (SetTheory.app (M ConLeche.natAddName []) (natLitVal M a))
    (natLitVal M b) = natLitVal M (a + b)
  div : ∀ a b : Nat, SetTheory.app (SetTheory.app (M ConLeche.natDivName []) (natLitVal M a))
    (natLitVal M b) = natLitVal M (a / b)
  mod : ∀ a b : Nat, SetTheory.app (SetTheory.app (M ConLeche.natModName []) (natLitVal M a))
    (natLitVal M b) = natLitVal M (a % b)
  ble : ∀ a b : Nat, SetTheory.app (SetTheory.app (M ConLeche.natBleName []) (natLitVal M a))
    (natLitVal M b) = M (if a ≤ b then ConLeche.boolTrueName else ConLeche.boolFalseName) []
  eqLaw : ∀ A a b : V, A ∈ˢ (univ 1 : V) → a ∈ˢ A → b ∈ˢ A →
    appList (M eqName [1]) [A, a, b] = eqv a b ∧ SpineOk (M eqName [1]) [A, a, b]

/-- **The frame of a `Nat.ble` hypothesis on values**: the `Nat` literal's support, `Nat.ble` at
its pinned type and its closed form on numerals, `Bool` a type of `Sort 1`, and the pinned `Eq`
at `Sort 1` an equation (task #662: `Char.ofNat`'s certificates read no byte). -/
structure BleFrame (M : Name → List Nat → V) : Prop where
  natTy : IsTy (natN M)
  zero : M ConLeche.natZeroName [] ∈ˢ natN M
  succ : M ConLeche.natSuccName [] ∈ˢ piR 1 (natN M) (fun _ => natN M)
  bleHead : M ConLeche.natBleName [] ∈ˢ
    piV (natN M) fun _ => piV (natN M) fun _ => M ConLeche.boolName []
  boolU : M ConLeche.boolName [] ∈ˢ (univ 1 : V)
  ble : ∀ a b : Nat, SetTheory.app (SetTheory.app (M ConLeche.natBleName []) (natLitVal M a))
    (natLitVal M b) = M (if a ≤ b then ConLeche.boolTrueName else ConLeche.boolFalseName) []
  eqLaw : ∀ A a b : V, A ∈ˢ (univ 1 : V) → a ∈ˢ A → b ∈ˢ A →
    appList (M eqName [1]) [A, a, b] = eqv a b ∧ SpineOk (M eqName [1]) [A, a, b]

/-- The UTF-8 certificates' frame holds the `Nat.ble` hypotheses' frame. -/
theorem StrFrame.toBle {M : Name → List Nat → V} (fr : StrFrame M) : BleFrame M :=
  ⟨fr.supp.natTy, fr.supp.zero, fr.supp.succ, fr.bleHead, fr.boolU, fr.ble, fr.eqLaw⟩

namespace BleFrame

variable {M : Name → List Nat → V} (fr : BleFrame M) {φ : Name → Nat} {σ : Nat → V}
include fr

theorem natMem (k : Nat) : natLitVal M k ∈ˢ natN M :=
  (natLit_facts fr.zero fr.succ fr.natTy k).2

/-- A `Nat` literal graded, its value the numeral `k`. -/
theorem lit (k : Nat) :
    WellDenoted M φ σ ρ₀ (.lit (.natVal k)) ∧
      eval M φ σ ρ₀ (.lit (.natVal k)) = natLitVal M k :=
  ⟨by simpa using (natLit_facts fr.zero fr.succ fr.natTy k).1, rfl⟩

/-- **A fired `Nat.ble` hypothesis** `Eq Bool (Nat.ble a b) true` at two numerals in order: a
graded type holding the point. -/
theorem hyp {a b : Expr} {x y : Nat} (hxy : x ≤ y)
    (ha : WellDenoted M φ σ ρ₀ a ∧ eval M φ σ ρ₀ a = natLitVal M x)
    (hb : WellDenoted M φ σ ρ₀ b ∧ eval M φ σ ρ₀ b = natLitVal M y) :
    WellDenotedTy M φ σ ρ₀ (.app (.app (.app (.const eqName [.succ .zero])
        (.const ConLeche.boolName [])) (.app (.app (.const ConLeche.natBleName []) a) b))
        (.const ConLeche.boolTrueName [])) ∧
      (pt : V) ∈ˢ eval M φ σ ρ₀ (.app (.app (.app (.const eqName [.succ .zero])
        (.const ConLeche.boolName [])) (.app (.app (.const ConLeche.natBleName []) a) b))
        (.const ConLeche.boolTrueName [])) := by
  have hv : SetTheory.app (SetTheory.app (M ConLeche.natBleName []) (natLitVal M x))
      (natLitVal M y) = M ConLeche.boolTrueName [] := by
    rw [fr.ble]; simp [hxy]
  have h1 := app_mem_piV fr.bleHead (fr.natMem x)
  have hT : M ConLeche.boolTrueName [] ∈ˢ M ConLeche.boolName [] :=
    hv ▸ app_mem_piV h1 (fr.natMem y)
  obtain ⟨hlaw, hsp⟩ := fr.eqLaw _ _ _ fr.boolU hT hT
  have hev : eval M φ σ ρ₀ (.app (.app (.app (.const eqName [.succ .zero])
        (.const ConLeche.boolName [])) (.app (.app (.const ConLeche.natBleName []) a) b))
        (.const ConLeche.boolTrueName [])) =
      eqv (M ConLeche.boolTrueName []) (M ConLeche.boolTrueName []) := by
    simp only [eval_app, eval_const, List.map_cons, List.map_nil, Level.eval, ha.2, hb.2, hv]
    exact hlaw
  have hwd : WellDenoted M φ σ ρ₀ (.app (.app (.app (.const eqName [.succ .zero])
        (.const ConLeche.boolName [])) (.app (.app (.const ConLeche.natBleName []) a) b))
        (.const ConLeche.boolTrueName [])) := by
    rw [show Expr.app (.app (.app (.const eqName [.succ .zero]) (.const ConLeche.boolName []))
        (.app (.app (.const ConLeche.natBleName []) a) b)) (.const ConLeche.boolTrueName [])
      = Expr.mkAppN (.const eqName [.succ .zero]) [.const ConLeche.boolName [],
        .app (.app (.const ConLeche.natBleName []) a) b, .const ConLeche.boolTrueName []]
      from rfl, WD_mkAppN_iff]
    refine ⟨by simp, ?_, ?_⟩
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · simp
      · rw [WD_app, WD_app]
        refine ⟨⟨by simp, ha.1, ?_⟩, hb.1, ?_⟩
        · simp only [eval_const, List.map_nil, ha.2]
          exact appliesTo_of_mem_piV fr.bleHead fr.natTy (fr.natMem x)
        · simp only [eval_app, eval_const, List.map_nil, ha.2]
          rw [hb.2]
          exact appliesTo_of_mem_piV h1 fr.natTy (fr.natMem y)
      · simp
    · simpa [Level.eval, ha.2, hb.2, hv] using hsp
  refine ⟨⟨hwd, by rw [hev]; exact IsTy_eqv _ _⟩, ?_⟩
  rw [hev]; exact pt_mem_eqv_self _

end BleFrame

namespace StrFrame

variable {M : Name → List Nat → V} (fr : StrFrame M) {φ : Name → Nat} {σ : Nat → V}
include fr

theorem natMem (k : Nat) : natLitVal M k ∈ˢ natN M :=
  (natLit_facts fr.supp.zero fr.supp.succ fr.supp.natTy k).2

/-- A `Nat` term graded, its value the numeral `k`. -/
theorem lit (k : Nat) :
    WellDenoted M φ σ ρ₀ (.lit (.natVal k)) ∧
      eval M φ σ ρ₀ (.lit (.natVal k)) = natLitVal M k :=
  ⟨by simpa using (natLit_facts fr.supp.zero fr.supp.succ fr.supp.natTy k).1, rfl⟩

/-- A binary operation of the fragment on two numerals. -/
theorem bin {c : Name} {f : Nat → Nat → Nat}
    (hc : c = ConLeche.natAddName ∨ c = ConLeche.natDivName ∨ c = ConLeche.natModName)
    (hf : ∀ a b : Nat, SetTheory.app (SetTheory.app (M c []) (natLitVal M a))
      (natLitVal M b) = natLitVal M (f a b))
    {a b : Expr} {x y : Nat}
    (ha : WellDenoted M φ σ ρ₀ a ∧ eval M φ σ ρ₀ a = natLitVal M x)
    (hb : WellDenoted M φ σ ρ₀ b ∧ eval M φ σ ρ₀ b = natLitVal M y) :
    WellDenoted M φ σ ρ₀ (.app (.app (.const c []) a) b) ∧
      eval M φ σ ρ₀ (.app (.app (.const c []) a) b) = natLitVal M (f x y) := by
  have hh := fr.binHead c hc
  refine ⟨?_, by simp only [eval_app, eval_const, List.map_nil, ha.2, hb.2]; exact hf x y⟩
  rw [WD_app, WD_app]
  refine ⟨⟨by simp, ha.1, ?_⟩, hb.1, ?_⟩
  · simp only [eval_const, List.map_nil, ha.2]
    exact appliesTo_of_mem_piV hh fr.supp.natTy (fr.natMem x)
  · simp only [eval_app, eval_const, List.map_nil, ha.2, hb.2]
    exact appliesTo_of_mem_piV (app_mem_piV hh (fr.natMem x)) fr.supp.natTy (fr.natMem y)

/-- `UInt8.ofNat` of a numeral. -/
theorem byte {e : Expr} {k : Nat}
    (he : WellDenoted M φ σ ρ₀ e ∧ eval M φ σ ρ₀ e = natLitVal M k) :
    WellDenoted M φ σ ρ₀ (.app (.const ConLeche.uint8OfNatName []) e) ∧
      eval M φ σ ρ₀ (.app (.const ConLeche.uint8OfNatName []) e) =
        SetTheory.app (M ConLeche.uint8OfNatName []) (natLitVal M k) := by
  refine ⟨?_, by simp [he.2]⟩
  rw [WD_app]
  refine ⟨by simp, he.1, ?_⟩
  simp only [eval_const, List.map_nil, he.2]
  exact appliesTo_of_mem_piV fr.ofNat fr.supp.natTy (fr.natMem k)

/-- The empty byte list. -/
theorem nil : WellDenoted M φ σ ρ₀ ConLeche.byteListNil ∧
    eval M φ σ ρ₀ ConLeche.byteListNil = byteListVal M [] := by
  refine ⟨?_, by simp [ConLeche.byteListNil, byteListVal, Level.eval]⟩
  simp only [ConLeche.byteListNil, WD_app, WD_const, eval_const, List.map_cons, List.map_nil,
    Level.eval, true_and]
  exact appliesTo_of_mem_piV fr.supp.nil (IsTy_univ 1) fr.supp.u

/-- One byte in front of a literal byte list. -/
theorem cons {e l : Expr} {k : Nat} {xs : List UInt8} (hk : k < 256)
    (he : WellDenoted M φ σ ρ₀ e ∧ eval M φ σ ρ₀ e = natLitVal M k)
    (hl : WellDenoted M φ σ ρ₀ l ∧ eval M φ σ ρ₀ l = byteListVal M xs) :
    WellDenoted M φ σ ρ₀
        (ConLeche.byteListCons (.app (.const ConLeche.uint8OfNatName []) e) l) ∧
      eval M φ σ ρ₀ (ConLeche.byteListCons (.app (.const ConLeche.uint8OfNatName []) e) l) =
        byteListVal M (UInt8.ofNat k :: xs) := by
  obtain ⟨hbw, hbe⟩ := fr.byte he
  have hkk : (UInt8.ofNat k).toNat = k := Utf8Cert.ofNat_toNat_lt k hk
  have hc1 := app_mem_piV fr.supp.cons fr.supp.u
  have hbm : SetTheory.app (M ConLeche.uint8OfNatName []) (natLitVal M k) ∈ˢ
      M ConLeche.uint8Name [] := app_mem_piV fr.ofNat (fr.natMem k)
  have hc2 := app_mem_piV hc1 hbm
  refine ⟨?_, ?_⟩
  · rw [ConLeche.byteListCons, WD_app, WD_app, WD_app]
    refine ⟨⟨⟨by simp, by simp, ?_⟩, hbw, ?_⟩, hl.1, ?_⟩
    · simpa [Level.eval] using appliesTo_of_mem_piV fr.supp.cons (IsTy_univ 1) fr.supp.u
    · simp only [eval_app, eval_const, List.map_cons, List.map_nil, Level.eval, hbe]
      exact appliesTo_of_mem_piV hc1 fr.supp.uTy hbm
    · simp only [eval_app, eval_const, List.map_cons, List.map_nil, Level.eval, hbe, hl.2]
      exact appliesTo_of_mem_piV hc2 fr.supp.listTy (byteListVal_mem fr.supp fr.ofNat xs)
  · simp only [ConLeche.byteListCons, eval_app, eval_const, List.map_cons, List.map_nil,
      Level.eval, hbe, hl.2, byteListVal_cons, hkk]

/-- `ByteArray.IsValidUTF8` of a literal byte list's byte array: graded, a proposition. -/
theorem valid {l : Expr} {xs : List UInt8}
    (hl : WellDenoted M φ σ ρ₀ l ∧ eval M φ σ ρ₀ l = byteListVal M xs) :
    WellDenoted M φ σ ρ₀ (.app (.const ConLeche.byteArrayIsValidUTF8Name [])
        (ConLeche.byteArrayOfList l)) ∧
      eval M φ σ ρ₀ (.app (.const ConLeche.byteArrayIsValidUTF8Name [])
        (ConLeche.byteArrayOfList l)) =
        SetTheory.app (M ConLeche.byteArrayIsValidUTF8Name []) (baVal M (byteListVal M xs)) ∧
      SetTheory.app (M ConLeche.byteArrayIsValidUTF8Name []) (baVal M (byteListVal M xs)) ∈ˢ
        (univ 0 : V) := by
  have hlm := byteListVal_mem fr.supp fr.ofNat xs
  have ha1 := app_mem_piV fr.supp.amk fr.supp.u
  have ha2 := app_mem_piV ha1 hlm
  have hba := app_mem_piV fr.supp.bmk ha2
  refine ⟨?_, ?_, app_mem_piV fr.validHead hba⟩
  · simp only [ConLeche.byteArrayOfList, WD_app, WD_const, eval_app, eval_const, List.map_cons,
      List.map_nil, Level.eval, true_and, hl.2]
    exact ⟨⟨⟨appliesTo_of_mem_piV fr.supp.amk (IsTy_univ 1) fr.supp.u, hl.1,
      appliesTo_of_mem_piV ha1 fr.supp.listTy hlm⟩,
      appliesTo_of_mem_piV fr.supp.bmk fr.supp.arrTy ha2⟩,
      appliesTo_of_mem_piV fr.validHead fr.supp.baTy hba⟩
  · simp only [ConLeche.byteArrayOfList, eval_app, eval_const, List.map_cons, List.map_nil,
      Level.eval, hl.2]

/-- **A fired `Nat.ble` hypothesis** at two numerals in order (`BleFrame.hyp`). -/
theorem hyp {a b : Expr} {x y : Nat} (hxy : x ≤ y)
    (ha : WellDenoted M φ σ ρ₀ a ∧ eval M φ σ ρ₀ a = natLitVal M x)
    (hb : WellDenoted M φ σ ρ₀ b ∧ eval M φ σ ρ₀ b = natLitVal M y) :
    WellDenotedTy M φ σ ρ₀ (.app (.app (.app (.const eqName [.succ .zero])
        (.const ConLeche.boolName [])) (.app (.app (.const ConLeche.natBleName []) a) b))
        (.const ConLeche.boolTrueName [])) ∧
      (pt : V) ∈ˢ eval M φ σ ρ₀ (.app (.app (.app (.const eqName [.succ .zero])
        (.const ConLeche.boolName [])) (.app (.app (.const ConLeche.natBleName []) a) b))
        (.const ConLeche.boolTrueName [])) :=
  fr.toBle.hyp hxy ha hb

end StrFrame

/-! ## The statements' frames and placements -/

section Leaves
variable {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V}

theorem fvarsOk_app {f a : Expr} (hf : FvarsOk M φ σ f) (ha : FvarsOk M φ σ a) :
    FvarsOk M φ σ (.app f a) := by
  intro l hl
  simp only [Expr.fvarLeaves, List.mem_append] at hl
  rcases hl with hl | hl
  · exact hf l hl
  · exact ha l hl

theorem fvarsOk_fvar {i : Nat} {ty : Expr} (hi : σ i ∈ˢ eval M φ σ ρ₀ ty)
    (hty : WellDenotedTy M φ σ ρ₀ ty) (h : FvarsOk M φ σ ty) : FvarsOk M φ σ (.fvar i ty) := by
  intro l hl
  simp only [Expr.fvarLeaves, List.mem_cons] at hl
  rcases hl with rfl | hl
  · exact ⟨hi, hty⟩
  · exact h l hl

theorem fvarsOk_closed {e : Expr} (h : e.hasFvar = false) : FvarsOk M φ σ e := by
  intro l hl
  rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar h] at hl
  exact absurd hl (List.not_mem_nil)

end Leaves

theorem leavesBounded_app {f a : Expr} (hf : Expr.LeavesBounded f) (ha : Expr.LeavesBounded a) :
    Expr.LeavesBounded (.app f a) := by
  intro l hl
  simp only [Expr.fvarLeaves, List.mem_append] at hl
  rcases hl with hl | hl
  · exact hf l hl
  · exact ha l hl

theorem leavesBounded_fvar {i : Nat} {ty : Expr} (hb : ty.looseBVarsBounded 0 = true)
    (h : Expr.LeavesBounded ty) : Expr.LeavesBounded (.fvar i ty) := by
  intro l hl
  simp only [Expr.fvarLeaves, List.mem_cons] at hl
  rcases hl with rfl | hl
  · exact hb
  · exact h l hl

theorem leavesBounded_closed {e : Expr} (h : e.hasFvar = false) : Expr.LeavesBounded e := by
  intro l hl
  rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar h] at hl
  exact absurd hl (List.not_mem_nil)

theorem wscoped_app {d : Nat} {f a : Expr} (hf : Expr.WScoped d f) (ha : Expr.WScoped d a) :
    Expr.WScoped d (.app f a) := by
  simp only [Expr.WScoped]; exact ⟨hf, ha⟩

theorem wscoped_fvar {d i : Nat} {ty : Expr} (hi : i < d) (h : Expr.WScoped i ty) :
    Expr.WScoped d (.fvar i ty) := by
  simp only [Expr.WScoped]; exact ⟨hi, h⟩

/-- **The valuation of a certificate's variables**: `n`, `l`, then the point in the hypothesis
slots. -/
noncomputable def strVars (x l : V) : Nat → V :=
  fun i => if i = 0 then x else if i = 1 then l else pt

namespace StrFrame

variable {M : Name → List Nat → V} (fr : StrFrame M) {φ : Name → Nat}
include fr

/-- A variable leaf at its annotation, placed. -/
theorem leafOk {σ : Nat → V} (h0 : σ 0 ∈ˢ natN M) (h1 : σ 1 ∈ˢ byteListN M) {i : Nat}
    (hi : i = 0 ∨ i = 1) :
    σ i ∈ˢ eval M φ σ ρ₀ (strLeafTy i) ∧ WellDenotedTy M φ σ ρ₀ (strLeafTy i) := by
  rcases hi with rfl | rfl
  · exact ⟨by simpa [strLeafTy] using h0, by simp [strLeafTy], by
      simpa [strLeafTy] using fr.supp.natTy⟩
  · refine ⟨by simpa [strLeafTy, Level.eval] using h1, ?_, by
      simpa [strLeafTy, Level.eval] using fr.supp.listTy⟩
    show WellDenoted M φ σ ρ₀ (.app (.const ConLeche.listName [.zero])
      (.const ConLeche.uint8Name []))
    simp only [WD_app, WD_const, eval_const, List.map_cons, List.map_nil, Level.eval, true_and]
    exact appliesTo_of_mem_piV fr.supp.list (IsTy_univ 1) fr.supp.u

/-- A fragment term, placed. -/
theorem fragOk {σ : Nat → V} (h0 : σ 0 ∈ˢ natN M) (h1 : σ 1 ∈ˢ byteListN M) {e : Expr}
    (he : strFrag e = true) : FvarsOk M φ σ e := by
  intro l hl
  obtain ⟨hi, hty⟩ := (strFrag_syntax e he).1 l hl
  rw [hty]
  exact fr.leafOk h0 h1 hi

/-- **A one-code-point certificate, on values**: at a valuation placing `n` in `Nat`, `l` at a
literal byte list `xs`, and the point in the hypothesis slots, with the hypotheses graded types
holding the point, the certificate's runs make `IsValidUTF8` of the byte list `B` denotes hold
where it holds of `xs`. -/
theorem step (hwf : EnvWF env) (hinf : InferClaimV env M φ) (hde : DefEqClaimV env M φ)
    {hyps : List Expr} {L B proof : Expr}
    (hfacts : ConLeche.StrCertFacts .verified env
      (2, hyps, .forallE (.app (.const ConLeche.byteArrayIsValidUTF8Name [])
        (ConLeche.byteArrayOfList L)) (.app (.const ConLeche.byteArrayIsValidUTF8Name [])
        (ConLeche.byteArrayOfList B))) proof)
    (hsL : strFrag L = true) (hsB : strFrag B = true)
    (hshape : (∃ h1, hyps = [h1]) ∨ ∃ h1 h2, hyps = [h1, h2])
    {σ : Nat → V} (h0 : σ 0 ∈ˢ natN M) (h1 : σ 1 ∈ˢ byteListN M) (h2 : σ 2 = pt)
    (h3 : σ 3 = pt)
    (hhyps : ∀ h ∈ hyps, strFrag h = true ∧ WellDenotedTy M φ σ ρ₀ h ∧
      (pt : V) ∈ˢ eval M φ σ ρ₀ h)
    {xs zs : List UInt8}
    (hL : WellDenoted M φ σ ρ₀ L ∧ eval M φ σ ρ₀ L = byteListVal M xs)
    (hB : WellDenoted M φ σ ρ₀ B ∧ eval M φ σ ρ₀ B = byteListVal M zs)
    (ih : (pt : V) ∈ˢ SetTheory.app (M ConLeche.byteArrayIsValidUTF8Name [])
      (baVal M (byteListVal M xs))) :
    (pt : V) ∈ˢ SetTheory.app (M ConLeche.byteArrayIsValidUTF8Name [])
      (baVal M (byteListVal M zs)) := by
  have hg := hfacts.1
  simp only [ConLeche.strCertGuard, Bool.and_eq_true, Bool.not_eq_true'] at hg
  obtain ⟨⟨⟨⟨⟨hpb, hpf⟩, -⟩, -⟩, -⟩, -⟩ := hg
  -- the conclusion
  obtain ⟨vL, hvL⟩ : ∃ vL : Expr, vL = .app (.const ConLeche.byteArrayIsValidUTF8Name [])
    (ConLeche.byteArrayOfList L) := ⟨_, rfl⟩
  obtain ⟨vB, hvB⟩ : ∃ vB : Expr, vB = .app (.const ConLeche.byteArrayIsValidUTF8Name [])
    (ConLeche.byteArrayOfList B) := ⟨_, rfl⟩
  rw [← hvL, ← hvB] at hfacts
  have hsvL : strFrag vL = true := by simp [hvL, strFrag, ConLeche.byteArrayOfList, hsL]
  have hsvB : strFrag vB = true := by simp [hvB, strFrag, ConLeche.byteArrayOfList, hsB]
  have hsE : strFrag (.forallE vL vB) = true := by simp [strFrag, hsvL, hsvB]
  obtain ⟨wdL, evL, uL⟩ := fr.valid hL
  obtain ⟨wdB, evB, uB⟩ := fr.valid hB
  rw [← hvL] at wdL evL
  rw [← hvB] at wdB evB
  have hbB := (strFrag_syntax vB hsvB).2.1
  have hpush : ∀ x, eval M φ σ (push x ρ₀) vB = eval M φ σ ρ₀ vB :=
    fun x => eval_closed (hbB 0) _ _
  have hE : WellDenotedTy M φ σ ρ₀ (.forallE vL vB) := by
    refine ⟨?_, by rw [eval_forallE]; exact IsTy_piV⟩
    rw [WD_forallE]
    refine ⟨wdL, by rw [evL]; exact IsTy_of_mem_univ uL, fun x _ => ?_, fun x _ => ?_⟩
    · exact (WD_closed (hbB 0) _ _).mp wdB
    · rw [hpush, evB]; exact IsTy_of_mem_univ uB
  -- the applied proof
  have hlt0 := strLeafTy_closed 0
  have hlt1 := strLeafTy_closed 1
  have hpre : Expr.WScoped 4 (.app (.app proof (.fvar 0 (strLeafTy 0))) (.fvar 1 (strLeafTy 1)))
      ∧ Expr.LeavesBounded (.app (.app proof (.fvar 0 (strLeafTy 0))) (.fvar 1 (strLeafTy 1)))
      ∧ FvarsOk M φ σ (.app (.app proof (.fvar 0 (strLeafTy 0))) (.fvar 1 (strLeafTy 1))) := by
    obtain ⟨o0, t0⟩ := fr.leafOk (φ := φ) h0 h1 (i := 0) (Or.inl rfl)
    obtain ⟨o1, t1⟩ := fr.leafOk (φ := φ) h0 h1 (i := 1) (Or.inr rfl)
    exact ⟨wscoped_app (wscoped_app (Expr.WScoped.of_not_hasFvar hpf)
        (wscoped_fvar (by omega) (Expr.WScoped.of_not_hasFvar hlt0.1)))
        (wscoped_fvar (by omega) (Expr.WScoped.of_not_hasFvar hlt1.1)),
      leavesBounded_app (leavesBounded_app (leavesBounded_closed hpf)
        (leavesBounded_fvar hlt0.2 (leavesBounded_closed hlt0.1)))
        (leavesBounded_fvar hlt1.2 (leavesBounded_closed hlt1.1)),
      fvarsOk_app (fvarsOk_app (fvarsOk_closed hpf) (fvarsOk_fvar o0 t0 (fvarsOk_closed hlt0.1)))
        (fvarsOk_fvar o1 t1 (fvarsOk_closed hlt1.1))⟩
  have hyp1 : ∀ {i : Nat} {h : Expr}, h ∈ hyps → 2 ≤ i → σ i = pt →
      Expr.WScoped (i + 1) (.fvar i h) ∧ Expr.LeavesBounded (.fvar i h) ∧
        FvarsOk M φ σ (.fvar i h) := by
    intro i h hm hi hσ
    obtain ⟨hs, hT, hpt⟩ := hhyps h hm
    obtain ⟨hl, hb, hw⟩ := strFrag_syntax h hs
    refine ⟨wscoped_fvar (by omega) (hw i hi), leavesBounded_fvar (hb 0) ?_,
      fvarsOk_fvar (by rw [hσ]; exact hpt) hT (fr.fragOk h0 h1 hs)⟩
    intro l hm'
    rw [(hl l hm').2]; exact (strLeafTy_closed _).2
  have hFA : Frame 4 (ConLeche.strCertApplied proof 2 hyps) ∧
      FvarsOk M φ σ (ConLeche.strCertApplied proof 2 hyps) := by
    rcases hshape with ⟨g1, rfl⟩ | ⟨g1, g2, rfl⟩
    · obtain ⟨w1, b1, o1⟩ := hyp1 (i := 2) (h := g1) (by simp) (Nat.le_refl _) h2
      show Frame 4 (.app (.app (.app proof (.fvar 0 (strLeafTy 0))) (.fvar 1 (strLeafTy 1)))
          (.fvar 2 g1)) ∧ FvarsOk M φ σ (.app (.app (.app proof (.fvar 0 (strLeafTy 0)))
          (.fvar 1 (strLeafTy 1))) (.fvar 2 g1))
      refine ⟨⟨wscoped_app hpre.1 (w1.mono (by omega)), ?_, leavesBounded_app hpre.2.1 b1⟩,
        fvarsOk_app hpre.2.2 o1⟩
      simp [Expr.looseBVarsBounded, hpb]
    · obtain ⟨w1, b1, o1⟩ := hyp1 (i := 2) (h := g1) (by simp) (Nat.le_refl _) h2
      obtain ⟨w2, b2, o2⟩ := hyp1 (i := 3) (h := g2) (by simp) (by omega) h3
      show Frame 4 (.app (.app (.app (.app proof (.fvar 0 (strLeafTy 0)))
          (.fvar 1 (strLeafTy 1))) (.fvar 2 g1)) (.fvar 3 g2)) ∧
        FvarsOk M φ σ (.app (.app (.app (.app proof (.fvar 0 (strLeafTy 0)))
          (.fvar 1 (strLeafTy 1))) (.fvar 2 g1)) (.fvar 3 g2))
      refine ⟨⟨wscoped_app (wscoped_app hpre.1 (w1.mono (by omega))) w2, ?_,
        leavesBounded_app (leavesBounded_app hpre.2.1 b1) b2⟩,
        fvarsOk_app (fvarsOk_app hpre.2.2 o1) o2⟩
      simp [Expr.looseBVarsBounded, hpb]
  obtain ⟨w, hw⟩ := strCertValue hwf hinf hde hfacts hFA.1 hFA.2 (strFrag_frame hsE)
    (fr.fragOk h0 h1 hsE) hE
  simp only [eval_forallE, hpush, evL, evB] at hw
  have hap := app_mem_piV hw ih
  have hpt := mem_univ_zero uB hap
  rw [hpt] at hap
  exact hap

end StrFrame

namespace StrFrame

variable {M : Name → List Nat → V} (fr : StrFrame M) {φ : Name → Nat}
include fr

/-- **The empty list's certificate, on values.** -/
theorem base (hwf : EnvWF env) (hinf : InferClaimV env M φ) (hde : DefEqClaimV env M φ)
    {proof : Expr}
    (hfacts : ConLeche.StrCertFacts .verified env
      (0, [], .app (.const ConLeche.byteArrayIsValidUTF8Name [])
        (ConLeche.byteArrayOfList ConLeche.byteListNil)) proof) :
    (pt : V) ∈ˢ SetTheory.app (M ConLeche.byteArrayIsValidUTF8Name [])
      (baVal M (byteListVal M [])) := by
  have hg := hfacts.1
  simp only [ConLeche.strCertGuard, Bool.and_eq_true, Bool.not_eq_true'] at hg
  obtain ⟨⟨⟨⟨⟨hpb, hpf⟩, -⟩, -⟩, -⟩, -⟩ := hg
  let σ : Nat → V := strVars (natLitVal M 0) (byteListVal M [])
  have h0 : σ 0 ∈ˢ natN M := fr.natMem 0
  have h1 : σ 1 ∈ˢ byteListN M := byteListVal_mem fr.supp fr.ofNat []
  have hs : strFrag (.app (.const ConLeche.byteArrayIsValidUTF8Name [])
      (ConLeche.byteArrayOfList ConLeche.byteListNil)) = true := by
    simp [strFrag, ConLeche.byteArrayOfList, ConLeche.byteListNil]
  obtain ⟨wd, ev, u⟩ := fr.valid (φ := φ) (σ := σ) fr.nil
  have hFA : Frame 4 (ConLeche.strCertApplied proof 0 []) :=
    ⟨Expr.WScoped.of_not_hasFvar hpf, hpb, leavesBounded_closed hpf⟩
  obtain ⟨w, hw⟩ := strCertValue hwf hinf hde hfacts (σ := σ) hFA (fvarsOk_closed hpf)
    (strFrag_frame hs) (fr.fragOk h0 h1 hs) ⟨wd, by rw [ev]; exact IsTy_of_mem_univ u⟩
  simp only at hw
  rw [ev] at hw
  have hpt := mem_univ_zero u hw
  rw [hpt] at hw
  exact hw

end StrFrame

/-- A variable, at its value. -/
theorem var_val {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V} {i : Nat}
    {ty : Expr} {v : V} (h : σ i = v) :
    WellDenoted M φ σ ρ₀ (.fvar i ty) ∧ eval M φ σ ρ₀ (.fvar i ty) = v :=
  ⟨by simp, by simpa using h⟩

/-- **The certificates' frame, from the model and the certificates' environment guard.** -/
theorem strFrame_of (m : EnvModel V env) (hg : ConLeche.strCertEnvGuard env = true) :
    StrFrame m.M := by
  unfold ConLeche.strCertEnvGuard at hg
  simp only [Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true] at hg
  obtain ⟨⟨⟨hsup, hAdd, hDiv, hMod, hBle, hEq, -, -⟩, -⟩, hIV⟩ := hg
  have hct : ∀ n ci, env.find? n = some ci → ConstTy m.M ci := fun _ _ hf => m.constTyS hf
  obtain ⟨ciA, hfA⟩ := Option.isSome_iff_exists.mp hAdd
  obtain ⟨ciD, hfD⟩ := Option.isSome_iff_exists.mp hDiv
  obtain ⟨ciM, hfM⟩ := Option.isSome_iff_exists.mp hMod
  obtain ⟨ciB, hfB⟩ := Option.isSome_iff_exists.mp hBle
  -- an operation's value, in its pinned type
  have head : ∀ {c : Name} {ci : ConstantInfo},
      (c ∈ ConLeche.natOpNames ∨ c ∈ ConLeche.natDivModNames) → env.find? c = some ci →
      ConLeche.natOpTyPinned env c ci.toConstantVal.type = true ∧
        ∀ ty : Expr, ci.toConstantVal.type = ty →
          m.M c [] ∈ˢ eval m.M (ConLeche.Level.assign [] []) σ₀ ρ₀ ty := by
    intro c ci hc hf
    obtain ⟨-, hpins⟩ := natOpGuardS m hc hf
    obtain ⟨_, hfc, hlpc⟩ := ConLeche.natOpDepsOk_inv hpins c (ConLeche.mem_natOpDeps_self hc)
    rw [hf] at hfc
    obtain rfl := Option.some.inj hfc
    refine ⟨ConLeche.natOpTyPinned_of_deps hc hpins hf, fun ty hty => ?_⟩
    have hmem := (m.const_ty c ci hf [] (by rw [hlpc]; rfl)).2
    rw [hty, hlpc] at hmem
    exact hmem
  have natHead : ∀ {c : Name} {ci : ConstantInfo},
      (c ∈ ConLeche.natOpNames ∨ c ∈ ConLeche.natDivModNames) →
      ¬(c = ConLeche.natBeqName ∨ c = ConLeche.natBleName) → c ≠ ConLeche.natPredName →
      env.find? c = some ci →
      m.M c [] ∈ˢ piV (natN m.M) fun _ => piV (natN m.M) fun _ => natN m.M := by
    intro c ci hc hnb hnp hf
    obtain ⟨hpin, hmem⟩ := head hc hf
    obtain ⟨cod, hty, -, hn⟩ := natOpTyPinned_shape_bin hnp hpin
    have h := hmem _ hty
    rw [hn hnb] at h
    simpa using h
  obtain ⟨hpinB, hmemB⟩ := head (Or.inl (by decide)) hfB
  obtain ⟨codB, htyB, hcodB⟩ := ConLeche.Semantics.natOpTyPinned_binaryE (by decide) hpinB
  obtain ⟨rfl, ciBo, hfBo, hlpBo, htyBo⟩ := ConLeche.Semantics.natOpCod_ble hcodB
  obtain ⟨ciE, hfE, hlE⟩ := m.laws.basis_pinned.eqStored hEq
  have hIVm : m.M ConLeche.byteArrayIsValidUTF8Name [] ∈ˢ
      piV (m.M ConLeche.byteArrayName []) fun _ => (univ 0 : V) := by
    cases hf : env.find? ConLeche.byteArrayIsValidUTF8Name with
    | none => rw [hf] at hIV; exact nomatch hIV
    | some ci =>
      rw [hf] at hIV
      obtain ⟨hlp, hty⟩ := ConLeche.isValidUTF8TyOk_inv hIV
      have hmem := (m.const_ty _ ci hf [] (by rw [hlp]; rfl)).2
      rw [hty] at hmem
      simpa [Level.eval] using hmem
  exact
    { supp := byteSupp_of m.laws.nat_heads hct (ConLeche.byteArraySupported_of_lit hsup)
      ofNat := byteSuppOfNat_of hct hsup
      validHead := hIVm
      binHead := by
        rintro c (rfl | rfl | rfl)
        · exact natHead (Or.inl (by decide)) (by decide) (by decide) hfA
        · exact natHead (Or.inr (by decide)) (by decide) (by decide) hfD
        · exact natHead (Or.inr (by decide)) (by decide) (by decide) hfM
      bleHead := by simpa [htyB] using hmemB _ rfl
      boolU := by
        have h := (m.const_ty _ ciBo hfBo [] (by rw [hlpBo]; rfl)).2
        rw [htyBo] at h
        simpa [Level.eval] using h
      add := natOpS_add m.laws.nat_ops m.laws.nat_heads hfA
      div := natOpS_div m.laws.nat_ops m.laws.nat_heads m.laws.div_mod hfD
      mod := natOpS_mod m.laws.nat_ops m.laws.nat_heads m.laws.div_mod hfM
      ble := natOpS_ble m.laws.nat_ops m.laws.nat_heads hfB
      eqLaw := fun A a b hA ha hb => m.laws.eq_law ciE _ hfE hlE 1 A a b hA ha hb }

namespace StrFrame

variable {M : Name → List Nat → V} (fr : StrFrame M) {φ : Name → Nat} {σ : Nat → V}
include fr

/-- A leading or middle byte's formula `(e / d) % m + k` on a numeral. -/
theorem lead {e : Expr} {x : Nat}
    (he : WellDenoted M φ σ ρ₀ e ∧ eval M φ σ ρ₀ e = natLitVal M x) (d m k : Nat) :
    WellDenoted M φ σ ρ₀ (.app (.app (.const ConLeche.natAddName [])
        (.app (.app (.const ConLeche.natModName [])
          (.app (.app (.const ConLeche.natDivName []) e) (.lit (.natVal d))))
          (.lit (.natVal m)))) (.lit (.natVal k))) ∧
      eval M φ σ ρ₀ (.app (.app (.const ConLeche.natAddName [])
        (.app (.app (.const ConLeche.natModName [])
          (.app (.app (.const ConLeche.natDivName []) e) (.lit (.natVal d))))
          (.lit (.natVal m)))) (.lit (.natVal k))) = natLitVal M (x / d % m + k) :=
  fr.bin (Or.inl rfl) fr.add (fr.bin (Or.inr (Or.inr rfl)) fr.mod
    (fr.bin (Or.inr (Or.inl rfl)) fr.div he (fr.lit d)) (fr.lit m)) (fr.lit k)

/-- The trailing byte's formula `e % 64 + 128` on a numeral. -/
theorem tail {e : Expr} {x : Nat}
    (he : WellDenoted M φ σ ρ₀ e ∧ eval M φ σ ρ₀ e = natLitVal M x) :
    WellDenoted M φ σ ρ₀ (.app (.app (.const ConLeche.natAddName [])
        (.app (.app (.const ConLeche.natModName []) e) (.lit (.natVal 64))))
        (.lit (.natVal 128))) ∧
      eval M φ σ ρ₀ (.app (.app (.const ConLeche.natAddName [])
        (.app (.app (.const ConLeche.natModName []) e) (.lit (.natVal 64))))
        (.lit (.natVal 128))) = natLitVal M (x % 64 + 128) :=
  fr.bin (Or.inl rfl) fr.add (fr.bin (Or.inr (Or.inr rfl)) fr.mod he (fr.lit 64)) (fr.lit 128)

end StrFrame

/-! ## Every Lean string's bytes are valid -/

/-- **The UTF-8 bytes of every Lean string are valid** (`StrLaw`'s third component): at the
model of the environment before `String`, where its UTF-8 certificates checked, the point lies
in `ByteArray.IsValidUTF8`'s value at the byte array literal of every string's bytes.  An
induction on the bytes' certificate chain (`Utf8Cert.chain_string`): the empty list's
certificate, then per code point the certificate of its range, at the valuation placing `n` at
the code point's numeral and `l` at the tail's byte list. -/
theorem strValidS_of_certs (m : EnvModel V env) (hoff : OffBase env m.M)
    (hrun : ConLeche.Semantics.StrCertRun env) :
    ∀ s : String, pt ∈ˢ SetTheory.app (m.M ConLeche.byteArrayIsValidUTF8Name [])
      (ConLeche.byteLitVal m.M s.toUTF8) := by
  obtain ⟨hg, ps, -, hchk⟩ := hrun
  have fr := strFrame_of m hg
  have hruns := ConLeche.checkStrCerts_inv hchk
  generalize ps.stringProofs = prs at hruns
  simp only [ConLeche.strCertStmts] at hruns
  cases hruns with | cons f0 r => cases r with | cons f1 r => cases r with | cons f2 r =>
    cases r with | cons f3 r => cases r with | cons f4 r => cases r with | cons f5 r =>
  have hinf : InferClaimV env m.M (fun _ => 0) := inferClaimV m hoff _
  have hde : DefEqClaimV env m.M (fun _ => 0) := defEqClaimV m hoff _
  have key : ∀ l, Utf8Cert.Chain l → (pt : V) ∈ˢ SetTheory.app
      (m.M ConLeche.byteArrayIsValidUTF8Name []) (baVal m.M (byteListVal m.M l)) := by
    intro l hc
    induction hc with
    | nil => exact fr.base m.wf hinf hde f0
    | c1 n l hn _ ih =>
      let σ : Nat → V := strVars (natLitVal m.M n) (byteListVal m.M l)
      have hx := var_val (M := m.M) (φ := fun _ => 0) (σ := σ)
        (i := 0) (v := natLitVal m.M n) (ty := .const ConLeche.natName []) rfl
      exact fr.step m.wf hinf hde f1 (by decide) (by decide) (Or.inl ⟨_, rfl⟩)
        (σ := σ) (fr.natMem n) (byteListVal_mem fr.supp fr.ofNat l) rfl rfl
        (by
          simp only [List.mem_singleton]
          rintro h rfl
          exact ⟨by decide, fr.hyp hn hx (fr.lit 127)⟩)
        (var_val rfl)
        (fr.cons (by omega) hx (var_val rfl)) ih
    | c2 n l hlo hhi _ ih =>
      let σ : Nat → V := strVars (natLitVal m.M n) (byteListVal m.M l)
      have hx := var_val (M := m.M) (φ := fun _ => 0) (σ := σ)
        (i := 0) (v := natLitVal m.M n) (ty := .const ConLeche.natName []) rfl
      exact fr.step m.wf hinf hde f2 (by decide) (by decide) (Or.inr ⟨_, _, rfl⟩)
        (σ := σ) (fr.natMem n) (byteListVal_mem fr.supp fr.ofNat l) rfl rfl
        (by
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro h (rfl | rfl)
          · exact ⟨by decide, fr.hyp hlo (fr.lit 128) hx⟩
          · exact ⟨by decide, fr.hyp hhi hx (fr.lit 2047)⟩)
        (var_val rfl)
        (fr.cons (by omega) (fr.lead hx 64 32 192) (fr.cons (by omega) (fr.tail hx)
          (var_val rfl))) ih
    | c3a n l hlo hhi _ ih =>
      let σ : Nat → V := strVars (natLitVal m.M n) (byteListVal m.M l)
      have hx := var_val (M := m.M) (φ := fun _ => 0) (σ := σ)
        (i := 0) (v := natLitVal m.M n) (ty := .const ConLeche.natName []) rfl
      exact fr.step m.wf hinf hde f3 (by decide) (by decide) (Or.inr ⟨_, _, rfl⟩)
        (σ := σ) (fr.natMem n) (byteListVal_mem fr.supp fr.ofNat l) rfl rfl
        (by
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro h (rfl | rfl)
          · exact ⟨by decide, fr.hyp hlo (fr.lit 2048) hx⟩
          · exact ⟨by decide, fr.hyp hhi hx (fr.lit 55295)⟩)
        (var_val rfl)
        (fr.cons (by omega) (fr.lead hx 4096 16 224) (fr.cons (by omega) (fr.lead hx 64 64 128)
          (fr.cons (by omega) (fr.tail hx) (var_val rfl)))) ih
    | c3b n l hlo hhi _ ih =>
      let σ : Nat → V := strVars (natLitVal m.M n) (byteListVal m.M l)
      have hx := var_val (M := m.M) (φ := fun _ => 0) (σ := σ)
        (i := 0) (v := natLitVal m.M n) (ty := .const ConLeche.natName []) rfl
      exact fr.step m.wf hinf hde f4 (by decide) (by decide) (Or.inr ⟨_, _, rfl⟩)
        (σ := σ) (fr.natMem n) (byteListVal_mem fr.supp fr.ofNat l) rfl rfl
        (by
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro h (rfl | rfl)
          · exact ⟨by decide, fr.hyp hlo (fr.lit 57344) hx⟩
          · exact ⟨by decide, fr.hyp hhi hx (fr.lit 65535)⟩)
        (var_val rfl)
        (fr.cons (by omega) (fr.lead hx 4096 16 224) (fr.cons (by omega) (fr.lead hx 64 64 128)
          (fr.cons (by omega) (fr.tail hx) (var_val rfl)))) ih
    | c4 n l hlo hhi _ ih =>
      let σ : Nat → V := strVars (natLitVal m.M n) (byteListVal m.M l)
      have hx := var_val (M := m.M) (φ := fun _ => 0) (σ := σ)
        (i := 0) (v := natLitVal m.M n) (ty := .const ConLeche.natName []) rfl
      exact fr.step m.wf hinf hde f5 (by decide) (by decide) (Or.inr ⟨_, _, rfl⟩)
        (σ := σ) (fr.natMem n) (byteListVal_mem fr.supp fr.ofNat l) rfl rfl
        (by
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro h (rfl | rfl)
          · exact ⟨by decide, fr.hyp hlo (fr.lit 65536) hx⟩
          · exact ⟨by decide, fr.hyp hhi hx (fr.lit 1114111)⟩)
        (var_val rfl)
        (fr.cons (by omega) (fr.lead hx 262144 8 240)
          (fr.cons (by omega) (fr.lead hx 4096 64 128) (fr.cons (by omega) (fr.lead hx 64 64 128)
          (fr.cons (by omega) (fr.tail hx) (var_val rfl))))) ih
  intro s
  rw [byteLitVal_eq]
  exact key _ (Utf8Cert.chain_string s)

end ConLeche.Model
