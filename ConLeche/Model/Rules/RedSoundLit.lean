module

public import ConLeche.Model.Rules.Kit
import ConLeche.Model.Rules.RedSound
import ConLeche.Model.Env.OfListLaws
import ConLeche.Model.Rules.CertsSound
import ConLeche.Model.Rules.InferSoundByte
import ConLeche.Model.Rules.InferSoundStr
import ConLeche.Verify.StrLitExpr
import ConLeche.Verify.InferLemmas

public section

/-!
# The literal accelerations and the structural projection over `eval` (task NOTERM, wave B)

The rest of `Model/Rules/RedSound.lean`'s ι-free rules: `natSucc`, `natOp` and `proj`, at
the conditional motive `RedSem`.  The literal steps: the argument lies in `Nat` because the
redex is not the point (so neither is its head, whose graph fixes the domain:
`arg_mem_of_head`), and the literal lies in `Nat` too, so the two are equal even where the
argument is the point (`IsTy.eq_of_ne_pt`).  The successor step is then `natLitVal`'s own
clause; the binary step is the literal tier's row (`NatOpRow`).
-/

namespace ConLeche.Model.Rules
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (Env Expr Name Level ConstantVal ConstantInfo ProjEntry ρ₀)
open ConLeche.SetTheory.Tower (TeleS FitsS)
open ConLeche.Rules

universe w

variable {V : Type w} [SetTheory V] {φ : Name → Nat}

/-- The successor packing at the reduced argument. -/
theorem Red.natSucc_sound {env : Env} (m : EnvModel V env) (hin : RulesInputs m φ) {d : Nat}
    {a w : Expr} {n : Nat} (hst : ConLeche.natLitStored env = true)
    (hw : RedSem m.M φ d a w) (hn : ConLeche.rawNatLit? w = some n) :
    RedSem m.M φ d (.app (.const ConLeche.natSuccName []) a) (.lit (.natVal (n + 1))) := by
  intro hf
  have hsup := hin.natLitSupported hst
  obtain ⟨-, -, hsw⟩ := hw (Frame.app hf).2
  obtain ⟨hfr, hsubr⟩ := frame_atom (d := d) (e := .lit (.natVal (n + 1)))
    (by simp [Expr.fvarLeaves]) (by simp [Expr.WScoped]) (by simp [Expr.looseBVarsBounded])
  refine ⟨hfr, hsubr _, fun σ hσ hg hne => ?_⟩
  rw [WD_app] at hg
  obtain ⟨-, hga, hap⟩ := hg
  obtain ⟨hz, hs, hN⟩ := m.laws.nat_heads hsup
  simp only [eval_app, eval_const, List.map_nil] at hap hne ⊢
  obtain ⟨-, hwN⟩ := rawNatLit_facts (φ := φ) m.laws.nat_heads hsup hn σ ρ₀
  have haN := arg_mem_of_head hap hne hs
  have heqw : eval m.M φ σ ρ₀ a = eval m.M φ σ ρ₀ w :=
    hN.eq_of_ne_pt haN hwN fun hane _ => (hsw σ (hσ.of_subset LeavesSub.app_arg) hga hane).2
  rw [heqw, eval_rawNatLit hn] at hap ⊢
  exact ⟨⟨(natLit_facts hz hs hN n).1, hap⟩, rfl⟩

/-- The binary row at the reduced arguments. -/
theorem Red.natOp_sound {env : Env} (m : EnvModel V env) (hin : RulesInputs m φ) {d : Nat}
    {c : Name} {a wa b wb r : Expr} {n₁ n₂ : Nat}
    (hc : c ∈ natBinOpNames)
    (hwa : RedSem m.M φ d a wa) (hn₁ : ConLeche.rawNatLit? wa = some n₁)
    (hwb : RedSem m.M φ d b wb) (hn₂ : ConLeche.rawNatLit? wb = some n₂)
    (hr : ConLeche.natOpResult c n₁ n₂ = some r) :
    RedSem m.M φ d (.app (.app (.const c []) a) b) r := by
  intro hf
  obtain ⟨hff, hfb⟩ := Frame.app hf
  obtain ⟨-, -, hsa⟩ := hwa (Frame.app hff).2
  obtain ⟨-, -, hsb⟩ := hwb hfb
  obtain ⟨hfr, hsubr⟩ : Frame d r ∧ ∀ (x : Expr), LeavesSub r x := by
    rcases ConLeche.natOpResult_shape hr with ⟨k, rfl⟩ | ⟨bn, rfl⟩
    · exact frame_atom (by simp [Expr.fvarLeaves]) (by simp [Expr.WScoped])
        (by simp [Expr.looseBVarsBounded])
    · exact frame_atom (by simp [Expr.fvarLeaves]) (by simp [Expr.WScoped])
        (by simp [Expr.looseBVarsBounded])
  refine ⟨hfr, hsubr _, fun σ hσ hg hne => ?_⟩
  have hg0 := hg
  rw [WD_app] at hg
  obtain ⟨hg1, hgb, hap2⟩ := hg
  rw [WD_app] at hg1
  obtain ⟨-, hga, hap1⟩ := hg1
  have hne0 := hne
  simp only [eval_app, eval_const, List.map_nil] at hap1 hap2 hne
  have hne₁ : SetTheory.app (m.M c []) (eval m.M φ σ ρ₀ a) ≠ pt := fun h =>
    hne (by rw [h, app_pt])
  have hcne : m.M c [] ≠ pt := fun h => hne₁ (by rw [h, app_pt])
  obtain ⟨hsup, b₁, b₂, X, hmem⟩ := hin.nat_op_head hc hcne
  obtain ⟨-, -, hN⟩ := m.laws.nat_heads hsup
  obtain ⟨hgwa, hwaN⟩ := rawNatLit_facts (φ := φ) m.laws.nat_heads hsup hn₁ σ ρ₀
  obtain ⟨hgwb, hwbN⟩ := rawNatLit_facts (φ := φ) m.laws.nat_heads hsup hn₂ σ ρ₀
  have hb₁ : b₁ ≠ 0 := fun h => hcne (eq_pt_of_mem_piR_zero (h ▸ hmem))
  have haN := arg_mem_of_head hap1 hne₁ hmem
  have hbN := arg_mem_of_head hap2 hne (app_mem_piR_pos hb₁ hmem haN)
  have heqa : eval m.M φ σ ρ₀ a = eval m.M φ σ ρ₀ wa :=
    hN.eq_of_ne_pt haN hwaN fun hane _ =>
      (hsa σ (hσ.of_subset (LeavesSub.trans LeavesSub.app_arg LeavesSub.app_fn)) hga hane).2
  have heqb : eval m.M φ σ ρ₀ b = eval m.M φ σ ρ₀ wb :=
    hN.eq_of_ne_pt hbN hwbN fun hbne _ => (hsb σ (hσ.of_subset LeavesSub.app_arg) hgb hbne).2
  have hev : eval m.M φ σ ρ₀ (.app (.app (.const c []) a) b) =
      eval m.M φ σ ρ₀ (.app (.app (.const c []) wa) wb) := by
    simp only [eval_app, heqa, heqb]
  have hgsw : WellDenoted m.M φ σ ρ₀ (.app (.app (.const c []) wa) wb) := by
    rw [WD_app, WD_app]
    simp only [eval_app, eval_const, List.map_nil, ← heqa, ← heqb]
    exact ⟨⟨by simp, hgwa, hap1⟩, hgwb, hap2⟩
  obtain ⟨hgr, heqr⟩ := hin.nat_op hc hn₁ hn₂ hr σ hgsw (hev ▸ hne0)
  exact ⟨hgr, hev.trans heqr⟩

/-- **A string literal is its constructor form** (lean4#16917): `String.ofByteArray b"…"` applied
to the literal's own second field.  No rule of the checker builds the form; the literal
projection's soundness (`Red.strProj_sound`) reads it.  The literal means `String.ofByteArray` of its bytes and the point
(`strLitVal`), so the two agree where that field is the point: `String`'s tower entry at field 1
(`TowerEntryLaw` (B), `strTableOk`) gives a fitting constructor application's field 2 as its
second argument, the point, wherever it is not the point already.  Grading: the literal's own
(`StrLitOk`) and the entry's typing law (A) for the field. -/
theorem Red.strLit_sound {env : Env} (m : EnvModel V env) (hin : RulesInputs m φ) {d : Nat}
    {s : String} (hst : ConLeche.strLitStored env = true) (ht : ConLeche.strTableOk env = true) :
    RedSem m.M φ d (.lit (.strVal s)) (ConLeche.strLitToConstructor s) := by
  intro _
  obtain ⟨hfr, hsub⟩ := frame_atom (d := d) (ConLeche.strLitToConstructor_fvarLeaves s)
    (ConLeche.strLitToConstructor_WScoped s d) (ConLeche.strLitToConstructor_looseBVars s 0)
  refine ⟨hfr, hsub _, fun σ _ _ hne => ?_⟩
  have hsup := hin.strLitSupported hst
  obtain ⟨-, hV, hval⟩ := m.laws.str_law ht
  obtain ⟨hok, hm, hty⟩ := strLit_facts m hsup hV hval s
  obtain ⟨-, ciS, ciO, -, -, hfO, gO⟩ := ConLeche.strLitSupported_inv hsup
  obtain ⟨-, hTO⟩ := ConLeche.stringOfByteArrayTyOk_inv gO
  obtain ⟨hbok, hbm, -⟩ := byteLit_facts m (ConLeche.strLitSupported_inv hsup).1 s.toUTF8
  -- `String`'s tower entry at field 1
  obtain ⟨e, hfp, hc, hnP, hnF, hlps⟩ := ConLeche.strTableOk_inv ht
  obtain ⟨-, -, -, -, cvC, iT, hfC, -, hlaw⟩ := (m.laws.tower_ok φ).entry _ _ _ hfp
  obtain ⟨hA, hB⟩ := hlaw [] (by rw [hlps]; rfl)
  rw [hc, hfO] at hfC
  have hcv : cvC = ciO.toConstantVal := by cases hfC; rfl
  subst hcv
  have hne' : strLitVal m.M s ≠ pt := by simpa using hne
  -- its field 2 is the point
  have hfield : ConLeche.field 2 (strLitVal m.M s) = pt := by
    by_cases hp : ConLeche.field 2 (strLitVal m.M s) = pt
    · exact hp
    · have hfits : FitsS (teleS m.M φ 2 (ciO.toConstantVal.type.instantiateLevelParams
          ciO.toConstantVal.levelParams [])) [ConLeche.byteLitVal m.M s.toUTF8, pt] := by
        rw [hTO]
        exact ⟨hbm, hval s, trivial⟩
      have h := hB [ConLeche.byteLitVal m.M s.toUTF8, pt] (by simp [hnP, hnF])
        (by rw [hc]; exact ⟨hok.2.1, hok.2.2, trivial⟩) (by simpa [hnP, hnF] using hfits)
        (by rw [hc]; exact hp)
      rw [hc, hnP] at h
      exact h
  have hfok : FieldOk 2 (strLitVal m.M s) :=
    (hA [] (strLitVal m.M s) (by simp [hnP]) trivial (IsTy.ne_pt hty) hm (.inr hne')).1
  refine ⟨(WD_strLitToConstructor m.M φ σ ρ₀ s).mpr
    ⟨⟨hbok, hok.2.1⟩, ⟨hok, hfok⟩, by rw [hfield]; exact hok.2.2⟩, ?_⟩
  exact (eval_strLitToConstructor_of_field m.M φ σ ρ₀ hfield).symm

/-- A byte array literal reading, graded and in the stored `ByteArray`. -/
theorem rawByteLit_facts {env : Env} (m : EnvModel V env)
    (hsup : ConLeche.byteLitSupported env = true) {w : Expr} {b : ByteArray}
    (hn : ConLeche.rawByteLit? w = some b) (σ : Nat → V) :
    WellDenoted m.M φ σ ρ₀ w ∧ eval m.M φ σ ρ₀ w = ConLeche.byteLitVal m.M b ∧
      eval m.M φ σ ρ₀ w ∈ˢ m.M ConLeche.byteArrayName [] ∧
      IsTy (m.M ConLeche.byteArrayName []) := by
  match w, hn with
  | .lit (.byteArrayVal _), rfl =>
    obtain ⟨hok, hm, hty⟩ := byteLit_facts m hsup b
    exact ⟨by simpa using hok, by simp, by simpa using hm, hty⟩

/-- **`ByteArray.size` at the reduced argument.** -/
theorem Red.byteSize_sound {env : Env} (m : EnvModel V env) (hin : RulesInputs m φ) {d : Nat}
    {a w : Expr} {b : ByteArray} (hst : ConLeche.byteLitStored env = true)
    (hw : RedSem m.M φ d a w) (hn : ConLeche.rawByteLit? w = some b) :
    RedSem m.M φ d (.app (.const ConLeche.byteArraySizeName []) a) (.lit (.natVal b.size)) := by
  intro hf
  have hsup := hin.byteLitSupported hst
  obtain ⟨-, -, hsw⟩ := hw (Frame.app hf).2
  obtain ⟨hfr, hsubr⟩ := frame_atom (d := d) (e := .lit (.natVal b.size))
    (by simp [Expr.fvarLeaves]) (by simp [Expr.WScoped]) (by simp [Expr.looseBVarsBounded])
  refine ⟨hfr, hsubr _, fun σ hσ hg hne => ?_⟩
  rw [WD_app] at hg
  obtain ⟨-, hga, hap⟩ := hg
  simp only [eval_app, eval_const, List.map_nil] at hap hne ⊢
  have hcne : m.M ConLeche.byteArraySizeName [] ≠ pt := fun h => hne (by rw [h, app_pt])
  obtain ⟨hmem, hval⟩ := (hin.byte_op hsup).1 hcne
  obtain ⟨-, hweq, hwBA, hBA⟩ := rawByteLit_facts m hsup hn σ
  have haBA := arg_mem_of_head hap hne (by unfold piV at hmem; exact hmem)
  have heqa : eval m.M φ σ ρ₀ a = eval m.M φ σ ρ₀ w :=
    hBA.eq_of_ne_pt haBA hwBA fun hane _ => (hsw σ (hσ.of_subset LeavesSub.app_arg) hga hane).2
  rw [heqa, hweq, hval]
  obtain ⟨hz, hs, hN⟩ := m.laws.nat_heads (ConLeche.byteLitSupported_inv hsup).1
  exact ⟨(natLit_facts hz hs hN b.size).1, rfl⟩

/-- **`ByteArray.getAsNat!` at the reduced arguments.** -/
theorem Red.byteGet_sound {env : Env} (m : EnvModel V env) (hin : RulesInputs m φ) {d : Nat}
    {a wa i wi : Expr} {b : ByteArray} {n : Nat} (hst : ConLeche.byteLitStored env = true)
    (hwa : RedSem m.M φ d a wa) (hna : ConLeche.rawByteLit? wa = some b)
    (hwi : RedSem m.M φ d i wi) (hni : ConLeche.rawNatLit? wi = some n) :
    RedSem m.M φ d (.app (.app (.const ConLeche.byteArrayGetAsNatName []) a) i)
      (.lit (.natVal (ConLeche.byteGetAsNat b n))) := by
  intro hf
  have hsup := hin.byteLitSupported hst
  have hnat := (ConLeche.byteLitSupported_inv hsup).1
  obtain ⟨hff, hfb⟩ := Frame.app hf
  obtain ⟨-, -, hsa⟩ := hwa (Frame.app hff).2
  obtain ⟨-, -, hsi⟩ := hwi hfb
  obtain ⟨hfr, hsubr⟩ := frame_atom (d := d) (e := .lit (.natVal (ConLeche.byteGetAsNat b n)))
    (by simp [Expr.fvarLeaves]) (by simp [Expr.WScoped]) (by simp [Expr.looseBVarsBounded])
  refine ⟨hfr, hsubr _, fun σ hσ hg hne => ?_⟩
  rw [WD_app] at hg
  obtain ⟨hg1, hgi, hap2⟩ := hg
  rw [WD_app] at hg1
  obtain ⟨-, hga, hap1⟩ := hg1
  simp only [eval_app, eval_const, List.map_nil] at hap1 hap2 hne ⊢
  have hne₁ : SetTheory.app (m.M ConLeche.byteArrayGetAsNatName []) (eval m.M φ σ ρ₀ a) ≠ pt :=
    fun h => hne (by rw [h, app_pt])
  have hcne : m.M ConLeche.byteArrayGetAsNatName [] ≠ pt := fun h => hne₁ (by rw [h, app_pt])
  obtain ⟨hmem, hval⟩ := (hin.byte_op hsup).2 hcne
  obtain ⟨-, hweq, hwBA, hBA⟩ := rawByteLit_facts m hsup hna σ
  obtain ⟨-, hwiN⟩ := rawNatLit_facts (φ := φ) m.laws.nat_heads hnat hni σ ρ₀
  obtain ⟨-, -, hN⟩ := m.laws.nat_heads hnat
  have haBA := arg_mem_of_head hap1 hne₁ (by unfold piV at hmem; exact hmem)
  have hmem2 := app_mem_piV hmem haBA
  have hiN := arg_mem_of_head hap2 hne (by unfold piV at hmem2; exact hmem2)
  have heqa : eval m.M φ σ ρ₀ a = eval m.M φ σ ρ₀ wa :=
    hBA.eq_of_ne_pt haBA hwBA fun hane _ =>
      (hsa σ (hσ.of_subset (LeavesSub.trans LeavesSub.app_arg LeavesSub.app_fn)) hga hane).2
  have heqi : eval m.M φ σ ρ₀ i = eval m.M φ σ ρ₀ wi :=
    hN.eq_of_ne_pt hiN hwiN fun hine _ => (hsi σ (hσ.of_subset LeavesSub.app_arg) hgi hine).2
  rw [heqa, heqi, hweq, eval_rawNatLit hni, hval]
  obtain ⟨hz, hs, hN'⟩ := m.laws.nat_heads hnat
  exact ⟨(natLit_facts hz hs hN' _).1, rfl⟩

/-- **The structural projection**: the tower law's ι clause at the arity-checked spine.  A
projection that is not the point has a scrutinee that is not (`field_pt`), whose spine the
arity-checked walk then fits. -/
theorem Red.proj_sound {env : Env} (m : EnvModel V env) {d : Nat} {sn : Name} {i : Nat}
    {e : Expr} {entry : ProjEntry} {us : List Level} {cvC : ConstantVal}
    {nP nF : Nat} {cT : Name}
    (hent : env.findProj? sn i = some entry)
    (hhead : e.getAppFn = .const entry.ctor us)
    (hi : i < entry.numFields)
    (hlen : e.getAppArgs.length = entry.numParams + entry.numFields)
    (hus : us.length = entry.levelParams.length)
    (hctor : env.find? entry.ctor = some (.ctorInfo cvC nP nF cT))
    (hcerts : TeleAritySem m.M φ d
      (cvC.type.instantiateLevelParams cvC.levelParams us) e.getAppArgs) :
    RedSem m.M φ d (.proj sn i e)
      (e.getAppArgs.getD (entry.numParams + i) (.bvar 0)) := by
  intro hf
  obtain ⟨hws, hb, hLb⟩ := hf
  simp only [Expr.WScoped] at hws
  simp only [Expr.looseBVarsBounded] at hb
  have hsube : LeavesSub e (.proj sn i e) := fun l hl => by simpa [Expr.fvarLeaves] using hl
  have hfe : Frame d e := ⟨hws, hb, fun l hl => hLb l (hsube l hl)⟩
  -- the tower entry's laws
  obtain ⟨-, -, -, -, cvC₀, iT, hfC, hlpsC, hlaw⟩ :=
    (m.laws.tower_ok φ).entry sn i entry hent
  obtain rfl : cvC₀ = cvC := by
    obtain ⟨rfl, -, -⟩ :=
      ConstantInfo.ctorInfo.inj (Option.some.inj (hfC.symm.trans hctor))
    rfl
  obtain ⟨-, hB⟩ := hlaw us hus
  have he₃ : e = Expr.mkAppN (.const entry.ctor us) e.getAppArgs := by
    rw [← hhead]; exact (ConLeche.Expr.mkAppN_getApp e).symm
  have hidx : entry.numParams + i < e.getAppArgs.length := by rw [hlen]; omega
  have hmemArg : e.getAppArgs.getD (entry.numParams + i) (.bvar 0) ∈ e.getAppArgs :=
    ConLeche.getD_mem hidx
  have hspine := Frame.spine hfe
  obtain ⟨hfF, hsF⟩ := hspine _ hmemArg
  have hlpus : us.length = (ConstantInfo.ctorInfo cvC₀ entry.numParams
      entry.numFields iT).toConstantVal.levelParams.length := by
    show us.length = cvC₀.levelParams.length
    rw [hlpsC]; exact hus
  obtain ⟨hnfC, hbdC⟩ := storedType_closed m.wf hfC us
  refine ⟨hfF, LeavesSub.trans hsF hsube, fun σ hσ hg hne => ?_⟩
  obtain ⟨hfTC, -, hσTC⟩ := frame_closed (d := d) (M := m.M) (φ := φ) (σ := σ) hnfC hbdC
  obtain ⟨hstrip, hfitA⟩ := hcerts hfTC (fun x hx => (hspine x hx).1)
  rw [WD_proj] at hg
  obtain ⟨hge, -⟩ := hg
  have hge' := hge
  rw [he₃, WD_mkAppN_iff] at hge'
  obtain ⟨-, hgas, hsp⟩ := hge'
  have hev : eval m.M φ σ ρ₀ e =
      appList (m.M entry.ctor (lv φ us)) (e.getAppArgs.map (eval m.M φ σ ρ₀)) := by
    have h := eval_mkAppN_appList (M := m.M) (φ := φ) (σ := σ) ρ₀
      (.const entry.ctor us) e.getAppArgs
    rw [← he₃, eval_const] at h
    exact h
  rw [eval_const] at hsp
  obtain ⟨hTCw, hmemC⟩ := m.const_at hfC hlpus φ σ ρ₀
  rw [eval_const] at hmemC
  have hne' : eval m.M φ σ ρ₀ e ≠ pt := fun h => hne (by rw [eval_proj, h, field_pt])
  obtain ⟨hfitσ, -⟩ := hfitA σ hσTC (fun x hx => hσ.of_subset
      (LeavesSub.trans (hspine x hx).2 hsube)) hTCw.1 hgas _ hmemC hsp (hev ▸ hne')
  have hfit₀ : FitsS (teleS m.M φ (e.getAppArgs.map (eval m.M φ σ ρ₀)).length
      (cvC₀.type.instantiateLevelParams cvC₀.levelParams us))
      (e.getAppArgs.map (eval m.M φ σ ρ₀)) := by
    rw [List.length_map]
    unfold teleS
    rw [evalTele_fvar_irrel σ₀ σ _ _
      (e := cvC₀.type.instantiateLevelParams cvC₀.levelParams us) hnfC]
    exact hfitσ
  have hproj := hB _ (by rw [List.length_map, hlen]) hsp hfit₀
    (by rw [← hev]; exact hne)
  refine ⟨hgas _ hmemArg, ?_⟩
  rw [eval_proj, hev, hproj]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hidx, Option.map_some, Option.getD_some]

/-- **A string literal's projection** (lean4#16917): field 0 of `String` at a string literal is
the byte array literal of its bytes.  The literal means its constructor form
(`Red.strLit_sound`), whose projection is its first argument by `String`'s tower entry at field
0 (`Red.proj_sound`; the constructor's telescope is `String.ofByteArray`'s pinned type). -/
theorem Red.strProj_sound {env : Env} (m : EnvModel V env) (hin : RulesInputs m φ) {d : Nat}
    {s : String} (hst : ConLeche.strLitStored env = true) (ht : ConLeche.strTableOk env = true) :
    RedSem m.M φ d (.proj ConLeche.stringName 0 (.lit (.strVal s)))
      (.lit (.byteArrayVal s.toUTF8)) := by
  refine Red.trans_sound (Red.projArg_sound (Red.strLit_sound m hin hst ht)) ?_
  obtain ⟨e, hfp, hc, hnP, hnF, hlps⟩ := ConLeche.strTableOk_inv0 ht
  obtain ⟨-, -, -, -, cvC, iT, hfC, -, -⟩ := (m.laws.tower_ok φ).entry _ _ _ hfp
  obtain ⟨-, ciS, ciO, -, -, hfO, gO⟩ :=
    ConLeche.strLitSupported_inv (hin.strLitSupported hst)
  obtain ⟨hlO, hTO⟩ := ConLeche.stringOfByteArrayTyOk_inv gO
  rw [hc, hfO] at hfC
  obtain rfl := Option.some.inj hfC
  simp only [ConstantInfo.toConstantVal] at hlO hTO
  have h := Red.proj_sound m (φ := φ) (d := d) (e := ConLeche.strLitToConstructor s) (us := []) hfp
    (by simp [ConLeche.strLitToConstructor, Expr.getAppFn, hc]) (by omega)
    (by simp [ConLeche.strLitToConstructor, Expr.getAppArgs, hnP, hnF]) (by simp [hlps])
    (by rw [hc]; exact hfO)
    (teleArity_sound (by rw [hlO, hTO]; rfl))
  simpa [ConLeche.strLitToConstructor, Expr.getAppArgs, hnP] using h

/-- **The old string-literal rule** (task #662): where `ofListOn` holds, a string literal means
its old constructor form `String.ofList [Char.ofNat c₁, …]`, graded — the environment's two laws,
each checked by its own name's certificates (`ofListLaw_of`), and the form's grading and value
(`WD_strLitOfList`). -/
theorem Red.strOfList_soundU {env : Env} (m : EnvModel V env) {d : Nat} {s : String}
    (ho : ConLeche.ofListOn env = true) :
    RedSemU m.M φ d (.lit (.strVal s)) (ConLeche.strLitOfList s) := by
  intro _
  obtain ⟨hfr, hsub⟩ := frame_atom (d := d) (ConLeche.strLitOfList_fvarLeaves s)
    (ConLeche.strLitOfList_WScoped d s) (ConLeche.strLitOfList_looseBVars s 0)
  refine ⟨hfr, hsub _, fun σ _ _ => ?_⟩
  obtain ⟨hok, hval⟩ := ofListLaw_of m.laws.str_of_list m.laws.char_of_nat ho s
  have h := WD_strLitOfList (M := m.M) (φ := φ) (σ := σ) (ρ := ρ₀) s
  exact ⟨h.1.mpr hok, by rw [h.2, hval, eval_strLit]⟩

/-- **A byte array literal's projection** (lean4#16917): field 0 of `ByteArray` at a byte array
literal is its field `byteLitData`.  The literal means its constructor form `ByteArray.mk
(byteLitData b)` (`Red.byteLit_soundU`), whose projection is its argument by `ByteArray`'s
tower entry at field 0 (`Red.proj_sound`; the constructor's telescope is `ByteArray.mk`'s pinned
type). -/
theorem Red.byteProj_sound {env : Env} (m : EnvModel V env) (hin : RulesInputs m φ) {d : Nat}
    {b : ByteArray} (hst : ConLeche.byteLitStored env = true)
    (ht : ConLeche.byteTableOk env = true) :
    RedSem m.M φ d (.proj ConLeche.byteArrayName 0 (.lit (.byteArrayVal b)))
      (ConLeche.byteLitData b) := by
  refine Red.trans_sound (Red.projArg_sound Red.byteLit_soundU.cond) ?_
  obtain ⟨e, hfp, hc, hnP, hnF, hlps⟩ := ConLeche.byteTableOk_inv ht
  obtain ⟨-, -, -, -, cvC, iT, hfC, -, -⟩ := (m.laws.tower_ok φ).entry _ _ _ hfp
  obtain ⟨-, -, ciBM, -, -, -, -, -, -, -, -, -, hfBM, gBM, -⟩ :=
    ConLeche.byteLitSupported_inv (hin.byteLitSupported hst)
  obtain ⟨hlBM, hTBM⟩ := ConLeche.byteArrayMkTyOk_inv gBM
  rw [hc, hfBM] at hfC
  obtain rfl := Option.some.inj hfC
  simp only [ConstantInfo.toConstantVal] at hlBM hTBM
  have h := Red.proj_sound m (φ := φ) (d := d) (e := ConLeche.byteLitToConstructor b) (us := []) hfp
    (by simp [ConLeche.byteLitToConstructor, Expr.getAppFn, hc]) (by omega)
    (by simp [ConLeche.byteLitToConstructor, Expr.getAppArgs, hnP, hnF]) (by simp [hlps])
    (by rw [hc]; exact hfBM)
    (teleArity_sound (by rw [hlBM, hTBM]; rfl))
  simpa [ConLeche.byteLitToConstructor, Expr.getAppArgs, hnP] using h

end ConLeche.Model.Rules
