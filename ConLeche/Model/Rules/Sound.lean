module

public import ConLeche.Model.Rules.Inputs
import ConLeche.Model.Rules.RedSound
import ConLeche.Model.Rules.RedSoundLit
import ConLeche.Model.Rules.IotaSound
import ConLeche.Model.Rules.DefEqSound
import ConLeche.Model.Rules.UnitSound
import ConLeche.Model.Rules.RecEtaSound
import ConLeche.Model.Rules.InferSound
import ConLeche.Model.Rules.InferSoundG
import ConLeche.Model.Rules.InferSoundStr
import ConLeche.Model.Rules.InferSoundByte
import ConLeche.Model.Rules.GuardSound
import ConLeche.Model.Rules.FormerSound
import ConLeche.Model.Rules.CertsSound
import ConLeche.Model.Rules.ProofFastSound
import ConLeche.Verify.Level

public section

/-!
# The soundness of derivations over `eval` (task NOTERM, wave B)

`Model/Rules/Sound.lean` on the new motives: **derivation ⇒ claim**, by one mutual structural
recursion over the relations.  Every case is one per-rule lemma of `Model/Rules/*` applied to
the recursive calls.  The ι step reads the model's constructor-arity law
(`EnvModel.ctor_arity`): the checker does not compare a fired constructor's level count.
The model is an `EnvModel`; the inputs it does not carry are `RulesInputs` (the literal
kinds and the binary operations' rows).
-/

namespace ConLeche.Model.Rules
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche (Env Expr Name Level ConstantVal ProjEntry ρ₀)
open ConLeche.Rules

universe w

variable {V : Type w} [SetTheory V] {env : Env} {φ : Name → Nat}

mutual

theorem red_sound (m : EnvModel V env) (hin : RulesInputs m φ) :
    ∀ {d : Nat} {e e' : Expr}, Red env d e e' → RedSem m.M φ d e e'
  | _, _, _, .refl => Red.refl_sound
  | _, _, _, .trans h₁ h₂ => Red.trans_sound (red_sound m hin h₁) (red_sound m hin h₂)
  | _, _, _, .appFn h => Red.appFn_sound (red_sound m hin h)
  | _, _, _, .projArg h => Red.projArg_sound (red_sound m hin h)
  | _, _, _, .beta => Red.beta_sound
  | _, _, _, .zeta => Red.zeta_sound
  | _, _, _, .delta h => Red.delta_sound m h
  | _, _, _, .natLit _ => Red.natLit_soundU.cond
  | _, _, _, .strProj h ht => Red.strProj_sound m hin h ht
  | _, _, _, .strOfList h => (Red.strOfList_soundU m h).cond
  | _, _, _, .byteProj h ht => Red.byteProj_sound m hin h ht
  | _, _, _, .proj hent hhead hi hlen hus hctor hcerts =>
    Red.proj_sound m hent hhead hi hlen hus hctor (teleArity_sound hcerts)
  | _, _, _, .natSucc hsup hw hn => Red.natSucc_sound m hin hsup (red_sound m hin hw) hn
  | _, _, _, .natOp hc hwa hn₁ hwb hn₂ hr =>
    Red.natOp_sound m hin hc (red_sound m hin hwa) hn₁ (red_sound m hin hwb) hn₂ hr
  | _, _, _, .byteSize hst hw hn => Red.byteSize_sound m hin hst (red_sound m hin hw) hn
  | _, _, _, .byteGet hst hwa hna hwi hni =>
    Red.byteGet_sound m hin hst (red_sound m hin hwa) hna (red_sound m hin hwi) hni
  | _, _, _, .iota hhead hrec hlen hus hmajor hmhead hctor hrule hmlen hcase hlv
      hparams hcertR hcertC hres hidx =>
    Red.iota_sound m hhead hrec hlen hus (red_sound m hin hmajor) hmhead hctor hrule hmlen
      (iotaCaseS_sound m hin (m.wf.ctorHead hctor).choose_spec hcase) hlv
      (fun hc => defEqList_sound m hin (hparams hc)) (teleArity_sound hcertR)
      (fun h3 => certsF_sound m hin (hcertC h3)) hres
      (fun h3 hne => defEqList_sound m hin (hidx h3 hne)) (m.ctor_arity _ _ _ _ _ hctor)
  | _, _, _, .rescueK hrec hk hctor hind htm htmaj hthead hlv hnP hfab hws
      hb hlv' _ _ htp http hv hv0 =>
    Red.rescueK_sound m hrec hk hctor hind (infer_sound m hin htm)
      (red_sound m hin htmaj) hthead hlv hnP hfab hws hb hlv' (infer_sound m hin htp)
      (prop_pt_io m hin http rfl (infer_sound m hin http) hv (red_sound m hin hv)
        (ConLeche.Level.isEquiv_sound hv0 φ))
  | _, _, _, .rescueAnd hrec hctor hind htm htmaj hthead hlen hlv hslots
      hfab hws hb hlv' _ _ htp http hv hv0 =>
    Red.rescueAnd_sound m hrec hctor hind (infer_sound m hin htm)
      (red_sound m hin htmaj) hthead hlen hlv hslots hfab hws hb hlv'
      (infer_sound m hin htp)
      (prop_pt_io m hin http rfl (infer_sound m hin http) hv (red_sound m hin hv)
        (ConLeche.Level.isEquiv_sound hv0 φ))
  | _, _, _, .rescueEta hrec hctor hind heta htm htmaj hthead hlen hlv
      hfab hws hb hlv' =>
    Red.rescueEta_sound m hrec hctor hind heta (infer_sound m hin htm)
      (red_sound m hin htmaj) htmaj hthead hlen hlv hfab hws hb hlv'

theorem defeq_sound (m : EnvModel V env) (hin : RulesInputs m φ) :
    ∀ {d : Nat} {a b : Expr}, DefEq env d a b → DefEqSem m.M φ d a b
  | _, _, _, .refl => DefEq.refl_sound
  | _, _, _, .symm h => DefEq.symm_sound (defeq_sound m hin h)
  | _, _, _, .redL hr h => DefEq.redL_sound (red_sound m hin hr) (defeq_sound m hin h)
  | _, _, _, .sort h => DefEq.sort_sound h
  | _, _, _, .fvar => DefEq.fvar_sound
  | _, _, _, .const h => DefEq.const_sound h
  | _, _, _, .natZero => DefEq.natZero_sound
  | _, _, _, .natSucc h => DefEq.natSucc_sound (defeq_sound m hin h)
  | _, _, _, .forallE hty hbody =>
    DefEq.forallE_sound (defeq_sound m hin hty) (defeq_sound m hin hbody)
  | _, _, _, .lams h => DefEq.lams_sound (defEqLams_sound m hin h)
  | _, _, _, .app hf ha => DefEq.app_sound (defeq_sound m hin hf) (defeq_sound m hin ha)
  | _, _, _, .proj h => DefEq.proj_sound (defeq_sound m hin h)
  | _, _, _, .proofFast ha hb => DefEq.proofFast_sound m ha hb
  | _, _, _, .proofIrrel hta htta hu hu0 _ _ _ _ =>
    DefEq.proofIrrel_sound (infer_sound m hin hta)
      (prop_pt_io m hin htta rfl (infer_sound m hin htta) hu (red_sound m hin hu)
        (ConLeche.Level.isEquiv_sound hu0 φ))
  | _, _, _, .unitLike hta hwta hnA hu htb hwtb hnB hd =>
    DefEq.unitLike_sound (infer_sound m hin hta) (red_sound m hin hwta) hwta hnA
      (unitLike_sound m hin hu) (infer_sound m hin htb) (red_sound m hin hwtb) hwtb hnB
      (defeq_sound m hin hd)
  | _, _, _, .etaExpand hna hnb hta htb hd hex =>
    DefEq.etaExpand_sound hna hnb (infer_sound m hin hta) (infer_sound m hin htb)
      (defeq_sound m hin hd) (defEqExpand_sound m hin hex)
  | _, _, _, .recEta hnb htb hx hd =>
    DefEq.recEta_sound hnb (infer_sound m hin htb) (recEtaTele_sound m hin hx)
      (defeq_sound m hin hd)
  | _, _, _, .eta hneu htb hwtb hty hbody ht₁ htB =>
    DefEq.eta_sound hneu (infer_sound m hin htb) (red_sound m hin hwtb)
      (defeq_sound m hin hty) (defeq_sound m hin hbody) (infer_sound m hin ht₁)
      (defeq_sound m hin htB)
  | _, _, _, .structEta htb hwtb hhead hctor hlen hthead hind htbl heta hetaCtor
      htlen hlv hlps hus hparams hfields =>
    DefEq.structEta_sound m (infer_sound m hin htb) (red_sound m hin hwtb) hwtb hhead
      hctor hlen hthead hind htbl heta hetaCtor htlen hlv hlps hus
      (defEqList_sound m hin hparams) (defEqList_sound m hin hfields)

theorem recEtaTele_sound (m : EnvModel V env) (hin : RulesInputs m φ) :
    ∀ {d : Nat} {f T e : Expr}, RecEtaTele env d f T e → RecEtaTeleSem m.M φ d f T e
  | _, _, _, _, .done hr hi hd =>
    RecEtaTele.done_sound (red_sound m hin hr) (infer_sound m hin hi) (defeq_sound m hin hd)
  | _, _, _, _, .step hr h =>
    RecEtaTele.step_sound (red_sound m hin hr) (recEtaTele_sound m hin h)

theorem defEqExpand_sound (m : EnvModel V env) (hin : RulesInputs m φ) :
    ∀ {d : Nat} {a b T : Expr}, DefEqExpand env d a b T → DefEqExpandSem m.M φ d a b T
  | _, _, _, _, .done h => DefEqExpand.done_sound (defeq_sound m hin h)
  | _, _, _, _, .step h => DefEqExpand.step_sound (defEqExpand_sound m hin h)

theorem unitLike_sound (m : EnvModel V env) (hin : RulesInputs m φ) :
    ∀ {d : Nat} {T : Expr}, UnitLike env d T → UnitLikeSem m.M φ d T
  | _, _, .pi hr h => UnitLike.pi_sound (red_sound m hin hr) (unitLike_sound m hin h)
  | _, _, .struct hr hsh hf =>
    UnitLike.struct_sound m (red_sound m hin hr) hsh (unitFields_sound m hin hf)

theorem unitFields_sound (m : EnvModel V env) (hin : RulesInputs m φ) :
    ∀ {d : Nat} {tele : Expr} {n : Nat}, UnitFields env d tele n →
      UnitFieldsSem m.M φ d tele n
  | _, _, _, .nil => UnitFields.nil_sound
  | _, _, _, .prop htt hu hz h =>
    UnitFields.prop_sound
      (prop_pt_io m hin htt rfl (infer_sound m hin htt) hu (red_sound m hin hu)
        (ConLeche.Level.isEquiv_sound hz φ))
      (unitFields_sound m hin h)
  | _, _, _, .unit hu h =>
    UnitFields.unit_sound (unitLike_sound m hin hu) (unitFields_sound m hin h)

theorem defEqLams_sound (m : EnvModel V env) (hin : RulesInputs m φ) :
    ∀ {d : Nat} {a b : Expr}, DefEqLams env d a b → DefEqLamsSem m.M φ d a b
  | _, _, _, .refl => DefEqLams.refl_sound
  | _, _, _, .inner hty hbody ht₁ ht₂ ht =>
    DefEqLams.inner_sound (defeq_sound m hin hty) (defeq_sound m hin hbody)
      (infer_sound m hin ht₁) (infer_sound m hin ht₂) (defeq_sound m hin ht)
  | _, _, _, .outer hty hbody =>
    DefEqLams.outer_sound (defeq_sound m hin hty) (defEqLams_sound m hin hbody)

theorem infer_sound (m : EnvModel V env) (hin : RulesInputs m φ) :
    ∀ {g : Grade} {d : Nat} {e t : Expr}, Infer env g d e t → InferSem m.M φ g d e t
  | _, _, _, _, .sort => Infer.sort_sound.toSem
  | _, _, _, _, .fvar h => (Infer.fvar_sound h).toSem
  | _, _, _, _, .const hf hus => (Infer.const_sound m hf hus).toSem
  | _, _, _, _, .natLit h => (Infer.natLit_sound m (hin.natLitSupported h)).toSem
  | _, _, _, _, .strLit h ht =>
    (Infer.strLit_sound m (hin.strLitSupported h) (m.laws.str_law ht).2.1
      (m.laws.str_law ht).2.2).toSem
  | _, _, _, _, .byteLit h _ => (Infer.byteLit_sound m (hin.byteLitSupported h)).toSem
  | _, _, _, _, .forallE hs hu hbs hv =>
    Infer.forallE_soundG (infer_sound m hin hs) (red_sound m hin hu) (fun _ => hu)
      (infer_sound m hin hbs) (red_sound m hin hv) (fun _ => hv)
  | _, _, _, _, .lam hs hu hbt =>
    Infer.lam_soundG (fun hg => infer_sound m hin (hs hg))
      (fun hg => red_sound m hin (hu hg)) (infer_sound m hin hbt)
  | _, _, _, _, .letE _ _ htv _ hb =>
    Infer.letE_soundG (fun hg => infer_sound m hin (htv hg)) (infer_sound m hin hb)
  | _, _, _, _, .app htf hw hta hd =>
    Infer.app_soundG (infer_sound m hin htf) (red_sound m hin hw) (fun _ => hw)
      (fun hg => infer_sound m hin (hta hg)) (fun hg => defeq_sound m hin (hd hg))
  | _, _, _, _, .proj htpe hte hhead hent hlen hus hg =>
    Infer.proj_soundG m (infer_sound m hin htpe) (red_sound m hin hte) (fun _ => hte) hhead
      hent hlen hus (projGuard_sound m hin hg)

/-- **Proof irrelevance at the io grade**: a type whose io-inferred sort reduces to a sort
evaluating to zero holds only the point in its io claim — by recursion over the type's own io
inference, whose ∀ case recurses into the ∀'s body (`propPt_forallE`). -/
theorem prop_pt_io (m : EnvModel V env) (hin : RulesInputs m φ) :
    ∀ {g : Grade} {d : Nat} {T tt : Expr}, Infer env g d T tt → g = .io →
      InferSem m.M φ g d T tt →
      ∀ {w : Level}, Red env d tt (.sort w) → RedSem m.M φ d tt (.sort w) →
        w.eval φ = 0 → PropPt m.M φ d T
  | _, _, _, _, .forallE _ _ hbs hv, rfl, hsem, _, hr, hrs, hw0 =>
    propPt_forallE hsem hrs hr hw0
      (prop_pt_io m hin hbs rfl (infer_sound m hin hbs) hv (red_sound m hin hv)
        (eval_zero_of_red_imax hr hw0))
  | _, _, _, _, .sort, rfl, hsem, _, hr, hrs, hw0 =>
    propPt_of_not_forallE hsem hrs hr hw0 (fun _ _ h => nomatch h)
  | _, _, _, _, .fvar _, rfl, hsem, _, hr, hrs, hw0 =>
    propPt_of_not_forallE hsem hrs hr hw0 (fun _ _ h => nomatch h)
  | _, _, _, _, .const _ _, rfl, hsem, _, hr, hrs, hw0 =>
    propPt_of_not_forallE hsem hrs hr hw0 (fun _ _ h => nomatch h)
  | _, _, _, _, .natLit _, rfl, hsem, _, hr, hrs, hw0 =>
    propPt_of_not_forallE hsem hrs hr hw0 (fun _ _ h => nomatch h)
  | _, _, _, _, .strLit _ _, rfl, hsem, _, hr, hrs, hw0 =>
    propPt_of_not_forallE hsem hrs hr hw0 (fun _ _ h => nomatch h)
  | _, _, _, _, .byteLit _ _, rfl, hsem, _, hr, hrs, hw0 =>
    propPt_of_not_forallE hsem hrs hr hw0 (fun _ _ h => nomatch h)
  | _, _, _, _, .lam _ _ _, rfl, hsem, _, hr, hrs, hw0 =>
    propPt_of_not_forallE hsem hrs hr hw0 (fun _ _ h => nomatch h)
  | _, _, _, _, .letE _ _ _ _ _, rfl, hsem, _, hr, hrs, hw0 =>
    propPt_of_not_forallE hsem hrs hr hw0 (fun _ _ h => nomatch h)
  | _, _, _, _, .app _ _ _ _, rfl, hsem, _, hr, hrs, hw0 =>
    propPt_of_not_forallE hsem hrs hr hw0 (fun _ _ h => nomatch h)
  | _, _, _, _, .proj _ _ _ _ _ _ _, rfl, hsem, _, hr, hrs, hw0 =>
    propPt_of_not_forallE hsem hrs hr hw0 (fun _ _ h => nomatch h)

theorem formerSort_sound (m : EnvModel V env) (hin : RulesInputs m φ) :
    ∀ {d n : Nat} {e : Expr} {s : Level}, FormerSort env d n e s → FormerSortSem m.M φ d n e s
  | _, _, _, _, .sort hr => FormerSort.sort_sound (red_sound m hin hr)
  | _, _, _, _, .pi hr hrest =>
    FormerSort.pi_sound (red_sound m hin hr) (formerSort_sound m hin hrest)

/-- The ι case split at the constructor's stored family name `T`. -/
theorem iotaCase_sound (m : EnvModel V env) (hin : RulesInputs m φ) {cvj : ConstantVal}
    {T : Name} {us₀ : List Level} (hh : cvj.type.piResult.getAppFn = .const T us₀) :
    ∀ {isK : Bool} {us : List Level} {c3 : Bool},
      IotaCase env isK T us c3 → IotaCaseSem env m.M φ isK cvj us c3
  | _, _, _, .three => IotaCase.three_sound
  | _, _, _, .k => IotaCase.k_sound
  | _, _, _, .never hfam hlen hnz =>
    IotaCase.never_sound (by rw [ctorTypeFamilyS_eq hh]; exact hfam) hlen hnz
  | _, _, _, .walk hfam hlen hnone hs hnv =>
    IotaCase.walk_sound m (by rw [ctorTypeFamilyS_eq hh]; exact hfam) hlen hnone
      (formerSort_sound m hin hs) hnv

theorem iotaCaseS_sound (m : EnvModel V env) (hin : RulesInputs m φ) {cvj : ConstantVal}
    {T : Name} {us₀ : List Level} (hh : cvj.type.piResult.getAppFn = .const T us₀) :
    ∀ {isK : Bool} {us : List Level} {c3 : Bool},
      IotaCaseS env isK T us c3 → IotaCaseSem env m.M φ isK cvj us c3
  | _, _, _, .stored hn => iotaNoCert_sem m hh hn
  | _, _, _, .use h => iotaCase_sound m hin hh h

theorem projGuard_sound (m : EnvModel V env) (hin : RulesInputs m φ) :
    ∀ {entry : ProjEntry} {us : List Level}, ProjGuard env entry us →
      ProjGuardSem env m.M φ entry us
  | _, _, .notProp hT hs hz => fun _ _ _ _ _ _ _ => .inl ⟨_, _, _, hT, hs, hz⟩
  | _, _, .prop _ _ _ hr hg => fun _ _ _ _ hfC hus _ =>
    .inr (.inl (rowsAt_of_rows m hfC hus hr (guardRows_sound m hin hg) rfl))
  | _, _, .never hT _ hs hnv => fun _ _ _ _ _ _ hl =>
    .inr (.inr ⟨_, _, _, hT, formerSort_tower m hT (hl _ _ hT) (formerSort_sound m hin hs),
      .inl (eval_ne_zero_of_isNever hnv φ)⟩)
  | _, _, .mayVanish hT _ hs _ hr hg => fun _ _ _ _ hfC hus hl =>
    .inr (.inr ⟨_, _, _, hT, formerSort_tower m hT (hl _ _ hT) (formerSort_sound m hin hs),
      if hz : Level.eval φ _ = 0 then
        .inr (by rw [hz]; exact rowsAt_of_rows m hfC hus hr (guardRows_sound m hin hg) hz)
      else .inl hz⟩)

theorem guardRows_sound (m : EnvModel V env) (hin : RulesInputs m φ) :
    ∀ {guardSort : Level} {rows : List (Nat × Expr)}, GuardRows env guardSort rows →
      GuardRowsSem (env := env) m.M φ guardSort rows
  | _, _, .nil => GuardRows.nil_sound
  | _, _, .row hi hr hz hrest =>
    GuardRows.row_sound (infer_sound m hin hi) (red_sound m hin hr) hr hz
      (guardRows_sound m hin hrest)

theorem certsF_sound (m : EnvModel V env) (hin : RulesInputs m φ) :
    ∀ {d : Nat} {ty : Expr} {args : List Expr}, CertsF env d ty args → CertsFSem m.M φ d ty args
  | _, _, _, .nil => CertsF.nil_sound
  | _, _, _, .cert hta hd hrest =>
    CertsF.cert_sound (infer_sound m hin hta) (defeq_sound m hin hd) (certsF_sound m hin hrest)

theorem defEqList_sound (m : EnvModel V env) (hin : RulesInputs m φ) :
    ∀ {d : Nat} {as bs : List Expr}, DefEqList env d as bs → DefEqListSem m.M φ d as bs
  | _, _, _, .nil => DefEqList.nil_sound
  | _, _, _, .cons h hs => DefEqList.cons_sound (defeq_sound m hin h) (defEqList_sound m hin hs)

end

/-- **A reduction of a type**: a subject that is a graded type at a valuation reduces to a
graded type with the same value (a type is never the point).  The positivity readers walk
types and read their whnf steps through it. -/
theorem red_sound_ty (m : EnvModel V env) (hin : RulesInputs m φ) {d : Nat} {e e' : Expr}
    (h : Red env d e e') (hf : Frame d e) :
    Frame d e' ∧ LeavesSub e' e ∧
      ∀ σ : Nat → V, FvarsOk m.M φ σ e → WellDenotedTy m.M φ σ ρ₀ e →
        WellDenotedTy m.M φ σ ρ₀ e' ∧ eval m.M φ σ ρ₀ e = eval m.M φ σ ρ₀ e' := by
  obtain ⟨hf', hsub, hs⟩ := red_sound m hin h hf
  refine ⟨hf', hsub, fun σ hσ hg => ?_⟩
  obtain ⟨hg', heq⟩ := hs σ hσ hg.1 hg.2.ne_pt
  exact ⟨⟨hg', heq ▸ hg.2⟩, heq⟩

end ConLeche.Model.Rules
