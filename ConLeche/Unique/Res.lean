module

public import ConLeche.Unique.OrdDom
import ConLeche.Model.Inductives.PosOcc
import ConLeche.Model.Inductives.BlockAcc
import ConLeche.Model.Inductives.BlockRead
import ConLeche.Model.Inductives.BlockCtors
import ConLeche.Model.Inductives.ContFrameRead
import ConLeche.Model.Inductives.CtorCrest
import ConLeche.Model.Inductives.GenDeclRun
import ConLeche.Verify.Inductives.NestPosOut
import ConLeche.Verify.Inductives.WalkTele
import ConLeche.Verify.Inductives.BlockAccSyn
import ConLeche.Unique.Ctor
import ConLeche.Unique.Extend
import ConLeche.Verify.Inductives.CrestRes
import ConLeche.Verify.Inductives.NestCallSyn
import ConLeche.Model.RuleEqsSound
import ConLeche.Verify.LooseBVar
import ConLeche.Verify.Inductives.HoleBack
import ConLeche.Model.Inductives.BlockHoleRead
import ConLeche.Model.Inductives.GenBlockFields

public section

/-!
# The typing lemma's result indices (task #646)

`TypingSide.res`: a plain class's constructor's result indices, read in a model `M'` of the block
at fields fitting its declared telescope, are the signature's (`runTSig`, read in the pre-block
model at `φ₀`) at the fill of the ordinary fields.  The declared indices (`resOf`) are the stored
constructor type's result arguments past the parameters; those are the canonical crest's body's
arguments (the member application at the parameter variables replaced by its hole,
`replaceApps_spine`), and those the walked rest's (`cur`, `openRestE` of the crest), which name
no hole and no member (`CtorWalk.res`) and no recursive field (U4, `CtorWalk.u4`, on the rest).
-/

namespace ConLeche.Unique

open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.Model
open ConLeche.SetTheory.Tower (TeleS FitsS teleNth)
open ConLeche (Env Expr Name Level ConstantInfo BlockShape ClassGen ClassCtor σ₀ ρ₀ BVarIdx)

universe u

/-! ## The member application at the parameter variables -/

theorem phApp?_length {b : Nat} :
    ∀ (n : Nat) (e : Expr) {q : Name × List Level}, e.phApp? b n = some q →
      e.getAppArgs.length = n
  | 0, e, q, h => by
    cases e <;> simp [Expr.phApp?, Expr.getAppArgs] at h ⊢
  | n + 1, e, q, h => by
    cases e with
    | app f a =>
      cases a with
      | fvar j ty =>
        simp only [Expr.phApp?] at h
        split at h
        · simp [Expr.getAppArgs, phApp?_length n f h]
        · exact nomatch h
      | _ => simp [Expr.phApp?] at h
    | _ => simp [Expr.phApp?] at h

/-- **The whole-application replacement on a constant-headed spine that it changes**: it
replaced the head applied to its first `n` arguments by a variable and walked into the rest. -/
theorem replaceApps_spine {F : Name → List Level → Option Expr} {b n : Nat}
    (hF : ∀ c us h, F c us = some h → ∃ i ty, h = .fvar i ty) :
    ∀ (e : Expr), ConstHead e → ¬ ConstHead (e.replaceApps F b n) →
      n ≤ e.getAppArgs.length ∧ (∃ i ty, (e.replaceApps F b n).getAppFn = .fvar i ty) ∧
      (e.replaceApps F b n).getAppArgs = (e.getAppArgs.drop n).map (Expr.replaceApps F b n) ∧
      ∀ c us, e.getAppFn = .const c us → F c us = some (e.replaceApps F b n).getAppFn := by
  intro e
  induction e with
  | const c us =>
    intro _ hn
    rw [Expr.replaceApps] at hn ⊢
    cases hh : (Expr.const c us).appHole? F b n with
    | none => rw [hh] at hn; exact absurd ⟨c, us, rfl⟩ hn
    | some h =>
      obtain ⟨q, hq, hFq⟩ := Option.bind_eq_some_iff.mp hh
      have hl := phApp?_length n _ hq
      obtain ⟨i, ty, rfl⟩ := hF _ _ _ hFq
      simp only [Expr.getAppArgs, List.length_nil] at hl
      subst hl
      refine ⟨Nat.le_refl _, ⟨i, ty, rfl⟩, rfl, fun c' us' hc => ?_⟩
      have hq' := Expr.phApp?_zero hq
      simp only [Expr.getAppFn, Expr.const.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      obtain ⟨c₁, us₁⟩ := q
      simp only [Expr.const.injEq] at hq'
      obtain ⟨rfl, rfl⟩ := hq'
      exact hFq
  | app f a ihf _ =>
    intro hc hn
    rw [Expr.replaceApps] at hn ⊢
    cases hh : (Expr.app f a).appHole? F b n with
    | some h =>
      obtain ⟨q, hq, hFq⟩ := Option.bind_eq_some_iff.mp hh
      have hl := phApp?_length n _ hq
      obtain ⟨i, ty, rfl⟩ := hF _ _ _ hFq
      refine ⟨Nat.le_of_eq hl.symm, ⟨i, ty, rfl⟩, by rw [List.drop_eq_nil_of_le (Nat.le_of_eq hl)]; rfl,
        fun c' us' hc => ?_⟩
      obtain ⟨c₁, us₁⟩ := q
      obtain ⟨args, harg, -, -⟩ := Expr.phApp?_spine n hq
      rw [harg, Expr.getAppFn_mkAppN] at hc
      simp only [Expr.getAppFn, Expr.const.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      exact hFq
    | none =>
      simp only [Option.getD_none] at hn ⊢
      obtain ⟨hle, hfn, hargs, hsub⟩ := ihf hc fun h => hn (by rw [hh]; exact h)
      refine ⟨by simp [Expr.getAppArgs]; omega, hfn, ?_, fun c us h => hsub c us h⟩
      simp only [Expr.getAppArgs, hargs, List.drop_append_of_le_length hle, List.map_append,
        List.map_cons, List.map_nil]
  | _ => intro hc; obtain ⟨_, _, h⟩ := hc; simp [Expr.getAppFn] at h

/-- The opened rest of a telescope with a constant-headed body is constant-headed. -/
theorem openRestE_constHead :
    ∀ (n : Nat) (e : Expr) (d : Nat), (e.stripPis n).isSome = true → ConstHead (piBody n e) →
      ConstHead (openRestE e d n)
  | 0, _, _, _, h => h
  | n + 1, .forallE A B, d, hs, h => by
    simp only [Expr.stripPis, Option.isSome_map] at hs
    have hpb := piBody_instantiate1R (v := .fvar d A) n B 0 hs
    exact openRestE_constHead n _ (d + 1) (ConLeche.Expr.stripPis_instantiate1_isSome n 0 hs)
      (by rw [hpb]; exact (getAppArgs_instantiate1_const _ _ _ h).1)
  | _ + 1, .bvar _, _, hs, _ | _ + 1, .fvar _ _, _, hs, _ | _ + 1, .sort _, _, hs, _
  | _ + 1, .const _ _, _, hs, _ | _ + 1, .app _ _, _, hs, _ | _ + 1, .lam _ _, _, hs, _
  | _ + 1, .letE _ _ _, _, hs, _ | _ + 1, .lit _, _, hs, _ | _ + 1, .proj _ _ _, _, hs, _ => by
    simp [Expr.stripPis] at hs

/-- **A walked telescope's rest is its input's opened rest.** -/
theorem _root_.ConLeche.WalkTele.rest_eq {env : Env} : ∀ {d n : Nat} {e : Expr} {nds : List Expr} {res : Expr},
    ConLeche.WalkTele env d n e nds res → res = openRestE e d n
  | _, _, _, _, _, .nil => by simp [openRestE]
  | _, _, _, _, _, .cons _ h => by simp only [openRestE]; exact h.rest_eq

variable {V : Type u} [SetTheory V]

/-- **Instantiating a telescope's leading binders keeps its body's constant head.** -/
theorem getAppFn_piBody_instPisWith {I : Name} {us : List Level} :
    ∀ (ds : List Expr) {T ty : Expr} (k : Nat), ConLeche.instPisWith ds T = some ty →
      (T.stripPis (ds.length + k)).isSome = true →
      (piBody (ds.length + k) T).getAppFn = .const I us → (piBody k ty).getAppFn = .const I us
  | [], T, ty, k, h, _, hc => by
    simp only [ConLeche.instPisWith, Option.some.injEq] at h
    subst h; simpa using hc
  | a :: as, .forallE A body, ty, k, h, hs, hc => by
    simp only [ConLeche.instPisWith] at h
    have hs' : (body.stripPis (as.length + k)).isSome = true := by
      simp only [List.length_cons, show as.length + 1 + k = (as.length + k) + 1 by omega,
        Expr.stripPis, Option.isSome_map] at hs
      exact hs
    have hpb : piBody (as.length + k) (body.instantiate1 a) =
        (piBody (as.length + k) body).instantiate1 a (0 + (as.length + k)) :=
      ConLeche.Sem.piBody_instantiate1 (as.length + k) body 0 hs'
    have hcb : (piBody (as.length + k) body).getAppFn = .const I us := by
      have : piBody ((a :: as).length + k) (.forallE A body) = piBody (as.length + k) body := by
        simp only [List.length_cons, show as.length + 1 + k = (as.length + k) + 1 by omega]; rfl
      rw [← this]; exact hc
    exact getAppFn_piBody_instPisWith as k h
      (ConLeche.Expr.stripPis_instantiate1_isSome (v := a) _ 0 hs')
      (by rw [hpb]; exact (getAppArgs_instantiate1_constHead _ hcb).1)
  | _ :: _, .bvar _, _, _, h, _, _ | _ :: _, .fvar _ _, _, _, h, _, _
  | _ :: _, .sort _, _, _, h, _, _ | _ :: _, .const _ _, _, _, h, _, _
  | _ :: _, .app _ _, _, _, h, _, _ | _ :: _, .lam _ _, _, _, h, _, _
  | _ :: _, .letE _ _ _, _, _, h, _, _ | _ :: _, .lit _, _, _, h, _, _
  | _ :: _, .proj _ _ _, _, _, h, _, _ => by simp [ConLeche.instPisWith] at h

/-- **The canonical crest's result arguments are the stored constructor type's result indices**
(past the parameters), read at the crest valuation of a model's holes: the member application at
the parameter variables is replaced by its hole (`replaceApps_spine`, the replacement fired), and
each index keeps its value (`eval_replaceApps`). -/
theorem crestArgs_es {p : BlockShape} {M : Name → List Nat → V} {φ : Name → Nat} {ps : List V}
    (hp : ps.length = p.nP) {cty A : Expr} {n : Nat} {I : Name} {bs es : List Expr}
    (hcf : cty.hasFvar = false)
    (hst : cty.stripPis (p.nP + n) = some (bs, Expr.mkAppN (.const I (p.lps.map .param))
      (ConLeche.structPsAt n p.nP ++ es)))
    (hA : ConLeche.nestCanonCrest p.memberNames (p.lps.map .param) p.nP cty = some A)
    (hfired : ¬ ConstHead (piBody n A)) (fs : List V) (hfs : fs.length = n) :
    (∃ i ty, (piBody n A).getAppFn = .fvar i ty) ∧
    (piBody n A).getAppArgs.map (eval M φ (crestVal ps (hsOf M φ p ps)) (pushList fs ρ₀)) =
      es.map (eval M φ σ₀ (pushList fs (pushList ps ρ₀))) ∧
    ConLeche.nestCanonSub p.memberNames (p.lps.map .param) p.nP I (p.lps.map .param) =
      some (piBody n A).getAppFn := by
  unfold ConLeche.nestCanonCrest at hA
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hA
  have hnf : ∀ c' us' h, ConLeche.nestCanonSub p.memberNames (p.lps.map .param) p.nP c' us' =
      some h → ∀ t B, h ≠ .forallE t B := by
    intro c' us' h hh t B
    obtain ⟨i, ty, rfl⟩ := nestCanonSub_fvar hh
    exact fun h => nomatch h
  rw [piBody_replaceApps hnf] at hfired ⊢
  have hphs : ∀ a ∈ ConLeche.nestPhs p.nP, a.looseBVarsBounded 0 = true := by
    intro a ha
    simp only [ConLeche.nestPhs, List.mem_map, List.mem_range] at ha
    obtain ⟨i, -, rfl⟩ := ha
    rfl
  have hlen : (ConLeche.nestPhs p.nP).length = p.nP := by simp [ConLeche.nestPhs]
  have hvals : (ConLeche.nestPhs p.nP).map (eval M φ (crestVal ps (hsOf M φ p ps)) ρ₀) = ps := by
    apply List.ext_getElem (by simp [ConLeche.nestPhs, hp])
    intro i h1 h2
    simp only [ConLeche.nestPhs, List.map_map, List.getElem_map, List.getElem_range,
      Function.comp_def, eval_fvar, crestVal]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h2, List.getElem?_eq_getElem h2,
      Option.getD_some]
  obtain ⟨hTe, hbl⟩ := stripPis_eq_foldr _ hst
  have hpb : piBody (p.nP + n) cty = Expr.mkAppN (.const I (p.lps.map .param))
      (ConLeche.structPsAt n p.nP ++ es) := by
    rw [hTe, ← hbl, piBody_foldr]
  have hs' : (cty.stripPis ((ConLeche.nestPhs p.nP).length + n)).isSome = true := by
    rw [hlen, hst]; rfl
  have hch : ConstHead (piBody ((ConLeche.nestPhs p.nP).length + n) cty) :=
    ⟨I, _, by rw [hlen, hpb, Expr.getAppFn_mkAppN]; rfl⟩
  obtain ⟨hcr, hargsR⟩ := getAppArgs_instPisWith (M := M) (φ := φ) (crestVal ps (hsOf M φ p ps))
    (ConLeche.nestPhs p.nP) n hr hphs hs' hch
  obtain ⟨-, hfn, hspine, hsub⟩ :=
    replaceApps_spine (fun _ _ _ hh => nestCanonSub_fvar hh) _ hcr hfired
  refine ⟨hfn, ?_, hsub I _ (getAppFn_piBody_instPisWith (ConLeche.nestPhs p.nP) n hr hs'
    (by rw [hlen, hpb, Expr.getAppFn_mkAppN]; rfl))⟩
  have hrep : ∀ x : Expr, eval M φ (crestVal ps (hsOf M φ p ps)) (pushList fs ρ₀)
      (x.replaceApps (ConLeche.nestCanonSub p.memberNames (p.lps.map .param) p.nP) 0 p.nP) =
      eval M φ (crestVal ps (hsOf M φ p ps)) (pushList fs ρ₀) x :=
    fun x => eval_replaceApps (nestCanonSub_eval hp) x _
  have hc0 : (Expr.const I (p.lps.map .param)).getAppArgs = [] := rfl
  rw [hspine, List.map_map, show ∀ l : List Expr, l.map (eval M φ (crestVal ps (hsOf M φ p ps)) (pushList fs ρ₀) ∘
      Expr.replaceApps (ConLeche.nestCanonSub p.memberNames (p.lps.map .param) p.nP) 0 p.nP) =
      l.map (eval M φ (crestVal ps (hsOf M φ p ps)) (pushList fs ρ₀)) from
      fun l => List.map_congr_left fun x _ => hrep x, List.map_drop,
    hargsR ρ₀ fs hfs, hvals, hlen, hpb, Expr.getAppArgs_mkAppN, hc0, List.nil_append,
    List.map_append,
    List.drop_left' (by simp [ConLeche.structPsAt])]
  have hfb := Expr.fvarsBelow_getAppArgs _ (fvarsBelow_zero_of_hasFvar (hasFvar_piBody (p.nP + n) hcf))
  rw [hpb, Expr.getAppArgs_mkAppN, hc0, List.nil_append] at hfb
  refine List.map_congr_left fun e he => ?_
  exact eval_congr_σ (d := 0) (fun _ h => absurd h (Nat.not_lt_zero _)) _
    (hfb e (List.mem_append_right _ he))

/-! ## The walked rest -/

/-- **U4, on the walked rest**: a field no later binder and not the rest uses does not occur in
the rest. -/
theorem u4_rest {b j : Nat} {nds : List Expr} {cur : Expr}
    (hndcl : ∀ p ∈ nds, p.looseBVarsBounded 0 = true) (hcurcl : cur.looseBVarsBounded 0 = true)
    (hW : Expr.WScoped b (ConLeche.closeTelescope nds b cur))
    (hU : ConLeche.structUsedLater (ConLeche.closeTelescope nds b cur) 0 j = false)
    (hj : j < nds.length) :
    cur.nestOcc [] (b + j) (b + j + 1) = false := by
  obtain ⟨xs, rest, hop, hrE, -⟩ := open_of_erasedEq_closeTelescope nds b cur _ hndcl hcurcl
    (Expr.ErasedEq.rfl _)
  obtain ⟨⟨bs, r⟩, hst⟩ :=
    Option.isSome_iff_exists.mp (AccSyn.stripPis_of_openPis _ hop (j + 1) (by omega))
  have hfree : r.hasLooseBVar 0 = false := by
    unfold ConLeche.structUsedLater at hU
    rw [Nat.zero_add, hst] at hU
    simpa [ConLeche.Expr.hasLooseBVarB_eq] using hU
  have h2 := (AccSyn.openPisAtFvars_leaf_free _ j hop hj hst hfree fun z hz => by
    have := Expr.fvarLeaves_lt_of_wscoped hW z hz
    omega).2
  rw [← erasedEq_nestOcc _ _ hrE]
  exact nestOcc_nil_of_leaves' _ h2

/-- An argument's occurrence is the spine's. -/
theorem nestOcc_of_mem_getAppArgs {names : List Name} {lo hi : Nat} {e x : Expr}
    (hx : x ∈ e.getAppArgs) (h : x.nestOcc names lo hi = true) : e.nestOcc names lo hi = true := by
  cases he : e.nestOcc names lo hi with
  | true => rfl
  | false =>
    have := nestOcc_mkAppN_args e.getAppArgs (f := e.getAppFn)
      (by rw [Expr.mkAppN_getApp]; exact he) x hx
    rw [this] at h; exact absurd h (by simp)

theorem lvlOkE_closeTelescope_body {ps : List Name} {body : Expr} :
    ∀ {nds : List Expr} {i : Nat}, lvlOkE ps (ConLeche.closeTelescope nds i body) = true →
      lvlOkE ps body = true
  | [], _, h => h
  | _ :: _, _, h => by
    simp only [ConLeche.closeTelescope, lvlOkE, lvlOkE_abstract1, Bool.and_eq_true] at h
    exact lvlOkE_closeTelescope_body h.2

theorem lvlOkE_getAppArgs {ps : List Name} :
    ∀ (e : Expr), lvlOkE ps e = true → ∀ a ∈ e.getAppArgs, lvlOkE ps a = true
  | .app f a, h, b, hb => by
    simp only [lvlOkE, Bool.and_eq_true] at h
    simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | rfl
    · exact lvlOkE_getAppArgs f h.1 b hb
    · exact h.2
  | .bvar _, _, _, hb | .fvar _ _, _, _, hb | .sort _, _, _, hb | .const _ _, _, _, hb
  | .lam _ _, _, _, hb | .forallE _ _, _, _, hb | .letE _ _ _, _, _, hb | .lit _, _, _, hb
  | .proj _ _ _, _, _, hb => by simp [Expr.getAppArgs] at hb

/-- **The canonical crest's result arguments name nothing the walked rest's do not**: the rest
is the crest's body opened (`openRestE_body`), up to annotations (`ErasedEq`). -/
theorem crestArgs_nestOcc {n d i : Nat} {A crest ty : Expr} {names : List Name} {lo hi : Nat}
    (hst : (crest.stripPis n).isSome = true) (hE : Expr.ErasedEq crest A)
    (hhd : (piBody n A).getAppFn = .fvar i ty) {x : Expr} (hx : x ∈ (piBody n A).getAppArgs)
    (h : x.nestOcc names lo hi = true) :
    ∃ z ∈ (openRestE crest d n).getAppArgs, z.nestOcc names lo hi = true := by
  have hEb := piBody_erasedEq n hE
  obtain ⟨hhd', hl, hxs⟩ := erasedEq_getApp _ _ hEb
  rw [hhd] at hhd'
  obtain ⟨ty', hty'⟩ : ∃ ty', (piBody n crest).getAppFn = .fvar i ty' := by
    cases h : (piBody n crest).getAppFn <;> rw [h] at hhd' <;>
      simp [Expr.ErasedEq] at hhd'
    exact ⟨_, by rw [hhd']⟩
  obtain ⟨f, hf1, hf2, hf3⟩ := openRestE_body n crest d hst
  obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨y, hy⟩ : ∃ y, (piBody n crest).getAppArgs[q]? = some y :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hyx := hxs q y _ hy (List.getElem?_eq_getElem hq)
  have hsp : openRestE crest d n = Expr.mkAppN (.fvar i ty') ((piBody n crest).getAppArgs.map f) := by
    rw [hf3, ← hf2, ← hty', Expr.mkAppN_getApp]
  refine ⟨f y, ?_, hf1 _ (by rw [erasedEq_nestOcc _ _ hyx]; exact h)⟩
  rw [hsp, Expr.getAppArgs_mkAppN]
  exact List.mem_append_right _ (List.mem_map.mpr ⟨y, List.mem_of_getElem? hy, rfl⟩)

/-! ## The result indices -/

variable {env : Env} {s : ConLeche.BlockSpec}

/-- **A constructor's result indices are its walked rest's arguments** (read in `M₂`, agreeing
with `M` on the pre-block environment), at the constructor frame of `M`'s holes and the fields:
the stored result indices are the canonical crest's (`crestArgs_es`), whose arguments name no hole
and no member (the walked rest's do not, `CtorWalk.res`), read as the walked rest's
(`openRest_args_crest`).  The walked rest is headed by member `i`'s hole (the canonical crest's
replacement of the stored conclusion, `crestArgs_es`). -/
theorem _root_.ConLeche.SpecWF.resOf_rest (W : ConLeche.SpecWF env s)
    (hplainB : ∀ M ∈ s.g.cls, M.member.isSome = true)
    {M M₂ : Name → List Nat → V} (hag : AgreeOn env M₂ M) {φ : Name → Nat} {ps : List V}
    (hps : ps.length = s.g.nP) {t j : Nat} (ht : t < s.g.cls.length)
    (hts : t < s.g.slots.length) (hj : j < (s.g.ctors.getD t []).length) {i : Nat}
    {nds : List Expr} {cur : Expr} (hmi₀ : (s.g.cls.getD t default).member = some i)
    (CW : ConLeche.CtorWalk (s.env₁ env) s.p i j (blkCtor s.p i j) nds cur) :
    (∃ ty, cur.getAppFn = .fvar (s.p.nP + i) ty) ∧
    ∀ fs : List V, fs.length = (ctorAt s.g t j).nF → resOf M φ s.g ps t j fs =
      cur.getAppArgs.map (fun x => evalF M₂ φ x (blockFrame s.p.nP s.p.k ps (hsOf M φ s.p ps) fs)) := by
  obtain ⟨i', bs, es, hmi, hik, hj', hnF, hst, hres⟩ := W.resOf_es (V := V) hplainB ht hts hj
  obtain rfl : i' = i := Option.some.inj (hmi.symm.trans hmi₀)
  have hps₁ : ps.length = s.p.nP := by rw [hps, W.gnP]
  -- the canonical crest and the walked rest
  obtain ⟨hokC, -⟩ := W.ctor i' j _ _ (blkMem_getElem? hik) (blkCtor_getElem? hj')
  obtain ⟨rest, hop0, -⟩ := W.canonParams
  obtain ⟨A, hA, hE⟩ := walkCrest_canon hop0 CW.holes CW.crest
  have hok : ∀ ms ∈ s.p.members, ConLeche.ConstOk env ms.cvT := fun ms hms => by
    obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hms
    exact (W.former c _ (List.getElem?_eq_getElem hc)).1
  obtain ⟨hwC, -, -⟩ := rootCrest_frame (fun ms hms => (hok ms hms).noFvar)
    (fun ms hms => (hok ms hms).closed) ⟨rest, hop0⟩ CW.holes hik hokC.noFvar hokC.closed CW.crest
  rw [rootCtx_hiAt] at hwC
  have hcurE := CW.walk.rest_eq
  have hstC := CW.walk.stripPis
  have hstA : (A.stripPis (blkCtor s.p i' j).2).isSome = true := by
    rw [← stripPis_isSome_erasedEq _ hE]; exact hstC
  have hfired : ¬ ConstHead (piBody (blkCtor s.p i' j).2 A) := by
    rintro ⟨I, us, hI⟩
    obtain ⟨hh, -, -⟩ := erasedEq_getApp _ _ (piBody_erasedEq (blkCtor s.p i' j).2 hE)
    rw [hI] at hh
    have hcc : ConstHead (piBody (blkCtor s.p i' j).2 (rootCrest s.p (s.env₁ env) i' j)) := by
      cases h : (piBody (blkCtor s.p i' j).2 (rootCrest s.p (s.env₁ env) i' j)).getAppFn <;>
        rw [h] at hh <;> simp [Expr.ErasedEq] at hh
      exact ⟨_, _, h⟩
    obtain ⟨I', us', h'⟩ := openRestE_constHead _ _ (s.p.nP + s.p.k) hstC hcc
    have := CW.res.1
    rw [hcurE, ConLeche.nestResHead, h'] at this
    exact absurd this (by simp)
  -- the head: member `i`'s hole
  have hhead : ∃ ty, cur.getAppFn = .fvar (s.p.nP + i') ty := by
    have hsub := (crestArgs_es (M := M) (φ := φ) hps₁ hokC.noFvar hst hA hfired
      (List.replicate (blkCtor s.p i' j).2 empty) (by simp)).2.2
    have hcs : ConLeche.nestCanonSub s.p.memberNames (s.p.lps.map .param) s.p.nP
        (s.p.memberNames.getD i' .anonymous) (s.p.lps.map .param) =
        some (.fvar (s.p.nP + i') (.sort .zero)) := by
      unfold ConLeche.nestCanonSub
      simp only [BEq.rfl, ↓reduceIte, findIdx?_beq_of_nodup W.nodup
        (by simpa [ConLeche.BlockShape.memberNames, ConLeche.BlockShape.k] using hik : i' < _)]
      rfl
    have hA0 := Option.some.inj (hsub.symm.trans hcs)
    obtain ⟨hhd', -, -⟩ := erasedEq_getApp _ _ (piBody_erasedEq (blkCtor s.p i' j).2 hE)
    rw [hA0] at hhd'
    obtain ⟨ty', hty'⟩ : ∃ ty', (piBody (blkCtor s.p i' j).2 (rootCrest s.p (s.env₁ env) i' j)).getAppFn =
        .fvar (s.p.nP + i') ty' := by
      cases h : (piBody (blkCtor s.p i' j).2 (rootCrest s.p (s.env₁ env) i' j)).getAppFn <;>
        rw [h] at hhd' <;> simp [Expr.ErasedEq] at hhd'
      exact ⟨_, by rw [hhd']⟩
    obtain ⟨f, -, hf2, hf3⟩ := openRestE_body _ _ (s.p.nP + s.p.k) hstC
    refine ⟨ty', ?_⟩
    rw [hcurE, hf3, ← Expr.mkAppN_getApp (piBody _ (rootCrest s.p (s.env₁ env) i' j)), hty', hf2,
      Expr.getAppFn_mkAppN]
    rfl
  refine ⟨hhead, fun fs hfl => ?_⟩
  rw [hres M φ ps fs hps hfl]
  have hfl' : fs.length = (blkCtor s.p i' j).2 := hfl.trans hnF
  obtain ⟨⟨iH, tyH, hfn⟩, hR2, -⟩ := crestArgs_es (M := M) (φ := φ) hps₁ hokC.noFvar hst hA hfired
    fs hfl'
  have hfb : ∀ x ∈ (piBody (blkCtor s.p i' j).2 A).getAppArgs, Expr.fvarsBelow (s.p.nP + s.p.k) x :=
    Expr.fvarsBelow_getAppArgs _ (Rules.fvarsBelow_piBody _ (by
      have : Expr.WScoped (s.p.nP + s.p.k) A := by
        refine Expr.WScoped_of_leaves _ fun l hl => ?_
        obtain ⟨q, hq, rfl⟩ := ConLeche.fvarLeaves_nestCanonCrest hokC.noFvar hA l hl
        exact ⟨by simpa [ConLeche.BlockShape.memberNames, ConLeche.BlockShape.k] using hq,
          by simp [Expr.WScoped]⟩
      exact this.fvarsBelow))
  -- the model switch, on the canonical crest's arguments
  have hresA := constsResolve_getAppArgs _ (piBody_constsResolve (blkCtor s.p i' j).2
    (nestCanonCrest_constsResolve hokC.resolves hA))
  have hcurArgs := CW.res.2
  rw [List.all_eq_true] at hcurArgs
  have hoccA : ∀ x ∈ (piBody (blkCtor s.p i' j).2 A).getAppArgs,
      x.nestOcc s.p.memberNames s.p.nP (s.p.nP + s.p.k) = false := by
    intro x hx
    cases h : x.nestOcc s.p.memberNames s.p.nP (s.p.nP + s.p.k) with
    | false => rfl
    | true =>
      obtain ⟨z, hz, hzo⟩ := crestArgs_nestOcc (d := s.p.nP + s.p.k) hstC hE hfn hx h
      rw [← hcurE] at hz
      have := hcurArgs z hz
      rw [hzo] at this; exact absurd this (by simp)
  have hsw : (piBody (blkCtor s.p i' j).2 A).getAppArgs.map
      (eval M φ (crestVal ps (hsOf M φ s.p ps)) (pushList fs ρ₀)) =
      (piBody (blkCtor s.p i' j).2 A).getAppArgs.map
        (eval M₂ φ (crestVal ps (hsOf M φ s.p ps)) (pushList fs ρ₀)) :=
    List.map_congr_left fun x hx =>
      (eval_congr_off (W.agreeOff hag) _ (hresA x hx) (hoccA x hx)).symm
  rw [← hR2, hsw, ← openRest_args_crest (M := M₂) (ψ := φ) hstA hfn hE hwC hfb hps₁
    (hsOf_length M φ s.p ps) hfl', ← hcurE]

/-- **A constructor's result indices in a model of the block are the signature's**
(`TypingSide.res` at `M'`, the signature read in the pre-block model `m.M` at `φ₀`): `M'`
satisfies the formers' clauses `hF` and agrees with `m` on `env`; `φ` and `φ₀` agree on the
block's level parameters. -/
theorem _root_.ConLeche.SpecWF.res (W : ConLeche.SpecWF env s)
    (hplainB : ∀ M ∈ s.g.cls, M.member.isSome = true)
    (m : EnvModel V env) (hoff : OffBase env m.M) (hcov : LfpCover m [])
    {M' : Name → List Nat → V} (hag : AgreeOn env m.M M')
    (hF : ∀ c, c < s.p.k → ∀ vals : List Nat, vals.length = s.p.lps.length →
      M' (blkMem s.p c).cvT.name vals ∈ˢ
        eval M' (Level.assign s.p.lps vals) σ₀ ρ₀ (blkMem s.p c).declared.type)
    {φ φ₀ : Name → Nat} (hφ : ∀ n ∈ s.p.lps, φ n = φ₀ n) {ps : List V} (hps : ps.length = s.g.nP)
    (hpf : FitsS (evalTele m.M φ σ₀ s.p.nP ρ₀ (blkMem s.p 0).cvT.type) ps)
    {t j : Nat} (ht : t < s.g.cls.length) (hts : t < s.g.slots.length)
    (hj : j < (s.g.ctors.getD t []).length) (fs : List V)
    (hfs : FitsS (ftOf M' φ s.g ps t j) fs) :
    resOf M' φ s.g ps t j fs =
      (runTSig m.M φ₀ s.g ps).res t j (ordOf (kindsB (ctorAt s.g t j)) fs) := by
  obtain ⟨mF, hagF, hoffF, -, -, hagF₁⟩ := W.formersModel m hoff hcov M' hag hF
  have hpf' : FitsS ((BlockData.ofRun m.M s.p []).params φ) ps := hpf
  obtain ⟨i₀, nds, cur, hmi₀, CW, -, hlen, hcur, hnds, hkind, -⟩ :=
    W.ftOf_walked hplainB m hoff mF hagF hoffF hagF₁ hps hpf' (W.hsOf_mem m hoff hag hF hpf')
      ht hts hj
  have hfl : fs.length = (ctorAt s.g t j).nF := FitsS.length hfs
  have hfill : (fillW (kindsB (ctorAt s.g t j)) (ordOf (kindsB (ctorAt s.g t j)) fs)).length =
      (ctorAt s.g t j).nF := by simp [fillW, wenc_length, kindsB_length]
  show _ = resOf m.M φ₀ s.g ps t j
    (fillW (kindsB (ctorAt s.g t j)) (ordOf (kindsB (ctorAt s.g t j)) fs))
  rw [(W.resOf_rest hplainB hag hps ht hts hj hmi₀ CW).2 fs hfl,
    (W.resOf_rest hplainB (fun _ _ => rfl) hps ht hts hj hmi₀ CW).2 _ hfill]
  have hcurArgs := CW.res.2
  rw [List.all_eq_true] at hcurArgs
  -- levels and frames, on the walked rest
  have hcurL := lvlOkE_getAppArgs cur
    (lvlOkE_closeTelescope_body (lvlOkE_of_defined CW.lps))
  refine List.map_congr_left fun x hx => ?_
  simp only [evalF]
  rw [eval_congr_φE hφ ρ₀ (hcurL x hx)]
  refine eval_congr_ment x ρ₀ fun l hlo => ?_
  have hcl := nestOcc_of_mem_getAppArgs hx hlo
  obtain ⟨z, hz, hzl⟩ := leaf_of_nestOcc' hcl
  have hlt' : l < s.p.nP + s.p.k + nds.length := hzl ▸ Expr.fvarLeaves_lt_of_wscoped hcur.1 z hz
  unfold blockFrame
  by_cases h1 : l < s.p.nP
  · simp [h1]
  by_cases h2 : l < s.p.nP + s.p.k
  · have := nestOcc_of_ment (names := s.p.memberNames) (Nat.le_of_not_lt h1) h2 x hlo
    have hxo := hcurArgs x hx
    rw [this] at hxo; exact absurd hxo (by simp)
  simp only [h1, h2, ↓reduceIte]
  obtain ⟨q, rfl⟩ : ∃ q, l = s.p.nP + s.p.k + q := ⟨l - (s.p.nP + s.p.k), by omega⟩
  rw [show s.p.nP + s.p.k + q - (s.p.nP + s.p.k) = q by omega]
  have hq : q < fs.length := by omega
  have hqK : q < (kindsB (ctorAt s.g t j)).length := by rw [kindsB_length]; omega
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  cases hkq : (kindsB (ctorAt s.g t j))[q]
  · -- an ordinary field: the fill holds it
    have hks : (kindsB (ctorAt s.g t j)).take fs.length = kindsB (ctorAt s.g t j) :=
      List.take_of_length_le (by rw [kindsB_length]; omega)
    have hw := wenc_ordOf_take (kindsB (ctorAt s.g t j)) fs
      (List.replicate (kindsB (ctorAt s.g t j)).length pt) q (by rw [kindsB_length]; omega) hq
      (by rw [List.getElem?_eq_getElem hqK, hkq])
    rw [hks] at hw
    rw [fillW, hw]
  · -- a recursive field: U4, on the rest
    exfalso
    obtain ⟨ndq, hndq⟩ : ∃ ndq, nds[q]? = some ndq :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hoc : ndq.nestOcc s.p.memberNames s.p.nP (s.p.nP + s.p.k) = true := by
      cases h : ndq.nestOcc s.p.memberNames s.p.nP (s.p.nP + s.p.k) with
      | true => rfl
      | false =>
        have := (kindsB_getElem_false hqK).mpr ((hkind q ndq hndq).mpr h)
        rw [hkq] at this; exact absurd this (by simp)
    have hWc : Expr.WScoped (s.p.nP + s.p.k) (ConLeche.closeTelescope nds (s.p.nP + s.p.k) cur) :=
      ConLeche.closeTelescope_wscoped nds _ cur (fun k nd h => (hnds k nd h).1.1) hcur.1
    have hno := u4_rest (fun p hp => by
        obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hp
        exact (hnds r _ (List.getElem?_eq_getElem hr)).1.2.1) hcur.2.1 hWc
      (CW.u4 q ndq hndq hoc) (by omega)
    rw [hcl] at hno; exact absurd hno (by simp)

end ConLeche.Unique
