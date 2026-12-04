module

public import ConLeche.Unique.WalkedN
import ConLeche.Model.Inductives.PosOcc
import ConLeche.Model.Inductives.BlockAcc
import ConLeche.Model.Inductives.BlockRead
import ConLeche.Verify.Inductives.PosDerivShape
import ConLeche.Verify.Inductives.NestPosOut
import ConLeche.Semantics.Inductives.BlockConsFind
import ConLeche.Verify.IndFrame
import ConLeche.Verify.Shift
import ConLeche.Unique.Extend
import ConLeche.Verify.Inductives.NestCallSyn

public section

/-!
# The typing lemma's ordinary domains (task #646)

`TypingSide.ordDom`: at a prefix fit `as` of a plain class's declared field telescope read in a
model `M'` of the block, an ordinary field's next field set is the signature's (`runTSig`, read in
the pre-block model at the block's level values `φ₀`) at the ordinary prefix.  Both sides are the
walk's output `nd` for that field (`SpecWF.ftOf_fnOf_run`, `SpecWF.fnOf_read`), read at two
frames, two models and two level valuations:

* models: `nd` resolves at the formers' environment and names no member (the field is
  ordinary), and every model agreeing with the pre-block one agrees with it off the members there
  (`SpecWF.agreeOff`, from `SpecWF.litOff`);
* levels: the walked telescope names only the block's level parameters (`CtorWalk.lps`), on which
  the two valuations agree (`lvlOkE`: `eval` reads no free variable's annotation);
* frames: `nd`'s leaves are the parameters, no hole (ordinary), the ordinary earlier fields
  (equal: `wenc_ordOf_take`) and no recursive earlier field (U4, `CtorWalk.u4`, on the opened
  telescope: `u4_nestOccAt`).
-/

namespace ConLeche.Unique

open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.Model
open ConLeche.SetTheory.Tower (TeleS FitsS teleNth)
open ConLeche (Env Expr Name Level ConstantInfo BlockShape ClassGen ClassCtor σ₀ ρ₀ BVarIdx)

universe u

variable {V : Type u} [SetTheory V]

/-! ## The ordinary prefix -/

theorem ordOf_length : ∀ (ks : List Bool) (fs : List V), (ordOf ks fs).length = ks.count false
  | [], _ => rfl
  | false :: ks, fs => by simp [ordOf, ordOf_length ks]
  | true :: ks, fs => by simp [ordOf, ordOf_length ks]

/-- The ordinary field after an ordinary prefix sits at the prefix's length. -/
theorem posO_count_take : ∀ (ks : List Bool) (n : Nat) (h : n < ks.length), ks[n] = false →
    posO ks ((ks.take n).count false) = n
  | b :: ks, 0, _, h => by simp at h; subst h; rfl
  | b :: ks, n + 1, hn, h => by
    simp only [List.getElem_cons_succ] at h
    have ih := posO_count_take ks n (by simp at hn; omega) h
    cases b <;> simp [posO, List.take_succ_cons, ih]

/-- The weave of an ordinary prefix's ordinary fields holds the prefix at its ordinary
positions. -/
theorem wenc_ordOf_take : ∀ (ks : List Bool) (as rs : List V) (l : Nat),
    as.length ≤ ks.length → l < as.length → ks[l]? = some false →
    (wenc ks (ordOf (ks.take as.length) as) rs)[l]? = as[l]?
  | [], as, _, _, h, hl, _ => by simp at h; subst h; simp at hl
  | _ :: _, [], _, _, _, hl, _ => by simp at hl
  | false :: ks, a :: as, rs, 0, _, _, _ => by simp [wenc, ordOf]
  | false :: ks, a :: as, rs, l + 1, h, hl, hk => by
    simp only [List.length_cons, List.take_succ_cons, ordOf, wenc, List.headD_cons,
      List.tail_cons, List.getElem?_cons_succ]
    exact wenc_ordOf_take ks as rs l (by simp at h; omega) (by simp at hl; omega) (by simpa using hk)
  | true :: ks, a :: as, rs, 0, _, _, hk => by simp at hk
  | true :: ks, a :: as, rs, l + 1, h, hl, hk => by
    simp only [List.length_cons, List.take_succ_cons, ordOf, wenc, List.tail_cons,
      List.getElem?_cons_succ]
    exact wenc_ordOf_take ks as rs.tail l (by simp at h; omega) (by simp at hl; omega)
      (by simpa using hk)

theorem wenc_length : ∀ (ks : List Bool) (s rs : List V), (wenc ks s rs).length = ks.length
  | [], _, _ => rfl
  | false :: ks, s, rs => by simp [wenc, wenc_length ks]
  | true :: ks, s, rs => by simp [wenc, wenc_length ks]

/-- A field set read at a prefix reads only the prefix's first entries. -/
theorem teleNth_take : ∀ {n : Nat} (T : TeleS V n) (i : Nat) (xs : List V),
    teleNth T i xs = teleNth T i (xs.take i)
  | _, .nil, _, _ => rfl
  | _, .cons _ _, 0, _ => rfl
  | _, .cons _ _, _ + 1, [] => rfl
  | _, .cons _ B, i + 1, a :: as => by
    simp only [teleNth, List.take_succ_cons]
    exact teleNth_take (B a) i as

theorem kindsB_getElem_false {x : ClassCtor} {n : Nat} (h : n < (kindsB x).length) :
    (kindsB x)[n] = false ↔ x.kinds.getD n .ordinary = .ordinary := by
  simp only [kindsB, List.getElem_map, List.getElem_range]
  split <;> simp_all

/-! ## Level parameters, annotations aside -/

/-- The level parameters an expression's `eval` reads are among `ps` (`allLevelParamsDefined`
without the free variables' annotations). -/
@[expose] def lvlOkE (ps : List Name) : Expr → Bool
  | .bvar _ | .fvar _ _ | .lit _ => true
  | .sort u => u.allParamsDefined ps
  | .const _ us => us.all (Level.allParamsDefined ps)
  | .app f a => lvlOkE ps f && lvlOkE ps a
  | .lam t b | .forallE t b => lvlOkE ps t && lvlOkE ps b
  | .letE t v b => lvlOkE ps t && lvlOkE ps v && lvlOkE ps b
  | .proj _ _ e => lvlOkE ps e

theorem lvlOkE_of_defined {ps : List Name} :
    ∀ {e : Expr}, e.allLevelParamsDefined ps = true → lvlOkE ps e = true := by
  intro e
  induction e with
  | bvar | fvar | lit => intro _; rfl
  | sort | const => intro h; simpa [lvlOkE, Expr.allLevelParamsDefined] using h
  | app f a ihf iha | lam f a ihf iha | forallE f a ihf iha =>
    intro h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp [lvlOkE, ihf h.1, iha h.2]
  | letE t v b iht ihv ihb =>
    intro h; simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp [lvlOkE, iht h.1.1, ihv h.1.2, ihb h.2]
  | proj _ _ e ih => intro h; simpa [lvlOkE] using ih h

theorem lvlOkE_abstract1 {ps : List Name} {d : Nat} :
    ∀ (e : Expr) (k : Nat), lvlOkE ps (e.abstract1 d k) = lvlOkE ps e := by
  intro e
  induction e with
  | bvar | lit | sort | const => intro k; rfl
  | fvar i ty => intro k; simp only [Expr.abstract1]; split <;> rfl
  | app f a ihf iha => intro k; simp [Expr.abstract1, lvlOkE, ihf, iha]
  | lam f a ihf iha => intro k; simp [Expr.abstract1, lvlOkE, ihf, iha]
  | forallE f a ihf iha => intro k; simp [Expr.abstract1, lvlOkE, ihf, iha]
  | letE t v b iht ihv ihb => intro k; simp [Expr.abstract1, lvlOkE, iht, ihv, ihb]
  | proj _ _ e ih => intro k; simp [Expr.abstract1, lvlOkE, ih]

/-- A closed telescope's components read only its level parameters. -/
theorem lvlOkE_closeTelescope {ps : List Name} {body : Expr} :
    ∀ {nds : List Expr} {i l : Nat} {nd : Expr},
      lvlOkE ps (ConLeche.closeTelescope nds i body) = true → nds[l]? = some nd →
      lvlOkE ps nd = true
  | [], _, _, _, _, h => nomatch h
  | dom :: bs, i, 0, nd, hc, h => by
    obtain rfl := Option.some.inj h
    simp only [ConLeche.closeTelescope, lvlOkE, Bool.and_eq_true] at hc
    exact hc.1
  | dom :: bs, i, l + 1, nd, hc, h => by
    simp only [ConLeche.closeTelescope, lvlOkE, lvlOkE_abstract1, Bool.and_eq_true] at hc
    exact lvlOkE_closeTelescope hc.2 h

/-- **The level parameters are read only at the ones `eval` meets** (`eval_congr_φ`, annotations
aside). -/
theorem eval_congr_φE {M : Name → List Nat → V} {φ φ' : Name → Nat} {ps : List Name}
    (hφ : ∀ p ∈ ps, φ p = φ' p) {σ : Nat → V} :
    ∀ {e : Expr} (ρ : BVarIdx → V), lvlOkE ps e = true → eval M φ σ ρ e = eval M φ' σ ρ e := by
  intro e
  induction e with
  | bvar | fvar => intro _ _; rfl
  | lit l => intro _ _; cases l <;> rfl
  | sort u => intro ρ h; simp only [eval_sort, Level.eval_ext h hφ]
  | const n us =>
    intro ρ h
    simp only [lvlOkE, List.all_eq_true] at h
    simp only [eval_const]
    congr 1
    exact List.map_congr_left fun u hu => Level.eval_ext (h u hu) hφ
  | app f a ihf iha =>
    intro ρ h; simp only [lvlOkE, Bool.and_eq_true] at h
    simp only [eval_app, ihf ρ h.1, iha ρ h.2]
  | lam ty b iht ihb =>
    intro ρ h; simp only [lvlOkE, Bool.and_eq_true] at h
    simp only [eval_lam, iht ρ h.1]; congr 1; funext x; exact ihb _ h.2
  | forallE ty b iht ihb =>
    intro ρ h; simp only [lvlOkE, Bool.and_eq_true] at h
    simp only [eval_forallE, iht ρ h.1]; congr 1; funext x; exact ihb _ h.2
  | letE ty v b _ ihv ihb =>
    intro ρ h; simp only [lvlOkE, Bool.and_eq_true] at h
    simp only [eval_letE, ihv ρ h.1.2]; exact ihb _ h.2
  | proj s i e ih => intro ρ h; simp only [lvlOkE] at h; simp only [eval_proj, ih ρ h]

/-! ## Models off the members -/

variable {env : Env} {s : ConLeche.BlockSpec}

omit [SetTheory V] in
/-- **Every model agreeing with another on the pre-block environment agrees with it off the
members at the formers' environment**: a stored non-member is stored before the block, the
`Nat` names are reserved, and the string support was stored before the block
(`SpecWF.litOff`). -/
theorem _root_.ConLeche.SpecWF.agreeOff (W : ConLeche.SpecWF env s)
    {M M' : Name → List Nat → V} (h : AgreeOn env M M') :
    ConLeche.Model.AgreeOff (s.env₁ env) s.p.memberNames M M' := by
  have hoff : ∀ n, ((s.env₁ env).find? n).isSome = true → s.p.memberNames.contains n = false →
      M n = M' n := by
    intro n hn ho
    refine h n ?_
    rwa [ConLeche.BlockSpec.env₁, ConLeche.Semantics.consBlockInds_find?_of_ne] at hn
    intro cv hcv he
    obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp hcv
    have hmem : n ∈ s.p.memberNames := List.mem_map.mpr ⟨ms, hms, (W.declared ms hms).1 ▸ he⟩
    simp [hmem] at ho
  have hres : ∀ n, ConLeche.reservedBasisNames.contains n = true →
      s.p.memberNames.contains n = false := fun n hn => by
    cases hc : s.p.memberNames.contains n with
    | false => rfl
    | true =>
      obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp (List.elem_iff.mp hc)
      rw [W.unresM ms hms] at hn; exact nomatch hn
  refine ⟨hoff, fun hs => ?_, fun hs => (ConLeche.Model.AgreeOn.agreeOff (names := s.p.memberNames) h).str (W.litOff hs)⟩
  simp only [ConLeche.natLitStored, Bool.and_eq_true] at hs
  exact ⟨hoff _ hs.1.2 (hres _ (by decide)), hoff _ hs.2 (hres _ (by decide))⟩

/-! ## U4 at the walk frame -/

omit [SetTheory V] in
/-- **U4 at the walk frame**: a field's walked output does not mention an earlier field whose
output names a hole or a member (`CtorWalk.u4`, on the opened walked telescope). -/
theorem _root_.ConLeche.CtorWalk.u4_ment {env₁ : Env} {p : BlockShape} {i j : Nat}
    {ct : ConLeche.ConstantVal × Nat} {nds : List Expr} {cur : Expr}
    (CW : ConLeche.CtorWalk env₁ p i j ct nds cur) (hcur : Frame (p.nP + p.k + nds.length) cur)
    (hnds : ∀ l nd, nds[l]? = some nd → Frame (p.nP + p.k + l) nd)
    {f l : Nat} {nd ndi : Expr} (hnd : nds[f]? = some nd) (hndi : nds[l]? = some ndi)
    (hl : l < f) (hoc : ndi.nestOcc p.memberNames p.nP (p.nP + p.k) = true) :
    nd.nestOcc [] (p.nP + p.k + l) (p.nP + p.k + l + 1) = false := by
  have hU := CW.u4 l ndi hndi hoc
  obtain ⟨xs, rest, hop, hdoms⟩ := fields_open (base := p.nP + p.k) hcur.2.1 rfl
    (fun q hq => by
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hq
      exact (hnds r _ (List.getElem?_eq_getElem hr)).2.1)
  have hfl : f < nds.length := (List.getElem?_eq_some_iff.mp hnd).1
  obtain ⟨x, hx⟩ : ∃ x, xs[f]? = some x :=
    ⟨_, List.getElem?_eq_getElem (by rw [ConLeche.Verify.openPisAtFvars_length _ hop]; exact hfl)⟩
  obtain ⟨nd', hnd', hE⟩ := hdoms _ x hx
  rw [hnd] at hnd'
  cases hnd'
  have hWc : Expr.WScoped (p.nP + p.k) (ConLeche.closeTelescope nds (p.nP + p.k) cur) :=
    ConLeche.closeTelescope_wscoped nds _ cur (fun k nd h => (hnds k nd h).1) hcur.1
  have hno := u4_nestOccAt hop hWc hU (by omega) hl hx
  rwa [erasedEq_nestOcc _ _ hE] at hno

/-! ## The ordinary domains -/

/-- **An ordinary field's domain in a model of the block is the signature's** (`TypingSide.ordDom`
at `M'`, the signature read in the pre-block model `m.M` at `φ₀`): `M'` satisfies the formers'
clauses `hF` and agrees with `m` on `env`; `φ` and `φ₀` agree on the block's level parameters. -/
theorem _root_.ConLeche.SpecWF.ordDom (W : ConLeche.SpecWF env s)
    (hplainB : ∀ M ∈ s.g.cls, M.member.isSome = true)
    (m : EnvModel V env) (hoff : OffBase env m.M) (hcov : LfpCover m [])
    {M' : Name → List Nat → V} (hag : AgreeOn env m.M M')
    (hF : ∀ c, c < s.p.k → ∀ vals : List Nat, vals.length = s.p.lps.length →
      M' (blkMem s.p c).cvT.name vals ∈ˢ
        eval M' (Level.assign s.p.lps vals) σ₀ ρ₀ (blkMem s.p c).declared.type)
    {φ φ₀ : Name → Nat} (hφ : ∀ n ∈ s.p.lps, φ n = φ₀ n) {ps : List V} (hps : ps.length = s.g.nP)
    (hpf : FitsS (evalTele m.M φ σ₀ s.p.nP ρ₀ (blkMem s.p 0).cvT.type) ps)
    {t j : Nat} (ht : t < s.g.cls.length) (hts : t < s.g.slots.length)
    (hj : j < (s.g.ctors.getD t []).length) (as : List V)
    (hfa : FitsP (ftOf M' φ s.g ps t j) as) (hl : as.length < (kindsB (ctorAt s.g t j)).length)
    (hk : (kindsB (ctorAt s.g t j))[as.length] = false) :
    teleNth (ftOf M' φ s.g ps t j) as.length as =
      (runTSig m.M φ₀ s.g ps).od t j (ordOf ((kindsB (ctorAt s.g t j)).take as.length) as) := by
  obtain ⟨mF, hagF, hoffF, -, -, hagF₁⟩ := W.formersModel m hoff hcov M' hag hF
  have hpf' : FitsS ((BlockData.ofRun m.M s.p []).params φ) ps := hpf
  obtain ⟨i₀, nds, cur, -, CW, htyN, hlen, hcur, hnds, hkind, -⟩ :=
    W.ftOf_walked hplainB m hoff mF hagF hoffF hagF₁ hps hpf' (W.hsOf_mem m hoff hag hF hpf')
      ht hts hj
  have hps₁ : ps.length = s.p.nP := by rw [hps, W.gnP]
  have hlt : as.length < (ctorAt s.g t j).nF := by rwa [kindsB_length] at hl
  obtain ⟨nd, hnd⟩ : ∃ nd, nds[as.length]? = some nd :=
    ⟨_, List.getElem?_eq_getElem (by rw [hlen]; exact hlt)⟩
  rw [W.ftOf_fnOf_run hplainB m hoff hcov hag hF hps hpf ht hts hj as hfa hlt,
    W.fnOf_read htyN hlen hcur (fun l nd h => (hnds l nd h).1) M' φ hps₁ as nd hnd]
  -- the signature's side at the fill, cut to the prefix
  have hsol : (ordOf ((kindsB (ctorAt s.g t j)).take as.length) as).length =
      ((kindsB (ctorAt s.g t j)).take as.length).count false := ordOf_length _ _
  have hfl : ((fillW (kindsB (ctorAt s.g t j)) (ordOf ((kindsB (ctorAt s.g t j)).take as.length)
      as)).take as.length).length = as.length := by
    simp only [List.length_take, fillW, wenc_length]; omega
  have hR := W.fnOf_read htyN hlen hcur (fun l nd h => (hnds l nd h).1) m.M φ₀ hps₁
    ((fillW (kindsB (ctorAt s.g t j)) (ordOf ((kindsB (ctorAt s.g t j)).take as.length)
      as)).take as.length) nd (by rw [hfl]; exact hnd)
  rw [hfl] at hR
  show _ = teleNth (fnOf m.M φ₀ s.g ps t j) (posO (kindsB (ctorAt s.g t j))
    (ordOf ((kindsB (ctorAt s.g t j)).take as.length) as).length)
    (fillW (kindsB (ctorAt s.g t j)) (ordOf ((kindsB (ctorAt s.g t j)).take as.length) as))
  rw [hsol, posO_count_take _ as.length hl hk, teleNth_take, hR]
  -- models, levels, frames
  obtain ⟨⟨hndW, -, -⟩, hndR⟩ := hnds _ nd hnd
  have hord : nd.nestOcc s.p.memberNames s.p.nP (s.p.nP + s.p.k) = false :=
    (hkind _ nd hnd).mp ((kindsB_getElem_false hl).mp hk)
  rw [eval_congr_off (W.agreeOff hag).symm ρ₀ hndR hord,
    eval_congr_φE hφ ρ₀ (lvlOkE_closeTelescope (lvlOkE_of_defined CW.lps) hnd)]
  refine eval_congr_ment nd ρ₀ fun l hlo => ?_
  obtain ⟨z, hz, hzl⟩ := leaf_of_nestOcc' hlo
  have hlt' : l < s.p.nP + s.p.k + as.length := hzl ▸ Expr.fvarLeaves_lt_of_wscoped hndW z hz
  unfold blockFrame
  by_cases h1 : l < s.p.nP
  · simp [h1]
  -- no hole: the field is ordinary
  by_cases h2 : l < s.p.nP + s.p.k
  · have := nestOcc_of_ment (names := s.p.memberNames) (Nat.le_of_not_lt h1) h2 nd hlo
    rw [hord] at this; exact absurd this (by simp)
  simp only [h1, h2, ↓reduceIte]
  obtain ⟨i, rfl⟩ : ∃ i, l = s.p.nP + s.p.k + i := ⟨l - (s.p.nP + s.p.k), by omega⟩
  rw [show s.p.nP + s.p.k + i - (s.p.nP + s.p.k) = i by omega]
  have hi : i < as.length := by omega
  have hiK : i < (kindsB (ctorAt s.g t j)).length := by omega
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take]
  simp only [hi, ↓reduceIte]
  cases hki : (kindsB (ctorAt s.g t j))[i]
  · -- an ordinary earlier field: the fill holds it
    rw [fillW, wenc_ordOf_take _ as _ i (by omega) hi
      (by rw [List.getElem?_eq_getElem hiK, hki])]
  · -- a recursive earlier field: U4
    exfalso
    obtain ⟨ndi, hndi⟩ : ∃ ndi, nds[i]? = some ndi :=
      ⟨_, List.getElem?_eq_getElem (by rw [hlen]; omega)⟩
    have hoc : ndi.nestOcc s.p.memberNames s.p.nP (s.p.nP + s.p.k) = true := by
      cases h : ndi.nestOcc s.p.memberNames s.p.nP (s.p.nP + s.p.k) with
      | true => rfl
      | false =>
        have := (kindsB_getElem_false hiK).mpr ((hkind i ndi hndi).mpr h)
        rw [hki] at this; exact absurd this (by simp)
    have hno := CW.u4_ment hcur (fun l nd h => (hnds l nd h).1) hnd hndi hi hoc
    rw [hlo] at hno
    exact absurd hno (by simp)
