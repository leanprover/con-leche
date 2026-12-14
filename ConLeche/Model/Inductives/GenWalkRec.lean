module

public import ConLeche.Model.Inductives.GenWalkRun
public import ConLeche.Semantics.EvalClose

public section

/-!
# A recursive field's walk, read at its frames (task NOTERM, wave B, L5 Gen bulk, phase 4)

The value half of `posD_recShape` (`Verify/Inductives/GenWalkFacts.lean`), by induction on the
positivity derivation, never on the run: a recursive or reflexive field's walked normal form is
a closed telescope `closeTelescope bs dep w` of hole-free domains over the member hole applied
to hole-free indices, and the field's INPUT `e` reads, at every frame of a set `P` where `e` is
a placed, graded type, as `piTele` of the opened domains of the hole's value applied to the
indices' values, the leaf a graded type along every fit of the domains (`FieldRead`,
`posD_fieldRead`; the whnf steps by `whnf_stepS`, the binders by `FrameDom.open`).

Along a telescope walk (`FieldTele`, `FieldTele.of_walk`) every recursive field has this reading
under the earlier input domains opened at their levels, and `readField` reads field
`i` at a frame extended by a fit of the earlier domains (`chainS`).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS teleNth)
open ConLeche (Env Expr Name NestCtx NestHole NestFieldKind PosD PosJ PosTree pureOps ρ₀
  closeTelescope)

universe w

variable {V : Type w} [SetTheory V]

/-! ## 1. One recursive field -/

/-- The domains `bs` framed at their opening levels `dep, dep + 1, …`. -/
@[expose] def FramesAt (dep : Nat) (bs : List Expr) : Prop :=
  ∀ m (h : m < bs.length), Frame (dep + m) bs[m]

theorem FramesAt.cons {dep : Nat} {a : Expr} {bs : List Expr} (ha : Frame dep a)
    (hbs : FramesAt (dep + 1) bs) : FramesAt dep (a :: bs) := by
  intro m hm
  cases m with
  | zero => simpa using ha
  | succ m =>
    have := hbs m (by simpa using hm)
    rw [show dep + 1 + m = dep + (m + 1) by omega] at this
    simpa using this

inductive FieldLeaf (env : Env) (ctx : NestCtx) (prog : List NestHole) (ts : List PosTree)
    (w : Expr) : NestFieldKind → Prop where
  | member {k i ty} :
    (k = .recursive (i - ctx.nP) ∨ k = .reflexive (i - ctx.nP)) →
    w.getAppFn = .fvar i ty → ctx.nP ≤ i → i < ctx.hiAt 0 →
    w.getAppArgs.length = ctx.nIdxs.getD (i - ctx.nP) 0 →
    (∀ x ∈ w.getAppArgs, x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false) →
    FieldLeaf env ctx prog ts w k
  | progress {i ty h} :
    w.getAppFn = .fvar i ty → ctx.hiAt 0 ≤ i → i < ctx.hiAt prog.length →
    prog.reverse[i - ctx.hiAt 0]? = some h → w.getAppArgs.length = h.nIdx →
    (∀ x ∈ w.getAppArgs, x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false) →
    FieldLeaf env ctx prog ts w .inProgress
  | nested {b n us nPc nI L cty grp anc kids} :
    w.getAppFn = .const n us → ctx.names.contains n = false →
    ConLeche.nestContainer ctx n = some (nPc, L) → w.getAppArgs.length = nPc + nI →
    ConLeche.nestInstType (m := ConLeche.CheckM) ctx (pureOps .verified) env (ctx.hiAt prog.length)
      ⟨n, us, w.getAppArgs.take nPc⟩ = .ok (nI, cty) →
    (∀ x ∈ w.getAppArgs.drop nPc, x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false) →
    (∀ x ∈ w.getAppArgs.take nPc, x.bvarB = 0 ∧ Expr.WScoped (ctx.hiAt prog.length) x) →
    n ∈ grp.map (·.1) → PosTree.node prog anc ⟨n, us, w.getAppArgs.take nPc⟩ grp kids ∈ ts →
    FieldLeaf env ctx prog ts w (.nested b)

inductive FieldPath (env : Env) : Nat → Expr → List Expr → Expr → Prop where
  | leaf {d e w} : (pureOps .verified).whnf env d e = .ok w → FieldPath env d e [] w
  | pi {d e a b bs w} :
    (pureOps .verified).whnf env d e = .ok (.forallE a b) →
    FieldPath env (d + 1) (b.instantiate1 (.fvar d a)) bs w →
    FieldPath env d e (a :: bs) w

theorem posD_fieldPath {ctx : NestCtx} {env : Env} {J : PosJ} {ts : List PosTree}
    (h : PosD (pureOps .verified) env ctx J ts) :
    ∀ {prog : List NestHole} {dep kb : Nat} {e : Expr} {k : NestFieldKind} {nf : Expr},
      J = .field prog dep kb e k nf → k ≠ .ordinary →
      ∃ bs w, nf = closeTelescope bs dep w ∧ FieldPath env dep e bs w ∧
        FieldLeaf env ctx prog ts w k ∧
        ∀ x ∈ bs, x.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false := by
  induction h with
  | const =>
    intro prog dep kb e k nf hJ hk
    cases hJ
    exact (hk rfl).elim
  | @pi prog₀ dep₀ kb₀ e₀ a b k₀ nb ts hw hocc ha hb ih =>
    intro prog dep kb e k nf hJ hk
    cases hJ
    obtain ⟨bs, w, rfl, hp, hl, hbs⟩ := ih rfl hk
    exact ⟨a :: bs, w, rfl, .pi hw hp, hl, List.forall_mem_cons.mpr ⟨ha, hbs⟩⟩
  | hole hw _ hfn hlo hhi hlen hfree =>
    intro prog dep kb e k nf hJ _
    cases hJ
    exact ⟨[], _, rfl, .leaf hw, .member (by split <;> simp) hfn hlo hhi hlen hfree,
      fun _ hx => nomatch hx⟩
  | frameHole hw _ hfn hlo hhi hk hfree har =>
    intro prog dep kb e k nf hJ _
    cases hJ
    exact ⟨[], _, rfl, .leaf hw, .progress hfn hlo hhi hk har hfree, fun _ hx => nomatch hx⟩
  | @contNew pr _ _ _ w n us L nPc nI cty grp ts hw _ hfn hnm hq hlen _ hidx hds
      hdsw hnI hhead _ _ _ =>
    intro prog dep kb e k nf hJ _
    cases hJ
    have hm : (n, cty) ∈ grp := List.mem_of_getElem? (by rw [← List.head?_eq_getElem?]; exact hhead)
    exact ⟨[], _, rfl, .leaf hw, .nested hfn hnm hq hlen hnI hidx
      (fun x hx => ⟨(hds x hx).1, hdsw x hx⟩) (List.mem_map_of_mem (f := (·.1)) hm)
      (List.mem_singleton_self _), fun _ hx => nomatch hx⟩
  | contHit hw _ hfn hnm hq hlen _ hidx hds hdsw hnI hmem _ _ =>
    intro prog dep kb e k nf hJ _
    cases hJ
    exact ⟨[], _, rfl, .leaf hw, .nested hfn hnm hq hlen hnI hidx
      (fun x hx => ⟨(hds x hx).1, Expr.WScoped.mono
        (by simp only [NestCtx.hiAt]; omega) (hdsw x hx)⟩) hmem (List.mem_singleton_self _),
      fun _ hx => nomatch hx⟩
  | _ => intro _ _ _ _ _ _ hJ; cases hJ

theorem FieldPath.read {M : Name → List Nat → V} {φ : Name → Nat} {env : Env}
    {dep : Nat} {P : (Nat → V) → Prop} {e w : Expr} {bs : List Expr}
    (hp : FieldPath env dep e bs w) (hred : RedSound M φ env)
    (hfr : Frame dep e) (hP : FrameDom M φ P e) :
    (closeTelescope bs dep w).looseBVarsBounded 0 = true ∧
    Expr.WScoped dep (closeTelescope bs dep w) ∧
    FramesAt dep bs ∧ Frame (dep + bs.length) w ∧ CloseOk closeTelescope dep bs w ∧
    ∀ σ, P σ →
      evalF M φ e σ = piTele (openTele M φ ρ₀ σ dep bs) (fun as => eval M φ (setFs σ dep as) ρ₀ w) ∧
      ∀ as, FitsS (openTele M φ ρ₀ σ dep bs) as →
        FvarsOk M φ (setFs σ dep as) w ∧ WellDenotedTy M φ (setFs σ dep as) ρ₀ w := by
  induction hp generalizing P with
  | leaf hw =>
    have ⟨hfw, _, hPw, heq⟩ := whnf_stepS hred hw hfr hP
    refine ⟨hfw.2.1, hfw.1, fun m hm => absurd hm (Nat.not_lt_zero _), hfw, trivial,
      fun σ hσ => ⟨?_, fun as hfit => ?_⟩⟩
    · rw [heq σ hσ]
      simp only [evalF, openTele, piTele_nil, setFs_nil]
    · cases as with
      | nil => simpa using hPw σ hσ
      | cons _ _ => exact hfit.elim
  | @pi dep₀ e a b bs w hw _ ih =>
    have ⟨hfw, _, hPw, heq⟩ := whnf_stepS hred hw hfr hP
    have ⟨hPb, _⟩ := FrameDom.open hfw hPw
    have ⟨hfa, hwb, hbb, hLb, _, _⟩ := Rules.Frame.binder (Or.inr rfl) hfw
    have ⟨hnbB, hnbW, hFs, hFw, hok, hval⟩ := ih (Rules.Frame.open hfa hwb hbb hLb) hPb
    refine ⟨?_, ?_, FramesAt.cons hfa hFs, by simpa [Nat.add_assoc, Nat.add_comm 1] using hFw,
      ⟨hnbB, hnbW.fvarsBelow, hok⟩, fun σ hσ => ⟨?_, ?_⟩⟩
    · exact Bool.and_eq_true_iff.mpr ⟨hfa.2.1, ConLeche.looseBVarsBounded_abstract1 _ 0 hnbB⟩
    · simp only [closeTelescope, Expr.WScoped]
      exact ⟨hfa.1, ConLeche.WScoped.abstract1 0 hnbW⟩
    · rw [heq σ hσ]
      simp only [evalF, eval_forallE, openTele, piTele_cons]
      refine piV_congr fun x hx => ?_
      rw [← eval_open hwb.fvarsBelow x ρ₀ (ty := a)]
      have h := (hval (setF σ dep₀ x) ⟨σ, x, rfl, hσ, hx⟩).1
      simp only [evalF] at h
      rw [h]
      rfl
    · intro as hfit
      cases as with
      | nil => exact hfit.elim
      | cons x as =>
        rw [setFs_cons]
        exact (hval (setF σ dep₀ x) ⟨σ, x, rfl, hσ, hfit.1⟩).2 as hfit.2

inductive FieldRead (M : Name → List Nat → V) (φ : Name → Nat) (env : Env) (ctx : NestCtx)
    (prog : List NestHole) (ts : List PosTree) (dep : Nat) (P : (Nat → V) → Prop)
    (e : Expr) (k : NestFieldKind) : Expr → Prop where
  | mk {bs w} :
    (closeTelescope bs dep w).looseBVarsBounded 0 = true →
    Expr.WScoped dep (closeTelescope bs dep w) → FieldLeaf env ctx prog ts w k →
    FramesAt dep bs → Frame (dep + bs.length) w → CloseOk closeTelescope dep bs w →
    (∀ b ∈ bs, b.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false) →
    (∀ σ, P σ →
      evalF M φ e σ = piTele (openTele M φ ρ₀ σ dep bs) (fun as => eval M φ (setFs σ dep as) ρ₀ w) ∧
      ∀ as, FitsS (openTele M φ ρ₀ σ dep bs) as →
        FvarsOk M φ (setFs σ dep as) w ∧ WellDenotedTy M φ (setFs σ dep as) ρ₀ w) →
    FieldRead M φ env ctx prog ts dep P e k (closeTelescope bs dep w)

theorem posD_fieldRead {M : Name → List Nat → V} {φ : Name → Nat} {ctx : NestCtx}
    {env : Env} (hred : RedSound M φ env) {J : PosJ} {ts : List PosTree}
    (h : PosD (pureOps .verified) env ctx J ts) :
    ∀ {prog : List NestHole} {dep kb : Nat} {e : Expr} {k : NestFieldKind} {nf : Expr},
      J = .field prog dep kb e k nf → k ≠ .ordinary →
      Frame dep e → ∀ {P : (Nat → V) → Prop}, FrameDom M φ P e →
        FieldRead M φ env ctx prog ts dep P e k nf := by
  intro prog dep kb e k nf hJ hk hfr P hP
  obtain ⟨bs, w, rfl, hp, hl, hbs⟩ := posD_fieldPath h hJ hk
  have ⟨hb, hw, hFs, hFw, hok, hv⟩ := hp.read hred hfr hP
  exact .mk hb hw hl hFs hFw hok hbs hv

theorem eval_fieldHole {M : Name → List Nat → V} {φ : Name → Nat}
    {w ty : Expr} {i d : Nat} (hfn : w.getAppFn = .fvar i ty) (hi : i < d)
    (σ : Nat → V) (as : List V) :
    eval M φ (setFs σ d as) ρ₀ w =
      appList (σ i) (w.getAppArgs.map (eval M φ (setFs σ d as) ρ₀)) := by
  conv => lhs; rw [← Expr.mkAppN_getApp w]
  rw [eval_mkAppN_appList, hfn, eval_fvar, setFs_lt as hi]

/-! ## 2. Along a telescope -/

theorem FieldTele.of_walk {M : Name → List Nat → V} {φ : Name → Nat}
    {F : NestFieldKind → Nat → ((Nat → V) → Prop) → Expr → Expr → Prop}
    {ctx : NestCtx} {env : Env} {prog : List NestHole} {base nF j lo : Nat} {cur : Expr}
    {ks : List NestFieldKind} {nds : List Expr} {res : Expr} {ts : List PosTree}
    (h : PosD (pureOps .verified) env ctx (.tele prog base nF j cur ks nds res) ts)
    (hhi : lo ≤ base + j) (hfr : Frame (base + j) cur) {P : (Nat → V) → Prop}
    (hP : FrameDom M φ P cur)
    (read : ∀ {d A k nd us Q}, PosD (pureOps .verified) env ctx (.field prog d 0 A k nd) us →
      (∀ t ∈ us, t ∈ ts) → lo ≤ d → Frame d A → FrameDom M φ Q A → F k d Q nd A) :
    FieldTele M φ F ks nds (base + j) P cur := by
  induction ks generalizing nF j cur nds ts P with
  | nil => cases h; exact .nil
  | cons k ks ih =>
    cases h with
    | teleCons ha hb =>
      have ⟨hPb, hPa⟩ := FrameDom.open hfr hP
      have ⟨hfa, hwb, hbb, hLb, _, _⟩ := Rules.Frame.binder (Or.inr rfl) hfr
      refine .cons (read ha (fun _ ht => List.mem_append_left _ ht) hhi hfa hPa)
        (ih hb (by omega) (Rules.Frame.open hfa hwb hbb hLb) hPb ?_)
      exact fun h' hs => read h' fun t ht => List.mem_append_right _ (hs t ht)

theorem readField {M : Name → List Nat → V} {φ : Name → Nat} {ctx : NestCtx} {env : Env}
    (hred : RedSound M φ env) {prog : List NestHole} {base nF j i : Nat} {cur : Expr}
    {ks : List NestFieldKind} {nds : List Expr} {res : Expr} {ts : List PosTree}
    (h : PosD (pureOps .verified) env ctx (.tele prog base nF j cur ks nds res) ts)
    (hfr : Frame (base + j) cur) {P : (Nat → V) → Prop}
    (hP : FrameDom M φ P cur) (hi : i < nds.length) :
    ∃ k Q, ks[i]? = some k ∧ (∀ σ, chainS M φ cur (base + j) P i σ → Q σ) ∧
      (k ≠ .ordinary → ∃ us nf, (∀ t ∈ us, t ∈ ts) ∧ nds[i] = nf ∧
        FieldRead M φ env ctx prog us (base + j + i) Q (openDomE cur (base + j) i) k nf) := by
  have ht := FieldTele.of_walk (F := fun k d Q nd e =>
      k ≠ .ordinary → ∃ us nf, (∀ t ∈ us, t ∈ ts) ∧ nd = nf ∧
        FieldRead M φ env ctx prog us d Q e k nf)
    h (Nat.zero_le _) hfr hP fun ha hs _ hfa hPa hne =>
      ⟨_, _, hs, rfl, posD_fieldRead hred ha rfl hne hfa hPa⟩
  have ⟨k, Q, heq, hr, hQ⟩ := ht.get hi
  exact ⟨k, Q, heq, hQ, hr⟩

/-! ## 3. At the root crest -/

/-- **A recursive field of a member constructor, read at the root crest** (`RootReads` and the
root walk's telescope derivation): at a hole tuple and fitting fields, the datum's `i`-th field
set is `piTele` of the walked field's opened domains of member `t`'s hole applied to its indices,
the walked field's leaf a graded type along every fit. -/
theorem rootField_read {M₁ : Name → List Nat → V} {p : ConLeche.BlockShape} {env₁ : Env}
    {d : BlockData V} {ψ : Name → Nat} {ps : List V} {c j : Nat}
    (h : RootReads M₁ p env₁ d ψ ps c j) (hred : RedSound M₁ ψ env₁)
    (hd : d.nP + d.k = (rootCtx p env₁).hiAt 0)
    {ks : List NestFieldKind} {nds : List Expr} {cur : Expr} {ts : List PosTree}
    (htele : PosD (pureOps .verified) env₁ (rootCtx p env₁)
      (.tele [] ((rootCtx p env₁).hiAt 0) (d.nF c j) 0 (rootCrest p env₁ c j) ks nds cur) ts)
    (hfr : Frame ((rootCtx p env₁).hiAt 0) (rootCrest p env₁ c j))
    (hst : ((rootCrest p env₁ c j).stripPis (d.nF c j)).isSome = true)
    {X : Nat → V} (hX : InTupleSpace (d.w ψ) d.k (d.toLfp.idx ψ ps) X) {fs : List V}
    (hfs : FitsS (d.fields ψ c j ps (d.toLfp.holes ψ ps X)) fs) {i t : Nat}
    (hi : i < d.nF c j) (hin : i < nds.length)
    (hk : ks[i]? = some (.recursive t) ∨ ks[i]? = some (.reflexive t)) :
    ∃ (bs : List Expr) (w ty : Expr), nds[i] = closeTelescope bs (d.nP + d.k + i) w ∧
      w.getAppFn = .fvar ((rootCtx p env₁).nP + t) ty ∧
      (rootCtx p env₁).nP + t < (rootCtx p env₁).hiAt 0 ∧
      w.getAppArgs.length = (rootCtx p env₁).nIdxs.getD t 0 ∧
      FramesAt (d.nP + d.k + i) bs ∧ Frame (d.nP + d.k + i + bs.length) w ∧
      CloseOk closeTelescope (d.nP + d.k + i) bs w ∧
      (∀ x ∈ w.getAppArgs,
        x.nestOcc (rootCtx p env₁).names (rootCtx p env₁).nP ((rootCtx p env₁).hiAt 0) = false) ∧
      (∀ b ∈ bs,
        b.nestOcc (rootCtx p env₁).names (rootCtx p env₁).nP ((rootCtx p env₁).hiAt 0) = false) ∧
      teleNth (d.fields ψ c j ps (d.toLfp.holes ψ ps X)) i (fs.take i) =
        piTele (openTele M₁ ψ ρ₀ (blockFrame d.nP d.k ps (d.toLfp.holes ψ ps X) (fs.take i))
          (d.nP + d.k + i) bs) (fun as =>
          appList (blockFrame d.nP d.k ps (d.toLfp.holes ψ ps X) (fs.take i)
              ((rootCtx p env₁).nP + t))
            (w.getAppArgs.map (eval M₁ ψ
              (setFs (blockFrame d.nP d.k ps (d.toLfp.holes ψ ps X) (fs.take i))
                (d.nP + d.k + i) as) ρ₀))) ∧
      ∀ as, FitsS (openTele M₁ ψ ρ₀
          (blockFrame d.nP d.k ps (d.toLfp.holes ψ ps X) (fs.take i)) (d.nP + d.k + i) bs) as →
        WellDenotedTy M₁ ψ (setFs (blockFrame d.nP d.k ps (d.toLfp.holes ψ ps X) (fs.take i))
          (d.nP + d.k + i) as) ρ₀ w := by
  have ht := readField hred htele (by simpa using hfr) h.dom hin
  rw [Nat.add_zero, ← hd] at ht
  have ⟨k, Q, heq, hQ, hr⟩ := ht
  rw [heq, Option.some.injEq, Option.some.injEq] at hk
  have ⟨us, nf, _, hnd, hread⟩ := hr (by rcases hk with rfl | rfl <;> simp)
  cases hread with
  | @mk bs w _ _ hl hFs hFw hok hbs hv =>
    cases hl with
    | @member _ l ty hl hfn hlo hlt hlen hfree =>
      have he : l - (rootCtx p env₁).nP = t := by
        rcases hl with rfl | rfl <;> simp at hk <;> exact hk
      subst t
      have ⟨hval, hwd⟩ := hv _ (hQ _ (rootReads_openFits h hX hst hfs hi))
      rw [Nat.add_sub_of_le hlo]
      refine ⟨bs, w, ty, hnd, hfn, hlt, hlen, hFs, hFw, hok, hfree, hbs, ?_,
        fun as ha => (hwd as ha).2⟩
      rw [rootReads_teleNth h hX hfs hi, hval]
      exact congrArg _ (funext (eval_fieldHole hfn (by omega) _))
    | progress | nested => simp at hk

end ConLeche.Model
