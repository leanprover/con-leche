module

public import ConLeche.Unique.Plain
public import ConLeche.Unique.Split
import ConLeche.Unique.ReadPres

public section

/-!
# The run's telescope signature, and the signature side from a reading (task #643)

Step 5′'s set-level assembly.  `runTSig M₀ φ₀ g ps` is the telescope signature of the run's
classes read in one model `M₀` (the pre-block model: what it reads names no block constant):
the index telescopes, the field kinds (`kindsB`), the ordinary domains (of the walked
telescope `tyN`, `fnOf`), the position telescopes, callee classes and indices of the recursive
fields, and the declared result indices, each read at the **fill** `fillW ks so` of an ordinary
prefix `so` (the point at every recursive field).  `runAlg T X cv` is the algebra of a model: carriers `X`, constructor
`(c, j)` the constructor value `cv c j` applied to the encoding `TSig.enc`.

A model `M'` at level values `φ` is **read** by `T` (`ReadSide`) when its presentation
`readPres M' φ g ps` agrees with `T`:
* `TypingSide` — the field telescope's ordinary domains are `T.od`, its recursive domains
  `T.rdX X`, the `ih` telescopes and indices `T.pt`, `T.ix`, the result indices `T.res`: the
  readings at `M'` depend on the ordinary prefix only and are `M₀`'s (THE TYPING LEMMA's
  piece; the recursive domains also carry the run's walked-type fact);
* `RunSide` — the run facts: the index telescopes, the `ih` majors are the applied fields,
  the constructors are typed in `M'`, the carriers and constructor values at `φ` are `X`, `cv`,
  the carriers are types, the parameters fit.

`ReadSide.sigSide`: a model read at every admissible level-value list has a `SigSide`.
-/

namespace ConLeche.Unique

open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.Model
open ConLeche.SetTheory.Tower (TeleS FitsS teleNth)
open ConLeche (Env Expr Name Level ConstantInfo BlockShape ClassGen ClassCtor ClassField σ₀ ρ₀ mkFEnv)

universe u

variable {V : Type u} [SetTheory V]

/-! ## Prefix fits and telescopes compared domain by domain -/

/-- `as` fits the first `as.length` binders of `T`. -/
@[expose] def FitsP : {n : Nat} → TeleS V n → List V → Prop
  | _, _, [] => True
  | _, .nil, _ :: _ => False
  | _, .cons A B, a :: as => a ∈ˢ A ∧ FitsP (B a) as

/-- **Two telescopes with the same domains along the fitting prefixes have the same fits.** -/
theorem fitsS_iff_of_teleNth : ∀ {n n' : Nat} {T : TeleS V n} {T' : TeleS V n'}, n = n' →
    (∀ as, FitsP T as → (h : as.length < n) →
      teleNth T as.length as = teleNth T' as.length as) →
    ∀ fs, FitsS T fs ↔ FitsS T' fs
  | _, _, .nil, T', hn, _, fs => by
    subst hn; cases T'; cases fs <;> simp [FitsS]
  | _, _, .cons A B, T', hn, h, fs => by
    subst hn
    cases T' with
    | cons A' B' =>
      have hA : A = A' := h [] trivial (by simp)
      subst hA
      cases fs with
      | nil => simp [FitsS]
      | cons a as =>
        simp only [FitsS]
        refine and_congr_right fun ha => fitsS_iff_of_teleNth rfl (fun bs hb hl => ?_) as
        exact h (a :: bs) ⟨ha, hb⟩ (by simp; omega)

/-- **The woven telescope's domain at a prefix.** -/
theorem teleNth_weave {od : List V → V} {rd : Nat → List V → V} :
    ∀ (ks : List Bool) (so : List V) (r : Nat) (as : List V) (h : as.length < ks.length),
    teleNth (weave od rd ks so r) as.length as =
      if ks[as.length] then rd (r + (ks.take as.length).count true)
        (so ++ ordOf (ks.take as.length) as)
      else od (so ++ ordOf (ks.take as.length) as)
  | false :: _, so, r, [], _ => by simp [weave, teleNth, ordOf]
  | true :: _, so, r, [], _ => by simp [weave, teleNth, ordOf]
  | false :: ks, so, r, a :: as, h => by
    have := teleNth_weave (od := od) (rd := rd) ks (so ++ [a]) r as (by simpa using h)
    simpa [weave, teleNth, ordOf] using this
  | true :: ks, so, r, a :: as, h => by
    have := teleNth_weave (od := od) (rd := rd) ks so (r + 1) as (by simpa using h)
    simp only [weave, teleNth, List.length_cons, List.getElem_cons_succ, List.take_succ_cons,
      List.count_cons_self, ordOf, List.tail_cons] at this ⊢
    rw [this]; congr 2; omega

/-! ## The run's telescope signature -/

/-- A constructor's field kinds, `true` = recursive. -/
@[expose] def kindsB (x : ClassCtor) : List Bool :=
  (List.range x.nF).map fun i => match x.kinds.getD i .ordinary with
    | .recursive .. => true
    | .ordinary => false

theorem kindsB_length (x : ClassCtor) : (kindsB x).length = x.nF := by simp [kindsB]

theorem length_filterMap_count {α β : Type} (f : α → Option β) :
    ∀ l : List α, (l.filterMap f).length = (l.map fun a => (f a).isSome).count true
  | [] => rfl
  | a :: l => by
    cases h : f a <;> simp [h, length_filterMap_count f l]

theorem recs_length (x : ClassCtor) : x.recs.length = (kindsB x).count true := by
  rw [ConLeche.ClassCtor.recs, length_filterMap_count, kindsB]
  congr 1
  apply List.map_congr_left
  intro i _
  split <;> simp_all

/-- The position of the `k`-th ordinary field. -/
@[expose] def posO : List Bool → Nat → Nat
  | [], _ => 0
  | false :: _, 0 => 0
  | false :: ks, k + 1 => posO ks k + 1
  | true :: ks, k => posO ks k + 1

/-- The fill of an ordinary prefix: the point at every recursive field (`empty` past `so`).
The point, not `empty`: in a `Prop` block every recursive field's value IS the point (a proof),
so there the fill is the actual tuple and no typing argument is needed; in a `Type` block the
readings at the fill name no recursive field (the typing lemma), so any value serves. -/
@[expose] noncomputable def fillW (ks : List Bool) (so : List V) : List V :=
  wenc ks so (List.replicate ks.length pt)

/-- Constructor `(t, j)`'s field telescope, read in `M` at `φ` and the parameters `ps`. -/
@[expose] noncomputable def ftOf (M : Name → List Nat → V) (φ : Name → Nat) (g : ClassGen)
    (ps : List V) (t j : Nat) : TeleS V (ctorAt g t j).nF :=
  evalTele M φ (setFs σ₀ 0 ps) _ ρ₀ (ctorAt g t j).tyD

/-- Constructor `(t, j)`'s WALKED field telescope (the positivity normal form `tyN`), read in
`M` at `φ` and the parameters `ps`.  An ordinary field's walked domain names no block constant
(`nestPos`'s `.ordinary` arm), its declared one may (a β-redex over a recursive field,
`(fun _ : T => Prop) r`, is accepted): the signature reads the walked one. -/
@[expose] noncomputable def fnOf (M : Name → List Nat → V) (φ : Name → Nat) (g : ClassGen)
    (ps : List V) (t j : Nat) : TeleS V (ctorAt g t j).nF :=
  evalTele M φ (setFs σ₀ 0 ps) _ ρ₀ (ctorAt g t j).tyN

/-- Constructor `(t, j)`'s result indices at the fields `fs` (`readPres`'s `resv`). -/
@[expose] noncomputable def resOf (M : Name → List Nat → V) (φ : Name → Nat) (g : ClassGen)
    (ps : List V) (t j : Nat) (fs : List V) : List V :=
  ((ctorRes g (ctorAt g t j)).getAppArgs.drop (g.cls.getD t default).nPc).map
    (eval M φ (setFs σ₀ 0 (xs0 g ps ++ fs)) ρ₀)

/-- Constructor `(t, j)` at the parameters (`readPres`'s `cv`). -/
@[expose] noncomputable def cvOf (M : Name → List Nat → V) (φ : Name → Nat) (g : ClassGen)
    (ps : List V) (t j : Nat) : V :=
  appList (M (ctorAt g t j).cv.name ((g.cls.getD t default).lvls.map (Level.eval φ)))
    ((g.cls.getD t default).ds.map (eval M φ (setFs σ₀ 0 ps) ρ₀))

/-- Recursive field `r`'s `ih` binders and indices (`genIhd`'s `bi`). -/
@[expose] def ihB (g : ClassGen) (t j r : Nat) : List Expr × List Expr :=
  let x := ctorAt g t j
  let D := g.pre.length + x.nF
  let fvs := ((ConLeche.openPisAtFvars x.nF x.tyD g.pre.length).map (·.1)).getD []
  let ws := (ConLeche.targetPiDomsWith fvs x.tyN).getD []
  let q := x.recs.getD r default
  (g.ihParts q.2.1 q.2.2 (ws.getD q.1 default) D).getD ([], [])

/-- **The run's telescope signature**, read in `M₀` at `φ₀` and the parameters `ps`. -/
@[expose] noncomputable def runTSig (M₀ : Name → List Nat → V) (φ₀ : Name → Nat) (g : ClassGen)
    (ps : List V) : TSig V where
  K := g.cls.length
  nI t := (g.cls.getD t default).nIdx
  IT t := evalTele M₀ φ₀ (setFs σ₀ 0 ps) _ ρ₀ (clsTy g t)
  nC t := (g.ctors.getD t []).length
  ks t j := kindsB (ctorAt g t j)
  od t j so := teleNth (fnOf M₀ φ₀ g ps t j) (posO (kindsB (ctorAt g t j)) so.length)
    (fillW (kindsB (ctorAt g t j)) so)
  pn t j r := ((ihB g t j r).1.map g.binder).length
  pt t j r so := openTele M₀ φ₀ ρ₀
    (setFs σ₀ 0 (xs0 g ps ++ fillW (kindsB (ctorAt g t j)) so))
    (g.pre.length + (ctorAt g t j).nF) ((ihB g t j r).1.map g.binder)
  tg t j r := genRecIdx (idRd g) (((ctorAt g t j).recs.getD r default).2.1)
  ix t j r so a := (ihB g t j r).2.map (eval M₀ φ₀
    (setFs (setFs σ₀ 0 (xs0 g ps ++ fillW (kindsB (ctorAt g t j)) so))
      (g.pre.length + (ctorAt g t j).nF) a) ρ₀)
  res t j s := resOf M₀ φ₀ g ps t j
    (fillW (kindsB (ctorAt g t j)) s)

/-- **The algebra of a model**: carriers `X`, constructor `(c, j)` the value `cv c j` applied to
the encoding. -/
@[expose] noncomputable def runAlg (T : TSig V) (X : Nat → List V → V) (cv : Nat → Nat → V) :
    Alg T.sig where
  X := X
  ctor c j s rv := appList (cv c j) (T.enc c j s rv)

/-! ## A model read by the signature -/

section Read

variable (g : ClassGen) (ps : List V) (T : TSig V) (M' : Name → List Nat → V) (φ : Name → Nat)
  (X : Nat → List V → V)

/-- **The typing lemma's piece**: the field telescope's domains, the `ih` telescopes and
indices and the result indices read in `M'` are `T`'s, at the ordinary fields. -/
structure TypingSide : Prop where
  ordDom : ∀ t j as, t < T.K → j < T.nC t → FitsP (ftOf M' φ g ps t j) as →
    (h : as.length < (T.ks t j).length) → (T.ks t j)[as.length] = false →
    teleNth (ftOf M' φ g ps t j) as.length as =
      T.od t j (ordOf ((T.ks t j).take as.length) as)
  recDom : ∀ t j as, t < T.K → j < T.nC t → FitsP (ftOf M' φ g ps t j) as →
    (h : as.length < (T.ks t j).length) → (T.ks t j)[as.length] = true →
    teleNth (ftOf M' φ g ps t j) as.length as =
      T.rdX X t j (((T.ks t j).take as.length).count true)
        (ordOf ((T.ks t j).take as.length) as)
  ihTele : ∀ t j fs, t < T.K → j < T.nC t → FitsS (ftOf M' φ g ps t j) fs →
    ∀ r (h : r < (genIhd M' φ g (idRd g) (xs0 g ps) t j fs).length) a,
      FitsS (genIhd M' φ g (idRd g) (xs0 g ps) t j fs)[r].tele a ↔
        FitsS (T.pt t j r ((ordOf (T.ks t j) fs).take (ordBefore (T.ks t j) r))) a
  ihIs : ∀ t j fs, t < T.K → j < T.nC t → FitsS (ftOf M' φ g ps t j) fs →
    ∀ r (h : r < (genIhd M' φ g (idRd g) (xs0 g ps) t j fs).length) a,
      FitsS (T.pt t j r ((ordOf (T.ks t j) fs).take (ordBefore (T.ks t j) r))) a →
      (genIhd M' φ g (idRd g) (xs0 g ps) t j fs)[r].is a =
        T.ix t j r ((ordOf (T.ks t j) fs).take (ordBefore (T.ks t j) r)) a
  res : ∀ t j fs, t < T.K → j < T.nC t → FitsS (ftOf M' φ g ps t j) fs →
    resOf M' φ g ps t j fs =
      T.res t j (ordOf (T.ks t j) fs)

/-- **The run's facts about a model** (see the module docstring). -/
structure RunSide (cv : Nat → Nat → V) : Prop where
  IT : ∀ t i, t < T.K → (FitsS (T.IT t) i ↔
    FitsS (evalTele M' φ (setFs σ₀ 0 ps) _ ρ₀ (clsTy g t) :
      TeleS V (g.cls.getD t default).nIdx) i)
  ihX : ∀ t j fs, t < T.K → j < T.nC t → FitsS (ftOf M' φ g ps t j) fs →
    ∀ r (h : r < (genIhd M' φ g (idRd g) (xs0 g ps) t j fs).length) a,
      FitsS (genIhd M' φ g (idRd g) (xs0 g ps) t j fs)[r].tele a →
      (genIhd M' φ g (idRd g) (xs0 g ps) t j fs)[r].x a =
        appList ((recOf (T.ks t j) fs).getD r empty) a
  ctorMem : ∀ t j fs, t < T.K → j < T.nC t → FitsS (ftOf M' φ g ps t j) fs →
    appList (cv t j) fs ∈ˢ X t (resOf M' φ g ps t j fs)
  carrier : ∀ t is, X t is = rX M' φ g ps t is
  cvEq : ∀ t j, cvOf M' φ g ps t j = cv t j
  Xty : ∀ t, t < T.K → ∀ i, FitsS (T.IT t) i → IsTy (X t i)
  params : ∀ k, k < g.nP → ps.getD k empty ∈ˢ
    eval M' φ (setFs σ₀ 0 ps) ρ₀ (g.pre.getD k default)

end Read

/-! ## The signature side -/

section Side

variable {g : ClassGen} {ps : List V} {T : TSig V} {M' : Name → List Nat → V} {φ : Name → Nat}
  {X : Nat → List V → V}

/-- **The field telescope read in `M'` is the weave** at the carriers `X`. -/
theorem TypingSide.fitsS_iff (Ty : TypingSide g ps T M' φ X)
    (hks : ∀ t j, T.ks t j = kindsB (ctorAt g t j)) {c j : Nat} (hc : c < T.K) (hj : j < T.nC c)
    (fs : List V) :
    FitsS (ftOf M' φ g ps c j) fs ↔ FitsS (weave (T.od c j) (T.rdX X c j) (T.ks c j) [] 0) fs := by
  refine fitsS_iff_of_teleNth (by rw [hks, kindsB_length]) (fun as hp hl => ?_) fs
  have hl' : as.length < (T.ks c j).length := by rw [hks, kindsB_length]; exact hl
  rw [teleNth_weave _ _ _ as hl']
  cases hk : (T.ks c j)[as.length]
  · simpa using Ty.ordDom c j as hc hj hp hl' hk
  · simpa using Ty.recDom c j as hc hj hp hl' hk

/-- **The encoding fits the field telescope read in `M'`.** -/
theorem TypingSide.enc_fits (Ty : TypingSide g ps T M' φ X)
    (hks : ∀ t j, T.ks t j = kindsB (ctorAt g t j)) (hW : T.sig.WF)
    (hXty : ∀ c, c < T.K → ∀ i, FitsS (T.IT c) i → IsTy (X c i))
    {c j : Nat} {s : List V} {rv : Nat → List V → V} (hc : c < T.K) (hj : j < T.nC c)
    (hs : T.sig.S c j s) (hrv : T.sig.RecOk X c j s rv) :
    FitsS (ftOf M' φ g ps c j) (T.enc c j s rv) := by
  have hlenV : (T.recVals c j s rv).length = (T.ks c j).count true := by simp [TSig.recVals]
  refine (Ty.fitsS_iff hks hc hj _).2 ((fitsS_weave _ _ _ _).2 ⟨s, _, hs, ?_, rfl⟩)
  refine (rFits_iff hs).2 ⟨hlenV, fun r hr => ?_⟩
  rw [T.recVals_getD hr, Nat.zero_add, List.nil_append]
  exact lamTele_mem _ (fun a ha => hrv r hr a ha) fun a ha =>
    hXty _ (hW.tg_lt c j r hc hj hr) _ (hW.ix_mem c j s r a hc hj hs hr ha)

theorem TSig.ordOf_enc {T : TSig V} {c j : Nat} {s : List V} {rv : Nat → List V → V}
    (hs : T.sig.S c j s) : ordOf (T.ks c j) (T.enc c j s rv) = s :=
  ordOf_wenc (oFits_length hs)

/-- **The algebra's constructors read the recursive fields at their positions only.** -/
theorem runAlg_congr (T : TSig V) (X : Nat → List V → V) (cv : Nat → Nat → V) :
    ∀ c j s rv rv', T.sig.Agree c j s rv rv' →
      (runAlg T X cv).ctor c j s rv = (runAlg T X cv).ctor c j s rv' := by
  intro c j s rv rv' h
  simp only [runAlg, TSig.enc, TSig.recVals]
  congr 2
  refine List.map_congr_left fun r hr => lamTele_congr _ fun a ha => h r ?_ a ha
  simpa [TSig.sig] using hr

end Side

variable {M₀ : Name → List Nat → V} {φ₀ : Name → Nat} {g : ClassGen} {ps : List V}
  {M' : Name → List Nat → V} {φ : Name → Nat} {X : Nat → List V → V} {cv : Nat → Nat → V}

/-- **A read model's presentation is faithful** to the run's telescope signature. -/
theorem faithful_of_read (hW : (runTSig M₀ φ₀ g ps).sig.WF)
    (Ty : TypingSide g ps (runTSig M₀ φ₀ g ps) M' φ X)
    (Rn : RunSide g ps (runTSig M₀ φ₀ g ps) M' φ X cv) :
    Nonempty (readPres M' φ g ps (runTSig M₀ φ₀ g ps).sig
      (runAlg (runTSig M₀ φ₀ g ps) X cv)).Faithful := by
  have hks : ∀ t j, (runTSig M₀ φ₀ g ps).ks t j = kindsB (ctorAt g t j) := fun _ _ => rfl
  have hE := fun {c j s rv} hc hj hs hrv => Ty.enc_fits hks hW Rn.Xty (c := c) (j := j) (s := s)
    (rv := rv) hc hj hs hrv
  refine TSig.faithful _ hW Rn.Xty (fun c i hc => Rn.IT c i hc)
    (fun c j fs hc hj => Ty.fitsS_iff hks hc hj fs) ?_ ?_ ?_ ?_
  · intro c j s rv _ _ _ _
    show appList (cv c j) _ = appList (cvOf M' φ g ps c j) _
    rw [Rn.cvEq]
  · intro c j s rv hc hj hs hrv
    have := Ty.res c j _ hc hj (hE hc hj hs hrv)
    rwa [TSig.ordOf_enc hs] at this
  · intro c j s rv _ _ _ _
    simp only [readPres, genIhd, List.length_map]
    exact recs_length _
  · intro c j s rv hc hj hs hrv r h
    have hfs := hE hc hj hs hrv
    have ht := Ty.ihTele c j _ hc hj hfs r h
    have hi := Ty.ihIs c j _ hc hj hfs r h
    have hx := Rn.ihX c j _ hc hj hfs r h
    rw [TSig.ordOf_enc hs] at ht hi
    refine ⟨?_, ht, fun a ha => ⟨hi a ha, hx a ((ht a).2 ha)⟩⟩
    have h' : r < (ctorAt g c j).recs.length := by simpa [readPres, genIhd, ctorAt] using h
    simp [readPres, genIhd, runTSig, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h']
    rfl

/-- **The signature side of a model read at every admissible level-value list.** -/
theorem sigSide_of_read {lpsR : List Name} {Vs : List Nat → Prop}
    (hW : (runTSig M₀ φ₀ g ps).sig.WF) (hne : ∃ vals, Vs vals)
    (H : ∀ vals, Vs vals →
      TypingSide g ps (runTSig M₀ φ₀ g ps) M' (Level.assign lpsR vals) X ∧
      RunSide g ps (runTSig M₀ φ₀ g ps) M' (Level.assign lpsR vals) X cv) :
    SigSide g (runAlg (runTSig M₀ φ₀ g ps) X cv) M' lpsR ps Vs := by
  obtain ⟨vals₀, hv₀⟩ := hne
  obtain ⟨Ty₀, Rn₀⟩ := H vals₀ hv₀
  refine ⟨⟨fun c j s rv hc hj hs hrv => ?_, runAlg_congr _ _ _⟩,
    fun vals hv => (H vals hv).2.carrier, fun vals hv => (H vals hv).2.params,
    fun vals hv => faithful_of_read hW (H vals hv).1 (H vals hv).2⟩
  have hfs := Ty₀.enc_fits (fun _ _ => rfl) hW Rn₀.Xty hc hj hs hrv
  have hm := Rn₀.ctorMem c j _ hc hj hfs
  rwa [Ty₀.res c j _ hc hj hfs, TSig.ordOf_enc hs] at hm

/-- **The plain block's uniqueness theorem over the run's telescope signature**: the signature
is `runTSig` read in the pre-block model, the algebras are `runAlg` of each model's carriers and
constructor values, and each model is read by the signature (`TypingSide`, `RunSide`) at every
elimination level. -/
theorem _root_.ConLeche.RunView.plain_iso_read {env env₂ : Env} {block : List ConstantInfo} {p₀ : BlockShape}
    {nPd : Nat} (v : RunView env block p₀ env₂) (hdp : ConLeche.readBlock nPd block = .ok p₀)
    (R : ConLeche.GenStageRun .verified
      (mkFEnv (ConLeche.consBlockCtors v.p₁.nP v.p₁.ctorGroups v.env₁)) v.p₁
      (ConLeche.blockNestedBit v.p₁ v.kinds) v.ctx.params v.st.ctorNfs.toList v.rd v.Ms block
      v.out)
    (hSF : ConLeche.Verify.StoredFacts env)
    (hreads : ConLeche.blockReadsOk env₂.find? p₀ = .ok ()) (hplainB : ∀ M ∈ R.g.cls, M.member.isSome = true)
    (m : EnvModel V env) (hoff : OffBase env m.M) (hcov : LfpCover m [])
    (hnd : (ConLeche.recLps v.p₁).Nodup) (φ₀ : Name → Nat)
    {ps : List V} (hps : ps.length = R.g.nP) (hW : (runTSig m.M φ₀ R.g ps).sig.WF)
    {lvals : List Nat} (hlv : lvals.length = v.p₁.lps.length)
    {M₁ M₂ : Name → List Nat → V} (B₁ : BlockModel v m M₁) (B₂ : BlockModel v m M₂)
    {X₁ X₂ : Nat → List V → V} {cv₁ cv₂ : Nat → Nat → V}
    (H₁ : ∀ ℓ, TypingSide R.g ps (runTSig m.M φ₀ R.g ps) M₁
        (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ ℓ lvals)) X₁ ∧
      RunSide R.g ps (runTSig m.M φ₀ R.g ps) M₁
        (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ ℓ lvals)) X₁ cv₁)
    (H₂ : ∀ ℓ, TypingSide R.g ps (runTSig m.M φ₀ R.g ps) M₂
        (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ ℓ lvals)) X₂ ∧
      RunSide R.g ps (runTSig m.M φ₀ R.g ps) M₂
        (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ ℓ lvals)) X₂ cv₂)
    {w : Nat} (hwP : v.p₁.large = false → w = 0)
    (hX₁ : ∀ c, c < R.g.cls.length → ∀ i, FitsS ((runTSig m.M φ₀ R.g ps).IT c) i →
      X₁ c i ∈ˢ (univ w : V))
    (hX₂ : ∀ c, c < R.g.cls.length → ∀ i, FitsS ((runTSig m.M φ₀ R.g ps).IT c) i →
      X₂ c i ∈ˢ (univ w : V)) :
    ∀ c, c < R.g.cls.length → ∀ i, FitsS ((runTSig m.M φ₀ R.g ps).IT c) i →
      IsBij (Rel (runAlg (runTSig m.M φ₀ R.g ps) X₁ cv₁) (runAlg (runTSig m.M φ₀ R.g ps) X₂ cv₂)
        c i) (X₁ c i) (X₂ c i) := by
  have side := fun {M' : Name → List Nat → V} {X cv}
      (H : ∀ ℓ, TypingSide R.g ps (runTSig m.M φ₀ R.g ps) M'
          (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ ℓ lvals)) X ∧
        RunSide R.g ps (runTSig m.M φ₀ R.g ps) M'
          (Level.assign (ConLeche.recLps v.p₁) (elimVals v.p₁ ℓ lvals)) X cv) =>
    sigSide_of_read (M₀ := m.M) (φ₀ := φ₀) (g := R.g) (ps := ps) (lpsR := ConLeche.recLps v.p₁)
      (Vs := fun vals => ∃ ℓ, vals = elimVals v.p₁ ℓ lvals) (X := X) (cv := cv) hW ⟨_, 0, rfl⟩
      (by rintro _ ⟨ℓ, rfl⟩; exact H ℓ)
  exact v.plain_iso_at hdp R hSF hreads hplainB m hoff hcov hnd rfl (fun _ _ => rfl) hW hps hlv B₁ B₂
    (side H₁) (side H₂) hwP hX₁ hX₂

end ConLeche.Unique
