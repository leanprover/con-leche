module

public import ConLeche.Model.Inductives.GenClsSem
public import ConLeche.Model.Inductives.GenRecAssembly

public section

/-!
# The class induction at a plain block, and the class reading at the run's classes
(task NOTERM, wave B, L5 Gen bulk)

* `TgtCls.classInd_one` — `classInd_single` for classes that are ONE clause at ONE frame on the
  family's recursors (`c < K`) only: the run's classes `genCls` at a block without outside
  class are the block's datum at the recursor's levels and the prefix's parameters there, and
  junk past `K`;
* `GenCallCrest` — the landing of the generated calls at a hole frame, the one row the class
  induction asks of the generated rules: every `ih` of a decoding whose fields hole-fit at a
  tuple `Y` calls a live class, its index arguments fit the callee's index telescope, and its
  applied field is a field applied along the `ih` telescope, lying in the callee's hole at `Y`
  (the crest's field domain at `Y`: `∀ a⃗, hole_t e⃗`);
* `genClsS_classInd` — **the class induction at the generated calls**, for a block whose
  recursors' classes are all members (`hind` of `GenFam.good_of`), from `GenCallCrest`;
* `genClsS_member` / `genClsS_out` — the run's classes, member and outside, as the class data the
  decoding reads (`TgtCls.dec_of_declared` with `declared_reads`): `genCls_declared_member`,
  `genCls_declared_out`.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory (GraphRecKit tagged unionSet mem_unionSet tagged_mem_unionSet tagged_inj
  InTupleSpace TupleLe lfpTuple_mem)
open ConLeche.SetTheory.Tower (TeleS FitsS TeleEq mkTower ptAt ptAt_mkTower_mem)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal TargetMajor ClassGen ClassRead
  instPisWith ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]

/-! ## 1. The class induction at classes of one clause on the family -/

namespace TgtCls

/-- **The class induction at classes of one clause at one frame on the family** (`c < K`; the
classes past `K` are not read): lfp induction at the clause, where every call of a decoding
whose fields hole-fit at a tuple `Y` below the carrier lands, tagged at a live class, in `Y`'s
component of its class. -/
theorem classInd_one {C : TgtCls V} {M : Name → List Nat → V} {K : Nat} (h : C.Ok M K)
    {D : LfpDatum V} {ψ : Name → Nat} {ps : List V → List V}
    (hone : ∀ c, c < K → C.D c = D ∧ C.ψ c = ψ ∧ C.ps c = ps)
    {call : Nat → Nat → List V → V → Prop} {xs : List V}
    (hland : ∀ Y, InTupleSpace (D.w ψ) D.N (D.idx ψ (ps xs)) Y →
      TupleLe D.N (D.idx ψ (ps xs)) Y (D.carrier ψ (ps xs)) →
      ∀ c, c < K → C.Live xs c → ∀ t, t ∈ˢ D.idx ψ (ps xs) (C.m c) →
      ∀ j fs, D.HFits ψ (ps xs) Y t (C.m c) j fs →
      ∀ v, v ∈ˢ unionSet K (C.Is xs) (C.Cr xs) → call c j fs v →
        ∃ c' t' y, c' < K ∧ C.Live xs c' ∧ t' ∈ˢ D.idx ψ (ps xs) (C.m c') ∧
          y ∈ˢ app (Y (C.m c')) t' ∧ v = tagged c' t' y) :
    C.ClassInd K call xs := by
  intro P hSep hstep v hv
  obtain ⟨c0, hc0, i0, hi0, x0, hx0, rfl⟩ := mem_unionSet.mp hv
  obtain ⟨hD0, hψ0, hp0⟩ := hone c0 hc0
  have hl0 := live_of_mem_Is hi0
  have hp : FitsS (D.params ψ) (ps xs) := by
    have := hl0.2; rw [hD0, hψ0, hp0] at this; exact this
  have hcl : LfpClause M D := hD0 ▸ h.cl c0 hc0
  let S : V := sep (unionSet K (C.Is xs) (C.Cr xs)) P hSep
  let Pm : Nat → V → V → Prop := fun n t y =>
    ∀ c, c < K → C.m c = n → C.Live xs c → tagged c t y ∈ˢ S
  have hPm_def : ∀ n, n < D.N → DefRel 2 fun v => Pm n (v 0) (v 1) := fun n _ => by
    refine DefRel.finForall_lt fun c _ => ?_
    by_cases hmc : C.m c = n ∧ C.Live xs c
    · have htagged : DefRel 2 fun v => tagged c (v 0) (v 1) ∈ˢ S := by fo_def
      exact htagged.congr fun v =>
        ⟨fun h _ _ => h, fun h => h hmc.1 hmc.2⟩
    · exact (DefRel.true (V := V)).congr fun v =>
        ⟨fun _ h1 h2 => absurd ⟨h1, h2⟩ hmc, fun _ => trivial⟩
  have hind := hcl.induction hp Pm hPm_def fun Y hY hle hYP n _ t ht j fs hf => by
    intro c hc hmc hl
    subst hmc
    obtain ⟨hDc, hψc, hpc⟩ := hone c hc
    have hNc : C.m c < D.N := hDc ▸ h.lt_N hc
    have hfC : C.fit xs c t j fs := by
      have := hcl.fitsMono ψ (ps xs) hp Y _ hY (lfpTuple_mem _ _ _ _) hle _ hNc t j fs hf
      simp only [fit]; rw [hDc, hψc, hpc]; exact this
    have hti : t ∈ˢ C.Is xs c := by
      rw [Is_of hl, hDc, hψc, hpc]; exact ht
    obtain ⟨hdec, hmem⟩ := dec_of_fit h hc hti hfC
    have hinj : C.injX c j fs = D.inj ψ (C.m c) j fs := by
      simp only [injX]; rw [hDc, hψc]
    rw [hinj] at hdec hmem
    refine mem_sep.mpr ⟨hmem, hstep _ hmem ⟨_, hdec, fun y hyU hcy => ?_⟩⟩
    obtain ⟨c', t', y', hc', hl', ht', hy', rfl⟩ := hland Y hY hle c hc hl t ht j fs hf y hyU hcy
    have hNc' : C.m c' < D.N := (hone c' hc').1 ▸ h.lt_N hc'
    exact (mem_sep.mp (hYP (C.m c') hNc' t' ht' y' hy' c' hc' rfl hl')).2
  have hNc0 : C.m c0 < D.N := hD0 ▸ h.lt_N hc0
  have hi0' : i0 ∈ˢ D.idx ψ (ps xs) (C.m c0) := by
    have := idx_of_mem_Is hi0; rw [hD0, hψ0, hp0] at this; exact this
  have hx0' : x0 ∈ˢ app (D.carrier ψ (ps xs) (C.m c0)) i0 := by
    have := hx0; simp only [Cr] at this; rw [hD0, hψ0, hp0] at this; exact this
  exact (mem_sep.mp (hind (C.m c0) hNc0 i0 hi0' x0 hx0' c0 hc0 rfl hl0)).2

end TgtCls

/-! ## 2. The generated calls land, at a plain block -/

/-- **The landing of the generated calls at a hole frame** (the class induction's row of the
generated rules), at classes of one clause `D` at one frame (`ψ`, `ps`): at every tuple `Y` of
the space below the carrier, at a decoding `(c, j, fs)` of a live class whose fields hole-fit at
`Y`, every `ih` `q` of the family's `ih` data calls a live class `q.t < K`, its index arguments
fit the callee's index telescope, and its applied field is field `i` applied along the `ih`
telescope, which lies in the callee's hole at `Y` over the `ih` telescope (the field's crest
domain at the holes of `Y`). -/
@[expose] def GenCallCrest (C : TgtCls V) (K : Nat) (D : LfpDatum V) (ψ : Name → Nat)
    (ps : List V → List V) (ihd : List V → Nat → Nat → List V → List (GenIh V))
    (xs : List V) : Prop :=
  ∀ Y, InTupleSpace (D.w ψ) D.N (D.idx ψ (ps xs)) Y →
    TupleLe D.N (D.idx ψ (ps xs)) Y (D.carrier ψ (ps xs)) →
    ∀ c, c < K → C.Live xs c → ∀ t, t ∈ˢ D.idx ψ (ps xs) (C.m c) →
    ∀ j fs, D.HFits ψ (ps xs) Y t (C.m c) j fs →
    ∀ q ∈ ihd xs c j fs, q.t < K ∧ C.Live xs q.t ∧ C.m q.t < D.k ∧ ∃ i,
      (∀ bs, FitsS q.tele bs → FitsS (D.ids (C.m q.t) ψ (ps xs)) (q.is bs) ∧
        q.x bs = appList (fs.getD i empty) bs) ∧
      fs.getD i empty ∈ˢ
        piTele q.tele (fun bs => appList ((D.holes ψ (ps xs) Y).getD (C.m q.t) empty) (q.is bs))
          q.tele_def (ConLeche.SetTheory.Tower.DefListFun.of_defList fun _ _ _ _ hL => by fo_def)

/-- **The class induction at the generated calls, at a plain block** (`hind` of
`GenFam.good_of`): every recursor's class one clause at one frame, the calls landing
(`GenCallCrest`). -/
theorem classInd_genCall {C : TgtCls V} {M : Name → List Nat → V} {K : Nat} (h : C.Ok M K)
    {D : LfpDatum V} {ψ : Name → Nat} {ps : List V → List V}
    (hone : ∀ c, c < K → C.D c = D ∧ C.ψ c = ψ ∧ C.ps c = ps)
    {ihd : List V → Nat → Nat → List V → List (GenIh V)} {xs : List V}
    (hcr : GenCallCrest C K D ψ ps ihd xs) :
    C.ClassInd K (genCall (ihd xs) C.tupOf) xs := by
  refine TgtCls.classInd_one h hone fun Y hY hle c hc hl t ht j fs hf v _ hv => ?_
  obtain ⟨q, hq, bs, hbs, rfl⟩ := hv
  obtain ⟨hqt, hlq, hmk, i, hrow, hfi⟩ := hcr Y hY hle c hc hl t ht j fs hf q hq
  obtain ⟨his, hx⟩ := hrow bs hbs
  obtain ⟨hDq, hψq, hpq⟩ := hone q.t hqt
  have hmem := appList_mem _ hfi hbs
  have hhole : (D.holes ψ (ps xs) Y).getD (C.m q.t) empty = D.holeVal ψ (ps xs) Y (C.m q.t) := by
    rw [LfpDatum.holes, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hmk,
      Option.map_some, Option.getD_some]
  rw [hhole, LfpDatum.holeVal_app his, ← hx] at hmem
  have htup : C.tupOf q.t (q.is bs) = ptAt (D.u (C.m q.t) ψ) (mkTower (q.is bs)) := by
    rw [TgtCls.tupOf, TgtCls.u, hDq, hψq]
  refine ⟨q.t, _, q.x bs, hqt, hlq, ptAt_mkTower_mem his, hmem, ?_⟩
  rw [htup]

/-! ## 3. The run's classes -/

section Run

variable {M : Name → List Nat → V} {ψ : Name → Nat} {g : ClassGen} {rd : ClassRead}
  {DB : LfpDatum V} {Dc : Nat → LfpDatum V} {mc : Nat → Nat} {cvc : Nat → ConstantVal}
  {c : Nat}

/-- A member class of the run is the block's datum at the recursor's levels and the prefix's
parameters. -/
theorem genClsS_member (hm : (g.cls.getD (genClsOf rd c) default).member.isSome = true) :
    (genCls M ψ g rd DB Dc mc cvc).D c = DB ∧ (genCls M ψ g rd DB Dc mc cvc).ψ c = ψ ∧
      (genCls M ψ g rd DB Dc mc cvc).m c
        = ((g.cls.getD (genClsOf rd c) default).member).getD 0 ∧
      (genCls M ψ g rd DB Dc mc cvc).ps c = fun xs => xs.take g.nP := by
  obtain ⟨h1, h2, h3, h4⟩ := tgtClsOf_mem (M := M) (ψ := ψ) (DB := DB) (nP := g.nP)
    (memTgt := fun c => ((g.cls.getD (genClsOf rd c) default).member).getD 0)
    (Mj := fun c => g.cls.getD (genClsOf rd c) default) (Dc := Dc) (mc := mc) (cvc := cvc)
    (G := fun _ _ => True) (c := c) hm
  exact ⟨h1, h2, h3, funext h4⟩

/-- An outside class of the run is its record at the major's levels and parameters. -/
theorem genClsS_out (hm : (g.cls.getD (genClsOf rd c) default).member = none) :
    (genCls M ψ g rd DB Dc mc cvc).D c = Dc c ∧
      (genCls M ψ g rd DB Dc mc cvc).ψ c = Level.assign (cvc c).levelParams
        ((g.cls.getD (genClsOf rd c) default).lvls.map (Level.eval ψ)) ∧
      (genCls M ψ g rd DB Dc mc cvc).m c = mc c ∧
      (genCls M ψ g rd DB Dc mc cvc).ps c = fun xs =>
        (g.cls.getD (genClsOf rd c) default).ds.map (eval M ψ (prefixVal xs) ρ₀) := by
  obtain ⟨h1, h2, h3, h4⟩ := tgtClsOf_out (M := M) (ψ := ψ) (DB := DB) (nP := g.nP)
    (memTgt := fun c => ((g.cls.getD (genClsOf rd c) default).member).getD 0)
    (Mj := fun c => g.cls.getD (genClsOf rd c) default) (Dc := Dc) (mc := mc) (cvc := cvc)
    (G := fun _ _ => True) (c := c) hm
  exact ⟨h1, h2, h3, funext h4⟩

/-- **A plain block's run classes are one clause at one frame on the family.** -/
theorem genClsS_one {K : Nat}
    (hmem : ∀ c, c < K → (g.cls.getD (genClsOf rd c) default).member.isSome = true) :
    ∀ c, c < K → (genCls M ψ g rd DB Dc mc cvc).D c = DB ∧
      (genCls M ψ g rd DB Dc mc cvc).ψ c = ψ ∧
      (genCls M ψ g rd DB Dc mc cvc).ps c = fun xs => xs.take g.nP := fun c hc => by
  obtain ⟨h1, h2, -, h4⟩ := genClsS_member (M := M) (ψ := ψ) (DB := DB) (Dc := Dc) (mc := mc)
    (cvc := cvc) (hmem c hc)
  exact ⟨h1, h2, h4⟩

/-- **The class induction at the generated family's calls, at a plain block** — `hind` of
`GenFam.good_of` at `genFamOf … (genCls …)`. -/
theorem genClsS_classInd {K : Nat} (hC : (genCls M ψ g rd DB Dc mc cvc).Ok M K)
    (hmem : ∀ c, c < K → (g.cls.getD (genClsOf rd c) default).member.isSome = true)
    {xs : List V}
    (hcr : GenCallCrest (genCls M ψ g rd DB Dc mc cvc) K DB ψ (fun xs => xs.take g.nP)
      (genIhd M ψ g rd) xs) :
    (genCls M ψ g rd DB Dc mc cvc).ClassInd K
      (genCall (genIhd M ψ g rd xs) (genCls M ψ g rd DB Dc mc cvc).tupOf) xs :=
  classInd_genCall hC (genClsS_one hmem) hcr

end Run

/-! ## 4. The declared constructor type at the run's classes -/

/-- **A member class's declared constructor, read** (`declared_reads` at the recursor's
levels): the generator's `tyD = instPisWith ds cv.type` (`ClassCtorRun.hD` at a member,
`targetCtorAt` the stored type), `ds` reading as the prefix's first `nP` values. -/
theorem genCls_declared_member {env : Env} (m : EnvModel V env) {C : TgtCls V} {c j : Nat}
    (hD : C.D c ∈ m.lfpBlocks) (hmk : C.m c < (C.D c).k) (hj : j < C.nCt c)
    {cv : ConstantVal} {iT : Name}
    (hf : env.find? ((C.D c).ctorName (C.m c) j) =
      some (.ctorInfo cv (C.D c).nP ((C.D c).nF (C.m c) j) iT))
    (hs : (cv.type.stripPis ((C.D c).nP + (C.D c).nF (C.m c) j)).isSome = true)
    {ψ : Name → Nat} (hψ : C.ψ c = ψ)
    {ds : List Expr} (hdc : ∀ a ∈ ds, a.looseBVarsBounded 0 = true) (hdl : ds.length = (C.D c).nP)
    {tyD : Expr} (hD0 : instPisWith ds cv.type = some tyD) {σ : Nat → V} {xs : List V}
    (hds : ds.map (eval m.M ψ σ ρ₀) = C.ps c xs) (hl : C.Live xs c) :
    TeleEq (evalTele m.M ψ σ ((C.D c).nF (C.m c) j) ρ₀ tyD)
        ((C.D c).fields (C.ψ c) (C.m c) j (C.ps c xs)
          ((C.D c).holes (C.ψ c) (C.ps c xs) ((C.D c).carrier (C.ψ c) (C.ps c xs)))) ∧
      ∀ fs, FitsS ((C.D c).fields (C.ψ c) (C.m c) j (C.ps c xs)
          ((C.D c).holes (C.ψ c) (C.ps c xs) ((C.D c).carrier (C.ψ c) (C.ps c xs)))) fs →
        eval m.M ψ σ (pushList fs ρ₀) (piBody ((C.D c).nF (C.m c) j) tyD) =
          appList (m.M ((C.D c).member (C.m c)) ((C.D c).lps.map (C.ψ c)))
            (C.ps c xs ++ (C.D c).resIdx (C.ψ c) (C.m c) j (C.ps c xs)
              ((C.D c).holes (C.ψ c) (C.ps c xs) ((C.D c).carrier (C.ψ c) (C.ps c xs))) fs) := by
  have hp := hl.2
  rw [hψ] at hp ⊢
  exact declared_reads m hD hmk hj hf hs (declared_lev_member m.M ψ _ cv.type) hs hdc hdl hD0
    hds hp

/-- **An outside class's declared constructor, read** (`declared_reads` at the major's levels):
the generator's `tyD = instPisWith ds (cv.type.instantiateLevelParams cv.levelParams lvls)`,
the class's levels the major's (`C.ψ c` the positional assignment of their values). -/
theorem genCls_declared_out {env : Env} (m : EnvModel V env) {C : TgtCls V} {c j : Nat}
    (hD : C.D c ∈ m.lfpBlocks) (hmk : C.m c < (C.D c).k) (hj : j < C.nCt c)
    {cv : ConstantVal} {iT : Name}
    (hf : env.find? ((C.D c).ctorName (C.m c) j) =
      some (.ctorInfo cv (C.D c).nP ((C.D c).nF (C.m c) j) iT))
    (hs : (cv.type.stripPis ((C.D c).nP + (C.D c).nF (C.m c) j)).isSome = true)
    (hdef : cv.type.allLevelParamsDefined cv.levelParams = true)
    {ψ : Name → Nat} {lvls : List Level} (hlen : lvls.length = cv.levelParams.length)
    (hψ : C.ψ c = Level.assign cv.levelParams (lvls.map (Level.eval ψ)))
    {ds : List Expr} (hdc : ∀ a ∈ ds, a.looseBVarsBounded 0 = true) (hdl : ds.length = (C.D c).nP)
    {tyD : Expr} (hD0 : instPisWith ds (cv.type.instantiateLevelParams cv.levelParams lvls) = some tyD)
    {σ : Nat → V} {xs : List V}
    (hds : ds.map (eval m.M ψ σ ρ₀) = C.ps c xs) (hl : C.Live xs c) :
    TeleEq (evalTele m.M ψ σ ((C.D c).nF (C.m c) j) ρ₀ tyD)
        ((C.D c).fields (C.ψ c) (C.m c) j (C.ps c xs)
          ((C.D c).holes (C.ψ c) (C.ps c xs) ((C.D c).carrier (C.ψ c) (C.ps c xs)))) ∧
      ∀ fs, FitsS ((C.D c).fields (C.ψ c) (C.m c) j (C.ps c xs)
          ((C.D c).holes (C.ψ c) (C.ps c xs) ((C.D c).carrier (C.ψ c) (C.ps c xs)))) fs →
        eval m.M ψ σ (pushList fs ρ₀) (piBody ((C.D c).nF (C.m c) j) tyD) =
          appList (m.M ((C.D c).member (C.m c)) ((C.D c).lps.map (C.ψ c)))
            (C.ps c xs ++ (C.D c).resIdx (C.ψ c) (C.m c) j (C.ps c xs)
              ((C.D c).holes (C.ψ c) (C.ps c xs) ((C.D c).carrier (C.ψ c) (C.ps c xs))) fs) := by
  have hp := hl.2
  rw [hψ] at hp ⊢
  exact declared_reads m hD hmk hj hf hs (declared_lev_out m.M ψ _ hlen hdef)
    (stripPis_instLevels _ _ _ hs) hdc hdl hD0 hds hp

end ConLeche.Model
