module

public import ConLeche.Model.Inductives.GenClsData
public import ConLeche.Model.Inductives.GenClassNodes
import ConLeche.Model.Env.CanonCrest
public import ConLeche.Model.Inductives.GenRecTyping
public import ConLeche.Semantics.EvalGen
import ConLeche.SetModel.DefTactic

public section

/-!
# The generated family's recursor-side reading, `Split` (task NOTERM, wave B, L5 Gen bulk)

`genFamOf_split` — `GenFam.Split` of the generated family of a run (`genFamOf` at the run's
class data `genCls`, `GenRecAssembly.lean`), the `hS` the stage's rows take
(`GenRows`, `genRecStage`).  It replaces the old class split `GenClsSplit`/`genCls_split`,
the class's core readings (`genCls_coreI`/`coreII`, `GenClsRd.hsat`), the generated calls'
typing (`GenClsCall`, `genCallTy`) and the rule frame's grading rows (`GenClsFrame`,
`GenClsRows`), whose old files are deleted.

* `fitsS_openTele_getD` — a fit of an opened telescope puts each value in its domain, read at
  the earlier values;
* `fitsS_of_mem_piTele_piV` — a spine-ok application of a member of `Π is, F is → B` to
  `is ++ [x]`, off the point, makes `is` fit and `x` lie in `F is`;
* `GenClsRead` — a class's reading facts on values (the premise per class): its parameters
  are the class's parameter expressions read at the prefix, its former the class's inductive
  at the class's levels, its record a recorded clause, its counts, and its index telescope
  read along the generator's (`ids`);
* `genMajor_graded` — the major domain of a stored recursor type is a graded type at every
  fit (the stored type's grading, `wdOpen_of_WDTy_closeTelescope`);
* `genCls_live` — a fit of the generator's index binders at a class whose major is graded
  makes the class live, the indices fit the class's index telescope, and the major domain is
  the class's former applied (`member_mem_tower`, `fitsS_of_spineOk`, `parsFit`);
* `genMot_mem` — the motive slot's value is a member of the motive type's value (`eval_motiveTy`);
* `genFam_hmot`, `genFam_hcall` — `good_of`'s motive and call rows;
* `genFamOf_split` — the reading, from the rows.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory (GraphRecKit tagged unionSet mem_unionSet tagged_mem_unionSet)
open ConLeche.SetTheory.Tower (TeleS FitsS FitsS_append)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal TargetMajor ClassGen ClassRead
  ClassGenScoped classGenRecTy ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]

/-! ## 1. Generic value facts -/

section Generic

variable {M : Name → List Nat → V} {φ : Name → Nat}

/-- **A fit of an opened telescope puts each value in its domain**, read at the earlier
values. -/
theorem fitsS_openTele_getD (ρ : ConLeche.BVarIdx → V) :
    ∀ (bs : List Expr) (σ : Nat → V) (i : Nat) {as : List V},
      FitsS (openTele M φ ρ σ i bs) as → ∀ k, k < bs.length →
        as.getD k empty ∈ˢ eval M φ (setFs σ i (as.take k)) ρ (bs.getD k default)
  | [], _, _, _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | _ :: _, _, _, [], hf, _, _ => absurd hf (by simp [openTele, FitsS])
  | b :: bs, σ, i, a :: as, hf, 0, _ => by
    obtain ⟨ha, -⟩ := FitsS_cons.mp hf
    simpa using ha
  | b :: bs, σ, i, a :: as, hf, k + 1, hk => by
    obtain ⟨-, hf'⟩ := FitsS_cons.mp hf
    have h := fitsS_openTele_getD ρ bs (setF σ i a) (i + 1) hf' k (by simpa using hk)
    simpa [setFs_cons] using h

/-- **A spine-ok application of a member of `Π is, F is → B is`**, off the point, makes the
index spine fit and the last argument lie in `F is`. -/
theorem fitsS_of_mem_piTele_piV {n : Nat} {T : TeleS V n} {F : List V → V}
    {B : List V → V → V} {f x : V} {is : List V}
    {hT : ConLeche.SetTheory.Tower.HasTele T}
    {hF : ∀ is, HasSigmaPairs (F is) (B is)}
    {hB : ConLeche.SetTheory.Tower.HasListFun n fun is => piV (F is) (B is) (hF is)}
    (hf : f ∈ˢ piTele T (fun is => piV (F is) (B is) (hF is)) hT hB) (hsp : SpineOk f (is ++ [x]))
    (hne : appList f (is ++ [x]) ≠ pt) (hl : is.length = n) : FitsS T is ∧ x ∈ˢ F is := by
  obtain ⟨hsp1, hsp2⟩ := (SpineOk_append f is [x]).mp hsp
  rw [appList_append] at hne
  have hne' : appList f is ≠ pt := fun h => hne (by rw [h]; simp [app_pt])
  have hfit := fitsS_of_spineOk hf hsp1 hne' hl
  have hmem := appList_mem T hf hfit
  exact ⟨hfit, hsp2.1.mem (mem_piSet_of_mem_piV hmem hne')⟩

end Generic

/-! ## 2. The class reading premise -/

/-- Recursor `c`'s class, as a checked major. -/
@[expose] def genCi (g : ClassGen) (rd : ClassRead) (c : Nat) : TargetMajor :=
  g.cls.getD (genClsOf rd c) default

/-- **Class `c`'s reading facts on values** (`GenClsRd` on values): at a prefix spine `xs`
its parameters are the class's parameter expressions read at the prefix's values; its former
at its levels is the class's inductive at the class's levels; its record is a recorded clause
with the class's member; the class's parameter and index counts are the record's; and the
class's index telescope fits where the generator's index binders (the former instantiated at
the parameters) do. -/
structure GenClsRead {env : Env} (m : EnvModel V env) (ψ : Name → Nat) (g : ClassGen)
    (rd : ClassRead) (C : TgtCls V) (c : Nat) : Prop where
  ps_eq : ∀ xs : List V, xs.length = g.pre.length →
    C.ps c xs = (genCi g rd c).ds.map (eval m.M ψ (setFs σ₀ 0 xs) ρ₀)
  former_eq : m.M (genCi g rd c).ind ((genCi g rd c).lvls.map (Level.eval ψ)) =
    m.M ((C.D c).member (C.m c)) ((C.D c).lps.map (C.ψ c))
  hD : C.D c ∈ m.lfpBlocks
  hmm : C.m c < (C.D c).k
  hlen : (genCi g rd c).ds.length = (C.D c).nP
  hidx : (genCi g rd c).nIdx = (C.D c).nIdx (C.m c)
  ids : ∀ xs : List V, xs.length = g.pre.length → C.Live xs c → ∀ ty : Expr,
    ConLeche.instPisWith (genCi g rd c).ds (g.formerTys.getD (genClsOf rd c) default) = some ty →
    ∀ is : List V, FitsS (C.ids xs c) is →
      FitsS (evalTele m.M ψ (setFs σ₀ 0 xs) (genCi g rd c).nIdx ρ₀ ty) is

/-! ## 3. The major domain, graded -/

/-- **The stored recursor type closes as `evalTele_classGenRecTy` reads it** (`CloseOk` of its
telescope). -/
theorem closeOk_classGenRecTy {g : ClassGen} (hg : ClassGenScoped g) {c : Nat}
    {ifs : List Expr} {maj : Expr} (hmaj : g.major c g.pre.length = some (ifs, maj))
    (hmot : g.nP + (ConLeche.ClassRead.motiveSlot ⟨g.slots, []⟩ c).getD 0 < g.pre.length) :
    CloseOk ConLeche.closeTelescope 0 (g.pre ++ ifs.map g.binder ++ [maj])
      (Expr.mkAppN (g.motVar c) (ifs ++ [.fvar (g.pre.length + ifs.length) maj])) := by
  obtain ⟨-, hpre⟩ := ConLeche.ClassGen.prefixBinders_scoped hg hg.pre
  obtain ⟨hifs, hmajS⟩ := ConLeche.ClassGen.major_scoped hg (by omega) hmaj
  have hbs : ∀ (k : Nat) (nd : Expr), (g.pre ++ ifs.map g.binder ++ [maj])[k]? = some nd →
      ConLeche.ScB (0 + k) nd := by
    intro k nd hk
    rw [Nat.zero_add]
    rcases Nat.lt_or_ge k g.pre.length with h1 | h1
    · rw [List.append_assoc, List.getElem?_append_left h1] at hk
      exact hpre k nd hk
    · rw [List.append_assoc, List.getElem?_append_right h1] at hk
      rcases Nat.lt_or_ge (k - g.pre.length) ifs.length with h2 | h2
      · rw [List.getElem?_append_left (by simpa using h2), List.getElem?_map] at hk
        obtain ⟨ty, hx, hty⟩ := hifs _ _ (List.getElem?_eq_getElem h2)
        rw [List.getElem?_eq_getElem h2, hx] at hk
        simp only [Option.map_some, Option.some.injEq] at hk
        subst hk
        exact hty.mono (by omega)
      · rw [List.getElem?_append_right (by simpa using h2)] at hk
        simp only [List.length_map, List.getElem?_singleton] at hk
        split at hk
        · obtain rfl := Option.some.inj hk
          exact hmajS.mono (by omega)
        · exact nomatch hk
  have hbody : ConLeche.ScB (0 + (g.pre ++ ifs.map g.binder ++ [maj]).length)
      (Expr.mkAppN (g.motVar c) (ifs ++ [.fvar (g.pre.length + ifs.length) maj])) := by
    refine ConLeche.ScB.mkAppN (ConLeche.ScB.fvar (by simp; omega) (ConLeche.ScB.sort _ _))
      fun a ha => ?_
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
      obtain ⟨ty, hx, hty⟩ := hifs k _ (List.getElem?_eq_getElem hk)
      rw [hx]; exact ConLeche.ScB.fvar (by simp; omega) hty
    · simp only [List.mem_singleton] at ha
      subst ha
      exact ConLeche.ScB.fvar (by simp) hmajS
  exact closeOk_closeTelescope_of_scoped hbs hbody

/-- **The major domain of a stored recursor type is a graded type at every fit** of the prefix
and the index binders: its value is the class's inductive applied to the parameters' values and
the indices, a type, the application spine-ok. -/
theorem genMajor_graded {M : Name → List Nat → V} {φ : Name → Nat} {g : ClassGen}
    (hg : ClassGenScoped g) {c : Nat} {T : Expr} (hT : classGenRecTy g c = some T)
    (hc : c < g.cls.length)
    (hmot : g.nP + (ConLeche.ClassRead.motiveSlot ⟨g.slots, []⟩ c).getD 0 < g.pre.length)
    (hwd : WellDenotedTy M φ σ₀ ρ₀ T) {xs : List V} (hxs : FitsS (openTele M φ ρ₀ σ₀ 0 g.pre) xs)
    {ty : Expr}
    (hty : ConLeche.instPisWith (g.cls.getD c default).ds (g.formerTys.getD c default) = some ty)
    {is : List V} (his : FitsS (evalTele M φ (setFs σ₀ 0 xs) (g.cls.getD c default).nIdx ρ₀ ty) is) :
    IsTy (appList (M (g.cls.getD c default).ind ((g.cls.getD c default).lvls.map (Level.eval φ)))
        ((g.cls.getD c default).ds.map (eval M φ (setFs σ₀ 0 xs) ρ₀) ++ is)) ∧
      SpineOk (M (g.cls.getD c default).ind ((g.cls.getD c default).lvls.map (Level.eval φ)))
        ((g.cls.getD c default).ds.map (eval M φ (setFs σ₀ 0 xs) ρ₀) ++ is) := by
  obtain ⟨ifs, maj, hmaj, hlen, rfl, -, -⟩ := ConLeche.classGenRecTy_spec hg hT
  have hok := closeOk_classGenRecTy hg hmaj hmot
  have hW := wdOpen_of_WDTy_closeTelescope (M := M) (φ := φ) ρ₀ _ _ σ₀ 0 hok hwd
  obtain ⟨ty', hty', -, hl', hheq, hval⟩ :=
    eval_classMajor (M := M) (φ := φ) hg hc (Nat.le_of_lt (by omega)) hmaj (setFs σ₀ 0 xs) ρ₀
  obtain rfl : ty' = ty := Option.some.inj (hty'.symm.trans hty)
  have hxl : xs.length = g.pre.length := FitsS.length_eq (T := openTele M φ ρ₀ σ₀ 0 g.pre) hxs
  have hisl : is.length = (g.cls.getD c default).nIdx := his.length_eq
  have his' : FitsS (openTele M φ ρ₀ (setFs σ₀ 0 xs) g.pre.length (ifs.map g.binder)) is :=
    (FitsS_of_heq (by simp [hl']) hheq is).mpr his
  have hfit : FitsS (openTele M φ ρ₀ σ₀ 0
      ((g.pre ++ ifs.map g.binder ++ [maj]).take (g.pre.length + ifs.length))) (xs ++ is) := by
    rw [List.take_left' (by simp)]
    exact (FitsS_openTele_append ρ₀ g.pre _ σ₀ 0 hxl).mpr ⟨hxs, by simpa using his'⟩
  have hk : g.pre.length + ifs.length < (g.pre ++ ifs.map g.binder ++ [maj]).length := by simp
  have hd := wdOpen_dom_at hW hk hfit
  have hget : (g.pre ++ ifs.map g.binder ++ [maj]).getD (g.pre.length + ifs.length) default
      = maj := by simp
  rw [hget, setFs_append, Nat.zero_add, hxl] at hd
  obtain ⟨hwdM, htyM⟩ := hd
  have hv := hval is (by omega)
  refine ⟨by rw [← hv]; exact htyM, ?_⟩
  obtain ⟨-, -, -, -, rfl⟩ := ConLeche.ClassGen.major_inv hmaj
  rw [WD_mkAppN_iff] at hwdM
  have hsp := hwdM.2.2
  rw [eval_mkAppN_appList, eval_const] at hv
  have hargs : ((g.cls.getD c default).ds ++ ifs).map
      (eval M φ (setFs (setFs σ₀ 0 xs) g.pre.length is) ρ₀) =
      (g.cls.getD c default).ds.map (eval M φ (setFs σ₀ 0 xs) ρ₀) ++ is := by
    obtain ⟨hifs, -⟩ := ConLeche.ClassGen.major_scoped hg (by omega) hmaj
    rw [List.map_append]
    congr 1
    · exact List.map_congr_left fun e he =>
        eval_congr_σ (fun l hl'' => setFs_lt is hl'') ρ₀
          (((hg.ds c e he).mono (by omega)).1.fvarsBelow)
    · rw [eval_fvars_setFsAt (setFs σ₀ 0 xs) ρ₀ (fun k x hx => by
        obtain ⟨ty'', hx', -⟩ := hifs k x hx; exact ⟨ty'', hx'⟩) (by omega)]
      exact List.take_of_length_le (by omega)
  rw [hargs, eval_const] at hsp
  exact hsp

/-! ## 4. A graded major makes its class live -/

/-- **A graded major domain at a class makes it live** (the old `GenClsRd.hsat`): the major
domain is the class's former applied to its parameters and the indices; the former inhabits its
telescope (`member_mem_tower`), so the spine fits it (`fitsS_of_spineOk`): the parameters fit
the block's (`parsFit`), the indices the class's index telescope. -/
theorem genCls_live {env : Env} {m : EnvModel V env} {ψ : Name → Nat} {g : ClassGen}
    {rd : ClassRead} {C : TgtCls V} {c : Nat} (hR : GenClsRead m ψ g rd C c)
    {xs : List V} (hxl : xs.length = g.pre.length) (hG : C.G c xs) {is : List V}
    (hisl : is.length = (genCi g rd c).nIdx)
    (hty : IsTy (appList (m.M (genCi g rd c).ind ((genCi g rd c).lvls.map (Level.eval ψ)))
      ((genCi g rd c).ds.map (eval m.M ψ (setFs σ₀ 0 xs) ρ₀) ++ is)))
    (hsp : SpineOk (m.M (genCi g rd c).ind ((genCi g rd c).lvls.map (Level.eval ψ)))
      ((genCi g rd c).ds.map (eval m.M ψ (setFs σ₀ 0 xs) ρ₀) ++ is)) :
    C.Live xs c ∧ FitsS (C.ids xs c) is ∧
      appList (m.M (genCi g rd c).ind ((genCi g rd c).lvls.map (Level.eval ψ)))
          ((genCi g rd c).ds.map (eval m.M ψ (setFs σ₀ 0 xs) ρ₀) ++ is) =
        appList (m.M ((C.D c).member (C.m c)) ((C.D c).lps.map (C.ψ c))) (C.ps c xs ++ is) := by
  have heq : appList (m.M (genCi g rd c).ind ((genCi g rd c).lvls.map (Level.eval ψ)))
          ((genCi g rd c).ds.map (eval m.M ψ (setFs σ₀ 0 xs) ρ₀) ++ is) =
        appList (m.M ((C.D c).member (C.m c)) ((C.D c).lps.map (C.ψ c))) (C.ps c xs ++ is) := by
    rw [hR.former_eq, hR.ps_eq xs hxl]
  rw [heq] at hty
  rw [hR.former_eq, ← hR.ps_eq xs hxl] at hsp
  have hf0 := m.member_mem_tower hR.hD hR.hmm (C.ψ c)
  have hf : m.M ((C.D c).member (C.m c)) ((C.D c).lps.map (C.ψ c)) ∈ˢ
      piTele (((C.D c).pars (C.m c) (C.ψ c)).append ((C.D c).ids (C.m c) (C.ψ c)))
        fun _ => (univ ((C.D c).w (C.ψ c)) : V) := by
    rw [piTele_append]; exact hf0
  have hpl : (C.ps c xs).length = (C.D c).nP := by
    rw [hR.ps_eq xs hxl, List.length_map, hR.hlen]
  have hfit := fitsS_of_spineOk hf hsp hty.ne_pt (by
    rw [List.length_append, hpl, hisl, hR.hidx, Nat.add_comm])
  obtain ⟨hp, hi⟩ := (FitsS_append _ _ hpl).mp hfit
  have hcl := (m.lfp_ok _ hR.hD).1
  exact ⟨⟨hG, (hcl.parsFit _ hR.hmm _ _).mp hp⟩, hi, heq⟩

/-! ## 5. The motive slot -/

private theorem piV_eq {V : Type w} [SetTheory V] {A A' : V} {B B' : V → V}
    {hS : HasSigmaPairs A B} {hS' : HasSigmaPairs A' B'}
    (hA : A = A') (hB : ∀ x, x ∈ˢ A' → B x = B' x) : piV A B hS = piV A' B' hS' := by
  subst hA; exact piV_congr hB

private theorem piTele_congr_eq {V : Type w} [SetTheory V] {n : Nat} {T T' : TeleS V n}
    {B B' : List V → V}
    {hT : ConLeche.SetTheory.Tower.HasTele T} {hT' : ConLeche.SetTheory.Tower.HasTele T'}
    {hB : ConLeche.SetTheory.Tower.HasListFun n B} {hB' : ConLeche.SetTheory.Tower.HasListFun n B'}
    (hTeq : T = T') (hBeq : ∀ as, FitsS T' as → B as = B' as) :
    piTele T B hT hB = piTele T' B' hT' hB' := by
  subst hTeq
  exact piTele_congr T fun as has => hBeq as has

/-- **The motive slot's value at a fitting prefix** is a member of the motive type's value:
the function space over the generator's index binders (read at the prefix's parameters) into the
function space from the major domain to the elimination universe. -/
theorem genMot_mem {M : Name → List Nat → V} {φ : Name → Nat} {g : ClassGen}
    (hg : ClassGenScoped g) {t : Nat} (ht : t < g.cls.length) {T : Expr}
    (hT : g.motiveTy t (genMotPos g t) = some T) (hpre : g.pre[genMotPos g t]? = some T)
    {xs : List V} (hxs : FitsS (openTele M φ ρ₀ σ₀ 0 g.pre) xs) {ty : Expr}
    (hty : ConLeche.instPisWith (g.cls.getD t default).ds (g.formerTys.getD t default) = some ty) :
    xs.getD (genMotPos g t) empty ∈ˢ
      piTele (evalTele M φ (setFs σ₀ 0 xs) (g.cls.getD t default).nIdx ρ₀ ty) (fun is =>
        piV (appList (M (g.cls.getD t default).ind
            ((g.cls.getD t default).lvls.map (Level.eval φ)))
          ((g.cls.getD t default).ds.map (eval M φ (setFs σ₀ 0 xs) ρ₀) ++ is))
          (fun _ => univ (Level.eval φ g.elim)))
        (DefTeleS.evalTele_apply M φ _ ty (DefFrame.const (setFs σ₀ 0 xs)) (DefFrame.const ρ₀))
        (ConLeche.SetTheory.Tower.DefListFun.of_defList fun _ _ _ _ hL => by fo_def) := by
  have hk : genMotPos g t < g.pre.length := (List.getElem?_eq_some_iff.mp hpre).1
  have hm := fitsS_openTele_getD ρ₀ g.pre σ₀ 0 hxs _ hk
  rw [show g.pre.getD (genMotPos g t) default = T by
    rw [List.getD_eq_getElem?_getD, hpre]; rfl] at hm
  have hnP : g.nP ≤ genMotPos g t := Nat.le_add_right _ _
  obtain ⟨ty', hty', hv⟩ := eval_motiveTy (M := M) (φ := φ) hg ht hnP hT
    (setFs σ₀ 0 (xs.take (genMotPos g t))) ρ₀
  obtain rfl : ty = ty' := Option.some.inj (hty.symm.trans hty')
  rw [hv] at hm
  have hag : ∀ l, l < g.nP → setFs σ₀ 0 (xs.take (genMotPos g t)) l = setFs σ₀ 0 xs l := by
    intro l hl
    have hxl : xs.length = g.pre.length := FitsS.length_eq (T := openTele M φ ρ₀ σ₀ 0 g.pre) hxs
    have h1 := setFs_at (xs.take (genMotPos g t)) (σ := σ₀) (i := 0) (k := l)
      (by rw [List.length_take]; omega)
    have h2 := setFs_at xs (σ := σ₀) (i := 0) (k := l) (by omega)
    rw [Nat.zero_add] at h1 h2
    rw [h1, h2, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (by omega)]
  have htyS : ConLeche.ScB g.nP ty := ConLeche.ScB.of_instPisWith hty
    ((hg.former t ht).mono (Nat.zero_le _)) (fun e he => hg.ds t e he)
  have hT' := evalTele_congr_σ (M := M) (φ := φ) hag (g.cls.getD t default).nIdx ρ₀
    htyS.1.fvarsBelow
  have hds : (g.cls.getD t default).ds.map (eval M φ (setFs σ₀ 0 (xs.take (genMotPos g t))) ρ₀)
      = (g.cls.getD t default).ds.map (eval M φ (setFs σ₀ 0 xs) ρ₀) :=
    List.map_congr_left fun e he => eval_congr_σ hag ρ₀ (hg.ds t e he).1.fvarsBelow
  refine (congrArg (xs.getD (genMotPos g t) empty ∈ˢ ·)
    (piTele_congr_eq (V := V) hT' fun is _ => piV_eq (V := V) (by rw [hds]) fun _ _ => rfl)).mp hm

/-! ## 6. The rows of `Good` and the reading -/

/-- **The family's rows a run gives** at the level assignment `ψ` (the premises of
`genFamOf_split`), for the family `G` of the run's generator `g` and class data `C` at the
constructors' model `m`:

* `hg` … `wd` — the generator and its stored types (model-free, and the stored types'
  grading, `GenRecTyping`);
* `read` — every recursor's class reads as `GenClsRead` says;
* `callTy` — every `ih` of a decoding is a spine-ok application of its callee class's motive
  variable, off the point (the minor premise's `ih` binder graded: its domain reading,
  `GenClsMinor`);
* `minor`, `lic`, `ind` — `good_of`'s minor, large-elimination and induction rows at every
  fitting prefix. -/
structure GenSplitHyps {env : Env} (m : EnvModel V env) (g : ClassGen) (rd : ClassRead)
    (K : Nat) (tys : Nat → Expr) (ψ : Name → Nat) (C : TgtCls V)
    (G : GenFam V m.M K (genNT g rd)) : Prop where
  hg : ClassGenScoped g
  guard : ∀ c xs, C.G c xs
  cls_lt : ∀ c, c < K → genClsOf rd c < g.cls.length
  htys : ∀ c, c < K → classGenRecTy g (genClsOf rd c) = some (tys c)
  motPos : ∀ c, c < K → genMotPos g (genClsOf rd c) < g.pre.length
  motTy : ∀ c, c < K → ∃ T, g.motiveTy (genClsOf rd c) (genMotPos g (genClsOf rd c)) = some T ∧
    g.pre[genMotPos g (genClsOf rd c)]? = some T
  wd : ∀ c, c < K → WellDenotedTy m.M ψ σ₀ ρ₀ (tys c)
  read : ∀ c, c < K → GenClsRead m ψ g rd C c
  callTy : ∀ xs : List V, FitsS (openTele m.M ψ ρ₀ σ₀ 0 g.pre) xs →
    ∀ c, c < K → ∀ j, j < C.nCt c → ∀ (i : V) (fs : List V), i ∈ˢ C.Is xs c →
    C.fit xs c i j fs → ∀ q ∈ G.ihd xs c j fs, q.t < K ∧ ∀ bs, FitsS q.tele bs →
      (q.is bs).length = (genCi g rd q.t).nIdx ∧
      SpineOk (xs.getD (genMotPos g (genClsOf rd q.t)) empty) (q.is bs ++ [q.x bs]) ∧
      appList (xs.getD (genMotPos g (genClsOf rd q.t)) empty) (q.is bs ++ [q.x bs]) ≠ pt
  minor : ∀ xs : List V, FitsS (openTele m.M ψ ρ₀ σ₀ 0 g.pre) xs →
    ∀ c, c < K → ∀ j, j < C.nCt c → ∀ (i : V) (fs : List V),
      i ∈ˢ C.Is xs c → C.fit xs c i j fs →
      ∀ hs : List V, hs.length = (G.ihd xs c j fs).length →
      (∀ (l : Nat) (q : GenIh V) (h : V), (G.ihd xs c j fs)[l]? = some q → hs[l]? = some h →
        h ∈ˢ piTele q.tele (fun bs => G.F xs q.t (C.tupOf q.t (q.is bs)) (q.x bs))
          q.tele_def (ConLeche.SetTheory.Tower.DefListFun.of_defList fun _ _ _ _ hL => by fo_def)) →
      appList (G.mn xs c j) (fs ++ hs) ∈ˢ G.F xs c i (C.injX c j fs)
  lic : ∀ xs : List V, FitsS (openTele m.M ψ ρ₀ σ₀ 0 g.pre) xs →
    G.ℓ ≠ 0 → ∀ c, c < K → (C.D c).w (C.ψ c) = 0 → ∀ i, i ∈ˢ C.Is xs c →
      ∀ j fs j' fs', C.fit xs c i j fs → C.fit xs c i j' fs' → j = j' ∧ fs = fs'
  ind : ∀ xs : List V, FitsS (openTele m.M ψ ρ₀ σ₀ 0 g.pre) xs → C.ClassInd K (G.call xs) xs

section Rows

variable {env : Env} {m : EnvModel V env} {g : ClassGen} {rd : ClassRead} {K : Nat}
  {tys : Nat → Expr} {ψ : Name → Nat} {C : TgtCls V} {hC : C.Ok m.M K}
  {hCdef : C.Def g.pre.length K}

/-- The generator's index binders of recursor `c`'s class: its former instantiated at its
parameters. -/
theorem genTyD (hg : ClassGenScoped g) {c : Nat} {T : Expr}
    (hT : classGenRecTy g (genClsOf rd c) = some T) :
    ∃ ty, ConLeche.instPisWith (genCi g rd c).ds (g.formerTys.getD (genClsOf rd c) default)
      = some ty := by
  obtain ⟨ifs, maj, hmaj, -⟩ := ConLeche.classGenRecTy_spec hg hT
  obtain ⟨ty, -, hty, -⟩ := ConLeche.ClassGen.major_inv hmaj
  exact ⟨ty, hty⟩

/-- **`good_of`'s motive row** at a fitting prefix: the motive slot applied to a class's
indices and a major of its carrier lands in the elimination universe. -/
theorem genFam_hmot (H : GenSplitHyps m g rd K tys ψ C (genFamOf m.M g rd K tys ψ C hC hCdef))
    {xs : List V} (hxs : FitsS (openTele m.M ψ ρ₀ σ₀ 0 g.pre) xs) :
    ∀ c, c < K → C.Live xs c → ∀ is, FitsS (C.ids xs c) is →
      ∀ x, x ∈ˢ app (C.Cr xs c) (C.tupOf c is) →
        (genFamOf m.M g rd K tys ψ C hC hCdef).mot xs c is x ∈ˢ
          (univ (genFamOf m.M g rd K tys ψ C hC hCdef).ℓ : V) := by
  intro c hc hl is his x hx
  have hxl : xs.length = g.pre.length := FitsS.length_eq (T := openTele m.M ψ ρ₀ σ₀ 0 g.pre) hxs
  obtain ⟨ty, hty⟩ := genTyD (rd := rd) H.hg (H.htys c hc)
  obtain ⟨T, hT, hpre⟩ := H.motTy c hc
  have hR := H.read c hc
  have his' := hR.ids xs hxl hl ty hty is his
  have hm := genMot_mem H.hg (H.cls_lt c hc) hT hpre hxs hty
  have h1 := appList_mem _ hm his'
  rw [← TgtCls.former_eq hC hc hl his, hR.ps_eq xs hxl, ← hR.former_eq] at hx
  show appList (xs.getD (genMotPos g (genClsOf rd c)) empty) (is ++ [x]) ∈ˢ _
  rw [appList_append]
  exact app_mem_piV h1 hx

/-- **`good_of`'s call row** at a fitting prefix: every `ih` call is a major of its callee's
class (the call's motive application spine-ok: its indices fit the motive's index binders and
the applied field lies in the major domain, which is graded, so the class is live there). -/
theorem genFam_hcall (H : GenSplitHyps m g rd K tys ψ C (genFamOf m.M g rd K tys ψ C hC hCdef))
    {xs : List V} (hxs : FitsS (openTele m.M ψ ρ₀ σ₀ 0 g.pre) xs) :
    ∀ c, c < K → ∀ j, j < C.nCt c → ∀ (i : V) (fs : List V),
      i ∈ˢ C.Is xs c → C.fit xs c i j fs →
      ∀ q ∈ (genFamOf m.M g rd K tys ψ C hC hCdef).ihd xs c j fs, q.t < K ∧
        ∀ bs, FitsS q.tele bs → tagged q.t (C.tupOf q.t (q.is bs)) (q.x bs) ∈ˢ
          unionSet K (C.Is xs) (C.Cr xs) := by
  intro c hc j hj i fs hi hf q hq
  obtain ⟨ht, hcall⟩ := H.callTy xs hxs c hc j hj i fs hi hf q hq
  refine ⟨ht, fun bs hbs => ?_⟩
  obtain ⟨hisl, hsp, hne⟩ := hcall bs hbs
  have hxl : xs.length = g.pre.length := FitsS.length_eq (T := openTele m.M ψ ρ₀ σ₀ 0 g.pre) hxs
  obtain ⟨ty, hty⟩ := genTyD (rd := rd) H.hg (H.htys q.t ht)
  obtain ⟨T, hT, hpre⟩ := H.motTy q.t ht
  have hm := genMot_mem H.hg (H.cls_lt q.t ht) hT hpre hxs hty
  obtain ⟨hfit, hmaj⟩ := fitsS_of_mem_piTele_piV hm hsp hne hisl
  obtain ⟨hty', hsp'⟩ := genMajor_graded H.hg (H.htys q.t ht) (H.cls_lt q.t ht)
    (H.motPos q.t ht) (H.wd q.t ht) hxs hty hfit
  obtain ⟨hl, hids, heq⟩ := genCls_live (H.read q.t ht) hxl (H.guard q.t xs) hfit.length_eq
    hty' hsp'
  simp only [genCi] at heq
  rw [heq] at hmaj
  obtain ⟨hI, hX⟩ := TgtCls.split_of_former hC ht hl hids hmaj
  exact tagged_mem_unionSet ht hI hX

/-- **`Good` at every fitting prefix**, from the rows. -/
theorem genFam_good (H : GenSplitHyps m g rd K tys ψ C (genFamOf m.M g rd K tys ψ C hC hCdef))
    {xs : List V} (hxs : FitsS (openTele m.M ψ ρ₀ σ₀ 0 g.pre) xs) :
    (genFamOf m.M g rd K tys ψ C hC hCdef).Good xs :=
  GenFam.good_of (genFam_hmot H hxs) (genFam_hcall H hxs) (H.minor xs hxs) (H.lic xs hxs)
    (H.ind xs hxs)

/-- **THE RECURSOR SIDE'S READING of the generated family** (`GenFam.Split`, the old
`GenClsSplit`): at a fitting recursor spine, the stored type's telescope splits into the
prefix, the class's index binders and the major domain; the prefix is `Good`, the graded major
domain makes the class live with the indices fitting its index telescope, and the major lies in
the class's former at its parameters and the indices. -/
theorem genFamOf_split (H : GenSplitHyps m g rd K tys ψ C (genFamOf m.M g rd K tys ψ C hC hCdef)) :
    (genFamOf m.M g rd K tys ψ C hC hCdef).Split := by
  intro c hc ps x hfit
  change FitsS (evalTele m.M ψ σ₀ (g.pre.length + (g.cls.getD (genClsOf rd c) default).nIdx + 1)
    ρ₀ (tys c)) (ps ++ [x]) at hfit
  obtain ⟨ifs, maj, hmaj, hlen, -, hheq, -⟩ :=
    evalTele_classGenRecTy (M := m.M) (φ := ψ) H.hg (H.htys c hc) (H.motPos c hc) σ₀ ρ₀
  have hf := (FitsS_of_heq (by simp [hlen]; omega) hheq _).mp hfit
  have hpl : ps.length = g.pre.length + ifs.length := by
    have := hfit.length_eq
    simp only [List.length_append, List.length_singleton] at this
    omega
  obtain ⟨h1, h2⟩ := (FitsS_openTele_append ρ₀ (g.pre ++ ifs.map g.binder) [maj] σ₀ 0
    (by simp; omega)).mp hf
  have hps : ps = ps.take g.pre.length ++ ps.drop g.pre.length := (List.take_append_drop _ _).symm
  have hxl : (ps.take g.pre.length).length = g.pre.length := by
    rw [List.length_take]; omega
  rw [hps] at h1
  obtain ⟨hxs, his⟩ := (FitsS_openTele_append ρ₀ g.pre _ σ₀ 0 hxl).mp h1
  rw [Nat.zero_add] at his
  obtain ⟨ty, hty, -, hl', hheq2, hval⟩ := eval_classMajor (M := m.M) (φ := ψ) H.hg
    (H.cls_lt c hc) (Nat.le_of_lt (by have := H.motPos c hc; simp [genMotPos] at this; omega))
    hmaj (setFs σ₀ 0 (ps.take g.pre.length)) ρ₀
  have hisE := (FitsS_of_heq (by simp [hl']) hheq2 _).mp his
  have hisl : (ps.drop g.pre.length).length = (g.cls.getD (genClsOf rd c) default).nIdx := by
    rw [List.length_drop]; omega
  have hx : x ∈ˢ eval m.M ψ (setFs σ₀ 0 ps) ρ₀ maj := (FitsS_cons.mp h2).1
  rw [hps, setFs_append, Nat.zero_add, hxl, hval _ hisl] at hx
  obtain ⟨hty', hsp'⟩ := genMajor_graded H.hg (H.htys c hc) (H.cls_lt c hc) (H.motPos c hc)
    (H.wd c hc) hxs hty hisE
  obtain ⟨hl, hids, heq⟩ := genCls_live (H.read c hc) hxl (H.guard c _) hisl hty' hsp'
  simp only [genCi] at heq
  rw [heq] at hx
  exact ⟨genFam_good H hxs, hl, hids, hx⟩

end Rows

/-! ## 7. An outside class's reading -/

/-- The prefix valuation is the prefix set over the empty valuation. -/
theorem prefixVal_eq_setFs (xs : List V) : prefixVal xs = setFs σ₀ 0 xs := by
  funext l
  rcases Nat.lt_or_ge l xs.length with h | h
  · have := setFs_at xs (σ := σ₀) (i := 0) (k := l) h
    rw [Nat.zero_add] at this
    rw [this]; rfl
  · rw [setFs_ge xs (by omega)]
    show xs.getD l empty = empty
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

/-- **An outside class's reading** (`GenClsRead` at an outside class), from its record
(`TgtOutCls`): the parameters are the class's parameter expressions read at the prefix, the
former is the record's member at the class's levels; the counts and the index telescope's
reading are given. -/
theorem genClsReadS_out {env : Env} {m : EnvModel V env} {ψ : Name → Nat} {g : ClassGen}
    {rd : ClassRead} {DB : LfpDatum V} {Dc : Nat → LfpDatum V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal} {c : Nat}
    (hm : (genCi g rd c).member = none)
    (hrec : TgtOutCls m (genCi g rd c) (Dc c) (mc c) (cvc c))
    (hul : (genCi g rd c).lvls.length = (cvc c).levelParams.length)
    (hlen : (genCi g rd c).ds.length = (Dc c).nP)
    (hidx : (genCi g rd c).nIdx = (Dc c).nIdx (mc c))
    (hids : ∀ xs : List V, xs.length = g.pre.length →
      (genCls m.M ψ g rd DB Dc mc cvc).Live xs c → ∀ ty : Expr,
      ConLeche.instPisWith (genCi g rd c).ds (g.formerTys.getD (genClsOf rd c) default) = some ty →
      ∀ is : List V, FitsS ((genCls m.M ψ g rd DB Dc mc cvc).ids xs c) is →
        FitsS (evalTele m.M ψ (setFs σ₀ 0 xs) (genCi g rd c).nIdx ρ₀ ty) is) :
    GenClsRead m ψ g rd (genCls m.M ψ g rd DB Dc mc cvc) c := by
  obtain ⟨h1, h2, h3, h4⟩ := genClsS_out (M := m.M) (ψ := ψ) (DB := DB) (Dc := Dc) (mc := mc)
    (cvc := cvc) (g := g) (rd := rd) (c := c) hm
  have hlps : (cvc c).levelParams = (Dc c).lps := by
    obtain ⟨cv, caps, hf, hl, -⟩ := (m.lfp_ok _ hrec.hD).2.2.1 (mc c) hrec.hmm
    obtain ⟨caps', hfI⟩ := hrec.hfind
    rw [hrec.hmem, hfI] at hf
    injection hf with h; injection h with h1 _
    rw [h1, hl]
  refine ⟨fun xs _ => ?_, ?_, ?_, ?_, ?_, ?_, hids⟩
  · rw [h4]; simp only [prefixVal_eq_setFs, genCi]
  · rw [h1, h2, h3]; exact (TgtOutCls.former_eq hrec hlps ψ hul m.M).symm
  · rw [h1]; exact hrec.hD
  · rw [h1, h3]; exact hrec.hmm
  · rw [h1]; exact hlen
  · rw [h1, h3]; exact hidx

end ConLeche.Model
