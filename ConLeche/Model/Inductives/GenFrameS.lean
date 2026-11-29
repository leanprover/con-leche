module

public import ConLeche.Model.Inductives.GenClsRhs
public import ConLeche.Model.ClaimsS
import ConLeche.Verify.Inductives.ClassGenReadFacts
import ConLeche.Verify.Deep
import ConLeche.Verify.Leaves
import ConLeche.Verify.InferLeaves
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.BinderLoop
import ConLeche.Verify.ExceptBind
import ConLeche.Verify.Denote.IndFrame
import ConLeche.Model.Inductives.NestPosOut
public import ConLeche.Model.Inductives.GenSplitS
import ConLeche.Verify.Inductives.NestCallSyn

public section

/-!
# The rule frame's terms, graded by the stored type's inference (task NOTERM, wave B, L5 Gen
bulk F11)

The value-level home of the old `GenClsFrame.lean`: an `ih` binder type of the generated rule
frame is a graded type at every fit of the frame (`genIhTy_graded`, `GenClsRhs`'s `hihTy`).
The minor premise's own grading does not reach it (a `WDOpen` reaches a domain only past
members of the earlier ones, which may be empty); the stored recursor type's INFERENCE does:

* `infer_openPis_dom` — a successful inference of a telescope infers each opened domain at its
  depth, and reduces its type to a sort;
* `sortRowAt` — an inferred domain at depth `d`, framed and with its leaves placed, is graded
  and lies in its sort (the claims);
* `eval_erasedEq` / `WD_erasedEq` — `eval` and the invariant read no annotation, so they agree
  on erasure-equal terms (the reopened stored type is the generator's pieces up to erasure,
  `open_of_erasedEq_closeTelescope`);
* `genIhTy_graded` — the stored type opened at its minor slot (inferred there, then by depth
  invariance `inferTypeCore_depth_inv` at the rule prefix), the minor domain opened at the
  rule prefix to its `ih` binder: inferred, its leaves the prefix's and the fields' openers,
  placed by the frame's fit (`FitsS_openTele_mem`) and graded by the stored type's grading
  (`wdOpen_dom_at`) and the minor domain's (its fields come first).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory ConLeche.Verify
open ConLeche.SetTheory.Tower (TeleS FitsS)
open ConLeche (Env Expr Name Level ClassGen ClassGenScoped ClassRead ClassCtor
  classGenRule classGenRecTy closeTelescope ScB openPisAtFvars inferTypeCore whnf ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]

/-! ## 1. Erasure invariance -/

section Erase

variable {M : Name → List Nat → V} {φ : Name → Nat}

/-- **`eval` reads no annotation.** -/
theorem eval_erasedEq (σ : Nat → V) :
    ∀ {a b : Expr}, Expr.ErasedEq a b → ∀ ρ : BVarIdx → V, eval M φ σ ρ a = eval M φ σ ρ b := by
  intro a
  induction a with
  | bvar i => intro b h ρ; cases b <;> simp_all [Expr.ErasedEq]
  | fvar i ty => intro b h ρ; cases b <;> simp_all [Expr.ErasedEq]
  | sort u => intro b h ρ; cases b <;> simp_all [Expr.ErasedEq]
  | const n us => intro b h ρ; cases b <;> simp_all [Expr.ErasedEq]
  | lit l => intro b h ρ; cases b <;> simp_all [Expr.ErasedEq]
  | app f a ihf iha =>
    intro b h ρ; cases b <;> simp only [Expr.ErasedEq] at h
    simp only [eval_app, ihf h.1 ρ, iha h.2 ρ]
  | lam ty bd iht ihb =>
    intro b h ρ; cases b <;> simp only [Expr.ErasedEq] at h
    simp only [eval_lam, iht h.1 ρ]
    congr 1; funext x; exact ihb h.2 _
  | forallE ty bd iht ihb =>
    intro b h ρ; cases b <;> simp only [Expr.ErasedEq] at h
    simp only [eval_forallE, iht h.1 ρ]
    congr 1; funext x; exact ihb h.2 _
  | letE ty v bd iht ihv ihb =>
    intro b h ρ; cases b <;> simp only [Expr.ErasedEq] at h
    simp only [eval_letE, ihv h.2.1 ρ]
    exact ihb h.2.2 _
  | proj s i e ihe =>
    intro b h ρ; cases b <;> simp only [Expr.ErasedEq] at h
    obtain ⟨rfl, rfl, h⟩ := h
    simp only [eval_proj, ihe h ρ]

/-- **The invariant reads no annotation.** -/
theorem WD_erasedEq (σ : Nat → V) :
    ∀ {a b : Expr}, Expr.ErasedEq a b → ∀ ρ : BVarIdx → V,
      (WellDenoted M φ σ ρ a ↔ WellDenoted M φ σ ρ b) := by
  intro a
  induction a with
  | bvar i => intro b h ρ; cases b <;> simp_all [Expr.ErasedEq]
  | fvar i ty => intro b h ρ; cases b <;> simp_all [Expr.ErasedEq]
  | sort u => intro b h ρ; cases b <;> simp_all [Expr.ErasedEq]
  | const n us => intro b h ρ; cases b <;> simp_all [Expr.ErasedEq]
  | lit l => intro b h ρ; cases b <;> simp_all [Expr.ErasedEq]
  | app f a ihf iha =>
    intro b h ρ; cases b <;> simp only [Expr.ErasedEq] at h
    rw [WD_app, WD_app, ihf h.1 ρ, iha h.2 ρ, eval_erasedEq σ h.1 ρ, eval_erasedEq σ h.2 ρ]
  | lam ty bd iht ihb =>
    intro b h ρ; cases b <;> simp only [Expr.ErasedEq] at h
    rw [WD_lam, WD_lam, iht h.1 ρ, eval_erasedEq σ h.1 ρ]
    exact and_congr Iff.rfl (and_congr Iff.rfl
      (forall_congr' fun x => imp_congr Iff.rfl (ihb h.2 _)))
  | forallE ty bd iht ihb =>
    intro b h ρ; cases b <;> simp only [Expr.ErasedEq] at h
    rw [WD_forallE, WD_forallE, iht h.1 ρ, eval_erasedEq σ h.1 ρ]
    refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr
      (forall_congr' fun x => imp_congr Iff.rfl (ihb h.2 _))
      (forall_congr' fun x => imp_congr Iff.rfl ?_)))
    rw [eval_erasedEq σ h.2 _]
  | letE ty v bd iht ihv ihb =>
    intro b h ρ; cases b <;> simp only [Expr.ErasedEq] at h
    rw [WD_letE, WD_letE, ihv h.2.1 ρ, eval_erasedEq σ h.2.1 ρ]
    exact and_congr Iff.rfl (ihb h.2.2 _)
  | proj s i e ihe =>
    intro b h ρ; cases b <;> simp only [Expr.ErasedEq] at h
    obtain ⟨rfl, rfl, h⟩ := h
    rw [WD_proj, WD_proj, ihe h ρ, eval_erasedEq σ h ρ]

theorem WDTy_erasedEq (σ : Nat → V) {a b : Expr} (h : Expr.ErasedEq a b) (ρ : BVarIdx → V) :
    WellDenotedTy M φ σ ρ a ↔ WellDenotedTy M φ σ ρ b := by
  unfold WellDenotedTy
  rw [WD_erasedEq σ h ρ, eval_erasedEq σ h ρ]

end Erase

/-- Erasure keeps the free-variable bound. -/
theorem fvarsBelow_of_erasedEq {d : Nat} :
    ∀ {a b : Expr}, Expr.ErasedEq a b → Expr.fvarsBelow d b → Expr.fvarsBelow d a := by
  intro a
  induction a with
  | bvar | sort | const | lit => intro b _ _; simp [Expr.fvarsBelow]
  | fvar i ty => intro b h hb; cases b <;> simp_all [Expr.ErasedEq, Expr.fvarsBelow]
  | app f a ihf iha =>
    intro b h hb; cases b <;> simp only [Expr.ErasedEq] at h
    exact ⟨ihf h.1 hb.1, iha h.2 hb.2⟩
  | lam ty bd iht ihb =>
    intro b h hb; cases b <;> simp only [Expr.ErasedEq] at h
    exact ⟨iht h.1 hb.1, ihb h.2 hb.2⟩
  | forallE ty bd iht ihb =>
    intro b h hb; cases b <;> simp only [Expr.ErasedEq] at h
    exact ⟨iht h.1 hb.1, ihb h.2 hb.2⟩
  | letE ty v bd iht ihv ihb =>
    intro b h hb; cases b <;> simp only [Expr.ErasedEq] at h
    exact ⟨iht h.1 hb.1, ihv h.2.1 hb.2.1, ihb h.2.2 hb.2.2⟩
  | proj s i e ihe =>
    intro b h hb; cases b <;> simp only [Expr.ErasedEq] at h
    exact ihe h.2.2 hb

/-- Every leaf of a scoped term whose top-level variables lie below `d` lies below `d`
(annotations are scoped at their own variable). -/
theorem fvarLeaves_lt_of_fvarsBelow {d : Nat} :
    ∀ {e : Expr} {D : Nat}, Expr.fvarsBelow d e → Expr.WScoped D e →
      ∀ l ∈ e.fvarLeaves, l.1 < d := by
  intro e
  induction e with
  | bvar | sort | const | lit => intro D _ _ l hl; simp [Expr.fvarLeaves] at hl
  | fvar i ty ih =>
    intro D hb hw l hl
    simp only [Expr.fvarLeaves, List.mem_cons] at hl
    simp only [Expr.fvarsBelow] at hb
    rw [Expr.WScoped] at hw
    rcases hl with rfl | hl
    · exact hb
    · exact Nat.lt_trans (Expr.fvarLeaves_lt_of_wscoped hw.2 l hl) hb
  | app f a ihf iha =>
    intro D hb hw l hl
    rw [Expr.WScoped] at hw
    simp only [Expr.fvarLeaves, List.mem_append] at hl
    rcases hl with hl | hl
    · exact ihf hb.1 hw.1 l hl
    · exact iha hb.2 hw.2 l hl
  | lam ty bd iht ihb =>
    intro D hb hw l hl
    rw [Expr.WScoped] at hw
    simp only [Expr.fvarLeaves, List.mem_append] at hl
    rcases hl with hl | hl
    · exact iht hb.1 hw.1 l hl
    · exact ihb hb.2 hw.2 l hl
  | forallE ty bd iht ihb =>
    intro D hb hw l hl
    rw [Expr.WScoped] at hw
    simp only [Expr.fvarLeaves, List.mem_append] at hl
    rcases hl with hl | hl
    · exact iht hb.1 hw.1 l hl
    · exact ihb hb.2 hw.2 l hl
  | letE ty v bd iht ihv ihb =>
    intro D hb hw l hl
    rw [Expr.WScoped] at hw
    simp only [Expr.fvarLeaves, List.mem_append] at hl
    rcases hl with (hl | hl) | hl
    · exact iht hb.1 hw.1 l hl
    · exact ihv hb.2.1 hw.2.1 l hl
    · exact ihb hb.2.2 hw.2.2 l hl
  | proj s i e ihe =>
    intro D hb hw l hl
    rw [Expr.WScoped] at hw
    simp only [Expr.fvarLeaves] at hl
    exact ihe hb hw l hl

/-! ## 2. Inference along an opened telescope -/

/-- **A successful inference of a telescope infers every opened domain** at its depth, its type
reducing to a sort. -/
theorem infer_openPis_dom {env : Env} :
    ∀ (n : Nat) {d : Nat} {e s : Expr} {fvs : List Expr} {o : Expr},
      openPisAtFvars n e d = some (fvs, o) →
      inferTypeCore .verified false env d e = .ok s →
      ∀ k, k < n → ∃ t u, inferTypeCore .verified false env (d + k)
          (fvs.getD k default).fvarTypeD = .ok t ∧
        whnf .verified false env (d + k) t = .ok (.sort u)
  | 0, _, _, _, _, _, _, _, k, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, d, e, s, fvs, o, hop, hinf, k, hk => by
    match e, hop with
    | .forallE ty bd, hop =>
      simp only [openPisAtFvars] at hop
      split at hop
      · next fvs' o' hop' =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hop
        obtain ⟨rfl, -⟩ := hop
        cases k with
        | zero =>
          have h := hinf
          rw [ConLeche.inferTypeCore_forallE_eq] at h
          obtain ⟨tty, htty, h⟩ := exceptBind_ok h
          obtain ⟨w0, hw0, h⟩ := exceptBind_ok h
          cases w0 with
          | sort u => exact ⟨tty, u, by simpa [Expr.fvarTypeD] using htty, by simpa using hw0⟩
          | _ => simp [throw, throwThe, MonadExceptOf.throw] at h
        | succ k =>
          obtain ⟨-, -, bt₁, hbt₁, -, -⟩ := inferTypeCore_forallE_peel hinf
          obtain ⟨t, u, ht, hu⟩ := infer_openPis_dom n hop' hbt₁ k (by omega)
          refine ⟨t, u, ?_, ?_⟩
          · rw [show d + (k + 1) = d + 1 + k by omega]; simpa using ht
          · rw [show d + (k + 1) = d + 1 + k by omega]; exact hu
      · exact nomatch hop
    | .bvar _, hop | .fvar _ _, hop | .sort _, hop | .const _ _, hop | .app _ _, hop
    | .lam _ _, hop | .letE _ _ _, hop | .lit _, hop | .proj _ _ _, hop =>
      simp [openPisAtFvars] at hop

/-! ## 3. The sort row at a depth -/

/-- **An inferred type at depth `d`**, framed, its leaves placed, its inferred type reducing to
a sort: graded, a member of that sort's universe. -/
theorem sortRowAt {env : Env} (hwf : ConLeche.EnvWF env) {M : Name → List Nat → V}
    {φ : Name → Nat} (hW : WhnfClaim env M φ) (hI : InferClaim env M φ)
    {d : Nat} {e t : Expr} {u : Level}
    (hinf : inferTypeCore .verified false env d e = .ok t)
    (hw : whnf .verified false env d t = .ok (.sort u)) (hf : Frame d e)
    {σ : Nat → V} (hσ : FvarsOk M φ σ e) :
    WellDenotedTy M φ σ ρ₀ e := by
  obtain ⟨hwd, hgt, hm⟩ := hI hinf hf σ hσ
  have hsub : ∀ l ∈ t.fvarLeaves, l ∈ e.fvarLeaves :=
    ConLeche.inferTypeCore_fvarLeaves hwf hinf hf.1
  have hft : Frame d t :=
    ⟨ConLeche.inferTypeCore_WScoped hwf hinf hf.1,
      ConLeche.inferTypeCore_looseBVars hwf hinf hf.1 hf.2.1 hf.2.2,
      fun l hl => hf.2.2 l (hsub l hl)⟩
  have heq := (hW hw hft σ (fun l hl => hσ l (hsub l hl)) hgt.1 hgt.2.ne_pt).2
  rw [heq, eval_sort] at hm
  exact ⟨hwd, IsTy_of_mem_univ hm⟩

/-! ## 4. Helpers -/

omit [SetTheory V] in
/-- Below the length of a prefix, setting the prefix or the whole list agrees (any base). -/
theorem setFs_take_agree_at {σ : Nat → V} {i : Nat} {xs : List V} {k l : Nat} (hl : l < i + k) :
    setFs σ i (xs.take k) l = setFs σ i xs l := by
  have h : setFs σ i xs l = setFs σ i (xs.take k ++ xs.drop k) l := by
    rw [List.take_append_drop]
  rw [h, setFs_append]
  by_cases hk : k ≤ xs.length
  · rw [setFs_lt (xs.drop k) (by simp; omega)]
  · rw [List.drop_eq_nil_of_le (by omega), setFs_nil]

omit [SetTheory V] in
theorem getD_append_left' {α : Type} {as bs : List α} {i : Nat} (d : α) (h : i < as.length) :
    (as ++ bs).getD i d = as.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

omit [SetTheory V] in
theorem getD_of_lt {α : Type} {as : List α} {i : Nat} (d : α) (h : i < as.length) :
    as.getD i d = as[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

/-- **A leaf of an opened domain** is a leaf of the subject or an opener with its domain. -/
theorem openPis_dom_leaf {n d : Nat} {e o : Expr} {fvs : List Expr}
    (hop : openPisAtFvars n e d = some (fvs, o)) {k : Nat} (hk : k < fvs.length)
    {lf : Nat × Expr} (hl : lf ∈ (fvs.getD k default).fvarTypeD.fvarLeaves) :
    lf ∈ e.fvarLeaves ∨ ∃ i, i < fvs.length ∧ lf = (d + i, (fvs.getD i default).fvarTypeD) := by
  have hget : fvs.getD k default = fvs[k] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
  obtain ⟨ty, hty⟩ := ConLeche.openPisAtFvars_index n e d hop k fvs[k]
    (List.getElem?_eq_getElem hk)
  rw [hget, hty] at hl
  simp only [Expr.fvarTypeD] at hl
  have hx : lf ∈ (Expr.fvar (d + k) ty).fvarLeaves := by
    simp only [Expr.fvarLeaves, List.mem_cons]; exact Or.inr hl
  rcases ConLeche.Verify.openPisAtFvars_leaves n hop lf
      (Or.inr ⟨_, hty ▸ List.getElem_mem hk, hx⟩) with h | h
  · exact Or.inl h
  · right
    obtain ⟨i, hi, hfi⟩ := List.getElem_of_mem h
    obtain ⟨ty', hty'⟩ := ConLeche.openPisAtFvars_index n e d hop i fvs[i]
      (List.getElem?_eq_getElem hi)
    rw [hty'] at hfi
    simp only [Expr.fvar.injEq] at hfi
    refine ⟨i, hi, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, hty']
    obtain ⟨h1, h2⟩ := hfi
    exact Prod.ext h1.symm h2.symm

/-- A closed nonempty telescope's body is bounded (`CloseOk`'s last rest). -/
theorem closeOk_body_bounded {body : Expr} :
    ∀ {i : Nat} {bs : List Expr}, bs ≠ [] → CloseOk closeTelescope i bs body →
      body.looseBVarsBounded 0 = true
  | _, [], h, _ => absurd rfl h
  | _, [_], _, ⟨hb, _, _⟩ => by simpa [closeTelescope] using hb
  | _, _ :: b :: bs, _, ⟨_, _, hok⟩ => closeOk_body_bounded (List.cons_ne_nil b bs) hok

/-! ## 5. The `ih` binder types at the rule frame -/

set_option maxHeartbeats 1600000 in
-- one walk through the stored type's inference, two openings and the frame's placement
/-- **Every `ih` binder type of the generated rule is a graded type at every frame fit**
(`WD_classGenRule`'s `hihTy`): the stored recursor type `T` (of any recursor of the family: the
prefix is shared) is inferred at the constructors' environment; its minor slot's domain is
inferred at its depth, hence (depth invariance) at the rule prefix, where it opens to the
declared fields and the `ih` binders, each inferred at its depth.  The `ih` binder's leaves are
the prefix's and the fields' openers, placed by the frame's fit and graded by the stored type's
grading; the claims grade it, and erasure carries the grading to the generator's term. -/
theorem genIhTy_graded {env : Env} (hwf : ConLeche.EnvWF env) {M : Name → List Nat → V}
    {φ : Name → Nat} (hW : WhnfClaim env M φ) (hI : InferClaim env M φ)
    {g : ClassGen} (hg : ClassGenScoped g) {c0 : Nat} {T S : Expr}
    (hT : classGenRecTy g c0 = some T)
    (hmot0 : g.nP + (ConLeche.ClassRead.motiveSlot ⟨g.slots, []⟩ c0).getD 0 < g.pre.length)
    (hinf : inferTypeCore .verified false env 0 T = .ok S) (hTf : T.hasFvar = false)
    (hWT : WellDenotedTy M φ σ₀ ρ₀ T)
    {s cls : Nat} {C : Name} (hslot : genSlotOf g cls C = some s) {x : ClassCtor}
    (hx : x ∈ g.ctors.getD cls []) (hxC : x.cv.name = C)
    (hfind : (g.ctors.getD cls []).find? (·.cv.name == C) = some x)
    {recOf : Nat → Option Name} {rlvls : List Level} {rhs : Expr}
    (hrule : classGenRule g recOf rlvls cls x = some rhs) :
    ∀ xs fs, FitsS (openTele M φ ρ₀ σ₀ 0 g.pre) xs →
      FitsS (evalTele M φ (setFs σ₀ 0 xs) x.nF ρ₀ x.tyD) fs →
      ∀ (l : Nat) (q : Nat × Nat × Nat) (fvs ws bs idx : List Expr) (res : Expr),
        x.recs[l]? = some q →
        ConLeche.openPisAtFvars x.nF x.tyD g.pre.length = some (fvs, res) →
        ConLeche.targetPiDomsWith fvs x.tyN = some ws →
        g.ihParts q.2.1 q.2.2 (ws.getD q.1 default) (g.pre.length + x.nF) = some (bs, idx) →
        WellDenotedTy M φ (setFs σ₀ 0 (xs ++ fs)) ρ₀
          (closeTelescope (bs.map g.binder) (g.pre.length + x.nF)
            (Expr.mkAppN (g.motVar q.2.1) (idx ++ [Expr.mkAppN (fvs.getD q.1 default) bs]))) := by
  intro xs fs hxs hfs l q fvs ws bs idx res hq hop hws hparts
  obtain ⟨ihs0, hs⟩ := genSlotOf_spec hslot
  obtain ⟨Tm, ws', ihs, hpreT, hTs, hws', hihl, hihE, hihB, hmc, hTE, hokm⟩ :=
    genMinor_syn hg hs hx hxC hfind hrule hop
  obtain rfl : ws = ws' := (Option.some.inj (hws'.symm.trans hws)).symm
  obtain ⟨bs', idx', hparts', hmq, hihl'⟩ := hihE l q hq
  obtain ⟨rfl, rfl⟩ : bs = bs' ∧ idx = idx' := by
    have := hparts.symm.trans hparts'
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    exact this
  -- lengths and scoping of the pieces
  obtain ⟨hpl, hpreS⟩ := ConLeche.ClassGen.prefixBinders_scoped hg hg.pre
  have hxl : xs.length = g.pre.length := FitsS.length_eq (T := openTele M φ ρ₀ σ₀ 0 g.pre) hxs
  have hkpre : g.nP + s < g.pre.length := (List.getElem?_eq_some_iff.mp hpreT).1
  have htyD' : ScB g.pre.length x.tyD := (hg.tyD cls x hx).mono (by omega)
  obtain ⟨hfl, hfvs0, hres⟩ := ScB.openPis hop htyD'
  have hfl' : fs.length = x.nF := by simpa using hfs.length_eq
  have hll : l < ihs.length := by
    rw [hihl]; exact (List.getElem?_eq_some_iff.mp hq).1
  -- the fields' fit, as an opened telescope
  obtain ⟨-, hheq, -⟩ := openTele_openPisAtFvars (M := M) (φ := φ) ρ₀ x.nF (setFs σ₀ 0 xs) hop
    htyD'.1.fvarsBelow
  have hfs' : FitsS (openTele M φ ρ₀ (setFs σ₀ 0 xs) g.pre.length (fvs.map g.binder)) fs :=
    (FitsS_of_heq (by simp [hfl]) hheq fs).mpr hfs
  have hσ : setFs (setFs σ₀ 0 xs) g.pre.length fs = setFs σ₀ 0 (xs ++ fs) := by
    rw [setFs_append, Nat.zero_add, hxl]
  -- the `ih` binders' scoping
  have hfvsk : ∀ k, k < x.nF → ∃ ty, fvs.getD k default = .fvar (g.pre.length + k) ty ∧
      ScB (g.pre.length + k) ty := by
    intro k hk
    obtain ⟨ty, hye, hty⟩ := hfvs0 k _ (List.getElem?_eq_getElem (by omega))
    exact ⟨ty, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
      Option.getD_some, hye], hty⟩
  have hihS : ∀ b ∈ ihs, ScB (g.pre.length + x.nF) b := by
    intro b hb
    obtain ⟨l', hl', rfl⟩ := List.getElem_of_mem hb
    obtain ⟨q', hq'⟩ : ∃ q', x.recs[l']? = some q' :=
      ⟨_, List.getElem?_eq_getElem (by rw [← hihl]; exact hl')⟩
    obtain ⟨bs'', idx'', hparts'', hmq', hb''⟩ := hihE l' q' hq'
    rw [List.getElem?_eq_getElem hl'] at hb''
    rw [Option.some.inj hb'']
    have hq1 := (ConLeche.ClassGen.recs_mem (List.mem_of_getElem? hq')).1
    have hwq : ScB (g.pre.length + x.nF) (ws.getD q'.1 default) :=
      ScB.targetPiDomsWith_getD hws ((hg.tyN cls x hx).mono (by omega)) (fun a ha => by
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
        obtain ⟨ty, hye, hty⟩ := hfvs0 k _ (List.getElem?_eq_getElem hk)
        rw [hye]; exact ScB.fvar (by omega) hty) (by omega)
    exact (genIh_close hfvsk hq1 hwq hmq' hparts'').2
  -- the stored type opened to its minor slot
  obtain ⟨ifs, maj, hmaj, -, hTE', hnds, hbody⟩ := ConLeche.classGenRecTy_spec hg hT
  have hTb : T.looseBVarsBounded 0 = true := by
    rw [hTE']; exact ConLeche.closeTelescope_bounded _ 0 _ hnds hbody
  have hTScB : ScB 0 T := ⟨Expr.WScoped.of_not_hasFvar hTf, hTb⟩
  obtain ⟨xsO, restO, hopT, -, hdomT⟩ := open_of_erasedEq_closeTelescope
    (g.pre ++ ifs.map g.binder ++ [maj]) 0 _ T hnds hbody (by rw [hTE']; exact Expr.ErasedEq.rfl _)
  obtain ⟨hxsOl, hxsO, -⟩ := ScB.openPis hopT hTScB
  have hkn : g.nP + s < (g.pre ++ ifs.map g.binder ++ [maj]).length := by simp; omega
  have hkO : g.nP + s < xsO.length := by rw [hxsOl]; exact hkn
  obtain ⟨t1, u1, hinf1, hw1⟩ := infer_openPis_dom _ hopT hinf (g.nP + s) hkn
  rw [Nat.zero_add] at hinf1 hw1
  have hnth : ∀ j, j < g.pre.length →
      (g.pre ++ ifs.map g.binder ++ [maj])[j]? = g.pre[j]? := fun j hj => by
    rw [List.append_assoc, List.getElem?_append_left hj]
  have hdomO : ∀ j, j < g.pre.length →
      Expr.ErasedEq (xsO.getD j default).fvarTypeD (g.pre.getD j default) := by
    intro j hj
    have hjO : j < xsO.length := by rw [hxsOl]; simp; omega
    refine hdomT j _ _ (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjO]; rfl) ?_
    rw [hnth j hj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
  have hScO : ∀ j, j < xsO.length → ScB j (xsO.getD j default).fvarTypeD := by
    intro j hj
    obtain ⟨ty, hye, hty⟩ := hxsO j _ (List.getElem?_eq_getElem hj)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, hye]
    simpa [Expr.fvarTypeD] using hty
  have hDk : Expr.ErasedEq (xsO.getD (g.nP + s) default).fvarTypeD Tm := by
    have := hdomO _ hkpre
    rwa [show g.pre.getD (g.nP + s) default = Tm by
      rw [List.getD_eq_getElem?_getD, hpreT]; rfl] at this
  have hDkS := hScO _ hkO
  -- the minor domain inferred at the rule prefix, opened there
  have hinf2 : inferTypeCore .verified false env g.pre.length
      (xsO.getD (g.nP + s) default).fvarTypeD = .ok t1 := by
    rw [ConLeche.inferTypeCore_depth_inv hwf (Expr.WScoped.to_wscopedB (hDkS.mono (by omega)).1)
      (Expr.WScoped.to_wscopedB hDkS.1)]
    exact hinf1
  have hbFs : ∀ p ∈ fvs.map g.binder ++ ihs, p.looseBVarsBounded 0 = true := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
      exact (ScB.openPis_binders (fun _ => rfl) hop htyD' k _ (List.getElem?_eq_getElem hk)).2
    · exact (hihS p hp).2
  have hne : fvs.map g.binder ++ ihs ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [List.length_append, List.length_map, List.length_nil] at this
    omega
  obtain ⟨ys, rest2, hop2, -, hdom2⟩ := open_of_erasedEq_closeTelescope (fvs.map g.binder ++ ihs)
    g.pre.length _ _ hbFs (closeOk_body_bounded hne hokm) (hTE ▸ hDk)
  obtain ⟨hysl, hysS, -⟩ := ScB.openPis hop2 (hDkS.mono (by omega))
  have hkF : x.nF + l < (fvs.map g.binder ++ ihs).length := by simp; omega
  obtain ⟨t2, u2, hinf3, hw3⟩ := infer_openPis_dom _ hop2 hinf2 (x.nF + l) hkF
  have hyk : x.nF + l < ys.length := by rw [hysl]; exact hkF
  have hdomY : ∀ i, i < ys.length → Expr.ErasedEq (ys.getD i default).fvarTypeD
      ((fvs.map g.binder ++ ihs).getD i default) := by
    intro i hi
    refine hdom2 i _ _ (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl) ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [← hysl]; exact hi)]; rfl
  have hScY : ∀ i, i < ys.length → ScB (g.pre.length + i) (ys.getD i default).fvarTypeD := by
    intro i hi
    obtain ⟨ty, hye, hty⟩ := hysS i _ (List.getElem?_eq_getElem hi)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, hye]
    simpa [Expr.fvarTypeD] using hty
  have hH : Expr.ErasedEq (ys.getD (x.nF + l) default).fvarTypeD (ihs.getD l default) := by
    have := hdomY _ hyk
    rwa [show (fvs.map g.binder ++ ihs).getD (x.nF + l) default = ihs.getD l default by
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by simp [hfl])]
      simp [hfl]] at this
  have hihl2 : ihs.getD l default = closeTelescope (bs.map g.binder) (g.pre.length + x.nF)
      (Expr.mkAppN (g.motVar q.2.1) (idx ++ [Expr.mkAppN (fvs.getD q.1 default) bs])) := by
    rw [List.getD_eq_getElem?_getD, hihl']; rfl
  have hHS := hScY _ hyk
  have hHb : Expr.fvarsBelow (g.pre.length + x.nF) (ys.getD (x.nF + l) default).fvarTypeD :=
    fvarsBelow_of_erasedEq hH (hihB _ (by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hll]; exact List.getElem_mem _))
  -- the leaves of the `ih` binder: the prefix's and the fields' openers
  have hcases : ∀ lf ∈ (ys.getD (x.nF + l) default).fvarTypeD.fvarLeaves,
      (∃ j, j < g.nP + s ∧ lf = (j, (xsO.getD j default).fvarTypeD)) ∨
      (∃ i, i < x.nF ∧ lf = (g.pre.length + i, (ys.getD i default).fvarTypeD)) := by
    intro lf hlf
    have hlt := fvarLeaves_lt_of_fvarsBelow hHb hHS.1 lf hlf
    rcases openPis_dom_leaf hop2 hyk hlf with h | ⟨i, hi, rfl⟩
    · left
      have hlk := Expr.fvarLeaves_lt_of_wscoped hDkS.1 lf h
      rcases openPis_dom_leaf hopT hkO h with h' | ⟨j, hj, rfl⟩
      · rw [Expr.fvarLeaves_eq_nil_of_not_hasFvar hTf] at h'; exact nomatch h'
      · exact ⟨j, by simpa using hlk, by simp⟩
    · right
      exact ⟨i, by simp at hlt; omega, rfl⟩
  -- the stored type's grading along the prefix
  have hokT := closeOk_classGenRecTy hg hmaj hmot0
  have hWo := wdOpen_of_WDTy_closeTelescope (M := M) (φ := φ) ρ₀ _ _ σ₀ 0 hokT (hTE' ▸ hWT)
  have hpreWD : ∀ j, j < g.pre.length →
      WellDenotedTy M φ (setFs σ₀ 0 (xs ++ fs)) ρ₀ (g.pre.getD j default) := by
    intro j hj
    have hfit : FitsS (openTele M φ ρ₀ σ₀ 0 ((g.pre ++ ifs.map g.binder ++ [maj]).take j))
        (xs.take j) := by
      rw [List.append_assoc, List.take_append_of_le_length (by omega)]
      exact FitsS_openTele_take ρ₀ hxs j
    have h := wdOpen_dom_at hWo (by simp; omega) hfit
    rw [List.append_assoc, getD_append_left' _ hj] at h
    have hsj := hpreS j _ (List.getElem?_eq_getElem hj)
    rw [← getD_of_lt default hj] at hsj
    refine ⟨(WD_congr_σ (d := j) (fun l' hl' => ?_) ρ₀ hsj.1.fvarsBelow).mp h.1, ?_⟩
    · rw [setFs_take_agree hl', setFs_append xs fs, setFs_lt fs (show l' < 0 + xs.length by omega)]
    · rw [← eval_congr_σ (d := j) (fun l' hl' => ?_) ρ₀ hsj.1.fvarsBelow]
      · exact h.2
      · rw [setFs_take_agree hl', setFs_append xs fs, setFs_lt fs (show l' < 0 + xs.length by omega)]
  have hagx : ∀ l', l' < g.pre.length → setFs σ₀ 0 (xs ++ fs) l' = setFs σ₀ 0 xs l' := by
    intro l' hl'
    rw [setFs_append, setFs_lt _ (by omega)]
  -- the minor domain's grading, then its fields'
  have hTmWD : WellDenotedTy M φ (setFs σ₀ 0 xs) ρ₀ Tm := by
    have h := hpreWD _ hkpre
    rw [List.getD_eq_getElem?_getD, hpreT, Option.getD_some] at h
    refine ⟨(WD_congr_σ (d := g.pre.length) (fun l' hl' => hagx l' hl') ρ₀
      (Expr.fvarsBelow_mono (by omega) hTs.1.fvarsBelow)).mp h.1, ?_⟩
    rw [← eval_congr_σ (d := g.pre.length) (fun l' hl' => hagx l' hl') ρ₀
      (Expr.fvarsBelow_mono (by omega) hTs.1.fvarsBelow)]
    exact h.2
  have hWm := wdOpen_of_WDTy_closeTelescope (M := M) (φ := φ) ρ₀ _ _ (setFs σ₀ 0 xs)
    g.pre.length hokm (hTE ▸ hTmWD)
  have hfldWD : ∀ i, i < x.nF →
      WellDenotedTy M φ (setFs σ₀ 0 (xs ++ fs)) ρ₀ ((fvs.map g.binder).getD i default) := by
    intro i hi
    have hfit : FitsS (openTele M φ ρ₀ (setFs σ₀ 0 xs) g.pre.length
        ((fvs.map g.binder ++ ihs).take i)) (fs.take i) := by
      rw [List.take_append_of_le_length (by simp; omega)]
      exact FitsS_openTele_take ρ₀ hfs' i
    have h := wdOpen_dom_at hWm (by simp; omega) hfit
    rw [getD_append_left' _ (by simp; omega)] at h
    have hsi := ScB.openPis_binders (fun _ => rfl) hop htyD' i _
      (List.getElem?_eq_getElem (show i < (fvs.map g.binder).length by simp; omega))
    rw [← getD_of_lt default] at hsi
    have hag : ∀ l', l' < g.pre.length + i →
        setFs (setFs σ₀ 0 xs) g.pre.length (fs.take i) l' = setFs σ₀ 0 (xs ++ fs) l' := by
      intro l' hl'
      rw [setFs_take_agree_at hl', hσ]
    refine ⟨(WD_congr_σ hag ρ₀ hsi.1.fvarsBelow).mp h.1, ?_⟩
    rw [← eval_congr_σ hag ρ₀ hsi.1.fvarsBelow]
    exact h.2
  -- the leaves placed
  have hσok : FvarsOk M φ (setFs σ₀ 0 (xs ++ fs))
      (ys.getD (x.nF + l) default).fvarTypeD := by
    intro lf hlf
    rcases hcases lf hlf with ⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩
    · have hjp : j < g.pre.length := by omega
      have hE := hdomO j hjp
      rw [WDTy_erasedEq _ hE, eval_erasedEq _ hE]
      refine ⟨?_, hpreWD j hjp⟩
      have hmem := FitsS_openTele_mem ρ₀ g.pre (fun k b hb => by
        simpa using (hpreS k b hb).1.fvarsBelow) hxs j (xs.getD j empty) (g.pre.getD j default)
        (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl)
        (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjp]; rfl)
      have hsj := hpreS j _ (List.getElem?_eq_getElem hjp)
      rw [← getD_of_lt default hjp] at hsj
      have hv : setFs σ₀ 0 (xs ++ fs) j = xs.getD j empty := by
        have := setFs_at (xs ++ fs) (σ := σ₀) (i := 0) (k := j) (by simp; omega)
        rw [Nat.zero_add] at this
        rw [this, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by omega)]
      rw [hv, eval_congr_σ (d := g.pre.length) (fun l' hl' => hagx l' hl') ρ₀
        (Expr.fvarsBelow_mono (by omega) hsj.1.fvarsBelow)]
      exact hmem
    · have hiy : i < ys.length := by rw [hysl]; simp; omega
      have hE := hdomY i hiy
      rw [getD_append_left' _ (by simp; omega)] at hE
      rw [WDTy_erasedEq _ hE, eval_erasedEq _ hE]
      refine ⟨?_, hfldWD i hi⟩
      have hmem := FitsS_openTele_mem ρ₀ (fvs.map g.binder) (fun k b hb =>
        (ScB.openPis_binders (fun _ => rfl) hop htyD' k b hb).1.fvarsBelow) hfs' i
        (fs.getD i empty) ((fvs.map g.binder).getD i default)
        (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl)
        (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega)]; rfl)
      have hv : setFs σ₀ 0 (xs ++ fs) (g.pre.length + i) = fs.getD i empty := by
        have := setFs_at (xs ++ fs) (σ := σ₀) (i := 0) (k := g.pre.length + i) (by simp; omega)
        rw [Nat.zero_add] at this
        rw [this, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by omega), hxl, Nat.add_sub_cancel_left]
      rw [hv, ← hσ]
      exact hmem
  -- the claims
  have hFr : Frame (g.pre.length + (x.nF + l)) (ys.getD (x.nF + l) default).fvarTypeD := by
    refine ⟨hHS.1, hHS.2, fun lf hlf => ?_⟩
    rcases hcases lf hlf with ⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩
    · exact (hScO j (by omega)).2
    · exact (hScY i (by rw [hysl]; simp; omega)).2
  have hfin := sortRowAt hwf hW hI hinf3 hw3 hFr hσok
  rw [WDTy_erasedEq _ hH, hihl2] at hfin
  exact hfin

/-! ## 6. The calls of a graded `ih` binder -/

/-- **A graded `ih` binder makes its call a spine-ok motive application, off the point**
(F7's `callTy`, one `ih`): at every fit of the `ih` telescope (the `genIhdS` record's), the
callee class's motive variable applied to the call's indices and applied field. -/
theorem genIh_spine {M : Name → List Nat → V} {φ : Name → Nat} {g : ClassGen}
    {x : ClassCtor} {xs fs : List V} (hxl : xs.length = g.pre.length) {q : Nat × Nat × Nat}
    {fvs ws bs idx : List Expr}
    (hfvsk : ∀ k, k < x.nF → ∃ ty, fvs.getD k default = .fvar (g.pre.length + k) ty ∧
      ScB (g.pre.length + k) ty)
    (hq : q.1 < x.nF) (hw : ScB (g.pre.length + x.nF) (ws.getD q.1 default))
    (hmot : genMotPos g q.2.1 < g.pre.length)
    (hparts : g.ihParts q.2.1 q.2.2 (ws.getD q.1 default) (g.pre.length + x.nF) = some (bs, idx))
    (hty : WellDenotedTy M φ (setFs σ₀ 0 (xs ++ fs)) ρ₀
      (closeTelescope (bs.map g.binder) (g.pre.length + x.nF)
        (Expr.mkAppN (g.motVar q.2.1) (idx ++ [Expr.mkAppN (fvs.getD q.1 default) bs])))) :
    ∀ as, FitsS (openTele M φ ρ₀ (setFs σ₀ 0 (xs ++ fs)) (g.pre.length + x.nF)
        (bs.map g.binder)) as →
      SpineOk (xs.getD (genMotPos g q.2.1) empty)
          (idx.map (eval M φ (setFs (setFs σ₀ 0 (xs ++ fs)) (g.pre.length + x.nF) as) ρ₀) ++
            [eval M φ (setFs (setFs σ₀ 0 (xs ++ fs)) (g.pre.length + x.nF) as) ρ₀
              (Expr.mkAppN (fvs.getD q.1 default) bs)]) ∧
        appList (xs.getD (genMotPos g q.2.1) empty)
          (idx.map (eval M φ (setFs (setFs σ₀ 0 (xs ++ fs)) (g.pre.length + x.nF) as) ρ₀) ++
            [eval M φ (setFs (setFs σ₀ 0 (xs ++ fs)) (g.pre.length + x.nF) as) ρ₀
              (Expr.mkAppN (fvs.getD q.1 default) bs)]) ≠ pt := by
  intro as has
  obtain ⟨hok, -⟩ := genIh_close hfvsk hq hw hmot hparts
  have hW := wdOpen_of_WDTy_closeTelescope (M := M) (φ := φ) ρ₀ _ _ _ _ hok hty
  obtain ⟨hwd, hT⟩ := wdOpen_at_fit _ hW has
  have hat := setFs_at (xs ++ fs) (σ := σ₀) (i := 0) (k := genMotPos g q.2.1) (by simp; omega)
  rw [Nat.zero_add] at hat
  have hget : (xs ++ fs).getD (genMotPos g q.2.1) empty = xs.getD (genMotPos g q.2.1) empty := by
    simp only [List.getD_eq_getElem?_getD,
      List.getElem?_append_left (show genMotPos g q.2.1 < xs.length by omega)]
  have hhead : eval M φ (setFs (setFs σ₀ 0 (xs ++ fs)) (g.pre.length + x.nF) as) ρ₀
      (g.motVar q.2.1) = xs.getD (genMotPos g q.2.1) empty := by
    rw [motVar_eq_genMotPos, eval_fvar, setFs_lt as (by omega), hat, hget]
  rw [WD_mkAppN_iff, hhead, List.map_append, List.map_singleton] at hwd
  rw [eval_mkAppN_appList, hhead, List.map_append, List.map_singleton] at hT
  exact ⟨hwd.2.2, hT.ne_pt⟩

/-! ## 7. `callTy` of the split -/

/-- **The run's facts about one generated rule** (model-free): recursor `c`'s `j`-th
constructor `x` has its minor slot `s` (the class's first constructor of that name), its
generated rule, its declared fields' opening, and every recursive field calls a recursor of the
family at the field's class, its `ih` indices numbering the callee class's indices. -/
structure GenRuleRunS (g : ClassGen) (rd : ClassRead) (K : Nat) (c j : Nat) : Prop where
  slot : ∃ s, genSlotOf g (genClsOf rd c) (genCtorAt g rd c j).cv.name = some s
  mem : genCtorAt g rd c j ∈ g.ctors.getD (genClsOf rd c) []
  find : (g.ctors.getD (genClsOf rd c) []).find? (·.cv.name == (genCtorAt g rd c j).cv.name) =
    some (genCtorAt g rd c j)
  rule : ∃ recOf rlvls rhs, classGenRule g recOf rlvls (genClsOf rd c) (genCtorAt g rd c j) =
    some rhs
  open_ : ∃ fvs res, openPisAtFvars (genCtorAt g rd c j).nF (genCtorAt g rd c j).tyD
    g.pre.length = some (fvs, res)
  callee : ∀ q ∈ (genCtorAt g rd c j).recs,
    genClsOf rd (genRecIdx rd q.2.1) = q.2.1 ∧ genRecIdx rd q.2.1 < K
  idxLen : ∀ q ∈ (genCtorAt g rd c j).recs, ∀ (fvs ws bs idx : List Expr) (res : Expr),
    openPisAtFvars (genCtorAt g rd c j).nF (genCtorAt g rd c j).tyD g.pre.length =
      some (fvs, res) →
    ConLeche.targetPiDomsWith fvs (genCtorAt g rd c j).tyN = some ws →
    g.ihParts q.2.1 q.2.2 (ws.getD q.1 default) (g.pre.length + (genCtorAt g rd c j).nF) =
      some (bs, idx) →
    idx.length = (genCi g rd (genRecIdx rd q.2.1)).nIdx

set_option maxHeartbeats 800000 in
-- the `ih` record unfolded at one recursive field
/-- **The call typing at a frame fit** (fields fitting the declared field telescope; F7's `callTy`'s core) (`genIhTy_graded` + `genIh_spine`): at a
prefix fit and fields fitting the declared field telescope (`hdecl`: a decoding fit gives it,
F4's `decInv_of_declared`), every `ih` of the family's data calls a recursor of the family, its
indices numbering the callee class's, the callee's motive applied spine-ok and off the point. -/
theorem genCallTy_fit {env : Env} (hwf : ConLeche.EnvWF env) {M : Name → List Nat → V}
    {φ : Name → Nat} (hW : WhnfClaim env M φ) (hI : InferClaim env M φ)
    {g : ClassGen} (hg : ClassGenScoped g) {rd : ClassRead} {K : Nat} {c0 : Nat} {T S : Expr}
    (hT : classGenRecTy g c0 = some T)
    (hmot0 : g.nP + (ConLeche.ClassRead.motiveSlot ⟨g.slots, []⟩ c0).getD 0 < g.pre.length)
    (hinf : inferTypeCore .verified false env 0 T = .ok S) (hTf : T.hasFvar = false)
    (hWT : WellDenotedTy M φ σ₀ ρ₀ T)
    {c j : Nat} (R : GenRuleRunS g rd K c j) :
    ∀ xs : List V, FitsS (openTele M φ ρ₀ σ₀ 0 g.pre) xs → ∀ fs : List V,
    FitsS (evalTele M φ (setFs σ₀ 0 xs) (genCtorAt g rd c j).nF ρ₀ (genCtorAt g rd c j).tyD) fs →
    ∀ q ∈ genIhdS M φ g rd xs c j fs, q.t < K ∧ ∀ bs, FitsS q.tele bs →
      (q.is bs).length = (genCi g rd q.t).nIdx ∧
      SpineOk (xs.getD (genMotPos g (genClsOf rd q.t)) empty) (q.is bs ++ [q.x bs]) ∧
      appList (xs.getD (genMotPos g (genClsOf rd q.t)) empty) (q.is bs ++ [q.x bs]) ≠ pt := by
  intro xs hxs fs hfs q hqm
  have hxl : xs.length = g.pre.length := FitsS.length_eq (T := openTele M φ ρ₀ σ₀ 0 g.pre) hxs
  obtain ⟨s, hslot⟩ := R.slot
  obtain ⟨recOf, rlvls, rhs, hrule⟩ := R.rule
  obtain ⟨fvs, res, hop⟩ := R.open_
  obtain ⟨ihs0, hs⟩ := genSlotOf_spec hslot
  obtain ⟨Tm, ws, ihs, -, -, hws, hihl, hihE, -, -, -, -⟩ :=
    genMinor_syn hg hs R.mem rfl R.find hrule hop
  -- the `ih` record
  obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hqm
  have hlen : (genIhdS M φ g rd xs c j fs).length = (genCtorAt g rd c j).recs.length := by
    simp [genIhdS]
  obtain ⟨qq, hqq⟩ : ∃ qq, (genCtorAt g rd c j).recs[l]? = some qq :=
    ⟨_, List.getElem?_eq_getElem (by rw [← hlen]; exact hl)⟩
  obtain ⟨bs, idx, hparts, hmq, -⟩ := hihE l qq hqq
  have hrec := genIhdS_getElem (M := M) (φ := φ) (xs := xs) (fs := fs) rfl hqq hop hws hparts
  rw [List.getElem?_eq_getElem hl] at hrec
  obtain ⟨hcl, hlt⟩ := R.callee qq (List.mem_of_getElem? hqq)
  rw [Option.some.inj hrec]
  refine ⟨hlt, fun as has => ?_⟩
  dsimp only at has ⊢
  rw [hcl]
  have htyD' : ScB g.pre.length (genCtorAt g rd c j).tyD := (hg.tyD _ _ R.mem).mono (by
    have := (ConLeche.ClassGen.prefixBinders_scoped hg hg.pre).1; omega)
  obtain ⟨hfl, hfvs0, -⟩ := ScB.openPis hop htyD'
  have hfvsk : ∀ k, k < (genCtorAt g rd c j).nF → ∃ ty, fvs.getD k default =
      .fvar (g.pre.length + k) ty ∧ ScB (g.pre.length + k) ty := by
    intro k hk
    obtain ⟨ty, hye, hty⟩ := hfvs0 k _ (List.getElem?_eq_getElem (by omega))
    exact ⟨ty, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
      Option.getD_some, hye], hty⟩
  have hq1 := (ConLeche.ClassGen.recs_mem (List.mem_of_getElem? hqq)).1
  have hwq : ScB (g.pre.length + (genCtorAt g rd c j).nF) (ws.getD qq.1 default) :=
    ScB.targetPiDomsWith_getD hws ((hg.tyN _ _ R.mem).mono (by
        have := (ConLeche.ClassGen.prefixBinders_scoped hg hg.pre).1; omega)) (fun a ha => by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
      obtain ⟨ty, hye, hty⟩ := hfvs0 k _ (List.getElem?_eq_getElem hk)
      rw [hye]; exact ScB.fvar (by omega) hty) (by omega)
  have hty := genIhTy_graded hwf hW hI hg hT hmot0 hinf hTf hWT hslot R.mem rfl R.find hrule
    xs fs hxs hfs l qq fvs ws bs idx res hqq hop hws hparts
  obtain ⟨hsp, hne⟩ := genIh_spine hxl hfvsk hq1 hwq hmq hparts hty as has
  refine ⟨?_, hsp, hne⟩
  rw [List.length_map]
  exact R.idxLen qq (List.mem_of_getElem? hqq) fvs ws bs idx res hop hws hparts

/-- **F7's `callTy` from the stored type's inference** (`genCallTy_fit` at a decoding fit:
`hdecl`, F4's `decInv_of_declared`). -/
theorem genCallTy_of {env : Env} (hwf : ConLeche.EnvWF env) {M : Name → List Nat → V}
    {φ : Name → Nat} (hW : WhnfClaim env M φ) (hI : InferClaim env M φ)
    {g : ClassGen} (hg : ClassGenScoped g) {rd : ClassRead} {K : Nat} {c0 : Nat} {T S : Expr}
    (hT : classGenRecTy g c0 = some T)
    (hmot0 : g.nP + (ConLeche.ClassRead.motiveSlot ⟨g.slots, []⟩ c0).getD 0 < g.pre.length)
    (hinf : inferTypeCore .verified false env 0 T = .ok S) (hTf : T.hasFvar = false)
    (hWT : WellDenotedTy M φ σ₀ ρ₀ T)
    {C : TgtClsS V} (hrun : ∀ c, c < K → ∀ j, j < C.nCt c → GenRuleRunS g rd K c j)
    (hdecl : ∀ xs : List V, FitsS (openTele M φ ρ₀ σ₀ 0 g.pre) xs →
      ∀ c, c < K → ∀ j, j < C.nCt c → ∀ (i : V) (fs : List V), i ∈ˢ C.Is xs c →
      C.fit xs c i j fs →
      FitsS (evalTele M φ (setFs σ₀ 0 xs) (genCtorAt g rd c j).nF ρ₀ (genCtorAt g rd c j).tyD) fs) :
    ∀ xs : List V, FitsS (openTele M φ ρ₀ σ₀ 0 g.pre) xs →
    ∀ c, c < K → ∀ j, j < C.nCt c → ∀ (i : V) (fs : List V), i ∈ˢ C.Is xs c →
    C.fit xs c i j fs → ∀ q ∈ genIhdS M φ g rd xs c j fs, q.t < K ∧ ∀ bs, FitsS q.tele bs →
      (q.is bs).length = (genCi g rd q.t).nIdx ∧
      SpineOk (xs.getD (genMotPos g (genClsOf rd q.t)) empty) (q.is bs ++ [q.x bs]) ∧
      appList (xs.getD (genMotPos g (genClsOf rd q.t)) empty) (q.is bs ++ [q.x bs]) ≠ pt :=
  fun xs hxs c hc j hj i fs hi hf =>
    genCallTy_fit hwf hW hI hg hT hmot0 hinf hTf hWT (hrun c hc j hj) xs hxs fs
      (hdecl xs hxs c hc j hj i fs hi hf)

end ConLeche.Model
