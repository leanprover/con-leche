module

public import ConLeche.Model.Inductives.GenClsRhs
import ConLeche.Model.Claims
public import ConLeche.Verify.Inductives.ClassGenSyntax
import ConLeche.Verify.Inductives.ClassGenReadFacts
import ConLeche.Verify.Deep
import ConLeche.Verify.Leaves
import ConLeche.Verify.InferLeaves
import ConLeche.Verify.InferLemmas
import ConLeche.Model.Rules.Motive
import ConLeche.Verify.Inductives.ReplaceApps
import ConLeche.Verify.Rules.InferBridge
import ConLeche.Model.Inductives.NestPosOut
public import ConLeche.Model.Inductives.PosOcc
public import ConLeche.Model.Inductives.GenSplit

public section

/-!
# The rule frame's terms, graded by the stored type's inference (task NOTERM, wave B, L5 Gen
bulk F11)

The value-level home of the old `GenClsFrame.lean`: an `ih` binder type of the generated rule
frame is a graded type at every fit of the frame (`genIhTy_graded`, `GenClsRhs`'s `hihTy`).
The minor premise's own grading does not reach it (a `WDOpen` reaches a domain only past
members of the earlier ones, which may be empty); the stored recursor type's INFERENCE does:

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
theorem getD_append_left' {α : Type} {as bs : List α} {i : Nat} (d : α) (h : i < as.length) :
    (as ++ bs).getD i d = as.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

inductive CheckedType (env : Env) (Γ : List Expr) (e : Expr) : Prop
  | intro {d : Nat} {a t : Expr} {u : Level} :
    Expr.ErasedEq a e → Frame d a → inferTypeCore .verified false env d a = .ok t →
    whnf .verified false env d t = .ok (.sort u) →
    (∀ l ∈ a.fvarLeaves, l.1 < Γ.length ∧ Expr.ErasedEq l.2 (Γ.getD l.1 default)) →
    CheckedType env Γ e

namespace CheckedType

variable {env : Env} {Γ : List Expr} {e : Expr}

theorem stored {cv : ConLeche.ConstantVal}
    (hok : ConLeche.classConstOk (ConLeche.pureOps .verified) (ConLeche.mkFEnv env) cv = .ok ()) :
    CheckedType env [] cv.type := by
  have ⟨_, _, hb, hf, _, _, _, _, hi, hs⟩ := ConLeche.classConstOk_inv hok
  have hnil := Expr.fvarLeaves_eq_nil_of_not_hasFvar hf
  refine .intro (.rfl _) ⟨Expr.WScoped.of_not_hasFvar hf, hb, ?_⟩ hi
    (ConLeche.ensureSortCore_inv hs) ?_
  all_goals intro l hl; rw [hnil] at hl; contradiction

theorem weaken (h : CheckedType env Γ e) (Δ : List Expr) : CheckedType env (Γ ++ Δ) e := by
  have ⟨he, hf, hi, hs, hl⟩ := h
  refine .intro he hf hi hs fun l hlf => ?_
  have ⟨hk, ha⟩ := hl l hlf
  rw [getD_append_left' _ hk]
  exact ⟨by simp; omega, ha⟩

theorem restrict {Δ : List Expr} (h : CheckedType env (Γ ++ Δ) e)
    (hb : e.fvarsBelow Γ.length) : CheckedType env Γ e := by
  have ⟨he, hf, hi, hs, hl⟩ := h
  refine .intro he hf hi hs fun l hlf => ?_
  have hk := fvarLeaves_lt_of_fvarsBelow (fvarsBelow_of_erasedEq he hb) hf.1 l hlf
  have ha := (hl l hlf).2
  rw [getD_append_left' _ hk] at ha
  exact ⟨hk, ha⟩

theorem telescope (hwf : ConLeche.EnvWF env) {bs : List Expr} {body : Expr} {d : Nat}
    (h : CheckedType env Γ (closeTelescope bs d body)) (hd : Γ.length = d)
    (hok : CloseOk closeTelescope d bs body) :
    CheckedType env (Γ ++ bs) body ∧
      ∀ b ∈ bs, CheckedType env (Γ ++ bs) b := by
  induction bs generalizing Γ d with
  | nil =>
    rw [List.append_nil]
    exact ⟨h, fun _ h => nomatch h⟩
  | cons b bs ih =>
    subst d
    cases h with
    | @intro k a t u he hf hi _ hl =>
      cases a <;> simp only [closeTelescope, Expr.ErasedEq] at he
      case forallE A B =>
        have hw := Expr.WScoped_of_leaves (.forallE A B) fun l hlf =>
          And.intro (hl l hlf).1 (Expr.WScoped_leaves _ hf.1 l hlf).2
        rw [ConLeche.inferTypeCore_depth_inv hwf hf.1.to_wscopedB hw.to_wscopedB] at hi
        have ⟨_, _, _, _, ha, hua, hb, hub, _⟩ := ConLeche.inferTypeCore_forall_inv hi
        have ⟨hA, hwB, hbB, hlB, hsa, hsb⟩ := Rules.Frame.binder (Or.inr rfl)
          (show Frame Γ.length (.forallE A B) from ⟨hw, hf.2⟩)
        have hdom : CheckedType env Γ b :=
          .intro he.1 hA ha hua fun l hlf => hl l (hsa l hlf)
        have hrest : CheckedType env (Γ ++ [b]) (closeTelescope bs (Γ.length + 1) body) := by
          have her := Expr.ErasedEq.trans (Expr.ErasedEq.instantiate1 he.2
            (v := .fvar Γ.length A) (v' := .fvar Γ.length b) rfl)
            (erasedEq_abstract1_instantiate1 _ 0 hok.1)
          refine .intro her (Rules.Frame.open hA hwB hbB hlB) hb
            (ConLeche.ensureSortCore_inv hub) fun l hlf => ?_
          have old : l ∈ (Expr.forallE A B).fvarLeaves ∨ l = (Γ.length, A) := by
            rcases Expr.fvarLeaves_instantiate1 B 0 hlf with h | h
            · exact .inl (hsb l h)
            simp only [Expr.fvarLeaves, List.mem_cons] at h
            exact h.elim Or.inr fun ha => .inl (hsa l ha)
          rcases old with h | rfl
          · have ⟨hk, ha⟩ := hl l h
            rw [getD_append_left' _ hk]
            exact ⟨by simp; omega, ha⟩
          · simpa [List.getD_eq_getElem?_getD] using he.1
        have ⟨ht, htail⟩ := ih hrest (by simp) hok.2.2
        rw [List.append_assoc, List.singleton_append] at ht htail
        refine ⟨ht, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hdom.weaken _
        · exact htail x hx

theorem minor (hwf : ConLeche.EnvWF env) {g : ClassGen} (hg : ClassGenScoped g)
    {c : Nat} {T : Expr} (h : CheckedType env [] T) (hT : classGenRecTy g c = some T)
    (hmot : genMotPos g c < g.pre.length) {k : Nat} {A : Expr}
    (hpre : g.pre[k]? = some A) (hA : ScB k A) :
    CheckedType env g.pre A := by
  have ⟨ifs, maj, hmaj, _, he, _⟩ := ConLeche.classGenRecTy_spec hg hT
  rw [he] at h
  have H := (h.telescope hwf rfl (closeOk_classGenRecTy hg hmaj hmot)).2 A
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_of_getElem? hpre)))
  rw [List.nil_append, List.append_assoc] at H
  exact H.restrict (hA.mono (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hpre).1)).1.fvarsBelow

theorem arity {k n : Nat} {u : Level} {T B : Expr} {as : List Expr}
    (h : CheckedType env Γ (Expr.mkAppN (.fvar k B) as)) (hk : Γ[k]? = some T)
    (hT : ConLeche.EndsInSort n u T) : as.length = n := by
  cases h with
  | @intro d a t v he hfr hi hs hl =>
    obtain ⟨f, args, rfl, hf, hlen⟩ := ConLeche.erasedEq_mkAppN_inv _ he
    cases f <;> simp only [Expr.ErasedEq] at hf
    case fvar i A =>
      subst i
      have hA := (hl (k, A) (ConLeche.fvarLeaves_mkAppN_head args
        (by simp [Expr.fvarLeaves]))).2
      simp only [List.getD_eq_getElem?_getD, hk, Option.getD_some] at hA
      have ⟨_, hfn⟩ := ConLeche.inferTypeCore_mkAppN_fn_inv args hi
      obtain ⟨_, rfl⟩ := ConLeche.Rules.inferTypeCore_fvar_inv hfn
      exact hlen.symm.trans (ConLeche.inferTypeCore_mkAppN_endsInSort_len args hfn
        (ConLeche.EndsInSort.of_erasedEq _ hA hT) hi hs)

theorem denoted (hwf : ConLeche.EnvWF env) {M : Name → List Nat → V} {φ : Name → Nat}
    (hW : WhnfClaim env M φ) (hI : InferClaim env M φ) (h : CheckedType env Γ e)
    {σ : Nat → V} (hΓ : ∀ k, k < Γ.length →
      σ k ∈ˢ eval M φ σ ρ₀ (Γ.getD k default) ∧ WellDenotedTy M φ σ ρ₀ (Γ.getD k default)) :
    WellDenotedTy M φ σ ρ₀ e := by
  have ⟨he, hf, hi, hs, hl⟩ := h
  rw [← WDTy_erasedEq σ he]
  refine sortRowAt hwf hW hI hi hs hf fun l hlf => ?_
  have ⟨hk, hA⟩ := hl l hlf
  rw [WDTy_erasedEq _ hA, eval_erasedEq _ hA]
  exact hΓ _ hk

end CheckedType
/-! ## 5. The `ih` binder types at the rule frame -/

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
    {g : ClassGen} (hg : ClassGenScoped g) {c0 : Nat} {T : Expr}
    (hT : classGenRecTy g c0 = some T)
    (hmot0 : g.nP + (ConLeche.ClassRead.motiveSlot ⟨g.slots, []⟩ c0).getD 0 < g.pre.length)
    (hcheck : CheckedType env [] T)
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
            (Expr.mkAppN (g.motVar q.2.1) (idx ++ [Expr.mkAppN (fvs.getD q.1 default) bs]))) ∧
        (∀ A, g.motiveTy q.2.1 (genMotPos g q.2.1) = some A →
          g.pre[genMotPos g q.2.1]? = some A → idx.length = (g.cls.getD q.2.1 default).nIdx) := by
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
  have hminor := hcheck.minor hwf hg hT hmot0 hpreT hTs
  rw [hTE] at hminor
  have hchecked := (hminor.telescope hwf rfl hokm).2 _ (List.mem_append_right _
    (List.mem_of_getElem? hihl'))
  rw [← List.append_assoc] at hchecked
  have hb := hihB _ (List.mem_of_getElem? hihl')
  have hty := hchecked.restrict (by rw [List.length_append, List.length_map, hfl]; exact hb)
  have ⟨ifs, maj, hmaj, _, hTE', _⟩ := ConLeche.classGenRecTy_spec hg hT
  -- the stored type's grading along the prefix
  have hokT := closeOk_classGenRecTy hg hmaj hmot0
  have hWo := wdOpen_of_WDTy_closeTelescope (M := M) (φ := φ) ρ₀ _ _ σ₀ 0 hokT (hTE' ▸ hWT)
  rw [List.append_assoc, wdOpen_append] at hWo
  have hagx : ∀ l', l' < g.pre.length → setFs σ₀ 0 (xs ++ fs) l' = setFs σ₀ 0 xs l' := by
    intro l' hl'
    rw [setFs_append, setFs_lt _ (by omega)]
  -- the minor domain's grading, then its fields'
  have hTmWD : WellDenotedTy M φ (setFs σ₀ 0 xs) ρ₀ Tm := by
    have h := (wdOpen_prefix hWo hxs hpreS hkpre).2
    rwa [List.getD_eq_getElem?_getD, hpreT, Option.getD_some] at h
  have hWm := wdOpen_of_WDTy_closeTelescope (M := M) (φ := φ) ρ₀ _ _ (setFs σ₀ 0 xs)
    g.pre.length hokm (hTE ▸ hTmWD)
  rw [wdOpen_append] at hWm
  constructor
  · refine hty.denoted hwf hW hI fun k hk => ?_
    by_cases ht : k < g.pre.length
    · rw [getD_append_left' _ ht]
      simpa using wdOpen_fvar hWo hxs (by simpa using hpreS)
        (τ := setFs σ₀ 0 (xs ++ fs)) (by simpa using hagx) ht
    · have hi : k - g.pre.length < (fvs.map g.binder).length := by
        rw [List.length_append] at hk
        omega
      have hd : (g.pre ++ fvs.map g.binder).getD k default =
          (fvs.map g.binder).getD (k - g.pre.length) default := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
          List.getD_eq_getElem?_getD]
      rw [hd, ← hσ]
      have h := wdOpen_fvar hWm hfs' (ScB.openPis_binders (fun _ => rfl) hop htyD')
        (fun _ _ => rfl) hi
      rwa [Nat.add_sub_of_le (Nat.le_of_not_gt ht)] at h
  intro A hA hpre
  have hq1 := (ConLeche.ClassGen.recs_mem (List.mem_of_getElem? hq)).1
  have hwq : ScB (g.pre.length + x.nF) (ws.getD q.1 default) :=
    ScB.targetPiDomsWith_getD hws ((hg.tyN cls x hx).mono (by omega)) (fun a ha => by
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
      have ⟨ty, hye, hty⟩ := hfvs0 k _ (List.getElem?_eq_getElem hk)
      rw [hye]; exact ScB.fvar (by omega) hty) (by omega)
  have hbody := (hty.telescope hwf (by simp [hfl]) (genIh_close hfvsk hq1 hwq hmq hparts).1).1
  rw [motVar_eq_genMotPos] at hbody
  have hpre' : (g.pre ++ fvs.map g.binder ++ bs.map g.binder)[genMotPos g q.2.1]? = some A := by
    rw [List.append_assoc, List.getElem?_append_left hmq, hpre]
  have hn := hbody.arity hpre' (ConLeche.ClassGen.motiveTy_endsInSort hA)
  simpa using hn

/-! ## 6. The calls of a graded `ih` binder -/

/-- **A graded `ih` binder makes its call a spine-ok motive application, off the point**
(F7's `callTy`, one `ih`): at every fit of the `ih` telescope (the `genIhd` record's), the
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
family at the field's class. -/
structure GenRuleRun (g : ClassGen) (rd : ClassRead) (K : Nat) (c j : Nat) : Prop where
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

-- the `ih` record unfolded at one recursive field
/-- **The call typing at a frame fit** (fields fitting the declared field telescope; F7's `callTy`'s core) (`genIhTy_graded` + `genIh_spine`): at a
prefix fit and fields fitting the declared field telescope (`hdecl`: a decoding fit gives it,
F4's `decInv_of_declared`), every `ih` of the family's data calls a recursor of the family, its
indices numbering the callee class's, the callee's motive applied spine-ok and off the point. -/
theorem genCallTy_fit {env : Env} (hwf : ConLeche.EnvWF env) {M : Name → List Nat → V}
    {φ : Name → Nat} (hW : WhnfClaim env M φ) (hI : InferClaim env M φ)
    {g : ClassGen} (hg : ClassGenScoped g) {rd : ClassRead} {K : Nat} {c0 : Nat} {T : Expr}
    (hT : classGenRecTy g c0 = some T)
    (hmot0 : g.nP + (ConLeche.ClassRead.motiveSlot ⟨g.slots, []⟩ c0).getD 0 < g.pre.length)
    (hcheck : CheckedType env [] T)
    (mot : ∀ c, c < K → ∃ A, g.motiveTy (genClsOf rd c) (genMotPos g (genClsOf rd c)) = some A ∧
      g.pre[genMotPos g (genClsOf rd c)]? = some A)
    (hWT : WellDenotedTy M φ σ₀ ρ₀ T)
    {c j : Nat} (R : GenRuleRun g rd K c j) :
    ∀ xs : List V, FitsS (openTele M φ ρ₀ σ₀ 0 g.pre) xs → ∀ fs : List V,
    FitsS (evalTele M φ (setFs σ₀ 0 xs) (genCtorAt g rd c j).nF ρ₀ (genCtorAt g rd c j).tyD) fs →
    ∀ q ∈ genIhd M φ g rd xs c j fs, q.t < K ∧ ∀ bs, FitsS q.tele bs →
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
  have hlen : (genIhd M φ g rd xs c j fs).length = (genCtorAt g rd c j).recs.length := by
    simp [genIhd]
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
  have ⟨hty, harity⟩ := genIhTy_graded hwf hW hI hg hT hmot0 hcheck hWT hslot R.mem rfl R.find hrule
    xs fs hxs hfs l qq fvs ws bs idx res hqq hop hws hparts
  have ⟨hsp, hne⟩ := genIh_spine hxl hfvsk hq1 hwq hmq hparts hty as has
  have ⟨A, hA, hpre⟩ := mot _ hlt
  rw [hcl] at hA hpre
  refine ⟨?_, hsp, hne⟩
  rw [List.length_map, genCi, hcl]
  exact harity A hA hpre

end ConLeche.Model
