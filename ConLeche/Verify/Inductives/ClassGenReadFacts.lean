module

public import ConLeche.Verify.Inductives.ClassGenScope
public import ConLeche.Verify.Inductives.ClassGenSyntax
public import ConLeche.Verify.Denote.ErasedEq
import ConLeche.Verify.Leaves
import ConLeche.Verify.Denote.IndFrame
import ConLeche.Verify.Extend.Inversions
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.BinderLoop
import ConLeche.Verify.ExceptBind

public section

/-!
# The generated recursor type's syntax facts (model-free)

The model-free half of `Model/Inductives/ClassGenRead.lean` (whose reading half went with the
`Term` semantics, task NOTERM): erasure-equal spines, a closed telescope's sort ending, the
motive slots' count, a motive type's sort ending, a spine's head leaves, `fvIdx`; and from `StructFrameKit.lean`
an inference peeled along an opened telescope (`inferTypeCore_openPis_body`).  (The copies
in `ClassGenRead.lean` and `StructFrameKit.lean` are their owners' to delete when it is ported.)
-/

namespace ConLeche
open ConLeche.Verify


/-- An expression erasure-equal to an application spine is one. -/
theorem erasedEq_mkAppN_inv :
    ∀ (as : List Expr) {e f : Expr}, Expr.ErasedEq e (Expr.mkAppN f as) →
      ∃ f' as', e = Expr.mkAppN f' as' ∧ Expr.ErasedEq f' f ∧ as'.length = as.length
  | [], e, f, he => ⟨e, [], rfl, he, rfl⟩
  | a :: as, e, f, he => by
    obtain ⟨g, as', rfl, hg, hl⟩ := erasedEq_mkAppN_inv as (f := .app f a) he
    match g, hg with
    | .app f' a', hg => exact ⟨f', a' :: as', rfl, hg.1, by simp [hl]⟩

theorem EndsInSort.closeTelescope {u : Level} {m : Nat} {B : Expr} (hB : EndsInSort m u B) :
    ∀ (nds : List Expr) (i : Nat),
      EndsInSort (nds.length + m) u (closeTelescope nds i B)
  | [], _ => by simpa [ConLeche.closeTelescope] using hB
  | dom :: nds, i => by
    rw [show (List.length (dom :: nds)) + m = (nds.length + m) + 1 by simp; omega]
    exact EndsInSort.abstract1 _ 0 (EndsInSort.closeTelescope hB nds (i + 1))

/-! ## The inference, peeled to the conclusion -/

/-! ## The motive's slot -/

/-- The `c`-th element of a filtered range is preceded by exactly `c`
hits. -/
theorem filter_range_getElem_count {p : Nat → Bool} {n c s : Nat}
    (h : ((List.range n).filter p)[c]? = some s) :
    ((List.range s).filter p).length = c ∧ s < n ∧ p s = true := by
  have hm := List.mem_of_getElem? h
  simp only [List.mem_filter, List.mem_range] at hm
  obtain ⟨hs, hps⟩ := hm
  refine ⟨?_, hs, hps⟩
  have hsplit : List.range n = List.range s ++ (List.range (n - s)).map (s + ·) := by
    rw [← List.range_add]; congr 1; omega
  have hfilt : (List.range n).filter p
      = (List.range s).filter p ++ s :: ((List.range (n - s - 1)).map
          (fun x => s + (x + 1))).filter p := by
    rw [hsplit, List.filter_append]
    congr 1
    rw [show n - s = (n - s - 1) + 1 by omega, List.range_succ_eq_map, List.map_cons,
      List.map_map, List.filter_cons]
    simp only [Nat.add_zero, hps, ite_true]
    rfl
  have hnd : ((List.range n).filter p).Nodup := List.nodup_range.filter _
  rw [hfilt] at h hnd
  have h2 : ((List.range s).filter p ++ s :: ((List.range (n - s - 1)).map
      (fun x => s + (x + 1))).filter p)[((List.range s).filter p).length]? = some s := by
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  have hlt : c < ((List.range s).filter p ++ s :: ((List.range (n - s - 1)).map
      (fun x => s + (x + 1))).filter p).length := (List.getElem?_eq_some_iff.mp h).1
  exact ((List.Nodup.getElem?_inj hlt hnd).mp (by rw [h, h2])).symm

/-- The motive slots before a class's motive are the classes before it. -/
theorem motiveSlot_count {slots : List ConLeche.ClassSlot} {c s : Nat}
    (h : ConLeche.ClassRead.motiveSlot ⟨slots, []⟩ c = some s) :
    ConLeche.ClassGen.motiveCount slots s = c ∧
    ∃ key, slots[s]? = some (.motive key) := by
  unfold ConLeche.ClassRead.motiveSlot at h
  simp only at h
  obtain ⟨hc, hs, hps⟩ := filter_range_getElem_count h
  refine ⟨?_, ?_⟩
  · rw [← hc, ConLeche.ClassGen.motiveCount]
    congr 1
    refine List.filter_congr fun x hx => ?_
    rw [List.mem_range] at hx
    have hxl : x < slots.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hxl, Option.getD_some]
    cases slots[x] <;> rfl
  · cases hsl : slots[s]? with
    | none => rw [hsl] at hps; exact nomatch hps
    | some sl =>
      rw [hsl] at hps
      cases sl with
      | motive key => exact ⟨key, rfl⟩
      | minor _ _ _ => exact nomatch hps

/-- A motive's type is `∀ ı⃗ (t : I D⃗ ı⃗), Sort elim`. -/
theorem ClassGen.motiveTy_endsInSort {g : ClassGen} {c d : Nat} {T : Expr}
    (h : g.motiveTy c d = some T) :
    EndsInSort ((g.cls.getD c default).nIdx + 1) g.elim T := by
  unfold ClassGen.motiveTy at h
  obtain ⟨⟨ifs, maj⟩, hmaj, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [Option.pure_def, Option.some.injEq] at h
  subst h
  obtain ⟨ty0, body0, hty0, hop, hmj⟩ := ConLeche.ClassGen.major_inv hmaj
  have hl := ConLeche.Verify.openPisAtFvars_length _ hop
  have := EndsInSort.closeTelescope (m := 1) (u := g.elim) (B := .forallE maj (.sort g.elim))
    rfl (ifs.map classBinder) d
  rwa [List.length_map, hl] at this

/-- An application spine's head is one of its leaves' owners. -/
theorem fvarLeaves_mkAppN_head {i : Nat} {T : Expr} :
    ∀ (as : List Expr) {f : Expr}, (i, T) ∈ f.fvarLeaves →
      (i, T) ∈ (Expr.mkAppN f as).fvarLeaves
  | [], _, h => h
  | a :: as, f, h => fvarLeaves_mkAppN_head as (f := .app f a)
      (by simp only [Expr.fvarLeaves, List.mem_append]; exact Or.inl h)


/-- The index of a variable (`0` off variables). -/
@[expose] def fvIdx : Expr → Nat
  | .fvar i _ => i
  | _ => 0

/-! ## Inference peeled along a telescope (from `StructFrameKit.lean`) -/

section Infer

open ConLeche (CheckMode Env Expr Name Level ConstantInfo ConstantVal
  inferTypeCore ensureSortCore whnf openPisAtFvars)

variable {mode : CheckMode}

/-! ## Leaf clauses of the inference, inverted -/

theorem whnf_sort_eq {env : Env} {d : Nat} {u : Level} {e' : Expr}
    (h : whnf mode false env d (.sort u) = .ok e') : e' = .sort u := by
  rw [ConLeche.whnf_sort] at h
  exact (Except.ok.inj h).symm

theorem ensureSortCore_sort_eq {env : Env} {d : Nat} {u v : Level}
    (h : ensureSortCore mode false env d (.sort u) = .ok v) : v = u :=
  Expr.sort.inj (whnf_sort_eq (ConLeche.ensureSortCore_inv h))

theorem inferTypeCore_sort_inv {env : Env} {d : Nat} {u : Level} {t : Expr}
    (h : inferTypeCore mode false env d (.sort u) = .ok t) :
    t = .sort (.succ u) := by
  rw [ConLeche.inferTypeCore_unfold] at h
  simp only [ConLeche.inferBody, pure, Except.pure] at h
  exact (Except.ok.inj h).symm

/-- A run on an application spine carries a run on its head. -/
theorem inferTypeCore_mkAppN_fn_inv {env : Env} {d : Nat} :
    ∀ (as : List Expr) {f t : Expr},
      inferTypeCore mode false env d (Expr.mkAppN f as) = .ok t →
      ∃ tf, inferTypeCore mode false env d f = .ok tf
  | [], _, t, h => ⟨t, h⟩
  | a :: as, f, t, h => by
    obtain ⟨tfa, hfa⟩ := inferTypeCore_mkAppN_fn_inv as (f := .app f a) h
    obtain ⟨tf, _, _, hf, -⟩ := ConLeche.inferTypeCore_app_inv' hfa
    exact ⟨tf, hf⟩

/-- **A spine into a sort**: applying a head whose type is a
Π-telescope of the spine's length ending in `Sort s` types at
`Sort s` — the sort carries no bound variables, so the per-argument
instantiations leave it alone. -/
theorem inferTypeCore_mkAppN_sort {env : Env} {d : Nat} :
    ∀ (as : List Expr) {f ty : Expr} {bs : List Expr}
      {s : Level} {t : Expr},
      inferTypeCore mode false env d f = .ok ty →
      ty.stripPis as.length = some (bs, .sort s) →
      inferTypeCore mode false env d (Expr.mkAppN f as) = .ok t →
      t = .sort s
  | [], f, ty, bs, s, t, hf, hst, h => by
    obtain rfl : ty = t := Except.ok.inj (hf.symm.trans h)
    simp only [List.length_nil, Expr.stripPis, Option.some.injEq,
      Prod.mk.injEq] at hst
    exact hst.2
  | a :: as, f, ty, bs, s, t, hf, hst, h => by
    obtain ⟨dom, body, rfl⟩ :
        ∃ dom body, ty = .forallE dom body := by
      cases ty <;> first
        | exact ⟨_, _, rfl⟩
        | simp [Expr.stripPis] at hst
    obtain ⟨tfa, hfa⟩ := inferTypeCore_mkAppN_fn_inv as (f := .app f a) h
    obtain ⟨tf, ty', body', hf', hw, rfl, -⟩ :=
      ConLeche.inferTypeCore_app_inv' hfa
    obtain rfl : tf = .forallE dom body :=
      Except.ok.inj (hf'.symm.trans hf)
    obtain ⟨rfl, rfl⟩ := Expr.forallE.inj (ConLeche.whnf_forallE_eq hw)
    simp only [List.length_cons, Expr.stripPis, Option.map_eq_some_iff] at hst
    obtain ⟨⟨bs', body₀⟩, hst', heq⟩ := hst
    simp only [Prod.mk.injEq] at heq
    obtain ⟨-, rfl⟩ := heq
    have hsome := Expr.stripPis_instantiate1_isSome (v := a) as.length
      (e := body') 0 (by rw [hst']; rfl)
    obtain ⟨⟨bs'', body''⟩, hst''⟩ := Option.isSome_iff_exists.mp hsome
    obtain ⟨hb, -⟩ := Expr.stripPis_instantiate1_eq (v := a) as.length 0
      hst' hst''
    rw [Expr.instantiate1_sort] at hb
    subst hb
    exact inferTypeCore_mkAppN_sort as hfa hst'' h

/-- **An application spine inferred to a sort applies a head whose type
ends in a sort after `m` binders to exactly `m` arguments.** -/
theorem inferTypeCore_mkAppN_endsInSort_len {envK : Env} {d : Nat} {s : Level} :
    ∀ (as : List Expr) {f T t : Expr} {m : Nat} {u : Level},
      inferTypeCore .verified false envK d f = .ok T → ConLeche.EndsInSort m s T →
      inferTypeCore .verified false envK d (Expr.mkAppN f as) = .ok t →
      whnf .verified false envK d t = .ok (.sort u) → as.length = m
  | [], f, T, t, m, u, hf, hT, h, hw => by
    have hTt : T = t := Except.ok.inj (hf.symm.trans h)
    rw [← hTt] at hw
    cases m with
    | zero => rfl
    | succ m =>
      match T, hT, hw with
      | .forallE A b, _, hw =>
        have := ConLeche.whnf_forallE_eq hw
        exact nomatch this
  | a :: as, f, T, t, m, u, hf, hT, h, hw => by
    obtain ⟨tfa, hfa⟩ := inferTypeCore_mkAppN_fn_inv as (f := .app f a) h
    obtain ⟨tf, ty', body', hf', hwf, rfl, -⟩ := ConLeche.inferTypeCore_app_inv' hfa
    have hTf : tf = T := Except.ok.inj (hf'.symm.trans hf)
    rw [hTf] at hwf
    cases m with
    | zero =>
      simp only [ConLeche.EndsInSort] at hT
      subst hT
      have := whnf_sort_eq hwf
      exact nomatch this
    | succ m =>
      match T, hT, hwf with
      | .forallE A b, hT, hwf =>
        obtain ⟨rfl, rfl⟩ : A = ty' ∧ b = body' := by
          have := ConLeche.whnf_forallE_eq hwf
          injection this with h1 h2
          exact ⟨h1.symm, h2.symm⟩
        have := inferTypeCore_mkAppN_endsInSort_len as (f := .app f a) hfa
          (ConLeche.EndsInSort.instantiate1' m 0 hT) h hw
        simp [this]

/-- **One ∀ binder of a successful inference, peeled.**  The ∀ clause's
own witnesses: the codomain's sort `v` and
the node's own sort. -/
theorem inferTypeCore_forallE_peel {envK : Env}
    {d : Nat} {ty bd s : Expr}
    (h : ConLeche.inferTypeCore .verified false envK d (.forallE ty bd) = .ok s) :
    ∃ (udom v : Level) (bt₁ : Expr),
      ConLeche.inferTypeCore .verified false envK (d + 1) (bd.instantiate1 (.fvar d ty)) =
        .ok bt₁ ∧
      ConLeche.ensureSortCore .verified false envK (d + 1) bt₁ = .ok v ∧
      s = .sort (.imax udom v) := by
  rw [ConLeche.inferTypeCore_forallE_eq] at h
  obtain ⟨tty, htty, h⟩ := exceptBind_ok h
  obtain ⟨w0, hw0, h⟩ := exceptBind_ok h
  clear htty hw0
  cases w0 with
  | sort udom =>
    obtain ⟨bt₁, hbt₁, h⟩ := exceptBind_ok h
    obtain ⟨v, hv, h⟩ := exceptBind_ok h
    refine ⟨udom, v, bt₁, hbt₁, hv, ?_⟩
    simpa [pure, Except.pure] using h.symm
  | _ => simp [throw, throwThe, MonadExceptOf.throw] at h

/-- **A successful inference of a telescope infers its opened body**, and
sorts it. -/
theorem inferTypeCore_openPis_body {envK : Env} :
    ∀ (n : Nat) {d : Nat} {e s : Expr} {fvs : List Expr} {o : Expr},
      openPisAtFvars (n + 1) e d = some (fvs, o) →
      ConLeche.inferTypeCore .verified false envK d e = .ok s →
      ∃ bt u, ConLeche.inferTypeCore .verified false envK (d + (n + 1)) o = .ok bt ∧
        ConLeche.ensureSortCore .verified false envK (d + (n + 1)) bt = .ok u
  | n, d, e, s, fvs, o, hop, hinf => by
    match e, hop with
    | .forallE ty bd, hop =>
      simp only [openPisAtFvars] at hop
      split at hop
      · next fvs' o' hop' =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hop
        obtain ⟨-, rfl⟩ := hop
        obtain ⟨udom, v, bt₁, hbt₁, hv, -⟩ := inferTypeCore_forallE_peel hinf
        cases n with
        | zero =>
          simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at hop'
          obtain ⟨-, rfl⟩ := hop'
          exact ⟨bt₁, v, hbt₁, hv⟩
        | succ n =>
          obtain ⟨bt, u, hbt, hu⟩ := inferTypeCore_openPis_body n hop' hbt₁
          refine ⟨bt, u, ?_, ?_⟩
          · rw [show d + (n + 1 + 1) = d + 1 + (n + 1) by omega]
            exact hbt
          · rw [show d + (n + 1 + 1) = d + 1 + (n + 1) by omega]
            exact hu
      · exact nomatch hop
    | .bvar _, hop | .fvar _ _, hop | .sort _, hop | .const _ _, hop | .app _ _, hop
    | .lam _ _, hop | .letE _ _ _, hop | .lit _, hop | .proj _ _ _, hop =>
      simp [openPisAtFvars] at hop

end Infer

end ConLeche
