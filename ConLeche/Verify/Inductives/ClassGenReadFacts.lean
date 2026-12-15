module

public import ConLeche.Verify.Inductives.ClassGenScope
public import ConLeche.Verify.Inductives.ClassGenSyntax
import ConLeche.Verify.IndFrame
import ConLeche.Verify.InferLemmas

public section

/-!
# The generated recursor type's syntax facts (model-free)

The model-free half of `Model/Inductives/ClassGenRead.lean` (whose reading half went with the
`Term` semantics, task NOTERM): erasure-equal spines, a closed telescope's sort ending, the
motive slots' count, a motive type's sort ending, a spine's head leaves, `fvIdx`.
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

end Infer

end ConLeche
