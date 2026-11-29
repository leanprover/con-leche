module

public import ConLeche.Verify.Inductives.ClassGenReadFacts
public import ConLeche.Verify.Inductives.ClassGenSyntax
public import ConLeche.Kernel.Inductives.IotaEq
import ConLeche.Verify.Inductives.DirectGen
import ConLeche.Verify.Denote.TeleOpen
import ConLeche.Verify.Subst
import ConLeche.Verify.Denote.IndFrame
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.Rules.InferBridge

public section

/-!
# A recursor type's motive level, syntactically (task NOTERM, sub-lane S; from the old
`Model/Inductives/StreamRecsSem.lean`)

A recursor type's conclusion after its major applies a rule-prefix binder (`motiveLevel?`) whose
type ends in `Sort u`; if the type infers at the empty context, its opened conclusion infers to
`Sort u` (`storedMotive_sort`).  Model-free.
-/

namespace ConLeche.Verify
open ConLeche (CheckMode Env Expr Name Level ConstantInfo ConstantVal RecRule)

/-! ## The stored type's motive level

The stored type's conclusion after the major applies a binder of its rule prefix
(`motiveLevel?`) whose type ends in `Sort u`.  Its inference (`recTyCheck`) types that
conclusion: the head's opened variable carries its domain, so the conclusion infers to
`Sort u` — whatever the stored binders hold, the conclusion is a type of that universe. -/

/-- A type whose `piResult` is a sort ends in it after its `∀`-binders. -/
theorem endsInSort_of_piResult {u : Level} :
    ∀ (e : Expr), e.piResult = .sort u → ∃ j, ConLeche.EndsInSort j u e
  | .forallE _ b, h => by
    obtain ⟨j, hj⟩ := endsInSort_of_piResult b (by simpa only [Expr.piResult] using h)
    exact ⟨j + 1, hj⟩
  | .sort v, h => ⟨0, by simpa only [Expr.piResult, ConLeche.EndsInSort] using h⟩
  | .bvar _, h | .fvar _ _, h | .const _ _, h | .app _ _, h | .lam _ _, h | .letE _ _ _, h
  | .lit _, h | .proj _ _ _, h => by simp [Expr.piResult] at h

/-- **An opened binder keeps its domain's shape**: the `p`-th variable of an opening is
annotated with a type ending in `Sort u` after `j` binders when the stripped domain is. -/
theorem openPis_dom_endsInSort {u : Level} {j : Nat} :
    ∀ (n : Nat) {e : Expr} {d : Nat} {fvs : List Expr} {o : Expr} {bs : List Expr} {b : Expr},
      openPisAtFvars n e d = some (fvs, o) → e.stripPis n = some (bs, b) →
      ∀ p, p < n → ConLeche.EndsInSort j u (bs.getD p default) →
      ∃ ty, fvs[p]? = some (.fvar (d + p) ty) ∧ ConLeche.EndsInSort j u ty
  | 0, _, _, _, _, _, _, _, _, _, hp, _ => absurd hp (Nat.not_lt_zero _)
  | n + 1, e, d, fvs, o, bs, b, hop, hst, p, hp, hE => by
    match e, hop, hst with
    | .forallE dom body, hop, hst =>
      simp only [openPisAtFvars] at hop
      split at hop
      · next fvs' o' hop' =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hop
        obtain ⟨rfl, rfl⟩ := hop
        simp only [Expr.stripPis, Option.map_eq_some_iff] at hst
        obtain ⟨⟨bs', b'⟩, hst', heq⟩ := hst
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        cases p with
        | zero => exact ⟨dom, by simp, by simpa using hE⟩
        | succ p =>
          have hsome := Expr.stripPis_instantiate1_isSome (v := .fvar d dom) n (e := body) 0
            (by rw [hst']; rfl)
          obtain ⟨⟨bs'', b''⟩, hst''⟩ := Option.isSome_iff_exists.mp hsome
          obtain ⟨-, hbs⟩ := Expr.stripPis_instantiate1_eq (v := .fvar d dom) n 0 hst' hst''
          have hl' : bs'.length = n := Expr.stripPis_length n hst'
          have hl'' : bs''.length = n := Expr.stripPis_length n hst''
          obtain ⟨x, hx⟩ : ∃ x, bs'[p]? = some x :=
            ⟨bs'[p]'(by omega), List.getElem?_eq_getElem (by omega)⟩
          obtain ⟨x', hx'⟩ : ∃ x', bs''[p]? = some x' :=
            ⟨bs''[p]'(by omega), List.getElem?_eq_getElem (by omega)⟩
          have hxx := hbs p x x' hx hx'
          have hEx : ConLeche.EndsInSort j u x := by
            simpa [List.getD, hx] using hE
          have hEx' : ConLeche.EndsInSort j u (bs''.getD p default) := by
            rw [List.getD, hx', Option.getD_some, hxx]
            exact ConLeche.EndsInSort.instantiate1' j _ hEx
          obtain ⟨ty, h1, h2⟩ := openPis_dom_endsInSort n hop' hst'' p (by omega) hEx'
          exact ⟨ty, by rw [List.getElem?_cons_succ, h1, Nat.add_assoc, Nat.add_comm 1 p], h2⟩
      · exact nomatch hop

/-- **The stored conclusion infers to the motive's sort** (`motiveLevel?`): a type inferred
at the empty context, opened `n + 1` binders deep, whose conclusion applies a rule-prefix
binder of type `∀ …, Sort u`, has its opened conclusion inferred to `Sort u`. -/
theorem storedMotive_sort {envK : Env} {S st : Expr} {n rP : Nat}
    {fvs : List Expr} {o : Expr} {pre idx : List Expr} {rest body : Expr} {u : Level}
    (hinf : inferTypeCore .verified false envK 0 S = .ok st)
    (hop : openPisAtFvars (n + 1) S 0 = some (fvs, o)) (hrP : rP ≤ n)
    (hpre : S.stripPis rP = some (pre, rest))
    (hidx : rest.stripPis (n - rP + 1) = some (idx, body))
    (hml : ConLeche.motiveLevel? pre (n - rP) body = some u) :
    inferTypeCore .verified false envK (n + 1) o = .ok (.sort u) ∧
      ensureSortCore .verified false envK (n + 1) (.sort u) = .ok u := by
  have hall := ConLeche.stripPis_append rP hpre hidx
  rw [show rP + (n - rP + 1) = n + 1 by omega] at hall
  have ho := ConLeche.Verify.openPisAtFvars_instSeq (n + 1) hop hall
  rw [Nat.add_sub_cancel] at ho
  have hpl : pre.length = rP := Expr.stripPis_length rP hpre
  unfold ConLeche.motiveLevel? at hml
  split at hml
  · next k hk =>
    split at hml
    · next hcond =>
      split at hml
      · next v hv =>
        obtain rfl := Option.some.inj hml
        rw [hpl] at hcond hv
        have hp : rP - 1 - (k - (n - rP + 1)) = n - k := by omega
        rw [hp] at hv
        obtain ⟨j, hE⟩ := endsInSort_of_piResult _ hv
        have hE' : ConLeche.EndsInSort j v ((pre ++ idx).getD (n - k) default) := by
          rw [List.getD, List.getElem?_append_left (by omega), ← List.getD]; exact hE
        obtain ⟨ty, hty, hEty⟩ := openPis_dom_endsInSort (n + 1) hop hall (n - k) (by omega) hE'
        rw [Nat.zero_add] at hty
        have hfl : fvs.length = n + 1 := ConLeche.Verify.openPisAtFvars_length _ hop
        have hcl : ∀ a ∈ fvs, a.looseBVarsBounded 0 = true := by
          intro a ha
          obtain ⟨q, hq⟩ := List.getElem?_of_mem ha
          obtain ⟨t, rfl⟩ := ConLeche.openPisAtFvars_index _ _ _ hop q a hq
          rfl
        have hb := Expr.instSeq_bvar fvs n k hcl (by omega) (by omega)
        rw [hty] at hb
        have hhead : Expr.instSeq fvs n (.bvar k) = .fvar (n - k) ty := (Option.some.inj hb).symm
        rw [← Expr.mkAppN_getApp body, hk, Expr.instSeq_mkAppN, hhead] at ho
        generalize List.map (Expr.instSeq fvs n ·) body.getAppArgs = as' at ho
        subst ho
        obtain ⟨bt, w, hbt, hw⟩ := inferTypeCore_openPis_body n hop hinf
        rw [Nat.zero_add] at hbt hw
        obtain ⟨tf, htf⟩ := inferTypeCore_mkAppN_fn_inv as' hbt
        obtain ⟨-, rfl⟩ := ConLeche.Rules.inferTypeCore_fvar_inv htf
        have hlen := inferTypeCore_mkAppN_endsInSort_len as' htf hEty hbt
          (ConLeche.ensureSortCore_inv hw)
        rw [← hlen] at hEty
        obtain ⟨bsT, hbsT⟩ := ConLeche.EndsInSort.stripPis _ hEty
        obtain rfl := inferTypeCore_mkAppN_sort as' htf hbsT hbt
        obtain rfl := ensureSortCore_sort_eq hw
        exact ⟨hbt, hw⟩
      · exact nomatch hml
    · exact nomatch hml
  · exact nomatch hml


/-- **The motive's level, under a level instantiation**: the instantiated telescope's motive
level is the instantiated level of the uninstantiated one's. -/
theorem motiveLevel?_instantiateLevelParams (ks : List Name) (us : List Level)
    {pre : List Expr} {nIdx : Nat} {body : Expr} {u : Level}
    (h : ConLeche.motiveLevel? (pre.map (·.instantiateLevelParams ks us)) nIdx
      (body.instantiateLevelParams ks us) = some u) :
    ∃ u₀, ConLeche.motiveLevel? pre nIdx body = some u₀ ∧ u = Level.subst ks us u₀ := by
  unfold ConLeche.motiveLevel? at h ⊢
  rw [Expr.getAppFn_instantiateLevelParams] at h
  cases hb : body.getAppFn with
  | bvar k =>
    rw [hb] at h
    simp only [Expr.instantiateLevelParams, List.length_map] at h ⊢
    split at h
    · rename_i hk
      rw [ite_eq_left hk]
      have hlt : pre.length - 1 - (k - (nIdx + 1)) < pre.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt,
        Option.map_some, Option.getD_some, Expr.piResult_instantiateLevelParams] at h
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      cases hp : pre[pre.length - 1 - (k - (nIdx + 1))].piResult with
      | sort u₀ =>
        rw [hp] at h
        simp only [Expr.instantiateLevelParams, Option.some.injEq] at h
        exact ⟨u₀, rfl, h.symm⟩
      | _ => rw [hp] at h; simp [Expr.instantiateLevelParams] at h
    · exact nomatch h
  | _ => rw [hb] at h; simp [Expr.instantiateLevelParams] at h

end ConLeche.Verify
