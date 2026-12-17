module

public import ConLeche.Model.Inductives.SupportPi
public import ConLeche.Model.Inductives.Arguments
import ConLeche.Semantics.EvalGen
import ConLeche.Verify.Shift
import ConLeche.Model.Rules.OpenKit

@[expose] public section

namespace ConLeche.Model.IndSig

section
open Sem SetModel SetTheory Tower

universe w
variable {V : Type w} [SetTheory V] {E : Env} {M : Name → List Nat → V} {ψ : Name → Nat}
  {u n j d : Nat} {ctx : NestCtx} {prog : List NestHole} {ts : List PosTree}
  {e res : Expr} {ks : List NestFieldKind} {nds : List Expr} {σ τ : Nat → V}

theorem evalAway {lo hi : Nat} {ns : List Name} (h : e.nestOcc ns lo hi = false)
    (eq : ∀ i, ¬ (lo ≤ i ∧ i < hi) → σ i = τ i) (ρ : BVarIdx → V) :
    eval M ψ σ ρ e = eval M ψ τ ρ e := by
  induction e generalizing ρ with
  | fvar i ty =>
    rw [eval_fvar, eval_fvar, eq i (by simpa [Expr.nestOcc] using h)]
  | lit l => cases l <;> rfl
  | _ =>
    simp_all [Expr.nestOcc, eval_app, eval_letE, eval_lam, eval_forallE, eval_proj,
      eval_const, eval_sort, eval_bvar]

theorem walkArgs (tele : PosD (pureOps .verified) E ctx (.tele prog d n j e ks nds res) ts)
    (sc : Expr.WScoped (d + j) e) (fs : List V) (len : fs.length = n) :
    res.getAppArgs.map (eval M ψ (setFs σ (d + j) fs) ρ₀) =
      (piBody n e).getAppArgs.map (eval M ψ σ (pushList fs ρ₀)) := by
  induction n generalizing j e ks nds ts fs σ with
  | zero =>
    cases tele
    rw [List.length_eq_zero_iff.mp len]
    rfl
  | succ n ih =>
    cases tele with
    | @teleCons _ _ _ _ a b _ _ _ _ _ _ _ _ tail =>
      cases fs with
      | nil => exact nomatch len
      | cons x xs =>
        simp only [Expr.WScoped] at sc
        have sh := stripPis_isSome_of_inst_fvar _ _ _ (walkLength tail).2
        rw [setFs_cons, Nat.add_assoc d j 1,
          ih tail (Expr.WScoped.instantiate1 sc.1 0 sc.2) xs (Nat.succ.inj len),
          bodyArgs a x sc.2.fvarsBelow sh 0 xs (Nat.succ.inj len), instE_zero]
        rfl

theorem walkTarget (tele : PosD (pureOps .verified) E ctx (.tele prog d n 0 e ks nds res) ts)
    (sc : Expr.WScoped d e)
    (free : res.getAppArgs.all (fun x => !x.nestOcc ctx.names ctx.nP d) = true)
    (ag : ∀ i, ¬ (ctx.nP ≤ i ∧ i < d) → σ i = τ i) (fs : List V) (len : fs.length = n) :
    (piBody n e).getAppArgs.map (eval M ψ σ (pushList fs ρ₀)) =
      (piBody n e).getAppArgs.map (eval M ψ τ (pushList fs ρ₀)) := by
  rw [← walkArgs tele sc fs len, ← walkArgs tele sc fs len]
  simp only [Nat.add_zero]
  refine List.map_congr_left fun x hx => evalAway (ns := ctx.names) (lo := ctx.nP) (hi := d)
    (by simpa using List.all_eq_true.mp free x hx) ?_ _
  intro i hi
  by_cases left : i < d
  · rw [setFs_lt _ left, setFs_lt _ left, ag i hi]
  by_cases right : d + fs.length ≤ i
  · rw [setFs_ge _ right, setFs_ge _ right, ag i hi]
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt left)
  rw [setFs_at _ (by omega), setFs_at _ (by omega)]

end

section
open Sem SetModel SetTheory Tower

universe w
variable {V : Type w} [SetTheory V] {M : Name → List Nat → V} {ψ : Name → Nat}
  {u n i : Nat} {ctx : NestCtx} {prog : List NestHole} {R : SupportFrames V} {e : Expr}
  {σ : Nat → V} {fs : List V}

theorem slotSmall {ρ : BVarIdx → V} (strip : (e.stripPis n).isSome = true) (hi : i < n)
    (bound : TeleIn u (evalTele M ψ σ n ρ e)) (fit : FitsS (evalTele M ψ σ i ρ e) fs) :
    eval M ψ σ (pushList fs ρ) (piDom i e) ∈ˢ univ u := by
  induction n generalizing i e ρ fs with
  | zero => omega
  | succ n ih =>
    obtain ⟨a, b, rfl, sh⟩ := stripPis_succ strip
    cases i with
    | zero =>
      rw [List.length_eq_zero_iff.mp fit.length_eq]
      exact bound.1
    | succ i =>
      cases fs with
      | nil => exact fit.elim
      | cons x xs =>
        exact ih (e := b) (ρ := push x ρ) (fs := xs) (i := i) sh
          (Nat.lt_of_succ_lt_succ hi) (bound.2 x fit.1) fit.2

theorem slotNext (strip : (e.stripPis n).isSome = true) (hi : i < n)
    {pre : List V} (fit : FitsS (evalTele M ψ σ i ρ₀ e) pre) {x : V}
    (mem : x ∈ˢ eval M ψ σ (pushList pre ρ₀) (piDom i e)) :
    FitsS (evalTele M ψ σ (i + 1) ρ₀ e) (pre ++ [x]) := by
  refine appendFit (Rules.stripPis_mono strip (by omega)) fit ?_
  have ⟨_, eq⟩ := Rules.piBody_forallE i (Rules.stripPis_mono strip hi)
  rw [eq]
  exact ⟨mem, trivial⟩

theorem collect (A D : Nat → List V → List V → V) (ord : Nat → Bool)
    (len : fs.length = n)
    (slot : ∀ i, i < n → ∀ pre, TAgr ord (fs.take i) pre →
      SmallAt u (A i pre []) ∧
      (ord i = true → SmallAt u (D i pre []) ∧ fs.getD i empty ∈ˢ D i pre []) ∧
      ∃ (B : V) (g : V → Occ V), B ⊆ˢ A i pre [] ∧
        (∀ b, b ∈ˢ B → SupportAdm ctx prog (g b) ∧ supportHolds σ (g b)) ∧
        ∀ τ, R σ τ → (∀ b, b ∈ˢ B → supportHolds τ (g b)) →
          FitsS (evalTele M ψ τ i ρ₀ e) (fs.take i) →
          FitsS (evalTele M ψ τ (i + 1) ρ₀ e) (fs.take (i + 1))) :
    ∃ (B : V) (g : V → Occ V), B ⊆ˢ teleBound u ord A D [] 0 n [] ∧
      (∀ b, b ∈ˢ B → SupportAdm ctx prog (g b) ∧ supportHolds σ (g b)) ∧
      ∀ τ, R σ τ → (∀ b, b ∈ˢ B → supportHolds τ (g b)) →
        FitsS (evalTele M ψ τ n ρ₀ e) fs := by
  classical
  suffices ∀ k i, i + k = n → ∀ pre, TAgr ord (fs.take i) pre →
      ∃ (B : V) (g : V → Occ V), B ⊆ˢ teleBound u ord A D [] i k pre ∧
        (∀ b, b ∈ˢ B → SupportAdm ctx prog (g b) ∧ supportHolds σ (g b)) ∧
        ∀ τ, R σ τ → (∀ b, b ∈ˢ B → supportHolds τ (g b)) →
          FitsS (evalTele M ψ τ i ρ₀ e) (fs.take i) → FitsS (evalTele M ψ τ n ρ₀ e) fs by
    have ⟨B, g, sub, ok, all⟩ := this n 0 (Nat.zero_add _) [] ⟨by simp, by simp⟩
    exact ⟨B, g, sub, ok, fun τ h held => all τ h held trivial⟩
  intro k
  induction k with
  | zero =>
    intro i eq pre _
    rw [show i = n by omega, ← len, List.take_length]
    exact ⟨empty, fun _ => (0, [], empty), fun b hb => (not_mem_empty b hb).elim,
      fun b hb => (not_mem_empty b hb).elim, fun _ _ _ fit => fit⟩
  | succ k ih =>
    intro i eq pre ag
    have ⟨small, dom, B, g, sub, ok, lift⟩ := slot i (by omega) pre ag
    let x := if ord i then fs.getD i empty else empty
    have step : fs.take (i + 1) = fs.take i ++ [fs.getD i empty] := by
      have lt : i < fs.length := by omega
      rw [List.take_add_one, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt]
      rfl
    have next : TAgr ord (fs.take (i + 1)) (pre ++ [x]) := by
      rw [step]
      exact ag.snoc fun h => by
        rw [List.length_take, Nat.min_eq_left (by omega)] at h
        simp [x, h]
    have ⟨C, f, subset, valid, rest⟩ := ih (i + 1) (by omega) _ next
    refine ⟨tagUnion B C, fun p => if sfst p = empty then g (ssnd p) else f (ssnd p), ?_, ?_, ?_⟩
    · intro p hp
      unfold teleBound
      rcases mem_binUnion.mp hp with left | right
      · obtain ⟨b, hb, rfl⟩ := mem_image.mp left
        exact kpair_empty_mem_tagUnion (by rw [smallGuard_eq small]; exact sub b hb)
      obtain ⟨b, hb, rfl⟩ := mem_image.mp right
      apply kpair_unit_mem_tagUnion
      split
      · rename_i ho
        refine mem_sUnion.mpr ⟨_, mem_image.mpr ⟨x, ?_, rfl⟩, subset b hb⟩
        rw [smallGuard_eq (dom ho).1, show x = fs.getD i empty by simp [x, ho]]
        exact (dom ho).2
      · rename_i ho
        simpa [x, ho] using subset b hb
    · intro p hp
      rcases mem_binUnion.mp hp with left | right
      · obtain ⟨b, hb, rfl⟩ := mem_image.mp left
        simpa [sfst_kpair, ssnd_kpair] using ok b hb
      obtain ⟨b, hb, rfl⟩ := mem_image.mp right
      simpa [sfst_kpair, ssnd_kpair, unitSet_ne_empty] using valid b hb
    intro τ h held fit
    refine rest τ h (fun b hb => ?_) (lift τ h (fun b hb => ?_) fit)
    · simpa [sfst_kpair, ssnd_kpair, unitSet_ne_empty] using
        held (kpair unitSet b) (kpair_unit_mem_tagUnion hb)
    simpa [sfst_kpair, ssnd_kpair] using held (kpair empty b) (kpair_empty_mem_tagUnion hb)

end
end ConLeche.Model.IndSig
