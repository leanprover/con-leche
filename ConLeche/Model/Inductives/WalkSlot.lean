module

public import ConLeche.Model.Inductives.WalkBound
import ConLeche.Verify.Shift
import ConLeche.Semantics.EvalGen

public section

namespace ConLeche.Model.IndSig
open Sem SetModel SetTheory Tower

universe w
variable {V : Type w} [SetTheory V] {E : Env} {M : Name → List Nat → V} {ψ : Name → Nat}
  {n i d : Nat} {ctx : NestCtx} {prog : List NestHole} {ts : List PosTree}
  {a e : Expr} {k : NestFieldKind} {ks : List NestFieldKind} {σ τ : Nat → V}

theorem occLt {j : Nat} (sc : Expr.WScoped d e) (occ : e.nestOcc [] j (j + 1) = true) :
    j < d := by
  induction e <;> simp_all [Expr.WScoped, Expr.nestOcc] <;> grind

theorem evalAtOcc (eq : ∀ i, e.nestOcc [] i (i + 1) = true → σ i = τ i) (ρ : BVarIdx → V) :
    eval M ψ σ ρ e = eval M ψ τ ρ e := by
  induction e generalizing ρ with
  | fvar i => rw [eval_fvar, eval_fvar, eq i (by simp [Expr.nestOcc])]
  | lit l => cases l <;> rfl
  | app _ _ f x =>
    rw [eval_app, eval_app, f (fun i h => eq i (by simp [Expr.nestOcc, h])),
      x (fun i h => eq i (by simp [Expr.nestOcc, h]))]
  | lam _ _ f x | forallE _ _ f x =>
    simp only [eval_lam, eval_forallE, f (fun i h => eq i (by simp [Expr.nestOcc, h])),
      x (fun i h => eq i (by simp [Expr.nestOcc, h]))]
  | letE _ _ _ _ v b =>
    rw [eval_letE, eval_letE, v (fun i h => eq i (by simp [Expr.nestOcc, h])),
      b (fun i h => eq i (by simp [Expr.nestOcc, h]))]
  | proj _ _ _ x => rw [eval_proj, eval_proj, x (fun i h => eq i (by simp [Expr.nestOcc, h]))]
  | _ => rfl

theorem closeFree {ns : List Name} {lo hi : Nat} {bs : List Expr}
    (args : ∀ b ∈ bs, Expr.nestOcc ns lo hi b = false)
    (h : e.nestOcc ns lo hi = false) : (closeTelescope bs d e).nestOcc ns lo hi = false := by
  have sub : ∀ {x : Expr}, x.nestOcc ns lo hi = false → ∀ i k, (x.abstract1 i k).nestOcc ns lo hi = false := by
    intro x hx i k
    induction x generalizing k with
    | fvar => simp only [Expr.abstract1]; split <;> simp_all [Expr.nestOcc]
    | _ => simp_all [Expr.abstract1, Expr.nestOcc]
  induction bs generalizing d with
  | nil => exact h
  | cons b bs ih =>
    simp only [closeTelescope, Expr.nestOcc, Bool.or_eq_false_iff]
    exact ⟨args b List.mem_cons_self, sub (ih (fun _ hb => args _ (.tail _ hb))) _ _⟩

theorem FieldRead.normal (h : FieldRead E M ψ ctx prog ts d a k e) :
    ScB d e ∧ (k = .ordinary → e.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false) ∧
    ∀ {σ}, FvarsOk M ψ σ a → WellDenotedTy M ψ σ ρ₀ a → eval M ψ σ ρ₀ e = eval M ψ σ ρ₀ a := by
  cases h with
  | @intro bs b free leaf binders fr read =>
    have sc : ∀ (i : Nat) x, bs[i]? = some x → ScB (d + i) x :=
      fun i x h => ⟨(binders i x h).1, (binders i x h).2.1⟩
    have body : ScB (d + bs.length) b := ⟨fr.1, fr.2.1⟩
    refine ⟨ScB.of_closeTelescope sc body, ?_, fun ok wd => ?_⟩
    · rintro rfl
      cases leaf with
      | ordinary h => exact closeFree free h
      | hole ne => exact (ne rfl).elim
    rw [eval_closeTelescope _ _ _ _ _ (closeOk_closeTelescope_of_scoped sc body), (read ok wd).1]

theorem ordinaryInv (free : e.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false) :
    InvOnF (SupportDepends ctx prog e) (fun σ => eval M ψ σ ρ₀ e) := by
  intro σ τ ag
  let μ := fun i => if i < ctx.nP ∨ ctx.hiAt prog.length ≤ i then σ i else τ i
  refine (evalAway free (τ := μ) (fun i hi => by simp [μ, show i < ctx.nP ∨ ctx.hiAt prog.length ≤ i
    by omega]) _).trans (evalAtOcc (fun i occ => ?_) _)
  unfold μ
  split
  · rename_i h
    exact ag i (h.imp_right (fun le => ⟨le, occ⟩))
  rfl

@[expose] noncomputable def paramPart (p : Nat) (σ : Nat → V) (l : Nat) := if l < p then σ l else empty

theorem prefixInv {res : Expr} {nds : List Expr} {fs pre : List V}
    (len : nds.length = n) (hi : i < n) (hd : nds[i]? = some e)
    (sc : ScB (ctx.hiAt prog.length + i) e)
    (u4 : ((List.range n).any fun j => ks.getD j .ordinary != .ordinary &&
      structUsedLater (closeTelescope nds (ctx.hiAt prog.length) res) 0 j) = false)
    (lf : fs.length = n) (agr : TAgr (fun l => ks.getD l .ordinary == .ordinary) (fs.take i) pre)
    {F : (Nat → V) → V} (inv : InvOnF (SupportDepends ctx prog e) F) :
    F (setFs σ (ctx.hiAt prog.length) (fs.take i)) =
      F (setFs (paramPart ctx.nP σ) (ctx.hiAt prog.length) pre) := by
  apply inv
  intro l hl
  rcases hl with low | ⟨high, occ⟩
  · have le : ctx.nP ≤ ctx.hiAt prog.length := by simp [NestCtx.hiAt]; omega
    rw [setFs_lt _ (Nat.lt_of_lt_of_le low le), setFs_lt _ (Nat.lt_of_lt_of_le low le)]
    simp [paramPart, low]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le high
  have hj := Nat.lt_of_add_lt_add_left (occLt sc.1 occ)
  have lt : j < (fs.take i).length := by rw [List.length_take]; omega
  rw [setFs_at _ lt, setFs_at _ (agr.1 ▸ lt)]
  apply agr.2 j lt
  simp only [List.getD_eq_getElem?_getD]
  cases h : ks[j]? with
  | none => simp
  | some k =>
    by_cases eq : k = .ordinary
    · simp [eq]
    rw [walkUnused len u4 hj h eq hd] at occ
    exact nomatch occ

end ConLeche.Model.IndSig
