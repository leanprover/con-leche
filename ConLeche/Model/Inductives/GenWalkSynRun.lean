module

public import ConLeche.Verify.Inductives.PosDeriv
public import ConLeche.Verify.EnvExt.Reads
import ConLeche.Verify.Abstract
import ConLeche.Verify.Shift
import ConLeche.Model.Inductives.NestPosOut

public section

/-!
# The root walk's field outputs, syntactically (task NOTERM, wave B, L5 Gen bulk, phase 4)

What the model-free field reading `GenWalkSynS` (`GenWalkBlkRun.lean`) reads off the positivity
derivation of a root telescope (`posD_teleOut`, from `posD_fieldOut`): each walked normal form
is bvar-closed, scoped at its depth and resolves where the field does (the walk's whnf keeping
the three, `hwb`/`hws`/`hwr`), and its kind fixes its shape (`FieldOut`): an ordinary field's
normal form names no member and no hole; a container's (`nested`) and a member hole's
(`recursive`/`reflexive`) is a closed telescope over a leaf headed by the container's constant,
resp. the member hole; a frame hole (`inProgress`) needs a frame.
-/

namespace ConLeche.Model

open ConLeche (Env Expr Name Level NestCtx NestHole NestFieldKind PosD PosJ PosTree CheckerOps
  CheckM closeTelescope)

/-- **What a field's walk gives** (see the module docstring), at depth `dep` under the frames
`prog`. -/
@[expose] def FieldOut (env : Env) (ctx : NestCtx) (prog : List NestHole) (dep : Nat)
    (k : NestFieldKind) (nd : Expr) : Prop :=
  nd.looseBVarsBounded 0 = true ∧ Expr.WScoped dep nd ∧ nd.constsResolve env = true ∧
  (k = .ordinary → nd.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false) ∧
  (∀ b, k = .nested b → ∃ (bs : List Expr) (w : Expr) (n : Name) (us : List Level),
    nd = closeTelescope bs dep w ∧ w.getAppFn = .const n us ∧ ctx.names.contains n = false ∧
    (∀ x ∈ bs, x.looseBVarsBounded 0 = true) ∧ w.looseBVarsBounded 0 = true) ∧
  (∀ t, (k = .recursive t ∨ k = .reflexive t) → ∃ (bs : List Expr) (w ty : Expr),
    nd = closeTelescope bs dep w ∧ w.getAppFn = .fvar (ctx.nP + t) ty ∧
    ctx.nP + t < ctx.hiAt 0 ∧
    (∀ x ∈ bs, x.looseBVarsBounded 0 = true) ∧ w.looseBVarsBounded 0 = true) ∧
  (k = .inProgress → prog ≠ [])

section Out

variable {ops : CheckerOps CheckM} {env : Env} {ctx : NestCtx}

/-- **A field's walk output** (`FieldOut`), from the walk's whnf keeping bvar-closedness,
scoping and resolution. -/
theorem posD_fieldOut
    (hwb : ∀ d e w, ops.whnf env d e = .ok w → e.looseBVarsBounded 0 = true →
      w.looseBVarsBounded 0 = true)
    (hws : ∀ d e w, ops.whnf env d e = .ok w → Expr.WScoped d e → Expr.WScoped d w)
    (hwr : ∀ d e w, ops.whnf env d e = .ok w → e.constsResolve env = true →
      w.constsResolve env = true) :
    ∀ {J : PosJ} {ts : List PosTree}, PosD ops env ctx J ts → match J with
      | .field prog dep _ e k nd => ctx.hiAt prog.length ≤ dep → e.looseBVarsBounded 0 = true →
        Expr.WScoped dep e → e.constsResolve env = true → FieldOut env ctx prog dep k nd
      | _ => True := by
  intro J ts h
  induction h with
  | @const prog dep kb e w hw hocc =>
    intro _ hb hw' hr
    unfold FieldOut
    have hwB := hwb _ _ _ hw hb
    have hwW := hws _ _ _ hw hw'
    have hwR := hwr _ _ _ hw hr
    refine ⟨by split <;> assumption, by split <;> assumption, by split <;> assumption,
      fun _ => ?_, fun b hk => (nomatch hk), fun t hk => by rcases hk with hk | hk <;> exact (nomatch hk),
      fun hk => (nomatch hk)⟩
    split
    · exact hocc
    · rename_i h; simpa using h
  | @pi prog dep kb e a b k nb ts hw hocc ha hb ihb =>
    intro hhi hbB hbW hbR
    unfold FieldOut
    have hwB := hwb _ _ _ hw hbB
    have hwW := hws _ _ _ hw hbW
    have hwR := hwr _ _ _ hw hbR
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hwB
    simp only [Expr.WScoped] at hwW
    obtain ⟨haR, hbR'⟩ := ConLeche.Verify.res_forall.mp hwR
    obtain ⟨hnbB, hnbW, hnbR, hord, hnest, hrec, hprog⟩ := ihb (by omega)
      (ConLeche.looseBVarsBounded_instantiate1 b 0 hwB.2)
      (Expr.WScoped.instantiate1 hwW.1 0 hwW.2)
      (ConLeche.Verify.res_open haR hbR')
    have hdep : ¬ (ctx.nP ≤ dep ∧ dep < ctx.hiAt prog.length) := by omega
    refine ⟨?_, by simp only [Expr.WScoped]; exact ⟨hwW.1, ConLeche.WScoped.abstract1 0 hnbW⟩,
      ConLeche.Verify.res_forall.mpr ⟨haR, ConLeche.Verify.res_abstract1 dep nb 0 hnbR⟩,
      fun hk => ?_, fun b' hk => ?_, fun t hk => ?_, hprog⟩
    · simp only [Expr.looseBVarsBounded, Bool.and_eq_true]
      exact ⟨hwB.1, ConLeche.looseBVarsBounded_abstract1 _ 0 hnbB⟩
    · simp only [Expr.nestOcc, nestOcc_abstract1 hdep, ha, hord hk, Bool.or_self]
    · obtain ⟨bs, w, n, us, rfl, hfn, hnm, hbs, hw⟩ := hnest b' hk
      refine ⟨a :: bs, w, n, us, rfl, hfn, hnm, fun x hx => ?_, hw⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hwB.1
      · exact hbs x hx
    · obtain ⟨bs, w, ty, rfl, hfn, hlt, hbs, hw⟩ := hrec t hk
      refine ⟨a :: bs, w, ty, rfl, hfn, hlt, fun x hx => ?_, hw⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hwB.1
      · exact hbs x hx
  | @hole prog dep kb e w i ty hw hocc hfn hlo hhi' hlen hfree =>
    intro _ hb hw' hr
    unfold FieldOut
    have hwB := hwb _ _ _ hw hb
    refine ⟨hwB, hws _ _ _ hw hw', hwr _ _ _ hw hr, fun hk => ?_, fun b hk => ?_,
      fun t hk => ?_, fun hk => ?_⟩
    · split at hk <;> exact nomatch hk
    · split at hk <;> exact nomatch hk
    · have ht : t = i - ctx.nP := by
        split at hk
        · rcases hk with hk | hk
          · injection hk with hk; exact hk.symm
          · exact nomatch hk
        · rcases hk with hk | hk
          · exact nomatch hk
          · injection hk with hk; exact hk.symm
      subst ht
      refine ⟨[], w, ty, rfl, by rw [hfn]; congr 1; omega, by omega, fun x hx => (nomatch hx), hwB⟩
    · split at hk <;> exact nomatch hk
  | @frameHole prog dep kb e w i ty h hw hocc hfn hlo hhi' hk hfree har =>
    intro _ hb hw' hr
    unfold FieldOut
    refine ⟨hwb _ _ _ hw hb, hws _ _ _ hw hw', hwr _ _ _ hw hr, fun hk => (nomatch hk),
      fun b hk => (nomatch hk), fun t hk => by rcases hk with hk | hk <;> exact (nomatch hk),
      fun _ hp => ?_⟩
    subst hp
    simp only [List.length_nil] at hhi'
    omega
  | @contNew prog dep kb e w n us L nPc nI cty grp ts hw hocc hfn hnm =>
    intro _ hb hw' hr
    unfold FieldOut
    have hwB := hwb _ _ _ hw hb
    exact ⟨hwB, hws _ _ _ hw hw', hwr _ _ _ hw hr, fun hk => (nomatch hk),
      fun _ _ => ⟨[], w, n, us, rfl, hfn, hnm, fun x hx => (nomatch hx), hwB⟩,
      fun t hk => by rcases hk with hk | hk <;> exact (nomatch hk), fun hk => (nomatch hk)⟩
  | @contHit prog dep kb e w n us L nPc nI cty grp ts hw hocc hfn hnm =>
    intro _ hb hw' hr
    unfold FieldOut
    have hwB := hwb _ _ _ hw hb
    exact ⟨hwB, hws _ _ _ hw hw', hwr _ _ _ hw hr, fun hk => (nomatch hk),
      fun _ _ => ⟨[], w, n, us, rfl, hfn, hnm, fun x hx => (nomatch hx), hwB⟩,
      fun t hk => by rcases hk with hk | hk <;> exact (nomatch hk), fun hk => (nomatch hk)⟩
  | _ => trivial

/-- **A telescope's walk outputs**: the result bvar-closed, one normal form and one kind per
field, each field's output `FieldOut` at its depth. -/
theorem posD_teleOut
    (hwb : ∀ d e w, ops.whnf env d e = .ok w → e.looseBVarsBounded 0 = true →
      w.looseBVarsBounded 0 = true)
    (hws : ∀ d e w, ops.whnf env d e = .ok w → Expr.WScoped d e → Expr.WScoped d w)
    (hwr : ∀ d e w, ops.whnf env d e = .ok w → e.constsResolve env = true →
      w.constsResolve env = true) :
    ∀ {J : PosJ} {ts : List PosTree}, PosD ops env ctx J ts → match J with
      | .tele prog base nF j cur ks nds res => ctx.hiAt prog.length ≤ base →
        cur.looseBVarsBounded 0 = true → Expr.WScoped (base + j) cur →
        cur.constsResolve env = true →
        res.looseBVarsBounded 0 = true ∧ nds.length = nF ∧ ks.length = nF ∧
        ∀ i, i < nF → ∃ k nd, ks[i]? = some k ∧ nds[i]? = some nd ∧
          FieldOut env ctx prog (base + j + i) k nd
      | _ => True := by
  intro J ts h
  induction h with
  | teleNil =>
    intro _ hb _ _
    exact ⟨hb, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | @teleCons prog base nF j a b k nd ks nds res ts ts' ha hb' _ ihb =>
    intro hhi hcB hcW hcR
    simp only [Expr.looseBVarsBounded, Bool.and_eq_true] at hcB
    simp only [Expr.WScoped] at hcW
    obtain ⟨haR, hbR⟩ := ConLeche.Verify.res_forall.mp hcR
    have hF := posD_fieldOut hwb hws hwr ha (by omega) hcB.1 hcW.1 haR
    obtain ⟨hresB, hlen, hklen, hall⟩ := ihb hhi
      (ConLeche.looseBVarsBounded_instantiate1 b 0 hcB.2)
      (by rw [show base + (j + 1) = base + j + 1 by omega]
          exact Expr.WScoped.instantiate1 hcW.1 0 hcW.2)
      (ConLeche.Verify.res_open haR hbR)
    refine ⟨hresB, by simp [hlen], by simp [hklen], fun i hi => ?_⟩
    cases i with
    | zero => exact ⟨k, nd, rfl, rfl, by simpa using hF⟩
    | succ i =>
      obtain ⟨k', nd', hk', hnd', hF'⟩ := hall i (by omega)
      exact ⟨k', nd', by simpa using hk', by simpa using hnd',
        by rw [show base + j + (i + 1) = base + (j + 1) + i by omega]; exact hF'⟩
  | _ => trivial

end Out

end ConLeche.Model
