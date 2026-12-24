module

public import ConLeche.Model.Inductives.MotiveFit
import ConLeche.Model.Inductives.MinorType
import ConLeche.Semantics.EvalGen
import ConLeche.Verify.Inductives.ExprShape

public section

/-!
# Recursive calls are valid

`Stored.child` discharges `Algebra.Sound.child` for the generated algebra: every recursive call
of a decoded major is a valid call.  The minor premise's induction hypothesis for the field
applies the motive of the field's class to the call's indices and major, and the checker typed
that application; walking the minor premise's type to it (`prefixCheck`, `Opened.atBinder`,
`Opened.endBody`) and reading the application (`Opened.motive`) gives arguments that fit the
motive type, hence a valid call (`motiveFit`).  The install proof (`blockInstall`) passes it to
`Algebra.Sound`.
-/

namespace ConLeche.Model

variable {lim : Nat}
open Sem SetModel SetTheory Tower

universe w

section
variable {V : Type w} {M : Name → List Nat → V} [SetTheory V]

/-- At a fit of an opened telescope, the value assigned to binder `i` is in that binder's
type. -/
theorem openTele_fit_mem {φ : Name → Nat} {σ : Nat → V} {d : Nat} {bs : List Expr} {vs : List V}
    (scope : ∀ (i : Nat) B, bs[i]? = some B → ScB (d + i) B)
    (fit : FitsS (openTele M φ ρ₀ σ d bs) vs) {i : Nat} {B : Expr}
    (slot : bs[i]? = some B) :
    setFs σ d vs (d + i) ∈ˢ eval M φ (setFs σ d vs) ρ₀ B := by
  have h : i < vs.length := fit.length_eq.symm ▸ (List.getElem?_eq_some_iff.mp slot).1
  rw [setFs_at vs h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact FitsS_openTele_mem ρ₀ bs (fun k B hk => (scope k B hk).1.fvarsBelow)
    fit i _ B (List.getElem?_eq_getElem h) slot

end

end ConLeche.Model

namespace ConLeche.Model.IndSig lim
open Sem SetModel SetTheory Tower

universe w
variable {V : Type w} [SetTheory V] {env env₂ : Env} {block : List ConstantInfo}
  {raw : BlockShape} {I : IndSig lim env block raw env₂} {M : Name → List Nat → V}
  {ls : List Nat} {xs fs : List V}

/-- `Opened` at depth `p` carries over to any depth `q` for an expression scoped at `p`. -/
theorem Opened.widen {E : Env} {φ : Name → Nat} {σ : Nat → V} {p q d : Nat} {e : Expr}
    {Γ : Nat → Expr → Prop} {s : Bool} (h : Opened lim E M φ σ p d e Γ s)
    (scope : Expr.WScoped p e) :
    Opened lim E M φ σ q d e Γ s := by
  cases h with
  | intro eq fr inf ws ok =>
    exact .intro eq fr inf ws fun l hl => ⟨(ok l hl).1,
      fun _ => (ok l hl).2 (Expr.fvarLeaves_lt_of_wscoped (Expr.wscoped_of_erasedEq eq fr.1 scope) l hl)⟩

/-- **Every recursive call is valid** (`Algebra.Sound.child` for the generated algebra): at a
decoded major and arguments `ys` fitting a recursive field's argument telescope, the field's
call is a valid call. -/
theorem Stored.child (S : I.Stored) (scope : ClassGenScoped I.gen.g)
    (b : EnvModel V I.headEnv) (hb : b.M = I.heads M) (inputs : Rules.RulesInputs b (I.recAssign ls))
    (fit : FitsS (I.recPrefix M ls) xs) (a : Call V I.gen.Ms.length) (j : Nat)
    (fs : List V) (ctor : (I.algebra M ls xs).ctor a j fs) (r : RecField V I.gen.Ms.length fs)
    (mem : r ∈ (I.algebra M ls xs).fields a.cls j fs) (ys : List V) (hy : FitsS r.args ys) :
    (I.algebra M ls xs).Valid (r.call ys) := by
  cases ctor with
  | intro c k fs hf =>
    let x := (I.branches c).get k
    let s := (I.minorIndex c k).choose
    let d := I.p.nP + s
    have hx : x ∈ I.gen.g.ctors.getD c [] := by rw [I.branchList]; exact List.getElem_mem _
    have ⟨T, _, slot, form, pre⟩ := S.minorAt scope c k
    have sc : ScB d x.tyD := (scope.tyD _ _ hx).mono (Nat.le_add_right _ _)
    simp only [algebra, k.isLt, ↓reduceDIte] at mem
    have ⟨z, hz, hr⟩ := List.mem_filterMap.mp mem
    have ⟨i, t, n⟩ := z
    have ⟨l, hl⟩ := List.getElem?_of_mem hz
    have ⟨u, U, mu, ty, pu⟩ := I.motiveAt scope r.cls
    let m := I.p.nP + u
    have claims : HarvestClaims lim I.headEnv (I.heads M) (I.recAssign ls) := hb ▸
        harvestClaims_of_inputs inputs
    cases form with
    | @intro vs ws ihs res op walk gen dom fields body =>
      have data := minorArgs scope c hx slot op walk hf.length_eq dom
      have ⟨e, ih, he⟩ := option_mapM_getElem? gen l l
        (List.getElem?_range (List.getElem?_eq_some_iff.mp hl).1)
      change x.calls[l]? = some (i, t, n) at hl
      change I.gen.g.ihType (d + x.nF + l) vs ws (x.calls.getD l default) = some e at ih
      rw [List.getD_eq_getElem?_getD, hl, Option.getD_some] at ih
      have ⟨r', read, before, call⟩ := data.read M ls xs hz ih
      have eq : r' = r := Option.some.inj (read.symm.trans hr)
      subst r'
      rw [mu, Option.getD_some] at before
      let p := d + x.nF
      let q := p + l
      let σ := setFs σ₀ 0 xs
      let τ := setFs σ d fs
      let ω := setFs τ q ys
      let Γ := fun j A => j = m → Expr.ErasedEq A U
      have agree : ∀ v, v < p → ω v = τ v := fun v hv => setFs_lt ys (by dsimp [q]; omega)
      have track : ∀ v B, I.gen.pre[v]? = some B → ∀ A, Expr.ErasedEq A B → Γ v A := by
        intro v B hv A h hvm
        change v = I.p.nP + u at hvm
        rw [hvm, pu] at hv
        exact (Option.some.inj hv) ▸ h
      have minor := prefixCheck (p := p) (σ := ω) (Γ := Γ) scope claims fit pre
        (fun v B _ hv => track v B hv) (fun v hv => (agree v (by dsimp [p]; omega)).trans
          (setFs_lt fs hv))
      have fieldCount : (vs.map I.gen.g.binder).length = x.nF := by rw [List.length_map, data.count]
      have ⟨_, tele, _⟩ := openTele_openPisAtFvars (M := I.heads M) (φ := I.recAssign ls)
        ρ₀ x.nF σ op sc.1.fvarsBelow
      change HEq (openTele _ _ _ _ _ (vs.map I.gen.g.binder)) _ at tele
      have fieldFit := (FitsS_of_heq fieldCount tele fs).mpr hf
      have entry : (vs.map I.gen.g.binder ++ ihs)[x.nF + l]? = some e := by
        rw [List.getElem?_append_right (by rw [fieldCount]; omega), fieldCount, Nat.add_sub_cancel_left]
        exact he
      have chk := minor.atBinder claims
        (fun B hB => by
          have ⟨i, h⟩ := List.getElem?_of_mem hB
          exact (fields i B h).2) body.2 entry (fun v B _ h => by
        refine ⟨fun A hA hvm => ?_, fun hv => ?_⟩
        · change d + v = I.p.nP + u at hvm
          omega
        have lt : v < (vs.map I.gen.g.binder).length := by rw [fieldCount]; dsimp [p] at hv; omega
        rw [List.getElem?_append_left lt] at h
        rw [agree _ hv, eval_congr_σ agree _ ((fields v B (by rw [List.getElem?_append_left lt]; exact h)).mono
          (Nat.le_of_lt hv)).1.fvarsBelow]
        exact openTele_fit_mem (ScB.openPis_binders (fun _ => rfl) op sc) fieldFit h)
      rw [← Nat.add_assoc] at chk
      cases call with
      | @intro bs as binders bm narrow len values =>
        have ⟨te, vals⟩ := values τ (fun _ _ => rfl)
        have hfy := (FitsS_of_heq len te ys).mpr hy
        have finish := (chk.widen (q := q + bs.length) narrow).endBody claims
          (closeOk_closeTelescope_of_scoped binders bm)
          (fun v B h => ⟨fun A hA hvm => by
            change d + x.nF + l + v = I.p.nP + u at hvm
            omega, fun _ => openTele_fit_mem binders hfy h⟩)
        have mot : I.gen.g.motVar r.cls = Expr.fvar m (.sort .zero) := by
          change Expr.fvar (I.p.nP + (I.gen.rd.motiveSlot r.cls).getD 0) (.sort .zero) = _
          rw [mu, Option.getD_some]
        rw [mot] at finish
        change Opened lim I.headEnv (I.heads M) (I.recAssign ls) ω (q + bs.length)
          (q + bs.length) ((Expr.fvar m (.sort .zero)).mkAppN as) Γ true at finish
        have sort := ClassGen.motiveTy_endsInSort ty
        rw [I.rowEq r.cls] at sort
        rw [← hb] at finish
        have out := finish.motive inputs sort
        rw [hb, vals ys hy] at out
        have su := ClassGen.motiveTy_scoped scope (Nat.le_add_right _ _) ty
        have ag : ∀ v, v < m → ω v = σ v := by
          intro v hv
          change v < I.p.nP + u at hv
          exact (agree v (by dsimp [p]; omega)).trans (setFs_lt fs (by omega))
        rw [evalTele_congr_σ ag _ _ su.1.fvarsBelow] at out
        exact motiveFit scope r.cls (Nat.le_add_right _ _) ty out

end ConLeche.Model.IndSig lim
