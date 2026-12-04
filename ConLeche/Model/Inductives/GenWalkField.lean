module

public import ConLeche.Model.Inductives.GenWalkVal
import ConLeche.Verify.Inductives.NestPosOut
import ConLeche.Verify.InferLemmas

public section

/-!
# The generated `ih` pieces are the walked field moved (task NOTERM, L5 Gen bulk, phase 4)

`walkField_syn` — the syntactic chain of the class induction's walk premise at one recursive
field: the root entry's field `fR` is, up to annotations, the walked field `closeTelescope bs b w`
moved by the parallel substitution `s` (read back and renamed to the rule's frame); K.53′
(`GenK53At`) says it is, up to annotations, the datum's telescope `teleR` over the class's
inductive applied to the datum's leaf indices; so the datum's telescope has the walked field's
length, the class's inductive is the read-back hole's, and the generator's opened binders
(`ClassGen.ihParts`: `openPisAtFvars tele W D`) and index arguments are the walked domains and
indices moved.
-/

namespace ConLeche.Model
open ConLeche (Expr Name Level ErasedEqs closeTelescope openPisAtFvars)

theorem stripPis_eq_mkPisOf' : ∀ {n : Nat} {e r : Expr} {bs : List Expr},
    e.stripPis n = some (bs, r) → e = Expr.mkPisOf bs r ∧ bs.length = n
  | 0, e, r, bs, h => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | n + 1, e, r, bs, h => by
    cases e with
    | forallE ty b =>
      simp only [Expr.stripPis] at h
      obtain ⟨⟨bs', r'⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      obtain ⟨h3, h4⟩ := stripPis_eq_mkPisOf' h1
      exact ⟨by rw [h3]; rfl, by simp [h4]⟩
    | _ => simp [Expr.stripPis] at h

theorem substFvars_mkAppN' {b D : Nat} {s : Nat → Expr} : ∀ (as : List Expr) (f : Expr),
    Expr.substFvars b D s (Expr.mkAppN f as)
      = Expr.mkAppN (Expr.substFvars b D s f) (as.map (Expr.substFvars b D s))
  | [], _ => rfl
  | a :: as, f => by
    show Expr.substFvars b D s (Expr.mkAppN (.app f a) as) = _
    rw [substFvars_mkAppN' as]; rfl

theorem structural_mkAppN {G : Expr → Expr} (hG : ∀ f a, G (.app f a) = .app (G f) (G a)) :
    ∀ (as : List Expr) (f : Expr), G (Expr.mkAppN f as) = Expr.mkAppN (G f) (as.map G)
  | [], _ => rfl
  | a :: as, f => by
    show G (Expr.mkAppN (.app f a) as) = _
    rw [structural_mkAppN hG as, hG]; rfl

theorem mkAppN_mkAppN' : ∀ (as bs : List Expr) (f : Expr),
    Expr.mkAppN (Expr.mkAppN f as) bs = Expr.mkAppN f (as ++ bs)
  | [], _, _ => rfl
  | a :: as, bs, f => mkAppN_mkAppN' as bs (.app f a)

theorem erasedEqs_of_getApp {e e' : Expr} (h : Expr.ErasedEq e e') :
    ErasedEqs e.getAppArgs e'.getAppArgs := by
  obtain ⟨-, hl, hall⟩ := ConLeche.Model.erasedEq_getApp e e' h
  generalize e.getAppArgs = as at hl hall
  generalize e'.getAppArgs = bs at hl hall
  induction as generalizing bs with
  | nil => cases bs <;> simp_all [ErasedEqs]
  | cons a as ih =>
    cases bs with
    | nil => simp at hl
    | cons b bs =>
      exact ⟨hall 0 a b rfl rfl, ih bs (by simpa using hl)
        fun i x x' hx hx' => hall (i + 1) x x' (by simpa using hx) (by simpa using hx')⟩

theorem erasedEqs_append_right : ∀ {A B C D : List Expr}, A.length = C.length →
    ErasedEqs (A ++ B) (C ++ D) → ErasedEqs B D
  | [], _, [], _, _, h => by simpa using h
  | [], _, _ :: _, _, hl, _ | _ :: _, _, [], _, hl, _ => by simp at hl
  | _ :: A, _, _ :: C, _, hl, h => erasedEqs_append_right (by simpa using hl) h.2

theorem erasedEqs_symm : ∀ {as bs : List Expr}, ErasedEqs as bs → ErasedEqs bs as
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h1, h2⟩ => ⟨Expr.ErasedEq.symm h1, erasedEqs_symm h2⟩

theorem erasedEqs_append_left : ∀ {A B C D : List Expr}, A.length = C.length →
    ErasedEqs (A ++ B) (C ++ D) → ErasedEqs A C
  | [], _, [], _, _, _ => trivial
  | [], _, _ :: _, _, hl, _ | _ :: _, _, [], _, hl, _ => by simp at hl
  | _ :: _, _, _ :: _, _, hl, h => ⟨h.1, erasedEqs_append_left (by simpa using hl) h.2⟩

/-- `Expr.openPis_mkPisOf_swap` with the structural instantiation fixing bvar-closed terms. -/
theorem openPis_mkPisOf_swap' :
    ∀ (n : Nat) (tele : List Expr), tele.length = n →
      ∀ (d : Nat) (X X' : Expr) (xs : List Expr) (r : Expr),
      openPisAtFvars n (Expr.mkPisOf tele X) d = some (xs, r) →
      ∃ G : Expr → Expr, (∀ f a, G (.app f a) = .app (G f) (G a)) ∧
        (∀ n us, G (.const n us) = .const n us) ∧
        (∀ x, x.looseBVarsBounded 0 = true → G x = x) ∧ r = G X ∧
        openPisAtFvars n (Expr.mkPisOf tele X') d = some (xs, G X')
  | 0, [], _, d, X, X', xs, r, h => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨id, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl,
      by simp [Expr.mkPisOf, openPisAtFvars]⟩
  | n + 1, a :: tele, hl, d, X, X', xs, r, h => by
    have hl' : tele.length = n := by simpa using hl
    obtain ⟨tl, htl, hinst⟩ := Expr.instantiate1_mkPisOf (.fvar d a) tele 0
    simp only [Expr.mkPisOf, openPisAtFvars, hinst, Nat.zero_add] at h ⊢
    cases hrec : openPisAtFvars n (Expr.mkPisOf tl (X.instantiate1 (.fvar d a) tele.length))
        (d + 1) with
    | none => rw [hrec] at h; exact nomatch h
    | some q =>
      obtain ⟨fvs, e⟩ := q
      rw [hrec] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨G, hGa, hGc, hGb, hr, h'⟩ := openPis_mkPisOf_swap' n tl (by omega) (d + 1) _
        (X'.instantiate1 (.fvar d a) tele.length) fvs e hrec
      refine ⟨fun e => G (e.instantiate1 (.fvar d a) tele.length), fun f a' => ?_,
        fun n us => ?_, fun x hx => ?_, hr, by rw [h']⟩
      · show G (.app _ _) = _; rw [hGa]
      · show G (.const n us) = _; rw [hGc]
      · show G _ = _
        rw [Expr.instantiate1_eq_self (ConLeche.Expr.looseBVarsBounded_mono (Nat.zero_le _) hx),
          hGb x hx]

/-- **The generated `ih` pieces are the walked field moved, at any constant head**: the walked
leaf moved is a constant `N.{lps}` applied to `params ++ X` (`params` standing for the class's
parameters); then the datum's telescope has the walked field's length, the class's inductive is
`N` at the levels `lps`, the generator's opened binders and index arguments are the walked
domains and `X` moved, and K.53′'s parameters (bvar-closed) are `params`. -/
theorem walkField_synC {b D nPc tele : Nat} {s : Nat → Expr}
    (hsF : ∀ v, v < b → (s v).fvarsBelow D) (hsB : ∀ v, v < b → (s v).looseBVarsBounded 0 = true)
    {bs : List Expr} {w : Expr}
    (hbsB : ∀ x ∈ bs, x.looseBVarsBounded 0 = true) (hwB : w.looseBVarsBounded 0 = true)
    {N : Name} {lps : List Level} {params X : List Expr}
    (hσw : Expr.substFvars b D s w = Expr.mkAppN (.const N lps) (params ++ X))
    (hpl : params.length = nPc)
    {fR W leafR : Expr} {teleR : List Expr} {I : Name} {us us' : List Level} {Pw : List Expr}
    (hfR : Expr.ErasedEq fR (Expr.substFvars b D s (closeTelescope bs b w)))
    (hst : W.stripPis tele = some (teleR, leafR)) (hlf : leafR.getAppFn = .const I us)
    (hK : fR.eraseFVarTys = (Expr.mkPisOf teleR
      (Expr.mkAppN (.const I us') (Pw ++ leafR.getAppArgs.drop nPc))).eraseFVarTys)
    (hPw : Pw.length = nPc)
    {xsO : List Expr} {leaf' : Expr} (hop : openPisAtFvars tele W D = some (xsO, leaf')) :
    bs.length = tele ∧ I = N ∧ us' = lps ∧
      ErasedEqs (xsO.map Expr.fvarTypeD) (bs.map (Expr.substFvars b D s)) ∧
      ErasedEqs (leaf'.getAppArgs.drop nPc) X ∧
      ((∀ x ∈ Pw, x.looseBVarsBounded 0 = true) → ErasedEqs Pw params) := by
  obtain ⟨hW, htl⟩ := stripPis_eq_mkPisOf' hst
  subst hW
  have hpa0 : ∀ (as : List Expr), (Expr.mkAppN (.const N lps) as).piArity = 0 :=
    fun as => Expr.piArity_mkAppN as _ rfl
  have hC : Expr.substFvars b D s (closeTelescope bs b w) =
      closeTelescope (bs.map (Expr.substFvars b D s)) D (Expr.substFvars b D s w) := by
    rw [Expr.substFvars_closeTelescope hsF bs b w (Nat.le_refl _), Nat.sub_self, Nat.zero_add]
  rw [hC] at hfR
  -- K.53′'s tower, against the moved telescope
  have hKE : Expr.ErasedEq (Expr.mkPisOf teleR
      (Expr.mkAppN (.const I us') (Pw ++ leafR.getAppArgs.drop nPc)))
      (closeTelescope (bs.map (Expr.substFvars b D s)) D (Expr.substFvars b D s w)) :=
    Expr.ErasedEq.trans (Expr.ErasedEq.symm (Expr.eraseFVarTys_eq_iff.mp hK)) hfR
  have hlen : bs.length = tele := by
    have := Expr.piArity_erasedEq hKE
    rw [Expr.piArity_mkPisOf, Expr.piArity_closeTelescope, hσw, hpa0,
      Expr.piArity_mkAppN _ _ rfl] at this
    simpa [htl] using this.symm
  obtain ⟨xs₂, rest₂, hop₂, hrest, hdoms⟩ := open_of_erasedEq_closeTelescope
    (bs.map (Expr.substFvars b D s)) D (Expr.substFvars b D s w) _
    (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact Expr.looseBVarsBounded_substFvars hsB y 0 (hbsB y hy))
    (Expr.looseBVarsBounded_substFvars hsB w 0 hwB) hKE
  rw [List.length_map, hlen] at hop₂
  obtain ⟨G, hGa, hGc, hGb, hr, hop'⟩ := openPis_mkPisOf_swap' tele teleR htl D leafR
    (Expr.mkAppN (.const I us') (Pw ++ leafR.getAppArgs.drop nPc)) xsO leaf' hop
  rw [hop'] at hop₂
  simp only [Option.some.injEq, Prod.mk.injEq] at hop₂
  obtain ⟨rfl, rfl⟩ := hop₂
  rw [hσw, structural_mkAppN hGa, hGc] at hrest
  have hhead := (ConLeche.Model.erasedEq_getApp _ _ hrest).1
  rw [Expr.getAppFn_mkAppN, Expr.getAppFn_mkAppN] at hhead
  simp only [Expr.getAppFn, Expr.ErasedEq] at hhead
  have hargs := erasedEqs_of_getApp hrest
  rw [Expr.getAppArgs_mkAppN, Expr.getAppArgs_mkAppN] at hargs
  simp only [Expr.getAppArgs, List.nil_append, List.map_append] at hargs
  refine ⟨hlen, hhead.1, hhead.2, ?_, ?_, fun hPwB => ?_⟩
  · have hl2 := ConLeche.Verify.openPisAtFvars_length _ hop
    revert hdoms
    generalize xsO = xs at hl2
    intro hdoms
    clear hop hop' hr
    generalize hbm : bs.map (Expr.substFvars b D s) = cs at hdoms
    have hcl : cs.length = xs.length := by rw [← hbm, List.length_map, hl2, hlen]
    clear hbm hl2
    induction xs generalizing cs with
    | nil => cases cs with
      | nil => trivial
      | cons => simp at hcl
    | cons x xs ih =>
      cases cs with
      | nil => simp at hcl
      | cons c cs =>
        exact ⟨hdoms 0 x c rfl rfl, ih cs
          (fun i y z hy hz => hdoms (i + 1) y z (by simpa using hy) (by simpa using hz))
          (by simpa using hcl)⟩
  · rw [hr]
    have hlR : leafR = Expr.mkAppN (.const I us) leafR.getAppArgs := by
      rw [← hlf, Expr.mkAppN_getApp]
    rw [hlR, structural_mkAppN hGa, hGc, Expr.getAppArgs_mkAppN]
    simp only [Expr.getAppArgs, List.nil_append]
    rw [← List.map_drop]
    exact erasedEqs_append_right (by rw [List.length_map, hPw, hpl]) hargs
  · have hPwG : Pw.map G = Pw := by
      conv => rhs; rw [← List.map_id Pw]
      exact List.map_congr_left fun x hx => hGb x (hPwB x hx)
    rw [hPwG] at hargs
    exact erasedEqs_append_left (by rw [hPw, hpl]) hargs

/-- **The generated `ih` pieces are the walked field moved** (see the module docstring). -/
theorem walkField_syn {b D nPc tele : Nat} {s : Nat → Expr}
    (hsF : ∀ v, v < b → (s v).fvarsBelow D) (hsB : ∀ v, v < b → (s v).looseBVarsBounded 0 = true)
    {bs : List Expr} {w ty : Expr} {h : Nat} (hh : h < b) (hfn : w.getAppFn = .fvar h ty)
    (hbsB : ∀ x ∈ bs, x.looseBVarsBounded 0 = true) (hwB : w.looseBVarsBounded 0 = true)
    {N : Name} {lps : List Level} {params : List Expr}
    (hsh : s h = Expr.mkAppN (.const N lps) params) (hpl : params.length = nPc)
    {fR W leafR : Expr} {teleR : List Expr} {I : Name} {us us' : List Level} {Pw : List Expr}
    (hfR : Expr.ErasedEq fR (Expr.substFvars b D s (closeTelescope bs b w)))
    (hst : W.stripPis tele = some (teleR, leafR)) (hlf : leafR.getAppFn = .const I us)
    (hK : fR.eraseFVarTys = (Expr.mkPisOf teleR
      (Expr.mkAppN (.const I us') (Pw ++ leafR.getAppArgs.drop nPc))).eraseFVarTys)
    (hPw : Pw.length = nPc)
    {xsO : List Expr} {leaf' : Expr} (hop : openPisAtFvars tele W D = some (xsO, leaf')) :
    bs.length = tele ∧ I = N ∧ ErasedEqs (xsO.map Expr.fvarTypeD) (bs.map (Expr.substFvars b D s)) ∧
      ErasedEqs (leaf'.getAppArgs.drop nPc) (w.getAppArgs.map (Expr.substFvars b D s)) := by
  have hw : w = Expr.mkAppN (.fvar h ty) w.getAppArgs := by
    rw [← hfn, Expr.mkAppN_getApp]
  have hσw : Expr.substFvars b D s w =
      Expr.mkAppN (.const N lps) (params ++ w.getAppArgs.map (Expr.substFvars b D s)) := by
    conv => lhs; rw [hw]
    rw [substFvars_mkAppN', Expr.substFvars_fvar_lt hh, hsh, mkAppN_mkAppN']
  obtain ⟨h1, h2, -, h4, h5, -⟩ := walkField_synC hsF hsB hbsB hwB hσw hpl hfR hst hlf hK hPw hop
  exact ⟨h1, h2, h4, h5⟩

end ConLeche.Model
