module

public import ConLeche.Model.Inductives.InductField
public import ConLeche.Model.Inductives.SupportPi
import ConLeche.Model.Inductives.Induct
public import ConLeche.Model.Inductives.InductBack
import ConLeche.Verify.Inductives.TargetAuxFire
import ConLeche.Verify.Inductives.NestNfScope
import ConLeche.Verify.Inductives.HoleImg
import ConLeche.Model.Inductives.WalkField
import ConLeche.Model.Inductives.SupportRead
import ConLeche.Model.Inductives.WalkTele
import ConLeche.Model.Inductives.WalkBound
import ConLeche.Verify.Inductives.NestCallSyn
import ConLeche.Verify.Shift

public section

/-!
# Where a recursive call lands

The positivity walk sorts each recursive field's leaf: an application of a hole of the current
frames, or a nested occurrence that a child frame of the walk handles (`FieldLeaf`,
`WalkField.lean`).  `FieldDest` says the same about a recursive call's major, on values: it
lies in an admissible hole at the smaller valuation `σ`, or in the container's value at a
nested frame of the walk's subtrees.  `fieldDestination` proves one of the two from the walk's
reading of the field and the generator's record of it; `fieldRecRead` (`InductFieldRec.lean`)
supplies both, and `VisitData.call` (`Visit.lean`) settles each case.
-/

namespace ConLeche.Model.IndSig
open Sem SetModel SetTheory Tower

universe w

/-- A replacement whose images off the holes mention no member keeps a term free of members when
the term mentions no hole. -/
theorem noMemberReplace {g : Nat → Option Expr} {a : Expr} {names : List Name} {lo hi : Nat}
    (outside : ∀ i r, ¬ (lo ≤ i ∧ i < hi) → g i = some r → r.nestOcc names 0 0 = false)
    (free : a.nestOcc names lo hi = false) :
    (a.replaceFVars g).nestOcc names 0 0 = false := by
  induction a with
  | fvar i ty =>
    rw [Expr.nestOcc, decide_eq_false_iff_not] at free
    rw [Expr.replaceFVars]
    cases h : g i with
    | none => simp [Expr.nestOcc]
    | some z => exact outside i z free h
  | _ => simp_all [Expr.nestOcc, Expr.replaceFVars]

theorem noMemberAbstract {a : Expr} {names : List Name} (free : a.nestOcc names 0 0 = false) :
    ∀ i k, (a.abstract1 i k).nestOcc names 0 0 = false := by
  induction a with
  | fvar a ty => intro i k; by_cases h : a = i <;> simp [Expr.abstract1, Expr.nestOcc, h]
  | bvar a => intro i k; rfl
  | _ => simp_all [Expr.abstract1, Expr.nestOcc]

theorem noMemberClose {bs : List Expr} {d : Nat} {e : Expr} {names : List Name}
    (free : ∀ b ∈ bs, b.nestOcc names 0 0 = false) (h : e.nestOcc names 0 0 = false) :
    (closeTelescope bs d e).nestOcc names 0 0 = false := by
  induction bs generalizing d with
  | nil => exact h
  | cons a as ih =>
    simp only [closeTelescope, Expr.nestOcc, Bool.or_eq_false_iff]
    exact ⟨free a List.mem_cons_self, noMemberAbstract (ih (fun _ h => free _ (.tail _ h))) _ _⟩

theorem noMemberApp {a : Expr} {as : List Expr} {names : List Name} :
    (a.mkAppN as).nestOcc names 0 0 = false ↔
      a.nestOcc names 0 0 = false ∧ ∀ b ∈ as, b.nestOcc names 0 0 = false := by
  induction as generalizing a with
  | nil => simp [Expr.mkAppN]
  | cons b bs ih =>
    rw [show a.mkAppN (b :: bs) = (Expr.app a b).mkAppN bs from rfl, ih, List.forall_mem_cons]
    simp only [Expr.nestOcc, Bool.or_eq_false_iff, and_assoc]

/-- **A recursive leaf mentions a hole**: if the parameters of the walked domain's leaf mention a
member, the walk's leaf `w` mentions a hole. -/
theorem recursiveLeaf {g : Nat → Option Expr} {bs : List Expr} {d k np : Nat}
    {w f : Expr} {ns : List Name} {lo hi : Nat} {tele : List Expr} {leaf : Expr}
    (shape : f = (closeTelescope bs d w).replaceFVars g)
    (rest : ∀ i, d ≤ i → g i = none)
    (below : ∀ i r, g i = some r → r.fvarsBelow d)
    (outside : ∀ i r, ¬ (lo ≤ i ∧ i < hi) → g i = some r → r.nestOcc ns 0 0 = false)
    (free : ∀ a ∈ bs, a.nestOcc ns lo hi = false)
    (strip : f.stripPis k = some (tele, leaf))
    (occ : (leaf.getAppFn.mkAppN (leaf.getAppArgs.take np)).nestOcc ns 0 0 = true) :
    w.nestOcc ns lo hi = true := by
  by_cases yes : w.nestOcc ns lo hi = true
  · exact yes
  have ng := yes
  have nw := Bool.eq_false_iff.mpr ng
  rw [shape, Expr.replaceFVars_closeTelescope (Nat.le_refl _) rest below] at strip
  have hf := noMemberClose (d := d) (bs := bs.map (·.replaceFVars g))
    (fun a h => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h
      exact noMemberReplace outside (free z hz))
    (noMemberReplace outside nw)
  have hleaf : leaf.nestOcc ns 0 0 = false := by
    let f' := closeTelescope (bs.map (·.replaceFVars g)) d (w.replaceFVars g)
    change f'.stripPis k = some (tele, leaf) at strip
    change f'.nestOcc ns 0 0 = false at hf
    clear_value f'
    induction k generalizing f' tele with
    | zero => exact (stripBody strip) ▸ hf
    | succ k ih =>
      cases f' <;> simp only [Expr.stripPis, reduceCtorEq] at strip
      simp only [Expr.nestOcc, Bool.or_eq_false_iff] at hf
      have ⟨⟨_, _⟩, h, eq⟩ := Option.map_eq_some_iff.mp strip
      obtain ⟨_, rfl⟩ := Prod.mk.inj eq
      exact ih _ h hf.2
  have ⟨no, args⟩ := noMemberApp.mp (Expr.mkAppN_getApp leaf ▸ hleaf)
  rw [noMemberApp.mpr ⟨no, fun x h => args x (List.mem_of_mem_take h)⟩] at occ
  exact nomatch occ

variable {env env₂ : Env} {block : List ConstantInfo} {raw : BlockShape}

/-- **Where a recursive call's major lies**, below the frames `prog` with the walk's subtrees
`ts`. -/
inductive FieldDest {V : Type w} [SetTheory V] (I : IndSig env block raw env₂) (N : Name → List Nat → V)
    (ψ : Name → Nat) (prog : List NestHole) (ts : List PosTree)
    (σ τ : Nat → V) (z : Call V I.gen.Ms.length) : Prop where
  /-- In an admissible hole at `σ` whose image is the class's inductive applied to parameters
  the class matches. -/
  | hole {i : Nat} {us : List Level} {ds : List Expr} :
    SupportAdm I.gen.ctx prog (i, z.indices, z.major) →
    supportHolds σ (i, z.indices, z.major) →
    nestHoleImg I.gen.ctx prog i = some (Expr.mkAppN (.const (I.row z.cls).ind us) ds) →
    I.Matches us ds z.cls → FieldDest I N ψ prog ts σ τ z
  /-- In the class's inductive applied to the parameter values at `σ` and the call's indices,
  where the inductive is in the group of a subtree frame whose key the class matches, read
  back; the key's parameters are framed and placed at `σ` and `τ`. -/
  | nested {anc : List NestHole} {us : List Level} {ds is : List Expr} {vs vs' : Nat → V}
      {grp : List (Name × Expr)} {kids : List PosTree} :
    PosTree.node prog anc ⟨(I.row z.cls).ind, us, ds⟩ grp kids ∈ ts →
    (I.row z.cls).ind ∈ grp.map (·.1) → (anc = prog ∨ anc = []) →
    PosD (pureOps .verified) I.E I.gen.ctx (.frame anc us ds grp) kids →
    (∀ a ∈ ds, Frame (I.gen.ctx.hiAt anc.length) a ∧ FvarsOk N ψ σ a ∧ FvarsOk N ψ τ a) →
    (∀ a ∈ ds, eval N ψ vs ρ₀ a = eval N ψ σ ρ₀ a) →
    (∀ a ∈ ds, eval N ψ vs' ρ₀ a = eval N ψ τ ρ₀ a) →
    WellDenotedTy N ψ vs ρ₀ (Expr.mkAppN (.const (I.row z.cls).ind us) (ds ++ is)) →
    WellDenotedTy N ψ vs' ρ₀ (Expr.mkAppN (.const (I.row z.cls).ind us) (ds ++ is)) →
    is.length = (I.row z.cls).nIdx →
    is.map (eval N ψ vs ρ₀) = z.indices →
    z.major ∈ˢ appList (N (I.row z.cls).ind (lv ψ us))
      (ds.map (eval N ψ σ ρ₀) ++ z.indices) →
    I.Matches us (ds.map (·.replaceFVars (nestHoleImg I.gen.ctx anc))) z.cls →
    FieldDest I N ψ prog ts σ τ z

variable {V : Type w} [SetTheory V] {I : IndSig env block raw env₂}
  {M : Name → List Nat → V} {ls : List Nat} {xs fs ys : List V}
  {prog : List NestHole} {ts : List PosTree} {σ τ σ₁ τ₁ υ : Nat → V}
  {r : RecField V I.gen.Ms.length fs} {g : Nat → Option Expr}
  {e nd rest f : Expr} {d k : Nat} {kind : NestFieldKind} {lvls : List Level}

/-- **The call of a walked recursive field lands**: from the walk's reading (`FieldRead`) of the
field's domain `e` and the generator's normal form `f` of it, under a replacement `g` that
reads back to `τ₁`, a fitting call of the field whose major is the field's value at `σ₁` has a
`FieldDest`. -/
theorem fieldDestination
    (fit : FitsS r.args ys) (rk : r.arity = k)
    (h : FieldRead I.E (I.heads M) (I.recAssign ls) I.gen.ctx prog ts d e kind nd)
    (dep : I.gen.ctx.hiAt prog.length ≤ d)
    (shape : f = nd.replaceFVars g)
    (strip : (f.stripPis k).isSome = true) (eqBody : piBody k f = rest)
    (head : rest.getAppFn = .const (I.row r.cls).ind lvls)
    (occ : (rest.getAppFn.mkAppN (rest.getAppArgs.take (I.row r.cls).nPc)).nestOcc I.gen.ctx.names 0 0 = true)
    (hit : I.Matches lvls (rest.getAppArgs.take (I.row r.cls).nPc) r.cls)
    (hfit : FitsS r.args = FitsS (evalTele (I.heads M) (I.recAssign ls) υ k ρ₀ f))
    (ind : r.indices ys = (rest.getAppArgs.drop (I.row r.cls).nPc).map
      (eval (I.heads M) (I.recAssign ls) υ (pushList ys ρ₀)))
    (hnone : ∀ i, d ≤ i → g i = none)
    (hscope : ∀ i x, g i = some x → Expr.WScoped d x ∧ x.looseBVarsBounded 0 = true)
    (outside : ∀ i x, ¬ (I.gen.ctx.nP ≤ i ∧ i < I.gen.ctx.hiAt prog.length) →
      g i = some x → x.nestOcc I.gen.ctx.names 0 0 = false)
    (gra : ∀ i, i < I.gen.ctx.hiAt prog.length → g i = nestHoleImg I.gen.ctx prog i)
    (read : ∀ i A, i < d → eval (I.heads M) (I.recAssign ls) υ ρ₀ ((g i).getD (.fvar i A)) = τ₁ i)
    (ag : ∀ i, ¬ (I.gen.ctx.nP ≤ i ∧ i < I.gen.ctx.hiAt prog.length) → σ₁ i = τ₁ i)
    (sbase : ∀ i, i < I.gen.ctx.hiAt prog.length → σ₁ i = σ i)
    (tbase : ∀ i, i < I.gen.ctx.hiAt prog.length → τ₁ i = τ i)
    (oks : FvarsOk (I.heads M) (I.recAssign ls) σ₁ e)
    (okt : FvarsOk (I.heads M) (I.recAssign ls) τ₁ e)
    (wds : WellDenotedTy (I.heads M) (I.recAssign ls) σ₁ ρ₀ e)
    (wdt : WellDenotedTy (I.heads M) (I.recAssign ls) τ₁ ρ₀ e)
    (mem : fs.get r.slot ∈ˢ eval (I.heads M) (I.recAssign ls) σ₁ ρ₀ e)
    (valid : (I.algebra M ls xs).Valid (r.call ys))
    (holeArity : ∀ i us ds c,
      nestHoleImg I.gen.ctx prog i = some (Expr.mkAppN (.const (I.row c).ind us) ds) →
      ds.length = (I.row c).nPc)
    (nestArity : ∀ n np cs c, (I.row c).ind = n → I.gen.ctx.names.contains n = false →
      nestContainer I.gen.ctx n = some (np, cs) → np = (I.row c).nPc) :
    FieldDest I (I.heads M) (I.recAssign ls) prog ts σ τ (r.call ys) := by
  cases h with
  | @intro bs w free leaf binders body meaning =>
    have ⟨⟨doms, last⟩, hf⟩ := Option.isSome_iff_exists.mp strip
    have eq := (stripBody hf).symm.trans eqBody
    subst last
    have normal := recursiveLeaf shape hnone (fun i a hh => (hscope i a hh).1.fvarsBelow)
      outside free hf occ
    have vEq := openTele_away (M := I.heads M) (ψ := I.recAssign ls) dep ag free
    have st : ∀ i, ¬ (I.gen.ctx.nP ≤ i ∧ i < I.gen.ctx.hiAt prog.length) →
        setFs σ₁ d ys i = setFs τ₁ d ys i := by
      intro i hi
      by_cases l : i < d
      · rw [setFs_lt _ l, setFs_lt _ l, ag i hi]
      by_cases h : d + ys.length ≤ i
      · rw [setFs_ge _ h, setFs_ge _ h, ag i hi]
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
      rw [setFs_at _ (by omega), setFs_at _ (by omega)]
    have act : ∀ x, x ∈ w.getAppArgs →
        x.nestOcc I.gen.ctx.names I.gen.ctx.nP (I.gen.ctx.hiAt prog.length) = false →
        eval (I.heads M) (I.recAssign ls) (setFs σ₁ d ys) ρ₀ x =
        eval (I.heads M) (I.recAssign ls) (setFs τ₁ d ys) ρ₀ x :=
      fun _ _ h => evalAway h st _
    have sEq (i : Nat) (h : i < I.gen.ctx.hiAt prog.length) :
        setFs σ₁ d ys i = σ i := (setFs_lt ys (by omega)).trans (sbase i h)
    have tEq (i : Nat) (h : i < I.gen.ctx.hiAt prog.length) :
        setFs τ₁ d ys i = τ i := (setFs_lt ys (by omega)).trans (tbase i h)
    have member : FitsS (openTele (I.heads M) (I.recAssign ls) ρ₀ τ₁ d bs) ys →
        (r.call ys).major ∈ˢ eval (I.heads M) (I.recAssign ls) (setFs σ₁ d ys) ρ₀ w := by
      intro fit'
      rw [← vEq] at fit'
      rw [(meaning oks wds).1] at mem
      exact appList_mem _ mem fit'
    cases leaf with
    | ordinary free => rw [free] at normal; exact nomatch normal
    | @hole i A hole _ _ hhead point len frees =>
      have adm : SupportAdm I.gen.ctx prog (i, List.replicate hole.nIdx (pt : V), (pt : V)) :=
        .intro point List.length_replicate
      have ⟨lo, hi⟩ := adm.bounds
      have ⟨n, us, ds, im⟩ := nestHoleImg_mkAppN lo hi
      have gh : (w.getAppFn.replaceFVars g) = Expr.mkAppN (.const n us) ds := by
        rw [hhead, Expr.replaceFVars, gra i hi, im, Option.getD_some]
      have dsScope : ∀ a ∈ ds, a.fvarsBelow d := by
        intro a ha
        have hg : g i = some (Expr.mkAppN (.const n us) ds) := (gra i hi).trans im
        exact (Expr.WScoped.getAppArgs (hscope i _ hg).1 a (by
          rw [Expr.getAppArgs_mkAppN]; exact List.mem_append_right _ ha)).fvarsBelow
      have ⟨name, matched, _, fits, indices⟩ := restoredCall fit rk shape gh
        (Expr.mkAppN_getApp w).symm dsScope hscope hnone read binders body hfit strip eqBody head
        (fun name => holeArity i us ds r.cls (name ▸ im)) hit ind
      have hm := member fits
      rw [← Expr.mkAppN_getApp w, hhead, eval_mkAppN_appList, eval_fvar, sEq i hi] at hm
      have he : r.indices ys = w.getAppArgs.map
          (eval (I.heads M) (I.recAssign ls) (setFs σ₁ d ys) ρ₀) :=
        indices.trans (List.map_congr_left fun x hx => (act x hx (frees x hx)).symm)
      rw [← he] at hm
      have sl : (r.indices ys).length = hole.nIdx := by rw [he, List.length_map, len]
      exact .hole (.intro point sl) hm (name ▸ im) matched
    | @nested b n us np ni cs cty grp anc kids hn outside nq container hl inst free' ancEq scope memN tree walk =>
      let ds := w.getAppArgs.take np
      let is := w.getAppArgs.drop np
      have ha : I.gen.ctx.hiAt anc.length ≤ I.gen.ctx.hiAt prog.length := by
        rcases ancEq with rfl | rfl
        · exact Nat.le_refl _
        simp [NestCtx.hiAt]
      have dsScope (x : Expr) (hx : x ∈ ds) :
          Expr.WScoped (I.gen.ctx.hiAt anc.length) x := (scope x hx).2
      have key (a : Expr) (hx : a ∈ ds) :
          a.replaceFVars g = a.replaceFVars (nestHoleImg I.gen.ctx anc) :=
        replaceSame (fun j hj => by
          rw [gra j (Nat.lt_of_lt_of_le hj ha)]
          rcases ancEq with rfl | rfl
          · rfl
          conv => lhs; rw [← List.append_nil prog]
          exact nestHoleImg_suffix prog [] hj) a (dsScope a hx).fvarsBelow
      have keyEq : ds.map (·.replaceFVars g) = ds.map (·.replaceFVars (nestHoleImg I.gen.ctx anc)) :=
        List.map_congr_left key
      have shapeW : w = Expr.mkAppN (.const n us) (ds ++ is) := by
        rw [List.take_append_drop, ← hn, Expr.mkAppN_getApp]
      have dec : (Expr.mkAppN (.const n us) ds).replaceFVars g =
          Expr.mkAppN (.const n us) (ds.map (·.replaceFVars (nestHoleImg I.gen.ctx anc))) := by
        rw [Expr.replaceFVars_mkAppN, keyEq]
        rfl
      have ⟨name, matching, _, hy, iz⟩ := restoredCall fit rk shape dec
        (shapeW.trans (Expr.mkAppN_append (.const n us) ds is))
        (fun a ha' => by
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha'
          rw [← key u hu]
          exact (Expr.WScoped.replaceFVars (fun i z hz => (hscope i z hz).1)
            (Expr.WScoped.mono (Nat.le_trans ha dep) (dsScope u hu))).fvarsBelow)
        hscope hnone read binders body hfit strip eqBody head
        (fun eq => by
          rw [List.length_map, List.length_take, Nat.min_eq_left (by omega : np ≤ w.getAppArgs.length)]
          exact nestArity n np cs r.cls eq.symm outside container) hit ind
      have idxEq : is.map (eval (I.heads M) (I.recAssign ls) (setFs σ₁ d ys) ρ₀) = r.indices ys :=
        (List.map_congr_left fun a ha => act _ (List.mem_of_mem_drop ha) (free' _ ha)).trans iz.symm
      have valEq : ∀ a ∈ ds, eval (I.heads M) (I.recAssign ls) (setFs σ₁ d ys) ρ₀ a =
          eval (I.heads M) (I.recAssign ls) σ ρ₀ a :=
        fun a h => eval_congr_σ (fun i lt => sEq i (Nat.lt_of_lt_of_le lt ha)) _ (dsScope a h).fvarsBelow
      have valEq' : ∀ a ∈ ds, eval (I.heads M) (I.recAssign ls) (setFs τ₁ d ys) ρ₀ a =
          eval (I.heads M) (I.recAssign ls) τ ρ₀ a :=
        fun a h => eval_congr_σ (fun i lt => tEq i (Nat.lt_of_lt_of_le lt ha)) _ (dsScope a h).fvarsBelow
      have ⟨small, den⟩ := (meaning oks wds).2 ys (vEq.symm ▸ hy)
      have ⟨full, den'⟩ := (meaning okt wdt).2 ys hy
      have hm := member hy
      rw [shapeW, eval_mkAppN_appList, eval_const, List.map_append, idxEq, List.map_congr_left valEq] at hm
      have count : is.length = (I.row r.cls).nIdx := by
        rw [← List.length_map (f := eval (I.heads M) (I.recAssign ls) (setFs σ₁ d ys) ρ₀), idxEq]
        cases valid with | intro h _ => exact h.length_eq
      subst n
      refine .nested tree memN ancEq walk (fun a h => ?_) valEq valEq' (shapeW ▸ den) (shapeW ▸ den') count idxEq hm matching
      have fr := Frame.getAppArgs body a (List.mem_of_mem_take h)
      exact ⟨⟨dsScope a h, fr.2⟩,
        fvarsUnder (dsScope a h) (fun i hi => sEq i (Nat.lt_of_lt_of_le hi ha))
          (FvarsOk.getAppArgs small (List.mem_of_mem_take h)),
        fvarsUnder (dsScope a h) (fun i hi => tEq i (Nat.lt_of_lt_of_le hi ha))
          (FvarsOk.getAppArgs full (List.mem_of_mem_take h))⟩
end ConLeche.Model.IndSig
