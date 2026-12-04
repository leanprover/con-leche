module

public import ConLeche.Rules.Rel
public import ConLeche.Verify.Inductives.PosDeriv
import ConLeche.Verify.Rules.Bridge
import ConLeche.Verify.EnvExt.Reads

public section

/-!
# The walked telescope, declaratively (task #646)

The positivity walk replaces each field domain of a constructor's crest by its walked form: the
domain's weak head normal form, and under a Π the walked body (`PosD`'s field rules: `const`
keeps the domain or its reduct, `pi` walks the body, the hole and container rules keep the
reduct).  `WalkDom` states that over the rules tier: a walked domain is a reduct of the
domain (`Rules.Red`), or a reduct's Π with a walked body.  `WalkTele` reads a telescope field
by field, each field opened at its level.  `posD_walk` derives both from the run's derivation
(`whnf_bridge` at every whnf step).
-/

namespace ConLeche

/-- **A walked field domain at depth `d`** (see the module docstring). -/
inductive WalkDom (env : Env) : Nat → Expr → Expr → Prop where
  /-- a reduct of the domain -/
  | red {d : Nat} {e w : Expr} : Rules.Red env d e w → WalkDom env d e w
  /-- a reduct's Π, its body walked at the next level -/
  | pi {d : Nat} {e a b nb : Expr} : Rules.Red env d e (.forallE a b) →
      WalkDom env (d + 1) (b.instantiate1 (.fvar d a)) nb →
      WalkDom env d e (.forallE a (nb.abstract1 d))

/-- **A walked telescope**: `n` fields from depth `d`, each walked (`WalkDom`), the rest opened
at the field's variable; `res` the opened rest past them. -/
inductive WalkTele (env : Env) : Nat → Nat → Expr → List Expr → Expr → Prop where
  | nil {d : Nat} {cur : Expr} : WalkTele env d 0 cur [] cur
  | cons {d n : Nat} {a b nd res : Expr} {nds : List Expr} :
      WalkDom env d a nd → WalkTele env (d + 1) n (b.instantiate1 (.fvar d a)) nds res →
      WalkTele env d (n + 1) (.forallE a b) (nd :: nds) res

/-- Instantiating at a variable makes no binder. -/
theorem stripPis_of_instantiate1_fvar {i : Nat} {ty : Expr} :
    ∀ (k : Nat) {e : Expr} (j : Nat), ((e.instantiate1 (.fvar i ty) j).stripPis k).isSome = true →
      (e.stripPis k).isSome = true
  | 0, _, _, _ => by simp [Expr.stripPis]
  | k + 1, .forallE a b, j, h => by
    simp only [Expr.instantiate1, Expr.stripPis, Option.isSome_map] at h ⊢
    exact stripPis_of_instantiate1_fvar k (j + 1) h
  | k + 1, .bvar n, j, h => by
    simp only [Expr.instantiate1] at h
    split at h
    · simp [Expr.stripPis] at h
    · split at h <;> simp [Expr.stripPis] at h
  | _ + 1, .fvar _ _, _, h | _ + 1, .sort _, _, h | _ + 1, .const _ _, _, h
  | _ + 1, .app _ _, _, h | _ + 1, .lam _ _, _, h | _ + 1, .letE _ _ _, _, h
  | _ + 1, .lit _, _, h | _ + 1, .proj _ _ _, _, h => by
    simp [Expr.instantiate1, Expr.stripPis] at h

/-- A walked telescope has one output per field. -/
theorem WalkTele.length {env : Env} : ∀ {d n : Nat} {e : Expr} {nds : List Expr} {res : Expr},
    WalkTele env d n e nds res → nds.length = n
  | _, _, _, _, _, .nil => rfl
  | _, _, _, _, _, .cons _ h => by simp [h.length]

/-- A walked telescope's input has its fields' binders. -/
theorem WalkTele.stripPis {env : Env} : ∀ {d n : Nat} {e : Expr} {nds : List Expr} {res : Expr},
    WalkTele env d n e nds res → (e.stripPis n).isSome = true
  | _, _, _, _, _, .nil => by simp [Expr.stripPis]
  | _, _, _, _, _, .cons (d := d) (a := a) _ h => by
    simp only [Expr.stripPis, Option.isSome_map]
    exact stripPis_of_instantiate1_fvar _ 0 h.stripPis

/-- **The positivity derivation is a walk** (see the module docstring), its outputs resolving
where its inputs do. -/
theorem posD_walk {env : Env} {ctx : NestCtx}
    (hwr : ∀ d e w, (pureOps .verified).whnf env d e = .ok w → e.constsResolve env = true →
      w.constsResolve env = true) :
    ∀ {J : PosJ} {ts : List PosTree}, PosD (pureOps .verified) env ctx J ts → match J with
      | .field _ dep _ e _ nf => WalkDom env dep e nf ∧
          (e.constsResolve env = true → nf.constsResolve env = true)
      | .tele _ base nF j cur _ nds res => WalkTele env (base + j) nF cur nds res ∧
          (cur.constsResolve env = true → ∀ nd ∈ nds, nd.constsResolve env = true)
      | _ => True := by
  have hb : ∀ {d e w}, (pureOps .verified).whnf env d e = .ok w → Rules.Red env d e w :=
    fun hw => Rules.whnf_bridge hw
  intro J ts h
  induction h with
  | @const prog dep kb e w hw hocc =>
    dsimp only
    split
    · exact ⟨.red (hb hw), hwr _ _ _ hw⟩
    · exact ⟨.red .refl, id⟩
  | @pi prog dep kb e a b k nb ts hw hocc ha hb' ihb =>
    refine ⟨.pi (hb hw) ihb.1, fun he => ?_⟩
    obtain ⟨haR, hbR⟩ := Verify.res_forall.mp (hwr _ _ _ hw he)
    exact Verify.res_forall.mpr ⟨haR, Verify.res_abstract1 dep nb 0 (ihb.2 (Verify.res_open haR hbR))⟩
  | hole hw => exact ⟨.red (hb hw), hwr _ _ _ hw⟩
  | frameHole hw => exact ⟨.red (hb hw), hwr _ _ _ hw⟩
  | contNew hw => exact ⟨.red (hb hw), hwr _ _ _ hw⟩
  | contHit hw => exact ⟨.red (hb hw), hwr _ _ _ hw⟩
  | frame => trivial
  | ctorsNil => trivial
  | ctorsCons => trivial
  | teleNil => exact ⟨.nil, fun _ _ h => nomatch h⟩
  | @teleCons prog base nF j a b k nd ks nds res ts ts' ha hb' iha ihb =>
    refine ⟨.cons iha.1 (by rw [show base + j + 1 = base + (j + 1) by omega]; exact ihb.1),
      fun hc x hx => ?_⟩
    obtain ⟨haR, hbR⟩ := Verify.res_forall.mp hc
    rcases List.mem_cons.mp hx with rfl | hx
    · exact iha.2 haR
    · exact ihb.2 (Verify.res_open haR hbR) x hx
  | seed => trivial

end ConLeche
