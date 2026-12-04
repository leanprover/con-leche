module

public import ConLeche.Kernel.Inductives.GenRec
public import ConLeche.Verify.Inductives.NestCallSyn
import ConLeche.Verify.ExceptBind
import ConLeche.Verify.Inductives.GenK53Rename
import ConLeche.Verify.IndFrame
import ConLeche.Verify.InferLeaves

public section

/-!
# The generator's field kinds are the walk's (task #646)

The generator classifies a field of a class's constructor as recursive when its opened domain in
the walked telescope `tyN` names a member (`classFieldsOf`); the positivity walk classifies the
same field by its own derivation, and its U4 check reads that classification.  At a member's
constructor `tyN` is the walk's outputs `nds` closed and read back (every member hole replaced by
its member's application), so the generator's ordinary fields are exactly the fields whose
output names no hole and no member:

* `classFieldsOf_kind` — the generator's kind is ordinary iff the opened domain names no member;
* `nestOcc_replaceFVars_free`, `nestOcc_replaceFVars_occ` — reading back keeps a hole-free
  term member-free, and turns a hole into a member occurrence;
* `walkKind_iff` — the two together, at the `l`-th field.
-/

namespace ConLeche

/-- **The generator's kinds** (`classFieldsOf`): field `l` is ordinary iff its opened domain names
no member. -/
theorem classFieldsOf_kind {p : BlockShape} {ctor : Name} {ihs : List (Nat × Nat)} :
    ∀ (i : Nat) (fvs : List Expr) (ks : List ClassField),
      classFieldsOf (m := CheckM) p ctor ihs i fvs = .ok ks →
      ∀ l x, fvs[l]? = some x →
        (ks.getD l .ordinary = .ordinary ↔ x.fvarTypeD.nestOcc p.memberNames 0 0 = false)
  | i, [], ks, h, l, x, hx => nomatch hx
  | i, f :: fs, ks, h, l, x, hx => by
    unfold classFieldsOf at h
    dsimp only at h
    have tail : ∀ k' : ClassField, (classFieldsOf (m := CheckM) p ctor ihs (i + 1) fs >>=
        fun ks' => pure (k' :: ks')) = Except.ok ks →
        ks.getD 0 .ordinary = k' ∧ ∃ ks', classFieldsOf (m := CheckM) p ctor ihs (i + 1) fs =
          .ok ks' ∧ ∀ l, ks.getD (l + 1) .ordinary = ks'.getD l .ordinary := by
      intro k' hk
      obtain ⟨ks', hks', hk⟩ := exceptBind_ok hk
      simp only [pure, Except.pure, Except.ok.injEq] at hk
      subst hk
      exact ⟨rfl, ks', hks', fun _ => rfl⟩
    have step : ∀ k', (classFieldsOf (m := CheckM) p ctor ihs (i + 1) fs >>=
        fun ks' => pure (k' :: ks')) = Except.ok ks →
        (k' = .ordinary ↔ f.fvarTypeD.nestOcc p.memberNames 0 0 = false) →
        (ks.getD l .ordinary = .ordinary ↔ x.fvarTypeD.nestOcc p.memberNames 0 0 = false) := by
      intro k' hk hk'
      obtain ⟨h0, ks', hks', hS⟩ := tail k' hk
      cases l with
      | zero =>
        obtain rfl : f = x := by simpa using hx
        rw [h0]; exact hk'
      | succ l =>
        rw [hS l]
        exact classFieldsOf_kind (i + 1) fs ks' hks' l x (by simpa using hx)
    split at h
    · rename_i hocc _
      obtain ⟨k', hk', h⟩ := exceptBind_ok h
      simp only [pure, Except.pure, Except.ok.injEq] at hk'
      subst hk'
      exact step _ h (by simp [hocc])
    · rename_i hocc _
      obtain ⟨k', hk', h⟩ := exceptBind_ok h
      simp only [pure, Except.pure, Except.ok.injEq] at hk'
      subst hk'
      exact step _ h (by simp [hocc])
    · obtain ⟨k', hk', -⟩ := exceptBind_ok h
      simp [throw, throwThe, MonadExceptOf.throw] at hk'

/-- **Reading back keeps a hole-free term member-free**: a term naming no member and no variable
in `lo ..< hi`, every other replaced variable's image naming no member. -/
theorem nestOcc_replaceFVars_free {names : List Name} {lo hi : Nat} {g : Nat → Option Expr}
    (hg : ∀ i y, g i = some y → ¬ (lo ≤ i ∧ i < hi) → y.nestOcc names 0 0 = false) :
    ∀ (e : Expr), e.nestOcc names lo hi = false → (e.replaceFVars g).nestOcc names 0 0 = false
  | .bvar _, _ => rfl
  | .fvar i ty, h => by
    simp only [Expr.nestOcc, decide_eq_false_iff_not] at h
    simp only [Expr.replaceFVars]
    cases hgi : g i with
    | none => simp [Expr.nestOcc]
    | some y => exact hg i y hgi h
  | .sort _, _ => rfl
  | .const _ _, h => h
  | .lit _, _ => rfl
  | .app f a, h => by
    simp only [Expr.nestOcc, Bool.or_eq_false_iff] at h
    simp only [Expr.replaceFVars, Expr.nestOcc, Bool.or_eq_false_iff]
    exact ⟨nestOcc_replaceFVars_free hg f h.1, nestOcc_replaceFVars_free hg a h.2⟩
  | .lam t b, h => by
    simp only [Expr.nestOcc, Bool.or_eq_false_iff] at h
    simp only [Expr.replaceFVars, Expr.nestOcc, Bool.or_eq_false_iff]
    exact ⟨nestOcc_replaceFVars_free hg t h.1, nestOcc_replaceFVars_free hg b h.2⟩
  | .forallE t b, h => by
    simp only [Expr.nestOcc, Bool.or_eq_false_iff] at h
    simp only [Expr.replaceFVars, Expr.nestOcc, Bool.or_eq_false_iff]
    exact ⟨nestOcc_replaceFVars_free hg t h.1, nestOcc_replaceFVars_free hg b h.2⟩
  | .letE t v b, h => by
    simp only [Expr.nestOcc, Bool.or_eq_false_iff] at h
    simp only [Expr.replaceFVars, Expr.nestOcc, Bool.or_eq_false_iff]
    exact ⟨⟨nestOcc_replaceFVars_free hg t h.1.1, nestOcc_replaceFVars_free hg v h.1.2⟩,
      nestOcc_replaceFVars_free hg b h.2⟩
  | .proj _ _ e, h => by
    simp only [Expr.nestOcc] at h
    simp only [Expr.replaceFVars, Expr.nestOcc]
    exact nestOcc_replaceFVars_free hg e h

/-- **Reading back turns a hole into a member occurrence**: every variable in `lo ..< hi` replaced
by a term naming a member. -/
theorem nestOcc_replaceFVars_occ {names : List Name} {lo hi : Nat} {g : Nat → Option Expr}
    (hg : ∀ i, lo ≤ i → i < hi → ∃ y, g i = some y ∧ y.nestOcc names 0 0 = true) :
    ∀ (e : Expr), e.nestOcc names lo hi = true → (e.replaceFVars g).nestOcc names 0 0 = true
  | .bvar _, h => nomatch h
  | .fvar i ty, h => by
    simp only [Expr.nestOcc, decide_eq_true_eq] at h
    obtain ⟨y, hy, hocc⟩ := hg i h.1 h.2
    simp only [Expr.replaceFVars, hy, Option.getD_some]
    exact hocc
  | .sort _, h => nomatch h
  | .const _ _, h => h
  | .lit _, h => nomatch h
  | .app f a, h => by
    simp only [Expr.nestOcc, Bool.or_eq_true] at h
    simp only [Expr.replaceFVars, Expr.nestOcc, Bool.or_eq_true]
    exact h.imp (nestOcc_replaceFVars_occ hg f) (nestOcc_replaceFVars_occ hg a)
  | .lam t b, h => by
    simp only [Expr.nestOcc, Bool.or_eq_true] at h
    simp only [Expr.replaceFVars, Expr.nestOcc, Bool.or_eq_true]
    exact h.imp (nestOcc_replaceFVars_occ hg t) (nestOcc_replaceFVars_occ hg b)
  | .forallE t b, h => by
    simp only [Expr.nestOcc, Bool.or_eq_true] at h
    simp only [Expr.replaceFVars, Expr.nestOcc, Bool.or_eq_true]
    exact h.imp (nestOcc_replaceFVars_occ hg t) (nestOcc_replaceFVars_occ hg b)
  | .letE t v b, h => by
    simp only [Expr.nestOcc, Bool.or_eq_true] at h
    simp only [Expr.replaceFVars, Expr.nestOcc, Bool.or_eq_true]
    exact h.imp (Or.imp (nestOcc_replaceFVars_occ hg t) (nestOcc_replaceFVars_occ hg v))
      (nestOcc_replaceFVars_occ hg b)
  | .proj _ _ e, h => by
    simp only [Expr.nestOcc] at h
    simp only [Expr.replaceFVars, Expr.nestOcc]
    exact nestOcc_replaceFVars_occ hg e h

/-- **The `l`-th field's kinds agree**: the walk's outputs `nds` closed at `hi` over `cur` and read
back by `f` (defined exactly on the holes `lo ..< hi`, each image a closed term naming a member),
opened at `hi` (`fvs`), then the generator's kinds (`classFieldsOf`); field `l`'s generator kind
is ordinary iff its output names no hole and no member. -/
theorem walkKind_iff {p : BlockShape} {ctor : Name} {ihs : List (Nat × Nat)}
    {nds : List Expr} {lo hi n : Nat} {cur o : Expr} {f : Nat → Option Expr}
    {fvs : List Expr} {ks : List ClassField}
    (hf : ∀ i, f i ≠ none ↔ lo ≤ i ∧ i < hi)
    (hfm : ∀ i y, f i = some y → y.nestOcc p.memberNames 0 0 = true)
    (hfc : ∀ i y, f i = some y → y.looseBVarsBounded 0 = true)
    (hn : ∀ nd ∈ nds, nd.looseBVarsBounded 0 = true) (hc : cur.looseBVarsBounded 0 = true)
    (hlen : n ≤ nds.length)
    (hop : openPisAtFvars n ((closeTelescope nds hi cur).replaceFVars f) hi = some (fvs, o))
    (hk : classFieldsOf (m := CheckM) p ctor ihs 0 fvs = .ok ks)
    {l : Nat} {nd : Expr} (hnd : nds[l]? = some nd) (hl : l < n) :
    ks.getD l .ordinary = .ordinary ↔ nd.nestOcc p.memberNames lo hi = false := by
  have hfv : fvs.length = n := Verify.openPisAtFvars_length n hop
  have hdoms := openPisAtFvars_targetPiDomsWith hop
  obtain ⟨x, hx⟩ : ∃ x, fvs[l]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hxc : ∀ y ∈ fvs, y.looseBVarsBounded 0 = true := by
    intro y hy
    obtain ⟨q, hq⟩ := List.getElem?_of_mem hy
    obtain ⟨ty, rfl⟩ := openPisAtFvars_index n _ hi hop q y hq
    rfl
  have hfhi : ∀ i, hi ≤ i → f i = none := by
    intro i hi'
    cases hfi : f i with
    | none => rfl
    | some y => exact absurd ((hf i).mp (by simp [hfi])).2 (by omega)
  obtain ⟨nd', hnd', hd⟩ := targetPiDomsWith_close nds hi cur f fvs _ hfhi hfc hxc hn hc
    (by omega) hdoms l x.fvarTypeD (by simp [hx])
  rw [hnd] at hnd'
  obtain rfl := Option.some.inj hnd'
  rw [classFieldsOf_kind 0 fvs ks hk l x hx, hd]
  -- the read-back at the `l`-th field: the holes to members, the first `l` fields to variables
  have hext : ∀ i y, extendF f hi (fvs.take l) i = some y →
      (lo ≤ i ∧ i < hi → y.nestOcc p.memberNames 0 0 = true) ∧
      (¬ (lo ≤ i ∧ i < hi) → y.nestOcc p.memberNames 0 0 = false) := by
    intro i y hy
    unfold extendF at hy
    split at hy
    · rename_i hin
      refine ⟨fun h => absurd h.2 (by omega), fun _ => ?_⟩
      have hy' : y ∈ fvs := List.mem_of_mem_take (List.mem_of_getElem? hy)
      obtain ⟨q, hq⟩ := List.getElem?_of_mem hy'
      obtain ⟨ty, rfl⟩ := openPisAtFvars_index n _ hi hop q y hq
      simp only [Expr.nestOcc, decide_eq_false_iff_not]
      have := (List.getElem?_eq_some_iff.mp hq).1
      omega
    · exact ⟨fun _ => hfm i y hy, fun hni => absurd ((hf i).mp (by simp [hy])) hni⟩
  constructor
  · intro h
    cases hocc : nd.nestOcc p.memberNames lo hi with
    | false => rfl
    | true =>
      have := nestOcc_replaceFVars_occ (g := extendF f hi (fvs.take l)) (fun i h1 h2 => by
        have hfi := (hf i).mpr ⟨h1, h2⟩
        obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hfi
        refine ⟨y, ?_, hfm i y hy⟩
        unfold extendF
        rw [ite_eq_right_iff.mpr (fun h => absurd h.2 (by omega))]; exact hy) nd hocc
      rw [h] at this; exact nomatch this
  · intro h
    exact nestOcc_replaceFVars_free (fun i y hy hni => (hext i y hy).2 hni) nd h

/-- **A field of the read-back walked telescope** is the walk's output read back: the holes by
`f`, the earlier fields at their variables. -/
theorem walk_readBack {nds : List Expr} {hi n : Nat} {cur o : Expr} {f : Nat → Option Expr}
    {fvs : List Expr} (hfhi : ∀ i, hi ≤ i → f i = none)
    (hfc : ∀ i y, f i = some y → y.looseBVarsBounded 0 = true)
    (hn : ∀ nd ∈ nds, nd.looseBVarsBounded 0 = true) (hc : cur.looseBVarsBounded 0 = true)
    (hlen : n ≤ nds.length)
    (hop : openPisAtFvars n ((closeTelescope nds hi cur).replaceFVars f) hi = some (fvs, o))
    {l : Nat} {nd : Expr} (hnd : nds[l]? = some nd) (hl : l < n) :
    ∃ x, fvs[l]? = some x ∧ x.fvarTypeD = nd.replaceFVars (extendF f hi (fvs.take l)) := by
  have hfv : fvs.length = n := Verify.openPisAtFvars_length n hop
  have hdoms := openPisAtFvars_targetPiDomsWith hop
  obtain ⟨x, hx⟩ : ∃ x, fvs[l]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hxc : ∀ y ∈ fvs, y.looseBVarsBounded 0 = true := by
    intro y hy
    obtain ⟨q, hq⟩ := List.getElem?_of_mem hy
    obtain ⟨ty, rfl⟩ := openPisAtFvars_index n _ hi hop q y hq
    rfl
  obtain ⟨nd', hnd', hd⟩ := targetPiDomsWith_close nds hi cur f fvs _ hfhi hfc hxc hn hc
    (by omega) hdoms l x.fvarTypeD (by simp [hx])
  rw [hnd] at hnd'
  obtain rfl := Option.some.inj hnd'
  exact ⟨x, hx, hd⟩

/-- A term headed by an occurrence has one. -/
theorem nestOcc_mkAppN_of_head {names : List Name} {lo hi : Nat} :
    ∀ (args : List Expr) {f : Expr}, f.nestOcc names lo hi = true →
      (Expr.mkAppN f args).nestOcc names lo hi = true
  | [], _, h => h
  | _ :: as, _, h => nestOcc_mkAppN_of_head as (by simp [Expr.nestOcc, h])

/-- **The root read-back** (`nestHoleImg ctx []`): defined exactly on the member holes, each image
the member's application to the parameters, so naming a member and bvar-closed when the
parameters are. -/
theorem nestHoleImg_nil_facts (ctx : NestCtx)
    (hpar : ∀ x ∈ ctx.params, x.looseBVarsBounded 0 = true) :
    (∀ i, nestHoleImg ctx [] i ≠ none ↔ ctx.nP ≤ i ∧ i < ctx.hiAt 0) ∧
    (∀ i y, nestHoleImg ctx [] i = some y → y.nestOcc ctx.names 0 0 = true) ∧
    (∀ i y, nestHoleImg ctx [] i = some y → y.looseBVarsBounded 0 = true) := by
  refine ⟨fun i => ?_, fun i y h => ?_, fun i y h => ?_⟩
  · simp only [nestHoleImg]; split <;> simp_all
  · simp only [nestHoleImg] at h
    split at h
    · rename_i hin
      cases h
      refine nestOcc_mkAppN_of_head _ ?_
      simp only [Expr.nestOcc, List.contains_iff_mem]
      have : i - ctx.nP < ctx.names.length := by simp only [NestCtx.hiAt] at hin; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this, Option.getD_some]
      exact List.getElem_mem this
    · cases h
  · simp only [nestHoleImg] at h
    split at h
    · cases h
      exact looseBVarsBounded_mkAppN rfl hpar
    · cases h

end ConLeche
