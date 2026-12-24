module

public import ConLeche.Modular
public import ConLeche.Verify.Locality.Knot
public import ConLeche.Kernel.Inductives.BlockTail

@[expose] public section

/-!
# The names the inductive block's check makes its terms of

The block's check rearranges the terms it is given: it opens and closes telescopes, abstracts the
block's types to variables and back, and generates the recursors.  Each of these operations keeps
to the names of its inputs (`Sc N`).
-/

namespace ConLeche.Verify

open ConLeche

variable {N : Name → Prop}

/-- Every expression of the list mentions names of `N` only. -/
abbrev ScAll (N : Name → Prop) (l : List Expr) : Prop := ∀ e ∈ l, Sc N e

theorem scAll_nil : ScAll N [] := fun _ h => nomatch h

theorem scAll_cons {e : Expr} {l : List Expr} : ScAll N (e :: l) ↔ Sc N e ∧ ScAll N l := by
  simp [ScAll]

theorem scAll_append {l l' : List Expr} : ScAll N (l ++ l') ↔ ScAll N l ∧ ScAll N l' := by
  simp only [ScAll, List.mem_append, or_imp, forall_and]

theorem scAll_map {α : Type} {f : α → Expr} {l : List α} :
    ScAll N (l.map f) ↔ ∀ a ∈ l, Sc N (f a) := by simp [ScAll]

theorem ScAll.take {l : List Expr} (h : ScAll N l) (n : Nat) : ScAll N (l.take n) :=
  fun e he => h e (List.mem_of_mem_take he)

theorem ScAll.drop {l : List Expr} (h : ScAll N l) (n : Nat) : ScAll N (l.drop n) :=
  fun e he => h e (List.mem_of_mem_drop he)

theorem ScAll.get? {l : List Expr} (h : ScAll N l) {i : Nat} {e : Expr} (he : l[i]? = some e) :
    Sc N e := h e (List.mem_of_getElem? he)

theorem sc_default : Sc N (default : Expr) := trivial

theorem ScAll.getD {l : List Expr} (h : ScAll N l) (i : Nat) : Sc N (l.getD i default) :=
  res_getD h sc_default

theorem sc_fvarTypeD {e : Expr} (h : Sc N e) : Sc N e.fvarTypeD := by
  cases e <;> exact h

/-- A term mentions what `Expr.readNames` lists. -/
theorem sc_of_readNames : ∀ {e : Expr}, (∀ n ∈ e.readNames, N n) → Sc N e := by
  intro e
  induction e with
  | bvar _ => exact fun _ => trivial
  | sort _ => exact fun _ => trivial
  | const n _ => exact fun h => h n List.mem_cons_self
  | lit l =>
    cases l <;> intro h <;> simp only [Expr.readNames, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at h <;> exact h
  | fvar _ _ ih => exact ih
  | app _ _ i1 i2 | lam _ _ i1 i2 | forallE _ _ i1 i2 =>
    exact fun h => ⟨i1 fun n hn => h n (List.mem_append_left _ hn),
      i2 fun n hn => h n (List.mem_append_right _ hn)⟩
  | letE _ _ _ i1 i2 i3 =>
    exact fun h => ⟨i1 fun n hn => h n (List.mem_append_left _ (List.mem_append_left _ hn)),
      i2 fun n hn => h n (List.mem_append_left _ (List.mem_append_right _ hn)),
      i3 fun n hn => h n (List.mem_append_right _ hn)⟩
  | proj s _ _ ih =>
    exact fun h => ⟨h s List.mem_cons_self, ih fun n hn => h n (List.mem_cons_of_mem _ hn)⟩

/-! ## Telescopes -/

theorem sc_stripPis : ∀ {n : Nat} {e : Expr} {ds : List Expr} {b : Expr}, Sc N e →
    e.stripPis n = some (ds, b) → ScAll N ds ∧ Sc N b
  | 0, e, ds, b, he, h => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨scAll_nil, he⟩
  | n + 1, .forallE t c, ds, b, he, h => by
    simp only [Expr.stripPis, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
    obtain ⟨ds', b', h, rfl, rfl⟩ := h
    have := sc_stripPis he.2 h
    exact ⟨scAll_cons.mpr ⟨he.1, this.1⟩, this.2⟩
  | _ + 1, .bvar _, _, _, _, h | _ + 1, .fvar .., _, _, _, h | _ + 1, .sort _, _, _, _, h
  | _ + 1, .const .., _, _, _, h | _ + 1, .app .., _, _, _, h | _ + 1, .lam .., _, _, _, h
  | _ + 1, .letE .., _, _, _, h | _ + 1, .lit _, _, _, _, h | _ + 1, .proj .., _, _, _, h =>
    nomatch h

theorem sc_stripLams : ∀ {n : Nat} {e : Expr} {ds : List Expr} {b : Expr}, Sc N e →
    e.stripLams n = some (ds, b) → ScAll N ds ∧ Sc N b
  | 0, e, ds, b, he, h => by
    simp only [Expr.stripLams, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨scAll_nil, he⟩
  | n + 1, .lam t c, ds, b, he, h => by
    simp only [Expr.stripLams, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
    obtain ⟨ds', b', h, rfl, rfl⟩ := h
    have := sc_stripLams he.2 h
    exact ⟨scAll_cons.mpr ⟨he.1, this.1⟩, this.2⟩
  | _ + 1, .bvar _, _, _, _, h | _ + 1, .fvar .., _, _, _, h | _ + 1, .sort _, _, _, _, h
  | _ + 1, .const .., _, _, _, h | _ + 1, .app .., _, _, _, h | _ + 1, .forallE .., _, _, _, h
  | _ + 1, .letE .., _, _, _, h | _ + 1, .lit _, _, _, _, h | _ + 1, .proj .., _, _, _, h =>
    nomatch h

theorem sc_openPis : ∀ {n : Nat} {e : Expr} {i : Nat} {fvs : List Expr} {b : Expr}, Sc N e →
    openPisAtFvars n e i = some (fvs, b) → ScAll N fvs ∧ Sc N b
  | 0, e, i, fvs, b, he, h => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨scAll_nil, he⟩
  | n + 1, .forallE t c, i, fvs, b, he, h => by
    simp only [openPisAtFvars] at h
    split at h
    · rename_i fvs' e' heq
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := sc_openPis (res_open he.1 he.2) heq
      exact ⟨scAll_cons.mpr ⟨he.1, this.1⟩, this.2⟩
    · exact nomatch h
  | _ + 1, .bvar _, _, _, _, _, h | _ + 1, .fvar .., _, _, _, _, h | _ + 1, .sort _, _, _, _, _, h
  | _ + 1, .const .., _, _, _, _, h | _ + 1, .app .., _, _, _, _, h
  | _ + 1, .lam .., _, _, _, _, h | _ + 1, .letE .., _, _, _, _, h | _ + 1, .lit _, _, _, _, _, h
  | _ + 1, .proj .., _, _, _, _, h => nomatch h

theorem sc_piBinders : ∀ {e : Expr}, Sc N e → ScAll N e.piBinders.1 ∧ Sc N e.piBinders.2 := by
  intro e
  induction e with
  | forallE t b _ ih => exact fun h => ⟨scAll_cons.mpr ⟨h.1, (ih h.2).1⟩, (ih h.2).2⟩
  | _ => exact fun h => ⟨scAll_nil, h⟩

theorem sc_closeTelescope : ∀ {l : List Expr} {i : Nat} {b : Expr}, ScAll N l → Sc N b →
    Sc N (closeTelescope l i b)
  | [], _, _, _, hb => hb
  | _ :: _, _, _, hl, hb =>
    have h := scAll_cons.mp hl
    ⟨h.1, res_abstract1 _ _ _ (sc_closeTelescope h.2 hb)⟩

theorem sc_closeLams : ∀ {l : List Expr} {i : Nat} {b : Expr}, ScAll N l → Sc N b →
    Sc N (closeLams l i b)
  | [], _, _, _, hb => hb
  | _ :: _, _, _, hl, hb =>
    have h := scAll_cons.mp hl
    ⟨h.1, res_abstract1 _ _ _ (sc_closeLams h.2 hb)⟩

theorem sc_instPisWith : ∀ {as : List Expr} {e r : Expr}, ScAll N as → Sc N e →
    instPisWith as e = some r → Sc N r
  | [], _, _, _, he, h => Option.some.inj h ▸ he
  | _ :: _, .forallE _ b, _, ha, he, h =>
    have h' := scAll_cons.mp ha
    sc_instPisWith h'.2 (res_instantiate1 h'.1 b 0 he.2) h
  | _ :: _, .bvar _, _, _, _, h | _ :: _, .fvar .., _, _, _, h | _ :: _, .sort _, _, _, _, h
  | _ :: _, .const .., _, _, _, h | _ :: _, .app .., _, _, _, h | _ :: _, .lam .., _, _, _, h
  | _ :: _, .letE .., _, _, _, h | _ :: _, .lit _, _, _, _, h | _ :: _, .proj .., _, _, _, h =>
    nomatch h

theorem sc_piDomsWith : ∀ {as : List Expr} {e : Expr} {r : List Expr}, ScAll N as → Sc N e →
    targetPiDomsWith as e = some r → ScAll N r
  | [], _, _, _, _, h => Option.some.inj h ▸ scAll_nil
  | a :: as, .forallE d b, r, ha, he, h => by
    have h' := scAll_cons.mp ha
    simp only [targetPiDomsWith, Functor.map, Option.map_eq_some_iff] at h
    obtain ⟨r', hr, rfl⟩ := h
    exact scAll_cons.mpr ⟨he.1, sc_piDomsWith h'.2 (res_instantiate1 h'.1 b 0 he.2) hr⟩
  | _ :: _, .bvar _, _, _, _, h | _ :: _, .fvar .., _, _, _, h | _ :: _, .sort _, _, _, _, h
  | _ :: _, .const .., _, _, _, h | _ :: _, .app .., _, _, _, h | _ :: _, .lam .., _, _, _, h
  | _ :: _, .letE .., _, _, _, h | _ :: _, .lit _, _, _, _, h | _ :: _, .proj .., _, _, _, h =>
    nomatch h

/-! ## Replacements -/

theorem sc_replaceFVars {f : Nat → Option Expr} (hf : ∀ i x, f i = some x → Sc N x) :
    ∀ {e : Expr}, Sc N e → Sc N (e.replaceFVars f) := by
  intro e
  induction e with
  | fvar i ty _ =>
    intro h
    simp only [Expr.replaceFVars]
    cases hi : f i with
    | none => exact h
    | some x => exact hf i x hi
  | app f a ih1 ih2 => exact fun h => ⟨ih1 h.1, ih2 h.2⟩
  | lam t b ih1 ih2 => exact fun h => ⟨ih1 h.1, ih2 h.2⟩
  | forallE t b ih1 ih2 => exact fun h => ⟨ih1 h.1, ih2 h.2⟩
  | letE t v b ih1 ih2 ih3 => exact fun h => ⟨ih1 h.1, ih2 h.2.1, ih3 h.2.2⟩
  | proj s i e ih => exact fun h => ⟨h.1, ih h.2⟩
  | _ => exact fun h => h

theorem sc_replaceApps {f : Name → List Level → Option Expr} (hf : ∀ c us x, f c us = some x → Sc N x)
    (b n : Nat) : ∀ {e : Expr}, Sc N e → Sc N (e.replaceApps f b n) := by
  have key : ∀ {e e' : Expr}, Sc N e' → Sc N ((e.appHole? f b n).getD e') := by
    intro e e' h
    cases hx : e.appHole? f b n with
    | none => exact h
    | some x =>
      simp only [Expr.appHole?, Option.bind_eq_some_iff] at hx
      obtain ⟨p, -, hx⟩ := hx
      exact hf _ _ x hx
  intro e
  induction e with
  | app f a ih1 ih2 => exact fun h => key ⟨ih1 h.1, ih2 h.2⟩
  | const c us => exact fun h => key h
  | lam t b ih1 ih2 => exact fun h => ⟨ih1 h.1, ih2 h.2⟩
  | forallE t b ih1 ih2 => exact fun h => ⟨ih1 h.1, ih2 h.2⟩
  | letE t v b ih1 ih2 ih3 => exact fun h => ⟨ih1 h.1, ih2 h.2.1, ih3 h.2.2⟩
  | proj s i e ih => exact fun h => ⟨h.1, ih h.2⟩
  | _ => exact fun h => h

theorem sc_targetAbs {names : List Name} {lvls : List Level} {holes : List Expr}
    (hh : ScAll N holes) : ∀ {e : Expr}, Sc N e → Sc N (targetAbs names lvls holes e) := by
  intro e
  induction e with
  | const n us =>
    intro h
    simp only [targetAbs]
    split
    · split
      · exact res_getD hh h
      · exact h
    · exact h
  | app f a ih1 ih2 => exact fun h => ⟨ih1 h.1, ih2 h.2⟩
  | lam t b ih1 ih2 => exact fun h => ⟨ih1 h.1, ih2 h.2⟩
  | forallE t b ih1 ih2 => exact fun h => ⟨ih1 h.1, ih2 h.2⟩
  | letE t v b ih1 ih2 ih3 => exact fun h => ⟨ih1 h.1, ih2 h.2.1, ih3 h.2.2⟩
  | proj s i e ih => exact fun h => ⟨h.1, ih h.2⟩
  | _ => exact fun h => h

theorem sc_targetHoles {tys : List Expr} (h : ScAll N tys) (base : Nat) :
    ScAll N (targetHoles tys base) :=
  scAll_map.mpr fun t _ => h.getD t

theorem sc_canonParams {pfvs : List Expr} (hp : ScAll N pfvs) {e : Expr} (he : Sc N e) :
    Sc N (targetCanonParams pfvs e) :=
  sc_replaceFVars (fun _ _ h => hp.get? h) he

theorem sc_liftLooseBVars (k : Nat) : ∀ {e : Expr} (c : Nat), Sc N e →
    Sc N (Expr.liftLooseBVars k c e) := by
  intro e
  induction e with
  | bvar i => intro c _; simp only [Expr.liftLooseBVars]; split <;> trivial
  | app f a ih1 ih2 => exact fun c h => ⟨ih1 c h.1, ih2 c h.2⟩
  | lam t b ih1 ih2 => exact fun c h => ⟨ih1 c h.1, ih2 _ h.2⟩
  | forallE t b ih1 ih2 => exact fun c h => ⟨ih1 c h.1, ih2 _ h.2⟩
  | letE t v b ih1 ih2 ih3 => exact fun c h => ⟨ih1 c h.1, ih2 c h.2.1, ih3 _ h.2.2⟩
  | proj s i e ih => exact fun c h => ⟨h.1, ih c h.2⟩
  | _ => exact fun _ h => h

theorem sc_instantiateLift {vs : List Expr} (hv : ScAll N vs) : ∀ {e : Expr} (d : Nat), Sc N e →
    Sc N (e.instantiateLift vs d) := by
  intro e
  induction e with
  | bvar i =>
    intro d _
    simp only [Expr.instantiateLift]
    split
    · trivial
    · split
      · exact sc_liftLooseBVars _ _ (hv _ (List.getElem_mem _))
      · trivial
  | app f a ih1 ih2 => exact fun c h => ⟨ih1 c h.1, ih2 c h.2⟩
  | lam t b ih1 ih2 => exact fun c h => ⟨ih1 c h.1, ih2 _ h.2⟩
  | forallE t b ih1 ih2 => exact fun c h => ⟨ih1 c h.1, ih2 _ h.2⟩
  | letE t v b ih1 ih2 ih3 => exact fun c h => ⟨ih1 c h.1, ih2 c h.2.1, ih3 _ h.2.2⟩
  | proj s i e ih => exact fun c h => ⟨h.1, ih c h.2⟩
  | _ => exact fun _ h => h

theorem sc_abstractPrefix : ∀ (k c : Nat) {e : Expr}, Sc N e → Sc N (e.abstractPrefix k c)
  | 0, _, _, h => h
  | k + 1, c, e, h => sc_abstractPrefix k (c + 1) (res_abstract1 k e c h)

/-! ## The projections' bodies -/

theorem sc_structProjBodiesGo {T : Name} (hT : N T) : ∀ {k i : Nat} {vs : List Expr} {e : Expr}
    {r : List Expr}, ScAll N vs → Sc N e → structProjBodiesGo T vs k i e = some r → ScAll N r
  | 0, _, _, _, _, _, _, h => by
    simp only [structProjBodiesGo, Option.some.injEq] at h; exact h ▸ scAll_nil
  | k + 1, i, vs, .forallE d b, r, hv, he, h => by
    simp only [structProjBodiesGo, Option.map_eq_some_iff] at h
    obtain ⟨r', h, rfl⟩ := h
    exact scAll_cons.mpr ⟨sc_instantiateLift hv 0 he.1,
      sc_structProjBodiesGo hT (scAll_cons.mpr ⟨show Sc N (structProjArgP T i) from ⟨hT, trivial⟩, hv⟩) he.2 h⟩
  | _ + 1, _, _, .bvar _, _, _, _, h | _ + 1, _, _, .fvar .., _, _, _, h
  | _ + 1, _, _, .sort _, _, _, _, h | _ + 1, _, _, .const .., _, _, _, h
  | _ + 1, _, _, .app .., _, _, _, h | _ + 1, _, _, .lam .., _, _, _, h
  | _ + 1, _, _, .letE .., _, _, _, h | _ + 1, _, _, .lit _, _, _, _, h
  | _ + 1, _, _, .proj .., _, _, _, h => by simp [structProjBodiesGo] at h

theorem sc_structProjBodies {T : Name} (hT : N T) {nP nF : Nat} {cty : Expr} (hc : Sc N cty)
    {bs : Array Expr} (h : structProjBodies T nP nF cty = some bs) : ScAll N bs.toList := by
  unfold structProjBodies at h
  split at h
  · rename_i ds r hs
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨l, hl, rfl⟩ := h
    refine sc_structProjBodiesGo hT (fun e he => ?_) (sc_stripPis hc hs).2 hl
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp he)
    trivial
  · exact nomatch h

end ConLeche.Verify
