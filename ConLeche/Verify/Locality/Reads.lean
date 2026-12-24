module

public import ConLeche.Verify.ConstsAll
import ConLeche.Kernel.CoreDefs
public import ConLeche.Kernel.Install
import ConLeche.Verify.EnvWF
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.ByteLitExpr
import ConLeche.Verify.InstSpine

/-!
# The checker reads an environment only at the names it is given: the reads

`N` is a set of names on which two environments answer alike (`Agree`), closed under what the
constants stored at them mention.  A term that mentions names of `N` only (`Sc N`) reads the two
environments alike, and so does everything the checker makes of it.  This module has the
vocabulary, the closure of `Sc N` under the term operations the knot uses, and the knot's pure
readers.  The knot is `Verify/Locality/Knot.lean`, a declaration's whole check
`Verify/Locality/Record.lean`.
-/

@[expose] public section

namespace ConLeche.Verify

open ConLeche

/-- The expression mentions names of `N` only. -/
abbrev Sc (N : Name → Prop) (e : Expr) : Prop := e.constsAll N

/-- **What a stored constant mentions is in `N`**: its type; a definition's value; a constructor's
family; a former's constructors and the members of its block; a recursor's rules, each with its
constructor and what it fires at. -/
def ScEntry (N : Name → Prop) (ci : ConstantInfo) : Prop :=
  Sc N ci.toConstantVal.type ∧
    match ci with
    | .defnInfo _ v _ => Sc N v
    | .ctorInfo _ _ _ T => N T
    | .indInfo _ caps => (∀ c ∈ caps.ctors, N c) ∧ ∀ m ∈ caps.all, N m
    | .recInfo _ _ _ _ rules => ∀ r ∈ rules, N r.ctor ∧ Sc N r.rhs ∧
        ∀ lvls pins, r.fire = .nested lvls pins → ∀ p ∈ pins, Sc N p
    | _ => True

/-- What a projection table mentions is in `N`: its constructor's and its bodies' names. -/
def ScTable (N : Name → Prop) (t : ProjTable) : Prop := N t.ctor ∧ ∀ b ∈ t.bodies.toList, Sc N b

/-- **Two environments answer alike at the names of `N`, and `N` is closed**: with a name it has
those the constant and the table stored there mention, and those the checker's rules read past
them.  Neither environment need extend the other, and a name of `N` may be stored in neither. -/
structure Agree (N : Name → Prop) (env₁ env₂ : Env) : Prop where
  find : ∀ {n}, N n → env₂.find? n = env₁.find? n
  rawTable : ∀ {T}, N T → env₂.tables.find? (·.structName == T) =
    env₁.tables.find? (·.structName == T)
  stored : ∀ {n ci}, N n → env₁.find? n = some ci → ScEntry N ci
  storedTable : ∀ {T tbl}, N T → env₁.tables.find? (·.structName == T) = some tbl → ScTable N tbl
  /-- the literals' names stand together: `Nat.zero` reads as the literal `0` -/
  nat : N natName ∨ N natZeroName ∨ N natSuccName → N natName ∧ N natZeroName ∧ N natSuccName
  /-- what the comparisons on literals answer -/
  bool : N natBeqName ∨ N natBleName → N boolTrueName ∧ N boolFalseName
  /-- the old string-literal rule fires at `String.ofList` and reads these -/
  oldStr : N stringOfListName → N stringName ∧ N charOfNatName ∧ N charName

variable {N : Name → Prop} {env₁ env₂ : Env}

section Agree
variable (h : Agree N env₁ env₂)
include h

theorem Agree.table {T : Name} (hT : N T) : env₂.findTable? T = env₁.findTable? T := by
  unfold Env.findTable?
  rw [h.find hT, h.rawTable hT]

theorem Agree.type {n : Name} {ci : ConstantInfo} (hn : N n) (hf : env₁.find? n = some ci) :
    Sc N ci.toConstantVal.type := (h.stored hn hf).1

theorem Agree.value {n : Name} {cv : ConstantVal} {v : Expr} {hint : ReducibilityHint} (hn : N n)
    (hf : env₁.find? n = some (.defnInfo cv v hint)) : Sc N v := (h.stored hn hf).2

theorem Agree.family {n : Name} {cv : ConstantVal} {nP nF : Nat} {T : Name} (hn : N n)
    (hf : env₁.find? n = some (.ctorInfo cv nP nF T)) : N T := (h.stored hn hf).2

theorem Agree.group {n : Name} {cv : ConstantVal} {caps : IndCaps} (hn : N n)
    (hf : env₁.find? n = some (.indInfo cv caps)) :
    (∀ c ∈ caps.ctors, N c) ∧ ∀ m ∈ caps.all, N m := (h.stored hn hf).2

theorem Agree.rule {n : Name} {cv : ConstantVal} {mI rP : Nat} {isK : Bool} {rules : List RecRule}
    (hn : N n) (hf : env₁.find? n = some (.recInfo cv mI rP isK rules)) :
    ∀ r ∈ rules, N r.ctor ∧ Sc N r.rhs ∧ ∀ lvls pins, r.fire = .nested lvls pins →
      ∀ p ∈ pins, Sc N p := (h.stored hn hf).2

theorem Agree.entry {T : Name} {tbl : ProjTable} (hT : N T) (hf : env₁.findTable? T = some tbl) :
    N tbl.ctor ∧ ∀ b ∈ tbl.bodies.toList, Sc N b := by
  unfold Env.findTable? at hf
  split at hf
  · exact h.storedTable hT hf
  · exact nomatch hf

theorem Agree.findProj {T : Name} (hT : N T) (i : Nat) :
    env₂.findProj? T i = env₁.findProj? T i := by
  unfold Env.findProj?
  rw [h.table hT]

/-- **The same push on both sides**, of constants and tables that mention names of `N` only. -/
theorem Agree.push {L : List ConstantInfo} {Q : List ProjTable} (hL : ∀ c ∈ L, ScEntry N c)
    (hQ : ∀ t ∈ Q, ScTable N t) : Agree N (env₁.pushDelta L Q) (env₂.pushDelta L Q) where
  find {n} hn := by
    unfold Env.find? Env.pushDelta
    simp only [List.find?_append]
    exact congrArg (Option.or _) (h.find hn)
  rawTable {T} hT := by
    unfold Env.pushDelta
    simp only [List.find?_append]
    exact congrArg (Option.or _) (h.rawTable hT)
  stored {n ci} hn hf := by
    unfold Env.find? Env.pushDelta at hf
    simp only [List.find?_append, Option.or_eq_some_iff] at hf
    rcases hf with hf | ⟨-, hf⟩
    · exact hL ci (List.mem_reverse.mp (List.mem_of_find?_eq_some hf))
    · exact h.stored hn hf
  storedTable {T tbl} hT hf := by
    unfold Env.pushDelta at hf
    simp only [List.find?_append, Option.or_eq_some_iff] at hf
    rcases hf with hf | ⟨-, hf⟩
    · exact hQ tbl (List.mem_reverse.mp (List.mem_of_find?_eq_some hf))
    · exact h.storedTable hT hf
  nat := h.nat
  bool := h.bool
  oldStr := h.oldStr

/-- One constant. -/
theorem Agree.cons {c : ConstantInfo} (hc : ScEntry N c) :
    Agree N ⟨c :: env₁.consts, env₁.tables⟩ ⟨c :: env₂.consts, env₂.tables⟩ :=
  h.push (L := [c]) (Q := []) (fun _ hm => List.mem_singleton.mp hm ▸ hc) fun _ hm => nomatch hm

end Agree

/-- An entry's constructor is its table's. -/
theorem Agree.entryCtor (h : Agree N env₁ env₂) {T : Name} (hT : N T) {i : Nat} {e : ProjEntry}
    (hf : env₁.findProj? T i = some e) : N e.ctor := by
  obtain ⟨tbl, ht, -, rfl⟩ := Env.findProj?_some hf
  exact (h.entry hT ht).1

/-- An entry's structure is the one it is found at. -/
theorem findProj?_structName {env : Env} {T : Name} {i : Nat} {e : ProjEntry}
    (hf : env.findProj? T i = some e) : e.structName = T := by
  obtain ⟨tbl, ht, -, rfl⟩ := Env.findProj?_some hf
  show tbl.structName = T
  exact by simpa using (Env.findTable?_mem ht).2.1

/-! ## Resolution under the term operations -/

theorem res_instantiate1 {v : Expr} (hv : Sc N v) :
    ∀ (e : Expr) (k : Nat), Sc N e → Sc N (e.instantiate1 v k) := by
  intro e
  induction e <;> intro k h <;> simp_all [Expr.instantiate1, Expr.constsAll]
  case bvar i =>
    split
    · exact hv
    · split <;> simp [Expr.constsAll]

theorem res_abstract1 (d : Nat) :
    ∀ (e : Expr) (k : Nat), Sc N e → Sc N (e.abstract1 d k) := by
  intro e
  induction e <;> intro k h <;> simp_all [Expr.abstract1, Expr.constsAll]
  case fvar i ty =>
    split
    · simp [Expr.constsAll]
    · simpa [Expr.constsAll] using h

theorem res_mkAppN :
    ∀ {xs : List Expr} {f : Expr}, Sc N f → (∀ x ∈ xs, Sc N x) → Sc N (Expr.mkAppN f xs)
  | [], _, hf, _ => hf
  | x :: xs, f, hf, hxs => by
    simp only [Expr.mkAppN]
    refine res_mkAppN ?_ (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    exact ⟨hf, hxs x List.mem_cons_self⟩

theorem res_getAppArgs :
    ∀ {e : Expr}, Sc N e → ∀ x ∈ e.getAppArgs, Sc N x := by
  intro e
  induction e with
  | app f a ihf _ =>
    intro h x hx
    simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact ihf h.1 x hx
    · exact h.2
  | _ => intro _ x hx; simp [Expr.getAppArgs] at hx

theorem res_instSpine :
    ∀ {args : List Expr} (t : Nat) {e : Expr}, Sc N e → (∀ a ∈ args, Sc N a) →
      Sc N (Expr.instSpine args t e)
  | [], _, _, he, _ => he
  | a :: _as, t, e, he, hargs =>
    res_instSpine (t - 1) (res_instantiate1 (hargs a List.mem_cons_self) e t he)
      (fun a' ha' => hargs a' (List.mem_cons_of_mem _ ha'))

theorem res_instantiateList :
    ∀ {vs : List Expr}, (∀ v ∈ vs, Sc N v) → ∀ {e : Expr} (d : Nat), Sc N e →
      Sc N (e.instantiateList vs d)
  | [], _, e, d, he => by rw [Expr.instantiateList_nil]; exact he
  | v :: _vs, hvs, e, d, he => by
    rw [Expr.instantiateList_cons]
    exact res_instantiate1 (hvs v List.mem_cons_self) _ d
      (res_instantiateList (fun w hw => hvs w (List.mem_cons_of_mem _ hw)) (d + 1) he)

theorem res_inst (ks : List Name) (us : List Level) :
    ∀ {e : Expr}, Sc N e → Sc N (e.instantiateLevelParams ks us) := by
  intro e
  induction e <;> intro h <;> simp_all [Expr.instantiateLevelParams, Expr.constsAll]

theorem res_getAppFn : ∀ {e : Expr}, Sc N e → Sc N e.getAppFn
  | .app f _, h => res_getAppFn (e := f) h.1
  | .bvar _, h | .fvar _ _, h | .sort _, h | .const _ _, h | .lam _ _, h | .forallE _ _, h
  | .letE _ _ _, h | .lit _, h | .proj _ _ _, h => h

theorem res_piResult : ∀ {e : Expr}, Sc N e → Sc N e.piResult
  | .forallE _ b, h => res_piResult (e := b) h.2
  | .bvar _, h | .fvar _ _, h | .sort _, h | .const _ _, h | .lam _ _, h | .app _ _, h
  | .letE _ _ _, h | .lit _, h | .proj _ _ _, h => h

/-- A constant at the head. -/
theorem res_head {e : Expr} {c : Name} {us : List Level} (h : Sc N e)
    (hfn : e.getAppFn = .const c us) : N c := by
  have := res_getAppFn h
  rwa [hfn] at this

theorem res_app {f a : Expr} : Sc N (.app f a) ↔ Sc N f ∧ Sc N a := Iff.rfl

theorem res_forall {t b : Expr} : Sc N (.forallE t b) ↔ Sc N t ∧ Sc N b := Iff.rfl

theorem res_lam {t b : Expr} : Sc N (.lam t b) ↔ Sc N t ∧ Sc N b := Iff.rfl

theorem res_let {t v b : Expr} : Sc N (.letE t v b) ↔ Sc N t ∧ Sc N v ∧ Sc N b := Iff.rfl

theorem res_proj {s : Name} {i : Nat} {e : Expr} : Sc N (.proj s i e) ↔ N s ∧ Sc N e := Iff.rfl

theorem res_const {n : Name} {us : List Level} : Sc N (.const n us) ↔ N n := Iff.rfl

theorem res_fvar {i : Nat} {t : Expr} : Sc N (.fvar i t) ↔ Sc N t := Iff.rfl

theorem res_sort {u : Level} : Sc N (.sort u) := trivial

theorem res_bvar {i : Nat} : Sc N (.bvar i) := trivial

/-- Opening a binder at a variable of a resolved domain. -/
theorem res_open {d : Nat} {t b : Expr} (ht : Sc N t) (hb : Sc N b) :
    Sc N (b.instantiate1 (.fvar d t)) :=
  res_instantiate1 (res_fvar.mpr ht) b 0 hb

theorem Agree.natLit (h : Agree N env₁ env₂) (hs : N natName ∨ N natZeroName ∨ N natSuccName)
    (n : Nat) : Sc N (.lit (.natVal n)) := h.nat hs

/-- The body of a table's entry. -/
theorem Agree.entryBody (h : Agree N env₁ env₂) {T : Name} (hT : N T) {i : Nat}
    {e : ProjEntry} (hf : env₁.findProj? T i = some e) : Sc N e.body := by
  obtain ⟨tbl, ht, -, rfl⟩ := Env.findProj?_some hf
  show Sc N (tbl.bodies.getD i default)
  rw [Array.getD_eq_getD_getElem?]
  cases hb : tbl.bodies[i]? with
  | none => exact trivial
  | some b => exact (h.entry hT ht).2 b (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hb))

/-! ## The readers of a term's head -/

section Readers

variable (hx : Agree N env₁ env₂)
include hx

theorem isCtorApp_ext {e : Expr} (he : Sc N e) : isCtorApp env₂ e = isCtorApp env₁ e := by
  unfold isCtorApp
  cases hfn : e.getAppFn <;> try rfl
  dsimp only
  rw [hx.find (res_head he hfn)]

theorem etaCtorShape_ext {e : Expr} (he : Sc N e) :
    etaCtorShape env₂ e = etaCtorShape env₁ e := by
  unfold etaCtorShape
  cases hfn : e.getAppFn <;> try rfl
  dsimp only
  rw [hx.find (res_head he hfn)]

/-- `etaCtorPartial` reads the head constructor, the family its stored
type ends in, both resolved, and the family's table. -/
theorem etaCtorPartial_ext {e : Expr} (he : Sc N e) :
    etaCtorPartial env₂ e = etaCtorPartial env₁ e := by
  unfold etaCtorPartial
  cases hfn : e.getAppFn <;> try rfl
  rename_i c us
  dsimp only
  have hc := res_head he hfn
  rw [hx.find hc]
  cases hfc : env₁.find? c with
  | none => rfl
  | some ci =>
    cases ci <;> try rfl
    rename_i cvc cnP cnF T
    dsimp only
    split
    case isFalse => rfl
    have hT := hx.family hc hfc
    rw [hx.find hT, hx.table hT]

/-- `recMajorEta` reads the single rule's constructor, resolved, and the
family its stored type ends in. -/
theorem recMajorEta_ext {rules : List RecRule}
    (hrc : ∀ rl ∈ rules, N rl.ctor) :
    recMajorEta env₂.find? rules = recMajorEta env₁.find? rules := by
  match rules, hrc with
  | [], _ => rfl
  | _ :: _ :: _, _ => rfl
  | [rl], hrc =>
    unfold recMajorEta
    dsimp only
    rw [hx.find (hrc rl List.mem_cons_self)]
    cases hf : env₁.find? rl.ctor with
    | none => rfl
    | some ci =>
      cases ci <;> try rfl
      rename_i cvj cnP cnF T
      dsimp only
      have hT := hx.family (hrc rl List.mem_cons_self) hf
      rw [hx.find hT]

/-- `recEtaPartial` reads the head recursor, resolved, and its major's
family (`recMajorEta`). -/
theorem recEtaPartial_ext {e : Expr} (he : Sc N e) :
    recEtaPartial env₂ e = recEtaPartial env₁ e := by
  unfold recEtaPartial
  cases hfn : e.getAppFn <;> try rfl
  rename_i c us
  dsimp only
  rw [hx.find (res_head he hfn)]
  cases hfc : env₁.find? c with
  | none => rfl
  | some ci =>
    cases ci <;> try rfl
    rename_i cv mI rP isK rules
    dsimp only
    have hrc : ∀ rl ∈ rules, N rl.ctor := fun rl hrl =>
      (hx.rule (res_head he hfn) hfc rl hrl).1
    rw [recMajorEta_ext hx hrc]

/-- `ctorTarget` reads the head constructor and the family its stored
type ends in, both resolved. -/
theorem ctorTarget_ext {e : Expr} (he : Sc N e) :
    ctorTarget env₂ e = ctorTarget env₁ e := by
  unfold ctorTarget
  split
  · rfl
  cases hfn : e.getAppFn <;> try rfl
  rename_i c us
  dsimp only
  have hc := res_head he hfn
  rw [hx.find hc]
  cases hfc : env₁.find? c with
  | none => rfl
  | some ci =>
    cases ci <;> try rfl
    rename_i cvc cnP cnF T
    dsimp only
    split
    case isFalse => rfl
    have hT := hx.family hc hfc
    rw [hx.find hT]

/-- `ctorTargetFor` reads what `ctorTarget` reads. -/
theorem ctorTargetFor_ext {eager : Bool} {o e : Expr} (he : Sc N e) :
    ctorTargetFor env₂ eager o e = ctorTargetFor env₁ eager o e := by
  unfold ctorTargetFor
  rw [ctorTarget_ext hx he]

/-- `ctorHeadAgainst` reads the head constant, resolved. -/
theorem ctorHeadAgainst_ext {c : Name} {w : Expr} (hw : Sc N w) :
    ctorHeadAgainst env₂ c w = ctorHeadAgainst env₁ c w := by
  unfold ctorHeadAgainst
  cases hfn : w.getAppFn <;> try rfl
  dsimp only
  rw [hx.find (res_head hw hfn)]

omit hx in
/-- A peel of a resolved telescope resolves. -/
theorem res_peelPis : ∀ {n : Nat} {e r : Expr}, Sc N e → Expr.peelPis n e = some r →
    Sc N r
  | 0, e, r, he, h => by
    simp only [Expr.peelPis, Option.some.injEq] at h; exact h ▸ he
  | n + 1, .forallE _ b, r, he, h => res_peelPis (res_forall.mp he).2 h
  | _ + 1, .bvar _, _, _, h | _ + 1, .fvar _ _, _, _, h | _ + 1, .sort _, _, _, h
  | _ + 1, .const _ _, _, _, h | _ + 1, .app _ _, _, _, h | _ + 1, .lam _ _, _, _, h
  | _ + 1, .letE _ _ _, _, _, h | _ + 1, .lit _, _, _, h
  | _ + 1, .proj _ _ _, _, _, h => nomatch h

omit hx in
/-- The field telescope of a resolved constructor type at resolved
arguments resolves. -/
theorem res_unitFieldTele {cty tele : Expr} {n : Nat} {args : List Expr}
    (hc : Sc N cty) (hargs : ∀ a ∈ args, Sc N a)
    (h : unitFieldTele cty n args = some tele) : Sc N tele := by
  rw [unitFieldTele_eq] at h
  cases hb : Expr.peelPis n cty with
  | none => rw [hb] at h; exact nomatch h
  | some body =>
    rw [hb] at h
    obtain rfl := Option.some.inj h
    exact res_instSpine _ (res_peelPis hc hb) hargs
theorem unfoldDefinition_ext {e : Expr} (he : Sc N e) :
    unfoldDefinition env₂ e = unfoldDefinition env₁ e := by
  unfold unfoldDefinition
  cases hfn : e.getAppFn <;> try rfl
  dsimp only
  rw [hx.find (res_head he hfn)]

theorem unfoldableHead_ext {e : Expr} (he : Sc N e) :
    unfoldableHead env₂ e = unfoldableHead env₁ e := by
  unfold unfoldableHead
  cases hfn : e.getAppFn <;> try rfl
  dsimp only
  rw [hx.find (res_head he hfn)]

theorem headHint_ext {e : Expr} (he : Sc N e) : headHint env₂ e = headHint env₁ e := by
  unfold headHint
  cases hfn : e.getAppFn <;> try rfl
  dsimp only
  rw [hx.find (res_head he hfn)]

/-- `unitLikeShape` reads the head family, its table and the table's
constructor, all stored. -/
theorem unitLikeShape_ext {w : Expr} (hw : Sc N w) :
    unitLikeShape env₂ w = unitLikeShape env₁ w := by
  unfold unitLikeShape
  cases hft : w.getAppFn <;> try rfl
  rename_i S us
  dsimp only
  have hS := res_head hw hft
  rw [hx.find hS, hx.table hS]
  cases hT : env₁.findTable? S with
  | none => rfl
  | some tbl =>
    dsimp only
    rw [hx.find (hx.entry hS hT).1]

/-- The field telescope of a resolved instance resolves. -/
theorem res_unitLikeShape {w tele : Expr} {n : Nat} (hw : Sc N w)
    (h : unitLikeShape env₁ w = some (tele, n)) : Sc N tele := by
  obtain ⟨S, us, _, _, _, cvC, _, _, _, hS, -, -, -, hT, -, hfC, -, ht⟩ := unitLikeShape_some h
  have hc : Sc N (cvC.type.instantiateLevelParams cvC.levelParams us) :=
    res_inst _ _ (hx.type (hx.entry (res_head hw hS) hT).1 hfC)
  exact res_unitFieldTele hc (res_getAppArgs hw) ht

theorem natLit_ext (hn : N natName ∨
    N natZeroName ∨ N natSuccName) :
    natLitStored env₂ = natLitStored env₁ := by
  obtain ⟨h₁, h₂, h₃⟩ := hx.nat hn
  unfold natLitStored
  rw [hx.find h₁, hx.find h₂, hx.find h₃]

/-- A `Nat` literal's support. -/
theorem natLit_of_res {n : Nat} (h : Sc N (.lit (.natVal n))) :
    natLitStored env₂ = natLitStored env₁ := natLit_ext hx (.inl h.1)

/-- A byte array literal's support. -/
theorem byteLit_of_res {b : ByteArray} (h : Sc N (.lit (.byteArrayVal b))) :
    byteLitStored env₂ = byteLitStored env₁ := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂⟩ := h
  unfold byteLitStored natLitStored
  rw [hx.find h₁, hx.find h₂, hx.find h₃, hx.find h₄, hx.find h₅, hx.find h₆, hx.find h₇,
    hx.find h₈, hx.find h₉, hx.find h₁₀, hx.find h₁₁, hx.find h₁₂]

omit hx in
/-- A string literal mentions what its bytes' literal does, and `String`, `String.ofByteArray`. -/
theorem res_strLit {s : String} (h : Sc N (.lit (.strVal s))) :
    (∀ b, Sc N (.lit (.byteArrayVal b))) ∧ N stringName ∧ N stringOfByteArrayName := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄⟩ := h
  exact ⟨fun _ => ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂⟩, h₁₃, h₁₄⟩

/-- A string literal's support. -/
theorem strLit_of_res {s : String} (h : Sc N (.lit (.strVal s))) :
    strLitStored env₂ = strLitStored env₁ := by
  obtain ⟨hb, hS, hO⟩ := res_strLit h
  unfold strLitStored
  rw [byteLit_of_res hx (hb ByteArray.empty), hx.find hS, hx.find hO]

/-- A string literal's table. -/
theorem strTable_of_res {s : String} (h : Sc N (.lit (.strVal s))) :
    strTableOk env₂ = strTableOk env₁ := by
  unfold strTableOk
  rw [hx.findProj (res_strLit h).2.1]

/-- A byte array literal's table. -/
theorem byteTable_of_res {b : ByteArray} (h : Sc N (.lit (.byteArrayVal b))) :
    byteTableOk env₂ = byteTableOk env₁ := by
  unfold byteTableOk
  rw [hx.findProj h.2.2.2.1]

omit hx in
/-- A byte array literal's field. -/
theorem res_byteLitData {b : ByteArray} (h : Sc N (.lit (.byteArrayVal b))) :
    Sc N (byteLitData b) := by
  obtain ⟨h₁, h₂, h₃, -, -, -, h₇, h₈, h₉, -, h₁₁, h₁₂⟩ := h
  rw [byteLitData_eq]
  refine res_app.mpr ⟨res_app.mpr ⟨res_const.mpr h₇, res_const.mpr h₈⟩, ?_⟩
  generalize b.data.toList = xs
  induction xs with
  | nil => exact ⟨h₁₁, h₈⟩
  | cons x xs ih => exact ⟨⟨⟨h₁₂, h₈⟩, h₉, h₁, h₂, h₃⟩, ih⟩

/-- The literal projection reads the extension as the base, at a resolved scrutinee. -/
theorem litProj?_ext {sn : Name} {i : Nat} {c : Expr} (hc : Sc N c) :
    litProj? env₂ sn i c = litProj? env₁ sn i c := by
  match c, hc with
  | .lit (.strVal s), hc => simp only [litProj?, strLit_of_res hx hc, strTable_of_res hx hc]
  | .lit (.byteArrayVal b), hc =>
    simp only [litProj?, byteLit_of_res hx hc, byteTable_of_res hx hc]
  | .lit (.natVal _), _ | .bvar _, _ | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .app _ _, _
  | .lam _ _, _ | .forallE _ _, _ | .letE _ _ _, _ | .proj _ _ _, _ => rfl

/-- The old string-literal rule's guard, where `String.ofList` is in hand. -/
theorem ofListOn_ext (h : N stringOfListName) : ofListOn env₂ = ofListOn env₁ := by
  obtain ⟨hS, hC, hc⟩ := hx.oldStr h
  unfold ofListOn strTableOk
  rw [hx.findProj hS, hx.find h, hx.find hC, hx.find hc]

/-- The old rule's expansion reads the two environments alike. -/
theorem strOfListExpand_ext {a b : Expr} (hb : Sc N b) :
    strOfListExpand env₂ a b = strOfListExpand env₁ a b := by
  unfold strOfListExpand
  split
  · rename_i c _
    by_cases hc : c = stringOfListName
    · rw [ofListOn_ext hx (hc ▸ hb.1)]
    · simp [hc]
  · rfl

/-- The old rule's expansion. -/
theorem res_strOfListExpand {a b x : Expr} (ha : Sc N a) (hb : Sc N b)
    (h : strOfListExpand env₁ a b = some x) : Sc N x := by
  obtain ⟨s, t, rfl, rfl, -, rfl⟩ := strOfListExpand_some h
  have hO : N stringOfListName := hb.1
  obtain ⟨-, hC, hc⟩ := hx.oldStr hO
  obtain ⟨h₁, h₂, h₃, -, -, -, -, -, -, -, h₁₁, h₁₂, -, -⟩ := ha
  unfold strLitOfList
  refine ⟨hO, ?_⟩
  generalize s.toList = xs
  induction xs with
  | nil => exact ⟨h₁₁, hc⟩
  | cons x xs ih => exact ⟨⟨⟨h₁₂, hc⟩, hC, h₁, h₂, h₃⟩, ih⟩

omit hx in
/-- A literal projection's reduct. -/
theorem res_litProj? {sn : Name} {i : Nat} {c x : Expr} (hc : Sc N c)
    (h : litProj? env₁ sn i c = some x) : Sc N x := by
  rcases litProj?_inv h with ⟨s, rfl, -, -, -, -, rfl⟩ | ⟨b, rfl, -, -, -, -, rfl⟩
  · exact (res_strLit hc).1 _
  · exact res_byteLitData hc

omit hx in
/-- The literal's one-layer constructor form. -/
theorem res_litToCtorIfNat {e : Expr} (he : Sc N e) : Sc N (litToCtorIfNat env₁ e) := by
  match e with
  | .lit (.natVal n) =>
    rw [litToCtorIfNat]
    split
    · cases n with
      | zero => exact he.2.1
      | succ k => exact ⟨he.2.2, he⟩
    · exact he
  | .lit (.strVal _) | .lit (.byteArrayVal _) | .bvar _ | .fvar _ _ | .sort _ | .const _ _
  | .app _ _ | .lam _ _ | .forallE _ _ | .letE _ _ _ | .proj _ _ _ => exact he

theorem litToCtorIfNat_ext {e : Expr} (he : Sc N e) :
    litToCtorIfNat env₂ e = litToCtorIfNat env₁ e := by
  match e with
  | .lit (.natVal n) => simp only [litToCtorIfNat, natLit_of_res hx he]
  | .lit (.strVal _) | .lit (.byteArrayVal _) | .bvar _ | .fvar _ _ | .sort _ | .const _ _
  | .app _ _ | .lam _ _ | .forallE _ _ | .letE _ _ _ | .proj _ _ _ => rfl

theorem natMajorToCtor_ext (cfg : CoreConfig) {e : Expr} (he : Sc N e) :
    natMajorToCtor cfg env₂ e = natMajorToCtor cfg env₁ e := by
  by_cases hl : ∃ n, e = .lit (.natVal n)
  · obtain ⟨n, rfl⟩ := hl
    simp only [natMajorToCtor, natLit_of_res hx he, litToCtorIfNat_ext hx he]
  by_cases ha : ∃ c n, e = .app (.const c []) (.lit (.natVal n))
  · obtain ⟨c, n, rfl⟩ := ha
    simp only [natMajorToCtor, natLit_of_res hx (res_app.mp he).2]
  · rw [natMajorToCtor_other cfg (fun n h => hl ⟨n, h⟩) (fun c n h => ha ⟨c, n, h⟩),
      natMajorToCtor_other cfg (fun n h => hl ⟨n, h⟩) (fun c n h => ha ⟨c, n, h⟩)]

omit hx in
theorem res_natMajorToCtor {cfg : CoreConfig} {e e' : Expr} (he : Sc N e)
    (h : natMajorToCtor cfg env₁ e = .ok e') : Sc N e' := by
  rw [natMajorToCtor_ok h]; exact res_litToCtorIfNat he

/-- What `unfoldDefinition` returns resolves. -/
theorem res_unfoldDefinition {e e' : Expr} (he : Sc N e)
    (h : unfoldDefinition env₁ e = some e') : Sc N e' := by
  unfold unfoldDefinition at h
  cases hfn : e.getAppFn with
  | const n us =>
    rw [hfn] at h
    dsimp only at h
    cases hf : env₁.find? n with
    | none => rw [hf] at h; exact nomatch h
    | some ci =>
      rw [hf] at h
      cases ci with
      | defnInfo cv v hint =>
        dsimp only at h
        split at h
        · obtain rfl := Option.some.inj h
          exact res_mkAppN (res_inst _ _ (hx.value (res_head he hfn) hf)) (res_getAppArgs he)
        · exact nomatch h
      | _ => exact nomatch h
  | _ => rw [hfn] at h; exact nomatch h

/-! ## The head-symbol readers of proofs -/

omit hx in
theorem res_getD {l : List Expr} (hl : ∀ a ∈ l, Sc N a) {i : Nat} {d : Expr}
    (hd : Sc N d) : Sc N (l.getD i d) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => exact hd
  | some a => exact hl a (List.mem_of_getElem? h)

theorem unwrapIdDefs_ext : ∀ (fuel : Nat) {e : Expr}, Sc N e →
    unwrapIdDefs env₂.find? fuel e = unwrapIdDefs env₁.find? fuel e ∧
      Sc N (unwrapIdDefs env₁.find? fuel e)
  | 0, _, he => ⟨rfl, he⟩
  | fuel + 1, e, he => by
    unfold unwrapIdDefs
    cases hfn : e.getAppFn with
    | const c us =>
      dsimp only
      rw [hx.find (res_head he hfn)]
      cases env₁.find? c with
      | none => exact ⟨rfl, he⟩
      | some ci =>
        cases ci with
        | defnInfo _ v _ =>
          dsimp only
          cases lamProj? 0 v with
          | none => exact ⟨rfl, he⟩
          | some kj =>
            dsimp only
            split
            · exact unwrapIdDefs_ext fuel (res_getD (res_getAppArgs he) he)
            · exact ⟨rfl, he⟩
        | _ => exact ⟨rfl, he⟩
    | _ => exact ⟨rfl, he⟩

theorem peelPisW_ext : ∀ (k : Nat) {e : Expr}, Sc N e →
    peelPisW env₂.find? k e = peelPisW env₁.find? k e ∧
      ∀ r, peelPisW env₁.find? k e = some r → Sc N r
  | 0, e, he => by
    obtain ⟨h₁, h₂⟩ := unwrapIdDefs_ext hx 4 he
    simp only [peelPisW, h₁, true_and]
    exact fun r hr => Option.some.inj hr ▸ h₂
  | k + 1, e, he => by
    cases e with
    | forallE _ b =>
      simp only [peelPisW]
      exact peelPisW_ext k (res_forall.mp he).2
    | _ =>
      obtain ⟨h₁, h₂⟩ := unwrapIdDefs_ext hx 4 he
      simp only [peelPisW, h₁]
      generalize unwrapIdDefs env₁.find? 4 _ = u at h₂ ⊢
      cases u with
      | forallE _ b => exact peelPisW_ext k (res_forall.mp h₂).2
      | _ => exact ⟨rfl, fun _ h => nomatch h⟩

omit hx in
theorem res_binderDom : ∀ (k : Nat) {e d : Expr}, Sc N e → e.binderDom k = some d → Sc N d
  | 0, e, _, he, h => by
    cases e <;> first
      | (obtain rfl := Option.some.inj h; exact (res_forall.mp he).1)
      | simp [Expr.binderDom] at h
  | k + 1, e, _, he, h => by
    cases e <;> first
      | exact res_binderDom k (res_forall.mp he).2 h
      | simp [Expr.binderDom] at h

theorem residualPeel_ext {k : Nat} {e : Expr} (he : Sc N e) :
    residualPW (peelPisW env₂.find? k e) = residualPW (peelPisW env₁.find? k e) := by
  rw [(peelPisW_ext hx k he).1]

theorem headTypePW_ext {root : Expr} (hr : Sc N root) (d : Nat) {h : Expr} (n : Nat)
    (hh : Sc N h) :
    headTypePW env₂.find? root d h n = headTypePW env₁.find? root d h n := by
  match h, hh with
  | .const I us, hh =>
    have hs : N _ := hh
    simp only [headTypePW]
    rw [hx.find hs]
    cases hf : env₁.find? I with
    | none => rfl
    | some ci =>
      dsimp only
      rw [residualPeel_ext hx (hx.type hs hf)]
  | .fvar _ ty, hh =>
    simp only [headTypePW]
    exact residualPeel_ext hx (res_fvar.mp hh)
  | .bvar i, _ =>
    simp only [headTypePW]
    split
    · cases hD : root.binderDom (d - 1 - i) with
      | none => rfl
      | some D =>
        dsimp only
        exact residualPeel_ext hx (res_binderDom _ hr hD)
    · rfl
  | .sort _, _ | .app _ _, _ | .lam _ _, _ | .forallE _ _, _ | .letE _ _ _, _
  | .lit _, _ | .proj _ _ _, _ => rfl

theorem typeSortPWGo_ext {root : Expr} (hr : Sc N root) :
    ∀ {R : Expr} (d : Nat), Sc N R →
      typeSortPWGo env₂.find? root R d = typeSortPWGo env₁.find? root R d
  | .forallE _ b, d, hR => by
    simp only [typeSortPWGo]
    exact typeSortPWGo_ext hr (d + 1) (res_forall.mp hR).2
  | .sort _, _, _ => rfl
  | .bvar _, d, hR | .const _ _, d, hR | .app _ _, d, hR | .lam _ _, d, hR | .letE _ _ _, d, hR
  | .lit _, d, hR | .proj _ _ _, d, hR | .fvar _ _, d, hR => by
    simp only [typeSortPWGo]
    exact headTypePW_ext hx hr d _ (res_getAppFn hR)

theorem typeSortPW_ext {T : Expr} (hT : Sc N T) :
    typeSortPW env₂.find? T = typeSortPW env₁.find? T :=
  typeSortPWGo_ext hx hT 0 hT

theorem headProofPW_ext {h : Expr} (hh : Sc N h) :
    headProofPW env₂.find? env₂.findTable? h = headProofPW env₁.find? env₁.findTable? h := by
  match h, hh with
  | .const c us, hh =>
    have hs : N _ := hh
    simp only [headProofPW]
    rw [hx.find hs]
    cases hf : env₁.find? c with
    | none => rfl
    | some ci =>
      dsimp only
      rw [typeSortPW_ext hx (hx.type hs hf)]
  | .fvar _ ty, hh =>
    simp only [headProofPW]
    exact typeSortPW_ext hx (res_fvar.mp hh)
  | .sort _, _ | .forallE _ _, _ | .lit _, _ | .bvar _, _ | .app _ _, _ | .lam _ _, _
  | .letE _ _ _, _ => rfl
  | .proj S i _, hh =>
    have hs := (res_proj.mp hh).1
    simp only [headProofPW]
    rw [hx.table hs]
    cases hT : env₁.findTable? S with
    | none => rfl
    | some tbl =>
      dsimp only
      split
      · rename_i hi
        have hp : env₁.findProj? S i = some (tbl.entry i) := by
          unfold Env.findProj?
          rw [hT]
          exact ite_eq_left hi
        rw [typeSortPW_ext hx (hx.entryBody hs hp)]
      · rfl

theorem proofPW_ext : ∀ {a : Expr}, Sc N a →
    proofPW env₂.find? env₂.findTable? a = proofPW env₁.find? env₁.findTable? a
  | .lam _ b, h => by
    simp only [proofPW]
    exact proofPW_ext (res_lam.mp h).2
  | .letE _ _ b, h => by
    simp only [proofPW]
    exact proofPW_ext (res_let.mp h).2.2
  | .app f _, h => by
    simp only [proofPW]
    exact proofPW_ext (res_app.mp h).1
  | .bvar _, h | .sort _, h | .const _ _, h | .forallE _ _, h | .lit _, h
  | .proj _ _ _, h | .fvar _ _, h => by
    simp only [proofPW]
    exact headProofPW_ext hx h

theorem notProofFast_ext {a : Expr} (h : Sc N a) :
    notProofFast env₂.find? env₂.findTable? a = notProofFast env₁.find? env₁.findTable? a := by
  unfold notProofFast
  rw [proofPW_ext hx h]

theorem isProofFast_ext {a : Expr} (h : Sc N a) :
    isProofFast env₂.find? env₂.findTable? a = isProofFast env₁.find? env₁.findTable? a := by
  unfold isProofFast
  rw [proofPW_ext hx h]

end Readers

end ConLeche.Verify
