module

public import ConLeche.Model.Inductives.GenRecLaw
public import ConLeche.Model.Inductives.TargetClassS
public import ConLeche.Semantics.EvalClose
public import ConLeche.Verify.Inductives.GenRecRun
public import ConLeche.Verify.Inductives.ClassGenMinorSyn

public section

/-!
# The generated recursor family of a run, on values (task NOTERM, wave B, L5 Gen bulk)

The generated stage's family as ONE `GenFam` (`GenFam.lean`), read off the generator `g`
(`GenRecRun.g`) and the class data `C` (`tgtClsOf`, `TargetClassS.lean`) at the
constructors' model `Mc` — the value-level home of the old equation components
(`genIhdAV`, `genIhsAV`, `genRbAV`, `genCallT`) and of `GenRecCtx`:

* `genClsOf`, `genCtorAt`, `genMinorSlot`, `genRecIdx`, `genMotPos` — the generator's
  positions (model-free, unchanged);
* `genIhd` — the `ih` data of recursor `c`'s `j`-th rule at a prefix spine `xs` and fields
  `fs`: per recursive field, the callee recursor, the `ih` telescope opened at the rule frame
  (`openTele` of `ClassGen.ihParts`' binders), the index arguments and the applied field read at
  the frame's values (`setFs`);
* `genFamOf` — the family: recursor `c`'s telescope is its STORED type's value telescope, its
  motive the prefix's motive slot applied, its minor the prefix's minor slot, its `ih` data
  `genIhd`;
* `genCls` — the class data of a run: `tgtClsOf` at the recursor's classes.

Nothing here reads a run; `GenRecFinal.lean` states the rows a run gives of this family.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS DefTeleS DefListFun)
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal TargetMajor ClassGen ClassCtor
  ClassRead ρ₀ σ₀)

universe w

variable {V : Type w} [SetTheory V]

/-! ## 1. The generator's positions (model-free) -/

/-- Recursor `c`'s class (the pre-pass's reading). -/
@[expose] def genClsOf (rd : ClassRead) (c : Nat) : Nat := rd.recCls.getD c 0

/-- Recursor `c`'s `j`-th constructor, as the generator read it. -/
@[expose] def genCtorAt (g : ClassGen) (rd : ClassRead) (c j : Nat) : ClassCtor :=
  (g.ctors.getD (genClsOf rd c) []).getD j default

/-- The prefix slot of the minor premise of recursor `c`'s `j`-th constructor. -/
@[expose] def genMinorSlot (g : ClassGen) (rd : ClassRead) (c j : Nat) : Nat :=
  ((List.range g.slots.length).find? fun s => match g.slots.getD s default with
    | .minor c' C _ => c' == genClsOf rd c && C == (genCtorAt g rd c j).cv.name
    | _ => false).getD 0

/-- The recursor the generated rules call at class `t`: the family's first recursor at that
class (the kernel's `classRecOf`, as a position). -/
@[expose] def genRecIdx (rd : ClassRead) (t : Nat) : Nat :=
  ((List.range rd.recCls.length).find? fun r => rd.recCls.getD r 0 == t).getD 0

/-- The prefix position of class `t`'s motive (`classMotPos`). -/
@[expose] def genMotPos (g : ClassGen) (t : Nat) : Nat :=
  g.nP + (ClassRead.motiveSlot ⟨g.slots, []⟩ t).getD 0

/-! ## 2. The `ih` data on values -/

theorem defFrame_setFs_list {k : Nat} :
    ∀ {n : Nat} {σ : (Fin k → V) → Nat → V} (i : Nat) {L : (Fin k → V) → List V},
      DefFrame k σ → DefList k n L → DefFrame k fun env => setFs (σ env) i (L env)
  | 0, σ, i, L, hσ, hL => ⟨fun l => (hσ.slot l).congr fun env => by
      rw [List.eq_nil_of_length_eq_zero (hL.length env), setFs_nil]⟩
  | n + 1, σ, i, L, hσ, hL => by
    let L' : (Fin k → V) → List V := fun env => (L env).tail
    have hL' : DefList k n L' :=
      ⟨fun env => by have := hL.length env; cases h : L env <;> simp_all [L'],
       fun j hj => (hL.getD (j + 1) (Nat.succ_lt_succ hj)).congr fun env => by
         have := hL.length env
         cases h : L env with
         | nil => simp [h] at this
         | cons _ _ => simp [L', h]⟩
    have h0 := hL.getD 0 (Nat.zero_lt_succ n)
    have hstep := defFrame_setFs_list (i + 1) (DefFrame.setF_apply i hσ h0) hL'
    exact ⟨fun l => (hstep.slot l).congr fun env => by
      have := hL.length env
      cases h : L env with
      | nil => simp [h] at this
      | cons _ _ => simp [L', h, setFs_cons]⟩

/-- **The `ih` data of recursor `c`'s `j`-th generated rule** (`genIhdAV` on values), at the
prefix spine `xs` and the fields `fs`: per recursive field `(i, t, tele)` of the constructor
(`ClassCtor.recs`), the callee recursor `genRecIdx rd t`, the `ih` binders (`ClassGen.ihParts`
of the field's walked type, opened at the rule frame `rP + nF`) as a value telescope at the
frame's values, and the index arguments and the applied field read there.  The pieces are those
`classGenRule` builds the rule's `ih` λ from. -/
@[expose] noncomputable def genIhd (M : Name → List Nat → V) (ψ : Name → Nat) (g : ClassGen)
    (rd : ClassRead) (xs : List V) (c j : Nat) (fs : List V) : List (GenIh V) :=
  let x := genCtorAt g rd c j
  let D := g.pre.length + x.nF
  let fvs := ((ConLeche.openPisAtFvars x.nF x.tyD g.pre.length).map (·.1)).getD []
  let ws := (ConLeche.targetPiDomsWith fvs x.tyN).getD []
  let σ := setFs σ₀ 0 (xs ++ fs)
  x.recs.map fun q =>
    let bi := (g.ihParts q.2.1 q.2.2 (ws.getD q.1 default) D).getD ([], [])
    { t := genRecIdx rd q.2.1
      n := (bi.1.map g.binder).length
      tele := openTele M ψ ρ₀ σ D (bi.1.map g.binder)
      is := fun as => bi.2.map (eval M ψ (setFs σ D as) ρ₀)
      x := fun as => eval M ψ (setFs σ D as) ρ₀ (Expr.mkAppN (fvs.getD q.1 default) bi.1)
      tele_def := DefTeleS.openTele_apply M ψ (bi.1.map g.binder) D DefFrame.ρ₀_const (DefFrame.const σ)
      is_len := fun as => by simp
      is_def :=
        have hm := DefList.map bi.2 fun e _ =>
          DefFun.eval_frame M ψ e
            (defFrame_setFs_list D (DefFrame.const σ)
              (DefList.ofFn (V := V) (n := (bi.1.map g.binder).length) fun i => DefFun.proj i))
            DefFrame.ρ₀_const
        (by simp : bi.2.length = (bi.2.map (eval M ψ (setFs σ D []) ρ₀)).length) ▸ hm
      x_def := DefListFun.eval_setFs M ψ (Expr.mkAppN (fvs.getD q.1 default) bi.1)
        (bi.1.map g.binder) D (DefFrame.const σ) DefFrame.ρ₀_const }

/-! ## 3. The family -/

/-- Recursor `c`'s index count: its class's. -/
@[expose] def genNIdx (g : ClassGen) (rd : ClassRead) (c : Nat) : Nat :=
  (g.cls.getD (genClsOf rd c) default).nIdx

/-- Recursor `c`'s major position: the prefix and the indices. -/
@[expose] def genNT (g : ClassGen) (rd : ClassRead) (c : Nat) : Nat :=
  g.pre.length + genNIdx g rd c

/-- **The generated family of a run** (`GenFam`), at the level assignment `ψ`: the classes
`C` (clauses of `Mc`), the motive universe the generator's elimination level, the prefix the
generator's, recursor `c`'s telescope its stored type `tys c`'s value telescope, its motive the
prefix's motive slot of its class applied to the indices and the major, its minors the
prefix's minor slots, its `ih` data `genIhd`. -/
@[expose] noncomputable def genFamOf (Mc : Name → List Nat → V) (g : ClassGen) (rd : ClassRead)
    (K : Nat) (tys : Nat → Expr) (ψ : Name → Nat) (C : TgtCls V) (hC : C.Ok Mc K)
    (hCdef : C.Def g.pre.length K) :
    GenFam V Mc K (genNT g rd) where
  C := C
  ok := hC
  ℓ := Level.eval ψ g.elim
  rP := g.pre.length
  C_def := hCdef
  hrP := fun _ _ => Nat.le_add_right _ _
  T := fun c => evalTele Mc ψ σ₀ (genNT g rd c + 1) ρ₀ (tys c)
  hT_def := fun c => DefTeleS.evalTele_apply Mc ψ (genNT g rd c + 1) (tys c)
    DefFrame.σ₀_const DefFrame.ρ₀_const
  mot := fun xs c is x => appList (xs.getD (genMotPos g (genClsOf rd c)) empty) (is ++ [x])
  hmot_def := fun c nXs nIs => by
    unfold DefFunCtx
    dsimp only [DefCtx.arity, DefCtx.decode]
    have hslot : DefFun (nXs + (nIs + 1)) fun v : Fin (nXs + (nIs + 1)) → V =>
        (List.ofFn (ftake (k := nXs) (p := nIs + 1) v)).getD (genMotPos g (genClsOf rd c)) empty := by
      by_cases hk : genMotPos g (genClsOf rd c) < nXs
      · exact (DefFun.ftake_proj (V := V) (k := nXs) (p := nIs + 1) ⟨_, hk⟩).congr fun v => by
          simp [List.getD_eq_getElem?_getD, hk]
      · exact (DefFun.empty (V := V)).congr fun v => by
          simp [List.getD_eq_getElem?_getD, Nat.not_lt.mp hk]
    have his : DefList (nXs + (nIs + 1)) (nIs + 1) fun v : Fin (nXs + (nIs + 1)) → V =>
        List.ofFn (ftake (k := nIs) (p := 1) (fdrop (k := nXs) (p := nIs + 1) v)) ++
          [fdrop (k := nIs) (p := 1) (fdrop (k := nXs) (p := nIs + 1) v) 0] := by
      have h1 : DefList (nXs + (nIs + 1)) nIs fun v =>
          List.ofFn (ftake (k := nIs) (p := 1) (fdrop (k := nXs) (p := nIs + 1) v)) :=
        DefList.ofFn (V := V) fun i =>
          (DefFun.ftake_proj (V := V) (k := nIs) (p := 1) i).comp fun j =>
            DefFun.fdrop_proj (V := V) (k := nXs) (p := nIs + 1) j
      have h2 : DefFun (nXs + (nIs + 1)) fun v =>
          fdrop (k := nIs) (p := 1) (fdrop (k := nXs) (p := nIs + 1) v) 0 :=
        (DefFun.fdrop_proj (V := V) (k := nIs) (p := 1) 0).comp fun j =>
          DefFun.fdrop_proj (V := V) (k := nXs) (p := nIs + 1) j
      exact DefList.append h1 (DefList.cons h2 DefList.nil)
    exact DefFun.appList_apply hslot his
  mn := fun xs c j => xs.getD (g.nP + genMinorSlot g rd c j) empty
  hmn_def := fun c _ j _ nXs => by
    by_cases hk : g.nP + genMinorSlot g rd c j < nXs
    · exact (DefFun.proj (V := V) ⟨_, hk⟩).congr fun v => by
        simp [List.getD_eq_getElem?_getD, hk]
    · exact (DefFun.empty (V := V)).congr fun v => by
        simp [List.getD_eq_getElem?_getD, Nat.not_lt.mp hk]
  ihd := genIhd Mc ψ g rd
  ihd_len := fun xs c j fs => by simp [genIhd]
  ihd_def := fun c hc j hj l hl nXs => by
    let x := genCtorAt g rd c j
    let D := g.pre.length + x.nF
    let fvs := ((ConLeche.openPisAtFvars x.nF x.tyD g.pre.length).map (·.1)).getD []
    let ws := (ConLeche.targetPiDomsWith fvs x.tyN).getD []
    have hl' : l < x.recs.length := by simpa [genIhd, x] using hl
    let qr := x.recs[l]'hl'
    let bi := (g.ihParts qr.2.1 qr.2.2 (ws.getD qr.1 default) D).getD ([], [])
    let σf := fun (xs : Fin nXs → V) (fs : Fin (C.nF c j) → V) =>
      setFs σ₀ 0 (List.ofFn xs ++ List.ofFn fs)
    have hσf : DefFrame (nXs + C.nF c j) fun v => σf (ftake v) (fdrop v) :=
      defFrame_setFs_list 0 DefFrame.σ₀_const
        (DefList.append
          (DefList.ofFn (V := V) fun i => DefFun.ftake_proj (V := V) (k := nXs) (p := C.nF c j) i)
          (DefList.ofFn (V := V) fun i => DefFun.fdrop_proj (V := V) (k := nXs) (p := C.nF c j) i))
    let q0 := (genIhd Mc ψ g rd [] c j [])[l]
    have hq0n : (bi.1.map g.binder).length = q0.n := by
      simp [q0, genIhd, x, D, fvs, ws, qr, bi]
    have hq0is : bi.2.length = (q0.is []).length := by
      simp [q0, genIhd, x, D, fvs, ws, qr, bi]
    have castTele : ∀ {k n m : Nat} (h : m = n) {T : (Fin k → V) → TeleS V m},
        DefTeleS k m T → DefTeleS k n fun v => h ▸ T v := fun h _ hT => by subst h; exact hT
    have castLF : ∀ {k n m : Nat} (h : m = n) {F : (Fin k → V) → List V → V},
        DefListFun k m F → DefListFun k n F := fun h _ hF => by subst h; exact hF
    refine ⟨fun xs fs => hq0n ▸ openTele Mc ψ ρ₀ (σf xs fs) D (bi.1.map g.binder),
      fun xs fs as => bi.2.map (eval Mc ψ (setFs (σf xs fs) D as) ρ₀),
      fun xs fs as => eval Mc ψ (setFs (σf xs fs) D as) ρ₀ (Expr.mkAppN (fvs.getD qr.1 default) bi.1),
      ?_, fun _ _ _ => by simpa using hq0is, ?_, ?_, ?_⟩
    · exact castTele hq0n (DefTeleS.openTele_apply Mc ψ (bi.1.map g.binder) D DefFrame.ρ₀_const hσf)
    · have hσf' : DefFrame ((nXs + C.nF c j) + q0.n) fun v =>
          setFs (σf (ftake (ftake v)) (fdrop (ftake v))) D (List.ofFn (fdrop v)) := by
        refine defFrame_setFs_list D ?_ (DefList.ofFn (V := V) fun i => DefFun.fdrop_proj i)
        exact ⟨fun l => (hσf.slot l).comp fun j' =>
          DefFun.ftake_proj (V := V) (k := nXs + C.nF c j) (p := q0.n) j'⟩
      have hm := DefList.map bi.2 fun e _ => DefFun.eval_frame Mc ψ e hσf' DefFrame.ρ₀_const
      exact hq0is ▸ hm
    · exact castLF hq0n (DefListFun.eval_setFs Mc ψ (Expr.mkAppN (fvs.getD qr.1 default) bi.1)
        (bi.1.map g.binder) D hσf DefFrame.ρ₀_const)
    · intro xs fs q hq
      change ((genCtorAt g rd c j).recs.map _)[l]? = some q at hq
      rw [List.getElem?_map, List.getElem?_eq_getElem hl', Option.map_some, Option.some.injEq] at hq
      subst hq
      exact ⟨by simp [genIhd, x], hq0n, rfl, fun _ => rfl, fun _ => rfl⟩

/-! ## 4. The class data of a run -/

/-- **The class data of a run** (`tgtClsOf` at the recursors' classes): recursor `c`'s class is
the generator's class `genClsOf rd c` — a member at the block's datum `DB`, the level
assignment `ψ` and the prefix's first `nP` values, an outside class at its record (`Dc`, `mc`,
`cvc`); the classes' guard is trivial (the family's `Good` guards them). -/
@[expose] noncomputable def genCls (M : Name → List Nat → V) (ψ : Name → Nat) (g : ClassGen)
    (rd : ClassRead) (DB : LfpDatum V) (Dc : Nat → LfpDatum V) (mc : Nat → Nat)
    (cvc : Nat → ConstantVal) : TgtCls V :=
  tgtClsOf M ψ DB g.nP (fun c => ((g.cls.getD (genClsOf rd c) default).member).getD 0)
    (fun c => g.cls.getD (genClsOf rd c) default) Dc mc cvc (fun _ _ => True)

theorem genCls_def {M : Name → List Nat → V} {ψ : Name → Nat} {g : ClassGen}
    {rd : ClassRead} {DB : LfpDatum V} {Dc : Nat → LfpDatum V} {mc : Nat → Nat}
    {cvc : Nat → ConstantVal} {K : Nat}
    (hDB : DB.nP = g.nP) (hnP : g.nP ≤ g.pre.length)
    (hds : ∀ c, c < K → (g.cls.getD (genClsOf rd c) default).member = none →
      (g.cls.getD (genClsOf rd c) default).ds.length = (Dc c).nP) :
    (genCls M ψ g rd DB Dc mc cvc).Def g.pre.length K :=
  tgtClsOf_def hDB hnP hds fun _ _ => DefRel.true

end ConLeche.Model
