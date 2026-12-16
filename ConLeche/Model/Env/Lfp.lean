module

public import ConLeche.Model.Env.Laws
public import ConLeche.SetModel.Access
import ConLeche.SetModel.PiTele
import ConLeche.SetModel.DefTactic

public section

/-!
# The lfp clause of an inductive block, on values (task NOTERM, L2)

`Model/Env/BlockLfp.lean`'s `LfpDatum`/`LfpClause` and `Model/Env/EnvModelM.lean`'s
`LfpStored`/`LfpReads`/`LfpCtorReads`/`LfpCaps`, with every `Term` telescope a value
telescope (`TeleS`, `SetModel/TupleTower.lean`) and every frame a list of values:

| `LfpDatum` (Term) | `LfpDatum` (values) |
|---|---|
| `params ψ : List Term`, read at a frame `ρp` with `Sat (params ψ).reverse ρp` | `params ψ : TeleS V nP`, a frame is `ps : List V` with `FitsS (params ψ) ps` |
| `pars m ψ` (`Sat`-equivalent to `params`) | `pars m ψ : TeleS V nP` (`FitsS`-equivalent; the length is the type's) |
| `ids c ψ : List Term` under the parameters | `ids c ψ ps : TeleS V (nIdx c)` |
| `fields ψ c j : List Term` under parameters, holes and earlier fields | `fields ψ c j ps hs : TeleS V (nF c j)` at the parameters `ps` and holes `hs` |
| `resIdx ψ c j : List Term` under the fields | `resIdx ψ c j ps hs fs : List V` |
| `idx ψ ρp c = idxSet (u c ψ) ρp (ids c ψ)` | `idx ψ ps c = towerSet (u c ψ) (ids c ψ ps)` |
| `holeVal` (`holeFam`, a λ-tower over a Term telescope) | `lamTele (ids m ψ ps) …` |
| `tupW u is` | `ptAt u (mkTower is)` |
| `FieldsEqOn` (Term domains agreeing under `Sat`) | `TeleEq` |
| `frame ψ ρp X` (`consList` of the holes) | `holes ψ ps X : List V` |
| `SpineFit`, `IdxOk`, `FieldsOkB` | `FitsS`, `TeleIn` |
| the leaf `acval (member mm) ψ` | `M (member mm) (lps.map ψ)` (the block's level parameters `lps`) |

The block records (`LfpOk`): the clause `LfpClause`, the stored names `LfpStored`, the
formers' values `LfpReads`, the constructors' hole telescopes `LfpCtorReads`, the capability
records `LfpCaps`, the constructors read back `LfpCtorRes` (the converse of the
parameter clause, `LfpCtorPars`, and the result indices as the stored type's conclusion
arguments, `LfpResIdx`).

The clause's derived facts — accessibility, (W), monotonicity, the fixed point and its case
analysis, the fit's growth — are proved here on the value datum exactly as on the old one.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS TeleEq projS towerSet mkTower ptAt
  DefTeleS HasTele DefListFun HasListFun DefListTeleS)
open ConLeche (Name Level Env Expr ConstantVal ConstantInfo IndCaps σ₀ ρ₀)

universe w

/-- **The part of a block's representation the lfp clause reads**, on values (see the module
docstring). -/
structure LfpDatum (V : Type w) [SetTheory V] where
  /-- the members' names, by position -/
  names : List Name
  /-- the block's level parameters (the leaves are read at `lps.map ψ`) -/
  lps : List Name
  /-- the number of members -/
  k : Nat
  /-- the operator's width (members, then instance components) -/
  N : Nat
  /-- the result sort's value, per level assignment -/
  w : (Name → Nat) → Nat
  /-- the number of parameters -/
  nP : Nat
  /-- the parameter telescope -/
  params : (Name → Nat) → TeleS V nP
  /-- member `m`'s own parameter telescope (its former's binders) -/
  pars : Nat → (Name → Nat) → TeleS V nP
  /-- per component: the number of indices -/
  nIdx : Nat → Nat
  /-- per component: its index telescope at the parameters -/
  ids : (c : Nat) → (Name → Nat) → List V → TeleS V (nIdx c)
  /-- per component: its index-tuple sort -/
  u : Nat → (Name → Nat) → Nat
  /-- the tuple operator, at a level assignment and the parameters -/
  Φ : (Name → Nat) → List V → (Nat → V) → Nat → V
  /-- the constructor injections -/
  inj : (Name → Nat) → Nat → Nat → List V → V
  /-- component `c`'s constructor count -/
  nctors : Nat → Nat
  /-- component `c`'s constructor `j`'s name -/
  ctorName : Nat → Nat → Name
  /-- component `c`'s constructor `j`'s field count -/
  nF : Nat → Nat → Nat
  /-- component `c`'s constructor `j`'s field telescope with holes: at the parameters and one
  hole value per member -/
  fields : (Name → Nat) → (c j : Nat) → List V → List V → TeleS V (nF c j)
  /-- component `c`'s constructor `j`'s result index values, at the parameters, the holes and
  the fields -/
  resIdx : (Name → Nat) → Nat → Nat → List V → List V → List V → List V
  /-- first-order definability of `params` -/
  params_def : ∀ ψ, HasTele (params ψ)
  /-- first-order definability of `pars` -/
  pars_def : ∀ m ψ, HasTele (pars m ψ)
  /-- first-order definability of `ids` at fixed parameters -/
  ids_def_at : ∀ c ψ ps, HasTele (ids c ψ ps)
  /-- first-order definability of `ids` as a list-consuming telescope in parameters -/
  ids_def : ∀ c ψ, DefListTeleS 0 nP (nIdx c) fun _ ps => ids c ψ ps
  /-- first-order definability of `Φ` at fixed parameters -/
  Φ_def_at : ∀ ψ ps, DefTupleOp N (Φ ψ ps)
  /-- first-order definability of `Φ` jointly in tuple and parameters -/
  Φ_def : ∀ ψ c, c < N → DefFun (N + nP) fun v => Φ ψ (List.ofFn (fdrop v)) (padTuple (ftake v)) c
  /-- first-order definability of `fields` as a list-consuming telescope in holes -/
  fields_def_at : ∀ ψ c j ps, DefListTeleS 0 k (nF c j) fun _ hs => fields ψ c j ps hs
  /-- first-order definability of `fields` jointly in parameters and holes -/
  fields_def : ∀ ψ c j, DefTeleS (nP + k) (nF c j) fun v =>
    fields ψ c j (List.ofFn (ftake v)) (List.ofFn (fdrop v))
  /-- `resIdx` has fixed length independent of `(ps, hs, fs)` -/
  resIdx_len : ∀ ψ c j ps hs fs, (resIdx ψ c j ps hs fs).length = (resIdx ψ c j [] [] []).length
  /-- first-order definability of `resIdx` at fixed parameters -/
  resIdx_def_at : ∀ ψ c j ps l, DefFun (k + nF c j) fun v =>
    (resIdx ψ c j ps (List.ofFn (ftake v)) (List.ofFn (fdrop v))).getD l empty
  /-- first-order definability of `resIdx` jointly in parameters, holes, and fields -/
  resIdx_def : ∀ ψ c j l, DefFun (nP + k + nF c j) fun v =>
    (resIdx ψ c j (List.ofFn (ftake (ftake v))) (List.ofFn (fdrop (ftake v)))
      (List.ofFn (fdrop v))).getD l empty
  /-- first-order definability of constructor injections -/
  inj_def : ∀ ψ c j, DefListFun 0 (nF c j) fun _ fs => inj ψ c j fs

namespace LfpDatum

variable {V : Type w} [SetTheory V] (D : LfpDatum V)

private theorem list_ofFn_getD {n : Nat} {L : List V} (hL : L.length = n) :
    (List.ofFn fun i : Fin n => L.getD i.val empty) = L := by
  apply List.ext_getElem (by simp [hL])
  intro i h1 h2
  simp only [List.getElem_ofFn, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h2, Option.getD_some]

private theorem defListTeleS_congr : ∀ {n m k : Nat} {F F' : (Fin k → V) → List V → TeleS V m},
    DefListTeleS k n m F → (∀ env as, as.length = n → F env as = F' env as) →
    DefListTeleS k n m F'
  | 0, _, _, _, _, hF, heq => DefTeleS.congr hF fun env => heq env [] rfl
  | n + 1, _, _, _, _, hF, heq =>
    defListTeleS_congr (n := n) hF fun v as hl => heq (ftail v) (v 0 :: as) (by simp [hl])

private theorem defListTeleS_comp_tuple : ∀ {n m k p : Nat}
    {F : (Fin k → V) → List V → TeleS V m} {Gs : Fin k → (Fin p → V) → V},
    DefListTeleS k n m F → (∀ i, DefFun p (Gs i)) →
    DefListTeleS p n m fun env as => F (fun i => Gs i env) as
  | 0, _, _, _, _, _, hF, hG => DefTeleS.comp_tuple hF hG
  | n + 1, m, k, p, F, Gs, hF, hG =>
    defListTeleS_congr (n := n) (m := m) (k := p + 1)
      (defListTeleS_comp_tuple (n := n) (m := m) (k := k + 1) (p := p + 1)
        (Gs := fun i v => match i with
          | ⟨0, _⟩ => v 0
          | ⟨j + 1, hj⟩ => Gs ⟨j, Nat.lt_of_succ_lt_succ hj⟩ (ftail v))
        hF
        (fun i => match i with
          | ⟨0, _⟩ => DefFun.proj 0
          | ⟨j + 1, hj⟩ => DefFun.comp_tuple (hG ⟨j, Nat.lt_of_succ_lt_succ hj⟩)
              (fun l => DefFun.proj l.succ)))
      fun v as _ => by
        have hft : ftail (fun i : Fin (k + 1) => match i with
            | ⟨0, _⟩ => v 0
            | ⟨j + 1, hj⟩ => Gs ⟨j, Nat.lt_of_succ_lt_succ hj⟩ (ftail v)) =
            fun j => Gs j (ftail v) := by
          funext j; rfl
        rw [hft]; rfl

private theorem defListTeleS_apply_defList : ∀ {n m k : Nat}
    {F : (Fin k → V) → List V → TeleS V m} {L : (Fin k → V) → List V},
    DefListTeleS k n m F → DefList k n L → DefTeleS k m fun env => F env (L env)
  | 0, _, _, F, L, hF, hL => hF.congr fun env => by
    cases h : L env with
    | nil => rfl
    | cons _ _ => have := hL.length env; simp [h] at this
  | n + 1, m, k, F, L, hF, hL => by
    let L' : (Fin k → V) → List V := fun env => (L env).tail
    have hL' : DefList k n L' :=
      ⟨fun env => by have := hL.length env; cases h : L env <;> simp_all [L'],
       fun i hi => (hL.getD (i + 1) (Nat.succ_lt_succ hi)).congr fun env => by
         have := hL.length env
         cases h : L env with
         | nil => simp [h] at this
         | cons _ _ => simp [L', h]⟩
    have h0 : DefFun k fun env => (L env).getD 0 empty := hL.getD 0 (Nat.zero_lt_succ n)
    have hstep : DefListTeleS k n m fun env as => F env ((L env).getD 0 empty :: as) :=
      defListTeleS_congr
        (defListTeleS_comp_tuple
          (Gs := Fin.cases (fun env => (L env).getD 0 empty) (fun i env => env i))
          hF (fun i => Fin.cases
            (motive := fun j => DefFun k
              (Fin.cases (fun env => (L env).getD 0 empty) (fun i env => env i) j))
            h0 (fun j => DefFun.proj j) i))
        fun env as _ => by
          have hft : ftail (fun i : Fin (k + 1) =>
              Fin.cases (fun w => (L w).getD 0 empty) (fun j w => w j) i env) = env := by
            funext j; rfl
          rw [hft]; rfl
    refine (defListTeleS_apply_defList hstep hL').congr fun env => ?_
    have := hL.length env
    cases h : L env with
    | nil => simp [h] at this
    | cons _ _ => simp [L', h]

@[fo_def] theorem _root_.ConLeche.SetTheory.Tower.DefTeleS.lfpDatum_params {m : Nat}
    (D : LfpDatum V) (ψ : Name → Nat) :
    DefTeleS m D.nP fun _ => D.params ψ :=
  DefTeleS.const (D.params_def ψ)

@[fo_def] theorem _root_.ConLeche.SetTheory.Tower.DefTeleS.lfpDatum_pars {m : Nat}
    (D : LfpDatum V) (mm : Nat) (ψ : Name → Nat) :
    DefTeleS m D.nP fun _ => D.pars mm ψ :=
  DefTeleS.const (D.pars_def mm ψ)

@[fo_def] theorem _root_.ConLeche.SetTheory.Tower.DefListTeleS.lfpDatum_ids {m : Nat}
    (D : LfpDatum V) (c : Nat) (ψ : Name → Nat) :
    DefListTeleS m D.nP (D.nIdx c) fun _ ps => D.ids c ψ ps :=
  defListTeleS_comp_tuple (Gs := fun i _ => i.elim0) (D.ids_def c ψ) fun i => i.elim0

@[fo_def] theorem _root_.ConLeche.SetTheory.Tower.DefTeleS.lfpDatum_ids_const {m : Nat}
    (D : LfpDatum V) (c : Nat) (ψ : Name → Nat) (ps : List V) :
    DefTeleS m (D.nIdx c) fun _ => D.ids c ψ ps :=
  DefTeleS.const (D.ids_def_at c ψ ps)

@[fo_def] theorem _root_.ConLeche.SetTheory.Tower.DefTeleS.lfpDatum_ids {m : Nat}
    (D : LfpDatum V) (c : Nat) (ψ : Name → Nat) {Ps : (Fin m → V) → List V}
    (hPs : DefList m D.nP Ps) :
    DefTeleS m (D.nIdx c) fun env => D.ids c ψ (Ps env) :=
  defListTeleS_apply_defList (DefListTeleS.lfpDatum_ids D c ψ) hPs

@[fo_def] theorem _root_.ConLeche.SetTheory.Tower.DefListTeleS.lfpDatum_fields_constPs {m : Nat}
    (D : LfpDatum V) (ψ : Name → Nat) (c j : Nat) (ps : List V) :
    DefListTeleS m D.k (D.nF c j) fun _ hs => D.fields ψ c j ps hs :=
  defListTeleS_comp_tuple (Gs := fun i _ => i.elim0) (D.fields_def_at ψ c j ps) fun i => i.elim0

@[fo_def] theorem _root_.ConLeche.SetTheory.Tower.DefTeleS.lfpDatum_fields_constPs {m : Nat}
    (D : LfpDatum V) (ψ : Name → Nat) (c j : Nat) (ps : List V)
    {Hs : (Fin m → V) → List V} (hHs : DefList m D.k Hs) :
    DefTeleS m (D.nF c j) fun env => D.fields ψ c j ps (Hs env) :=
  defListTeleS_apply_defList (DefListTeleS.lfpDatum_fields_constPs D ψ c j ps) hHs

@[fo_def] theorem _root_.ConLeche.SetTheory.Tower.DefTeleS.lfpDatum_fields {m : Nat}
    (D : LfpDatum V) (ψ : Name → Nat) (c j : Nat)
    {Ps Hs : (Fin m → V) → List V} (hPs : DefList m D.nP Ps) (hHs : DefList m D.k Hs) :
    DefTeleS m (D.nF c j) fun env => D.fields ψ c j (Ps env) (Hs env) :=
  (DefTeleS.comp_tuple (D.fields_def ψ c j)
    (DefFun.fappend_apply (fun i => hPs.getD i.val i.isLt)
      (fun i => hHs.getD i.val i.isLt))).congr fun env => by
    rw [ftake_fappend, fdrop_fappend, list_ofFn_getD (hPs.length env),
      list_ofFn_getD (hHs.length env)]

@[fo_def] theorem _root_.ConLeche.SetTheory.DefFun.lfpDatum_resIdx_getD_constPs {m : Nat}
    (D : LfpDatum V) (ψ : Name → Nat) (c j l : Nat) (ps : List V)
    {Hs Fs : (Fin m → V) → List V} (hHs : DefList m D.k Hs) (hFs : DefList m (D.nF c j) Fs) :
    DefFun m fun env => (D.resIdx ψ c j ps (Hs env) (Fs env)).getD l empty :=
  (DefFun.comp_tuple (D.resIdx_def_at ψ c j ps l)
    (DefFun.fappend_apply (fun i => hHs.getD i.val i.isLt)
      (fun i => hFs.getD i.val i.isLt))).congr fun env => by
    rw [ftake_fappend, fdrop_fappend, list_ofFn_getD (hHs.length env),
      list_ofFn_getD (hFs.length env)]

@[fo_def] theorem _root_.ConLeche.SetTheory.DefFun.lfpDatum_resIdx_getD {m : Nat}
    (D : LfpDatum V) (ψ : Name → Nat) (c j l : Nat)
    {Ps Hs Fs : (Fin m → V) → List V}
    (hPs : DefList m D.nP Ps) (hHs : DefList m D.k Hs) (hFs : DefList m (D.nF c j) Fs) :
    DefFun m fun env => (D.resIdx ψ c j (Ps env) (Hs env) (Fs env)).getD l empty :=
  (DefFun.comp_tuple (D.resIdx_def ψ c j l)
    (DefFun.fappend_apply
      (DefFun.fappend_apply (fun i => hPs.getD i.val i.isLt)
        (fun i => hHs.getD i.val i.isLt))
      (fun i => hFs.getD i.val i.isLt))).congr fun env => by
    rw [ftake_fappend, fdrop_fappend, ftake_fappend, fdrop_fappend,
      list_ofFn_getD (hPs.length env), list_ofFn_getD (hHs.length env),
      list_ofFn_getD (hFs.length env)]

@[fo_def] theorem _root_.ConLeche.SetTheory.DefList.lfpDatum_resIdx_constPs {m : Nat}
    (D : LfpDatum V) (ψ : Name → Nat) (c j : Nat) (ps : List V)
    {Hs Fs : (Fin m → V) → List V} (hHs : DefList m D.k Hs) (hFs : DefList m (D.nF c j) Fs) :
    DefList m (D.resIdx ψ c j [] [] []).length fun env => D.resIdx ψ c j ps (Hs env) (Fs env) :=
  ⟨fun env => D.resIdx_len ψ c j ps (Hs env) (Fs env),
   fun l _ => DefFun.lfpDatum_resIdx_getD_constPs D ψ c j l ps hHs hFs⟩

@[fo_def] theorem _root_.ConLeche.SetTheory.DefList.lfpDatum_resIdx {m : Nat}
    (D : LfpDatum V) (ψ : Name → Nat) (c j : Nat)
    {Ps Hs Fs : (Fin m → V) → List V}
    (hPs : DefList m D.nP Ps) (hHs : DefList m D.k Hs) (hFs : DefList m (D.nF c j) Fs) :
    DefList m (D.resIdx ψ c j [] [] []).length fun env =>
      D.resIdx ψ c j (Ps env) (Hs env) (Fs env) :=
  ⟨fun env => D.resIdx_len ψ c j (Ps env) (Hs env) (Fs env),
   fun l _ => DefFun.lfpDatum_resIdx_getD D ψ c j l hPs hHs hFs⟩

@[fo_def] theorem _root_.ConLeche.SetTheory.DefFun.lfpDatum_inj {m : Nat}
    (D : LfpDatum V) (ψ : Name → Nat) (c j : Nat)
    {Fs : (Fin m → V) → List V} (hFs : DefList m (D.nF c j) Fs) :
    DefFun m fun env => D.inj ψ c j (Fs env) :=
  DefListFun.apply_defList
    (DefListFun.comp_tuple (Gs := fun i _ => i.elim0) (D.inj_def ψ c j) fun i => i.elim0) hFs

@[fo_def] theorem _root_.ConLeche.SetModel.DefListFun.piTele_const {k n m : Nat}
    {F : (Fin k → V) → List V → TeleS V m} (c : V)
    {hF' : ∀ env as, HasTele (F env as)} {hB' : ∀ _env _as, HasListFun m fun _ => c}
    (hF : DefListTeleS k n m F) :
    DefListFun k n fun env as => piTele (F env as) (fun _ => c) (hF' env as) (hB' env as) :=
  DefListFun.piTele_tail hF (DefListFun.constV c)

/-- Member `mm`'s name. -/
@[expose] def member (mm : Nat) : Name := D.names.getD mm .anonymous

/-- The tuple of index-tuple sets at the parameters. -/
@[expose] noncomputable def idx (ψ : Name → Nat) (ps : List V) : Nat → V :=
  fun c => towerSet (D.u c ψ) (D.ids c ψ ps) (D.ids_def_at c ψ ps)

@[fo_def] theorem _root_.ConLeche.SetTheory.DefFun.lfpDatum_idx_const {m : Nat}
    (D : LfpDatum V) (ψ : Name → Nat) (ps : List V) (c : Nat) :
    DefFun m fun _ => D.idx ψ ps c :=
  DefFun.const _

@[fo_def] theorem _root_.ConLeche.SetTheory.DefFun.lfpDatum_idx {m : Nat}
    (D : LfpDatum V) (ψ : Name → Nat) {Ps : (Fin m → V) → List V} (hPs : DefList m D.nP Ps)
    (c : Nat) : DefFun m fun env => D.idx ψ (Ps env) c := by
  unfold idx
  exact ConLeche.SetTheory.Tower.DefFun.towerSet_apply (DefTeleS.lfpDatum_ids D c ψ hPs)

/-- **The carrier**: the least pre-fixed tuple of the operator. -/
@[expose] noncomputable def carrier (ψ : Name → Nat) (ps : List V) : Nat → V :=
  lfpTuple (D.w ψ) D.N (D.idx ψ ps) (D.Φ ψ ps) (D.Φ_def_at ψ ps)

@[fo_def] theorem _root_.ConLeche.SetTheory.DefFun.lfpDatum_carrier_const {k : Nat}
    (D : LfpDatum V) (ψ : Name → Nat) (ps : List V) (m : Nat) :
    DefFun k fun _ => D.carrier ψ ps m :=
  DefFun.const _

@[fo_def] theorem _root_.ConLeche.SetTheory.DefFun.lfpDatum_carrier {k : Nat}
    (D : LfpDatum V) (ψ : Name → Nat) {Ps : (Fin k → V) → List V} (hPs : DefList k D.nP Ps)
    {m : Nat} (hm : m < D.N) : DefFun k fun env => D.carrier ψ (Ps env) m := by
  unfold carrier
  refine DefFun.lfpTuple_apply (fun c _ => DefFun.lfpDatum_idx D ψ hPs c)
    (fun env => D.Φ_def_at ψ (Ps env)) (fun c hc => ?_) hm
  exact (DefFun.comp_tuple (D.Φ_def ψ c hc)
    (DefFun.fappend_apply (fun i => DefFun.ftake_proj i)
      (fun i => (hPs.getD i.val i.isLt).comp fun j => DefFun.fdrop_proj j))).congr fun v => by
    rw [ftake_fappend, fdrop_fappend, list_ofFn_getD (hPs.length (fdrop v))]

/-- **Member `m`'s hole value** at the tuple `X`: the abstraction over its indices of `X m` at
the index tuple. -/
@[expose] noncomputable def holeVal (ψ : Name → Nat) (ps : List V) (X : Nat → V) (m : Nat) : V :=
  lamTele (D.ids m ψ ps) (fun is => SetTheory.app (X m) (ptAt (D.u m ψ) (mkTower is)))
    (D.ids_def_at m ψ ps)
    (DefListFun.of_defList fun p _ L _ hL => by fo_def)

@[fo_def] theorem _root_.ConLeche.SetTheory.DefFun.lfpDatum_holeVal {k : Nat}
    (D : LfpDatum V) (ψ : Name → Nat) {Ps : (Fin k → V) → List V} (hPs : DefList k D.nP Ps)
    {X : (Fin k → V) → Nat → V} {m : Nat} (hX : DefFun k fun env => X env m) :
    DefFun k fun env => D.holeVal ψ (Ps env) (X env) m := by
  unfold holeVal
  refine DefFun.lamTele_apply (DefTeleS.lfpDatum_ids D m ψ hPs) ?_
  exact DefListFun.of_defList fun p E L hE hL =>
    DefFun.app_apply (DefFun.comp_tuple hX fun i => hE i)
      (ConLeche.SetTheory.Tower.DefFun.ptAt_apply _
        (ConLeche.SetTheory.Tower.DefFun.mkTower_apply hL))

@[fo_def] theorem _root_.ConLeche.SetTheory.DefFun.lfpDatum_holeVal_constPs {k : Nat}
    (D : LfpDatum V) (ψ : Name → Nat) (ps : List V)
    {X : (Fin k → V) → Nat → V} {m : Nat} (hX : DefFun k fun env => X env m) :
    DefFun k fun env => D.holeVal ψ ps (X env) m := by
  unfold holeVal
  refine DefFun.lamTele_apply (DefTeleS.lfpDatum_ids_const D m ψ ps) ?_
  exact DefListFun.of_defList fun p E L hE hL =>
    DefFun.app_apply (DefFun.comp_tuple hX fun i => hE i)
      (ConLeche.SetTheory.Tower.DefFun.ptAt_apply _
        (ConLeche.SetTheory.Tower.DefFun.mkTower_apply hL))

/-- **The holes** at `(ps, X)`, one per member. -/
@[expose] noncomputable def holes (ψ : Name → Nat) (ps : List V) (X : Nat → V) : List V :=
  (List.range D.k).map (D.holeVal ψ ps X)

@[fo_def] theorem _root_.ConLeche.SetTheory.DefList.lfpDatum_holes {k : Nat}
    (D : LfpDatum V) (ψ : Name → Nat) {Ps : (Fin k → V) → List V} (hPs : DefList k D.nP Ps)
    {X : (Fin k → V) → Nat → V} (hX : ∀ m, m < D.k → DefFun k fun env => X env m) :
    DefList k D.k fun env => D.holes ψ (Ps env) (X env) :=
  DefList.map_range D.k fun m hm => DefFun.lfpDatum_holeVal D ψ hPs (hX m hm)

@[fo_def] theorem _root_.ConLeche.SetTheory.DefList.lfpDatum_holes_constPs {k : Nat}
    (D : LfpDatum V) (ψ : Name → Nat) (ps : List V)
    {X : (Fin k → V) → Nat → V} (hX : ∀ m, m < D.k → DefFun k fun env => X env m) :
    DefList k D.k fun env => D.holes ψ ps (X env) :=
  DefList.map_range D.k fun m hm => DefFun.lfpDatum_holeVal_constPs D ψ ps (hX m hm)

/-- **The hole fit**: `fs` fits component `c`'s constructor `j` at the holes of `(ps, X)`, and
its result index values are the components of the index tuple `t`. -/
@[expose] def HFits (ψ : Name → Nat) (ps : List V) (X : Nat → V) (t : V) (c j : Nat) (fs : List V) :
    Prop :=
  j < D.nctors c ∧ FitsS (D.fields ψ c j ps (D.holes ψ ps X)) fs ∧
    (D.resIdx ψ c j ps (D.holes ψ ps X) fs).length = D.nIdx c ∧
    ∀ l, l < D.nIdx c → (D.resIdx ψ c j ps (D.holes ψ ps X) fs).getD l empty = projS l t

/-- **The hole fit is accessible with the bound `A`** (`LfpDatum.FitAcc`). -/
@[expose] def FitAcc (ψ : Name → Nat) (ps : List V) (A : V) : Prop :=
  ∀ X, InTupleSpace (D.w ψ) D.N (D.idx ψ ps) X → ∀ c, c < D.N → ∀ (t : V) (j : Nat) (fs : List V),
    D.HFits ψ ps X t c j fs → ∃ (B g : V), B ⊆ˢ A ∧
      g ∈ˢ piSet B (fun _ => occSpace D.N (D.idx ψ ps) X) ∧
      ∀ X', InTupleSpace (D.w ψ) D.N (D.idx ψ ps) X' →
        (∀ b, b ∈ˢ B → app g b ∈ˢ occSpace D.N (D.idx ψ ps) X') → D.HFits ψ ps X' t c j fs

variable {D}

/-- **An accessible fit grows with the tuple.** -/
theorem FitAcc.mono {ψ : Name → Nat} {ps : List V} {A : V} (h : D.FitAcc ψ ps A)
    {X Y : Nat → V} (hX : InTupleSpace (D.w ψ) D.N (D.idx ψ ps) X)
    (hY : InTupleSpace (D.w ψ) D.N (D.idx ψ ps) Y) (hXY : TupleLe D.N (D.idx ψ ps) X Y)
    {c : Nat} (hc : c < D.N) {t : V} {j : Nat} {fs : List V} (hf : D.HFits ψ ps X t c j fs) :
    D.HFits ψ ps Y t c j fs := by
  obtain ⟨B, g, -, hg, hs⟩ := h X hX c hc t j fs hf
  exact hs Y hY fun b hb => occSpace_mono hXY _ (app_mem_of_mem_piSet hg hb)

/-- **An operator whose fibres are the injections of an accessible fit is accessible.** -/
theorem FitAcc.accTuple {ψ : Name → Nat} {ps : List V} {A : V} (h : D.FitAcc ψ ps A)
    (hfib : ∀ X, InTupleSpace (D.w ψ) D.N (D.idx ψ ps) X → ∀ c, c < D.N →
      ∀ t, t ∈ˢ D.idx ψ ps c → ∀ x,
        x ∈ˢ SetTheory.app (D.Φ ψ ps X c) t ↔ ∃ j fs, D.HFits ψ ps X t c j fs ∧ x = D.inj ψ c j fs) :
    AccTuple (D.w ψ) D.N (D.idx ψ ps) D.N (D.idx ψ ps) (D.Φ ψ ps) A := by
  intro X hX c hc t ht x hx
  obtain ⟨j, fs, hf, rfl⟩ := (hfib X hX c hc t ht x).mp hx
  obtain ⟨B, g, hB, hg, hs⟩ := h X hX c hc t j fs hf
  exact ⟨B, g, hB, hg, fun X' hX' h' => (hfib X' hX' c hc t ht _).mpr ⟨j, fs, hs X' hX' h', rfl⟩⟩

/-- **A hole applied to fitting indices is the tuple's component** at the index tuple. -/
theorem holeVal_app {ψ : Name → Nat} {ps : List V} {X : Nat → V} {m : Nat} {is : List V}
    (his : FitsS (D.ids m ψ ps) is) :
    appList (D.holeVal ψ ps X m) is = SetTheory.app (X m) (ptAt (D.u m ψ) (mkTower is)) :=
  appList_lamTele _ his

end LfpDatum

variable {V : Type w} [SetTheory V]

/-- **The lfp clause** of the block `D` in the model `M` (`LfpClause`), on values. -/
structure LfpClause (M : Name → List Nat → V) (D : LfpDatum V) : Prop where
  /-- the members come first among the components -/
  kN : D.k ≤ D.N
  /-- every component's index telescope lies in its index sort, at fitting parameters -/
  idxOk : ∀ (ψ : Name → Nat) (ps : List V), FitsS (D.params ψ) ps →
    ∀ c, c < D.N → TeleIn (D.u c ψ) (D.ids c ψ ps)
  /-- `Φ` maps the tuple space into itself -/
  maps : ∀ (ψ : Name → Nat) (ps : List V), FitsS (D.params ψ) ps →
    MapsTuple (D.w ψ) D.N (D.idx ψ ps) (D.Φ ψ ps)
  /-- the hole fit is accessible, with a bound of the level at a `Type`-valued block -/
  fitAcc : ∀ (ψ : Name → Nat) (ps : List V), FitsS (D.params ψ) ps →
    ∃ A, (D.w ψ ≠ 0 → A ∈ˢ (tg (D.w ψ) : V)) ∧ D.FitAcc ψ ps A
  /-- what `Φ` is: component `c`'s fibre at `(X, t)` is the injections of the hole fits -/
  fibre : ∀ (ψ : Name → Nat) (ps : List V), FitsS (D.params ψ) ps →
    ∀ X, InTupleSpace (D.w ψ) D.N (D.idx ψ ps) X → ∀ c, c < D.N →
    ∀ t, t ∈ˢ D.idx ψ ps c → ∀ x,
      x ∈ˢ SetTheory.app (D.Φ ψ ps X c) t ↔ ∃ j fs, D.HFits ψ ps X t c j fs ∧ x = D.inj ψ c j fs
  /-- the leaf: a member's former at fitting parameters and its own indices is the carrier's
  component at the index tuple -/
  leaf : ∀ mm, mm < D.k → ∀ (ψ : Name → Nat) (ps is : List V),
    FitsS (D.params ψ) ps → FitsS (D.ids mm ψ ps) is →
    appList (M (D.member mm) (D.lps.map ψ)) (ps ++ is)
      = SetTheory.app (D.carrier ψ ps mm) (ptAt (D.u mm ψ) (mkTower is))
  /-- at a `Prop`-valued block every injection is the point -/
  mkZero : ∀ ψ : Name → Nat, D.w ψ = 0 → ∀ c j fs, D.inj ψ c j fs = pt
  /-- at a `Type`-valued block the injections are injective across a component's constructors -/
  mkInj : ∀ ψ : Name → Nat, D.w ψ ≠ 0 → ∀ c, c < D.N → ∀ j fs j' fs',
    j < D.nctors c → j' < D.nctors c →
    fs.length = D.nF c j → fs'.length = D.nF c j' →
    D.inj ψ c j fs = D.inj ψ c j' fs' → j = j' ∧ fs = fs'
  /-- the constructors: at fitting parameters and a hole fit at the carrier, the injection -/
  ctor : ∀ c, c < D.N → ∀ j (ψ : Name → Nat) (ps fs : List V) (t : V),
    FitsS (D.params ψ) ps → t ∈ˢ D.idx ψ ps c →
    D.HFits ψ ps (D.carrier ψ ps) t c j fs →
    appList (M (D.ctorName c j) (D.lps.map ψ)) (ps ++ fs) = D.inj ψ c j fs
  /-- each member's own parameter telescope fits exactly where the block's does -/
  parsFit : ∀ mm, mm < D.k → ∀ (ψ : Name → Nat) (ps : List V),
    FitsS (D.pars mm ψ) ps ↔ FitsS (D.params ψ) ps
  /-- the constructors' result indices fit the index telescope at the carrier -/
  resIdxFit : ∀ (ψ : Name → Nat) (ps : List V), FitsS (D.params ψ) ps →
    ∀ c, c < D.N → ∀ j, j < D.nctors c → ∀ fs : List V,
      FitsS (D.fields ψ c j ps (D.holes ψ ps (D.carrier ψ ps))) fs →
      FitsS (D.ids c ψ ps) (D.resIdx ψ c j ps (D.holes ψ ps (D.carrier ψ ps)) fs)
  /-- at a `Type`-valued block no injection is the point -/
  injNePt : ∀ ψ : Name → Nat, D.w ψ ≠ 0 → ∀ c j fs, D.inj ψ c j fs ≠ pt
  /-- above `Prop` the injections read no level -/
  injFrame : ∀ ψ ψ' : Name → Nat, D.w ψ ≠ 0 → D.w ψ' ≠ 0 →
    ∀ c j fs, D.inj ψ c j fs = D.inj ψ' c j fs
  /-- the constructors' fields are small at a `Type`-valued block, at every tuple of the space -/
  fieldsOk : ∀ (ψ : Name → Nat) (ps : List V), FitsS (D.params ψ) ps → D.w ψ ≠ 0 →
    ∀ X, InTupleSpace (D.w ψ) D.N (D.idx ψ ps) X → ∀ c, c < D.N → ∀ j, j < D.nctors c →
      TeleIn (D.w ψ) (D.fields ψ c j ps (D.holes ψ ps X))

namespace LfpClause

variable {M : Name → List Nat → V} {D : LfpDatum V}

/-- **Transport**: the clause reads the model only at the members' and constructors' names. -/
theorem congr (h : LfpClause M D) {M' : Name → List Nat → V}
    (hag : ∀ mm, mm < D.k → M' (D.member mm) = M (D.member mm))
    (hagC : ∀ c, c < D.N → ∀ j, j < D.nctors c → M' (D.ctorName c j) = M (D.ctorName c j)) :
    LfpClause M' D where
  kN := h.kN
  idxOk := h.idxOk
  maps := h.maps
  fitAcc := h.fitAcc
  fibre := h.fibre
  leaf := fun mm hmm ψ ps is hp hi => by rw [hag mm hmm]; exact h.leaf mm hmm ψ ps is hp hi
  mkZero := h.mkZero
  mkInj := h.mkInj
  ctor := fun c hc j ψ ps fs t hp ht hf => by
    rw [hagC c hc j hf.1]; exact h.ctor c hc j ψ ps fs t hp ht hf
  parsFit := h.parsFit
  resIdxFit := h.resIdxFit
  injNePt := h.injNePt
  injFrame := h.injFrame
  fieldsOk := h.fieldsOk

/-- **The operator is accessible** (`AccW`). -/
theorem acc (h : LfpClause M D) (ψ : Name → Nat) (ps : List V) (hp : FitsS (D.params ψ) ps) :
    AccW (D.w ψ) D.N (D.idx ψ ps) (D.Φ ψ ps) :=
  (h.fitAcc ψ ps hp).elim fun A hA => ⟨A, hA.1, hA.2.accTuple (h.fibre ψ ps hp)⟩

/-- **The hole fit grows with the tuple.** -/
theorem fitsMono (h : LfpClause M D) (ψ : Name → Nat) (ps : List V) (hp : FitsS (D.params ψ) ps)
    (X Y : Nat → V) (hX : InTupleSpace (D.w ψ) D.N (D.idx ψ ps) X)
    (hY : InTupleSpace (D.w ψ) D.N (D.idx ψ ps) Y) (hXY : TupleLe D.N (D.idx ψ ps) X Y)
    (c : Nat) (hc : c < D.N) (t : V) (j : Nat) (fs : List V) (hf : D.HFits ψ ps X t c j fs) :
    D.HFits ψ ps Y t c j fs :=
  (h.fitAcc ψ ps hp).elim fun _ hA => hA.2.mono hX hY hXY hc hf

/-- **(W)**: the operator has a closed tuple. -/
theorem closed (h : LfpClause M D) {ψ : Name → Nat} {ps : List V} (hp : FitsS (D.params ψ) ps) :
    ∃ L, IsClosedTuple (D.w ψ) D.N (D.idx ψ ps) (D.Φ ψ ps) L :=
  (h.acc ψ ps hp).closed (hΦ := D.Φ_def_at ψ ps) (h.maps ψ ps hp)

/-- **The operator is monotone.** -/
theorem mono (h : LfpClause M D) {ψ : Name → Nat} {ps : List V} (hp : FitsS (D.params ψ) ps) :
    MonoTuple (D.w ψ) D.N (D.idx ψ ps) (D.Φ ψ ps) :=
  (h.acc ψ ps hp).mono

/-- **The carrier is a fixed point**, componentwise. -/
theorem carrier_eq (h : LfpClause M D) {ψ : Name → Nat} {ps : List V}
    (hp : FitsS (D.params ψ) ps) {c : Nat} (hc : c < D.N) :
    D.Φ ψ ps (D.carrier ψ ps) c = D.carrier ψ ps c :=
  lfpTuple_eq (h.closed hp) (h.mono hp) (h.maps ψ ps hp) hc

/-- **The carrier's case analysis**: an element of component `c`'s carrier is the injection of
a hole fit at the carrier. -/
theorem carrier_case (h : LfpClause M D) {ψ : Name → Nat} {ps : List V}
    (hp : FitsS (D.params ψ) ps) {c : Nat} (hc : c < D.N) {t : V} (ht : t ∈ˢ D.idx ψ ps c)
    {x : V} (hx : x ∈ˢ SetTheory.app (D.carrier ψ ps c) t) :
    ∃ j fs, D.HFits ψ ps (D.carrier ψ ps) t c j fs ∧ x = D.inj ψ c j fs := by
  rw [← h.carrier_eq hp hc] at hx
  exact (h.fibre ψ ps hp _ (lfpTuple_mem _ _ _ _) c hc t ht x).mp hx

/-- **A hole fit at the carrier is a member**: the injection lies in the carrier's fibre. -/
theorem inj_mem (h : LfpClause M D) {ψ : Name → Nat} {ps : List V}
    (hp : FitsS (D.params ψ) ps) {c : Nat} (hc : c < D.N) {t : V} (ht : t ∈ˢ D.idx ψ ps c)
    {j : Nat} {fs : List V} (hf : D.HFits ψ ps (D.carrier ψ ps) t c j fs) :
    D.inj ψ c j fs ∈ˢ SetTheory.app (D.carrier ψ ps c) t := by
  rw [← h.carrier_eq hp hc]
  exact (h.fibre ψ ps hp _ (lfpTuple_mem _ _ _ _) c hc t ht _).mpr ⟨j, fs, hf, rfl⟩

/-- **Induction on the carrier** (task NOTERM, L5 Block; what a member class's `GraphRecKit.ind`
row reads): a property of the carrier's elements, one per component and index tuple, holds on
the whole carrier as soon as it holds at every injection of a hole fit at a tuple of the space
below the carrier all of whose elements have it (`lfpTuple_induction_of_def` at the separated tuple,
read through `fibre`). -/
theorem induction (h : LfpClause M D) {ψ : Name → Nat} {ps : List V}
    (hp : FitsS (D.params ψ) ps) (P : Nat → V → V → Prop)
    (hPdef : ∀ m, m < D.N → DefRel 2 fun v => P m (v 0) (v 1) := by fo_def)
    (hP : ∀ Y, InTupleSpace (D.w ψ) D.N (D.idx ψ ps) Y →
      TupleLe D.N (D.idx ψ ps) Y (D.carrier ψ ps) →
      (∀ m, m < D.N → ∀ t, t ∈ˢ D.idx ψ ps m → ∀ y, y ∈ˢ SetTheory.app (Y m) t → P m t y) →
      ∀ c, c < D.N → ∀ t, t ∈ˢ D.idx ψ ps c → ∀ j fs, D.HFits ψ ps Y t c j fs →
        P c t (D.inj ψ c j fs)) :
    ∀ c, c < D.N → ∀ t, t ∈ˢ D.idx ψ ps c → ∀ x, x ∈ˢ SetTheory.app (D.carrier ψ ps c) t →
      P c t x := by
  refine lfpTuple_induction_of_def (h.closed hp) (h.mono hp) (h.maps ψ ps hp) P hPdef
    fun c hc t ht x hx => ?_
  have hS := sepTuple_mem (D.w ψ) D.N (D.idx ψ ps) (D.Φ ψ ps) (D.Φ_def_at ψ ps) P
    (hasSep_sepTuple_of_def (D.Φ_def_at ψ ps) hPdef)
    (hasGraph_sepTuple_of_def (D.Φ_def_at ψ ps) hPdef)
  obtain ⟨j, fs, hf, rfl⟩ := (h.fibre ψ ps hp _ hS c hc t ht x).mp hx
  exact hP _ hS (sepTuple_le _ _ _ _ _ _ _ _)
    (fun m _ t ht y hy => (mem_app_sepTuple_imp ht hy).2) c hc t ht j fs hf

end LfpClause

/-! ## The block records -/

/-- **A recorded block is stored** (`LfpStored`, model-free). -/
@[expose] def LfpStored (env : Env) (D : LfpDatum V) : Prop :=
  (∀ mm, mm < D.k → ∃ cv caps, env.find? (D.member mm) = some (.indInfo cv caps)) ∧
  ∀ c, c < D.N → ∀ j, j < D.nctors c →
    ∃ cv nP nF iT, env.find? (D.ctorName c j) = some (.ctorInfo cv nP nF iT)

/-- **A recorded block's formers have its telescope's value** (`LfpReads`): a former showing
its telescope is syntactically an `n`-fold `∀` over a sort, and its stored type's value is the
function space over its own parameters and indices into the block's universe. -/
@[expose] def LfpReads (env : Env) (M : Name → List Nat → V) (D : LfpDatum V) : Prop :=
  ∀ mm, mm < D.k → ∃ cv caps, env.find? (D.member mm) = some (.indInfo cv caps) ∧
    cv.levelParams = D.lps ∧ D.nP + D.nIdx mm = caps.nparams + caps.nIdx ∧
    (ConLeche.formerDefHeaded cv = false →
      (cv.type.stripPis (caps.nparams + caps.nIdx)).isSome = true ∧
      ∃ s, piBody (caps.nparams + caps.nIdx) cv.type = .sort s) ∧
    (∀ ψ : Name → Nat, evalS M ψ cv.type =
      piTele (D.pars mm ψ) fun ps => piTele (D.ids mm ψ ps) fun _ => univ (D.w ψ)) ∧
    ∀ ψ₁ ψ₂ : Name → Nat, (∀ q ∈ cv.levelParams, ψ₁ q = ψ₂ q) → D.w ψ₁ = D.w ψ₂

/-- The free-variable valuation of a canonical crest: the parameters at levels `0 ..< nP`,
then the holes. -/
@[expose] noncomputable def crestVal (ps hs : List V) : Nat → V := fun l => (ps ++ hs).getD l empty

@[fo_def] theorem _root_.ConLeche.SetTheory.DefFrame.crestVal_apply_constPs {m nH : Nat}
    (ps : List V) {Hs : (Fin m → V) → List V} (hHs : DefList m nH Hs) :
    DefFrame m fun env => crestVal ps (Hs env) :=
  ⟨fun l => DefFun.list_getD_apply l (DefList.append (DefList.const ps) hHs) DefFun.empty⟩

@[fo_def] theorem _root_.ConLeche.SetTheory.DefFrame.crestVal_apply {m nP nH : Nat}
    {Ps Hs : (Fin m → V) → List V} (hPs : DefList m nP Ps) (hHs : DefList m nH Hs) :
    DefFrame m fun env => crestVal (Ps env) (Hs env) :=
  ⟨fun l => DefFun.list_getD_apply l (DefList.append hPs hHs) DefFun.empty⟩

/-- **A recorded block's constructors read as their hole telescopes** (`LfpCtorReads`): the
stored constructor type's parameters fit where the block's do; its canonical abstraction
(`nestCanonCrest`, every member application abstracted) mentions no member, and read at the
parameters and holes is an `nF`-fold `∀` whose domains agree with the clause's fields with
holes and whose body is member `c`'s hole at the result indices — at every hole frame whose
holes lie in their hole types; the result indices are the body's arguments' values (read by a
container frame at another frame's holes, task NOTERM sub-lane N). -/
@[expose] def LfpCtorReads (env : Env) (M : Name → List Nat → V) (D : LfpDatum V) : Prop :=
  D.names.length = D.k ∧
  ∀ c, c < D.k → ∀ j, j < D.nctors c → ∃ cv iT,
    env.find? (D.ctorName c j) = some (.ctorInfo cv D.nP (D.nF c j) iT) ∧
    cv.type.hasFvar = false ∧ cv.levelParams = D.lps ∧
    (∀ (ψ : Name → Nat) (ps : List V), FitsS (D.params ψ) ps →
      (cv.type.stripPis D.nP).isSome = true → FitsS (teleS M ψ D.nP cv.type) ps) ∧
    ∃ A, ConLeche.nestCanonCrest D.names (cv.levelParams.map .param) D.nP cv.type = some A ∧
      A.nestOcc D.names 0 0 = false ∧ (A.stripPis (D.nF c j)).isSome = true ∧
      (∃ (ty : Expr) (args : List Expr),
        piBody (D.nF c j) A = Expr.mkAppN (.fvar (D.nP + c) ty) args ∧
        ∀ (ψ : Name → Nat) (ps hs fs : List V), FitsS (D.params ψ) ps →
          D.resIdx ψ c j ps hs fs = args.map (eval M ψ (crestVal ps hs) (pushList fs ρ₀))) ∧
      ∀ (ψ : Name → Nat) (ps hs : List V), FitsS (D.params ψ) ps → hs.length = D.k →
        (∀ m, m < D.k → hs.getD m empty ∈ˢ
          piTele (D.ids m ψ ps) fun _ => (univ (D.w ψ) : V)) →
        TeleEq (evalTele M ψ (crestVal ps hs) (D.nF c j) ρ₀ A) (D.fields ψ c j ps hs) ∧
        ∀ fs : List V, FitsS (D.fields ψ c j ps hs) fs →
          eval M ψ (crestVal ps hs) (pushList fs ρ₀) (piBody (D.nF c j) A) =
            appList (hs.getD c empty) (D.resIdx ψ c j ps hs fs)

/-- **A recorded block's capability records and constructor shapes** (`LfpCaps`). -/
@[expose] def LfpCaps (env : Env) (D : LfpDatum V) : Prop :=
  (∀ mm, mm < D.k → ∃ cv caps, env.find? (D.member mm) = some (.indInfo cv caps) ∧
    (∀ ψ : Name → Nat, D.w ψ = 0 → (ConLeche.formerZ cv).holds ψ = true) ∧
    D.nP + D.nIdx mm = caps.nparams + caps.nIdx) ∧
  ∀ c, c < D.k → ∀ j, j < D.nctors c → ∃ cv nPc nF iT,
    env.find? (D.ctorName c j) = some (.ctorInfo cv nPc nF iT) ∧
    ∃ (bs : List Expr) (es : List Expr),
      cv.type.stripPis (nPc + nF)
        = some (bs, Expr.mkAppN (.const (D.member c) (cv.levelParams.map .param))
            (ConLeche.structPsAt nF nPc ++ es))

/-- **The converse of `LfpCtorReads`'s parameter clause**: a stored constructor's own
parameter binders, read at the model, fit only where the block's parameters do. -/
@[expose] def LfpCtorPars (env : Env) (M : Name → List Nat → V) (D : LfpDatum V) : Prop :=
  ∀ c, c < D.k → ∀ j, j < D.nctors c → ∀ (cv : ConstantVal) (iT : Name),
    env.find? (D.ctorName c j) = some (.ctorInfo cv D.nP (D.nF c j) iT) →
    ∀ (ψ : Name → Nat) (ps : List V), FitsS (teleS M ψ D.nP cv.type) ps → FitsS (D.params ψ) ps

/-- **The recorded result indices are the stored constructor type's**: at fitting parameters
and fields at the carrier's holes, the clause's `resIdx` is the stored constructor type's
conclusion's arguments past its `nP` parameter arguments, read at the model.
(`LfpCtorReads` reads the crest's body only as a value, `appList hole (resIdx …)`; this pins
its arguments.) -/
@[expose] def LfpResIdx (env : Env) (M : Name → List Nat → V) (D : LfpDatum V) : Prop :=
  ∀ c, c < D.k → ∀ j, j < D.nctors c → ∀ (cv : ConstantVal) (iT : Name),
    env.find? (D.ctorName c j) = some (.ctorInfo cv D.nP (D.nF c j) iT) →
    ∀ (ψ : Name → Nat) (ps fs : List V), FitsS (D.params ψ) ps →
      FitsS (D.fields ψ c j ps (D.holes ψ ps (D.carrier ψ ps))) fs →
      ((piBody (D.nF c j) (piBody D.nP cv.type)).getAppArgs.drop D.nP).map
          (eval M ψ σ₀ (pushList fs (pushList ps ρ₀))) =
        D.resIdx ψ c j ps (D.holes ψ ps (D.carrier ψ ps)) fs

/-- **A recorded block's constructors, read back** (task NOTERM, block install sub-lane R):
the converse parameter clause (`LfpCtorPars`) and the result-index clause (`LfpResIdx`), what
the generated recursors read of every recorded block beyond `LfpCtorReads`. -/
@[expose] def LfpCtorRes (env : Env) (M : Name → List Nat → V) (D : LfpDatum V) : Prop :=
  LfpCtorPars env M D ∧ LfpResIdx env M D

/-- **Everything recorded of one block** (`EnvModelM.lfp_ok`'s conjunction, then
`LfpCtorRes`). -/
@[expose] def LfpOk (env : Env) (M : Name → List Nat → V) (D : LfpDatum V) : Prop :=
  LfpClause M D ∧ LfpStored env D ∧ LfpReads env M D ∧ LfpCtorReads env M D ∧
    LfpCaps env D ∧ LfpCtorRes env M D

end ConLeche.Model
