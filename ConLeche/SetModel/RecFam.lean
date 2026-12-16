module

public import ConLeche.SetModel.RecTele
public import ConLeche.SetModel.UnionRec
public import ConLeche.SetModel.VList

@[expose] public section

/-!
# A recursor family over the graph kit, on values (task NOTERM, wave B, L5 Gen)

A block's recursors `rec_0 … rec_{K-1}` are ONE recursion: per prefix spine `xs` (parameters,
motives, minors) a `GraphRecKit` over the tagged union of the classes' carriers
(`SetModel/GraphRec.lean`, `SetModel/UnionRec.lean`).  Recursor `c`'s value is that kit's
recursor abstracted over `rec_c`'s value telescope `T c` (`recTele`, `SetModel/RecTele.lean`):
at a fitting spine `xs ++ is ++ [x]` it is `(kit xs).recAt (tagged c (tupOf c is) x)`.

This is the set-level home of `Semantics/Tower/BlockRecTower.lean`'s graph family
(`GraphFamData`, `famCandG`, `famCandG_mem`, `famCandG_fold`, `famCandG_hCand`) and of the
leaf it fed (`blockRecAV`, the Σ'-chain choice of a tuple satisfying the spelled ι equations,
with `blockRecAV_facts`, `blockRecAV_iota`, `iotaEqsAV`, `chainFrame`): with set-valued leaves
the candidate IS the leaf, so there is no equation list to spell and no choice to make.

* `RecFam`: the family's data (the old `GraphFamData`, over value telescopes);
* `RecFam.leaf`: recursor `c`'s value;
* `leaf_mem` (typing), `leaf_fold` (β along a fit), `leaf_iota` (the ι law at a decoding);
* `encFamDec`, `famDecV`, `famPredV`, `famMot`, `famStV`, `famKit`: the first-order kit at a
  family of classes (encoding rule decodings `(c, j, fs)` in `V` via `VList`), with the step and
  the motive as values.

Everything here is over the bare `SetTheory` interface; no syntax.
-/

namespace ConLeche.SetModel

open SetTheory
open ConLeche.SetTheory (GraphRecKit tagged unionSet mem_unionSet tagged_mem_unionSet
  tagged_inj gGraph gGraph_mem_B IsTy_of_mem_univ)
open ConLeche.SetTheory.Tower (TeleS FitsS HasTele HasListFun)

universe u

variable {V : Type u} [SetTheory V]

/-! ## 1. The family and its leaves -/

/-- **A recursor family over the graph kit**: `K` recursors, recursor `c` over the value
telescope `T c` (its `nT c` binders — a parameter, so that a family per level assignment
has one telescope shape before the major, then the major) with body `B c`, its
first `rP c` binders the prefix; per prefix spine a kit over the tagged union of the classes'
index sets `Is` and carriers `Cr`; the definability witnesses for `T`, `B`, and `recAt`; and
the two facts the recursor types fix: a fitting spine is a prefix, an index spine whose tuple
is an index of the class, and a major of the class (`hsplit`); the kit's bound at that major is
the type's body (`hconcl`). -/
structure RecFam (V : Type u) [SetTheory V] (ℓ K : Nat) (nT : Nat → Nat) where
  /-- recursor `c`'s prefix length -/
  rP : Nat → Nat
  /-- recursor `c`'s value telescope (prefix, indices, major) -/
  T : (c : Nat) → TeleS V (nT c + 1)
  /-- recursor `c`'s body at a spine (the motive at the indices and the major) -/
  B : Nat → List V → V
  /-- the classes' index sets, at a prefix spine -/
  Is : List V → Nat → V
  /-- the classes' carriers, at a prefix spine -/
  Cr : List V → Nat → V
  /-- a class's index tuple of an index spine -/
  tupOf : Nat → List V → V
  /-- the kit, one per prefix spine -/
  kit : ∀ xs : List V, GraphRecKit ℓ (unionSet K (Is xs) (Cr xs))
  /-- each recursor's value telescope is first-order definable -/
  hT_def : ∀ c, HasTele (T c)
  /-- each recursor's body is first-order definable -/
  hB_def : ∀ c, HasListFun (nT c + 1) (B c)
  /-- first-order definable value agreeing with `kit.recAt` on every fitting spine -/
  rawRec : Nat → List V → V
  /-- `rawRec` is first-order definable along each recursor's telescope -/
  hraw_def : ∀ c, HasListFun (nT c + 1) (rawRec c)
  /-- on every fitting spine, `rawRec` agrees with `kit.recAt` -/
  hraw_eq : ∀ c, c < K → ∀ as, FitsS (T c) as →
    rawRec c as = (kit (as.dropLast.take (rP c))).recAt
      (tagged c (tupOf c (as.dropLast.drop (rP c))) (as.getLastD pt))
  /-- the prefix lies before the major -/
  hrP : ∀ c, c < K → rP c ≤ nT c
  /-- a fitting spine is a prefix, an index of the class and a major of the class -/
  hsplit : ∀ c, c < K → ∀ (ps : List V) (x : V), FitsS (T c) (ps ++ [x]) →
    tupOf c (ps.drop (rP c)) ∈ˢ Is (ps.take (rP c)) c ∧
    x ∈ˢ app (Cr (ps.take (rP c)) c) (tupOf c (ps.drop (rP c)))
  /-- the kit's bound at the tagged major is the body -/
  hconcl : ∀ c, c < K → ∀ (ps : List V) (x : V), FitsS (T c) (ps ++ [x]) →
    (kit (ps.take (rP c))).B (tagged c (tupOf c (ps.drop (rP c))) x) = B c (ps ++ [x])

namespace RecFam

variable {ℓ K : Nat} {nT : Nat → Nat} (D : RecFam V ℓ K nT)

/-- Recursor `c`'s kit at the spine before its major. -/
@[reducible] noncomputable def kitAt (c : Nat) (ps : List V) :
    Σ U : V, GraphRecKit ℓ U :=
  ⟨_, D.kit (ps.take (D.rP c))⟩

/-- Recursor `c`'s code of the major `x` after the spine `ps`. -/
@[reducible] noncomputable def codeAt (c : Nat) (ps : List V) (x : V) : V :=
  tagged c (D.tupOf c (ps.drop (D.rP c))) x

/-- **Recursor `c`'s value**: the abstraction of `rawRec c` over its telescope. -/
noncomputable def leaf (c : Nat) : V :=
  lamTele (D.T c) (D.rawRec c) (D.hT_def c) (D.hraw_def c)

variable {D}

/-- A fitting spine's tagged major is a major of its kit. -/
theorem mem_union {c : Nat} (hc : c < K) {ps : List V} {x : V}
    (hfit : FitsS (D.T c) (ps ++ [x])) :
    D.codeAt c ps x ∈ˢ unionSet K (D.Is (ps.take (D.rP c))) (D.Cr (ps.take (D.rP c))) := by
  obtain ⟨hi, hx⟩ := D.hsplit c hc ps x hfit
  exact tagged_mem_unionSet hc hi hx

/-- **Typing**: recursor `c` lies in its telescope's function space into its body. -/
theorem leaf_mem {c : Nat} (hc : c < K) :
    D.leaf c ∈ˢ piTele (D.T c) (D.B c) (D.hT_def c) (D.hB_def c) := by
  refine lamTele_mem (D.T c) (fun as has => ?_) fun as has => ?_
  · rw [D.hraw_eq c hc as has]
    have heq := has.eq_dropLast
    have has' : FitsS (D.T c) (as.dropLast ++ [as.getLastD pt]) := heq ▸ has
    have hmem := (D.kit _).rec_mem_B (D.mem_union hc has')
    rw [codeAt, D.hconcl c hc _ _ has'] at hmem
    rwa [← heq] at hmem
  · have heq := has.eq_dropLast
    rw [heq] at has ⊢
    have hB := (D.kit _).hB _ (D.mem_union hc has)
    rw [codeAt, D.hconcl c hc _ _ has] at hB
    exact IsTy_of_mem_univ hB

/-- The split spine `xs ++ is` cut at the prefix. -/
theorem take_drop_split {c : Nat} {xs is : List V} (hx : xs.length = D.rP c) :
    (xs ++ is).take (D.rP c) = xs ∧ (xs ++ is).drop (D.rP c) = is := by
  rw [← hx]; simp

/-- The kit's recursor reads its prefix spine only up to equality. -/
theorem kit_recAt_eq {a b : List V} (h : a = b) (v : V) :
    (D.kit a).recAt v = (D.kit b).recAt v := by subst h; rfl

/-- **β along a fit**: at a fitting spine `xs ++ is ++ [x]` (prefix `xs`) recursor `c` is the
kit's recursor at the tagged major. -/
theorem leaf_fold {c : Nat} (hc : c < K) {xs is : List V} {x : V} (hx : xs.length = D.rP c)
    (hfit : FitsS (D.T c) (xs ++ is ++ [x])) :
    appList (D.leaf c) (xs ++ is ++ [x]) = (D.kit xs).recAt (tagged c (D.tupOf c is) x) := by
  rw [leaf, appList_lamTele (D.T c) hfit, D.hraw_eq c hc _ hfit]
  obtain ⟨h1, h2⟩ := take_drop_split (D := D) (is := is) hx
  rw [List.dropLast_concat, List.getLastD_concat, h2]
  exact kit_recAt_eq h1 _

/-- **The ι law**: at a fitting spine whose tagged major decodes as `d`, recursor `c` is the
kit's step at `d`, every recursive value the recursor at a predecessor. -/
theorem leaf_iota {c : Nat} (hc : c < K) {xs is : List V} {x d : V}
    (hx : xs.length = D.rP c) (hfit : FitsS (D.T c) (xs ++ is ++ [x]))
    (hd : (D.kit xs).Dec (tagged c (D.tupOf c is) x) d)
    {hG : HasGraph ((D.kit xs).pred d) (fun j => (D.kit xs).recAt j)} :
    appList (D.leaf c) (xs ++ is ++ [x]) =
      (D.kit xs).st d (graph (fun j => (D.kit xs).recAt j) ((D.kit xs).pred d) hG) := by
  rw [leaf_fold hc hx hfit]
  have hu := D.mem_union hc hfit
  obtain ⟨h1, h2⟩ := take_drop_split (D := D) (is := is) hx
  rw [codeAt, h1, h2] at hu
  exact (D.kit xs).rec_eq hu hd

/-- At a fitting spine recursor `c` is a value of its kit's graph (the unique one). -/
theorem leaf_mem_G {c : Nat} (hc : c < K) {xs is : List V} {x : V}
    (hx : xs.length = D.rP c) (hfit : FitsS (D.T c) (xs ++ is ++ [x])) :
    appList (D.leaf c) (xs ++ is ++ [x]) ∈ˢ app (D.kit xs).G (tagged c (D.tupOf c is) x) := by
  rw [leaf_fold hc hx hfit]
  have hu := D.mem_union hc hfit
  obtain ⟨h1, h2⟩ := take_drop_split (D := D) (is := is) hx
  rw [codeAt, h1, h2] at hu
  exact (D.kit xs).rec_mem_G hu

end RecFam

/-! ## 2. The kit at a family of classes -/

section Kit

/-- First-order set encoding of a rule decoding `(c, j, fs)` as
`⟨vnat c, ⟨vnat j, vlistEnc fs⟩⟩`. -/
noncomputable def encFamDec (c j : Nat) (fs : List V) : V :=
  kpair (vnat c) (kpair (vnat j) (vlistEnc fs))

theorem encFamDec_inj {c j c' j' : Nat} {fs fs' : List V}
    (h : encFamDec c j fs = encFamDec c' j' fs') : c = c' ∧ j = j' ∧ fs = fs' := by
  unfold encFamDec at h
  obtain ⟨hc, h2⟩ := kpair_inj h
  obtain ⟨hj, hfs⟩ := kpair_inj h2
  exact ⟨vnat_inj hc, vnat_inj hj, vlistEnc_inj hfs⟩

@[fo_def] theorem DefFun.encFamDec_apply {k n : Nat} (c j : Nat)
    {L : (Fin k → V) → List V} (hL : DefList k n L) :
    DefFun k fun env => encFamDec c j (L env) := by
  unfold encFamDec; fo_def

/-- **The kit's motive** at a family of class motives `F c i x`: finite case split over
`c < K`, reading the index `sfst (ssnd u)` and value `ssnd (ssnd u)` from a tagged major
(`empty` off `K`). -/
noncomputable def famMot : Nat → (Nat → V → V → V) → V → V
  | 0, _, _ => empty
  | c + 1, F, u =>
    open Classical in
    if sfst u = vnat c then F c (sfst (ssnd u)) (ssnd (ssnd u))
    else famMot c F u

theorem famMot_tagged {K c : Nat} (hc : c < K) (F : Nat → V → V → V) (i x : V) :
    famMot K F (tagged c i x) = F c i x := by
  induction K with
  | zero => exact absurd hc (Nat.not_lt_zero c)
  | succ k ih =>
    unfold famMot
    rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hlt | rfl
    · have hne : sfst (tagged c i x) ≠ vnat k := by
        simp only [tagged, sfst_kpair]
        exact fun h => Nat.ne_of_lt hlt (vnat_inj h)
      rw [ite_eq_right hne]
      exact ih hlt
    · have heq : sfst (tagged c i x) = vnat c := by simp [tagged, sfst_kpair]
      rw [ite_eq_left heq]
      simp [tagged, ssnd_kpair, sfst_kpair]

@[fo_def] theorem DefFun.famMot_apply {p : Nat} :
    ∀ (K : Nat) {F : (Fin p → V) → Nat → V → V → V} {U : (Fin p → V) → V},
      (∀ c, c < K → DefFunCtx fun q : (Fin p → V) × V × V => F q.1 c q.2.1 q.2.2) →
      DefFun p U →
      DefFun p fun env => famMot K (F env) (U env)
  | 0, _, _, _, _ => DefFun.empty
  | k + 1, F, U, hF, hU => by
    unfold famMot
    have hcur : DefFun p fun env => F env k (sfst (ssnd (U env))) (ssnd (ssnd (U env))) :=
      (hF k (Nat.lt_succ_self k)).comp
        (T := fun env => (env, sfst (ssnd (U env)), ssnd (ssnd (U env))))
        (fun idx => by fo_def [hU])
    have hrec := DefFun.famMot_apply k (fun c hc => hF c (Nat.lt_succ_of_lt hc)) hU
    fo_def [hU, hcur, hrec]

/-- Finite constructor dispatcher over `j < m` for `d : V` matching `encFamDec c j fs`. -/
noncomputable def famDecSwitchJ (c : Nat) (nF : Nat → Nat) (body : Nat → List V → V) :
    Nat → V → V
  | 0, _ => empty
  | m + 1, d =>
    open Classical in
    if sfst d = vnat c ∧ sfst (ssnd d) = vnat m then
      body m (vlistDec (nF m) (ssnd (ssnd d)))
    else famDecSwitchJ c nF body m d

/-- Finite class+constructor dispatcher over `c < K`, `j < nCt c` for `d : V` matching
`encFamDec c j fs`. -/
noncomputable def famDecSwitch (nCt : Nat → Nat) (nF : Nat → Nat → Nat)
    (body : Nat → Nat → List V → V) : Nat → V → V
  | 0, _ => empty
  | c + 1, d =>
    open Classical in
    if sfst d = vnat c then
      famDecSwitchJ c (nF c) (body c) (nCt c) d
    else famDecSwitch nCt nF body c d

theorem famDecSwitchJ_enc (c : Nat) (nF : Nat → Nat) (body : Nat → List V → V)
    {j : Nat} {fs : List V} (hfs : fs.length = nF j) :
    ∀ m, j < m → famDecSwitchJ c nF body m (encFamDec c j fs) = body j fs
  | 0, hj => absurd hj (Nat.not_lt_zero j)
  | m + 1, hj => by
    unfold famDecSwitchJ
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · rw [ite_eq_right fun h =>
        Nat.ne_of_lt hlt (vnat_inj (by simpa [encFamDec, sfst_kpair, ssnd_kpair] using h.2))]
      exact famDecSwitchJ_enc c nF body hfs m hlt
    · rw [ite_eq_left (by simp [encFamDec, sfst_kpair, ssnd_kpair])]
      simp [encFamDec, ssnd_kpair, ← hfs, vlistDec_vlistEnc]

theorem famDecSwitch_enc (nCt : Nat → Nat) (nF : Nat → Nat → Nat)
    (body : Nat → Nat → List V → V) {c j : Nat} {fs : List V}
    (hj : j < nCt c) (hfs : fs.length = nF c j) :
    ∀ k, c < k → famDecSwitch nCt nF body k (encFamDec c j fs) = body c j fs
  | 0, hc => absurd hc (Nat.not_lt_zero c)
  | k + 1, hc => by
    unfold famDecSwitch
    rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hlt | rfl
    · rw [ite_eq_right fun h =>
        Nat.ne_of_lt hlt (vnat_inj (by simpa [encFamDec, sfst_kpair] using h))]
      exact famDecSwitch_enc nCt nF body hj hfs k hlt
    · rw [ite_eq_left (by simp [encFamDec, sfst_kpair])]
      exact famDecSwitchJ_enc c (nF c) (body c) hfs (nCt c) hj

theorem DefFun.famDecSwitchJ_apply {p : Nat} (c : Nat) (nF : Nat → Nat)
    (body : (Fin p → V) → Nat → List V → V) {D : (Fin p → V) → V}
    (hD : DefFun p D) : ∀ (m : Nat),
    (∀ j, j < m → DefFun p fun env => body env j (vlistDec (nF j) (ssnd (ssnd (D env))))) →
    DefFun p fun env => famDecSwitchJ c nF (body env) m (D env)
  | 0, _ => by unfold famDecSwitchJ; exact DefFun.empty
  | m + 1, hbody => by
    unfold famDecSwitchJ
    have hcond : DefRel p fun env => sfst (D env) = vnat c ∧ sfst (ssnd (D env)) = vnat m :=
      DefRel.and (DefRel.eq_apply (DefFun.sfst_apply hD) (DefFun.const (vnat c)))
        (DefRel.eq_apply (DefFun.sfst_apply (DefFun.ssnd_apply hD)) (DefFun.const (vnat m)))
    have hcur := hbody m (Nat.lt_succ_self m)
    have hrec := DefFun.famDecSwitchJ_apply c nF body hD m fun j hj =>
      hbody j (Nat.lt_succ_of_lt hj)
    exact (DefFun.ite hcond hcur hrec).congr fun env => by
      by_cases h : sfst (D env) = vnat c ∧ sfst (ssnd (D env)) = vnat m <;> simp [h]

theorem DefFun.famDecSwitch_apply {p : Nat} (nCt : Nat → Nat) (nF : Nat → Nat → Nat)
    (body : (Fin p → V) → Nat → Nat → List V → V) {D : (Fin p → V) → V}
    (hD : DefFun p D) : ∀ (k : Nat),
    (∀ c, c < k → ∀ j, j < nCt c →
      DefFun p fun env => body env c j (vlistDec (nF c j) (ssnd (ssnd (D env))))) →
    DefFun p fun env => famDecSwitch nCt nF (body env) k (D env)
  | 0, _ => by unfold famDecSwitch; exact DefFun.empty
  | k + 1, hbody => by
    unfold famDecSwitch
    have hcond : DefRel p fun env => sfst (D env) = vnat k :=
      DefRel.eq_apply (DefFun.sfst_apply hD) (DefFun.const (vnat k))
    have hcur := DefFun.famDecSwitchJ_apply k (nF k) (fun env => body env k) hD (nCt k)
      (hbody k (Nat.lt_succ_self k))
    have hrec := DefFun.famDecSwitch_apply nCt nF body hD k fun c hc =>
      hbody c (Nat.lt_succ_of_lt hc)
    exact (DefFun.ite hcond hcur hrec).congr fun env => by
      by_cases h : sfst (D env) = vnat k <;> simp [h]

variable {K : Nat}

/-- **A decoding** (`graphDecG`): `u` is class `e.1`'s tagged element built by constructor
`e.2.1` from the fields `e.2.2`, which `fit` that constructor at some index tuple of the
class. -/
def famDec (Is : Nat → V) (injX : Nat → Nat → List V → V) (nCt : Nat → Nat)
    (fit : Nat → V → Nat → List V → Prop) (u : V) (e : Nat × Nat × List V) : Prop :=
  e.1 < K ∧ e.2.1 < nCt e.1 ∧ ∃ i, i ∈ˢ Is e.1 ∧ fit e.1 i e.2.1 e.2.2 ∧
    u = tagged e.1 i (injX e.1 e.2.1 e.2.2)

/-- **Set-encoded decoding** (`famDecV`): `u` decodes as `d = encFamDec c j fs` where `c < K`,
`j < nCt c`, `fs.length = nF c j`, and `famDec` holds at `(c, j, fs)`. -/
def famDecV (Is : Nat → V) (injX : Nat → Nat → List V → V) (nCt : Nat → Nat)
    (nF : Nat → Nat → Nat) (fit : Nat → V → Nat → List V → Prop) (u d : V) : Prop :=
  ∃ c, c < K ∧ ∃ j, j < nCt c ∧ ∃ fs : List V, fs.length = nF c j ∧
    d = encFamDec c j fs ∧ famDec (K := K) Is injX nCt fit u (c, j, fs)

theorem famDecV_enc {Is : Nat → V} {injX : Nat → Nat → List V → V} {nCt : Nat → Nat}
    {nF : Nat → Nat → Nat} {fit : Nat → V → Nat → List V → Prop}
    {u : V} {c j : Nat} {fs : List V} (hfs : fs.length = nF c j) :
    famDecV (K := K) Is injX nCt nF fit u (encFamDec c j fs) ↔
      famDec (K := K) Is injX nCt fit u (c, j, fs) := by
  constructor
  · rintro ⟨c', hc', j', hj', fs', -, hd, hdec⟩
    obtain ⟨rfl, rfl, hlist⟩ := encFamDec_inj hd
    rwa [hlist]
  · intro hdec
    exact ⟨c, hdec.1, j, hdec.2.1, fs, hfs, rfl, hdec⟩

theorem famDecV_elim {Is : Nat → V} {injX : Nat → Nat → List V → V} {nCt : Nat → Nat}
    {nF : Nat → Nat → Nat} {fit : Nat → V → Nat → List V → Prop} {u d : V}
    (h : famDecV (K := K) Is injX nCt nF fit u d) :
    ∃ c j fs, c < K ∧ j < nCt c ∧ fs.length = nF c j ∧ d = encFamDec c j fs ∧
      famDec (K := K) Is injX nCt fit u (c, j, fs) := by
  obtain ⟨c, hc, j, hj, fs, hlen, hd, hdec⟩ := h
  exact ⟨c, j, fs, hc, hj, hlen, hd, hdec⟩

@[fo_def] theorem DefRel.famDecV_apply {p : Nat} (K : Nat)
    {Is : (Fin p → V) → Nat → V}
    {injX : Nat → Nat → List V → V}
    {nCt : Nat → Nat} {nF : Nat → Nat → Nat}
    {fit : (Fin p → V) → Nat → V → Nat → List V → Prop}
    {U D : (Fin p → V) → V}
    (hIs : ∀ c, c < K → DefFun p fun env => Is env c)
    (hinj : ∀ c, c < K → ∀ j, j < nCt c → DefFun (nF c j) fun fs => injX c j (List.ofFn fs))
    (hfit : ∀ c, c < K → ∀ j, j < nCt c →
      DefRelCtx fun q : (Fin p → V) × V × (Fin (nF c j) → V) =>
        fit q.1 c q.2.1 j (List.ofFn q.2.2))
    (hU : DefFun p U) (hD : DefFun p D) :
    DefRel p fun env => famDecV (K := K) (Is env) injX nCt nF (fit env) (U env) (D env) := by
  unfold famDecV famDec
  refine DefRel.finExists_lt (V := V) (n := K) fun c hc => ?_
  refine DefRel.finExists_lt (V := V) (n := nCt c) fun j hj => ?_
  refine DefRel.exists_list_len (V := V) (nF c j) ?_
  have hfs : DefList (nF c j + p) (nF c j) fun w => List.ofFn (ftake w) :=
    DefList.ofFn fun idx => DefFun.ftake_proj (V := V) (k := nF c j) (p := p) idx
  have hD' : DefFun (nF c j + p) fun w => D (fdrop w) := hD.fdrop_apply
  have hU' : DefFun (nF c j + p) fun w => U (fdrop w) := hU.fdrop_apply
  have hIs' : DefFun (nF c j + p) fun w => Is (fdrop w) c := (hIs c hc).fdrop_apply
  have hinj' : DefFun (nF c j + p) fun w => injX c j (List.ofFn (ftake w)) :=
    (hinj c hc j hj).comp fun idx => DefFun.ftake_proj idx
  have hfit' : DefRel (nF c j + p + 1) fun v =>
      fit (fdrop (ftail v)) c (v 0) j (List.ofFn (ftake (ftail v))) :=
    (hfit c hc j hj).comp
      (T := fun v => (fdrop (ftail v), v 0, ftake (ftail v)))
      (fun idx => by fo_def)
  have h1 : DefRel (nF c j + p) fun w => D (fdrop w) = encFamDec c j (List.ofFn (ftake w)) :=
    DefRel.eq_apply hD' (DefFun.encFamDec_apply c j hfs)
  have h3 : DefRel (nF c j + p + 1) fun v => v 0 ∈ˢ Is (fdrop (ftail v)) c :=
    DefRel.mem_apply (DefFun.proj 0) hIs'.weaken
  have h5 : DefRel (nF c j + p + 1) fun v =>
      U (fdrop (ftail v)) = tagged c (v 0) (injX c j (List.ofFn (ftake (ftail v)))) :=
    DefRel.eq_apply hU'.weaken (DefFun.tagged_apply c (DefFun.proj 0) hinj'.weaken)
  exact (h1.and (DefRel.and_const_left (P := c < K) fun _ =>
    DefRel.and_const_left (P := j < nCt c) fun _ =>
    DefRel.exists_curry (R := fun i w =>
      i ∈ˢ Is (fdrop w) c ∧ fit (fdrop w) c i j (List.ofFn (ftake w)) ∧
        U (fdrop w) = tagged c i (injX c j (List.ofFn (ftake w))))
      (h3.and (hfit'.and h5)))).congr fun _ => Iff.rfl

/-- **A decoding's predecessors** (`graphPredG`): the majors the rule's calls name. -/
noncomputable def famPred (Is Cr : Nat → V) (call : Nat → Nat → List V → V → Prop)
    (e : Nat × Nat × List V)
    (hSep : HasSep (unionSet K Is Cr) (call e.1 e.2.1 e.2.2) := by
      first | assumption | exact hasSep_empty _ | fo_def | exact hasSep_of_defPred (by fo_def)) :
    V :=
  sep (unionSet K Is Cr) (call e.1 e.2.1 e.2.2) hSep

theorem mem_famPred {Is Cr : Nat → V} {call : Nat → Nat → List V → V → Prop}
    {e : Nat × Nat × List V} {hSep : HasSep (unionSet K Is Cr) (call e.1 e.2.1 e.2.2)}
    {v : V} :
    v ∈ˢ famPred (K := K) Is Cr call e hSep ↔ v ∈ˢ unionSet K Is Cr ∧ call e.1 e.2.1 e.2.2 v :=
  mem_sep

/-- Predecessor set on set-encoded decodings `d : V`. -/
noncomputable def famPredV (Is Cr : Nat → V) (nCt : Nat → Nat) (nF : Nat → Nat → Nat)
    (call : Nat → Nat → List V → V → Prop)
    (hSep : ∀ c, c < K → ∀ j, j < nCt c → ∀ fs, fs.length = nF c j →
      HasSep (unionSet K Is Cr) (call c j fs)) : V → V :=
  famDecSwitch nCt nF (fun c j fs =>
    open Classical in
    if hc : c < K then
      if hj : j < nCt c then
        if hfs : fs.length = nF c j then
          sep (unionSet K Is Cr) (call c j fs) (hSep c hc j hj fs hfs)
        else empty
      else empty
    else empty) K

theorem famPredV_enc {Is Cr : Nat → V} {nCt : Nat → Nat} {nF : Nat → Nat → Nat}
    {call : Nat → Nat → List V → V → Prop}
    {hSep : ∀ c, c < K → ∀ j, j < nCt c → ∀ fs, fs.length = nF c j →
      HasSep (unionSet K Is Cr) (call c j fs)}
    {c j : Nat} (hc : c < K) (hj : j < nCt c) {fs : List V} (hfs : fs.length = nF c j) :
    famPredV (K := K) Is Cr nCt nF call hSep (encFamDec c j fs) =
      famPred (K := K) Is Cr call (c, j, fs) (hSep c hc j hj fs hfs) := by
  unfold famPredV
  rw [famDecSwitch_enc nCt nF _ hj hfs K hc, dite_eq_left hc, dite_eq_left hj, dite_eq_left hfs]
  rfl

theorem mem_famPredV_enc {Is Cr : Nat → V} {nCt : Nat → Nat} {nF : Nat → Nat → Nat}
    {call : Nat → Nat → List V → V → Prop}
    {hSep : ∀ c, c < K → ∀ j, j < nCt c → ∀ fs, fs.length = nF c j →
      HasSep (unionSet K Is Cr) (call c j fs)}
    {c j : Nat} (hc : c < K) (hj : j < nCt c) {fs : List V} (hfs : fs.length = nF c j)
    {v : V} :
    v ∈ˢ famPredV (K := K) Is Cr nCt nF call hSep (encFamDec c j fs) ↔
      v ∈ˢ unionSet K Is Cr ∧ call c j fs v := by
  rw [famPredV_enc hc hj hfs, mem_famPred]

theorem hasSep_famPredV (Is Cr : Nat → V) (nCt : Nat → Nat) (nF : Nat → Nat → Nat)
    (call : Nat → Nat → List V → V → Prop)
    (hcall_def : ∀ c, c < K → ∀ j, j < nCt c →
      DefRelCtx fun q : (Fin (nF c j) → V) × V => call c j (List.ofFn q.1) q.2) :
    ∀ c, c < K → ∀ j, j < nCt c → ∀ fs, fs.length = nF c j →
      HasSep (unionSet K Is Cr) (call c j fs) := by
  intro c hc j hj fs hfs
  refine hasSep_of_defPred ?_
  have hfn : List.ofFn (fun i : Fin (nF c j) => fs[i.val]'(hfs.symm ▸ i.isLt)) = fs :=
    List.ext_getElem (by simp [hfs]) fun i _ _ => by simp
  refine ((hcall_def c hc j hj).comp
    (T := fun v : Fin 1 → V => (fun i : Fin (nF c j) => fs[i.val]'(hfs.symm ▸ i.isLt), v 0))
    (fun idx => by fo_def)).congr fun v => ?_
  dsimp only; rw [hfn]

@[fo_def] theorem DefFun.famPredV_apply {p : Nat} (K : Nat)
    {Is Cr : (Fin p → V) → Nat → V}
    {nCt : Nat → Nat} {nF : Nat → Nat → Nat}
    {call : (Fin p → V) → Nat → Nat → List V → V → Prop}
    {hSep : ∀ env c, c < K → ∀ j, j < nCt c → ∀ fs, fs.length = nF c j →
      HasSep (unionSet K (Is env) (Cr env)) (call env c j fs)}
    {D : (Fin p → V) → V}
    (hIs : ∀ c, c < K → DefFun p fun env => Is env c)
    (hCr : ∀ c, c < K → DefFun p fun env => Cr env c)
    (hcall : ∀ c, c < K → ∀ j, j < nCt c →
      DefRelCtx fun q : (Fin p → V) × (Fin (nF c j) → V) × V =>
        call q.1 c j (List.ofFn q.2.1) q.2.2)
    (hD : DefFun p D) :
    DefFun p fun env =>
      famPredV (K := K) (Is env) (Cr env) nCt nF (call env) (hSep env) (D env) := by
  unfold famPredV
  refine DefFun.famDecSwitch_apply nCt nF _ hD K fun c hc j hj => ?_
  have hU : DefFun p fun env => unionSet K (Is env) (Cr env) :=
    DefFun.unionSet_apply' K hIs hCr
  have hrel : DefRel (p + 1) fun v =>
      call (ftail v) c j (vlistDec (nF c j) (ssnd (ssnd (D (ftail v))))) (v 0) := by
    have hcomp : DefRel (p + 1) fun v =>
        call (ftail v) c j
          (List.ofFn fun i : Fin (nF c j) =>
            (vlistDec (nF c j) (ssnd (ssnd (D (ftail v))))).getD i.val empty)
          (v 0) :=
      (hcall c hc j hj).comp
        (T := fun v => (ftail v,
          fun i : Fin (nF c j) => (vlistDec (nF c j) (ssnd (ssnd (D (ftail v))))).getD i.val empty,
          v 0))
        (fun idx => by fo_def [hD])
    exact hcomp.congr fun v => by
      rw [← vlistDec_eq_ofFn]
  have hsep : DefFun p fun env =>
      sep (unionSet K (Is env) (Cr env))
        (call env c j (vlistDec (nF c j) (ssnd (ssnd (D env)))))
        (hSep env c hc j hj _ (vlistDec_length _ _)) :=
    DefFun.sep_apply_curry hU hrel
  exact hsep.congr fun env => by
    have hlen : (vlistDec (nF c j) (ssnd (ssnd (D env)))).length = nF c j :=
      vlistDec_length _ _
    rw [dite_eq_left hc, dite_eq_left hj, dite_eq_left hlen]

/-- First-order step function on set-encoded decodings `d : V`. -/
noncomputable def famStV (nCt : Nat → Nat) (nF : Nat → Nat → Nat)
    (st : Nat × Nat × List V → V → V) (d g : V) : V :=
  famDecSwitch nCt nF (fun c j fs => st (c, j, fs) g) K d

theorem famStV_enc {nCt : Nat → Nat} {nF : Nat → Nat → Nat}
    {st : Nat × Nat × List V → V → V} {c j : Nat} (hc : c < K) (hj : j < nCt c)
    {fs : List V} (hfs : fs.length = nF c j) (g : V) :
    famStV (K := K) nCt nF st (encFamDec c j fs) g = st (c, j, fs) g :=
  famDecSwitch_enc nCt nF _ hj hfs K hc

@[fo_def] theorem DefFun.famStV_apply {p : Nat} (K : Nat)
    {nCt : Nat → Nat} {nF : Nat → Nat → Nat}
    {st : (Fin p → V) → Nat × Nat × List V → V → V}
    {D G : (Fin p → V) → V}
    (hst : ∀ c, c < K → ∀ j, j < nCt c →
      DefFunCtx fun q : (Fin p → V) × (Fin (nF c j) → V) × V =>
        st q.1 (c, j, List.ofFn q.2.1) q.2.2)
    (hD : DefFun p D) (hG : DefFun p G) :
    DefFun p fun env => famStV (K := K) nCt nF (st env) (D env) (G env) := by
  unfold famStV
  refine DefFun.famDecSwitch_apply nCt nF _ hD K fun c hc j hj => ?_
  have hcomp : DefFun p fun env =>
      st env (c, j, List.ofFn fun i : Fin (nF c j) =>
        (vlistDec (nF c j) (ssnd (ssnd (D env)))).getD i.val empty) (G env) :=
    (hst c hc j hj).comp
      (T := fun env => (env,
        fun i : Fin (nF c j) => (vlistDec (nF c j) (ssnd (ssnd (D env)))).getD i.val empty,
        G env))
      (fun idx => by fo_def [hD, hG])
  exact hcomp.congr fun env => by rw [← vlistDec_eq_ofFn]

/-- **The kit at a family of classes** (`graphKitR`), at one prefix spine: majors the tagged
union of the classes, encoded decodings `famDecV`, predecessors `famPredV`, bound `famMot`,
step `famStV` given on values with its typing (`hstep`), the sort-dependent uniqueness (`huniq`)
and the `HasSep`-guarded majors' induction (`hind`). -/
noncomputable def famKit (ℓ : Nat) (Is Cr : Nat → V) (injX : Nat → Nat → List V → V)
    (nCt : Nat → Nat) (nF : Nat → Nat → Nat) (fit : Nat → V → Nat → List V → Prop)
    (call : Nat → Nat → List V → V → Prop) (F : Nat → V → V → V)
    (st : Nat × Nat × List V → V → V)
    (hinj_def : ∀ c, c < K → ∀ j, j < nCt c → DefFun (nF c j) fun fs => injX c j (List.ofFn fs))
    (hfit_def : ∀ c, c < K → ∀ j, j < nCt c →
      DefRelCtx fun q : V × (Fin (nF c j) → V) => fit c q.1 j (List.ofFn q.2))
    (hcall_def : ∀ c, c < K → ∀ j, j < nCt c →
      DefRelCtx fun q : (Fin (nF c j) → V) × V => call c j (List.ofFn q.1) q.2)
    (hF_def : ∀ c, c < K → DefFunCtx fun q : V × V => F c q.1 q.2)
    (hst_def : ∀ c, c < K → ∀ j, j < nCt c →
      DefFunCtx fun q : (Fin (nF c j) → V) × V => st (c, j, List.ofFn q.1) q.2)
    (hflen : ∀ c, c < K → ∀ i, i ∈ˢ Is c → ∀ j, j < nCt c → ∀ fs, fit c i j fs → fs.length = nF c j)
    (hF : ∀ c, c < K → ∀ i, i ∈ˢ Is c → ∀ x, x ∈ˢ app (Cr c) i → F c i x ∈ˢ (univ ℓ : V))
    (hstep : ∀ c, c < K → ∀ j, j < nCt c → ∀ (i : V) (fs : List V),
      i ∈ˢ Is c → fit c i j fs → ∀ g : V,
      (∀ v, v ∈ˢ unionSet K Is Cr → call c j fs v → app g v ∈ˢ famMot K F v) →
      st (c, j, fs) g ∈ˢ F c i (injX c j fs))
    (huniq : ∀ u, u ∈ˢ unionSet K Is Cr → ∀ e e', famDec (K := K) Is injX nCt fit u e →
      famDec (K := K) Is injX nCt fit u e' →
      e = e' ∨ ∀ v v', v ∈ˢ famMot K F u → v' ∈ˢ famMot K F u → v = v')
    (hind : ∀ P : V → Prop, HasSep (unionSet K Is Cr) P →
      (∀ u, u ∈ˢ unionSet K Is Cr →
        (∃ e, famDec (K := K) Is injX nCt fit u e ∧
          ∀ v, v ∈ˢ unionSet K Is Cr → call e.1 e.2.1 e.2.2 v → P v) → P u) →
      ∀ u, u ∈ˢ unionSet K Is Cr → P u) :
    GraphRecKit ℓ (unionSet K Is Cr) where
  Dec := famDecV (K := K) Is injX nCt nF fit
  pred := famPredV (K := K) Is Cr nCt nF call (hasSep_famPredV (K := K) Is Cr nCt nF call hcall_def)
  B := famMot K F
  st := famStV (K := K) nCt nF st
  hDec_def := DefRel.famDecV_apply K (fun _ _ => DefFun.const _) hinj_def
    (fun c hc j hj => DefRel.fdrop_apply (k := 2) (hfit_def c hc j hj))
    (DefFun.proj 0) (DefFun.proj 1)
  hpred_def := DefFun.famPredV_apply K (fun _ _ => DefFun.const _)
    (fun _ _ => DefFun.const _)
    (fun c hc j hj => DefRel.fdrop_apply (k := 1) (hcall_def c hc j hj))
    (DefFun.proj 0)
  hB_def := DefFun.famMot_apply K
    (fun c hc => DefFun.fdrop_apply (k := 1) (hF_def c hc))
    (DefFun.proj 0)
  hst_def := DefFun.famStV_apply K
    (fun c hc j hj => DefFun.fdrop_apply (k := 2) (hst_def c hc j hj))
    (DefFun.proj 0) (DefFun.proj 1)
  hpred := fun _ _ d hd => by
    obtain ⟨c, j, fs, hc, hj, hfs, rfl, -⟩ := famDecV_elim hd
    rw [famPredV_enc hc hj hfs]
    exact sep_subset
  hB := fun u hu => by
    obtain ⟨c, hc, i, hi, x, hx, rfl⟩ := mem_unionSet.mp hu
    rw [famMot_tagged hc]; exact hF c hc i hi x hx
  hst := by
    intro u _ d hd g hg
    obtain ⟨c, j, fs, hc, hj, hfs, rfl, hdec⟩ := famDecV_elim hd
    obtain ⟨-, -, i, hi, hfit, rfl⟩ := hdec
    rw [famMot_tagged hc, famStV_enc hc hj hfs]
    refine hstep c hc j hj i fs hi hfit g fun v hvU hcall => ?_
    have hvpred : v ∈ˢ famPredV (K := K) Is Cr nCt nF call
        (hasSep_famPredV (K := K) Is Cr nCt nF call hcall_def) (encFamDec c j fs) := by
      rw [famPredV_enc hc hj hfs]
      exact mem_sep.mpr ⟨hvU, hcall⟩
    refine gGraph_mem_B (fun u hu => ?_) (fun u _ d hd => ?_) hvU (app_mem_of_mem_piSet hg hvpred)
    · obtain ⟨c', hc', i', hi', x', hx', rfl⟩ := mem_unionSet.mp hu
      rw [famMot_tagged hc']; exact hF c' hc' i' hi' x' hx'
    · obtain ⟨c', j', fs', hc', hj', hfs', rfl, -⟩ := famDecV_elim hd
      rw [famPredV_enc hc' hj' hfs']
      exact sep_subset
  huniq := fun u hu d d' hd hd' => by
    obtain ⟨c, j, fs, -, -, -, rfl, hdec⟩ := famDecV_elim hd
    obtain ⟨c', j', fs', -, -, -, rfl, hdec'⟩ := famDecV_elim hd'
    rcases huniq u hu (c, j, fs) (c', j', fs') hdec hdec' with heq | hsub
    · cases heq; exact Or.inl rfl
    · exact Or.inr hsub
  ind := fun P hSep hst_ind u hu => by
    refine hind P hSep (fun u hu ⟨⟨c, j, fs⟩, hdec, hP⟩ => ?_) u hu
    have hc : c < K := hdec.1
    have hj : j < nCt c := hdec.2.1
    obtain ⟨i, hi, hfit, -⟩ := hdec.2.2
    have hfs : fs.length = nF c j := hflen c hc i hi j hj fs hfit
    refine hst_ind u hu ⟨encFamDec c j fs, (famDecV_enc hfs).mpr hdec, fun v hv => ?_⟩
    rw [famPredV_enc hc hj hfs] at hv
    obtain ⟨hvU, hcall⟩ := mem_sep.mp hv
    exact hP v hvU hcall

private theorem defRelCtx_lift {k p : Nat} {β : Type u} [DefCtx V β]
    {R : (Fin p → V) → β → Prop}
    (hR : DefRelCtx fun q : (Fin p → V) × β => R q.1 q.2) :
    DefRelCtx fun q : (Fin (p + k) → V) × β => R (ftake q.1) q.2 :=
  hR.comp
    (T := fun v => (ftake (ftake (k := p + k) (p := DefCtx.arity β) v),
      DefCtx.decode (fdrop (k := p + k) (p := DefCtx.arity β) v)))
    fun idx => by
      change DefFun ((p + k) + DefCtx.arity β) fun v =>
        fappend (ftake (ftake (k := p + k) (p := DefCtx.arity β) v))
          (DefCtx.encode (DefCtx.decode (fdrop (k := p + k) (p := DefCtx.arity β) v) : β)) idx
      unfold fappend
      split
      · exact DefFun.ftake_proj _
      · exact DefFun.defCtx_encode_decode_apply (fun j => DefFun.fdrop_proj j) _

private theorem defFunCtx_lift {k p : Nat} {β : Type u} [DefCtx V β]
    {F : (Fin p → V) → β → V}
    (hF : DefFunCtx fun q : (Fin p → V) × β => F q.1 q.2) :
    DefFunCtx fun q : (Fin (p + k) → V) × β => F (ftake q.1) q.2 :=
  hF.comp
    (T := fun v => (ftake (ftake (k := p + k) (p := DefCtx.arity β) v),
      DefCtx.decode (fdrop (k := p + k) (p := DefCtx.arity β) v)))
    fun idx => by
      change DefFun ((p + k) + DefCtx.arity β) fun v =>
        fappend (ftake (ftake (k := p + k) (p := DefCtx.arity β) v))
          (DefCtx.encode (DefCtx.decode (fdrop (k := p + k) (p := DefCtx.arity β) v) : β)) idx
      unfold fappend
      split
      · exact DefFun.ftake_proj _
      · exact DefFun.defCtx_encode_decode_apply (fun j => DefFun.fdrop_proj j) _

/-- Proof-free first-order evaluation of the family's recursor (depends only on
`(ℓ, Is, Cr, injX, nCt, nF, fit, call, F, st)` and their FO definability witnesses, not on
`hflen`/`hF`/`hstep`/`huniq`/`hind`). -/
noncomputable def famRecAtRaw (ℓ : Nat) (Is Cr : Nat → V) (injX : Nat → Nat → List V → V)
    (nCt : Nat → Nat) (nF : Nat → Nat → Nat) (fit : Nat → V → Nat → List V → Prop)
    (call : Nat → Nat → List V → V → Prop) (F : Nat → V → V → V)
    (st : Nat × Nat × List V → V → V)
    (hinj_def : ∀ c, c < K → ∀ j, j < nCt c → DefFun (nF c j) fun fs => injX c j (List.ofFn fs))
    (hfit_def : ∀ c, c < K → ∀ j, j < nCt c →
      DefRelCtx fun q : V × (Fin (nF c j) → V) => fit c q.1 j (List.ofFn q.2))
    (hcall_def : ∀ c, c < K → ∀ j, j < nCt c →
      DefRelCtx fun q : (Fin (nF c j) → V) × V => call c j (List.ofFn q.1) q.2)
    (hF_def : ∀ c, c < K → DefFunCtx fun q : V × V => F c q.1 q.2)
    (hst_def : ∀ c, c < K → ∀ j, j < nCt c →
      DefFunCtx fun q : (Fin (nF c j) → V) × V => st (c, j, List.ofFn q.1) q.2)
    (u : V) : V :=
  SetTheory.recSel
    (gGraph ℓ (unionSet K Is Cr)
      (famDecV (K := K) Is injX nCt nF fit)
      (famPredV (K := K) Is Cr nCt nF call (hasSep_famPredV (K := K) Is Cr nCt nF call hcall_def))
      (famMot K F)
      (famStV (K := K) nCt nF st)
      (DefRel.famDecV_apply K (fun _ _ => DefFun.const _) hinj_def
        (fun c hc j hj => DefRel.fdrop_apply (k := 2) (hfit_def c hc j hj))
        (DefFun.proj 0) (DefFun.proj 1))
      (DefFun.famPredV_apply K (fun _ _ => DefFun.const _) (fun _ _ => DefFun.const _)
        (fun c hc j hj => DefRel.fdrop_apply (k := 1) (hcall_def c hc j hj))
        (DefFun.proj 0))
      (DefFun.famMot_apply K
        (fun c hc => DefFun.fdrop_apply (k := 1) (hF_def c hc))
        (DefFun.proj 0))
      (DefFun.famStV_apply K
        (fun c hc j hj => DefFun.fdrop_apply (k := 2) (hst_def c hc j hj))
        (DefFun.proj 0) (DefFun.proj 1)))
    u

theorem famRecAtRaw_eq_famKit (ℓ : Nat) (Is Cr : Nat → V) (injX : Nat → Nat → List V → V)
    (nCt : Nat → Nat) (nF : Nat → Nat → Nat) (fit : Nat → V → Nat → List V → Prop)
    (call : Nat → Nat → List V → V → Prop) (F : Nat → V → V → V)
    (st : Nat × Nat × List V → V → V)
    (hinj_def : ∀ c, c < K → ∀ j, j < nCt c → DefFun (nF c j) fun fs => injX c j (List.ofFn fs))
    (hfit_def : ∀ c, c < K → ∀ j, j < nCt c →
      DefRelCtx fun q : V × (Fin (nF c j) → V) => fit c q.1 j (List.ofFn q.2))
    (hcall_def : ∀ c, c < K → ∀ j, j < nCt c →
      DefRelCtx fun q : (Fin (nF c j) → V) × V => call c j (List.ofFn q.1) q.2)
    (hF_def : ∀ c, c < K → DefFunCtx fun q : V × V => F c q.1 q.2)
    (hst_def : ∀ c, c < K → ∀ j, j < nCt c →
      DefFunCtx fun q : (Fin (nF c j) → V) × V => st (c, j, List.ofFn q.1) q.2)
    (hflen : ∀ c, c < K → ∀ i, i ∈ˢ Is c → ∀ j, j < nCt c → ∀ fs, fit c i j fs → fs.length = nF c j)
    (hF : ∀ c, c < K → ∀ i, i ∈ˢ Is c → ∀ x, x ∈ˢ app (Cr c) i → F c i x ∈ˢ (univ ℓ : V))
    (hstep : ∀ c, c < K → ∀ j, j < nCt c → ∀ (i : V) (fs : List V),
      i ∈ˢ Is c → fit c i j fs → ∀ g : V,
      (∀ v, v ∈ˢ unionSet K Is Cr → call c j fs v → app g v ∈ˢ famMot K F v) →
      st (c, j, fs) g ∈ˢ F c i (injX c j fs))
    (huniq : ∀ u, u ∈ˢ unionSet K Is Cr → ∀ e e', famDec (K := K) Is injX nCt fit u e →
      famDec (K := K) Is injX nCt fit u e' →
      e = e' ∨ ∀ v v', v ∈ˢ famMot K F u → v' ∈ˢ famMot K F u → v = v')
    (hind : ∀ P : V → Prop, HasSep (unionSet K Is Cr) P →
      (∀ u, u ∈ˢ unionSet K Is Cr →
        (∃ e, famDec (K := K) Is injX nCt fit u e ∧
          ∀ v, v ∈ˢ unionSet K Is Cr → call e.1 e.2.1 e.2.2 v → P v) → P u) →
      ∀ u, u ∈ˢ unionSet K Is Cr → P u)
    (u : V) :
    famRecAtRaw (K := K) ℓ Is Cr injX nCt nF fit call F st
        hinj_def hfit_def hcall_def hF_def hst_def u =
      (famKit (K := K) ℓ Is Cr injX nCt nF fit call F st
        hinj_def hfit_def hcall_def hF_def hst_def hflen hF hstep huniq hind).recAt u :=
  rfl

private theorem famDecSwitchJ_congr (c : Nat) (nF : Nat → Nat)
    (body body' : Nat → List V → V) :
    ∀ m d, (∀ j, j < m → ∀ fs, fs.length = nF j → body j fs = body' j fs) →
      famDecSwitchJ c nF body m d = famDecSwitchJ c nF body' m d
  | 0, _, _ => rfl
  | m + 1, d, h => by
    unfold famDecSwitchJ
    split
    · exact h m (Nat.lt_succ_self m) _ (vlistDec_length _ _)
    · exact famDecSwitchJ_congr c nF body body' m d fun j hj => h j (Nat.lt_succ_of_lt hj)

private theorem famDecSwitch_congr (nCt : Nat → Nat) (nF : Nat → Nat → Nat)
    (body body' : Nat → Nat → List V → V) :
    ∀ k d, (∀ c, c < k → ∀ j, j < nCt c → ∀ fs, fs.length = nF c j →
        body c j fs = body' c j fs) →
      famDecSwitch nCt nF body k d = famDecSwitch nCt nF body' k d
  | 0, _, _ => rfl
  | k + 1, d, h => by
    unfold famDecSwitch
    split
    · exact famDecSwitchJ_congr k (nF k) (body k) (body' k) (nCt k) d
        (h k (Nat.lt_succ_self k))
    · exact famDecSwitch_congr nCt nF body body' k d fun c hc => h c (Nat.lt_succ_of_lt hc)

private theorem famMot_congr :
    ∀ (k : Nat) (F F' : Nat → V → V → V) (u : V),
      (∀ c, c < k → ∀ i x, F c i x = F' c i x) →
      famMot k F u = famMot k F' u
  | 0, _, _, _, _ => rfl
  | k + 1, F, F', u, h => by
    unfold famMot
    split
    · exact h k (Nat.lt_succ_self k) _ _
    · exact famMot_congr k F F' u fun c hc => h c (Nat.lt_succ_of_lt hc)

/-- Extensional congruence for `famRecAtRaw` over components `< K`. -/
theorem famRecAtRaw_congr {ℓ : Nat} {Is Is' Cr Cr' : Nat → V}
    {injX : Nat → Nat → List V → V} {nCt : Nat → Nat} {nF : Nat → Nat → Nat}
    {fit fit' : Nat → V → Nat → List V → Prop}
    {call call' : Nat → Nat → List V → V → Prop}
    {F F' : Nat → V → V → V}
    {st st' : Nat × Nat × List V → V → V}
    {hinj_def : ∀ c, c < K → ∀ j, j < nCt c → DefFun (nF c j) fun fs => injX c j (List.ofFn fs)}
    {hfit_def : ∀ c, c < K → ∀ j, j < nCt c →
      DefRelCtx fun q : V × (Fin (nF c j) → V) => fit c q.1 j (List.ofFn q.2)}
    {hfit_def' : ∀ c, c < K → ∀ j, j < nCt c →
      DefRelCtx fun q : V × (Fin (nF c j) → V) => fit' c q.1 j (List.ofFn q.2)}
    {hcall_def : ∀ c, c < K → ∀ j, j < nCt c →
      DefRelCtx fun q : (Fin (nF c j) → V) × V => call c j (List.ofFn q.1) q.2}
    {hcall_def' : ∀ c, c < K → ∀ j, j < nCt c →
      DefRelCtx fun q : (Fin (nF c j) → V) × V => call' c j (List.ofFn q.1) q.2}
    {hF_def : ∀ c, c < K → DefFunCtx fun q : V × V => F c q.1 q.2}
    {hF_def' : ∀ c, c < K → DefFunCtx fun q : V × V => F' c q.1 q.2}
    {hst_def : ∀ c, c < K → ∀ j, j < nCt c →
      DefFunCtx fun q : (Fin (nF c j) → V) × V => st (c, j, List.ofFn q.1) q.2}
    {hst_def' : ∀ c, c < K → ∀ j, j < nCt c →
      DefFunCtx fun q : (Fin (nF c j) → V) × V => st' (c, j, List.ofFn q.1) q.2}
    (hIs : ∀ c, c < K → Is c = Is' c)
    (hCr : ∀ c, c < K → Cr c = Cr' c)
    (hfit : ∀ c, c < K → ∀ i, i ∈ˢ Is c → ∀ j, j < nCt c → ∀ fs, fs.length = nF c j →
      (fit c i j fs ↔ fit' c i j fs))
    (hcall : ∀ c, c < K → ∀ j, j < nCt c → ∀ fs, fs.length = nF c j → ∀ v,
      v ∈ˢ unionSet K Is Cr → (call c j fs v ↔ call' c j fs v))
    (hF : ∀ c, c < K → ∀ i x, F c i x = F' c i x)
    (hst : ∀ c, c < K → ∀ j, j < nCt c → ∀ fs, fs.length = nF c j → ∀ g,
      st (c, j, fs) g = st' (c, j, fs) g)
    (u : V) :
    famRecAtRaw (K := K) ℓ Is Cr injX nCt nF fit call F st
        hinj_def hfit_def hcall_def hF_def hst_def u =
      famRecAtRaw (K := K) ℓ Is' Cr' injX nCt nF fit' call' F' st'
        hinj_def hfit_def' hcall_def' hF_def' hst_def' u := by
  have hU : unionSet K Is Cr = unionSet K Is' Cr' := unionSet_congr hIs hCr
  have hDec : famDecV (K := K) Is injX nCt nF fit = famDecV (K := K) Is' injX nCt nF fit' := by
    funext w d
    apply propext
    refine exists_congr fun c => and_congr_right fun hc => exists_congr fun j =>
      and_congr_right fun hj => exists_congr fun fs => and_congr_right fun hfs =>
      and_congr_right fun _ => ?_
    unfold famDec
    dsimp only
    refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun i => ?_
    rw [hIs c hc]
    exact and_congr_right fun hi => and_congr_left fun _ =>
      hfit c hc i (hIs c hc ▸ hi) j hj fs hfs
  have hpred : famPredV (K := K) Is Cr nCt nF call
        (hasSep_famPredV (K := K) Is Cr nCt nF call hcall_def) =
      famPredV (K := K) Is' Cr' nCt nF call'
        (hasSep_famPredV (K := K) Is' Cr' nCt nF call' hcall_def') := by
    funext d
    refine famDecSwitch_congr nCt nF _ _ K d fun c hc j hj fs hfs => ?_
    simp only [dite_eq_left hc, dite_eq_left hj, dite_eq_left hfs]
    exact sep_ext hU fun v hv => hcall c hc j hj fs hfs v hv
  have hB : famMot K F = famMot K F' := funext fun w => famMot_congr K F F' w hF
  have hstEq : famStV (K := K) nCt nF st = famStV (K := K) nCt nF st' := by
    funext d g
    exact famDecSwitch_congr nCt nF _ _ K d fun c hc j hj fs hfs => hst c hc j hj fs hfs g
  unfold famRecAtRaw
  have step : ∀ {U₁ U₂ : V} {D₁ D₂ : V → V → Prop} {p₁ p₂ B₁ B₂ : V → V} {s₁ s₂ : V → V → V}
      (hU' : U₁ = U₂) (hD' : D₁ = D₂) (hp' : p₁ = p₂) (hB' : B₁ = B₂) (hs' : s₁ = s₂)
      {d₁ d₂ f₁ f₂ b₁ b₂ st₁ st₂},
      SetTheory.recSel (gGraph ℓ U₁ D₁ p₁ B₁ s₁ d₁ f₁ b₁ st₁) u =
        SetTheory.recSel (gGraph ℓ U₂ D₂ p₂ B₂ s₂ d₂ f₂ b₂ st₂) u := by
    rintro _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl _ _ _ _ _ _ _ _; rfl
  exact step hU hDec hpred hB hstEq

/-- Parameterized `recSel` / `famRecAtRaw` definability with zero semantic side-conditions
(`hflen`/`hF`/`hstep`/`huniq`/`hind` are not needed for FO definability). -/
theorem DefFun.famRecAtRaw_apply {p K ℓ : Nat}
    {Is Cr : (Fin p → V) → Nat → V}
    {injX : Nat → Nat → List V → V}
    {nCt : Nat → Nat} {nF : Nat → Nat → Nat}
    {fit : (Fin p → V) → Nat → V → Nat → List V → Prop}
    {call : (Fin p → V) → Nat → Nat → List V → V → Prop}
    {F : (Fin p → V) → Nat → V → V → V}
    {st : (Fin p → V) → Nat × Nat × List V → V → V}
    {hinj_def : ∀ c, c < K → ∀ j, j < nCt c → DefFun (nF c j) fun fs => injX c j (List.ofFn fs)}
    {hfit_def : ∀ env, ∀ c, c < K → ∀ j, j < nCt c →
      DefRelCtx fun q : V × (Fin (nF c j) → V) => fit env c q.1 j (List.ofFn q.2)}
    {hcall_def : ∀ env, ∀ c, c < K → ∀ j, j < nCt c →
      DefRelCtx fun q : (Fin (nF c j) → V) × V => call env c j (List.ofFn q.1) q.2}
    {hF_def : ∀ env, ∀ c, c < K → DefFunCtx fun q : V × V => F env c q.1 q.2}
    {hst_def : ∀ env, ∀ c, c < K → ∀ j, j < nCt c →
      DefFunCtx fun q : (Fin (nF c j) → V) × V => st env (c, j, List.ofFn q.1) q.2}
    (hIs : ∀ c, c < K → DefFun p fun env => Is env c)
    (hCr : ∀ c, c < K → DefFun p fun env => Cr env c)
    (hfitP : ∀ c, c < K → ∀ j, j < nCt c →
      DefRelCtx fun q : (Fin p → V) × V × (Fin (nF c j) → V) =>
        fit q.1 c q.2.1 j (List.ofFn q.2.2))
    (hcallP : ∀ c, c < K → ∀ j, j < nCt c →
      DefRelCtx fun q : (Fin p → V) × (Fin (nF c j) → V) × V =>
        call q.1 c j (List.ofFn q.2.1) q.2.2)
    (hFP : ∀ c, c < K → DefFunCtx fun q : (Fin p → V) × V × V => F q.1 c q.2.1 q.2.2)
    (hstP : ∀ c, c < K → ∀ j, j < nCt c →
      DefFunCtx fun q : (Fin p → V) × (Fin (nF c j) → V) × V =>
        st q.1 (c, j, List.ofFn q.2.1) q.2.2)
    {M : (Fin p → V) → V} (hM : DefFun p M) :
    DefFun p fun env =>
      famRecAtRaw (K := K) ℓ (Is env) (Cr env) injX nCt nF (fit env) (call env) (F env) (st env)
        hinj_def (hfit_def env) (hcall_def env) (hF_def env) (hst_def env) (M env) := by
  unfold famRecAtRaw
  refine SetTheory.DefFun.recSel_apply (SetTheory.DefFun.gGraph_apply ℓ
    (DefFun.unionSet_apply' K hIs hCr) ?_ ?_ ?_ ?_) hM
  · unfold DefRelCtx
    dsimp only [DefCtx.arity, DefCtx.decode]
    exact DefRel.famDecV_apply K
      (fun c hc => (hIs c hc).comp (fun idx => DefFun.ftake_proj idx))
      hinj_def
      (fun c hc j hj => defRelCtx_lift (k := 2)
        (R := fun env (q : V × (Fin (nF c j) → V)) => fit env c q.1 j (List.ofFn q.2))
        (hfitP c hc j hj))
      (DefFun.fdrop_proj 0)
      (DefFun.fdrop_proj 1)
  · unfold DefFunCtx
    dsimp only [DefCtx.arity, DefCtx.decode]
    exact DefFun.famPredV_apply K
      (fun c hc => (hIs c hc).comp (fun idx => DefFun.ftake_proj idx))
      (fun c hc => (hCr c hc).comp (fun idx => DefFun.ftake_proj idx))
      (fun c hc j hj => defRelCtx_lift (k := 1)
        (R := fun env (q : (Fin (nF c j) → V) × V) => call env c j (List.ofFn q.1) q.2)
        (hcallP c hc j hj))
      (DefFun.fdrop_proj 0)
  · unfold DefFunCtx
    dsimp only [DefCtx.arity, DefCtx.decode]
    exact DefFun.famMot_apply K
      (fun c hc => defFunCtx_lift (k := 1)
        (F := fun env (q : V × V) => F env c q.1 q.2)
        (hFP c hc))
      (DefFun.fdrop_proj 0)
  · unfold DefFunCtx
    dsimp only [DefCtx.arity, DefCtx.decode]
    exact DefFun.famStV_apply K
      (fun c hc j hj => defFunCtx_lift (k := 2)
        (F := fun env (q : (Fin (nF c j) → V) × V) => st env (c, j, List.ofFn q.1) q.2)
        (hstP c hc j hj))
      (DefFun.fdrop_proj 0)
      (DefFun.fdrop_proj 1)

/-- Parameterized `recAt` definability for a family of `famKit` kits varying over an outer
parameter tuple `env : Fin p → V` (so downstream `GenFam.hrec_def` closes with `fo_def`). -/
theorem DefFun.famKit_recAt_apply {p K ℓ : Nat}
    {Is Cr : (Fin p → V) → Nat → V}
    {injX : Nat → Nat → List V → V}
    {nCt : Nat → Nat} {nF : Nat → Nat → Nat}
    {fit : (Fin p → V) → Nat → V → Nat → List V → Prop}
    {call : (Fin p → V) → Nat → Nat → List V → V → Prop}
    {F : (Fin p → V) → Nat → V → V → V}
    {st : (Fin p → V) → Nat × Nat × List V → V → V}
    {hinj_def : ∀ c, c < K → ∀ j, j < nCt c → DefFun (nF c j) fun fs => injX c j (List.ofFn fs)}
    {hfit_def : ∀ env, ∀ c, c < K → ∀ j, j < nCt c →
      DefRelCtx fun q : V × (Fin (nF c j) → V) => fit env c q.1 j (List.ofFn q.2)}
    {hcall_def : ∀ env, ∀ c, c < K → ∀ j, j < nCt c →
      DefRelCtx fun q : (Fin (nF c j) → V) × V => call env c j (List.ofFn q.1) q.2}
    {hF_def : ∀ env, ∀ c, c < K → DefFunCtx fun q : V × V => F env c q.1 q.2}
    {hst_def : ∀ env, ∀ c, c < K → ∀ j, j < nCt c →
      DefFunCtx fun q : (Fin (nF c j) → V) × V => st env (c, j, List.ofFn q.1) q.2}
    {hflen : ∀ env, ∀ c, c < K → ∀ i, i ∈ˢ Is env c → ∀ j, j < nCt c → ∀ fs,
      fit env c i j fs → fs.length = nF c j}
    {hF : ∀ env, ∀ c, c < K → ∀ i, i ∈ˢ Is env c → ∀ x, x ∈ˢ app (Cr env c) i →
      F env c i x ∈ˢ (univ ℓ : V)}
    {hstep : ∀ env, ∀ c, c < K → ∀ j, j < nCt c → ∀ (i : V) (fs : List V),
      i ∈ˢ Is env c → fit env c i j fs → ∀ g : V,
      (∀ v, v ∈ˢ unionSet K (Is env) (Cr env) → call env c j fs v →
        app g v ∈ˢ famMot K (F env) v) →
      st env (c, j, fs) g ∈ˢ F env c i (injX c j fs)}
    {huniq : ∀ env, ∀ u, u ∈ˢ unionSet K (Is env) (Cr env) → ∀ e e',
      famDec (K := K) (Is env) injX nCt (fit env) u e →
      famDec (K := K) (Is env) injX nCt (fit env) u e' →
      e = e' ∨ ∀ v v', v ∈ˢ famMot K (F env) u → v' ∈ˢ famMot K (F env) u → v = v'}
    {hind : ∀ env, ∀ P : V → Prop, HasSep (unionSet K (Is env) (Cr env)) P →
      (∀ u, u ∈ˢ unionSet K (Is env) (Cr env) →
        (∃ e, famDec (K := K) (Is env) injX nCt (fit env) u e ∧
          ∀ v, v ∈ˢ unionSet K (Is env) (Cr env) → call env e.1 e.2.1 e.2.2 v → P v) → P u) →
      ∀ u, u ∈ˢ unionSet K (Is env) (Cr env) → P u}
    (hIs : ∀ c, c < K → DefFun p fun env => Is env c)
    (hCr : ∀ c, c < K → DefFun p fun env => Cr env c)
    (hfitP : ∀ c, c < K → ∀ j, j < nCt c →
      DefRelCtx fun q : (Fin p → V) × V × (Fin (nF c j) → V) =>
        fit q.1 c q.2.1 j (List.ofFn q.2.2))
    (hcallP : ∀ c, c < K → ∀ j, j < nCt c →
      DefRelCtx fun q : (Fin p → V) × (Fin (nF c j) → V) × V =>
        call q.1 c j (List.ofFn q.2.1) q.2.2)
    (hFP : ∀ c, c < K → DefFunCtx fun q : (Fin p → V) × V × V => F q.1 c q.2.1 q.2.2)
    (hstP : ∀ c, c < K → ∀ j, j < nCt c →
      DefFunCtx fun q : (Fin p → V) × (Fin (nF c j) → V) × V =>
        st q.1 (c, j, List.ofFn q.2.1) q.2.2)
    {M : (Fin p → V) → V} (hM : DefFun p M) :
    DefFun p fun env =>
      (famKit (K := K) ℓ (Is env) (Cr env) injX nCt nF (fit env) (call env) (F env) (st env)
        hinj_def (hfit_def env) (hcall_def env) (hF_def env) (hst_def env)
        (hflen env) (hF env) (hstep env) (huniq env) (hind env)).recAt (M env) := by
  refine DefFun.recAt_apply
    (fun env => famKit (K := K) ℓ (Is env) (Cr env) injX nCt nF (fit env) (call env) (F env) (st env)
      hinj_def (hfit_def env) (hcall_def env) (hF_def env) (hst_def env)
      (hflen env) (hF env) (hstep env) (huniq env) (hind env))
    (DefFun.unionSet_apply' K hIs hCr) ?_ ?_ ?_ ?_ hM
  · unfold DefRelCtx
    dsimp only [DefCtx.arity, DefCtx.decode]
    exact DefRel.famDecV_apply K
      (fun c hc => (hIs c hc).comp (fun idx => DefFun.ftake_proj idx))
      hinj_def
      (fun c hc j hj => defRelCtx_lift (k := 2)
        (R := fun env (q : V × (Fin (nF c j) → V)) => fit env c q.1 j (List.ofFn q.2))
        (hfitP c hc j hj))
      (DefFun.fdrop_proj 0)
      (DefFun.fdrop_proj 1)
  · unfold DefFunCtx
    dsimp only [DefCtx.arity, DefCtx.decode]
    exact DefFun.famPredV_apply K
      (fun c hc => (hIs c hc).comp (fun idx => DefFun.ftake_proj idx))
      (fun c hc => (hCr c hc).comp (fun idx => DefFun.ftake_proj idx))
      (fun c hc j hj => defRelCtx_lift (k := 1)
        (R := fun env (q : (Fin (nF c j) → V) × V) => call env c j (List.ofFn q.1) q.2)
        (hcallP c hc j hj))
      (DefFun.fdrop_proj 0)
  · unfold DefFunCtx
    dsimp only [DefCtx.arity, DefCtx.decode]
    exact DefFun.famMot_apply K
      (fun c hc => defFunCtx_lift (k := 1)
        (F := fun env (q : V × V) => F env c q.1 q.2)
        (hFP c hc))
      (DefFun.fdrop_proj 0)
  · unfold DefFunCtx
    dsimp only [DefCtx.arity, DefCtx.decode]
    exact DefFun.famStV_apply K
      (fun c hc j hj => defFunCtx_lift (k := 2)
        (F := fun env (q : (Fin (nF c j) → V) × V) => st env (c, j, List.ofFn q.1) q.2)
        (hstP c hc j hj))
      (DefFun.fdrop_proj 0)
      (DefFun.fdrop_proj 1)

end Kit

end ConLeche.SetModel
