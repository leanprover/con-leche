module

public import ConLeche.SetModel.DefTactic

@[expose] public section

/-!
# Shared first-order list and tuple encodings in `V` (`VList`)

Unifies the Kuratowski pair-chain and list encodings previously duplicated
across `SetModel/Access.lean` (`packTup`/`unpackTup`/`stripR`/`kp1`/`kp2`),
`Semantics/Inductives/HoleAcc.lean` (`encSpineY`/`evalSpineY`/`lastVal`/`isSpineY`),
and `Model/Inductives/ClassRecKit.lean` (`listEnc`/`listDec`):

* **`vpairChain` / `vpairDrop` / `vpairNth` / `vpairFoldApp` / `isVpairChain`**:
  right-nested Kuratowski pair chain `⟨a₀, ⟨…, ⟨aₙ₋₁, base⟩⟩⟩` with projections
  read through the existing `sfst`/`ssnd` (`sfst_kpair`/`ssnd_kpair`).
* **`vpack` / `vunpack` / `vpackSpace`**: fixed-width tuple packing of
  `X : Nat → V` into a right-nested Cartesian product of `famSpace w (Is m)`.
* **`vlistEnc` / `vlistDec`**: length-unambiguous tagged list encoding
  (`[] ↦ ∅`, `a :: as ↦ ⟨pt, ⟨a, vlistEnc as⟩⟩`).

Every operator is tagged `@[fo_def]` for `fo_def`.
-/

namespace ConLeche.SetTheory

universe u

variable {V : Type u} [SetTheory V]

/-! ## Right-nested Kuratowski pair chains -/

/-- Right-nested Kuratowski pair chain terminated by `base`. -/
noncomputable def vpairChain : List V → V → V
  | [], base => base
  | a :: as, base => kpair a (vpairChain as base)

/-- Drop `n` leading Kuratowski pair components (`ssnd^n`). -/
noncomputable def vpairDrop : Nat → V → V
  | 0, s => s
  | n + 1, s => vpairDrop n (ssnd s)

/-- Read the `n`-th component of a right-nested Kuratowski pair chain. -/
noncomputable def vpairNth (n : Nat) (s : V) : V :=
  sfst (vpairDrop n s)

/-- Fold `app` along the first `n` elements of a `vpairChain`. -/
noncomputable def vpairFoldApp (f s : V) : Nat → V
  | 0 => f
  | n + 1 => vpairFoldApp (app f (sfst s)) (ssnd s) n

/-- First-order shape predicate for a length-`n` `vpairChain` ending in `base`. -/
def isVpairChain (base : V → Prop) (s : V) : Nat → Prop
  | 0 => base s
  | n + 1 => ∃ v s', s = kpair v s' ∧ isVpairChain base s' n

theorem vpairChain_inj : ∀ {xs ys : List V} {b₁ b₂ : V},
    xs.length = ys.length → vpairChain xs b₁ = vpairChain ys b₂ → xs = ys ∧ b₁ = b₂
  | [], [], _, _, _, h => ⟨rfl, h⟩
  | _ :: _, [], _, _, hlen, _ => by simp at hlen
  | [], _ :: _, _, _, hlen, _ => by simp at hlen
  | x :: xs, y :: ys, b₁, b₂, hlen, h => by
    obtain ⟨hxy, hrest⟩ := kpair_inj h
    obtain ⟨hxs, hb⟩ := vpairChain_inj (by simpa using hlen) hrest
    exact ⟨by subst hxy; subst hxs; rfl, hb⟩

theorem vpairDrop_vpairChain : ∀ (xs : List V) (base : V),
    vpairDrop xs.length (vpairChain xs base) = base
  | [], _ => rfl
  | x :: xs, base => by
    show vpairDrop xs.length (ssnd (kpair x (vpairChain xs base))) = base
    rw [ssnd_kpair]
    exact vpairDrop_vpairChain xs base

theorem vpairFoldApp_vpairChain : ∀ (f : V) (vs : List V) (base : V),
    vpairFoldApp f (vpairChain vs base) vs.length = vs.foldl app f
  | _, [], _ => rfl
  | f, v :: vs, base => by
    show vpairFoldApp (app f (sfst (kpair v (vpairChain vs base))))
      (ssnd (kpair v (vpairChain vs base))) vs.length = vs.foldl app (app f v)
    rw [sfst_kpair, ssnd_kpair]
    exact vpairFoldApp_vpairChain (app f v) vs base

theorem isVpairChain_vpairChain {base : V → Prop} :
    ∀ (vs : List V) {b : V}, base b → isVpairChain base (vpairChain vs b) vs.length
  | [], _, hb => hb
  | v :: vs, b, hb => ⟨v, vpairChain vs b, rfl, isVpairChain_vpairChain vs hb⟩

theorem isVpairChain_elim {base : V → Prop} :
    ∀ {n : Nat} {s : V}, isVpairChain base s n →
      ∃ vs b, vs.length = n ∧ base b ∧ s = vpairChain vs b
  | 0, s, hb => ⟨[], s, rfl, hb, rfl⟩
  | n + 1, _, ⟨v, s', rfl, hs'⟩ => by
    obtain ⟨vs, b, hlen, hb, rfl⟩ := isVpairChain_elim hs'
    exact ⟨v :: vs, b, by simpa using hlen, hb, rfl⟩

@[fo_def] theorem DefFun.vpairChain_list {k : Nat} :
    ∀ {n : Nat} {L : (Fin k → V) → List V} {B : (Fin k → V) → V},
      DefList k n L → DefFun k B → DefFun k fun env => vpairChain (L env) (B env)
  | 0, L, _, hL, hB => hB.congr fun env => by
      rw [List.eq_nil_of_length_eq_zero (hL.1 env)]; rfl
  | n + 1, L, _, hL, hB =>
    (DefFun.kpair_apply (hL.2 0 (Nat.zero_lt_succ n))
      (DefFun.vpairChain_list (DefList.drop 1 hL) hB)).congr fun env => by
      cases h : L env with
      | nil => have := hL.1 env; simp [h] at this
      | cons a as => simp [vpairChain]

@[fo_def] theorem DefFun.vpairDrop_apply {k : Nat} :
    ∀ (n : Nat) {S : (Fin k → V) → V}, DefFun k S →
      DefFun k fun env => vpairDrop n (S env)
  | 0, _, hS => hS
  | n + 1, _, hS => DefFun.vpairDrop_apply n (by fo_def [hS])

@[fo_def] theorem DefFun.vpairNth_apply {k : Nat} (n : Nat) {S : (Fin k → V) → V}
    (hS : DefFun k S) : DefFun k fun env => vpairNth n (S env) := by
  unfold vpairNth; fo_def

@[fo_def] theorem DefFun.vpairFoldApp_apply {k : Nat} :
    ∀ (n : Nat) {F S : (Fin k → V) → V}, DefFun k F → DefFun k S →
      DefFun k fun env => vpairFoldApp (F env) (S env) n
  | 0, _, _, hF, _ => hF
  | n + 1, _, _, hF, hS =>
    DefFun.vpairFoldApp_apply n (by fo_def [hF, hS]) (by fo_def [hS])

@[fo_def] theorem DefRel.isVpairChain_apply {k : Nat} {base : V → Prop}
    (hbase : DefRel 1 fun v => base (v 0)) :
    ∀ (n : Nat) {S : (Fin k → V) → V}, DefFun k S →
      DefRel k fun env => isVpairChain base (S env) n
  | 0, _, hS => by unfold isVpairChain; fo_def [hbase, hS]
  | n + 1, _, hS => by
    unfold isVpairChain
    have ih := DefRel.isVpairChain_apply hbase n (S := fun v : Fin (k + 2) → V => v 0) (DefFun.proj 0)
    fo_def [hS, ih]

/-! ## Fixed-width packed tuple spaces (`vpackSpace` / `vpack` / `vunpack`) -/

/-- Right-nested Cartesian product `famSpace w (Is o) × … × famSpace w (Is (o + m - 1)) × {pt}`. -/
noncomputable def vpackSpace (w : Nat) (Is : Nat → V) : Nat → Nat → V
  | _, 0 => unitSet
  | o, m + 1 => prod (famSpace w (Is o)) (vpackSpace w Is (o + 1) m)

/-- Pack `X o, …, X (o + m - 1)` as a right-nested Kuratowski pair chain ending in `pt`. -/
noncomputable def vpackFrom (X : Nat → V) : Nat → Nat → V
  | _, 0 => pt
  | o, m + 1 => kpair (X o) (vpackFrom X (o + 1) m)

/-- Pack the first `k` components of `X : Nat → V`. -/
noncomputable def vpack (X : Nat → V) (k : Nat) : V :=
  vpackFrom X 0 k

/-- Unpack component `m < k` from a packed right-nested tuple (`empty` out of range). -/
noncomputable def vunpack (k : Nat) (t : V) (m : Nat) : V :=
  if m < k then vpairNth m t else empty

theorem vpackFrom_mem {w : Nat} {Is X : Nat → V} :
    ∀ (o m : Nat), (∀ j, j < m → X (o + j) ∈ˢ famSpace w (Is (o + j))) →
      vpackFrom X o m ∈ˢ vpackSpace w Is o m
  | _, 0, _ => pt_mem_unitSet
  | o, m + 1, hX =>
    mem_prod.mpr ⟨X o, by simpa using hX 0 (Nat.zero_lt_succ m),
      vpackFrom X (o + 1) m,
      vpackFrom_mem (o + 1) m fun j hj => by
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hX (j + 1) (Nat.succ_lt_succ hj),
      rfl⟩

theorem vpack_mem {w k : Nat} {Is X : Nat → V} (hX : InTupleSpace w k Is X) :
    vpack X k ∈ˢ vpackSpace w Is 0 k :=
  vpackFrom_mem 0 k fun j hj => by simpa using hX j hj

theorem vpairDrop_mem_vpackSpace {w : Nat} {Is : Nat → V} :
    ∀ (r o m : Nat) {t : V}, r ≤ m → t ∈ˢ vpackSpace w Is o m →
      vpairDrop r t ∈ˢ vpackSpace w Is (o + r) (m - r)
  | 0, o, m, t, _, ht => by simpa [vpairDrop] using ht
  | r + 1, o, m, t, hr, ht => by
    cases m with
    | zero => omega
    | succ m' =>
      obtain ⟨a, _, b, hb, rfl⟩ := mem_prod.mp ht
      have hsub : vpairDrop (r + 1) (kpair a b) = vpairDrop r b := by
        show vpairDrop r (ssnd (kpair a b)) = vpairDrop r b
        rw [ssnd_kpair]
      rw [hsub]
      have h := vpairDrop_mem_vpackSpace r (o + 1) m' (Nat.le_of_succ_le_succ hr) hb
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.succ_sub_succ_eq_sub] using h

theorem vunpack_mem {w k : Nat} {Is : Nat → V} {t : V}
    (ht : t ∈ˢ vpackSpace w Is 0 k) : InTupleSpace w k Is (vunpack k t) := by
  intro m hm
  unfold vunpack vpairNth
  rw [ite_eq_left hm]
  have hd := vpairDrop_mem_vpackSpace m 0 k (Nat.le_of_lt hm) ht
  have hk : k - m = (k - m - 1) + 1 := by omega
  rw [hk, Nat.zero_add] at hd
  obtain ⟨a, ha, _, _, heq⟩ := mem_prod.mp hd
  rw [heq, sfst_kpair]
  exact ha

theorem vpairNth_vpackFrom (X : Nat → V) :
    ∀ (o m j : Nat), j < m → vpairNth j (vpackFrom X o m) = X (o + j)
  | o, _ + 1, 0, _ => by
    show sfst (kpair (X o) _) = X (o + 0)
    rw [sfst_kpair, Nat.add_zero]
  | o, m + 1, j + 1, hj => by
    show sfst (vpairDrop j (ssnd (kpair (X o) (vpackFrom X (o + 1) m)))) = X (o + (j + 1))
    rw [ssnd_kpair, show o + (j + 1) = (o + 1) + j by omega]
    exact vpairNth_vpackFrom X (o + 1) m j (Nat.lt_of_succ_lt_succ hj)
  | _, 0, _, hj => absurd hj (Nat.not_lt_zero _)

theorem vunpack_vpack {k : Nat} (X : Nat → V) {m : Nat} (hm : m < k) :
    vunpack k (vpack X k) m = X m := by
  unfold vunpack vpack
  rw [ite_eq_left hm]
  simpa using vpairNth_vpackFrom X 0 k m hm

@[fo_def] theorem DefFun.vunpack_apply {p : Nat} (k : Nat) {T : (Fin p → V) → V} (hT : DefFun p T)
    (m : Nat) : DefFun p fun env => vunpack k (T env) m := by
  unfold vunpack; fo_def

@[fo_def] theorem DefFun.vpackFrom_apply {p : Nat} :
    ∀ (o m : Nat) {X : (Fin p → V) → Nat → V},
      (∀ j, j < m → DefFun p fun env => X env (o + j)) →
      DefFun p fun env => vpackFrom (X env) o m
  | _, 0, _, _ => by unfold vpackFrom; fo_def
  | o, m + 1, X, hX => by
    unfold vpackFrom
    have h0 : DefFun p fun env => X env o := by simpa using hX 0 (Nat.zero_lt_succ m)
    have hr := DefFun.vpackFrom_apply (o + 1) m (X := X) fun j hj => by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hX (j + 1) (Nat.succ_lt_succ hj)
    fo_def [h0, hr]

@[fo_def] theorem DefFun.vpack_apply {p : Nat} (k : Nat) {X : (Fin p → V) → Nat → V}
    (hX : ∀ m, m < k → DefFun p fun env => X env m) :
    DefFun p fun env => vpack (X env) k := by
  unfold vpack
  exact DefFun.vpackFrom_apply 0 k fun j hj => by simpa using hX j hj

/-! ## Length-unambiguous list encoding (`vlistEnc` / `vlistDec`) -/

/-- Length-unambiguous list encoding over `V`: `[] ↦ empty`,
`a :: as ↦ kpair pt (kpair a (vlistEnc as))`. -/
noncomputable def vlistEnc : List V → V
  | [] => empty
  | a :: as => kpair pt (kpair a (vlistEnc as))

/-- Fixed-length inverse to `vlistEnc` via `sfst`/`ssnd`. -/
noncomputable def vlistDec : Nat → V → List V
  | 0, _ => []
  | n + 1, v => sfst (ssnd v) :: vlistDec n (ssnd (ssnd v))

theorem vlistEnc_ne_empty {a : V} {as : List V} : vlistEnc (a :: as) ≠ empty := by
  intro h
  have h1 : (sing pt : V) ∈ˢ kpair pt (kpair a (vlistEnc as)) := by
    unfold kpair; exact mem_upair_left _ _
  rw [vlistEnc] at h
  rw [h] at h1
  exact not_mem_empty _ h1

theorem vlistEnc_inj : ∀ {xs ys : List V}, vlistEnc xs = vlistEnc ys → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h.symm vlistEnc_ne_empty
  | _ :: _, [], h => absurd h vlistEnc_ne_empty
  | x :: xs, y :: ys, h => by
    simp only [vlistEnc] at h
    obtain ⟨_, h2⟩ := kpair_inj h
    obtain ⟨rfl, h3⟩ := kpair_inj h2
    exact congrArg (x :: ·) (vlistEnc_inj h3)

theorem vlistDec_vlistEnc : ∀ fs : List V, vlistDec fs.length (vlistEnc fs) = fs
  | [] => rfl
  | a :: fs => by
    simp only [List.length_cons, vlistDec, vlistEnc, ssnd_kpair, sfst_kpair]
    exact congrArg (a :: ·) (vlistDec_vlistEnc fs)

theorem vlistDec_length : ∀ (n : Nat) (v : V), (vlistDec n v).length = n
  | 0, _ => rfl
  | n + 1, v => congrArg Nat.succ (vlistDec_length n (ssnd (ssnd v)))

theorem vlistDec_eq_ofFn (n : Nat) (v : V) :
    vlistDec n v = List.ofFn fun i : Fin n => (vlistDec n v).getD i.val empty := by
  apply List.ext_getElem
  · simp [vlistDec_length]
  · intro i h1 h2
    simp only [List.getElem_ofFn, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h1, Option.getD_some]

@[fo_def] theorem DefFun.vlistDec_getD_apply {p : Nat} : ∀ (n i : Nat) (_hi : i < n)
    {W : (Fin p → V) → V} (_hW : DefFun p W),
    DefFun p fun v => (vlistDec n (W v)).getD i SetTheory.empty
  | 0, i, hi, _, _ => absurd hi (Nat.not_lt_zero i)
  | _ + 1, 0, _, W, hW =>
    (by fo_def [hW] : DefFun p fun v => sfst (ssnd (W v))).congr fun _ => rfl
  | n + 1, i + 1, hi, W, hW =>
    (DefFun.vlistDec_getD_apply n i (Nat.lt_of_succ_lt_succ hi)
      (by fo_def [hW] : DefFun p fun v => ssnd (ssnd (W v)))).congr fun _ => rfl

@[fo_def] theorem DefFun.vlistEnc_list {k : Nat} :
    ∀ {n : Nat} {L : (Fin k → V) → List V}, DefList k n L →
      DefFun k fun env => vlistEnc (L env)
  | 0, L, hL => (DefFun.empty (V := V)).congr fun env => by
      rw [List.eq_nil_of_length_eq_zero (hL.1 env)]; rfl
  | n + 1, L, hL =>
    (DefFun.kpair_apply DefFun.pt
      (DefFun.kpair_apply (hL.2 0 (Nat.zero_lt_succ n))
        (DefFun.vlistEnc_list (DefList.drop 1 hL)))).congr fun env => by
      cases h : L env with
      | nil => have := hL.1 env; simp [h] at this
      | cons a as => simp [vlistEnc]

@[fo_def] theorem DefList.vlistDec {p : Nat} (n : Nat) {W : (Fin p → V) → V}
    (hW : DefFun p W) : DefList p n fun env => vlistDec n (W env) :=
  ⟨fun env => vlistDec_length n (W env),
   fun i hi => DefFun.vlistDec_getD_apply n i hi hW⟩

end ConLeche.SetTheory
