module

public import ConLeche.Unique.Core
public import ConLeche.Model.Inductives.ClassGen

public section

/-!
# An eliminator presented on values (task #643)

The step between the generated recursor type read in a model and `Alg.ElimAt`, with no syntax.
A **presentation** (`Pres`) of an algebra `A` over a signature `G` is what the generated
recursor type shows of it, at a fixed parameter tuple: each class's index telescope `IT c`,
each constructor's field telescope `FT c j`, its value `cv c j` (the constructor applied to the
parameters), its result index `resv c j fs` and its `ih` data `ihd c j fs` (the `GenIh` records
of `genIhd`: callee class, position telescope, callee index and the recursive field applied),
all at the full field tuple `fs`.  The motive and minor types are built from them
(`Pres.motTy`, `Pres.minTy`), as `genMinor_syn` and `evalTele_classGenRecTy` read them.

The presentation is **faithful** (`Pres.Faithful`) when its field tuples are exactly the
encodings `enc c j s rv` of the signature's shapes and recursive field values (unique up to
`Agree`), the constructor is `cv` applied to the encoding, and the `ih` data reads the
signature's recursive fields.  This is where the ordinary-field independence (the typing lemma)
enters: the shapes do not mention the recursive field values.

A **presented eliminator** (`Pres.Elim`): for motive values and minor values in their types,
recursor values exist that are typed and compute by the generated ι equations, on values
(`appList_classGenRule`'s right-hand side).  `Pres.elimAt` turns it into `Alg.ElimAt`: the
Lean-level motive and minors are made members by `lamTele`, and read back by
`appList_lamTele`.
-/

namespace ConLeche.Unique

open ConLeche.SetTheory ConLeche.SetModel
open ConLeche.SetTheory.Tower (TeleS FitsS FitsS_append)
open ConLeche.Model (GenIh)

universe u

variable {V : Type u} [SetTheory V]

/-- The non-dependent telescope of a list of domains. -/
@[expose] def ndTele : (l : List V) → TeleS V l.length
  | [] => .nil
  | A :: l => .cons A fun _ => ndTele l

theorem fitsS_ndTele : ∀ {l as : List V},
    FitsS (ndTele l) as ↔ as.length = l.length ∧
      ∀ (k : Nat) (a A : V), as[k]? = some a → l[k]? = some A → a ∈ˢ A
  | [], [] => by simp [ndTele]
  | [], _ :: _ => by simp [ndTele, FitsS]
  | _ :: _, [] => by simp [ndTele, FitsS]
  | A :: l, a :: as => by
    simp only [ndTele, FitsS, fitsS_ndTele (l := l), List.length_cons, Nat.add_right_cancel_iff]
    constructor
    · rintro ⟨ha, hl, h⟩
      refine ⟨hl, fun k b B hb hB => ?_⟩
      cases k with
      | zero => simp at hb hB; subst hb hB; exact ha
      | succ k => exact h k b B (by simpa using hb) (by simpa using hB)
    · rintro ⟨hl, h⟩
      exact ⟨h 0 a A rfl rfl, hl, fun k b B hb hB => h (k + 1) b B (by simpa using hb)
        (by simpa using hB)⟩

/-- **A presentation** of an algebra at a parameter tuple (see the module docstring). -/
structure Pres (G : Sig V) (A : Alg G) where
  /-- class `c`'s index count -/
  nI : Nat → Nat
  /-- class `c`'s index telescope -/
  IT : (c : Nat) → TeleS V (nI c)
  /-- constructor `(c, j)`'s field count -/
  nF : Nat → Nat → Nat
  /-- constructor `(c, j)`'s field telescope -/
  FT : (c j : Nat) → TeleS V (nF c j)
  /-- constructor `(c, j)` applied to the parameters -/
  cv : Nat → Nat → V
  /-- constructor `(c, j)`'s result index at a field tuple -/
  resv : Nat → Nat → List V → List V
  /-- constructor `(c, j)`'s `ih` data at a field tuple -/
  ihd : Nat → Nat → List V → List (GenIh V)

namespace Pres

variable {G : Sig V} {A : Alg G} (Q : Pres G A)

/-- The motive's telescope: the indices and the major. -/
@[expose] def motTele (c : Nat) : TeleS V (1 + Q.nI c) :=
  (Q.IT c).append fun is => .cons (A.X c is) fun _ => .nil

/-- The motive type at level `ℓ`. -/
@[expose] noncomputable def motTy (ℓ : Nat) (c : Nat) : V := piTele (Q.motTele c) fun _ => univ ℓ

/-- The `ih` types of constructor `(c, j)` at the fields `fs`, for the motive values `Fv`. -/
@[expose] noncomputable def ihTys (Fv : Nat → V) (c j : Nat) (fs : List V) : List V :=
  (Q.ihd c j fs).map fun q => piTele q.tele fun bs => appList (Fv q.t) (q.is bs ++ [q.x bs])

/-- The minor type of constructor `(c, j)` for the motive values `Fv`. -/
@[expose] noncomputable def minTy (Fv : Nat → V) (c j : Nat) : V :=
  piTele (Q.FT c j) fun fs => piTele (ndTele (Q.ihTys Fv c j fs)) fun _ =>
    appList (Fv c) (Q.resv c j fs ++ [appList (Q.cv c j) fs])

/-- The `ih` λs of the generated rule, for recursor values `rv`. -/
@[expose] noncomputable def ihLams (rv : Nat → V) (c j : Nat) (fs : List V) : List V :=
  (Q.ihd c j fs).map fun q => lamTele q.tele fun bs => appList (rv q.t) (q.is bs ++ [q.x bs])

/-- **A presented eliminator at level `ℓ`**: for motive and minor values in their types,
recursor values, typed and computing by the generated ι equations. -/
@[expose] def Elim (ℓ : Nat) : Prop :=
  ∀ (Fv : Nat → V) (mv : Nat → Nat → V),
    (∀ c, c < G.K → Fv c ∈ˢ Q.motTy ℓ c) →
    (∀ c j, c < G.K → j < G.nC c → mv c j ∈ˢ Q.minTy Fv c j) →
    ∃ rv : Nat → V,
      (∀ c, c < G.K → ∀ is x, FitsS (Q.IT c) is → x ∈ˢ A.X c is →
        appList (rv c) (is ++ [x]) ∈ˢ appList (Fv c) (is ++ [x])) ∧
      (∀ c j fs, c < G.K → j < G.nC c → FitsS (Q.FT c j) fs →
        appList (rv c) (Q.resv c j fs ++ [appList (Q.cv c j) fs]) =
          appList (mv c j) (fs ++ Q.ihLams rv c j fs))

/-- **A faithful presentation**: the field tuples are the encodings of the signature's shapes
and recursive field values, and the constructors, result indices and `ih` data read them. -/
structure Faithful where
  /-- the field tuple of a shape and recursive field values -/
  enc : Nat → Nat → List V → (Nat → List V → V) → List V
  I_iff : ∀ c i, c < G.K → (G.I c i ↔ FitsS (Q.IT c) i)
  enc_fits : ∀ c j s rv, c < G.K → j < G.nC c → G.S c j s → G.RecOk A.X c j s rv →
    FitsS (Q.FT c j) (enc c j s rv)
  dec : ∀ c j fs, c < G.K → j < G.nC c → FitsS (Q.FT c j) fs →
    ∃ s rv, G.S c j s ∧ G.RecOk A.X c j s rv ∧ fs = enc c j s rv
  enc_inj : ∀ c j s rv s' rv', c < G.K → j < G.nC c → G.S c j s → G.RecOk A.X c j s rv →
    G.S c j s' → G.RecOk A.X c j s' rv' → enc c j s rv = enc c j s' rv' →
    s = s' ∧ G.Agree c j s rv rv'
  ctor_eq : ∀ c j s rv, c < G.K → j < G.nC c → G.S c j s → G.RecOk A.X c j s rv →
    A.ctor c j s rv = appList (Q.cv c j) (enc c j s rv)
  res_eq : ∀ c j s rv, c < G.K → j < G.nC c → G.S c j s → G.RecOk A.X c j s rv →
    Q.resv c j (enc c j s rv) = G.res c j s
  ihd_len : ∀ c j s rv, c < G.K → j < G.nC c → G.S c j s → G.RecOk A.X c j s rv →
    (Q.ihd c j (enc c j s rv)).length = G.nR c j
  ihd_at : ∀ c j s rv, c < G.K → j < G.nC c → G.S c j s → G.RecOk A.X c j s rv →
    ∀ r (h : r < (Q.ihd c j (enc c j s rv)).length),
      (Q.ihd c j (enc c j s rv))[r].t = G.tg c j r ∧
      (∀ a, FitsS (Q.ihd c j (enc c j s rv))[r].tele a ↔ G.P c j s r a) ∧
      (∀ a, G.P c j s r a → (Q.ihd c j (enc c j s rv))[r].is a = G.ix c j s r a ∧
        (Q.ihd c j (enc c j s rv))[r].x a = rv r a)

/-! ## The motive's telescope -/

variable {Q}

theorem fitsS_motTele {c : Nat} {is : List V} {x : V} (h : is.length = Q.nI c) :
    FitsS (Q.motTele c) (is ++ [x]) ↔ FitsS (Q.IT c) is ∧ x ∈ˢ A.X c is := by
  unfold motTele
  rw [FitsS_append _ _ h]
  exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, trivial⟩⟩

theorem motTele_split {c : Nat} {l : List V} (h : FitsS (Q.motTele c) l) :
    ∃ is x, l = is ++ [x] ∧ is.length = Q.nI c ∧ FitsS (Q.IT c) is ∧ x ∈ˢ A.X c is := by
  obtain ⟨h1, h2, he⟩ := FitsS.split h
  generalize l.drop (Q.nI c) = d at h2 he
  match d, h2 with
  | [x], ⟨hx, _⟩ => exact ⟨_, x, he, h1.length_eq, h1, hx⟩

/-- The motive value of a Lean-level motive. -/
noncomputable def motV (Q : Pres G A) (F : Nat → List V → V → V) (c : Nat) : V :=
  lamTele (Q.motTele c) fun l => F c (l.take (Q.nI c)) (l.getD (Q.nI c) empty)

theorem appList_motV {F : Nat → List V → V → V} {c : Nat} {is : List V} {x : V}
    (his : FitsS (Q.IT c) is) (hx : x ∈ˢ A.X c is) :
    appList (Q.motV F c) (is ++ [x]) = F c is x := by
  have hl := his.length_eq
  unfold motV
  rw [appList_lamTele _ ((fitsS_motTele hl).mpr ⟨his, hx⟩)]
  simp [← hl]

theorem motV_mem {ℓ : Nat} {F : Nat → List V → V → V} {c : Nat}
    (hF : ∀ is x, FitsS (Q.IT c) is → x ∈ˢ A.X c is → F c is x ∈ˢ (univ ℓ : V)) :
    Q.motV F c ∈ˢ Q.motTy ℓ c :=
  lamTele_mem _ (fun l hl => by
      obtain ⟨is, x, rfl, hlen, his, hx⟩ := motTele_split hl
      simpa [← hlen] using hF is x his hx)
    fun _ _ => IsTy_univ ℓ

/-! ## From the presented eliminator to `Alg.ElimAt` -/

/-- The `ih` λs are the `ih` types' members, for recursor values typed at the motive values. -/
theorem ihLams_fits {Fv rv : Nat → V} {c j : Nat} {fs : List V}
    (hrv : ∀ q ∈ Q.ihd c j fs, ∀ bs, FitsS q.tele bs →
      appList (rv q.t) (q.is bs ++ [q.x bs]) ∈ˢ appList (Fv q.t) (q.is bs ++ [q.x bs]))
    (hty : ∀ q ∈ Q.ihd c j fs, ∀ bs, FitsS q.tele bs →
      IsTy (appList (Fv q.t) (q.is bs ++ [q.x bs]))) :
    FitsS (ndTele (Q.ihTys Fv c j fs)) (Q.ihLams rv c j fs) := by
  rw [fitsS_ndTele]
  refine ⟨by simp [ihLams, ihTys], fun k a B ha hB => ?_⟩
  simp only [ihLams, ihTys, List.getElem?_map] at ha hB
  cases hq : (Q.ihd c j fs)[k]? with
  | none => rw [hq] at ha; exact nomatch ha
  | some q =>
    rw [hq] at ha hB
    obtain rfl := Option.some.inj ha
    obtain rfl := Option.some.inj hB
    have hm := List.mem_of_getElem? hq
    exact lamTele_mem _ (hrv q hm) (hty q hm)

end Pres

namespace Pres

variable {G : Sig V} {A : Alg G} {Q : Pres G A}

/-- **The presented eliminator is an eliminator** of the algebra. -/
theorem elimAt (hW : G.WF) (hA : A.Ok) (hQ : Q.Faithful) {ℓ : Nat} (hE : Q.Elim ℓ) :
    A.ElimAt ℓ := by
  classical
  unfold Alg.ElimAt
  intro F mn hFu hmn
  -- the motive values
  have hFv : ∀ c, c < G.K → ∀ is x, FitsS (Q.IT c) is → x ∈ˢ A.X c is →
      appList (Q.motV F c) (is ++ [x]) = F c is x := fun _ _ _ _ his hx => appList_motV his hx
  have hFm : ∀ c, c < G.K → Q.motV F c ∈ˢ Q.motTy ℓ c := fun c hc =>
    motV_mem fun is x his hx => hFu c hc is ((hQ.I_iff c is hc).mpr his) x hx
  -- the minor values: the fields decoded by choice
  let body : Nat → Nat → List V → List V → V := fun c j fs ihs =>
    if h : ∃ p : List V × (Nat → List V → V),
        G.S c j p.1 ∧ G.RecOk A.X c j p.1 p.2 ∧ fs = hQ.enc c j p.1 p.2 then
      mn c j h.choose.1 h.choose.2 (fun r a => appList (ihs.getD r empty) a)
    else empty
  let mv : Nat → Nat → V := fun c j =>
    lamTele (Q.FT c j) fun fs => lamTele (ndTele (Q.ihTys (Q.motV F) c j fs)) (body c j fs)
  -- the `ih` entries at an encoding
  have hih : ∀ c j s rv, c < G.K → j < G.nC c → G.S c j s → G.RecOk A.X c j s rv →
      ∀ r, r < G.nR c j → ∃ q, (Q.ihd c j (hQ.enc c j s rv))[r]? = some q ∧
        q.t = G.tg c j r ∧ (∀ a, FitsS q.tele a ↔ G.P c j s r a) ∧
        (∀ a, G.P c j s r a → q.is a = G.ix c j s r a ∧ q.x a = rv r a) := by
    intro c j s rv hc hj hs hrv r hr
    have hl := hQ.ihd_len c j s rv hc hj hs hrv
    obtain ⟨h1, h2, h3⟩ := hQ.ihd_at c j s rv hc hj hs hrv r (by omega)
    exact ⟨_, List.getElem?_eq_getElem (by omega), h1, h2, h3⟩
  -- the minor's codomain at an encoding
  have hcod : ∀ c j s rv, c < G.K → j < G.nC c → G.S c j s → G.RecOk A.X c j s rv →
      appList (Q.motV F c) (Q.resv c j (hQ.enc c j s rv) ++ [appList (Q.cv c j) (hQ.enc c j s rv)])
        = F c (G.res c j s) (A.ctor c j s rv) := by
    intro c j s rv hc hj hs hrv
    rw [hQ.res_eq c j s rv hc hj hs hrv, ← hQ.ctor_eq c j s rv hc hj hs hrv]
    exact hFv c hc _ _ ((hQ.I_iff c _ hc).mp (hW.res_mem c j s hc hj hs))
      (hA.ctor_mem c j s rv hc hj hs hrv)
  have hcodTy : ∀ c j fs, c < G.K → j < G.nC c → FitsS (Q.FT c j) fs →
      IsTy (appList (Q.motV F c) (Q.resv c j fs ++ [appList (Q.cv c j) fs])) := by
    intro c j fs hc hj hfs
    obtain ⟨s, rv, hs, hrv, rfl⟩ := hQ.dec c j fs hc hj hfs
    rw [hcod c j s rv hc hj hs hrv]
    exact IsTy_of_mem_univ (hFu c hc _ (hW.res_mem c j s hc hj hs) _
      (hA.ctor_mem c j s rv hc hj hs hrv))
  have hmv : ∀ c j, c < G.K → j < G.nC c → mv c j ∈ˢ Q.minTy (Q.motV F) c j := by
    intro c j hc hj
    refine lamTele_mem _ (fun fs hfs => ?_)
      (fun fs hfs => IsTy_piTele _ fun _ _ => hcodTy c j fs hc hj hfs)
    refine lamTele_mem _ (fun ihs hihs => ?_) (fun _ _ => hcodTy c j fs hc hj hfs)
    have hd : ∃ p : List V × (Nat → List V → V),
        G.S c j p.1 ∧ G.RecOk A.X c j p.1 p.2 ∧ fs = hQ.enc c j p.1 p.2 := by
      obtain ⟨s, rv, h⟩ := hQ.dec c j fs hc hj hfs; exact ⟨(s, rv), h⟩
    simp only [body, dite_eq_left, hd]
    obtain ⟨hs, hrv, hfe⟩ := hd.choose_spec
    generalize hd.choose = p at hs hrv hfe ⊢
    obtain ⟨s, rv⟩ := p
    subst hfe
    rw [hcod c j s rv hc hj hs hrv]
    refine hmn.mem c j s rv _ hc hj hs hrv fun r hr a ha => ?_
    obtain ⟨q, hq, ht, hP, hix⟩ := hih c j s rv hc hj hs hrv r hr
    obtain ⟨-, hall⟩ := fitsS_ndTele.mp hihs
    have hlen : r < ihs.length := by
      have := (fitsS_ndTele.mp hihs).1
      simp only [ihTys, List.length_map] at this
      rw [this]; exact (List.getElem?_eq_some_iff.mp hq).1
    have hmem := hall r _ _ (List.getElem?_eq_getElem hlen)
      (by simp only [ihTys, List.getElem?_map, hq]; rfl)
    have := appList_mem _ hmem ((hP a).mpr ha)
    rw [(hix a ha).1, (hix a ha).2, ht] at this
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
    rwa [hFv _ (hW.tg_lt c j r hc hj hr) _ _
      ((hQ.I_iff _ _ (hW.tg_lt c j r hc hj hr)).mp (hW.ix_mem c j s r a hc hj hs hr ha))
      (hrv r hr a ha)] at this
  obtain ⟨rv, hrm, hri⟩ := hE (Q.motV F) mv hFm hmv
  refine ⟨fun c i x => appList (rv c) (i ++ [x]), fun c hc i hi x hx => ?_, ?_⟩
  · have his := (hQ.I_iff c i hc).mp hi
    rw [← hFv c hc i x his hx]
    exact hrm c hc i x his hx
  intro c j s rv0 hc hj hs hrv
  have hfs := hQ.enc_fits c j s rv0 hc hj hs hrv
  -- the `ih` records at the encoding, by membership
  have hihm : ∀ q ∈ Q.ihd c j (hQ.enc c j s rv0), ∃ r, r < G.nR c j ∧ q.t = G.tg c j r ∧
      (∀ a, FitsS q.tele a ↔ G.P c j s r a) ∧
      (∀ a, G.P c j s r a → q.is a = G.ix c j s r a ∧ q.x a = rv0 r a) := by
    intro q hq
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hq
    have hl := hQ.ihd_len c j s rv0 hc hj hs hrv
    exact ⟨r, by omega, hQ.ihd_at c j s rv0 hc hj hs hrv r hr⟩
  have hcall : ∀ r, r < G.nR c j → ∀ a, G.P c j s r a →
      appList (rv (G.tg c j r)) (G.ix c j s r a ++ [rv0 r a]) ∈ˢ
        F (G.tg c j r) (G.ix c j s r a) (rv0 r a) ∧
      appList (Q.motV F (G.tg c j r)) (G.ix c j s r a ++ [rv0 r a]) =
        F (G.tg c j r) (G.ix c j s r a) (rv0 r a) := by
    intro r hr a ha
    have ht := hW.tg_lt c j r hc hj hr
    have hI := (hQ.I_iff _ _ ht).mp (hW.ix_mem c j s r a hc hj hs hr ha)
    have he := hFv _ ht _ _ hI (hrv r hr a ha)
    exact ⟨he ▸ hrm _ ht _ _ hI (hrv r hr a ha), he⟩
  have hlams := ihLams_fits (rv := rv) (Fv := Q.motV F) (c := c) (j := j)
    (fs := hQ.enc c j s rv0)
    (fun q hq bs hbs => by
      obtain ⟨r, hr, ht, hP, hix⟩ := hihm q hq
      have hb := (hP bs).mp hbs
      rw [(hix bs hb).1, (hix bs hb).2, ht, (hcall r hr bs hb).2]
      exact (hcall r hr bs hb).1)
    (fun q hq bs hbs => by
      obtain ⟨r, hr, ht, hP, hix⟩ := hihm q hq
      have hb := (hP bs).mp hbs
      rw [(hix bs hb).1, (hix bs hb).2, ht, (hcall r hr bs hb).2]
      exact IsTy_of_mem_univ (hFu _ (hW.tg_lt c j r hc hj hr) _
        (hW.ix_mem c j s r bs hc hj hs hr hb) _ (hrv r hr bs hb)))
  show appList (rv c) (G.res c j s ++ [A.ctor c j s rv0]) = _
  rw [← hQ.res_eq c j s rv0 hc hj hs hrv, hQ.ctor_eq c j s rv0 hc hj hs hrv,
    hri c j _ hc hj hfs, appList_append, appList_lamTele _ hfs, appList_lamTele _ hlams]
  have hd : ∃ p : List V × (Nat → List V → V),
      G.S c j p.1 ∧ G.RecOk A.X c j p.1 p.2 ∧ hQ.enc c j s rv0 = hQ.enc c j p.1 p.2 :=
    ⟨(s, rv0), hs, hrv, rfl⟩
  simp only [body, dite_eq_left, hd]
  obtain ⟨hs', hrv', hfe⟩ := hd.choose_spec
  generalize hd.choose = p at hs' hrv' hfe ⊢
  obtain ⟨s', rv'⟩ := p
  obtain ⟨rfl, hag⟩ := hQ.enc_inj c j s rv0 s' rv' hc hj hs hrv hs' hrv' hfe
  refine hmn.congr c j s rv' rv0 _ _ (fun r hr a ha => (hag r hr a ha).symm) fun r hr a ha => ?_
  obtain ⟨q, hq, ht, hP, hix⟩ := hih c j s rv0 hc hj hs hrv r hr
  have hq' : (Q.ihLams rv c j (hQ.enc c j s rv0))[r]? =
      some (lamTele q.tele fun bs => appList (rv q.t) (q.is bs ++ [q.x bs])) := by
    simp only [ihLams, List.getElem?_map, hq]; rfl
  simp only [List.getD_eq_getElem?_getD, hq', Option.getD_some]
  rw [appList_lamTele _ ((hP a).mpr ha), (hix a ha).1, (hix a ha).2, ht]

end Pres

end ConLeche.Unique
