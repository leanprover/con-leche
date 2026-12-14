module

public import ConLeche.Model.Inductives.TargetClasses

public section

namespace ConLeche.Model
open ConLeche.SetModel SetTheory ConLeche.SetTheory
open ConLeche.SetTheory.Tower (FitsS)
open ConLeche (Name)

universe w

variable {V : Type w} [SetTheory V]

@[expose] def addOwn (G : Nat → Nat → V → V → Prop) (b N : Nat) (Is Y : Nat → V) :
    Nat → Nat → V → V → Prop :=
  fun b' c t y => G b' c t y ∨ (b' = b ∧ c < N ∧ t ∈ˢ Is c ∧ y ∈ˢ app (Y c) t)

/-- **A call target lands at node `b'`** from node `b`'s decoding
`(m, t, j, fs)`: at every admissible visit `(G, ρ)` of `b` and every hole
tuple `Y` the fields fit at, the target `y` (component `m'`, index `t'`)
is in `Y` (`b' = b`, the own group), satisfies `G` (an enclosing node),
or lies in a deeper node's class at an admissible frame of it, the
caller's tuple added to the hypotheses. -/
@[expose] def NodeLands (nC : Nat) (Db : Nat → LfpDatum V) (ψb : Nat → Name → Nat)
    (frb : Nat → List V) (dp : Nat → Nat)
    (Adm : Nat → (Nat → Nat → V → V → Prop) → List V → Prop)
    (b m : Nat) (t : V) (j : Nat) (fs : List V) (b' m' : Nat) (t' y : V) : Prop :=
  ∀ G ρ, Adm b G ρ → ∀ Y,
    InTupleSpace ((Db b).w (ψb b)) (Db b).N ((Db b).idx (ψb b) (frb b)) Y →
    (Db b).HFits (ψb b) ρ Y t m j fs →
    (b' = b ∧ y ∈ˢ app (Y m') t') ∨ G b' m' t' y ∨
      (dp b < dp b' ∧ b' < nC ∧ ∃ ρ', Adm b' (addOwn G b (Db b).N ((Db b).idx (ψb b) (frb b)) Y) ρ' ∧
        y ∈ˢ app ((Db b').carrier (ψb b') ρ' m') t')

section Pres

variable (C : TgtCls V) (M : Name → List Nat → V) (K : Nat) (xs : List V)
  (call : Nat → Nat → List V → V → Prop)

/-- **A presentation of the recursor classes' nodes** at the prefix spine
`xs` (see the module docstring). -/
structure TgtNodePres where
  nC : Nat
  Db : Nat → LfpDatum V
  ψb : Nat → Name → Nat
  frb : Nat → List V
  /-- the live nodes: their index sets are their clause's at the true frame
  (`pinIdx`), the others' empty -/
  live : Nat → Prop
  dp : Nat → Nat
  Dd : Nat
  hD : ∀ b, b < nC → dp b < Dd
  Adm : Nat → (Nat → Nat → V → V → Prop) → List V → Prop
  hcl : ∀ b, b < nC → LfpClause M (Db b)
  hAdm : ∀ b, b < nC → ∀ G ρ, Adm b G ρ → live b ∧
    FitsS ((Db b).params (ψb b)) ρ ∧
      ∀ c, c < (Db b).N → (Db b).idx (ψb b) ρ c = (Db b).idx (ψb b) (frb b) c
  top : ∀ b, b < nC → live b → ∀ G, (∀ b' c t y, b' < nC → dp b' < dp b → c < (Db b').N →
      live b' → t ∈ˢ (Db b').idx (ψb b') (frb b') c →
      y ∈ˢ app ((Db b').carrier (ψb b') (frb b') c) t → G b' c t y) →
    Adm b G (frb b)
  /-- **the tie to the true frame** (positivity at the instantiation):
  at an admissible frame whose hypotheses hold of true elements, a spine
  fitting at holes below the true carrier fits at the true frame -/
  trans : ∀ b, b < nC → ∀ G,
    (∀ b' c t y, G b' c t y →
      y ∈ˢ app ((Db b').carrier (ψb b') (frb b') c) t) →
    ∀ ρ, Adm b G ρ → ∀ Y,
    InTupleSpace ((Db b).w (ψb b)) (Db b).N ((Db b).idx (ψb b) (frb b)) Y →
    TupleLe (Db b).N ((Db b).idx (ψb b) (frb b)) Y ((Db b).carrier (ψb b) (frb b)) →
    ∀ t c j fs, c < (Db b).N → (Db b).HFits (ψb b) ρ Y t c j fs →
      (Db b).HFits (ψb b) (frb b) ((Db b).carrier (ψb b) (frb b)) t c j fs
  /-- the class → node relation -/
  Rel : Nat → Nat → Prop
  mOf : Nat → Nat → Nat
  hb : ∀ c b, c < K → Rel c b → b < nC
  hm : ∀ c b, c < K → Rel c b → mOf c b < (Db b).N
  /-- the class tie: at a related pair the class's data are the node's -/
  hDb : ∀ c b, c < K → Rel c b → C.D c = Db b
  hψb : ∀ c b, c < K → Rel c b → C.ψ c = ψb b
  hfr : ∀ c b, c < K → Rel c b →
    C.ps c xs = frb b
  hmc : ∀ c b, c < K → Rel c b → C.m c = mOf c b
  hG : ∀ c b, c < K → Rel c b →
    C.Live xs c
  hlive : ∀ c b, c < K → Rel c b → live b
  hnCt : ∀ c b, c < K → Rel c b → ∀ t j fs,
    (Db b).HFits (ψb b) (frb b) ((Db b).carrier (ψb b) (frb b)) t (mOf c b) j fs →
      j < C.nCt c
  /-- **the calls**: at a related pair and a true decoding, every call
  target that is a major lands at a node related to its class -/
  hcall : ∀ c b, c < K → Rel c b → ∀ t j fs,
    t ∈ˢ (Db b).idx (ψb b) (frb b) (mOf c b) →
    (Db b).HFits (ψb b) (frb b) ((Db b).carrier (ψb b) (frb b)) t (mOf c b) j fs →
    ∀ c' t' y, c' < K →
      t' ∈ˢ C.Is xs c' →
      y ∈ˢ app (C.Cr xs c') t' →
      call c j fs (tagged c' t' y) →
      ∃ b', Rel c' b' ∧
        NodeLands nC Db ψb frb dp Adm b (mOf c b) t j fs b' (mOf c' b') t' y

end Pres

/-- **THE TIE** (`hex`): every live recursor class at the prefix spine `xs` — outside majors
included — is related to a node of the presentation. -/
@[expose] def TgtNodeHex {C : TgtCls V} {M : Name → List Nat → V} {K : Nat} {xs : List V}
    {call : Nat → Nat → List V → V → Prop} (P : TgtNodePres C M K xs call) : Prop :=
  ∀ c, c < K → C.Live xs c → ∃ b, P.Rel c b

section Build

variable {C : TgtCls V} {M : Name → List Nat → V} {K : Nat} {xs : List V}
  {call : Nat → Nat → List V → V → Prop}

namespace TgtNodePres

variable (P : TgtNodePres C M K xs call)

/-- The class tie, read at the class data. -/
theorem cls_eq {c b : Nat} (hc : c < K) (hR : P.Rel c b) :
    C.Is xs c
        = (P.Db b).idx (P.ψb b) (P.frb b) (P.mOf c b) ∧
      C.Cr xs c
        = (P.Db b).carrier (P.ψb b) (P.frb b) (P.mOf c b) ∧
      C.injX c = (P.Db b).inj (P.ψb b) (P.mOf c b) ∧
      (∀ t j fs, C.fit xs c t j fs ↔
        (P.Db b).HFits (P.ψb b) (P.frb b) ((P.Db b).carrier (P.ψb b) (P.frb b)) t
          (P.mOf c b) j fs) := by
  classical
  have hD := P.hDb c b hc hR
  have hψ := P.hψb c b hc hR
  have hf := P.hfr c b hc hR
  have hm := P.hmc c b hc hR
  have hg := P.hG c b hc hR
  refine ⟨?_, ?_, ?_, fun t j fs => ?_⟩
  · rw [TgtCls.Is_of hg, hD, hψ, hf, hm]
  · simp only [TgtCls.Cr, hD, hψ, hf, hm]
  · funext j fs; simp only [TgtCls.injX, hD, hψ, hm]
  · simp only [TgtCls.fit, hD, hψ, hf, hm]

end TgtNodePres

/-- **The class induction from a node presentation** whose relation covers every live class
at the prefix spine (`tgtClassInd_of_pres`; an unlive class has no major). -/
theorem classInd_of_pres (P : TgtNodePres C M K xs call) (hex : TgtNodeHex P) :
    C.ClassInd K call xs := by
  classical
  intro Q hstep u hu
  let Good := fun b m t y =>
    y ∈ˢ app ((P.Db b).carrier (P.ψb b) (P.frb b) m) t ∧
    ∀ c, c < K → P.Rel c b → P.mOf c b = m → Q (tagged c t y)
  have visit : ∀ n b, P.Dd - P.dp b = n → b < P.nC → ∀ G ρ, P.Adm b G ρ →
      (∀ b' m t y, G b' m t y → Good b' m t y) →
      ∀ m, m < (P.Db b).N → ∀ t, t ∈ˢ (P.Db b).idx (P.ψb b) (P.frb b) m →
      ∀ y, y ∈ˢ app ((P.Db b).carrier (P.ψb b) ρ m) t → Good b m t y := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro b hn hb G ρ hρ hG m hm t ht y hy
      have ⟨hl, hp, hi⟩ := P.hAdm b hb G ρ hρ
      rw [← hi m hm] at ht
      refine (P.hcl b hb).induction hp (Good b) ?_ m hm t ht y hy
      intro Y hY _ hgood m hm t ht j fs hf
      rw [hi m hm] at ht
      have hY' : InTupleSpace ((P.Db b).w (P.ψb b)) (P.Db b).N
          ((P.Db b).idx (P.ψb b) (P.frb b)) Y :=
        fun i hi' => by rw [← hi i hi']; exact hY i hi'
      have own : ∀ i, i < (P.Db b).N → ∀ s, s ∈ˢ (P.Db b).idx (P.ψb b) (P.frb b) i →
          ∀ x, x ∈ˢ app (Y i) s → Good b i s x :=
        fun i hi' s hs => hgood i hi' s ((hi i hi').symm ▸ hs)
      have hfit := P.trans b hb G (fun _ _ _ _ h => (hG _ _ _ _ h).1) ρ hρ Y hY'
        (fun i hi' s hs x hx => (own i hi' s hs x hx).1) t m j fs hm hf
      have htrue := P.top b hb hl (fun _ _ _ _ => True) fun _ _ _ _ _ _ _ _ _ _ => trivial
      have hmem := (P.hcl b hb).inj_mem (P.hAdm b hb _ _ htrue).2.1 hm ht hfit
      refine ⟨hmem, ?_⟩
      rintro c hc hr rfl
      have ⟨hI, hCr, hinj, hfit'⟩ := P.cls_eq hc hr
      have htC : t ∈ˢ C.Is xs c := hI.symm ▸ ht
      refine hstep _ (tagged_mem_unionSet hc htC (by rw [hCr]; exact hmem))
        ⟨(c, j, fs), ⟨hc, P.hnCt c b hc hr t j fs hfit, t, htC, (hfit' t j fs).mpr hfit,
          by rw [hinj]⟩, ?_⟩
      intro v hv
      have ⟨hvU, hcall⟩ := mem_famPred.mp hv
      obtain ⟨d, hd, s, hs, x, hx, rfl⟩ := mem_unionSet.mp hvU
      have ⟨b', hr', land⟩ := P.hcall c b hc hr t j fs ht hfit d s x hd hs hx hcall
      have hm' := P.hm d b' hd hr'
      rw [(P.cls_eq hd hr').1] at hs
      suffices Good b' (P.mOf d b') s x from this.2 d hd hr' rfl
      rcases land G ρ hρ Y hY' hf with ⟨rfl, h⟩ | h | ⟨hlt, hb', ρ', hρ', h⟩
      · exact own _ hm' s hs x h
      · exact hG _ _ _ _ h
      · refine ih _ ?_ b' rfl hb' _ ρ' hρ' ?_ _ hm' s hs x h
        · have := P.hD b' hb'
          omega
        · rintro i k z w (hw | ⟨rfl, hk, hz, hw⟩)
          · exact hG _ _ _ _ hw
          · exact own _ hk z hz w hw
  have top : ∀ n b, P.dp b = n → b < P.nC → P.live b →
      ∀ m, m < (P.Db b).N → ∀ t, t ∈ˢ (P.Db b).idx (P.ψb b) (P.frb b) m →
      ∀ y, y ∈ˢ app ((P.Db b).carrier (P.ψb b) (P.frb b) m) t → Good b m t y := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rintro b rfl hb hl
      refine visit _ b rfl hb _ _ (P.top b hb hl Good ?_) (fun _ _ _ _ h => h)
      exact fun b' m t y hb' hlt hm hl' ht hy => ih _ hlt b' rfl hb' hl' m hm t ht y hy
  obtain ⟨c, hc, t, ht, x, hx, rfl⟩ := mem_unionSet.mp hu
  have ⟨b, hr⟩ := hex c hc (TgtCls.live_of_mem_Is ht)
  have ⟨hI, hCr, _⟩ := P.cls_eq hc hr
  rw [hI] at ht
  rw [hCr] at hx
  exact (top _ b rfl (P.hb c b hc hr) (P.hlive c b hc hr) _ (P.hm c b hc hr) t ht x hx).2 c hc hr rfl

end Build

end ConLeche.Model
