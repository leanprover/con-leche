module

public import ConLeche.Unique.IxMem
import ConLeche.Rules.Rigid
import ConLeche.Model.Inductives.BlockCtors
import ConLeche.Model.Inductives.BlockAcc
import ConLeche.Model.Inductives.NestPosAcc
import ConLeche.Model.Inductives.WalkTeleSem
import ConLeche.Model.Inductives.GenWalkRun
import ConLeche.Model.Capstone
import ConLeche.Model.Rules.Sound
import ConLeche.Model.Rules.InferSound
import ConLeche.Model.Rules.SpineSound
import ConLeche.Model.Rules.OpenKit
import ConLeche.Model.IotaReadSem
import ConLeche.Model.Inductives.StructBody
import ConLeche.Model.Inductives.GenWalkRec
import ConLeche.Model.Inductives.CtorCrest
import ConLeche.Semantics.EvalGen
import ConLeche.Verify.Subst
import ConLeche.SetModel.Truth
import ConLeche.Semantics.Inductives.OpenTele
import ConLeche.Unique.Walked
import ConLeche.Unique.WalkedN
import ConLeche.Unique.OrdDom
import ConLeche.Unique.RunSide
import ConLeche.Unique.Extend
import ConLeche.Unique.Ctor
import ConLeche.Unique.Res
import ConLeche.Unique.Split
import ConLeche.Verify.Inductives.CrestRes
import ConLeche.Verify.IndFrame
import ConLeche.Verify.InferLeaves
import ConLeche.Verify.Leaves

public section

/-!
# The typing lemma's result indices (task #646)

`SigTyping.res_mem`: a constructor's result indices fit its class's index telescope.  The fit is
a typing fact about the constructor's crest: the crest is inferred to a type (`CtorWalk.isType`),
so its body opened at the fields is an inferred application spine of the member's hole
(`Infer.openPis`; the walked rest, `SpecWF.resOf_rest`), whose arguments fit the hole's type's
telescope (`Infer.spine_fits`), the member's index telescope (`SpecWF.crestHole`,
`SpecWF.clsTy_eval`).

The crest's fields are typed by their DECLARED domains, which may read earlier recursive fields,
so the fields must be a real tuple of the declared telescope.  The model `ptFormers` makes every
former constantly true over its telescope: there the recursive domains, functions into a true
carrier at fitting indices (`SpecWF.ixMem`), hold the point, so the signature's fill (the
ordinary fields, the point at the recursive ones) is such a tuple (`fitsS_weave_fill`), and the
model's result indices are the signature's (`TypingSide.res`).
-/

namespace ConLeche.Unique

open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory ConLeche.Model
open ConLeche.SetTheory.Tower (TeleS FitsS teleNth)
open ConLeche (Env Expr Name Level ConstantInfo BlockShape ClassGen ClassCtor σ₀ ρ₀ BVarIdx
  openPisAtFvars)

universe u

variable {V : Type u} [SetTheory V]

omit [SetTheory V] in
/-- **The opened rest of `openPisAtFvars` is `openRestE`.** -/
theorem openPisAtFvars_openRestE : ∀ (n : Nat) {e : Expr} {d : Nat} {fvs : List Expr} {r : Expr},
    openPisAtFvars n e d = some (fvs, r) → r = openRestE e d n
  | 0, _, _, _, _, h => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    rfl
  | n + 1, .forallE A B, d, _, _, h => by
    simp only [openPisAtFvars] at h
    split at h
    · next fvs' r' hop' =>
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact openPisAtFvars_openRestE n hop'
    · exact nomatch h
  | _ + 1, .bvar _, _, _, _, h | _ + 1, .fvar _ _, _, _, _, h | _ + 1, .sort _, _, _, _, h
  | _ + 1, .const _ _, _, _, _, h | _ + 1, .app _ _, _, _, _, h | _ + 1, .lam _ _, _, _, _, h
  | _ + 1, .letE _ _ _, _, _, _, h | _ + 1, .lit _, _, _, _, h | _ + 1, .proj _ _ _, _, _, _, h => by
    simp [openPisAtFvars] at h

omit [SetTheory V] in
/-- **Instantiating a telescope's leading binders keeps its body's sort.** -/
theorem piBody_instPisWith_sort {u : Level} :
    ∀ (ds : List Expr) {T ty : Expr} (k : Nat), ConLeche.instPisWith ds T = some ty →
      (T.stripPis (ds.length + k)).isSome = true →
      piBody (ds.length + k) T = .sort u → piBody k ty = .sort u
  | [], T, ty, k, h, _, hc => by
    simp only [ConLeche.instPisWith, Option.some.injEq] at h
    subst h; simpa using hc
  | a :: as, .forallE A body, ty, k, h, hs, hc => by
    simp only [ConLeche.instPisWith] at h
    have hs' : (body.stripPis (as.length + k)).isSome = true := by
      simp only [List.length_cons, show as.length + 1 + k = (as.length + k) + 1 by omega,
        Expr.stripPis, Option.isSome_map] at hs
      exact hs
    have hcb : piBody (as.length + k) body = .sort u := by
      have : piBody ((a :: as).length + k) (.forallE A body) = piBody (as.length + k) body := by
        simp only [List.length_cons, show as.length + 1 + k = (as.length + k) + 1 by omega]; rfl
      rw [← this]; exact hc
    exact piBody_instPisWith_sort as k h
      (ConLeche.Expr.stripPis_instantiate1_isSome (v := a) _ 0 hs')
      (by rw [piBody_instantiate1 (as.length + k) body 0 hs', hcb]; rfl)
  | _ :: _, .bvar _, _, _, h, _, _ | _ :: _, .fvar _ _, _, _, h, _, _
  | _ :: _, .sort _, _, _, h, _, _ | _ :: _, .const _ _, _, _, h, _, _
  | _ :: _, .app _ _, _, _, h, _, _ | _ :: _, .lam _ _, _, _, h, _, _
  | _ :: _, .letE _ _ _, _, _, h, _, _ | _ :: _, .lit _, _, _, h, _, _
  | _ :: _, .proj _ _ _, _, _, h, _, _ => by simp [ConLeche.instPisWith] at h

omit [SetTheory V] in
/-- **An inferred spine is not longer than its head type's telescope**, where that telescope
ends in a sort: past it, the head applied is a sort, which applies to nothing. -/
theorem infer_spine_short {env : Env} {d : Nat} {u : Level} :
    ∀ (as : List Expr) {h T R : Expr} (n : Nat), ConLeche.Rules.Infer env .full d (Expr.mkAppN h as) R →
      (∀ tf, ConLeche.Rules.Infer env .full d h tf → tf = T) → (T.stripPis n).isSome = true →
      piBody n T = .sort u → as.length ≤ n
  | [], _, _, _, _, _, _, _, _ => Nat.zero_le _
  | a :: as, h, T, R, 0, hI, hT, _, hb => by
    obtain ⟨_, hIa⟩ := Rules.Infer.mkAppN_fn as hI
    exact (Rules.Infer.app_sort hIa fun tf h' => (hT tf h').trans hb).elim
  | a :: as, h, T, R, n + 1, hI, hT, hst, hb => by
    obtain ⟨A, B, rfl⟩ : ∃ A B, T = .forallE A B := by
      cases T <;> simp [Expr.stripPis] at hst; exact ⟨_, _, rfl⟩
    have hst' : (B.stripPis n).isSome = true := by simpa [Expr.stripPis] using hst
    have := infer_spine_short as n hI (fun tf h' => Rules.Infer.app_type h' hT)
      (ConLeche.Expr.stripPis_instantiate1_isSome (v := a) n 0 hst')
      (by rw [piBody_instantiate1 n B 0 hst']; simp only [piBody] at hb; rw [hb]; rfl)
    simp only [List.length_cons]; omega

omit [SetTheory V] in
/-- **An inferred spine whose type is a sort is not shorter than its head type's telescope**:
short of it, its type is a `∀`, on which no reduction fires. -/
theorem infer_spine_long {env : Env} {d : Nat} {v : Level} :
    ∀ (as : List Expr) {h T R : Expr} (n : Nat), ConLeche.Rules.Infer env .full d (Expr.mkAppN h as) R →
      ConLeche.Rules.Red env d R (.sort v) → (∀ tf, ConLeche.Rules.Infer env .full d h tf → tf = T) →
      (T.stripPis (as.length + n + 1)).isSome = true → False
  | [], h, T, R, n, hI, hR, hT, hst => by
    obtain rfl := hT R hI
    obtain ⟨A, B, rfl⟩ : ∃ A B, R = .forallE A B := by
      cases R <;> simp [Expr.stripPis] at hst; exact ⟨_, _, rfl⟩
    exact absurd (Rules.Red.rigid hR trivial) (by simp)
  | a :: as, h, T, R, n, hI, hR, hT, hst => by
    obtain ⟨A, B, rfl⟩ : ∃ A B, T = .forallE A B := by
      cases T <;> simp [Expr.stripPis] at hst; exact ⟨_, _, rfl⟩
    have hst' : (B.stripPis (as.length + n + 1)).isSome = true := by
      simp only [List.length_cons, Expr.stripPis, Option.isSome_map] at hst
      rwa [show as.length + 1 + n = as.length + n + 1 by omega] at hst
    exact infer_spine_long as n hI hR (fun tf h' => Rules.Infer.app_type h' hT)
      (ConLeche.Expr.stripPis_instantiate1_isSome (v := a) _ 0 hst')

omit [SetTheory V] in
/-- **An inferred spine whose type is a sort has its head type's arity**, where the head's
type is determined and its telescope of `n` binders ends in a sort. -/
theorem infer_spine_arity {env : Env} {d n : Nat} {u v : Level} {as : List Expr} {h T R : Expr}
    (hI : ConLeche.Rules.Infer env .full d (Expr.mkAppN h as) R) (hR : ConLeche.Rules.Red env d R (.sort v))
    (hT : ∀ tf, ConLeche.Rules.Infer env .full d h tf → tf = T) (hst : (T.stripPis n).isSome = true)
    (hb : piBody n T = .sort u) : as.length = n := by
  have h1 := infer_spine_short as n hI hT hst hb
  refine Nat.le_antisymm h1 (Nat.not_lt.mp fun hlt => ?_)
  obtain ⟨k, rfl⟩ : ∃ k, n = as.length + k + 1 := ⟨n - as.length - 1, by omega⟩
  exact infer_spine_long as k hI hR hT hst


/-! ## The model of true formers -/

/-- **The formers constantly true**: each member's former the constant function into
`truthVal True` over its telescope (read in `M`); `M` elsewhere. -/
noncomputable def ptFormers (M : Name → List Nat → V) (p : BlockShape) : Name → List Nat → V :=
  fun n => if n ∈ p.memberNames then fun vals =>
      lamTele (teleS M (Level.assign p.lps vals) (p.nP + (blkMem p (p.memberNames.idxOf n)).nIdx)
        (blkMem p (p.memberNames.idxOf n)).cvT.type) fun _ => truthVal True
    else M n

theorem ptFormers_member {M : Name → List Nat → V} {p : BlockShape} (hnd : p.memberNames.Nodup)
    {c : Nat} (hc : c < p.k) :
    ptFormers M p (blkMem p c).cvT.name = fun vals =>
      lamTele (teleS M (Level.assign p.lps vals) (p.nP + (blkMem p c).nIdx) (blkMem p c).cvT.type)
        fun _ => truthVal True := by
  have hlen : c < p.memberNames.length := by
    simpa [BlockShape.memberNames, BlockShape.k] using hc
  have hget : p.memberNames[c] = (blkMem p c).cvT.name := by
    have := memberNames_getD hc
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some] at this
  have hidx : p.memberNames.idxOf (blkMem p c).cvT.name = c := by
    rw [← hget]; exact hnd.idxOf_getElem c hlen
  have hmem : (blkMem p c).cvT.name ∈ p.memberNames := by rw [← hget]; exact List.getElem_mem hlen
  unfold ptFormers
  simp only [hmem, ↓reduceIte]
  rw [hidx]

/-- **A recursive field's class is a class** of the run's signature (the layout's motive slots). -/
theorem runTSig_tg_lt {g : ClassGen} {ps : List V} {M₀ : Name → List Nat → V} {φ₀ : Name → Nat}
    {rof : Nat → Option Name} {rlvls : List Level}
    (L : Layout g (runTSig M₀ φ₀ g ps).sig rof rlvls) :
    ∀ c j r, c < (runTSig M₀ φ₀ g ps).sig.K → j < (runTSig M₀ φ₀ g ps).sig.nC c →
      r < (runTSig M₀ φ₀ g ps).sig.nR c j →
      (runTSig M₀ φ₀ g ps).sig.tg c j r < (runTSig M₀ φ₀ g ps).sig.K := by
  intro c j r hc hj hr
  have hrl : r < (ctorAt g c j).recs.length := by rw [recs_length]; exact hr
  have hq := L.rec_lt hc hj (List.getElem_mem hrl)
  show genRecIdx (idRd g) (((ctorAt g c j).recs.getD r default).2.1) < _
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrl, Option.getD_some,
    genRecIdx_idRd (L.lt_slots hq)]
  exact hq

section Spec

variable {env : Env} {s : ConLeche.BlockSpec}

/-- The true formers agree with `M` before the block (the members' names are fresh). -/
theorem _root_.ConLeche.SpecWF.ptFormers_agree (W : ConLeche.SpecWF env s)
    (M : Name → List Nat → V) : AgreeOn env M (ptFormers M s.p) := by
  intro n hn
  have hmem : n ∉ s.p.memberNames := by
    intro hmem
    obtain ⟨ms, hms, rfl⟩ := List.mem_map.mp hmem
    obtain ⟨hname, -, hokD, -⟩ := W.declared ms hms
    have hfr := hokD.fresh
    rw [← hname, hfr] at hn
    exact nomatch hn
  unfold ptFormers
  simp only [hmem, ↓reduceIte]

/-- The true formers satisfy the formers' clauses. -/
theorem _root_.ConLeche.SpecWF.ptFormers_mem (W : ConLeche.SpecWF env s) (m : EnvModel V env)
    (hoff : OffBase env m.M) :
    ∀ c, c < s.p.k → ∀ vals : List Nat, vals.length = s.p.lps.length →
      ptFormers m.M s.p (blkMem s.p c).cvT.name vals ∈ˢ
        eval (ptFormers m.M s.p) (Level.assign s.p.lps vals) σ₀ ρ₀ (blkMem s.p c).declared.type := by
  intro c hc vals _
  rw [ptFormers_member W.nodup hc, ← eval_congr_M (W.ptFormers_agree m.M) ρ₀
    (W.declared _ (blkMem_mem hc)).2.2.1.resolves, (W.formerSem m hoff hc _).1,
    (W.formerSem m hoff hc _).2]
  exact lamTele_mem _ (fun _ _ => truthTrue_mem_univ _) (fun _ _ => IsTy_univ _)

/-- **A plain class's carrier is its former at the parameters and the indices**, which fit the
former's telescope. -/
theorem _root_.ConLeche.SpecWF.rX_former (W : ConLeche.SpecWF env s)
    (hplainB : ∀ M ∈ s.g.cls, M.member.isSome = true)
    (m : EnvModel V env) (hoff : OffBase env m.M) (M' : Name → List Nat → V)
    {φ : Name → Nat} {ps : List V} (hps : ps.length = s.g.nP)
    (hpf : FitsS (evalTele m.M φ σ₀ s.p.nP ρ₀ (blkMem s.p 0).cvT.type) ps)
    {t : Nat} (ht : t < s.g.cls.length) {is : List V}
    (his : FitsS ((runTSig m.M φ s.g ps).IT t) is) :
    ∃ i, i < s.p.k ∧
      rX M' φ s.g ps t is = appList (M' (blkMem s.p i).cvT.name
        ((s.p.lps.map Level.param).map (Level.eval φ))) (ps ++ is) ∧
      FitsS (evalTele m.M φ σ₀ (s.p.nP + (blkMem s.p i).nIdx) ρ₀ (blkMem s.p i).cvT.type)
        (ps ++ is) := by
  obtain ⟨i, hik, hmi, hnI, key⟩ := W.clsTy_eval hplainB hps ht
  obtain ⟨ms, -, hclv, hcds, -, -, i', hmi', -, -, hind⟩ := W.memberAt hplainB ht
  obtain rfl : i' = i := Option.some.inj (hmi'.symm.trans hmi)
  have hps' : ps.length = s.p.nP := hps.trans W.gnP
  have hnP : s.p.nP ≤ ps.length := Nat.le_of_eq hps'.symm
  refine ⟨i', hik, ?_, ?_⟩
  · unfold rX
    rw [hclv, hcds, W.params_eval hnP, List.take_of_length_le (Nat.le_of_eq hps'), hind,
      memberNames_getD hik]
  obtain ⟨-, -, -, -, ⟨u, bs, hst, -⟩⟩ := W.formerFacts hik
  have hsP := (stripPis_add_isSome s.p.nP _ (e := (blkMem s.p i').cvT.type)
    (by rw [hst]; rfl)).1
  have hpar := (W.formerParsFit m hoff hik φ ps).mpr hpf
  have hidx := his
  change FitsS (evalTele m.M φ (setFs σ₀ 0 ps) (s.g.cls.getD t default).nIdx ρ₀ (clsTy s.g t))
    is at hidx
  rw [key, hnI] at hidx
  exact (fitsS_evalTele_add (M := m.M) (φ := φ) (σ := σ₀) s.p.nP (blkMem s.p i').nIdx
    (ρ := ρ₀) hsP hps').mpr ⟨hpar, hidx⟩

/-- **The true formers' carriers are true** at indices fitting the class's index telescope. -/
theorem _root_.ConLeche.SpecWF.rX_ptFormers (W : ConLeche.SpecWF env s)
    (hplainB : ∀ M ∈ s.g.cls, M.member.isSome = true)
    (m : EnvModel V env) (hoff : OffBase env m.M)
    {φ : Name → Nat} {ps : List V} (hps : ps.length = s.g.nP)
    (hpf : FitsS (evalTele m.M φ σ₀ s.p.nP ρ₀ (blkMem s.p 0).cvT.type) ps)
    {t : Nat} (ht : t < s.g.cls.length) {is : List V}
    (his : FitsS ((runTSig m.M φ s.g ps).IT t) is) :
    rX (ptFormers m.M s.p) φ s.g ps t is = truthVal True := by
  obtain ⟨i, hik, hrX, hfit⟩ := W.rX_former hplainB m hoff (ptFormers m.M s.p) hps hpf ht his
  rw [hrX, ptFormers_member W.nodup hik]
  obtain ⟨-, -, -, hlpd, -⟩ := W.formerFacts hik
  have hψ : ∀ n ∈ s.p.lps,
      φ n = Level.assign s.p.lps ((s.p.lps.map Level.param).map (Level.eval φ)) n := by
    intro n hn
    rw [List.map_map, show (Level.eval φ ∘ Level.param) = φ from rfl]
    exact (assign_map_self φ _ hn).symm
  rw [evalTele_congr_φ hψ _ _ hlpd] at hfit
  exact appList_lamTele _ hfit

/-- **A constructor's result indices fit its class's index telescope**
(`SigTyping.res_mem` for the run's signature, read in the pre-block model `m.M` at `φ₀`; see
the module docstring). -/
theorem _root_.ConLeche.SpecWF.resMem (W : ConLeche.SpecWF env s)
    (hplainB : ∀ M ∈ s.g.cls, M.member.isSome = true)
    (m : EnvModel V env) (hoff : OffBase env m.M) (hcov : LfpCover m [])
    {φ₀ : Name → Nat} {ps : List V} (hps : ps.length = s.g.nP)
    (hpf : FitsS (evalTele m.M φ₀ σ₀ s.p.nP ρ₀ (blkMem s.p 0).cvT.type) ps)
    {rof : Nat → Option Name} {rlvls : List Level}
    (L : Layout s.g (runTSig m.M φ₀ s.g ps).sig rof rlvls) :
    ∀ c j sv, c < (runTSig m.M φ₀ s.g ps).K → j < (runTSig m.M φ₀ s.g ps).nC c →
      (runTSig m.M φ₀ s.g ps).sig.S c j sv →
      (runTSig m.M φ₀ s.g ps).sig.I c ((runTSig m.M φ₀ s.g ps).sig.res c j sv) := by
  intro t j sv ht hj hS
  change OFits ((runTSig m.M φ₀ s.g ps).od t j) (kindsB (ctorAt s.g t j)) [] sv at hS
  change FitsS ((runTSig m.M φ₀ s.g ps).IT t)
    (resOf m.M φ₀ s.g ps t j (fillW (kindsB (ctorAt s.g t j)) sv))
  change t < s.g.cls.length at ht
  change j < (s.g.ctors.getD t []).length at hj
  have hts : t < s.g.slots.length := L.lt_slots ht
  have hps₁ : ps.length = s.p.nP := by rw [hps, W.gnP]
  have hagP := W.ptFormers_agree m.M
  have hFP := W.ptFormers_mem m hoff
  have Ty := W.typingSide hplainB m hoff hcov hagP hFP (φ := φ₀) (φX := φ₀) (fun _ _ => rfl)
    (fun _ _ => rfl) hps hpf L
  generalize hFdef : fillW (kindsB (ctorAt s.g t j)) sv = F
  have hFl : F.length = (ctorAt s.g t j).nF := by
    rw [← hFdef]; simp [fillW, wenc_length, kindsB_length]
  -- the fill fits the declared field telescope in the true formers' model
  have hfill : FitsS (ftOf (ptFormers m.M s.p) φ₀ s.g ps t j) F := by
    rw [Ty.fitsS_iff (fun _ _ => rfl) ht hj, ← hFdef]
    refine fitsS_weave_fill _ [] sv _ 0 hS (by rw [List.length_replicate]; exact List.count_le_length (l := kindsB (ctorAt s.g t j)) (a := true))
      (fun x hx => List.eq_of_mem_replicate hx) fun r _ hr => ?_
    rw [List.nil_append, Nat.sub_zero]
    have hr' : r < (kindsB (ctorAt s.g t j)).count true := by
      have := hr; rw [Nat.zero_add] at this; exact this
    have hrK : (runTSig m.M φ₀ s.g ps).tg t j r < s.g.cls.length :=
      runTSig_tg_lt L t j r ht hj hr'
    have hX : ∀ a, FitsS ((runTSig m.M φ₀ s.g ps).pt t j r
        (sv.take (ordBefore (kindsB (ctorAt s.g t j)) r))) a →
        rX (ptFormers m.M s.p) φ₀ s.g ps ((runTSig m.M φ₀ s.g ps).tg t j r)
          ((runTSig m.M φ₀ s.g ps).ix t j r (sv.take (ordBefore ((runTSig m.M φ₀ s.g ps).ks t j) r)) a) =
          truthVal True := fun a ha =>
      W.rX_ptFormers hplainB m hoff hps hpf hrK
        (W.ixMem hplainB m hoff hcov hagP hFP hps hpf L t j sv r a ht hj hS hr' ha)
    unfold TSig.rdX
    rw [pt_mem_piTele_iff _ fun a ha => by rw [hX a ha]; exact IsTy_truthVal True]
    intro a ha
    rw [hX a ha]
    exact pt_mem_truthVal trivial
  -- the true formers' result indices are the signature's
  have hres := Ty.res t j F ht hj hfill
  change _ = (runTSig m.M φ₀ s.g ps).res t j (ordOf (kindsB (ctorAt s.g t j)) F) at hres
  rw [← hFdef, show ordOf (kindsB (ctorAt s.g t j)) (fillW (kindsB (ctorAt s.g t j)) sv) = sv from
    ordOf_wenc (oFits_length hS)] at hres
  change _ = resOf m.M φ₀ s.g ps t j (fillW (kindsB (ctorAt s.g t j)) sv) at hres
  rw [hFdef] at hres
  rw [← hres]
  -- the formers' model and the walk
  obtain ⟨mF, hagF, hoffF, -, -, hagF₁⟩ := W.formersModel m hoff hcov _ hagP hFP
  have hin := rulesInputsS_of mF hoffF φ₀
  have hpf' : FitsS ((BlockData.ofRun m.M s.p []).params φ₀) ps := hpf
  have hH := W.hsOf_mem m hoff hagP hFP hpf'
  obtain ⟨i, nds, cur, hmi, CW, -⟩ :=
    W.ftOf_walked hplainB m hoff mF hagF hoffF hagF₁ hps hpf' hH ht hts hj
  obtain ⟨i', -, -, hmi', hik, hj', hnF, -, -⟩ := W.resOf_es (V := V) hplainB ht hts hj
  have e1 : i' = i := Option.some.inj (hmi'.symm.trans hmi)
  subst i'
  obtain ⟨⟨tyH, hhd⟩, hR⟩ := W.resOf_rest hplainB (M := ptFormers m.M s.p) (M₂ := mF.M)
    (φ := φ₀) (fun n hn => (hagF n hn).symm.trans (hagP n hn)) hps ht hts hj hmi CW
  rw [hR F hFl]
  -- the class's index telescope: member `i`'s former's body at the parameters
  obtain ⟨i₂, -, hmi₂, hnI, key⟩ := W.clsTy_eval hplainB hps ht
  have e2 : i₂ = i := Option.some.inj (hmi₂.symm.trans hmi)
  subst i₂
  change FitsS (evalTele m.M φ₀ (setFs σ₀ 0 ps) (s.g.cls.getD t default).nIdx ρ₀ (clsTy s.g t)) _
  rw [key m.M φ₀, hnI]
  obtain ⟨hTres, hTf, -, -, ⟨uT, bsT, hstT, -⟩⟩ := W.formerFacts hik
  rw [evalTele_congr_M hagF _ _ (piBody_constsResolve _ hTres)]
  -- the crest, placed at the frame of the holes
  have hok : ∀ ms ∈ s.p.members, ConLeche.ConstOk env ms.cvT := fun ms hms => by
    obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hms
    exact (W.former c _ (List.getElem?_eq_getElem hc)).1
  have hbody : ∀ t, t < s.p.k → ∃ (u : Level) (bs : List Expr),
      (blkMem s.p t).cvT.type.stripPis (s.p.nP + (blkMem s.p t).nIdx) = some (bs, .sort u) ∧
      ∀ ψ : Name → Nat, u.eval ψ = s.p.resSort.eval ψ :=
    fun t ht => (W.former t _ (blkMem_getElem? ht)).2
  obtain ⟨hokC, -⟩ := W.ctor i j _ _ (blkMem_getElem? hik) (blkCtor_getElem? hj')
  obtain ⟨rest0, hop0, -⟩ := W.canonParams
  obtain ⟨tyC, uC, hinfC, hsortC⟩ := CW.isType
  obtain ⟨hfrC, hdom⟩ := crest_frameDomAt m mF hoff hagF hoffF hok hbody
    (fun t ht ψ ps => W.formerParsFit m hoff ht ψ ps) (by omega) hop0 CW.holes hokC.noFvar
    hokC.closed CW.crest hinfC hsortC φ₀ hpf' hH
  -- the fill fits the crest's telescope there
  obtain ⟨i₃, -, -, hmi₃, -, -, -, hTE⟩ := W.ftOf_teleEq hplainB mF hagF₁ (φ := φ₀) hps ht hts hj
  have e3 : i₃ = i := Option.some.inj (hmi₃.symm.trans hmi)
  subst i₃
  have hstC : ((rootCrest s.p (s.env₁ env) i j).stripPis (ctorAt s.g t j).nF).isSome = true := by
    rw [hnF]; exact CW.walk.stripPis
  have hTE2 := teleEq_openDomE (M := mF.M) (φ := φ₀) s.p.nP s.p.k ps
    (hsOf (ptFormers m.M s.p) φ₀ s.p ps) (rootCrest s.p (s.env₁ env) i j) (ctorAt s.g t j).nF
    (rootCrest s.p (s.env₁ env) i j) [] (fun _ => by simp) (by simpa using hfrC.1.fvarsBelow) hstC
  have hfC := hTE2.fitsS_iff.mpr (hTE.fitsS_iff.mp hfill)
  -- the crest opened at the fill: an inferred spine of member `i`'s hole
  obtain ⟨fvsX, restX, hopX⟩ := openPisAtFvars_of_stripPis _ (s.p.nP + s.p.k) hstC
  have hσ0 := hdom _ rfl
  obtain ⟨hfrR, hσR, -⟩ := Rules.openPisAtFvars_sem _ F _ hopX hfrC hstC hFl hσ0.1 hσ0.2.1 hfC
  obtain ⟨S', v, hinfR, hredR⟩ := Rules.Infer.openPis _ hinfC hsortC hopX
  have hrX : restX = cur := by
    rw [openPisAtFvars_openRestE _ hopX, CW.walk.rest_eq, hnF]
  subst hrX
  have hσX : Rules.setFList (blockFrame s.p.nP s.p.k ps (hsOf (ptFormers m.M s.p) φ₀ s.p ps) [])
      (s.p.nP + s.p.k) F = blockFrame s.p.nP s.p.k ps (hsOf (ptFormers m.M s.p) φ₀ s.p ps) F := by
    rw [setFList_eq_setFs, ← blockFrame_eq_setFs]
  rw [hσX] at hσR
  -- the hole's annotation: member `i`'s former's type at the parameter variables
  have hinC : (s.p.nP + i, tyH) ∈ (rootCrest s.p (s.env₁ env) i j).fvarLeaves := by
    rcases ConLeche.Verify.openPisAtFvars_leaves _ hopX _
        (Or.inl (mem_fvarLeaves_getAppFn restX hhd)) with h | h
    · exact h
    · exfalso
      obtain ⟨l, hl⟩ := List.getElem?_of_mem h
      obtain ⟨ty3, h3⟩ := (openPisAtFvars_vars _ hopX).2 l _ hl
      simp only [Expr.fvar.injEq] at h3
      omega
  obtain ⟨t₀, -, ht₀, hinst⟩ := W.crestHole hik hj' CW _ hinC (by simp)
  have e4 : t₀ = i := by simp only at ht₀; omega
  subst t₀
  simp only at hinst
  obtain ⟨hfvl, hvP⟩ := openPisAtFvars_vars s.p.nP hop0
  have hstT' : ((blkMem s.p i).cvT.type.stripPis ((rootFvs s.p).length +
      (blkMem s.p i).nIdx)).isSome = true := by rw [hfvl, hstT]; rfl
  have hfb : ∀ x ∈ rootFvs s.p, x.looseBVarsBounded 0 = true := fun x hx => by
    obtain ⟨l, hl⟩ := List.getElem?_of_mem hx
    obtain ⟨ty4, rfl⟩ := hvP l x hl
    rfl
  obtain ⟨hstty, htele, -⟩ := evalTele_instPisWith (M := mF.M) (φ := φ₀)
    (σ := blockFrame s.p.nP s.p.k ps (hsOf (ptFormers m.M s.p) φ₀ s.p ps) F) (rootFvs s.p)
    (n := (blkMem s.p i).nIdx) ρ₀ hfb hstT' hinst
  have hb : piBody (blkMem s.p i).nIdx tyH = .sort uT :=
    piBody_instPisWith_sort (rootFvs s.p) _ hinst hstT'
      (by rw [hfvl, ← stripPis_snd_eq_piBody _ hstT])
  have hT : ∀ tf, Rules.Infer (s.env₁ env) .full (s.p.nP + s.p.k + (ctorAt s.g t j).nF)
      (.fvar (s.p.nP + i) tyH) tf → tf = tyH := fun tf h => Rules.Infer.fvar_eq h
  have hrestE : Expr.mkAppN (.fvar (s.p.nP + i) tyH) restX.getAppArgs = restX := by
    rw [← hhd]; exact Expr.mkAppN_getApp restX
  generalize restX.getAppArgs = args at hrestE ⊢
  subst hrestE
  have hn : args.length = (blkMem s.p i).nIdx :=
    infer_spine_arity hinfR hredR hT hstty hb
  have hfitsA := Rules.Infer.spine_fits mF hin args hinfR hfrR hT (by rw [hn]; exact hstty) _ hσR
  rw [hn, htele] at hfitsA
  have hpsE : (rootFvs s.p).map (eval mF.M φ₀ (blockFrame s.p.nP s.p.k ps
      (hsOf (ptFormers m.M s.p) φ₀ s.p ps) F) ρ₀) = ps := by
    refine List.ext_getElem (by rw [List.length_map, hfvl, hps₁]) fun l h1 h2 => ?_
    rw [List.length_map, hfvl] at h1
    obtain ⟨ty4, h4⟩ := hvP l _ (List.getElem?_eq_getElem (by rw [hfvl]; exact h1))
    rw [List.getElem_map, h4, Nat.zero_add, eval_fvar]
    simp [blockFrame, h1, List.getElem?_eq_getElem h2]
  rw [hpsE, hfvl, evalTele_fvar_irrel _ σ₀ _ _ (hasFvar_piBody _ hTf)] at hfitsA
  exact hfitsA

end Spec

end ConLeche.Unique
