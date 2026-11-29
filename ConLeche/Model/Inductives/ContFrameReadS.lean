module

public import ConLeche.Model.Inductives.ContKeyS
public import ConLeche.Model.Inductives.ContAccRelS
import ConLeche.Model.Inductives.PosDerivShape
import ConLeche.Verify.Inductives.PosNodes
import ConLeche.Verify.Denote.IndFrame
import ConLeche.Model.Inductives.BlockFormersS
import ConLeche.Model.RulesS.OpenKit
import ConLeche.Verify.SubstFvars
import ConLeche.Verify.Subst
import ConLeche.Verify.InstLevels
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.Inductives.ReplaceApps
import ConLeche.Verify.Inductives.NestScope
import ConLeche.Verify.Inductives.NestNfScope
import ConLeche.Verify.Shift
import ConLeche.Verify.Leaves
import ConLeche.Verify.Inductives.NestCallSyn
import ConLeche.Verify.LooseBVar
import ConLeche.SetModel.IdxTuple

public section

/-!
# The nested frame rule, on values (task NOTERM, L5 Block install, sub-lane N)

`FrameReadS m φ w ctx` (`ContAccS.lean`), the container kit's frame rule's reading half, proved
at a model of the walk's environment valued as the base off its stored names (`OffBase`): the
value form of the old `frameIterAcc`'s reading (`ContAccFrame.lean`, `ContWalk.lean`,
`ContN2.lean`, `ContInst.lean`, `ContSubst.lean`).  At a frame `C.{us} ds` of a recorded block
`D` (the frame's group is the whole block, `nestFrameMates`):

* **N3** (`keyInst_sort`, `ContKeyS.lean`): at an index fit the block lives at the walk's level;
* **N2** (`keyInstS`): the group's instance types read no hole, so at related frames the index
  telescopes have one function space over the universe — one set of fits, one index set, and an
  item off its fit is held alike (`appList_lamTele_nofit_tele`);
* **the walked constructors** (`frameCtorAccS_of`): the frame's walk runs along the frame
  relation (`frameRelAS` over the key's fitting pairs, the hole values the group's at a tuple of
  the space, `grpHvS`); a walked crest is the recorded canonical crest substituted
  (`Expr.frameCrest_eq`), so read at a frame it is the recorded fields at the frame's key values
  and holes (`eval_substFvars`, `LfpCtorReadsS`), and its result indices — hole-free, the `ctors`
  rule — the recorded ones; the walk's accessibility over its outputs (`teleAccF_out`, U4) is,
  at the frame's parameters, a hole-list accessibility (`teleAccS_of_teleAccF`), whose bound
  and supports (`teleBoundS_support`) are the constructor's: a frame item is an enclosing item or
  an occurrence of the group tuple.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory SetTheory
open ConLeche.SetTheory.Tower (TeleS FitsS TeleEq towerSet mkTower ptAt ptAt_mkTower_mem)
open ConLeche (Env Expr Name Level ConstantVal ConstantInfo IndCaps CheckM NestCtx NestKey
  NestHole NestFieldKind PosD PosTree pureOps closeTelescope instPisWith ρ₀)

universe w

variable {V : Type w} [SetTheory V]

/-! ## Syntax -/

section Syntax

/-- The level parameters, instantiated at a list of their own length, are that list (the old
`map_param_subst`). -/
theorem map_param_substS : ∀ {lps : List Name} {us : List Level}, lps.Nodup →
    us.length = lps.length → (lps.map Level.param).map (Level.subst lps us) = us
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | k :: ks, v :: vs, hnd, hlen => by
    have hk : k ∉ ks := (List.nodup_cons.mp hnd).1
    have hrest := map_param_substS (lps := ks) (us := vs) (List.nodup_cons.mp hnd).2
      (by simpa using hlen)
    simp only [List.map_cons, List.cons.injEq]
    refine ⟨by simp [Level.subst, Level.subst.go], ?_⟩
    have hcongr : (ks.map Level.param).map (Level.subst (k :: ks) (v :: vs))
        = (ks.map Level.param).map (Level.subst ks vs) := by
      rw [List.map_map, List.map_map]
      apply List.map_congr_left
      intro q hq
      have hne : k ≠ q := fun h => hk (h ▸ hq)
      simp [Level.subst, Level.subst.go, hne]
    rw [hcongr, hrest]

theorem allLevelParamsDefined_instPisWithR {ps : List Name} :
    ∀ {as : List Expr} {e r : Expr}, (∀ a ∈ as, a.allLevelParamsDefined ps = true) →
      e.allLevelParamsDefined ps = true → instPisWith as e = some r →
      r.allLevelParamsDefined ps = true
  | [], e, r, _, he, h => by
    simp only [instPisWith, Option.some.injEq] at h; subst h; exact he
  | a :: as, e, r, has, he, h => by
    match e, h with
    | .forallE t b, h =>
      have h' : instPisWith as (b.instantiate1 a) = some r := h
      simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at he
      exact allLevelParamsDefined_instPisWithR (fun x hx => has x (List.mem_cons_of_mem _ hx))
        (allLevelParamsDefined_inst1 (has a List.mem_cons_self) b 0 he.2) h'
where
  allLevelParamsDefined_inst1 {a : Expr} (ha : a.allLevelParamsDefined ps = true) :
      ∀ (e : Expr) (k : Nat), e.allLevelParamsDefined ps = true →
        (e.instantiate1 a k).allLevelParamsDefined ps = true := by
    intro e
    induction e <;> intro k h <;> simp_all [Expr.instantiate1, Expr.allLevelParamsDefined]
    case bvar i =>
      split
      · exact ha
      · split <;> simp [Expr.allLevelParamsDefined]

theorem allLevelParamsDefined_replaceAppsR {ps : List Name}
    {f : Name → List Level → Option Expr} {b n : Nat}
    (hf : ∀ c us e, f c us = some e → e.allLevelParamsDefined ps = true) :
    ∀ (e : Expr), e.allLevelParamsDefined ps = true →
      (e.replaceApps f b n).allLevelParamsDefined ps = true := by
  intro e
  induction e with
  | bvar i => intro _; simp [ConLeche.Expr.replaceApps, Expr.allLevelParamsDefined]
  | fvar i ty ih => intro h; simpa [ConLeche.Expr.replaceApps] using h
  | sort u => intro h; simpa [ConLeche.Expr.replaceApps] using h
  | const c us =>
    intro h
    rw [ConLeche.Expr.replaceApps_const]
    split
    · rename_i r hr
      obtain ⟨c', us', hc⟩ := ConLeche.Expr.appHole?_some hr
      exact hf _ _ _ hc
    · exact h
  | lit l => intro h; simpa [ConLeche.Expr.replaceApps] using h
  | app a x iha ihx =>
    intro h
    rw [ConLeche.Expr.replaceApps_app]
    split
    · rename_i r hr
      obtain ⟨c', us', hc⟩ := ConLeche.Expr.appHole?_some hr
      exact hf _ _ _ hc
    · simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h ⊢
      exact ⟨iha h.1, ihx h.2⟩
  | lam ty b iht ihb =>
    intro h
    simp only [ConLeche.Expr.replaceApps, Expr.allLevelParamsDefined, Bool.and_eq_true] at h ⊢
    exact ⟨iht h.1, ihb h.2⟩
  | forallE ty b iht ihb =>
    intro h
    simp only [ConLeche.Expr.replaceApps, Expr.allLevelParamsDefined, Bool.and_eq_true] at h ⊢
    exact ⟨iht h.1, ihb h.2⟩
  | letE ty v b iht ihv ihb =>
    intro h
    simp only [ConLeche.Expr.replaceApps, Expr.allLevelParamsDefined, Bool.and_eq_true] at h ⊢
    exact ⟨⟨iht h.1.1, ihv h.1.2⟩, ihb h.2⟩
  | proj s i e ih =>
    intro h
    simp only [ConLeche.Expr.replaceApps, Expr.allLevelParamsDefined] at h ⊢
    exact ih h

/-- **The canonical crest names the stored type's level parameters only.** -/
theorem nestCanonCrest_allLevelParamsDefinedR {ps : List Name} {names : List Name}
    {us : List Level} {n : Nat} {ty A : Expr} (he : ty.allLevelParamsDefined ps = true)
    (hA : ConLeche.nestCanonCrest names us n ty = some A) : A.allLevelParamsDefined ps = true := by
  unfold ConLeche.nestCanonCrest at hA
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hA
  refine allLevelParamsDefined_replaceAppsR (fun c us' r hr => ?_) _
    (allLevelParamsDefined_instPisWithR (fun x hx => ?_) he ht)
  · obtain ⟨m, -, -, -, rfl⟩ := ConLeche.nestCanonSub_some hr
    simp [Expr.allLevelParamsDefined, Level.allParamsDefined]
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    simp [Expr.allLevelParamsDefined, Level.allParamsDefined]

/-- An occurrence survives instantiation (a variable's annotation is not read). -/
theorem nestOcc_instantiate1_mono {names : List Name} {lo hi : Nat} {v : Expr} :
    ∀ (e : Expr) (k : Nat), e.nestOcc names lo hi = true →
      (e.instantiate1 v k).nestOcc names lo hi = true := by
  intro e
  induction e <;> intro k h <;> simp_all [Expr.instantiate1, Expr.nestOcc]
  all_goals first
    | (rcases h with h | h <;> simp_all)
    | (rcases h with (h | h) | h <;> simp_all)
    | skip

theorem piBody_instantiate1R {v : Expr} : ∀ (n : Nat) (B : Expr) (k : Nat),
    (B.stripPis n).isSome = true → piBody n (B.instantiate1 v k) = (piBody n B).instantiate1 v (k + n)
  | 0, _, _, _ => rfl
  | n + 1, .forallE A B, k, h => by
    simp only [Expr.stripPis, Option.isSome_map] at h
    simp only [Expr.instantiate1, piBody]
    rw [piBody_instantiate1R n B (k + 1) h, show k + 1 + n = k + (n + 1) by omega]
  | _ + 1, .bvar _, _, h | _ + 1, .fvar _ _, _, h | _ + 1, .sort _, _, h
  | _ + 1, .const _ _, _, h | _ + 1, .app _ _, _, h | _ + 1, .lam _ _, _, h
  | _ + 1, .letE _ _ _, _, h | _ + 1, .lit _, _, h | _ + 1, .proj _ _ _, _, h => by
    simp [Expr.stripPis] at h

/-- **The opened rest of a telescope is its body, instantiated**: an occurrence-monotone map
commuting with variable-headed spines. -/
theorem openRestE_body : ∀ (n : Nat) (e : Expr) (d : Nat), (e.stripPis n).isSome = true →
    ∃ f : Expr → Expr, (∀ {names : List Name} {lo hi : Nat} (x : Expr),
        x.nestOcc names lo hi = true → (f x).nestOcc names lo hi = true) ∧
      (∀ (h : Nat) (ty : Expr) (args : List Expr),
        f (Expr.mkAppN (.fvar h ty) args) = Expr.mkAppN (.fvar h ty) (args.map f)) ∧
      openRestE e d n = f (piBody n e)
  | 0, e, _, _ => ⟨id, fun _ h => h, fun _ _ args => by simp, rfl⟩
  | n + 1, .forallE A B, d, h => by
    simp only [Expr.stripPis, Option.isSome_map] at h
    obtain ⟨f, hf1, hf2, hf3⟩ := openRestE_body n (B.instantiate1 (.fvar d A)) (d + 1)
      (ConLeche.Expr.stripPis_instantiate1_isSome n 0 h)
    refine ⟨fun x => f (x.instantiate1 (.fvar d A) n), fun x hx => hf1 _ (nestOcc_instantiate1_mono x n hx),
      fun h ty args => ?_, ?_⟩
    · show f ((Expr.mkAppN (.fvar h ty) args).instantiate1 (.fvar d A) n) = _
      rw [ConLeche.Expr.mkAppN_instantiate1]
      simp only [Expr.instantiate1]
      rw [hf2, List.map_map]
      rfl
    · simp only [openRestE, piBody]
      rw [hf3, piBody_instantiate1R n B 0 h, Nat.zero_add]
  | _ + 1, .bvar _, _, h | _ + 1, .fvar _ _, _, h | _ + 1, .sort _, _, h
  | _ + 1, .const _ _, _, h | _ + 1, .app _ _, _, h | _ + 1, .lam _ _, _, h
  | _ + 1, .letE _ _ _, _, h | _ + 1, .lit _, _, h | _ + 1, .proj _ _ _, _, h => by
    simp [Expr.stripPis] at h

theorem substFvars_mkAppNS {b D : Nat} {s : Nat → Expr} :
    ∀ (as : List Expr) (h : Expr),
      Expr.substFvars b D s (Expr.mkAppN h as) =
        Expr.mkAppN (Expr.substFvars b D s h) (as.map (Expr.substFvars b D s))
  | [], _ => rfl
  | a :: as, h => substFvars_mkAppNS as (.app h a)

theorem instLevels_mkAppN {ks : List Name} {us : List Level} :
    ∀ (as : List Expr) (h : Expr),
      (Expr.mkAppN h as).instantiateLevelParams ks us =
        Expr.mkAppN (h.instantiateLevelParams ks us) (as.map (·.instantiateLevelParams ks us))
  | [], _ => rfl
  | a :: as, h => instLevels_mkAppN as (.app h a)

theorem piBody_substFvarsR {b D : Nat} {s : Nat → Expr} :
    ∀ (n : Nat) (e : Expr), (e.stripPis n).isSome = true →
      piBody n (Expr.substFvars b D s e) = Expr.substFvars b D s (piBody n e)
  | 0, _, _ => rfl
  | n + 1, .forallE _ B, h => by
    simp only [Expr.stripPis, Option.isSome_map] at h
    exact piBody_substFvarsR n B h
  | _ + 1, .bvar _, h | _ + 1, .fvar _ _, h | _ + 1, .sort _, h
  | _ + 1, .const _ _, h | _ + 1, .app _ _, h | _ + 1, .lam _ _, h
  | _ + 1, .letE _ _ _, h | _ + 1, .lit _, h | _ + 1, .proj _ _ _, h => by
    simp [Expr.stripPis] at h

theorem piBody_instLevelsR {ks : List Name} {us : List Level} :
    ∀ (n : Nat) (e : Expr),
      piBody n (e.instantiateLevelParams ks us) = (piBody n e).instantiateLevelParams ks us
  | 0, _ => rfl
  | n + 1, .forallE _ B => piBody_instLevelsR n B
  | _ + 1, .bvar _ => rfl
  | _ + 1, .fvar _ _ => rfl
  | _ + 1, .sort _ => rfl
  | _ + 1, .const _ _ => rfl
  | _ + 1, .app _ _ => rfl
  | _ + 1, .lam _ _ => rfl
  | _ + 1, .letE _ _ _ => rfl
  | _ + 1, .lit _ => rfl
  | _ + 1, .proj _ _ _ => rfl

end Syntax

/-! ## Readings -/

section Readings

variable {M : Name → List Nat → V} {φ : Name → Nat} {σ : Nat → V}

/-- **Parallel substitution of free variables, on a telescope.** -/
theorem evalTele_substFvarsR {b D : Nat} {s : Nat → Expr}
    (hs : ∀ i, i < b → (s i).looseBVarsBounded 0 = true) :
    ∀ (n : Nat) (e : Expr) (ρ : Nat → V), (e.stripPis n).isSome = true →
      evalTele M φ σ n ρ (Expr.substFvars b D s e) =
        evalTele M φ (substFvarsVal M φ b D s σ) n ρ e
  | 0, _, _, _ => rfl
  | n + 1, .forallE A B, ρ, h => by
    simp only [Expr.stripPis, Option.isSome_map] at h
    simp only [Expr.substFvars, evalTele]
    rw [eval_substFvars hs]
    congr 1; funext a
    exact evalTele_substFvarsR hs n B _ h
  | _ + 1, .bvar _, _, h | _ + 1, .fvar _ _, _, h | _ + 1, .sort _, _, h
  | _ + 1, .const _ _, _, h | _ + 1, .app _ _, _, h | _ + 1, .lam _ _, _, h
  | _ + 1, .letE _ _ _, _, h | _ + 1, .lit _, _, h | _ + 1, .proj _ _ _, _, h => by
    simp [Expr.stripPis] at h

/-- **Level instantiation, positionally, on a telescope.** -/
theorem evalTele_instLevels_assignR {ps : List Name} {us : List Level} (hlen : us.length = ps.length) :
    ∀ (n : Nat) (e : Expr) (ρ : Nat → V), e.allLevelParamsDefined ps = true →
      evalTele M φ σ n ρ (e.instantiateLevelParams ps us) =
        evalTele M (Level.assign ps (us.map (Level.eval φ))) σ n ρ e
  | 0, _, _, _ => rfl
  | n + 1, .forallE A B, ρ, h => by
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
    simp only [Expr.instantiateLevelParams, evalTele]
    rw [eval_instLevels_assign hlen h.1]
    congr 1; funext a
    exact evalTele_instLevels_assignR hlen n B _ h.2
  | n + 1, .bvar _, ρ, _ | n + 1, .fvar _ _, ρ, _ | n + 1, .sort _, ρ, _
  | n + 1, .const _ _, ρ, _ | n + 1, .app _ _, ρ, _ | n + 1, .lam _ _, ρ, _
  | n + 1, .letE _ _ _, ρ, _ | n + 1, .lit _, ρ, _ | n + 1, .proj _ _ _, ρ, _ => by
    simp only [Expr.instantiateLevelParams, evalTele]
    congr 1; funext _
    exact evalTele_instLevels_assignR hlen n (.bvar 0) ρ rfl

end Readings

/-! ## A container frame at a recorded block -/

/-- **A container frame at a recorded block holding its head** (the premises of `FrameReadS`
the reading uses). -/
structure FrameAtS {env : Env} (m : EnvModelS V env) (ctx : NestCtx) (prog : List NestHole)
    (us : List Level) (ds : List Expr) (grp : List (Name × Expr)) (D : LfpDatumS V) : Prop where
  cov : ContCoverS m ctx
  hD : D ∈ m.lfpBlocks
  head : ∃ mm, mm < D.k ∧ D.member mm = (grp.headD default).1
  hul : us.length = D.lps.length
  hlenP : ds.length = D.nP
  key : KeyArgsOkS ds (ctx.hiAt prog.length)
  nodup : (grp.map (·.1)).Nodup
  inst : ∀ p ∈ grp, ∃ nI, ConLeche.nestInstType (m := CheckM) ctx (pureOps .verified) env
    (ctx.hiAt prog.length) ⟨p.1, us, ds⟩ = .ok (nI, p.2)
  mates : grp.map (·.1) = (grp.headD default).1 :: ConLeche.nestFrameMates ctx (grp.headD default).1
  keyty : ∀ p ∈ grp, ConLeche.familyKeyCheck (pureOps .verified) env ctx.find?
    (ctx.hiAt prog.length) p.1 us ds = .ok ()

namespace FrameAtS

variable {env : Env} {m : EnvModelS V env} {ctx : NestCtx} {prog : List NestHole}
  {us : List Level} {ds : List Expr} {grp : List (Name × Expr)} {D : LfpDatumS V}

theorem kN (F : FrameAtS m ctx prog us ds grp D) : D.names.length = D.k :=
  (m.lfp_ok D F.hD).2.2.2.1.1

theorem member_get (F : FrameAtS m ctx prog us ds grp D) {c : Nat} (hc : c < D.k) :
    D.member c = D.names[c]'(by rw [F.kN]; exact hc) := by
  unfold LfpDatumS.member
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [F.kN]; exact hc),
    Option.getD_some]

theorem member_mem (F : FrameAtS m ctx prog us ds grp D) {c : Nat} (hc : c < D.k) :
    D.member c ∈ D.names := by
  rw [F.member_get hc]; exact List.getElem_mem _

theorem idxOf_member (F : FrameAtS m ctx prog us ds grp D) {c : Nat} (hc : c < D.k) :
    D.names.idxOf (D.member c) = c := by
  rw [F.member_get hc]
  exact (F.cov.block D F.hD).nodup.idxOf_getElem c (by rw [F.kN]; exact hc)

/-- **The frame's group is the recorded block.** -/
theorem grp_iff (F : FrameAtS m ctx prog us ds grp D) (n : Name) :
    n ∈ grp.map (·.1) ↔ n ∈ D.names := by
  obtain ⟨mm, hmm, hhd⟩ := F.head
  have hblk : ConLeche.nestBlockOf ctx (grp.headD default).1 = D.names := by
    obtain ⟨-, ⟨hst, -⟩, -, -, -⟩ := m.lfp_ok D F.hD
    obtain ⟨cv, caps, hf⟩ := hst mm hmm
    unfold ConLeche.nestBlockOf
    rw [← hhd, F.cov.find, hf]
    exact (F.cov.block D F.hD).all mm hmm cv caps hf
  have hmem : (grp.headD default).1 ∈ D.names := by rw [← hhd]; exact F.member_mem hmm
  rw [F.mates]
  constructor
  · intro h
    rcases List.mem_cons.mp h with rfl | h
    · exact hmem
    · have := (ConLeche.mem_nestFrameMates h).1
      rwa [hblk] at this
  · intro h
    by_cases hn : n = (grp.headD default).1
    · exact hn ▸ List.mem_cons_self
    · refine List.mem_cons_of_mem _ ?_
      simp only [ConLeche.nestFrameMates, List.mem_filter, List.mem_eraseDups, bne_iff_ne, ne_eq]
      exact ⟨by rw [hblk]; exact h, hn⟩

/-- A group member's position in the recorded block. -/
theorem grp_member (F : FrameAtS m ctx prog us ds grp D) {i : Nat} (hi : i < grp.length) :
    D.names.idxOf grp[i].1 < D.k ∧ D.member (D.names.idxOf grp[i].1) = grp[i].1 := by
  have hm : grp[i].1 ∈ D.names :=
    (F.grp_iff _).mp (List.mem_map.mpr ⟨_, List.getElem_mem hi, rfl⟩)
  have hlt := List.idxOf_lt_length_of_mem hm
  refine ⟨by rw [← F.kN]; exact hlt, ?_⟩
  rw [F.member_get (by rw [← F.kN]; exact hlt)]
  exact List.getElem_idxOf hlt

/-- **Member `c`'s place in the group.** -/
@[expose] def gidx (grp : List (Name × Expr)) (D : LfpDatumS V) (c : Nat) : Nat :=
  (grp.map (·.1)).idxOf (D.member c)

theorem gidx_lt (F : FrameAtS m ctx prog us ds grp D) {c : Nat} (hc : c < D.k) :
    gidx grp D c < grp.length := by
  have := List.idxOf_lt_length_of_mem ((F.grp_iff _).mpr (F.member_mem hc))
  simpa [gidx] using this

theorem gidx_get (F : FrameAtS m ctx prog us ds grp D) {c : Nat} (hc : c < D.k) :
    (grp[gidx grp D c]'(F.gidx_lt hc)).1 = D.member c := by
  have := List.getElem_idxOf (xs := grp.map (·.1)) (x := D.member c)
    (by rw [List.length_map]; exact F.gidx_lt hc)
  rw [List.getElem_map] at this
  exact this

theorem gidx_member (F : FrameAtS m ctx prog us ds grp D) {i : Nat} (hi : i < grp.length) :
    gidx grp D (D.names.idxOf grp[i].1) = i := by
  unfold gidx
  rw [(F.grp_member hi).2]
  have := F.nodup.idxOf_getElem i (by rw [List.length_map]; exact hi)
  rw [List.getElem_map] at this
  exact this

theorem member_gidx (F : FrameAtS m ctx prog us ds grp D) {c : Nat} (hc : c < D.k) :
    D.names.idxOf (grp[gidx grp D c]'(F.gidx_lt hc)).1 = c := by
  rw [F.gidx_get hc, F.idxOf_member hc]

end FrameAtS

/-! ## The group's holes -/

section Holes

variable {env : Env} {m : EnvModelS V env} {ctx : NestCtx} {prog : List NestHole}
  {us : List Level} {ds : List Expr} {grp : List (Name × Expr)} {D : LfpDatumS V}

/-- **The group's members** in the recorded block, by group position. -/
@[expose] def grpMms (D : LfpDatumS V) (grp : List (Name × Expr)) : List Nat :=
  grp.map fun p => D.names.idxOf p.1

/-- **A group member's hole type**, read (`keyInstS` at the member). -/
theorem FrameAtS.keyInst (F : FrameAtS m ctx prog us ds grp D) (hoff : OffBase env m.M) {i : Nat}
    (hi : i < grp.length) :
    let c := D.names.idxOf grp[i].1
    grp[i].2.looseBVarsBounded 0 = true ∧ Expr.WScoped (ctx.hiAt prog.length) grp[i].2 ∧
    (∀ l ∈ grp[i].2.fvarLeaves, ∃ x ∈ ds, l ∈ x.fvarLeaves) ∧
    grp[i].2.piBinders.1.length = D.nIdx c ∧ SortTele (D.nIdx c) grp[i].2 ∧
    (∃ s, piBody (D.nIdx c) grp[i].2 = .sort s ∧ Level.isEquiv s ctx.sort = some true) ∧
    grp[i].2.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = false ∧
    ∀ (φ : Name → Nat) (σ : Nat → V), (∀ x ∈ ds, FvarsOk m.M φ σ x ∧ WellDenoted m.M φ σ ρ₀ x) →
      WellDenoted m.M φ σ ρ₀ grp[i].2 ∧
      (FitsS (D.params (keyLvS D φ us)) (keyValsS m.M φ ds σ) →
        eval m.M φ σ ρ₀ grp[i].2 = piTele (D.ids c (keyLvS D φ us) (keyValsS m.M φ ds σ))
          fun _ => (univ (D.w (keyLvS D φ us)) : V)) := by
  intro c
  obtain ⟨hc, hmc⟩ := F.grp_member hi
  obtain ⟨nI, hnI⟩ := F.inst _ (List.getElem_mem hi)
  have hkey := F.keyty _ (List.getElem_mem hi)
  rw [← hmc] at hnI hkey
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    keyInstS m hoff F.cov.find F.hD hc hnI hkey F.hul F.hlenP F.key
  exact ⟨h1, h2, h3, SortTele.piBinders _ _ h5, h5, h6, h7, h8⟩

/-- **The frame's hole values sit in the group's hole types** at a frame placing and grading the
key's parameters and fitting the block's. -/
theorem FrameAtS.holeVal_mem (F : FrameAtS m ctx prog us ds grp D) (hoff : OffBase env m.M)
    {φ : Name → Nat} {σ₀ : Nat → V} (hσ : ∀ x ∈ ds, FvarsOk m.M φ σ₀ x ∧ WellDenoted m.M φ σ₀ ρ₀ x)
    (hfit : FitsS (D.params (keyLvS D φ us)) (keyValsS m.M φ ds σ₀)) {Y : Nat → V}
    (hY : InTupleSpace (D.w (keyLvS D φ us)) D.N (D.idx (keyLvS D φ us) (keyValsS m.M φ ds σ₀)) Y)
    {i : Nat} (hi : i < grp.length) :
    D.holeVal (keyLvS D φ us) (keyValsS m.M φ ds σ₀) Y (D.names.idxOf grp[i].1) ∈ˢ
        eval m.M φ σ₀ ρ₀ grp[i].2 ∧ WellDenotedTy m.M φ σ₀ ρ₀ grp[i].2 := by
  obtain ⟨-, -, -, -, -, -, -, hsem⟩ := F.keyInst hoff hi
  obtain ⟨hwd, heq⟩ := hsem φ σ₀ hσ
  rw [heq hfit]
  have hkN : D.k ≤ D.N := (m.lfp_ok D F.hD).1.kN
  exact ⟨LfpDatumS.holeVal_mem hkN hY.toU (F.grp_member hi).1,
    hwd, by rw [heq hfit]; exact IsTy_piTele_univ _ _⟩

end Holes

/-! ## The frame's walk: its relation and its crests -/

section Walk

variable {env : Env} {m : EnvModelS V env} {ctx : NestCtx} {prog : List NestHole}
  {us : List Level} {ds : List Expr} {grp : List (Name × Expr)} {D : LfpDatumS V}

/-- **The frame's hole values**: the group's at a tuple of the container's space, at the key's
values. -/
@[expose] noncomputable def frHv (m : EnvModelS V env) (φ : Name → Nat) (us : List Level)
    (ds : List Expr) (grp : List (Name × Expr)) (D : LfpDatumS V) :
    (Nat → V) → List V → Prop :=
  grpHvS D (keyLvS D φ us) (keyValsS m.M φ ds) (grpMms D grp)

/-- **The frame's relation**: the enclosing one at its pairs fitting the block, extended by the
group's hole values. -/
@[expose] def frRel (m : EnvModelS V env) (φ : Name → Nat) (ctx : NestCtx) (prog : List NestHole)
    (us : List Level) (ds : List Expr) (grp : List (Name × Expr)) (D : LfpDatumS V)
    (R₀ : FrameRelS V) : FrameRelS V :=
  frameRelAS (fitRelS D (keyLvS D φ us) (keyValsS m.M φ ds) R₀) (ctx.hiAt prog.length)
    (frHv m φ us ds grp D)

/-- **The frame's frames.** -/
@[expose] def frDom (m : EnvModelS V env) (φ : Name → Nat) (ctx : NestCtx) (prog : List NestHole)
    (us : List Level) (ds : List Expr) (grp : List (Name × Expr)) (D : LfpDatumS V)
    (R₀ : FrameRelS V) : (Nat → V) → Prop :=
  frameDomS (fitRelS D (keyLvS D φ us) (keyValsS m.M φ ds) R₀) (ctx.hiAt prog.length)
    (frHv m φ us ds grp D)

theorem grpNews_length' (us : List Level) (ds : List Expr) (hi : Nat) (grp : List (Name × Expr)) :
    (ConLeche.grpNews us ds hi grp).length = grp.length := by
  simp [ConLeche.grpNews]

theorem hiAt_frame' (ctx : NestCtx) (prog : List NestHole) (us : List Level) (ds : List Expr)
    (grp : List (Name × Expr)) :
    ctx.hiAt ((ConLeche.grpNews us ds (ctx.hiAt prog.length) grp).reverse ++ prog).length =
      ctx.hiAt prog.length + grp.length := by
  rw [hiAt_frame, grpNews_length']

/-- **The frame relation is a hole relation of the frame's walk** (the old `frameRelA_holeRelA`),
where the block lives at the walk's level above `Prop`. -/
theorem FrameAtS.holeRel (F : FrameAtS m ctx prog us ds grp D) (hoff : OffBase env m.M)
    {φ : Name → Nat} {w : Nat} {P₀ : (Nat → V) → Prop} {R₀ : FrameRelS V}
    (hR₀ : HoleRelAS w ctx prog P₀ R₀) (hW : w ≠ 0 → D.w (keyLvS D φ us) = w) :
    HoleRelAS w ctx ((ConLeche.grpNews us ds (ctx.hiAt prog.length) grp).reverse ++ prog)
      (frDom m φ ctx prog us ds grp D R₀) (frRel m φ ctx prog us ds grp D R₀) := by
  have hkN : D.k ≤ D.N := (m.lfp_ok D F.hD).1.kN
  refine frameRelAS_holeRelAS (hR₀.restrict (KeyFitS D (keyLvS D φ us) (keyValsS m.M φ ds)))
    (grpHvS_length (by simp [grpMms, grpNews_length'])) fun hw => grpHvS_ptFree hkN
      (fun _ _ _ => hW hw) (fun t hk ht => ?_) hw
  have htl : t < grp.length := by
    have := (List.getElem?_eq_some_iff.mp ht).1
    rwa [grpNews_length'] at this
  simp only [ConLeche.grpNews, List.getElem?_map, List.getElem?_eq_getElem htl, Option.map_some,
    Option.some.injEq] at ht
  subst ht
  have hmm : (grpMms D grp).getD t 0 = D.names.idxOf grp[t].1 := by
    simp [grpMms, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htl]
  rw [hmm]
  exact ⟨by simpa [grpMms] using htl, (F.grp_member htl).1, (F.keyInst hoff htl).2.2.2.1⟩

/-- A crest at a key is bvar-closed where the stored type, the key's parameters and the holes
are (`AccSyn.looseBVarsBounded_nestCrest` at closed parameters). -/
theorem looseBVarsBounded_nestCrestR {names : List Name} {us : List Level}
    {ds holes : List Expr} {cty crest : Expr} (hb : cty.looseBVarsBounded 0 = true)
    (hds : ∀ x ∈ ds ++ holes, x.looseBVarsBounded 0 = true)
    (h : ConLeche.nestCrest names us ds holes cty = some crest) :
    crest.looseBVarsBounded 0 = true := by
  unfold ConLeche.nestCrest at h
  obtain ⟨A, hA, rfl⟩ := Option.map_eq_some_iff.mp h
  unfold ConLeche.nestCanonCrest at hA
  obtain ⟨e0, he, rfl⟩ := Option.map_eq_some_iff.mp hA
  refine ConLeche.looseBVarsBounded_replaceFVars (fun i r hr => ?_) _ 0
    (ConLeche.Expr.looseBVarsBounded_replaceApps (fun c us' r hr => ?_) _ 0
      (ConLeche.looseBVarsBounded_instPisWith (fun x hx => ?_) hb he))
  · unfold ConLeche.nestKeyMap at hr
    split at hr
    · exact hds r (List.mem_append_left _ (List.mem_of_getElem? hr))
    · exact hds r (List.mem_append_right _ (List.mem_of_getElem? hr))
  · obtain ⟨m, -, -, -, rfl⟩ := ConLeche.nestCanonSub_some hr
    rfl
  · simp only [ConLeche.nestPhs, List.mem_map, List.mem_range] at hx
    obtain ⟨i, -, rfl⟩ := hx
    rfl

theorem mem_grpHoles {hi : Nat} {grp : List (Name × Expr)} {a : Expr}
    (h : a ∈ ConLeche.grpHoles hi grp) :
    ∃ i, ∃ hi' : i < grp.length, a = .fvar (hi + i) grp[i].2 := by
  unfold ConLeche.grpHoles at h
  obtain ⟨i, hi', rfl⟩ := List.mem_mapIdx.mp h
  exact ⟨i, hi', rfl⟩

/-- **A walked crest of the frame is framed and a placed, graded type at the frame's frames**
(the `ctors` judgment's premise; the old `crest_frameT`): its leaves are the key's parameters' and
the holes' (`fvarLeaves_nestCrest`), the holes sit in their hole types (`holeVal_mem`), and the
`ctors` rule inferred a sort for it (`sortRowAtF`). -/
theorem FrameAtS.crestDom (F : FrameAtS m ctx prog us ds grp D) (hoff : OffBase env m.M)
    {φ : Name → Nat} {w : Nat} {P₀ : (Nat → V) → Prop} {R₀ : FrameRelS V}
    (hR₀ : HoleRelAS w ctx prog P₀ R₀)
    (hgr : ∀ σ, P₀ σ → ∀ x ∈ ds, FvarsOk m.M φ σ x ∧ WellDenoted m.M φ σ ρ₀ x)
    {cty crest ty : Expr} {u : Level} (hcl : cty.hasFvar = false)
    (hbcl : cty.looseBVarsBounded 0 = true)
    (hcr : ConLeche.nestCrest (grp.map (·.1)) us ds (ConLeche.grpHoles (ctx.hiAt prog.length) grp)
      cty = some crest)
    (hty : (pureOps .verified).inferType env (ctx.hiAt prog.length + grp.length) crest = .ok ty)
    (hsort : (pureOps .verified).ensureSort env (ctx.hiAt prog.length + grp.length) ty = .ok u) :
    Frame (ctx.hiAt prog.length + grp.length) crest ∧
      FrameDomS m.M φ (frDom m φ ctx prog us ds grp D R₀) crest := by
  have hlen : (grp.map (·.1)).length ≤ (ConLeche.grpHoles (ctx.hiAt prog.length) grp).length := by
    simp [ConLeche.grpHoles]
  have hleaves := ConLeche.fvarLeaves_nestCrest hcl hlen hcr
  -- the holes' facts
  have hhole : ∀ a ∈ ConLeche.grpHoles (ctx.hiAt prog.length) grp,
      Expr.WScoped (ctx.hiAt prog.length + grp.length) a ∧ a.looseBVarsBounded 0 = true := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := mem_grpHoles ha
    obtain ⟨-, hW, -⟩ := F.keyInst hoff hi
    refine ⟨?_, rfl⟩
    simp only [Expr.WScoped]
    exact ⟨by omega, hW.mono (by omega)⟩
  have hfr : Frame (ctx.hiAt prog.length + grp.length) crest := by
    refine ⟨ConLeche.WScoped_nestCrest hcl hlen (fun a ha => ?_) hcr,
      looseBVarsBounded_nestCrestR hbcl (fun a ha => ?_) hcr, fun l hl => ?_⟩
    · rcases List.mem_append.mp ha with ha | ha
      · exact (F.key a ha).2.1.mono (by omega)
      · exact (hhole a ha).1
    · rcases List.mem_append.mp ha with ha | ha
      · exact (F.key a ha).1
      · exact (hhole a ha).2
    · obtain ⟨a, ha, hla⟩ := hleaves l hl
      rcases List.mem_append.mp ha with ha | ha
      · exact (F.key a ha).2.2 l hla
      · obtain ⟨i, hi, rfl⟩ := mem_grpHoles ha
        obtain ⟨hb, -, hlv, -⟩ := F.keyInst hoff hi
        simp only [Expr.fvarLeaves, List.mem_cons] at hla
        rcases hla with rfl | hla
        · exact hb
        · obtain ⟨x, hx, hlx⟩ := hlv l hla
          exact (F.key x hx).2.2 l hlx
  refine ⟨hfr, ?_⟩
  rintro _ ⟨σ₀, σ₀', vs, hr, ⟨Y, hY, rfl⟩, rfl⟩
  have hσ := hgr σ₀ (hR₀.dom σ₀ σ₀' hr.1).1
  have hag : ∀ l, l < ctx.hiAt prog.length → σ₀ l =
      frameExt (ctx.hiAt prog.length) σ₀
        ((grpMms D grp).map (D.holeVal (keyLvS D φ us) (keyValsS m.M φ ds σ₀) Y)) l :=
    fun l hl => (frameExt_lt hl).symm
  have hds : ∀ x ∈ ds, FvarsOk m.M φ (frameExt (ctx.hiAt prog.length) σ₀
      ((grpMms D grp).map (D.holeVal (keyLvS D φ us) (keyValsS m.M φ ds σ₀) Y))) x :=
    fun x hx => FvarsOk.congr_σS hag (F.key x hx).2.1 (hσ x hx).1
  have hσc : FvarsOk m.M φ (frameExt (ctx.hiAt prog.length) σ₀
      ((grpMms D grp).map (D.holeVal (keyLvS D φ us) (keyValsS m.M φ ds σ₀) Y))) crest := by
    intro l hl
    obtain ⟨a, ha, hla⟩ := hleaves l hl
    rcases List.mem_append.mp ha with ha | ha
    · exact hds a ha l hla
    · obtain ⟨i, hi, rfl⟩ := mem_grpHoles ha
      obtain ⟨-, hW, hlv, -⟩ := F.keyInst hoff hi
      simp only [Expr.fvarLeaves, List.mem_cons] at hla
      rcases hla with rfl | hla
      · obtain ⟨hmem, hwd, hTy⟩ := F.holeVal_mem hoff hσ hr.2.1 hY hi
        have hfb := hW.fvarsBelow
        refine ⟨?_, ?_, ?_⟩
        · rw [frameExt_ge (by omega), show ctx.hiAt prog.length + i - ctx.hiAt prog.length = i by
            omega, ← eval_congr_σ hag _ hfb]
          simpa [grpMms, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using hmem
        · exact (WD_congr_σ hag _ hfb).mp hwd
        · rw [← eval_congr_σ hag _ hfb]; exact hTy
      · obtain ⟨x, hx, hlx⟩ := hlv l hla
        exact hds x hx l hlx
  obtain ⟨hwd, hmem⟩ := sortRowAtF (harvestClaims m hoff φ) m.wf hty hsort hfr _ hσc
  exact ⟨hσc, hwd, IsTy_of_mem_univ hmem⟩

end Walk

/-! ## A walked crest, read -/

section CrestRead

variable {env : Env} {m : EnvModelS V env} {ctx : NestCtx} {prog : List NestHole}
  {us : List Level} {ds : List Expr} {grp : List (Name × Expr)} {D : LfpDatumS V}

theorem stripPis_substFvars_isSome {b D : Nat} {s : Nat → Expr} :
    ∀ (n : Nat) (e : Expr), (e.stripPis n).isSome = true →
      ((Expr.substFvars b D s e).stripPis n).isSome = true
  | 0, _, _ => by simp [Expr.stripPis]
  | n + 1, .forallE _ B, h => by
    simp only [Expr.stripPis, Option.isSome_map] at h
    simp only [Expr.substFvars, Expr.stripPis, Option.isSome_map]
    exact stripPis_substFvars_isSome n B h
  | _ + 1, .bvar _, h | _ + 1, .fvar _ _, h | _ + 1, .sort _, h
  | _ + 1, .const _ _, h | _ + 1, .app _ _, h | _ + 1, .lam _ _, h
  | _ + 1, .letE _ _ _, h | _ + 1, .lit _, h | _ + 1, .proj _ _ _, h => by
    simp [Expr.stripPis] at h

theorem mkAppN_args_of {P : Expr → Prop} (happ : ∀ f a, P (.app f a) → P f ∧ P a) :
    ∀ (as : List Expr) (h : Expr), P (Expr.mkAppN h as) → ∀ a ∈ as, P a
  | [], _, _, _, ha => nomatch ha
  | a :: as, h, hp, x, hx => by
    have := mkAppN_args_of happ as (.app h a) hp
    rcases List.mem_cons.mp hx with rfl | hx
    · have hh : P (Expr.mkAppN (.app h x) as) := hp
      exact (happ h x (mkAppN_head as _ hh)).2
    · exact this x hx
where
  mkAppN_head : ∀ (as : List Expr) (h : Expr), P (Expr.mkAppN h as) → P h
    | [], _, hp => hp
    | a :: as, h, hp => (happ h a (mkAppN_head as (.app h a) hp)).1

/-- **The substitution a frame reads its constructors at** (`Expr.frameCrest_eq`): the canonical
parameters by the key's, each canonical hole by its member's frame hole. -/
@[expose] def frSub (D : LfpDatumS V) (hi : Nat) (grp : List (Name × Expr)) (ds : List Expr) :
    Nat → Expr :=
  fun q => if q < D.nP then ds.getD q default else
    (ConLeche.grpHoles hi grp).getD ((grp.map (·.1)).idxOf (D.names.getD (q - D.nP) .anonymous))
      default

/-- **The frame's frame**: the enclosing frame, then the group's hole values at a tuple. -/
@[expose] noncomputable def frFrame (m : EnvModelS V env) (φ : Name → Nat) (us : List Level)
    (ds : List Expr) (grp : List (Name × Expr)) (D : LfpDatumS V) (hi : Nat) (σ₀ Y : Nat → V) :
    Nat → V :=
  frameExt hi σ₀ ((grpMms D grp).map (D.holeVal (keyLvS D φ us) (keyValsS m.M φ ds σ₀) Y))

theorem FrameAtS.frSub_par (F : FrameAtS m ctx prog us ds grp D) {q : Nat} (hq : q < D.nP) :
    frSub D (ctx.hiAt prog.length) grp ds q = ds[q]'(by rw [F.hlenP]; exact hq) := by
  unfold frSub
  rw [ite_eq_left hq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [F.hlenP]; exact hq),
    Option.getD_some]

theorem FrameAtS.frSub_hole (F : FrameAtS m ctx prog us ds grp D) {c : Nat} (hc : c < D.k) :
    frSub D (ctx.hiAt prog.length) grp ds (D.nP + c) =
      .fvar (ctx.hiAt prog.length + gidx grp D c) (grp[gidx grp D c]'(F.gidx_lt hc)).2 := by
  unfold frSub
  rw [ite_eq_right (by omega), show D.nP + c - D.nP = c by omega]
  show (ConLeche.grpHoles (ctx.hiAt prog.length) grp).getD (gidx grp D c) default = _
  simp [ConLeche.grpHoles, List.getD_eq_getElem?_getD, F.gidx_lt hc]

theorem FrameAtS.frSub_closed (F : FrameAtS m ctx prog us ds grp D) :
    ∀ i, i < D.nP + D.k → (frSub D (ctx.hiAt prog.length) grp ds i).looseBVarsBounded 0 = true := by
  intro i hi
  by_cases hp : i < D.nP
  · rw [F.frSub_par hp]; exact (F.key _ (List.getElem_mem _)).1
  · obtain ⟨c, rfl⟩ : ∃ c, i = D.nP + c := ⟨i - D.nP, by omega⟩
    rw [F.frSub_hole (by omega)]; rfl

/-- **The substituted variables read, at the frame's frame, as the recorded crest's frame**: the
key's values, then the holes of the tuple. -/
theorem FrameAtS.frSub_val (F : FrameAtS m ctx prog us ds grp D) {φ : Name → Nat}
    (σ₀ Y : Nat → V) {l : Nat} (hl : l < D.nP + D.k) :
    substFvarsVal m.M φ (D.nP + D.k) (D.nP + D.k) (frSub D (ctx.hiAt prog.length) grp ds)
        (frFrame m φ us ds grp D (ctx.hiAt prog.length) σ₀ Y) l =
      crestVal (keyValsS m.M φ ds σ₀) (D.holes (keyLvS D φ us) (keyValsS m.M φ ds σ₀) Y) l := by
  unfold substFvarsVal
  rw [ite_eq_left hl]
  unfold crestVal
  have hkl : (keyValsS m.M φ ds σ₀).length = D.nP := by simp [keyValsS, F.hlenP]
  by_cases hp : l < D.nP
  · have hlt : l < ds.length := by rw [F.hlenP]; exact hp
    rw [F.frSub_par hp, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
    simp only [keyValsS, List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some,
      Option.getD_some]
    exact eval_congr_σ (fun l' hl' => frameExt_lt hl') ρ₀
      (F.key _ (List.getElem_mem hlt)).2.1.fvarsBelow
  · obtain ⟨c, rfl⟩ : ∃ c, l = D.nP + c := ⟨l - D.nP, by omega⟩
    have hc : c < D.k := by omega
    have hg := F.gidx_lt hc
    rw [F.frSub_hole hc, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hkl,
      show D.nP + c - D.nP = c by omega, ← List.getD_eq_getElem?_getD, eval_fvar,
      LfpDatumS.holes_getD hc]
    unfold frFrame
    rw [frameExt_ge (by omega), show ctx.hiAt prog.length + gidx grp D c -
      ctx.hiAt prog.length = gidx grp D c by omega]
    simp only [grpMms, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hg,
      Option.map_some, Option.getD_some]
    rw [F.member_gidx hc]

/-- **A walked crest of the frame, read** (the old `crest_read`, `frameCrest_read`): the recorded
canonical crest substituted (`Expr.frameCrest_eq`); at the frame's frame of a fitting enclosing
frame and a tuple of the space its telescope is the recorded fields at the key's values and the
tuple's holes, and its body is member `g`'s frame hole applied to arguments reading as the
recorded result indices. -/
theorem FrameAtS.crestRead (F : FrameAtS m ctx prog us ds grp D) (φ : Name → Nat) {g j : Nat}
    (hg : g < D.k) (hj : j < D.nctors g) {cv : ConstantVal} {nF : Nat} {iT : Name}
    (hfc : env.find? (D.ctorName g j) = some (.ctorInfo cv D.nP nF iT)) {crest : Expr}
    (hcr : ConLeche.nestCrest (grp.map (·.1)) us ds (ConLeche.grpHoles (ctx.hiAt prog.length) grp)
      (cv.type.instantiateLevelParams cv.levelParams us) = some crest) :
    nF = D.nF g j ∧ (crest.stripPis nF).isSome = true ∧
    (∃ (ty : Expr) (argsC : List Expr),
      piBody nF crest = Expr.mkAppN (.fvar (ctx.hiAt prog.length + gidx grp D g) ty) argsC ∧
      ∀ (σ₀ Y : Nat → V) (fs : List V),
        FitsS (D.params (keyLvS D φ us)) (keyValsS m.M φ ds σ₀) →
        D.resIdx (keyLvS D φ us) g j (keyValsS m.M φ ds σ₀)
            (D.holes (keyLvS D φ us) (keyValsS m.M φ ds σ₀) Y) fs =
          argsC.map (eval m.M φ (frFrame m φ us ds grp D (ctx.hiAt prog.length) σ₀ Y)
            (pushList fs ρ₀))) ∧
    ∀ σ₀ Y : Nat → V, FitsS (D.params (keyLvS D φ us)) (keyValsS m.M φ ds σ₀) →
      InTupleSpace (D.w (keyLvS D φ us)) D.N (D.idx (keyLvS D φ us) (keyValsS m.M φ ds σ₀)) Y →
      TeleEq (D.fields (keyLvS D φ us) g j (keyValsS m.M φ ds σ₀)
          (D.holes (keyLvS D φ us) (keyValsS m.M φ ds σ₀) Y))
        (evalTele m.M φ (frFrame m φ us ds grp D (ctx.hiAt prog.length) σ₀ Y) (D.nF g j) ρ₀
          crest) := by
  obtain ⟨hcl, -, -, ⟨-, hrdC⟩, -⟩ := m.lfp_ok D F.hD
  obtain ⟨cv', iT', hf', hcf, hlps, -, A, hA, hocc, hsA, ⟨ty, args, hbody, hres⟩, hrdA⟩ :=
    hrdC g hg j hj
  rw [hfc] at hf'
  simp only [Option.some.injEq, ConstantInfo.ctorInfo.injEq] at hf'
  obtain ⟨rfl, -, rfl, rfl⟩ := hf'
  have hwc := m.wf.consts _ (ConLeche.Env.find?_mem hfc)
  have hAl : A.allLevelParamsDefined D.lps = true :=
    nestCanonCrest_allLevelParamsDefinedR (by rw [← hlps]; exact hwc.2.1) hA
  have hAfb : Expr.fvarsBelow (D.nP + D.k) A := by
    refine (ConLeche.Expr.WScoped_of_leaves A fun l hl => ?_).fvarsBelow
    obtain ⟨i, hi, rfl⟩ := ConLeche.fvarLeaves_nestCanonCrest hcf hA l hl
    rw [F.kN] at hi
    exact ⟨hi, by simp [Expr.WScoped]⟩
  have hcr' := ConLeche.Expr.frameCrest_eq (names := D.names) (gnames := grp.map (·.1))
    (lps := D.lps) (n := D.nP) (us := us) (ds := ds)
    (holes := ConLeche.grpHoles (ctx.hiAt prog.length) grp) (b := D.nP + D.k) (D := D.nP + D.k)
    (s := frSub D (ctx.hiAt prog.length) grp ds) (by rw [F.kN])
    (map_param_substS ((F.cov.block D F.hD).lpsNodup g hg) F.hul) F.hlenP (fun c => F.grp_iff c)
    (fun i hi => by unfold frSub; rw [ite_eq_left hi])
    (fun mm _ => by unfold frSub; rw [ite_eq_right (by omega), Nat.add_sub_cancel_left])
    (by simp [ConLeche.grpHoles]) hcf hocc (by rw [← hlps]; exact hA)
  rw [hlps] at hcr
  rw [hcr'] at hcr
  obtain rfl := Option.some.inj hcr
  have hstI : ((A.instantiateLevelParams D.lps us).stripPis (D.nF g j)).isSome = true :=
    ConLeche.Expr.stripPis_instantiateLevelParams_isSome _ _ _ hsA
  have hkN : D.k ≤ D.N := hcl.kN
  refine ⟨rfl, stripPis_substFvars_isSome _ _ hstI, ⟨(grp[gidx grp D g]'(F.gidx_lt hg)).2,
    args.map fun a =>
    Expr.substFvars (D.nP + D.k) (D.nP + D.k) (frSub D (ctx.hiAt prog.length) grp ds)
      (a.instantiateLevelParams D.lps us), ?_, fun σ₀ Y fs hfit => ?_⟩, fun σ₀ Y hfit hY => ?_⟩
  · rw [piBody_substFvarsR _ _ hstI, piBody_instLevelsR, hbody, instLevels_mkAppN,
      substFvars_mkAppNS]
    simp only [Expr.instantiateLevelParams]
    rw [ConLeche.Expr.substFvars_fvar_lt (by omega), F.frSub_hole hg, List.map_map]
    rfl
  · have hal : ∀ a ∈ args, a.allLevelParamsDefined D.lps = true := by
      have := piBody_allLevelParamsDefined (D.nF g j) hAl
      rw [hbody] at this
      exact mkAppN_args_of (P := fun e => e.allLevelParamsDefined D.lps = true)
        (fun f a h => by simpa [Expr.allLevelParamsDefined] using h) args _ this
    have hafb : ∀ a ∈ args, Expr.fvarsBelow (D.nP + D.k) a := by
      have := RulesS.fvarsBelow_piBody (D.nF g j) hAfb
      rw [hbody] at this
      exact mkAppN_args_of (P := Expr.fvarsBelow (D.nP + D.k))
        (fun f a h => by simpa [Expr.fvarsBelow] using h) args _ this
    rw [hres _ _ _ fs hfit, List.map_map]
    refine List.map_congr_left fun a ha => ?_
    simp only [Function.comp]
    rw [eval_substFvars (fun i hi => F.frSub_closed i hi), eval_instLevels_assign F.hul (hal a ha)]
    exact (eval_congr_σ (fun l hl => F.frSub_val σ₀ Y hl) _ (hafb a ha)).symm
  · have hT := (hrdA (keyLvS D φ us) (keyValsS m.M φ ds σ₀)
      (D.holes (keyLvS D φ us) (keyValsS m.M φ ds σ₀) Y) hfit (by simp)
      (LfpDatumS.holes_mem hkN hY.toU)).1
    rw [evalTele_substFvarsR (fun i hi => F.frSub_closed i hi) _ _ _ hstI,
      evalTele_instLevels_assignR F.hul _ _ _ hAl,
      evalTele_congr_σO (fun l hl => F.frSub_val σ₀ Y hl) _ _ _ hAfb]
    exact hT.symm

end CrestRead

/-! ## A walked frame constructor's telescope, for the producer -/

section Walked

/-- **A walked telescope's normal form, opened** at any frames (`memberCtorD_open` off the
root): it opens at the base; every opened domain is erasure-equal to its field's output. -/
theorem teleD_open {env : Env} (henv : ConLeche.EnvWF env) {ctx : NestCtx}
    {prog : List NestHole} {nF : Nat} {crest cur : Expr} {ks : List NestFieldKind}
    {nds : List Expr} {ts : List PosTree} (hcl : crest.looseBVarsBounded 0 = true)
    (htele : PosD (pureOps .verified) env ctx
      (.tele prog (ctx.hiAt prog.length) nF 0 crest ks nds cur) ts) :
    ∃ (xs : List Expr) (rest : Expr),
      ConLeche.openPisAtFvars nF (closeTelescope nds (ctx.hiAt prog.length) cur)
        (ctx.hiAt prog.length) = some (xs, rest) ∧ ks.length = nF ∧ nds.length = nF ∧
      ∀ (i : Nat) (x : Expr), xs[i]? = some x → ∃ nd, nds[i]? = some nd ∧
        Expr.ErasedEq x.fvarTypeD nd := by
  obtain ⟨hkl, hnl, xs₀, hop₀, hall⟩ := ConLeche.posD_tele_open htele
  rw [Nat.add_zero] at hop₀
  obtain ⟨hcurcl, hxcl⟩ := ConLeche.Verify.openPisAtFvars_bounded nF hop₀ hcl
  have hxl₀ : xs₀.length = nF := ConLeche.Verify.openPisAtFvars_length nF hop₀
  have hndcl : ∀ p ∈ nds, p.looseBVarsBounded 0 = true := by
    intro p hp
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hp
    have hil : i < xs₀.length := by
      rw [hxl₀, ← hnl]; exact (List.getElem?_eq_some_iff.mp hi).1
    obtain ⟨k, nd, ts', -, hnd, hd, -⟩ := hall i _ (List.getElem?_eq_getElem hil)
    rw [hi] at hnd
    obtain rfl := Option.some.inj hnd
    exact (posD_field_out henv hd (hxcl _ (List.getElem_mem hil)) (by omega)).1
  obtain ⟨xs, rest, hop, hdoms⟩ := fields_open hcurcl hnl hndcl
  exact ⟨xs, rest, hop, hkl, hnl, hdoms⟩

set_option maxHeartbeats 400000 in
-- one walk's two transports and the U4 bookkeeping, in one proof (as `memberCtorAccS`)
/-- **A walked constructor's telescope, read for the producer** (`memberCtorAccS` at any frames,
from the `ctors` judgment's `CtorWalkedAS`): every field accessible as an OUTPUT telescope, the
bounds and the ordinary outputs reading only the parameters and the ordinary earlier fields
(`TMent`, U4), and the opened rest the walk's result. -/
theorem walkedCtorAccS {env : Env} (hwf : ConLeche.EnvWF env) {M : Name → List Nat → V}
    {φ : Name → Nat} {w : Nat} {ctx : NestCtx} {prog : List NestHole} {cnP kk nF : Nat}
    (hhi : ctx.hiAt prog.length = cnP + kk) (hcP : ctx.nP = cnP)
    {crest cur : Expr} {ks : List NestFieldKind} {nds : List Expr} {ts : List PosTree}
    (htele : PosD (pureOps .verified) env ctx
      (.tele prog (ctx.hiAt prog.length) nF 0 crest ks nds cur) ts)
    (hU4 : ((List.range nF).any fun i => ks.getD i .ordinary != .ordinary &&
      ConLeche.structUsedLater (closeTelescope nds (ctx.hiAt prog.length) cur) 0 i) = false)
    (hfr : Frame (cnP + kk) crest) {P : (Nat → V) → Prop} {R : FrameRelS V}
    (hdom : ∀ σ σ', R σ σ' → P σ ∧ P σ')
    (hPi : PiAccThenS M φ w ctx prog (ResultAtS ctx prog (ctx.hiAt prog.length + nF) cur) nF
      (ctx.hiAt prog.length) nds R crest)
    (hOut : OutTeleS M φ ctx prog ks nds (ctx.hiAt prog.length) P crest)
    (hsm : ∀ m, m < nF → ∀ σ σ₀, underTeleF (fun l => evalF M φ (openDomE crest (cnP + kk) l))
      (cnP + kk) 0 m R σ σ₀ → SmallAtS w (evalF M φ (openDomE crest (cnP + kk) m) σ)) :
    ∃ Af : Nat → (Nat → V) → V, nds.length = nF ∧ ks.length = nF ∧
      TeleAccF w Af (HoleQS ctx prog) (fun l => evalF M φ (nds.getD l default)) (cnP + kk) 0 nF
        R ∧
      (∀ l, InvOnF (TMent cnP kk (ordOf ks) l) (Af l)) ∧
      (∀ l, ordOf ks l = true →
        InvOnF (TMent cnP kk (ordOf ks) l) (evalF M φ (nds.getD l default))) ∧
      openRestE crest (cnP + kk) nF = cur := by
  rw [hhi] at hPi hOut
  obtain ⟨Af, htA, hinv, hQf⟩ := teleAccF_of_piAccThenS
    (Qf := ResultAtS ctx prog (cnP + kk + nF) cur) crest (cnP + kk) nF 0 crest nds R
    (fun m => by simp) (fun m hm σ σ₀ hr => by simpa using hsm m hm σ σ₀ hr) (by simpa using hPi)
  obtain ⟨xs, rest, hop, hkl, hnl, hxs⟩ := teleD_open hwf hfr.2.1 htele
  rw [hhi] at hop hU4
  obtain ⟨htO, -⟩ := teleAccF_out (M := M) (φ := φ) (ctx := ctx) (prog := prog)
    (Af := Af) (Q := HoleQS ctx prog) (w := w) crest (cnP + kk) nds nF 0 crest ks nds P R
    (fun m => by simp) (fun m => by simp) hkl hdom (by simpa using hOut) htA
  obtain ⟨hcurE, -, hcurW⟩ := hQf
  have hcurE' : openRestE crest (cnP + kk) nF = cur := by simpa using hcurE
  have hget := OutTeleS.get hOut
  have hWN : Expr.WScoped (cnP + kk) (closeTelescope nds (cnP + kk) cur) := by
    refine ConLeche.closeTelescope_wscoped nds (cnP + kk) cur (fun i nd h => (hget i nd h).2.1) ?_
    rw [hnl]; exact hcurW
  have htm : ∀ i nd, nds[i]? = some nd → ∀ l, nd.nestOcc [] l (l + 1) = true →
      ¬ (cnP ≤ l ∧ l < cnP + kk) → TMent cnP kk (ordOf ks) i l := by
    intro i nd hnd l hl hnh
    by_cases hlp : l < cnP
    · exact Or.inl hlp
    have hi : i < nF := by rw [← hnl]; exact (List.getElem?_eq_some_iff.mp hnd).1
    obtain ⟨z, hz, rfl⟩ := leaf_of_nestOcc' hl
    have hzl := Expr.fvarLeaves_lt_of_wscoped (hget i nd hnd).2.1 z hz
    refine Or.inr ⟨by omega, hzl, ?_⟩
    cases ho : ordOf ks (z.1 - (cnP + kk)) with
    | true => rfl
    | false =>
      exfalso
      have hno : (ks.getD (z.1 - (cnP + kk)) .ordinary != .ordinary) = true := by
        simpa [ordOf] using ho
      have hU : ConLeche.structUsedLater (closeTelescope nds (cnP + kk) cur) 0
          (z.1 - (cnP + kk)) = false := by
        cases hu : ConLeche.structUsedLater (closeTelescope nds (cnP + kk) cur) 0
          (z.1 - (cnP + kk))
        · rfl
        · have := List.any_eq_false.mp hU4 (z.1 - (cnP + kk)) (List.mem_range.mpr (by omega))
          simp [hu, -List.getD_eq_getElem?_getD, hno] at this
      obtain ⟨x, hx⟩ : ∃ x, xs[i]? = some x :=
        ⟨_, List.getElem?_eq_getElem (by rw [ConLeche.Verify.openPisAtFvars_length nF hop]; omega)⟩
      have hfree := u4_nestOccAt hop hWN hU (by omega) (by omega) hx
      obtain ⟨nd', hnd', hE⟩ := hxs i x hx
      rw [hnd] at hnd'
      obtain rfl := Option.some.inj hnd'
      rw [erasedEq_nestOcc _ _ hE, show cnP + kk + (z.1 - (cnP + kk)) = z.1 by omega] at hfree
      rw [hfree] at hl
      exact Bool.false_ne_true hl
  classical
  refine ⟨fun l => if l < nF then Af l else fun _ => empty, hnl, hkl,
    TeleAccF.congrAf' 0 nF (fun l' _ hl' => by simp only [ite_eq_left (show l' < nF by omega)])
      htO, fun l => ?_, fun l hol => ?_, hcurE'⟩
  · by_cases hl : l < nF
    · simp only [ite_eq_left hl]
      obtain ⟨nd, hnd⟩ : ∃ nd, nds[l]? = some nd := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have h0 := hinv l nd hl hnd
      rw [Nat.zero_add] at h0
      refine h0.mono fun i hi => ?_
      rcases hi with ⟨hm, hh⟩ | hp
      · exact htm l nd hnd i hm (by rw [hcP, hhi] at hh; exact hh)
      · exact Or.inl (by rw [hcP] at hp; exact hp)
    · simp only [ite_eq_right hl]; exact InvOnF.const _ _
  · by_cases hl : l < nF
    · obtain ⟨nd, hnd⟩ : ∃ nd, nds[l]? = some nd := ⟨_, List.getElem?_eq_getElem (by omega)⟩
      have hord : ks[l]? = some .ordinary := by
        obtain ⟨kk', hkk⟩ : ∃ kk', ks[l]? = some kk' := ⟨_, List.getElem?_eq_getElem (by omega)⟩
        rw [hkk]
        have : (ks.getD l .ordinary != .ordinary) = false := by simpa [ordOf] using hol
        rw [List.getD_eq_getElem?_getD, hkk] at this
        simpa using this
      have hno := (hget l nd hnd).2.2 hord
      rw [hcP, hhi] at hno
      rw [List.getD_eq_getElem?_getD, hnd, Option.getD_some]
      intro σ σ' hag
      refine eval_congr_ment nd ρ₀ fun l' hl' => hag l' (htm l nd hnd l' hl' fun ⟨h1, h2⟩ => ?_)
      rw [nestOcc_of_ment h1 h2 nd hl'] at hno
      exact Bool.noConfusion hno
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      intro σ σ' _; rfl

end Walked

/-! ## The frames as constructor frames, the fields' sizes, N2 -/

section Frames

theorem TeleIn.of_teleEqR {w : Nat} : ∀ {n : Nat} {T T' : TeleS V n}, TeleEq T T' → TeleIn w T →
    TeleIn w T'
  | _, .nil, .nil, _, _ => trivial
  | _, .cons _ _, .cons _ _, h, hT => by
    obtain ⟨h1, h2⟩ := hT
    obtain ⟨rfl, hT⟩ := ConLeche.SetTheory.Tower.TeleEq_cons.mp h
    exact ⟨h1, fun a ha => TeleIn.of_teleEqR (hT a ha) (h2 a ha)⟩

/-- **A frame vanishing from `nP + k` on is a constructor frame** of its parameters and holes. -/
theorem eq_blockFrame {nP k : Nat} {τ : Nat → V} (h : ∀ l, nP + k ≤ l → τ l = empty) :
    τ = blockFrame nP k ((List.range nP).map τ) ((List.range k).map fun t => τ (nP + t)) [] := by
  funext l
  unfold blockFrame
  by_cases h1 : l < nP
  · simp [h1, List.getD_eq_getElem?_getD]
  · by_cases h2 : l < nP + k
    · simp only [h1, h2, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (show l - nP < k by omega), Option.map_some, Option.getD_some]
      congr 1; omega
    · simp only [h1, h2, ↓reduceIte]
      rw [h l (by omega)]; simp

/-- **The fields' domains are small under the fields** along a relation of constructor frames at
which the fields' telescope lies in the universe. -/
theorem small_underTeleF {w nP k : Nat} {Dom : Nat → (Nat → V) → V} :
    ∀ (m l : Nat) (R : FrameRelS V),
      (∀ τ τ', R τ τ' → ∃ (ps hs pre : List V), pre.length = l ∧ τ = blockFrame nP k ps hs pre ∧
        TeleIn w (teleOfDom (fun l pre hs => Dom l (blockFrame nP k ps hs pre)) hs l (m + 1) pre)) →
      ∀ σ σ', underTeleF Dom (nP + k) l m R σ σ' → Dom (l + m) σ ∈ˢ (univ w : V)
  | 0, l, R, hR, σ, σ', h => by
    obtain ⟨ps, hs, pre, -, rfl, hT⟩ := hR σ σ' h
    exact hT.1
  | m + 1, l, R, hR, σ, σ', h => by
    have := small_underTeleF (w := w) (Dom := Dom) m (l + 1) (R.underBoth (nP + k + l) (Dom l))
      ?_ σ σ' h
    · rwa [show l + 1 + m = l + (m + 1) by omega] at this
    rintro _ _ ⟨x, τ, τ', rfl, rfl, hr, hx, -⟩
    obtain ⟨ps, hs, pre, hl, rfl, hT⟩ := hR τ τ' hr
    refine ⟨ps, hs, pre ++ [x], by simp [hl], ?_, ?_⟩
    · rw [← hl, blockFrame_snoc]
    · exact hT.2 x hx

variable {env : Env} {m : EnvModelS V env} {ctx : NestCtx} {prog : List NestHole}
  {us : List Level} {ds : List Expr} {grp : List (Name × Expr)} {D : LfpDatumS V}

theorem frFrame_ge {φ : Name → Nat} {hi : Nat} {σ₀ Y : Nat → V} {l : Nat}
    (hl : hi + grp.length ≤ l) : frFrame m φ us ds grp D hi σ₀ Y l = empty := by
  unfold frFrame
  rw [frameExt_ge (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_none (by
    simp [grpMms]; omega)]
  rfl

/-- **N2**: at two enclosing frames agreeing off the holes, fitting the block, placing and grading
the key's parameters, a member's index telescopes at the two key values have one function space
over the universe (the instance type reads no hole, `keyInstS`). -/
theorem FrameAtS.n2 (F : FrameAtS m ctx prog us ds grp D) (hoff : OffBase env m.M)
    {φ : Name → Nat} {σ₀ σ₀' : Nat → V}
    (hag : ∀ l, ¬ (ctx.nP ≤ l ∧ l < ctx.hiAt prog.length) → σ₀ l = σ₀' l)
    (hσ : ∀ x ∈ ds, FvarsOk m.M φ σ₀ x ∧ WellDenoted m.M φ σ₀ ρ₀ x)
    (hσ' : ∀ x ∈ ds, FvarsOk m.M φ σ₀' x ∧ WellDenoted m.M φ σ₀' ρ₀ x)
    (hk : FitsS (D.params (keyLvS D φ us)) (keyValsS m.M φ ds σ₀))
    (hk' : FitsS (D.params (keyLvS D φ us)) (keyValsS m.M φ ds σ₀')) {c : Nat} (hc : c < D.k) :
    (piTele (D.ids c (keyLvS D φ us) (keyValsS m.M φ ds σ₀))
        fun _ => (univ (D.w (keyLvS D φ us)) : V)) =
      piTele (D.ids c (keyLvS D φ us) (keyValsS m.M φ ds σ₀'))
        fun _ => (univ (D.w (keyLvS D φ us)) : V) := by
  obtain ⟨-, -, -, -, -, -, hocc, hsem⟩ := F.keyInst hoff (F.gidx_lt hc)
  rw [F.member_gidx hc] at hsem
  rw [← (hsem φ σ₀ hσ).2 hk, ← (hsem φ σ₀' hσ').2 hk']
  exact invOnF_of_nestOcc (M := m.M) (φ := φ) hocc σ₀ σ₀' hag

/-- N2's index sets. -/
theorem FrameAtS.n2_idx (F : FrameAtS m ctx prog us ds grp D) (hoff : OffBase env m.M)
    {φ : Name → Nat} {σ₀ σ₀' : Nat → V}
    (hag : ∀ l, ¬ (ctx.nP ≤ l ∧ l < ctx.hiAt prog.length) → σ₀ l = σ₀' l)
    (hσ : ∀ x ∈ ds, FvarsOk m.M φ σ₀ x ∧ WellDenoted m.M φ σ₀ ρ₀ x)
    (hσ' : ∀ x ∈ ds, FvarsOk m.M φ σ₀' x ∧ WellDenoted m.M φ σ₀' ρ₀ x)
    (hk : FitsS (D.params (keyLvS D φ us)) (keyValsS m.M φ ds σ₀))
    (hk' : FitsS (D.params (keyLvS D φ us)) (keyValsS m.M φ ds σ₀')) {c : Nat} (hc : c < D.k) :
    D.idx (keyLvS D φ us) (keyValsS m.M φ ds σ₀) c =
      D.idx (keyLvS D φ us) (keyValsS m.M φ ds σ₀') c := by
  have h := F.n2 hoff hag hσ hσ' hk hk' hc
  unfold LfpDatumS.idx
  refine SetTheory.ext fun t => ⟨fun ht => ?_, fun ht => ?_⟩
  · obtain ⟨is, his, rfl⟩ := ConLeche.SetModel.mem_towerSet_elim' ht
    exact ptAt_mkTower_mem ((piTele_univ_fitsS_iff h is).1.mp his)
  · obtain ⟨is, his, rfl⟩ := ConLeche.SetModel.mem_towerSet_elim' ht
    exact ptAt_mkTower_mem ((piTele_univ_fitsS_iff h is).1.mpr his)

end Frames

/-! ## One walked frame constructor is accessible -/

section CtorAcc

/-- An admissible level of the frame's walk below the frame's holes is an enclosing one. -/
theorem holeQS_down {ctx : NestCtx} {prog news : List NestHole} {i n : Nat}
    (h : HoleQS ctx (news.reverse ++ prog) i n) (hi : i < ctx.hiAt prog.length) :
    HoleQS ctx prog i n := by
  rcases h with h | ⟨j, hk, hj, rfl, hn⟩
  · exact Or.inl h
  · refine Or.inr ⟨j, hk, ?_, rfl, hn⟩
    rw [List.reverse_append, List.reverse_reverse,
      List.getElem?_append_left (by simp only [NestCtx.hiAt] at hi; simp; omega)] at hj
    exact hj

/-- An admissible level of the frame's walk at the frame's holes is a new hole at its arity. -/
theorem holeQS_up {ctx : NestCtx} {prog news : List NestHole} {i n : Nat}
    (h : HoleQS ctx (news.reverse ++ prog) i n) (hi : ctx.hiAt prog.length ≤ i) :
    ∃ hk, news[i - ctx.hiAt prog.length]? = some hk ∧ n = hk.nIdx := by
  rcases h with ⟨t, ht, rfl, -⟩ | ⟨j, hk, hj, rfl, hn⟩
  · simp only [NestCtx.hiAt] at hi; omega
  · refine ⟨hk, ?_, hn⟩
    rw [List.reverse_append, List.reverse_reverse,
      List.getElem?_append_right (by simp only [NestCtx.hiAt] at hi; simp; omega)] at hj
    simp only [List.length_reverse] at hj
    rw [show ctx.hiAt 0 + j - ctx.hiAt prog.length = j - prog.length by
      simp only [NestCtx.hiAt]; omega]
    exact hj

theorem TeleIn.prefix {w : Nat} {Dom : Nat → List V → List V → V} {hs : List V} :
    ∀ (n m l : Nat) (pre : List V), m ≤ n → TeleIn w (teleOfDom Dom hs l n pre) →
      TeleIn w (teleOfDom Dom hs l m pre)
  | _, 0, _, _, _, _ => trivial
  | 0, _ + 1, _, _, h, _ => absurd h (by omega)
  | n + 1, m + 1, l, pre, h, hT => by
    obtain ⟨h1, h2⟩ := hT
    exact ⟨h1, fun a ha => TeleIn.prefix n m (l + 1) (pre ++ [a]) (by omega) (h2 a ha)⟩

variable {env : Env} {m : EnvModelS V env} {ctx : NestCtx} {prog : List NestHole}
  {us : List Level} {ds : List Expr} {grp : List (Name × Expr)} {D : LfpDatumS V}

theorem frFrame_lt {φ : Name → Nat} {hi : Nat} {σ₀ Y : Nat → V} {l : Nat} (hl : l < hi) :
    frFrame m φ us ds grp D hi σ₀ Y l = σ₀ l := frameExt_lt hl

theorem frFrame_hole {φ : Name → Nat} {hi : Nat} {σ₀ Y : Nat → V} {i : Nat}
    (hi' : i < grp.length) :
    frFrame m φ us ds grp D hi σ₀ Y (hi + i) =
      D.holeVal (keyLvS D φ us) (keyValsS m.M φ ds σ₀) Y (D.names.idxOf grp[i].1) := by
  unfold frFrame
  rw [frameExt_ge (by omega), show hi + i - hi = i by omega]
  simp [grpMms, List.getD_eq_getElem?_getD, hi']

set_option maxHeartbeats 1600000 in
-- one walked constructor: the crest's reading, the walk's transports, the hole-list bound and the
-- support's three kinds of items, in one proof (the old `frameCtor_acc` and `frame_item_*`)
/-- **One walked frame constructor is accessible** (the old `frameCtor_acc`; see the module
docstring), where the block lives at the walk's level above `Prop`. -/
theorem FrameAtS.ctorAcc (F : FrameAtS m ctx prog us ds grp D) (hoff : OffBase env m.M)
    {φ : Name → Nat} {w : Nat} {P₀ : (Nat → V) → Prop} {R₀ : FrameRelS V}
    (hR₀ : HoleRelAS w ctx prog P₀ R₀)
    (hgr : ∀ σ, P₀ σ → ∀ x ∈ ds, FvarsOk m.M φ σ x ∧ WellDenoted m.M φ σ ρ₀ x)
    (hW : w ≠ 0 → D.w (keyLvS D φ us) = w) {g j : Nat} (hg : g < D.k) (hj : j < D.nctors g)
    {cv : ConstantVal} {nF : Nat} {iT : Name}
    (hfc : env.find? (D.ctorName g j) = some (.ctorInfo cv D.nP nF iT))
    (hwk : CtorWalkedAS m φ w ctx ((ConLeche.grpNews us ds (ctx.hiAt prog.length) grp).reverse ++ prog)
      (ctx.hiAt prog.length + grp.length) us ds (grp.map (·.1))
      (ConLeche.grpHoles (ctx.hiAt prog.length) grp) (frDom m φ ctx prog us ds grp D R₀)
      (frRel m φ ctx prog us ds grp D R₀) (cv, nF)) :
    FrameCtorAccTS D (keyLvS D φ us) (keyValsS m.M φ ds) w (HoleQS ctx prog) ctx.nP
      (fitRelS D (keyLvS D φ us) (keyValsS m.M φ ds) R₀) (InGrpS D grp) g j := by
  classical
  obtain ⟨-, crest, ks, nds, cur, ts, hcr, hfr, hPc, htele, hU4, -, hidx, hPi, hO⟩ := hwk
  obtain ⟨hnF, hstr, ⟨tyh, argsC, hbody, hresI⟩, hTeq⟩ := F.crestRead φ hg hj hfc hcr
  subst hnF
  -- the frame as a constructor frame
  have hnPhi : ctx.nP ≤ ctx.hiAt prog.length := by simp only [NestCtx.hiAt]; omega
  generalize hcnP : ctx.nP = cnP at hnPhi
  generalize hkk : ctx.hiAt prog.length + grp.length - cnP = kk
  have hb : ctx.hiAt prog.length + grp.length = cnP + kk := by omega
  have hhi' : ctx.hiAt ((ConLeche.grpNews us ds (ctx.hiAt prog.length) grp).reverse ++
      prog).length = cnP + kk := by rw [hiAt_frame']; exact hb
  have hkN : D.k ≤ D.N := (m.lfp_ok D F.hD).1.kN
  have hwid : D.N = D.k := (F.cov.block D F.hD).wid
  let cpsOf : (Nat → V) → List V := fun σ => (List.range cnP).map σ
  let chsOf : (Nat → V) → List V := fun τ => (List.range kk).map fun t => τ (cnP + t)
  have hframe : ∀ σ₀ Y, frFrame m φ us ds grp D (ctx.hiAt prog.length) σ₀ Y =
      blockFrame cnP kk (cpsOf σ₀) (chsOf (frFrame m φ us ds grp D (ctx.hiAt prog.length) σ₀ Y))
        [] := by
    intro σ₀ Y
    have h1 := eq_blockFrame (nP := cnP) (k := kk)
      (τ := frFrame m φ us ds grp D (ctx.hiAt prog.length) σ₀ Y)
      (fun l hl => frFrame_ge (by omega))
    have h2 : (List.range cnP).map (frFrame m φ us ds grp D (ctx.hiAt prog.length) σ₀ Y) =
        cpsOf σ₀ :=
      List.map_congr_left fun l hl => frameExt_lt (by have := List.mem_range.mp hl; omega)
    rw [h2] at h1
    exact h1
  have hcps : ∀ σ σ', (∀ l, l < cnP → σ l = σ' l) → cpsOf σ = cpsOf σ' := fun σ σ' h =>
    List.map_congr_left fun l hl => h l (List.mem_range.mp hl)
  have hR₀' := hR₀.restrict (KeyFitS D (keyLvS D φ us) (keyValsS m.M φ ds))
  have hRel := F.holeRel hoff hR₀ hW
  -- the frame's frames
  have hPframe : ∀ σ₀ σ₀₀ Y, fitRelS D (keyLvS D φ us) (keyValsS m.M φ ds) R₀ σ₀ σ₀₀ →
      InTupleSpace (D.w (keyLvS D φ us)) D.N (D.idx (keyLvS D φ us) (keyValsS m.M φ ds σ₀)) Y →
      frDom m φ ctx prog us ds grp D R₀ (frFrame m φ us ds grp D (ctx.hiAt prog.length) σ₀ Y) :=
    fun σ₀ σ₀₀ Y hr hY => ⟨σ₀, σ₀₀, _, hr, ⟨Y, hY, rfl⟩, rfl⟩
  -- the crest's input telescope at a frame
  have hfb : Expr.fvarsBelow (cnP + kk) crest := by rw [← hb]; exact hfr.1.fvarsBelow
  have hTin : ∀ σ₀ Y, FitsS (D.params (keyLvS D φ us)) (keyValsS m.M φ ds σ₀) →
      InTupleSpace (D.w (keyLvS D φ us)) D.N (D.idx (keyLvS D φ us) (keyValsS m.M φ ds σ₀)) Y →
      TeleEq (D.fields (keyLvS D φ us) g j (keyValsS m.M φ ds σ₀)
          (D.holes (keyLvS D φ us) (keyValsS m.M φ ds σ₀) Y))
        (teleOfDom (fun l pre hs => evalF m.M φ (openDomE crest (cnP + kk) l)
          (blockFrame cnP kk (cpsOf σ₀) hs pre))
          (chsOf (frFrame m φ us ds grp D (ctx.hiAt prog.length) σ₀ Y)) 0 (D.nF g j) []) := by
    intro σ₀ Y hk hY
    have h1 := hTeq σ₀ Y hk hY
    rw [hframe σ₀ Y] at h1
    exact teleEq_trans h1 (teleEq_openDomE cnP kk (cpsOf σ₀) _ crest (D.nF g j) crest []
      (fun _ => by simp) hfb hstr)
  -- the fields are small along the relation
  have hsm : ∀ m', m' < D.nF g j → ∀ σ σ', underTeleF (fun l => evalF m.M φ
      (openDomE crest (cnP + kk) l)) (cnP + kk) 0 m' (frRel m φ ctx prog us ds grp D R₀) σ σ' →
      SmallAtS w (evalF m.M φ (openDomE crest (cnP + kk) m') σ) := by
    intro m' hm σ σ' h hw
    have hw' : D.w (keyLvS D φ us) ≠ 0 := by rw [hW hw]; exact hw
    have := small_underTeleF (w := w) (nP := cnP) (k := kk) m' 0 _ ?_ σ σ' h
    · rw [Nat.zero_add] at this; exact mem_tg_of_mem_univ this
    rintro _ _ ⟨σ₀, σ₀', vs, vs', hr, ⟨Y, hY, rfl⟩, -, rfl, -⟩
    refine ⟨cpsOf σ₀, chsOf (frFrame m φ us ds grp D (ctx.hiAt prog.length) σ₀ Y), [], rfl,
      hframe σ₀ Y, ?_⟩
    have hok := (m.lfp_ok D F.hD).1.fieldsOk _ _ hr.2.1 hw' Y hY g (by omega) j hj
    rw [hW hw] at hok
    exact TeleIn.prefix (D.nF g j) (m' + 1) 0 [] (by omega) (TeleIn.of_teleEqR (hTin σ₀ Y hr.2.1 hY) hok)
  -- the walk, for the producer
  have hfr' : Frame (cnP + kk) crest := by rw [← hb]; exact hfr
  have htele' := htele
  rw [← hiAt_frame'] at htele' hU4 hPi hO
  obtain ⟨Af, hnl, hkl, htA, hAf, hFo, hcurE⟩ := walkedCtorAccS m.wf hhi' hcnP htele' hU4 hfr'
    hRel.dom hPi hO hsm
  rw [hhi'] at hO
  -- the output telescope at a frame
  have hTout : ∀ σ₀ σ₀₀ Y, fitRelS D (keyLvS D φ us) (keyValsS m.M φ ds) R₀ σ₀ σ₀₀ →
      InTupleSpace (D.w (keyLvS D φ us)) D.N (D.idx (keyLvS D φ us) (keyValsS m.M φ ds σ₀)) Y →
      TeleEq (D.fields (keyLvS D φ us) g j (keyValsS m.M φ ds σ₀)
          (D.holes (keyLvS D φ us) (keyValsS m.M φ ds σ₀) Y))
        (teleOfDom (fun l pre hs => evalF m.M φ (nds.getD l default)
          (blockFrame cnP kk (cpsOf σ₀) hs pre))
          (chsOf (frFrame m φ us ds grp D (ctx.hiAt prog.length) σ₀ Y)) 0 (D.nF g j) []) := by
    intro σ₀ σ₀₀ Y hr hY
    have hP := hPframe σ₀ σ₀₀ Y hr hY
    rw [hframe σ₀ Y] at hP
    exact teleEq_trans (hTin σ₀ Y hr.2.1 hY) (teleEq_out (M := m.M) (φ := φ) (ctx := ctx)
      (nP := cnP) (k := kk) (cpsOf σ₀) _ crest nds (D.nF g j) crest ks nds []
      (frDom m φ ctx prog us ds grp D R₀) (fun _ => by simp) (fun _ => by simp) hkl hP
      (by simpa using hO))
  -- the walk on hole lists, at the frame's parameters
  let Rh : List V → List V → List V → Prop := fun cps hs hs' =>
    frRel m φ ctx prog us ds grp D R₀ (blockFrame cnP kk cps hs []) (blockFrame cnP kk cps hs' [])
  have hQ : ∀ i n, HoleQS ctx ((ConLeche.grpNews us ds (ctx.hiAt prog.length) grp).reverse ++
      prog) i n → cnP ≤ i ∧ i < cnP + kk ∧ HoleQS ctx ((ConLeche.grpNews us ds
        (ctx.hiAt prog.length) grp).reverse ++ prog) (cnP + (i - cnP)) n := by
    intro i n hq
    have := holeQS_lt hq
    rw [hhi', hcnP] at this
    exact ⟨this.1, this.2, by rw [show cnP + (i - cnP) = i by omega]; exact hq⟩
  have hTS : ∀ cps, TeleAccS w (fun l pre hs => Af l (blockFrame cnP kk cps hs pre))
      (fun t n => HoleQS ctx ((ConLeche.grpNews us ds (ctx.hiAt prog.length) grp).reverse ++ prog)
        (cnP + t) n)
      (fun l pre hs => evalF m.M φ (nds.getD l default) (blockFrame cnP kk cps hs pre)) 0
        (D.nF g j) [] (Rh cps) := fun cps =>
    teleAccS_of_teleAccF hQ 0 (D.nF g j) [] (Rh cps) rfl
      (TeleAccF.anti 0 (D.nF g j) htA fun σ σ' ⟨hs, hs', h, e1, e2⟩ => by rw [e1, e2]; exact h)
  have hAf' : ∀ cps l pre pre' (hs hs' : List V), pre.length = l → TAgrS (ordOf ks) pre pre' →
      Af l (blockFrame cnP kk cps hs pre) = Af l (blockFrame cnP kk cps hs' pre') :=
    fun cps l pre pre' hs hs' hl hag => invOnF_tagr (hAf l) cps pre pre' hs hs' hl hag
  have hF' : ∀ cps l, ordOf ks l = true → ∀ pre pre' (hs hs' : List V), pre.length = l →
      TAgrS (ordOf ks) pre pre' →
      evalF m.M φ (nds.getD l default) (blockFrame cnP kk cps hs pre) =
        evalF m.M φ (nds.getD l default) (blockFrame cnP kk cps hs' pre') :=
    fun cps l ho pre pre' hs hs' hl hag => invOnF_tagr (hFo l ho) cps pre pre' hs hs' hl hag
  have hchs : ∀ τ t, t < kk → (chsOf τ).getD t empty = τ (cnP + t) := by
    intro τ t ht
    simp [chsOf, List.getD_eq_getElem?_getD, ht]
  -- the result indices read no hole
  have hargs : ∀ a ∈ argsC, a.nestOcc ctx.names ctx.nP (cnP + kk) = false := by
    obtain ⟨f, hf1, hf2, hf3⟩ := openRestE_body (D.nF g j) crest (cnP + kk) hstr
    rw [hcurE, hbody, hf2] at hf3
    rw [hf3, ConLeche.Expr.getAppArgs_mkAppN] at hidx
    intro a ha
    have := List.all_eq_true.mp hidx (f a) (by simpa [Expr.getAppArgs] using List.mem_map_of_mem (f := f) ha)
    rw [hb] at this
    cases h : a.nestOcc ctx.names ctx.nP (cnP + kk)
    · rfl
    · rw [hf1 a h] at this; exact absurd this (by decide)
  have hmixh : ∀ (σ X Y' : Nat → V), D.holes (keyLvS D φ us) (keyValsS m.M φ ds σ)
      (mixT (InGrpS D grp) X Y') = D.holes (keyLvS D φ us) (keyValsS m.M φ ds σ) Y' :=
    fun σ X Y' => LfpDatumS.holes_congr fun c hc => by
      unfold mixT; rw [ite_eq_left ⟨hc, (F.grp_iff _).mpr (F.member_mem hc)⟩]
  refine ⟨fun σ => teleBoundS w (ordOf ks) (fun l pre hs => Af l (blockFrame cnP kk (cpsOf σ) hs pre))
      (fun l pre hs => evalF m.M φ (nds.getD l default) (blockFrame cnP kk (cpsOf σ) hs pre)) []
      0 (D.nF g j) [],
    fun σ hw => teleBoundS_mem hw _ _ _ _ _ _ _, fun σ σ' hag => ?_,
    fun σ₀ σ₀₀ Y hr hY t fs hf => ?_⟩
  · show teleBoundS _ _ (fun l pre hs => Af l (blockFrame cnP kk (cpsOf σ) hs pre)) _ _ _ _ _ =
      teleBoundS _ _ (fun l pre hs => Af l (blockFrame cnP kk (cpsOf σ') hs pre)) _ _ _ _ _
    rw [hcps σ σ' fun l hl => hag l hl]
  have hσ := hgr σ₀ (hR₀.dom σ₀ σ₀₀ hr.1).1
  unfold LfpDatumS.HFits at hf
  rw [hmixh] at hf
  obtain ⟨hjj, hfit, hlen, hidxs⟩ := hf
  have hfOut := (hTout σ₀ σ₀₀ Y hr hY).fitsS_iff.mp hfit
  have hRc : Rh (cpsOf σ₀) (chsOf (frFrame m φ us ds grp D (ctx.hiAt prog.length) σ₀ Y))
      (chsOf (frFrame m φ us ds grp D (ctx.hiAt prog.length) σ₀ Y)) := by
    show frRel m φ ctx prog us ds grp D R₀ (blockFrame cnP kk (cpsOf σ₀) _ [])
      (blockFrame cnP kk (cpsOf σ₀) _ [])
    rw [← hframe σ₀ Y]
    exact ⟨σ₀, σ₀, _, _, hR₀'.lrefl σ₀ σ₀₀ hr, ⟨Y, hY, rfl⟩, ⟨Y, hY, rfl⟩, rfl, rfl⟩
  obtain ⟨B, gi, hB, hgi, htr⟩ := teleBoundS_support (hAf' (cpsOf σ₀)) (hF' (cpsOf σ₀)) 0
    (D.nF g j) [] (Rh (cpsOf σ₀)) rfl (hTS (cpsOf σ₀)) _ hRc fs hfOut
  -- the items: an enclosing one, an occurrence of the group tuple, or a hole off its fit
  let cOf : Nat → Nat := fun t => D.names.idxOf
    ((grp[cnP + t - ctx.hiAt prog.length]?).getD default).1
  have hitem : ∀ (o : OccS V), AdmS (fun t n => HoleQS ctx ((ConLeche.grpNews us ds
      (ctx.hiAt prog.length) grp).reverse ++ prog) (cnP + t) n) o →
      o.1 < kk ∧ (cnP + o.1 < ctx.hiAt prog.length →
        AdmS (HoleQS ctx prog) (cnP + o.1, o.2)) ∧
      (ctx.hiAt prog.length ≤ cnP + o.1 → ∃ i, ∃ hi : i < grp.length,
        cnP + o.1 = ctx.hiAt prog.length + i ∧ cOf o.1 = D.names.idxOf grp[i].1 ∧
        o.2.1.length = D.nIdx (D.names.idxOf grp[i].1)) := by
    intro o hadm
    have hl := holeQS_lt hadm
    rw [hhi', hcnP] at hl
    refine ⟨by omega, fun h => holeQS_down hadm h, fun h => ?_⟩
    obtain ⟨hk, hk', hn⟩ := holeQS_up hadm h
    have hil : cnP + o.1 - ctx.hiAt prog.length < grp.length := by
      have := (List.getElem?_eq_some_iff.mp hk').1
      rwa [grpNews_length'] at this
    refine ⟨_, hil, by omega, by simp [cOf, List.getElem?_eq_getElem hil], ?_⟩
    simp only [ConLeche.grpNews, List.getElem?_map, List.getElem?_eq_getElem hil, Option.map_some,
      Option.some.injEq] at hk'
    rw [hn, ← hk']
    exact (F.keyInst hoff hil).2.2.2.1
  let Rep : OccS V → Prop := fun o => cnP + o.1 < ctx.hiAt prog.length ∨
    FitsS (D.ids (cOf o.1) (keyLvS D φ us) (keyValsS m.M φ ds σ₀)) o.2.1
  let giS : V → OccS V ⊕ (Nat × V × V) := fun b =>
    if cnP + (gi b).1 < ctx.hiAt prog.length then .inl (cnP + (gi b).1, (gi b).2)
    else .inr (cOf (gi b).1, ptAt (D.u (cOf (gi b).1) (keyLvS D φ us)) (mkTower (gi b).2.1),
      (gi b).2.2)
  refine ⟨sep B fun b => Rep (gi b), giS, fun b hb => ?_, fun b hb => ?_,
    fun σ₀' Y' hr' hY' hitems => ?_⟩
  · have := hB b (sep_subset b hb)
    rwa [teleBoundS_agr (hAf' (cpsOf σ₀)) (hF' (cpsOf σ₀)) 0 _ [] [] _ [] rfl
      ⟨rfl, fun _ _ _ => rfl⟩] at this
  · obtain ⟨hbB, hRep⟩ := mem_sep.mp hb
    obtain ⟨hadm, hhold⟩ := hgi b hbB
    obtain ⟨hlt, hdown, hup⟩ := hitem (gi b) hadm
    unfold HoldsS at hhold
    rw [hchs _ _ hlt] at hhold
    show GrpItemS D (keyLvS D φ us) (keyValsS m.M φ ds) (HoleQS ctx prog) (InGrpS D grp) σ₀ Y
      (giS b)
    by_cases hl : cnP + (gi b).1 < ctx.hiAt prog.length
    · simp only [giS, hl, ↓reduceIte]
      refine ⟨hdown hl, ?_⟩
      unfold HoldsF
      rw [frFrame_lt hl] at hhold
      exact hhold
    · simp only [giS, hl, ↓reduceIte]
      obtain ⟨i, hi, he, hc, -⟩ := hup (by omega)
      have hfitc : FitsS (D.ids (cOf (gi b).1) (keyLvS D φ us) (keyValsS m.M φ ds σ₀))
          (gi b).2.1 := hRep.resolve_left hl
      obtain ⟨hcm, -⟩ := F.grp_member hi
      rw [hc] at hfitc ⊢
      refine ⟨⟨hcm, (F.grp_iff _).mpr (F.member_mem hcm)⟩, by omega,
        ptAt_mkTower_mem hfitc, ?_⟩
      rw [he, frFrame_hole hi, LfpDatumS.holeVal_app hfitc] at hhold
      exact hhold
  · -- carrying the fit to a related frame
    have hag₀ := hR₀.agree σ₀ σ₀' hr'.1
    have hσ' := hgr σ₀' (hR₀.dom σ₀ σ₀' hr'.1).2
    have hcpe : cpsOf σ₀' = cpsOf σ₀ := hcps σ₀' σ₀ fun l hl =>
      (hag₀ l fun h => by rw [hcnP] at h; omega).symm
    have hRc' : Rh (cpsOf σ₀) (chsOf (frFrame m φ us ds grp D (ctx.hiAt prog.length) σ₀ Y))
        (chsOf (frFrame m φ us ds grp D (ctx.hiAt prog.length) σ₀' Y')) := by
      show frRel m φ ctx prog us ds grp D R₀ (blockFrame cnP kk (cpsOf σ₀) _ [])
        (blockFrame cnP kk (cpsOf σ₀) _ [])
      rw [← hframe σ₀ Y, ← hcpe, ← hframe σ₀' Y']
      exact ⟨σ₀, σ₀', _, _, hr', ⟨Y, hY, rfl⟩, ⟨Y', hY', rfl⟩, rfl, rfl⟩
    have hfrσ : ∀ l, ¬ (cnP ≤ l ∧ l < cnP + kk) →
        frFrame m φ us ds grp D (ctx.hiAt prog.length) σ₀ Y l =
          frFrame m φ us ds grp D (ctx.hiAt prog.length) σ₀' Y' l := by
      intro l hl
      by_cases h1 : l < cnP
      · rw [frFrame_lt (by omega), frFrame_lt (by omega)]
        exact hag₀ l fun h => by rw [hcnP] at h; omega
      · rw [frFrame_ge (by omega), frFrame_ge (by omega)]
    have hheld : ∀ b, b ∈ˢ B → HoldsS (chsOf (frFrame m φ us ds grp D (ctx.hiAt prog.length)
        σ₀' Y')) (gi b) := by
      intro b hbB
      obtain ⟨hadm, hhold⟩ := hgi b hbB
      obtain ⟨hlt, -, hup⟩ := hitem (gi b) hadm
      unfold HoldsS at hhold ⊢
      rw [hchs _ _ hlt] at hhold ⊢
      by_cases hRep : Rep (gi b)
      · have hit := hitems b (mem_sep.mpr ⟨hbB, hRep⟩)
        by_cases hl : cnP + (gi b).1 < ctx.hiAt prog.length
        · simp only [giS, hl, ↓reduceIte] at hit
          rw [frFrame_lt hl]
          exact hit.2
        · simp only [giS, hl, ↓reduceIte] at hit
          obtain ⟨i, hi, he, hc, -⟩ := hup (by omega)
          have hfitc : FitsS (D.ids (cOf (gi b).1) (keyLvS D φ us) (keyValsS m.M φ ds σ₀))
              (gi b).2.1 := hRep.resolve_left hl
          obtain ⟨hcm, -⟩ := F.grp_member hi
          rw [hc] at hfitc hit
          have hfit' := (piTele_univ_fitsS_iff (F.n2 hoff (fun l hl => hag₀ l hl) hσ hσ' hr.2.1
            hr'.2.2 hcm) _).1.mp hfitc
          rw [he, frFrame_hole hi, LfpDatumS.holeVal_app hfit']
          exact hit.2.2.2
      · obtain ⟨i, hi, he, hc, hlen'⟩ := hup (Nat.le_of_not_lt fun h => hRep (Or.inl h))
        have hnf : ¬ FitsS (D.ids (cOf (gi b).1) (keyLvS D φ us) (keyValsS m.M φ ds σ₀))
            (gi b).2.1 := fun h => hRep (Or.inr h)
        obtain ⟨hcm, -⟩ := F.grp_member hi
        rw [hc] at hnf
        rw [he, frFrame_hole hi] at hhold ⊢
        have hcN : D.names.idxOf grp[i].1 < D.N := by omega
        unfold LfpDatumS.holeVal at hhold ⊢
        rw [appList_lamTele_nofit_tele (F.n2 hoff (fun l hl => hag₀ l hl) hσ hσ' hr.2.1 hr'.2.2 hcm).symm
          (fun is his => (IsTy_of_mem_strictU (famSpace_app (hY' _ hcN)
            (ptAt_mkTower_mem his))).ne_pt)
          (fun is his => (IsTy_of_mem_strictU (famSpace_app (hY _ hcN)
            (ptAt_mkTower_mem his))).ne_pt) hlen'
          (fun h => hnf ((piTele_univ_fitsS_iff (F.n2 hoff (fun l hl => hag₀ l hl) hσ hσ'
            hr.2.1 hr'.2.2 hcm) _).1.mpr h))]
        exact hhold
    have hfit' := htr _ hRc' hheld
    rw [← hcpe] at hfit'
    have hfit'' := (hTout σ₀' σ₀ Y' (hR₀'.symm σ₀ σ₀' hr') hY').fitsS_iff.mpr hfit'
    have hre : D.resIdx (keyLvS D φ us) g j (keyValsS m.M φ ds σ₀')
        (D.holes (keyLvS D φ us) (keyValsS m.M φ ds σ₀') Y') fs =
        D.resIdx (keyLvS D φ us) g j (keyValsS m.M φ ds σ₀)
          (D.holes (keyLvS D φ us) (keyValsS m.M φ ds σ₀) Y) fs := by
      rw [hresI σ₀' Y' fs hr'.2.2, hresI σ₀ Y fs hr.2.1]
      refine List.map_congr_left fun a ha => ?_
      refine eval_congr_ment a _ fun l hl => (hfrσ l fun ⟨h1, h2⟩ => ?_).symm
      have := hargs a ha
      rw [hcnP, nestOcc_of_ment (names := ctx.names) h1 h2 a hl] at this
      exact absurd this (by decide)
    unfold LfpDatumS.HFits
    rw [hmixh]
    exact ⟨hjj, hfit'', by rw [hre]; exact hlen, fun l hl => by rw [hre]; exact hidxs l hl⟩

end CtorAcc

/-! ## The frame rule's reading half -/

section FrameRead

theorem groupCtors_memR {ctx : NestCtx} {n : Nat} :
    ∀ {names : List Name} {ctors : List (ConstantVal × Nat)},
      ConLeche.groupCtors ctx n names = some ctors →
      ∀ {C : Name} {nP' : Nat} {L : List (ConstantVal × Nat)}, C ∈ names →
        ConLeche.nestContainer ctx C = some (nP', L) → ∀ x ∈ L, x ∈ ctors
  | [], _, _, _, _, _, hC, _, _, _ => nomatch hC
  | c :: cs, ctors, h, C, nP', L, hC, hL, x, hx => by
    unfold ConLeche.groupCtors at h
    split at h
    · rename_i nP₁ L₁ hc
      split at h
      · obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.mp h
        rcases List.mem_cons.mp hC with rfl | hC
        · rw [hL] at hc
          obtain ⟨rfl, rfl⟩ : nP' = nP₁ ∧ L = L₁ := by simpa using hc
          exact List.mem_append_left _ hx
        · exact List.mem_append_right _ (groupCtors_memR hrest hC hL x hx)
      · exact nomatch h
    · exact nomatch h

theorem groupCtors_mem_inv {ctx : NestCtx} {n : Nat} :
    ∀ {names : List Name} {ctors : List (ConstantVal × Nat)},
      ConLeche.groupCtors ctx n names = some ctors → ∀ x ∈ ctors,
        ∃ C ∈ names, ∃ nP' L, ConLeche.nestContainer ctx C = some (nP', L) ∧ x ∈ L
  | [], ctors, h, x, hx => by
    simp only [ConLeche.groupCtors, Option.some.injEq] at h; subst h; exact nomatch hx
  | c :: cs, ctors, h, x, hx => by
    unfold ConLeche.groupCtors at h
    split at h
    · rename_i nP₁ L₁ hc
      split at h
      · obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.mp h
        rcases List.mem_append.mp hx with hx | hx
        · exact ⟨c, List.mem_cons_self, nP₁, L₁, hc, hx⟩
        · obtain ⟨C, hC, h'⟩ := groupCtors_mem_inv hrest x hx
          exact ⟨C, List.mem_cons_of_mem _ hC, h'⟩
      · exact nomatch h
    · exact nomatch h

/-- **THE NESTED FRAME RULE'S READING HALF** (`FrameReadS`, see the module docstring): at a model
of the walk's environment valued as the base off its stored names. -/
theorem frameReadS_of {env : Env} (m : EnvModelS V env) (hoff : OffBase env m.M) (φ : Name → Nat)
    (w : Nat) (ctx : NestCtx) : FrameReadS m φ w ctx := by
  intro prog us ds grp ctors ts _hne _hhd _hhdC hnd hinst _hblk hgrp hctors hkty _hwalk ih hok D hD
    mm hmm hhead hul hlenP hkey P₀ R₀ hR₀ hgr
  have F : FrameAtS m ctx prog us ds grp D :=
    ⟨hok.1, hD, ⟨mm, hmm, hhead⟩, hul, hlenP, hkey, hnd, hinst, hgrp, hkty⟩
  -- N3
  have hN3 : ∀ σ σ', fitRelS D (keyLvS D φ us) (keyValsS m.M φ ds) R₀ σ σ' → ∀ c, InGrpS D grp c →
      ∀ is, FitsS (D.ids c (keyLvS D φ us) (keyValsS m.M φ ds σ)) is →
        D.w (keyLvS D φ us) = w := by
    intro σ σ' hr c hc is his
    obtain ⟨-, -, -, -, hST, hsort, -, hsem⟩ := F.keyInst hoff (F.gidx_lt hc.1)
    rw [F.member_gidx hc.1] at hST hsort hsem
    rw [keyInst_sort m hST hsort ((hsem φ σ (hgr σ (hR₀.dom σ σ' hr.1).1)).2 hr.2.1) his]
    exact hok.2
  refine ⟨hN3, fun σ σ' hr c hc => F.n2_idx hoff (hR₀.agree σ σ' hr.1)
    (hgr σ (hR₀.dom σ σ' hr.1).1) (hgr σ' (hR₀.dom σ σ' hr.1).2) hr.2.1 hr.2.2 hc.1,
    fun g j hg hj => ?_⟩
  by_cases hW : w ≠ 0 → D.w (keyLvS D φ us) = w
  · obtain ⟨nP', L, hL, hLl, hLj⟩ := (F.cov.block D hD).ctors g hg.1
    have hjL : j < L.length := by rw [hLl]; exact hj
    obtain ⟨iT, hfc⟩ := hLj j hjL
    obtain ⟨-, -, -, ⟨-, hrdC⟩, -⟩ := m.lfp_ok D hD
    obtain ⟨cv', iT', hf', -⟩ := hrdC g hg.1 j hj
    rw [hfc] at hf'
    simp only [Option.some.injEq, ConstantInfo.ctorInfo.injEq] at hf'
    obtain ⟨-, rfl, -, -⟩ := hf'
    have hmem : L[j] ∈ ctors := groupCtors_memR hctors hg.2 hL _ (List.getElem_mem hjL)
    have hwk := ih hok (hiAt_frame' ctx prog us ds grp) (F.holeRel hoff hR₀ hW) (· ∈ ctors)
      (fun x crest hx hcr ⟨ty, u, hty, hsort⟩ => by
        obtain ⟨C, hC, nP₁, L₁, hL₁, hxL⟩ := groupCtors_mem_inv hctors x hx
        obtain ⟨c, hc, rfl⟩ : ∃ c, c < D.k ∧ D.member c = C := by
          have hm := (F.grp_iff C).mp hC
          obtain ⟨c, hc, he⟩ := List.getElem_of_mem hm
          exact ⟨c, by rw [← F.kN]; exact hc, by rw [F.member_get (by rw [← F.kN]; exact hc), he]⟩
        obtain ⟨nP₂, L₂, hL₂, -, hL₂j⟩ := (F.cov.block D hD).ctors c hc
        rw [hL₁] at hL₂
        obtain ⟨rfl, rfl⟩ : nP₁ = nP₂ ∧ L₁ = L₂ := by simpa using hL₂
        obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem hxL
        obtain ⟨iT₂, hf₂⟩ := hL₂j j' hj'
        have hwc := m.wf.consts _ (ConLeche.Env.find?_mem hf₂)
        exact F.crestDom hoff hR₀ hgr
          (by rw [Expr.hasFvar_instantiateLevelParams]; exact hwc.1)
          (by rw [Expr.looseBVarsBounded_instantiateLevelParams]; exact hwc.2.2.2.1) hcr hty hsort)
      (fun _ hx => hx) L[j] hmem
    exact (F.ctorAcc hoff hR₀ hgr hW hg.1 hj hfc hwk).toS
  · refine ⟨fun _ => empty, fun _ hw => empty_mem_tg _, InvOnF.const _ _,
      fun σ₀ σ₀₀ Y hr _ t ht fs _ => absurd (fun _ => ?_) hW⟩
    obtain ⟨is, his, -⟩ := ConLeche.SetModel.mem_towerSet_elim' ht
    exact hN3 σ₀ σ₀₀ hr g hg is his

end FrameRead

/-! ## The nested block's hole fit -/

/-- **The hole fit of a nested block is accessible** (`ofRun_fitAcc` at the nested kit, its frame
rule `frameReadS_of`): at a model of the formers' environment valued as the base off its stored
names and covering every stored inductive but the block's members. -/
theorem ofRun_fitAcc_nested {env₁ : Env} (M₀ : Name → List Nat → V) (m₁ : EnvModelS V env₁)
    (hoff₁ : OffBase env₁ m₁.M) {p : ConLeche.BlockShape}
    {kinds : List (List (List NestFieldKind))} {nfs : List (List Expr)}
    {pos : ConLeche.NestState} (isorts : List (List Level))
    (hrun : RootRunS env₁ p kinds nfs pos) (hcov : LfpCover m₁ p.memberNames)
    (hC : ∀ (ψ : Name → Nat) (ps : List V),
      FitsS ((BlockDataS.ofRun M₀ p isorts).params ψ) ps →
      ∀ c, c < p.k → ∀ j, j < (blkMem p c).ctors.length →
        RootReadsS m₁.M p env₁ (BlockDataS.ofRun M₀ p isorts) ψ ps c j)
    (ψ : Name → Nat) (ps : List V) (hps : FitsS ((BlockDataS.ofRun M₀ p isorts).params ψ) ps) :
    ∃ A, ((BlockDataS.ofRun M₀ p isorts).w ψ ≠ 0 →
        A ∈ˢ (tg ((BlockDataS.ofRun M₀ p isorts).w ψ) : V)) ∧
      (BlockDataS.ofRun M₀ p isorts).toLfp.FitAcc ψ ps A :=
  ofRun_fitAcc M₀ m₁ hoff₁ isorts hrun
    (fun ψ => ContAccKitS.nested m₁ ψ (p.resSort.eval ψ) (rootCtx p env₁)
      (frameStepS_of (frameReadS_of m₁ hoff₁ ψ _ _)))
    (fun _ _ _ _ _ _ => by rw [ContAccKitS.nested_ok]; exact ⟨rootCtx_contCoverS hcov, rfl⟩) hC ψ ps hps

end ConLeche.Model
