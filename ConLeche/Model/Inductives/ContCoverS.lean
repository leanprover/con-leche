module

public import ConLeche.Model.Inductives.ContAccS
public import ConLeche.Model.Cover
public import ConLeche.Model.Inductives.BlockAccSyn
import ConLeche.Verify.Inductives.NestContInv

public section

/-!
# Coverage of the container kit, from the model's recorded blocks (task NOTERM, L5 Block install,
lane A)

`ContCoverS m ctx` (`ContAccS.lean`, the container kit's coverage) from the model's coverage
(`LfpCover`, `Model/Cover.lean`) and the recorded blocks' records (`LfpOkS`): the old
`contCover_of` (`LfpCover.lean`) on values, with the counts the old route read off the N2 run
(`ContCover.idsLen`, through `n2_tower`) now read syntactically:

* a recorded block's level parameters are its members' (`LfpReadsS`), distinct (`LfpOwn`);
* a member's container parameter count is the block's: a member with constructors records it
  in every constructor (`LfpCtorReadsS`), one without in its own record (`LfpOwn.noCtors`);
* a member's instance has the member's index count: its family telescope is the stored type or
  its reduct, a telescope of `nP + nIdx` binders over a sort (`SortTele`), so the instance at
  `nP` parameters has `nIdx` binders left.
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory SetTheory
open ConLeche (Env Expr Name Level ConstantVal ConstantInfo IndCaps CheckM NestCtx pureOps
  closeTelescope instPisWith BlockShape)

universe w

variable {V : Type w} [SetTheory V]

/-! ## A telescope over a sort (syntax) -/

/-- **`n` binders, then a sort.** -/
@[expose] def SortTele : Nat → Expr → Prop
  | 0, .sort _ => True
  | n + 1, .forallE _ b => SortTele n b
  | _, _ => False

theorem SortTele.piBinders : ∀ (n : Nat) (e : Expr), SortTele n e → e.piBinders.1.length = n
  | 0, .sort _, _ => rfl
  | n + 1, .forallE _ b, h => by
    have := SortTele.piBinders n b h
    simp only [Expr.piBinders, List.length_cons, this]
  | 0, .bvar _, h | 0, .fvar _ _, h | 0, .const _ _, h | 0, .app _ _, h | 0, .lam _ _, h
  | 0, .forallE _ _, h | 0, .letE _ _ _, h | 0, .lit _, h | 0, .proj _ _ _, h => h.elim
  | _ + 1, .bvar _, h | _ + 1, .fvar _ _, h | _ + 1, .const _ _, h | _ + 1, .app _ _, h
  | _ + 1, .lam _ _, h | _ + 1, .sort _, h | _ + 1, .letE _ _ _, h | _ + 1, .lit _, h
  | _ + 1, .proj _ _ _, h => h.elim

theorem SortTele.instantiate1 {v : Expr} : ∀ (n : Nat) (e : Expr) (k : Nat), SortTele n e →
    SortTele n (e.instantiate1 v k)
  | 0, .sort _, _, _ => trivial
  | n + 1, .forallE _ b, k, h => SortTele.instantiate1 n b (k + 1) h
  | 0, .bvar _, _, h | 0, .fvar _ _, _, h | 0, .const _ _, _, h | 0, .app _ _, _, h
  | 0, .lam _ _, _, h | 0, .forallE _ _, _, h | 0, .letE _ _ _, _, h | 0, .lit _, _, h
  | 0, .proj _ _ _, _, h => h.elim
  | _ + 1, .bvar _, _, h | _ + 1, .fvar _ _, _, h | _ + 1, .const _ _, _, h
  | _ + 1, .app _ _, _, h | _ + 1, .lam _ _, _, h | _ + 1, .sort _, _, h
  | _ + 1, .letE _ _ _, _, h | _ + 1, .lit _, _, h | _ + 1, .proj _ _ _, _, h => h.elim

theorem SortTele.abstract1 {d : Nat} : ∀ (n : Nat) (e : Expr) (k : Nat), SortTele n e →
    SortTele n (e.abstract1 d k)
  | 0, .sort _, _, _ => trivial
  | n + 1, .forallE _ b, k, h => SortTele.abstract1 n b (k + 1) h
  | 0, .bvar _, _, h | 0, .fvar _ _, _, h | 0, .const _ _, _, h | 0, .app _ _, _, h
  | 0, .lam _ _, _, h | 0, .forallE _ _, _, h | 0, .letE _ _ _, _, h | 0, .lit _, _, h
  | 0, .proj _ _ _, _, h => h.elim
  | _ + 1, .bvar _, _, h | _ + 1, .fvar _ _, _, h | _ + 1, .const _ _, _, h
  | _ + 1, .app _ _, _, h | _ + 1, .lam _ _, _, h | _ + 1, .sort _, _, h
  | _ + 1, .letE _ _ _, _, h | _ + 1, .lit _, _, h | _ + 1, .proj _ _ _, _, h => h.elim

theorem SortTele.instLevels {ks : List Name} {us : List Level} : ∀ (n : Nat) (e : Expr),
    SortTele n e → SortTele n (e.instantiateLevelParams ks us)
  | 0, .sort _, _ => trivial
  | n + 1, .forallE _ b, h => SortTele.instLevels n b h
  | 0, .bvar _, h | 0, .fvar _ _, h | 0, .const _ _, h | 0, .app _ _, h | 0, .lam _ _, h
  | 0, .forallE _ _, h | 0, .letE _ _ _, h | 0, .lit _, h | 0, .proj _ _ _, h => h.elim
  | _ + 1, .bvar _, h | _ + 1, .fvar _ _, h | _ + 1, .const _ _, h | _ + 1, .app _ _, h
  | _ + 1, .lam _ _, h | _ + 1, .sort _, h | _ + 1, .letE _ _ _, h | _ + 1, .lit _, h
  | _ + 1, .proj _ _ _, h => h.elim

theorem SortTele.instPisWith : ∀ (ds : List Expr) (m : Nat) (e r : Expr),
    SortTele (ds.length + m) e → instPisWith ds e = some r → SortTele m r
  | [], m, e, r, h, hr => by
    simp only [ConLeche.instPisWith, Option.some.injEq] at hr
    subst hr; simpa using h
  | a :: ds, m, .forallE _ b, r, h, hr => by
    have h' : SortTele (ds.length + m) b := by
      rw [show (a :: ds).length + m = (ds.length + m) + 1 by simp; omega] at h
      exact h
    exact SortTele.instPisWith ds m _ r (SortTele.instantiate1 _ b 0 h') hr
  | _ :: _, _, .bvar _, _, _, hr | _ :: _, _, .fvar _ _, _, _, hr
  | _ :: _, _, .sort _, _, _, hr | _ :: _, _, .const _ _, _, _, hr
  | _ :: _, _, .app _ _, _, _, hr | _ :: _, _, .lam _ _, _, _, hr
  | _ :: _, _, .letE _ _ _, _, _, hr | _ :: _, _, .lit _, _, _, hr
  | _ :: _, _, .proj _ _ _, _, _, hr => by simp [ConLeche.instPisWith] at hr

theorem SortTele.of_piBody : ∀ (n : Nat) (e : Expr) (s : Level), (e.stripPis n).isSome = true →
    piBody n e = .sort s → SortTele n e
  | 0, e, s, _, hb => by simp only [piBody] at hb; subst hb; trivial
  | n + 1, .forallE _ b, s, hs, hb => by
    simp only [Expr.stripPis, Option.isSome_map] at hs
    exact SortTele.of_piBody n b s hs hb
  | _ + 1, .bvar _, _, hs, _ | _ + 1, .fvar _ _, _, hs, _ | _ + 1, .sort _, _, hs, _
  | _ + 1, .const _ _, _, hs, _ | _ + 1, .app _ _, _, hs, _ | _ + 1, .lam _ _, _, hs, _
  | _ + 1, .letE _ _ _, _, hs, _ | _ + 1, .lit _, _, hs, _ | _ + 1, .proj _ _ _, _, hs, _ => by
    simp [Expr.stripPis] at hs

theorem SortTele.closeTelescope : ∀ (bs : List Expr) (i : Nat) (s : Level),
    SortTele bs.length (closeTelescope bs i (.sort s))
  | [], _, _ => trivial
  | _ :: bs, i, s => SortTele.abstract1 bs.length _ 0 (SortTele.closeTelescope bs (i + 1) s)

/-- A reduced telescope has its count of binders. -/
theorem whnfTelescope_length {ops : ConLeche.CheckerOps CheckM} {env : Env} :
    ∀ (n i : Nat) (e : Expr) (bs : List Expr) (s : Level),
      ConLeche.whnfTelescope ops env i n e = .ok (bs, s) → bs.length = n
  | 0, i, e, bs, s, h => by
    simp only [ConLeche.whnfTelescope, bind, Except.bind] at h
    split at h
    · simp at h
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      rfl
    · simp [throw, throwThe, MonadExceptOf.throw] at h
  | n + 1, i, e, bs, s, h => by
    simp only [ConLeche.whnfTelescope, bind, Except.bind] at h
    split at h
    · simp at h
    split at h
    · split at h
      · simp at h
      rename_i q hq
      obtain ⟨bs', s'⟩ := q
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simp [whnfTelescope_length n (i + 1) _ bs' s' hq]
    · simp [throw, throwThe, MonadExceptOf.throw] at h

/-- **A recorded member's family telescope is `nP + nIdx` binders over a sort**: its stored type
where that shows its telescope, else its reduct (`whnfTelescope`'s closed telescope). -/
theorem familyTelescope_sortTele {env : Env} {m : EnvModelS V env} {D : LfpDatumS V}
    (hD : D ∈ m.lfpBlocks) {c : Nat} (hc : c < D.k) {cv : ConstantVal} {caps : IndCaps}
    (hf : env.find? (D.member c) = some (.indInfo cv caps)) {tyC : Expr}
    (hfam : ConLeche.familyTelescope (pureOps .verified) env cv caps = .ok tyC) :
    SortTele (D.nP + D.nIdx c) tyC := by
  obtain ⟨-, -, hRd, -, -⟩ := m.lfp_ok D hD
  obtain ⟨cv', caps', hf', -, hcount, hshape, -⟩ := hRd c hc
  rw [hf] at hf'
  obtain ⟨rfl, rfl⟩ : cv = cv' ∧ caps = caps' := by simpa using hf'
  rw [hcount]
  rcases ConLeche.familyTelescope_cases hfam with ⟨hd, rfl⟩ | ⟨-, cvR, hr, rfl⟩
  · obtain ⟨hs, s, hb⟩ := hshape hd
    exact SortTele.of_piBody _ _ s hs hb
  · unfold ConLeche.reducedFormer at hr
    simp only [bind, Except.bind] at hr
    split at hr
    · simp at hr
    rename_i q hq
    obtain ⟨bs, s⟩ := q
    simp only [pure, Except.pure, Except.ok.injEq] at hr
    subst hr
    rw [← whnfTelescope_length _ 0 _ bs s hq]
    exact SortTele.closeTelescope bs 0 s

/-! ## Coverage -/

/-- **A recorded block, as the container case reads it** (`ContBlockOkS`), from its record and
the model's coverage. -/
theorem contBlockOkS_of {env : Env} {m : EnvModelS V env} {ex : List Name} (h : LfpCover m ex)
    {ctx : NestCtx} (hfind : ∀ n, ctx.find? n = env.find? n) {D : LfpDatumS V}
    (hD : D ∈ m.lfpBlocks) : ContBlockOkS env ctx D where
  lpsNodup := fun mm hmm => by
    obtain ⟨-, -, hRd, -, -⟩ := m.lfp_ok D hD
    obtain ⟨cv, caps, hf, hlps, -⟩ := hRd mm hmm
    obtain ⟨cv', caps', hf', hnd⟩ := (h.own D hD).lvlNodup mm hmm
    rw [hf] at hf'
    obtain ⟨rfl, rfl⟩ : cv = cv' ∧ caps = caps' := by simpa using hf'
    rw [← hlps]; exact hnd
  all := h.all D hD
  nP := fun c hc nP' L hL => by
    rw [nestContainer_ctx hfind] at hL
    obtain ⟨nP₁, L₁, hL₁, hlen, hj⟩ := (h.own D hD).ctors c hc
    rw [hL] at hL₁
    obtain ⟨rfl, rfl⟩ : nP' = nP₁ ∧ L = L₁ := by simpa using hL₁
    cases L with
    | nil =>
      obtain ⟨-, -, -, -, hnP, -⟩ := (h.own D hD).noCtors c hc nP' hL
      exact hnP.symm
    | cons x L =>
      obtain ⟨iT, hf⟩ := hj 0 (by simp)
      obtain ⟨-, -, -, ⟨-, hcr⟩, -⟩ := m.lfp_ok D hD
      obtain ⟨cv, iT', hf', -⟩ := hcr c hc 0 (by rw [← hlen]; simp)
      rw [hf] at hf'
      simp only [Option.some.injEq, ConstantInfo.ctorInfo.injEq] at hf'
      exact hf'.2.1
  nIdx := fun c hc hi us ds nI cty hlen hI => by
    obtain ⟨cvC, capsC, tyC, hfC, hfam, hF⟩ := ConLeche.nestInstType_inv hI
    rw [hfind] at hfC
    have hST := familyTelescope_sortTele hD hc hfC hfam
    have hST' : SortTele (ds.length + D.nIdx c) (tyC.instantiateLevelParams cvC.levelParams us) :=
      by rw [hlen]; exact SortTele.instLevels _ _ hST
    rw [hF.count]
    exact SortTele.piBinders _ _ (SortTele.instPisWith ds _ _ _ hST' hF.inst)
  nodup := h.nodup D hD
  wid := h.wid D hD
  ctors := fun c hc => by
    obtain ⟨nP', L, hL, hlen, hj⟩ := (h.own D hD).ctors c hc
    exact ⟨nP', L, by rw [nestContainer_ctx hfind]; exact hL, hlen, hj⟩

/-- **Coverage of the container kit** (the old `contCover_of`): the walk's context reads the
environment, every stored inductive off the walk's members is covered (`LfpCover` at the
members), every recorded block read as `ContBlockOkS` says. -/
theorem contCoverS_of {env : Env} {m : EnvModelS V env} {ex : List Name} (h : LfpCover m ex)
    {ctx : NestCtx} (hfind : ∀ n, ctx.find? n = env.find? n)
    (hex : ∀ n, ctx.names.contains n = false → n ∉ ex) : ContCoverS m ctx where
  find := hfind
  cover := fun n cv caps hf hn hq => h.cover n cv caps hf (hex n hn) hq
  block := fun _ hD => contBlockOkS_of h hfind hD

/-- **The root walk's coverage**: at a model covering every stored inductive but the block's
members. -/
theorem rootCtx_contCoverS {env₁ : Env} {m₁ : EnvModelS V env₁} {p : BlockShape}
    (h : LfpCover m₁ p.memberNames) : ContCoverS m₁ (rootCtx p env₁) :=
  contCoverS_of h (fun _ => rfl) fun n hn hmem => by
    have : (rootCtx p env₁).names.contains n = true := by
      rw [rootCtx_names]; exact List.elem_eq_true_of_mem hmem
    rw [this] at hn; exact Bool.noConfusion hn

end ConLeche.Model
