module

public import ConLeche.Verify.Locality.Install
import ConLeche.Verify.EnvWF

public section

/-!
# The positivity check, at two environments

The walk's context carries the environment's lookup, so the two runs are at two contexts that differ
in it alone (`NestCtx.at`).
-/

namespace ConLeche.Verify

variable {lim : Nat}

open ConLeche

variable {N : Name → Prop} {env₁ env₂ : Env}

/-- The context at an environment's lookup. -/
@[expose, reducible] def ctxAt (ctx : NestCtx) (env : Env) : NestCtx := { ctx with find? := env.find? }

/-- What the context holds is in `N`. -/
structure ScCtx (N : Name → Prop) (ctx : NestCtx) : Prop where
  names : ∀ n ∈ ctx.names, N n
  params : ScAll N ctx.params
  formers : ∀ cv ∈ ctx.formers, Sc N cv.type

@[expose] def ScKey (N : Name → Prop) (k : NestKey) : Prop := N k.cname ∧ ScAll N k.ds

@[expose] def ScHoles (N : Name → Prop) (prog : List NestHole) : Prop := ∀ h ∈ prog, ScKey N h.key

theorem ScHoles.nil : ScHoles N [] := fun _ h => nomatch h

/-- A recorded normal form. -/
@[expose] def ScNf (N : Name → Prop) (e : NestCtorNf) : Prop := ScAll N e.ds ∧ Sc N e.ty

/-- What later stages read of the walk's state. -/
@[expose] def ScState (N : Name → Prop) (st : NestState) : Prop := ∀ e ∈ st.ctorNfs, ScNf N e

theorem ScState.empty : ScState N {} := fun _ h => by simp at h

/-- What a walk of a type returns. -/
@[expose] def ScWalk (N : Name → Prop) (r : NestFieldKind × Expr × NestState) : Prop :=
  Sc N r.2.1 ∧ ScState N r.2.2

/-- Two walks to recurse into. -/
@[expose] def WalkSim (N : Name → Prop)
    (rec₂ rec₁ : List NestHole → Nat → Nat → Expr → NestState →
      CheckM (NestFieldKind × Expr × NestState)) : Prop :=
  ∀ (prog : List NestHole) (dep kb : Nat) (e : Expr) (st : NestState), ScHoles N prog → Sc N e →
    ScState N st → Sim (ScWalk N) (rec₂ prog dep kb e st) (rec₁ prog dep kb e st)

/-! ## The families' reads -/

theorem filterMap_congr' {α β : Type} {f g : α → Option β} : ∀ {l : List α},
    (∀ a ∈ l, f a = g a) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.filterMap_cons, List.filterMap_cons, h a List.mem_cons_self,
      filterMap_congr' fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem mem_of_mem_eraseDups : ∀ (k : Nat) {l : List Name} {n : Name}, l.length ≤ k →
    n ∈ l.eraseDups → n ∈ l
  | _, [], _, _, h => by simp at h
  | 0, _ :: _, _, hk, _ => by simp at hk
  | k + 1, a :: l, n, hk, h => by
    rw [List.eraseDups_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact List.mem_cons_self
    · refine List.mem_cons_of_mem _ (List.mem_filter.mp (mem_of_mem_eraseDups k ?_ h)).1
      exact Nat.le_trans (List.length_filter_le _ _) (by simpa using hk)

theorem mem_mapM_some {α β : Type} {f : α → Option β} : ∀ {l : List α} {r : List β},
    l.mapM f = some r → ∀ b ∈ r, ∃ a ∈ l, f a = some b
  | [], r, h, b, hb => by simp at h; subst h; exact nomatch hb
  | a :: l, r, h, b, hb => by
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨c, hc, cs, hcs, rfl⟩ := h
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨a, List.mem_cons_self, hc⟩
    · obtain ⟨a', ha', h'⟩ := mem_mapM_some hcs b hb
      exact ⟨a', List.mem_cons_of_mem _ ha', h'⟩

section
variable (hx : Agree N env₁ env₂)
include hx

theorem checkSpineAt_sim (d : Nat) : ∀ {t : Expr} {as : List Expr}, Sc N t → ScAll N as →
    Sim TT (checkSpineAt (pureOps (.verified lim)) env₂ d t as) (checkSpineAt (pureOps (.verified lim)) env₁ d t as)
  | _, [], _, _ => by simp only [checkSpineAt]; exact Sim.unit
  | t, a :: as, ht, ha => by
    have ⟨ha, has⟩ := scAll_cons.mp ha
    cases t with
    | forallE ty b =>
      simp only [checkSpineAt]
      refine SimR.bind (inferType_sim hx d ha) fun ta hta => ?_
      refine SimR.bind (isDefEq_sim hx d hta ht.1) fun v _ => ?_
      sim
      exact checkSpineAt_sim d (res_instantiate1 ha b 0 ht.2) has
    | _ => simp only [checkSpineAt]; exact SimR.err

theorem familyKeyCheck_sim (d : Nat) {c : Name} (hc : N c) (us : List Level) {ds : List Expr}
    (hd : ScAll N ds) :
    Sim TT (familyKeyCheck (pureOps (.verified lim)) env₂ env₂.find? d c us ds)
      (familyKeyCheck (pureOps (.verified lim)) env₁ env₁.find? d c us ds) := by
  unfold familyKeyCheck
  rw [hx.find hc]
  cases hf : env₁.find? c with
  | none => exact SimR.err
  | some ci =>
    cases ci <;> try exact SimR.err
    dsimp only
    sim
    refine SimR.bind (familyTelescope_sim hx (hx.type hc hf) _) fun ty hty => ?_
    exact checkSpineAt_sim hx d (res_inst _ _ hty) hd

theorem familyKeyChecks_sim (d : Nat) (us : List Level) {ds : List Expr} (hd : ScAll N ds) :
    ∀ {cs : List Name}, (∀ c ∈ cs, N c) →
    Sim TT (familyKeyChecks (pureOps (.verified lim)) env₂ env₂.find? d us ds cs)
      (familyKeyChecks (pureOps (.verified lim)) env₁ env₁.find? d us ds cs)
  | [], _ => Sim.unit
  | c :: _, h => SimR.bind (familyKeyCheck_sim hx d (h c List.mem_cons_self) us hd) fun _ _ =>
      familyKeyChecks_sim d us hd fun c hc => h c (List.mem_cons_of_mem _ hc)

/-- **A container's parameter count and constructors**: read at the container and at its
constructors. -/
theorem nestContainer_ext (ctx : NestCtx) {C : Name} (hC : N C) :
    nestContainer (ctxAt ctx env₂) C = nestContainer (ctxAt ctx env₁) C ∧
      ∀ q, nestContainer (ctxAt ctx env₁) C = some q → ScCtors N q.2 := by
  unfold nestContainer
  dsimp only
  rw [hx.find hC]
  cases hf : env₁.find? C with
  | none => exact ⟨rfl, fun _ h => nomatch h⟩
  | some ci =>
    cases ci <;> try exact ⟨rfl, fun _ h => nomatch h⟩
    rename_i cv caps
    dsimp only
    have hg := (hx.group hC hf).1
    have he : (caps.ctors.filterMap fun n => (env₂.find? n).bind (nestCtorEntry C)) =
        caps.ctors.filterMap fun n => (env₁.find? n).bind (nestCtorEntry C) := by
      refine filterMap_congr' fun n hn => ?_
      rw [hx.find (hg n hn)]
    rw [he]
    refine ⟨rfl, fun q hq => ?_⟩
    have hall : ∀ e ∈ caps.ctors.filterMap fun n => (env₁.find? n).bind (nestCtorEntry C),
        ScCV N e.1 := by
      intro e hm
      obtain ⟨n, hn, hm⟩ := List.mem_filterMap.mp hm
      simp only [Option.bind_eq_some_iff] at hm
      obtain ⟨ci, hci, hm⟩ := hm
      have hty := hx.type (hg n hn) hci
      have hname := Env.find?_name hci
      unfold nestCtorEntry at hm
      split at hm
      · split at hm
        · split at hm
          · split at hm
            · cases hm
              exact ⟨(show ConstantVal.name _ = n from hname) ▸ hg n hn, hty⟩
            · exact nomatch hm
          · exact nomatch hm
        · exact nomatch hm
      · exact nomatch hm
    revert hq hall
    generalize (caps.ctors.filterMap fun n => (env₁.find? n).bind (nestCtorEntry C)) = l
    intro hq hall
    cases l with
    | nil => cases hq; exact ScCtors.nil
    | cons a l =>
      cases hq
      intro c hc
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
      exact hall e he

theorem nestBlockOf_ext (ctx : NestCtx) {C : Name} (hC : N C) :
    nestBlockOf (ctxAt ctx env₂) C = nestBlockOf (ctxAt ctx env₁) C ∧
      ∀ n ∈ nestBlockOf (ctxAt ctx env₁) C, N n := by
  unfold nestBlockOf
  dsimp only
  rw [hx.find hC]
  cases hf : env₁.find? C with
  | none => exact ⟨rfl, fun _ h => nomatch h⟩
  | some ci =>
    cases ci with
    | indInfo cv caps => exact ⟨rfl, (hx.group hC hf).2⟩
    | _ => exact ⟨rfl, fun _ h => nomatch h⟩

theorem nestFrameMates_ext (ctx : NestCtx) {C : Name} (hC : N C) :
    nestFrameMates (ctxAt ctx env₂) C = nestFrameMates (ctxAt ctx env₁) C ∧
      ∀ n ∈ nestFrameMates (ctxAt ctx env₁) C, N n := by
  unfold nestFrameMates
  rw [(nestBlockOf_ext hx ctx hC).1]
  exact ⟨rfl, fun n hn => (nestBlockOf_ext hx ctx hC).2 n
    (mem_of_mem_eraseDups _ (Nat.le_refl _) (List.mem_filter.mp hn).1)⟩

theorem nestInstType_sim (ctx : NestCtx) (hi : Nat) {key : NestKey} (hk : ScKey N key) :
    Sim (fun q => Sc N q.2) (nestInstType (ctxAt ctx env₂) (pureOps (.verified lim)) env₂ hi key)
      (nestInstType (ctxAt ctx env₁) (pureOps (.verified lim)) env₁ hi key) := by
  unfold nestInstType
  dsimp only
  rw [hx.find hk.1]
  refine SimR.bind Sim.unwrap fun q hq => ?_
  have hty : Sc N q.1.type := by
    cases hf : env₁.find? key.cname with
    | none => simp [hf] at hq
    | some ci =>
      cases ci with
      | indInfo cv caps =>
        simp only [hf, Option.some.injEq] at hq
        subst hq
        exact hx.type hk.1 hf
      | _ => simp [hf] at hq
  sim
  refine SimR.bind (familyTelescope_sim hx hty _) fun tyC htyC => ?_
  sim
  rename_i ty hinst s _ _ _
  exact Sim.pure (show Sc N ty from sc_instPisWith hk.2 (res_inst _ _ htyC) hinst)

end

/-! ## Images -/

theorem hiAt_at (ctx : NestCtx) (env : Env) (n : Nat) : (ctxAt ctx env).hiAt n = ctx.hiAt n := rfl

theorem nestHoleAt_at (ctx : NestCtx) (env : Env) (prog : List NestHole) (i : Nat) :
    nestHoleAt (ctxAt ctx env) prog i = nestHoleAt ctx prog i := rfl

theorem nestHoleImg_at (ctx : NestCtx) (env : Env) : ∀ prog,
    nestHoleImg (ctxAt ctx env) prog = nestHoleImg ctx prog
  | [] => rfl
  | h :: prog => by
    funext i
    simp only [nestHoleImg, nestHoleImg_at ctx env prog]
    rfl

theorem nestCtorNf_at (ctx : NestCtx) (env : Env) :
    nestCtorNf (ctxAt ctx env) = nestCtorNf ctx := by
  funext prog hi us ds cv nds cur
  simp only [nestCtorNf, nestHoleImg_at]

theorem sc_nestHoleImg {ctx : NestCtx} (hc : ScCtx N ctx) : ∀ {prog : List NestHole},
    ScHoles N prog → ∀ i x, nestHoleImg ctx prog i = some x → Sc N x
  | [], _, i, x, h => by
    simp only [nestHoleImg] at h
    split at h
    · rename_i hi
      cases h
      refine res_mkAppN (res_const.mpr ?_) hc.params
      have hlt : i - ctx.nP < ctx.names.length := by
        have := hi.2; unfold NestCtx.hiAt at this; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      exact hc.names _ (List.getElem_mem hlt)
    · exact nomatch h
  | h' :: prog, hp, i, x, h => by
    have hrest := sc_nestHoleImg hc (prog := prog) fun q hq => hp q (List.mem_cons_of_mem _ hq)
    simp only [nestHoleImg] at h
    split at h
    · cases h
      have hk := hp h' List.mem_cons_self
      exact res_mkAppN (res_const.mpr hk.1)
        (scAll_map.mpr fun d hd => sc_replaceFVars hrest (hk.2 d hd))
    · exact hrest i x h

theorem sc_nestCtorNf {ctx : NestCtx} (hc : ScCtx N ctx) {prog : List NestHole}
    (hp : ScHoles N prog) (hi : Nat) (us : List Level) {ds : List Expr} (hd : ScAll N ds)
    (cv : ConstantVal) {nds : List Expr} (hn : ScAll N nds) {cur : Expr} (hcur : Sc N cur) :
    ScNf N (nestCtorNf ctx prog hi us ds cv nds cur) :=
  ⟨scAll_map.mpr fun d h => sc_replaceFVars (sc_nestHoleImg hc hp) (hd d h),
    sc_replaceFVars (sc_nestHoleImg hc hp) (sc_closeTelescope hn hcur)⟩

theorem sc_nestPhs (n : Nat) : ScAll N (nestPhs n) := scAll_map.mpr fun _ _ => trivial

theorem sc_nestCanonSub (names : List Name) (us : List Level) (n : Nat) :
    ∀ c v x, nestCanonSub names us n c v = some x → Sc N x := by
  intro c v x h
  unfold nestCanonSub at h
  split at h
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨_, -, rfl⟩ := h
    trivial
  · exact nomatch h

theorem sc_nestKeyMap {ds holes : List Expr} (hd : ScAll N ds) (hh : ScAll N holes) :
    ∀ i x, nestKeyMap ds holes i = some x → Sc N x := by
  intro i x h
  unfold nestKeyMap at h
  split at h
  · exact hd.get? h
  · exact hh.get? h

theorem sc_nestCrest {names : List Name} {us : List Level} {ds holes : List Expr} {cty x : Expr}
    (hd : ScAll N ds) (hh : ScAll N holes) (hc : Sc N cty)
    (h : nestCrest names us ds holes cty = some x) : Sc N x := by
  unfold nestCrest nestCanonCrest at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := h
  exact sc_replaceFVars (sc_nestKeyMap hd hh)
    (sc_replaceApps (sc_nestCanonSub _ _ _) _ _ (sc_instPisWith (sc_nestPhs _) hc hy))

/-! ## The walk -/

theorem nestFields_sim {rec₂ rec₁ : List NestHole → Nat → Nat → Expr → NestState →
      CheckM (NestFieldKind × Expr × NestState)} (hr : WalkSim N rec₂ rec₁) {prog : List NestHole}
    (hp : ScHoles N prog) (base : Nat) (err : CheckError) :
    ∀ (n j : Nat) {cur : Expr} {st : NestState}, Sc N cur → ScState N st →
    Sim (fun r => ScAll N r.2.1 ∧ Sc N r.2.2.1 ∧ ScState N r.2.2.2)
      (nestFields rec₂ prog base err n j cur st) (nestFields rec₁ prog base err n j cur st)
  | 0, _, _, _, hc, hs => Sim.pure ⟨scAll_nil, hc, hs⟩
  | n + 1, j, cur, st, hc, hs => by
    cases cur with
    | forallE a b =>
      simp only [nestFields]
      refine SimR.bind (hr _ _ _ _ _ hp hc.1 hs) fun r hr' => ?_
      refine SimR.bind (nestFields_sim hr hp base err n (j + 1) (res_open hc.1 hc.2) hr'.2)
        fun q hq => ?_
      exact Sim.pure ⟨scAll_cons.mpr ⟨hr'.1, hq.1⟩, hq.2⟩
    | _ => simp only [nestFields]; exact SimR.err

/-- A frame's outputs. -/
@[expose] def ScOuts (N : Name → Prop) (os : List (List NestFieldKind × Expr)) : Prop :=
  ∀ o ∈ os, Sc N o.2

section
variable (hx : Agree N env₁ env₂)
include hx

theorem nestCtors_sim {ctx : NestCtx} (hc : ScCtx N ctx)
    {rec₂ rec₁ : Expr → List NestHole → Nat → Nat → Expr → NestState →
      CheckM (NestFieldKind × Expr × NestState)} (hr : ∀ e, WalkSim N (rec₂ e) (rec₁ e))
    {prog : List NestHole} (hp : ScHoles N prog) (hi : Nat) (us : List Level) {ds : List Expr}
    (hd : ScAll N ds) (names : List Name) {holes : List Expr} (hh : ScAll N holes) :
    ∀ {cs : List (ConstantVal × Nat)} {st : NestState}, ScCtors N cs → ScState N st →
    Sim (fun r => ScOuts N r.1 ∧ ScState N r.2)
      (nestCtors (ctxAt ctx env₂) (pureOps (.verified lim)) env₂ rec₂ prog hi us ds names holes cs st)
      (nestCtors (ctxAt ctx env₁) (pureOps (.verified lim)) env₁ rec₁ prog hi us ds names holes cs st)
  | [], st, _, hs => Sim.pure ⟨(fun _ h => nomatch h), hs⟩
  | (cv, nF) :: cs, st, hcs, hs => by
    have ⟨hcv, hcs⟩ := scCtors_cons.mp hcs
    simp only [nestCtors, nestCtorNf_at]
    sim
    rename_i _ crest hcr
    have hcrest := sc_nestCrest hd hh (res_inst _ _ hcv.2) hcr
    refine SimR.bind (inferType_sim hx hi hcrest) fun ty hty => ?_
    refine SimR.bind (ensureSort_sim hx hi hty) fun _ _ => ?_
    refine SimR.bind (nestFields_sim (hr crest) hp hi _ nF 0 hcrest hs) fun r hr' => ?_
    obtain ⟨ks, nds, cur, st'⟩ := r
    obtain ⟨hnds, hcur, hst⟩ := hr'
    sim
    refine SimR.bind (nestCtors_sim hc hr hp hi us hd names hh hcs (st := { st' with
      ctorNfs := st'.ctorNfs.push (nestCtorNf ctx prog hi us ds cv nds cur) }) ?_)
      fun q hq => ?_
    · intro e he
      rcases Array.mem_push.mp he with he | rfl
      · exact hst e he
      · exact sc_nestCtorNf hc hp hi us hd cv hnds hcur
    · refine Sim.pure ⟨fun o ho => ?_, hq.2⟩
      rcases List.mem_cons.mp ho with rfl | ho
      · exact sc_closeTelescope hnds hcur
      · exact hq.1 o ho

theorem nestGroupCtors_sim (ctx : NestCtx) (nPc : Nat) : ∀ {cs : List Name}, (∀ c ∈ cs, N c) →
    Sim (ScCtors N) (nestGroupCtors (m := CheckM) (ctxAt ctx env₂) nPc cs)
      (nestGroupCtors (ctxAt ctx env₁) nPc cs)
  | [], _ => Sim.pure ScCtors.nil
  | c :: cs, h => by
    simp only [nestGroupCtors]
    have hc := nestContainer_ext hx ctx (h c List.mem_cons_self)
    rw [hc.1]
    refine SimR.bind Sim.unwrap fun q hq => ?_
    sim
    refine SimR.bind (nestGroupCtors_sim ctx nPc fun c hc => h c (List.mem_cons_of_mem _ hc))
      fun r hr => Sim.pure fun a ha => ?_
    rcases List.mem_append.mp ha with ha | ha
    · exact hc.2 q hq a ha
    · exact hr a ha

/-- A frame's group: its families, each with its instantiated type. -/
@[expose] def ScGroup (N : Name → Prop) (g : List (Name × Expr)) : Prop := ∀ p ∈ g, N p.1 ∧ Sc N p.2

theorem nestGrowGroup_sim (ctx : NestCtx) (hi : Nat) (us : List Level) {ds : List Expr}
    (hd : ScAll N ds) : ∀ {cs : List Name} {g : List (Name × Expr)}, (∀ c ∈ cs, N c) → ScGroup N g →
    Sim (ScGroup N) (nestGrowGroup (ctxAt ctx env₂) (pureOps (.verified lim)) env₂ hi us ds cs g)
      (nestGrowGroup (ctxAt ctx env₁) (pureOps (.verified lim)) env₁ hi us ds cs g)
  | [], _, _, hg => Sim.pure hg
  | c :: cs, g, h, hg => by
    simp only [nestGrowGroup]
    have hc := h c List.mem_cons_self
    refine SimR.bind (nestInstType_sim hx ctx hi (key := ⟨c, us, ds⟩) ⟨hc, hd⟩) fun q hq => ?_
    refine nestGrowGroup_sim ctx hi us hd (fun c hc => h c (List.mem_cons_of_mem _ hc)) fun p hp => ?_
    rcases List.mem_append.mp hp with hp | hp
    · exact hg p hp
    · obtain rfl := List.mem_singleton.mp hp
      exact ⟨hc, hq⟩

theorem nestFrameSorts_sim (s : Level) (hi : Nat) : ∀ {cs : List (ConstantVal × Nat)}
    {os : List (List NestFieldKind × Expr)}, ScOuts N os →
    Sim TT (nestFrameSorts (pureOps (.verified lim)) env₂ s hi cs os)
      (nestFrameSorts (pureOps (.verified lim)) env₁ s hi cs os)
  | [], _, _ => by unfold nestFrameSorts; exact Sim.unit
  | _ :: _, [], _ => by unfold nestFrameSorts; exact Sim.unit
  | c :: cs, o :: os, h => by
    simp only [nestFrameSorts]
    refine SimR.bind Sim.unwrap fun q hq => ?_
    have ⟨hf, _⟩ := sc_openPis (h o List.mem_cons_self) hq
    exact SimR.bind (checkStructFieldSortsI_sim hx _ _ _ _ _ hf _) fun _ _ =>
      nestFrameSorts_sim s hi fun o ho => h o (List.mem_cons_of_mem _ ho)

theorem nestFrame_sim {ctx : NestCtx} (hc : ScCtx N ctx)
    {rec₂ rec₁ : List NestHole → Nat → Nat → Expr → NestState →
      CheckM (NestFieldKind × Expr × NestState)} (hr : WalkSim N rec₂ rec₁)
    {prog : List NestHole} (hp : ScHoles N prog) (hi : Nat) (us : List Level) {ds : List Expr}
    (hd : ScAll N ds) (nPc : Nat) {g : List (Name × Expr)} (hg : ScGroup N g) {st : NestState}
    (hs : ScState N st) :
    Sim (ScState N) (nestFrame (ctxAt ctx env₂) (pureOps (.verified lim)) env₂ rec₂ prog hi us ds nPc g st)
      (nestFrame (ctxAt ctx env₁) (pureOps (.verified lim)) env₁ rec₁ prog hi us ds nPc g st) := by
  have hn : ∀ c ∈ g.map (·.1), N c := fun c hc => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
    exact (hg p hp).1
  unfold nestFrame
  refine SimR.bind (familyKeyChecks_sim hx hi us hd hn) fun _ _ => ?_
  refine SimR.bind (nestGroupCtors_sim hx ctx nPc hn) fun ctors hct => ?_
  refine SimR.bind (nestCtors_sim hx hc (fun _ => hr) (prog := _ ++ prog) ?_ _ us hd _ ?_ hct hs)
    fun r hr' => ?_
  · intro h hh
    rcases List.mem_append.mp hh with hh | hh
    · rw [List.mem_reverse, List.mem_mapIdx] at hh
      obtain ⟨i, hi', rfl⟩ := hh
      exact ⟨(hg _ (List.getElem_mem hi')).1, hd⟩
    · exact hp h hh
  · intro e he
    rw [List.mem_mapIdx] at he
    obtain ⟨i, hi', rfl⟩ := he
    exact (hg _ (List.getElem_mem hi')).2
  · refine SimR.ite (fun _ => ?_) fun _ => ?_
    · exact SimR.bind (nestFrameSorts_sim hx _ _ hr'.1) fun _ _ => Sim.pure hr'.2
    · exact Sim.pure hr'.2

theorem nestContNew_sim {ctx : NestCtx} (hc : ScCtx N ctx)
    {rec₂ rec₁ : List NestHole → Nat → Nat → Expr → NestState →
      CheckM (NestFieldKind × Expr × NestState)} (hr : WalkSim N rec₂ rec₁)
    {prog : List NestHole} (hp : ScHoles N prog) (kb : Nat) {n : Name} (hn : N n) (us : List Level)
    {ds : List Expr} (hd : ScAll N ds) (nPc : Nat) {cty : Expr} (ht : Sc N cty) {st : NestState}
    (hs : ScState N st) :
    Sim (fun r => ScState N r.2)
      (nestContNew (ctxAt ctx env₂) (pureOps (.verified lim)) env₂ rec₂ prog kb n us ds nPc cty st)
      (nestContNew (ctxAt ctx env₁) (pureOps (.verified lim)) env₁ rec₁ prog kb n us ds nPc cty st) := by
  have hw : ScHoles N (nestWalkStack ctx prog ds) := by
    unfold nestWalkStack; split
    · exact fun _ h => nomatch h
    · exact hp
  have hm := nestFrameMates_ext hx ctx hn
  unfold nestContNew
  rw [hm.1]
  refine SimR.bind (nestGrowGroup_sim hx ctx _ us hd hm.2 fun p hp => ?_) fun g hg => ?_
  · obtain rfl := List.mem_singleton.mp hp; exact ⟨hn, ht⟩
  · exact SimR.bind (nestFrame_sim hx hc hr hw _ us hd nPc hg (st := { st with active := _ }) hs)
      fun st' hst => Sim.pure hst

theorem nestContKey_sim {ctx : NestCtx} (hc : ScCtx N ctx)
    {rec₂ rec₁ : List NestHole → Nat → Nat → Expr → NestState →
      CheckM (NestFieldKind × Expr × NestState)} (hr : WalkSim N rec₂ rec₁)
    {prog : List NestHole} (hp : ScHoles N prog) (kb : Nat) {n : Name} (hn : N n) (us : List Level)
    {ds : List Expr} (hd : ScAll N ds) (nPc : Nat) {cty : Expr} (ht : Sc N cty) {st : NestState}
    (hs : ScState N st) :
    Sim (fun r => ScState N r.2)
      (nestContKey (ctxAt ctx env₂) (pureOps (.verified lim)) env₂ rec₂ prog kb n us ds nPc cty st)
      (nestContKey (ctxAt ctx env₁) (pureOps (.verified lim)) env₁ rec₁ prog kb n us ds nPc cty st) := by
  unfold nestContKey
  refine SimR.ite (fun _ => SimR.err) fun _ => ?_
  refine SimR.ite (fun _ => Sim.pure hs) fun _ => ?_
  exact nestContNew_sim hx hc hr hp kb hn us hd nPc ht hs

theorem nestCont_sim {ctx : NestCtx} (hc : ScCtx N ctx)
    {rec₂ rec₁ : List NestHole → Nat → Nat → Expr → NestState →
      CheckM (NestFieldKind × Expr × NestState)} (hr : WalkSim N rec₂ rec₁)
    {prog : List NestHole} (hp : ScHoles N prog) (kb : Nat) {n : Name} (hn : N n) (us : List Level)
    {args : List Expr} (ha : ScAll N args) {st : NestState} (hs : ScState N st) :
    Sim (fun r => ScState N r.2)
      (nestCont (ctxAt ctx env₂) (pureOps (.verified lim)) env₂ rec₂ prog kb n us args st)
      (nestCont (ctxAt ctx env₁) (pureOps (.verified lim)) env₁ rec₁ prog kb n us args st) := by
  unfold nestCont
  rw [(nestContainer_ext hx ctx hn).1]
  refine SimR.bind Sim.unwrap fun q _ => ?_
  sim
  refine SimR.bind (nestInstType_sim hx ctx _ (key := ⟨n, us, args.take q.1⟩) ⟨hn, ha.take _⟩)
    fun ni hni => ?_
  refine SimR.ite (fun _ => ?_) fun _ => SimR.err
  exact nestContKey_sim hx hc hr hp kb hn us (ha.take _) _ hni hs

theorem nestPos_sim {ctx : NestCtx} (hc : ScCtx N ctx) : ∀ fuel, WalkSim N
    (nestPos (pureOps (.verified lim)) env₂ (ctxAt ctx env₂) fuel)
    (nestPos (pureOps (.verified lim)) env₁ (ctxAt ctx env₁) fuel)
  | 0 => fun _ _ _ _ _ _ _ _ => SimR.err
  | fuel + 1 => by
    intro prog dep kb e st hp he hs
    simp only [nestPos, hiAt_at, nestHoleAt_at]
    refine SimR.bind (whnf_sim hx dep he) fun w hw => ?_
    refine SimR.ite (fun _ => ?_) fun _ => ?_
    · refine Sim.pure (show ScWalk N _ from ⟨?_, hs⟩)
      by_cases hoc : e.nestOcc ctx.names ctx.nP (ctx.hiAt prog.length) = true
      · simp only [hoc, ↓reduceIte]; exact hw
      · simp only [hoc]; exact he
    have hcont : ∀ {n : Name} {us : List Level}, w.getAppFn = .const n us → Sim (ScWalk N)
        (do let (k, st) ← nestCont (ctxAt ctx env₂) (pureOps (.verified lim)) env₂
              (nestPos (pureOps (.verified lim)) env₂ (ctxAt ctx env₂) fuel) prog kb n us w.getAppArgs st
            pure (k, w, st))
        (do let (k, st) ← nestCont (ctxAt ctx env₁) (pureOps (.verified lim)) env₁
              (nestPos (pureOps (.verified lim)) env₁ (ctxAt ctx env₁) fuel) prog kb n us w.getAppArgs st
            pure (k, w, st)) := fun hfn =>
      SimR.bind (nestCont_sim hx hc (nestPos_sim hc fuel) hp kb (res_head hw hfn) _
        (res_getAppArgs hw) hs) fun r hr => Sim.pure ⟨hw, hr⟩
    cases w with
    | forallE a b =>
      dsimp only
      sim
      refine SimR.bind (nestPos_sim hc fuel _ (dep + 1) (kb + 1) _ _ hp (res_open hw.1 hw.2) hs)
        fun r hr => Sim.pure ⟨⟨hw.1, res_abstract1 _ _ _ hr.1⟩, hr.2⟩
    | _ =>
      dsimp only
      split
      · split
        · exact SimR.ite (fun _ => Sim.pure (show ScWalk N _ from ⟨hw, hs⟩)) fun _ => SimR.err
        · exact SimR.err
      · rename_i hfn
        sim
        exact hcont hfn
      · exact SimR.err

/-! ## The block's walks -/

theorem nestRoot_sim {ctx : NestCtx} (hc : ScCtx N ctx) {holes : List Expr} (hh : ScAll N holes) :
    ∀ {css : List (List (ConstantVal × Nat))} {st : NestState}, (∀ cs ∈ css, ScCtors N cs) →
    ScState N st →
    Sim (fun r => (∀ os ∈ r.1, ScOuts N os) ∧ ScState N r.2)
      (nestRoot (pureOps (.verified lim)) env₂ (ctxAt ctx env₂) holes css st)
      (nestRoot (pureOps (.verified lim)) env₁ (ctxAt ctx env₁) holes css st)
  | [], _, _, hs => Sim.pure ⟨(fun _ h => nomatch h), hs⟩
  | cs :: css, st, h, hs => by
    simp only [nestRoot]
    refine SimR.bind (nestCtors_sim hx hc (fun e => nestPos_sim hx hc _) ScHoles.nil _ _
      hc.params _ hh (h cs List.mem_cons_self) hs) fun r hr => ?_
    refine SimR.bind (nestRoot_sim hc hh (fun c hc => h c (List.mem_cons_of_mem _ hc)) hr.2)
      fun q hq => Sim.pure ⟨fun o ho => ?_, hq.2⟩
    rcases List.mem_cons.mp ho with rfl | ho
    · exact hr.1
    · exact hq.1 o ho

theorem nestSeeds_sim {ctx : NestCtx} (hc : ScCtx N ctx) :
    ∀ {ks : List (NestKey × Nat)} {st : NestState}, (∀ k ∈ ks, ScKey N k.1) → ScState N st →
    Sim (ScState N) (nestSeeds (pureOps (.verified lim)) env₂ (ctxAt ctx env₂) ks st)
      (nestSeeds (pureOps (.verified lim)) env₁ (ctxAt ctx env₁) ks st)
  | [], _, _, hs => Sim.pure hs
  | (key, nPc) :: ks, st, h, hs => by
    have hk := h _ List.mem_cons_self
    simp only [nestSeeds]
    refine SimR.bind (nestInstType_sim hx ctx _ hk) fun q hq => ?_
    refine SimR.bind (nestContKey_sim hx hc (nestPos_sim hx hc _) ScHoles.nil 0 hk.1 _
      hk.2 _ hq hs) fun r hr => ?_
    exact nestSeeds_sim hc (fun k hk => h k (List.mem_cons_of_mem _ hk)) hr

theorem checkAbsCtorSorts_sim (ctx : NestCtx) : ∀ {cs : List (ConstantVal × Nat)}
    {os : List (List NestFieldKind × Expr)}, ScOuts N os →
    Sim TT (checkAbsCtorSorts (pureOps (.verified lim)) env₂ (ctxAt ctx env₂) cs os)
      (checkAbsCtorSorts (pureOps (.verified lim)) env₁ (ctxAt ctx env₁) cs os)
  | [], _, _ => by unfold checkAbsCtorSorts; exact Sim.unit
  | _ :: _, [], _ => by unfold checkAbsCtorSorts; exact Sim.unit
  | c :: cs, o :: os, h => by
    simp only [checkAbsCtorSorts]
    sim
    rename_i _ q hq
    have ⟨hf, _⟩ := sc_openPis (h o List.mem_cons_self) hq
    exact SimR.bind (checkStructFieldSortsI_sim hx _ _ _ _ _ hf _) fun _ _ =>
      checkAbsCtorSorts_sim ctx fun o ho => h o (List.mem_cons_of_mem _ ho)

theorem checkAbsCtorSortsAll_sim (ctx : NestCtx) : ∀ {css : List (List (ConstantVal × Nat))}
    {oss : List (List (List NestFieldKind × Expr))}, (∀ os ∈ oss, ScOuts N os) →
    Sim TT (checkAbsCtorSortsAll (pureOps (.verified lim)) env₂ (ctxAt ctx env₂) css oss)
      (checkAbsCtorSortsAll (pureOps (.verified lim)) env₁ (ctxAt ctx env₁) css oss)
  | [], _, _ => by unfold checkAbsCtorSortsAll; exact Sim.unit
  | _ :: _, [], _ => by unfold checkAbsCtorSortsAll; exact Sim.unit
  | c :: cs, o :: os, h => by
    simp only [checkAbsCtorSortsAll]
    exact SimR.bind (checkAbsCtorSorts_sim hx ctx (h o List.mem_cons_self)) fun _ _ =>
      checkAbsCtorSortsAll_sim ctx fun o ho => h o (List.mem_cons_of_mem _ ho)

omit hx in
theorem sc_nestHoles {ctx : NestCtx} (hc : ScCtx N ctx) {holes : List Expr}
    (h : nestHoles ctx = some holes) : ScAll N holes := by
  unfold nestHoles at h
  intro e he
  obtain ⟨i, -, hi⟩ := mem_mapM_some h e he
  split at hi
  · rename_i cv hcv
    simp only [Option.map_eq_some_iff] at hi
    obtain ⟨x, hx, rfl⟩ := hi
    exact show Sc N x from sc_instPisWith hc.params (hc.formers cv (List.mem_of_getElem? hcv)) hx
  · exact nomatch hi

end

end ConLeche.Verify
