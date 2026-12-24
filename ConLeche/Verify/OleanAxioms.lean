module

public import ConLeche.IsModelOfSolved
public import ConLeche.Verify.OleanInput
public import ConLeche.Verify.Driver.Oleans
import ConLeche.Verify.Frontend.Olean.Lazy
import ConLeche.Verify.Frontend.Olean.Reads

public section

/-!
# The axioms of the reader's records are those of the closure's constants

The reader merges the constants of an import closure and builds a declaration of each, an inductive
block's from the block's constants.  `readOleansAt_axioms`: what one of these declarations depends on
(`AxiomOf`), with the theorems' values in place, the constants it is made of depend on
(`EntryAxiomOf`), whichever copy of a theorem the merge kept.
-/

namespace ConLeche.Frontend.Olean

open ConLeche ConLeche.Cached ConLeche.Driver

/-- **A merged constant is one of the closure**, a theorem's value a reference to where its file has
it. -/
@[expose] def ReadOf (sp : Roots) (fs : FS) (values : Array ModRef) (e' : CEntry)
    (c : CEntryF Name Expr) : Prop :=
  (e'.kind.tag ≠ 2 ∧ e'.toCEntryF = c) ∨ (e'.toCEntryF.cv = c.cv ∧ ∃ v code all, e'.kind = .thm (.bvar code) all ∧
    c.kind = .thm v all ∧ ValueAt sp fs values code v)

theorem ReadOf.name {sp : Roots} {fs : FS} {values : Array ModRef} {e' : CEntry}
    {c : CEntryF Name Expr} (h : ReadOf sp fs values e' c) : e'.name = c.name := by
  rcases h with ⟨-, h⟩ | ⟨h, -⟩
  · rw [← h]
  · exact congrArg ConstantVal.name h

/-! ## The walk stays in the closure -/

/-- A module the roots reach through imports, as the walk reads them. -/
inductive Reached (sp : Roots) (fs : FS) (roots : Array Name) : Name → Prop
  | root {r} : r ∈ roots → Reached sp fs roots r
  | step {m imps i} : Reached sp fs roots m → ModelIO.CanGive (moduleImports sp m) fs (.ok imps) →
      i ∈ imps → Reached sp fs roots i.module

theorem closureGo_reached {sp : Roots} {fs : FS} {roots : Array Name} :
    ∀ (fuel : Nat) (stack : List (Name × Bool)) (seen done : Std.HashSet Name) (out res : Array Name)
      (T T' : Roots) {hs hs' : HS}, T.Ok fs → T.bare = sp →
      (∀ x ∈ stack, Reached sp fs roots x.1) → (∀ m ∈ out, Reached sp fs roots m) →
      (closureGo T fuel stack seen done out : ModelIO _) fs hs (.ok (.ok (res, T'))) hs' →
      ∀ m ∈ res, Reached sp fs roots m := by
  intro fuel
  induction fuel with
  | zero =>
    intro stack seen done out res T T' hs hs' hT hTp hst hout h
    cases stack with
    | nil =>
      simp only [closureGo, ModelIO.pure_iff, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, -⟩ := h
      exact hout
    | cons x t => simp [closureGo] at h
  | succ fuel ih =>
    intro stack seen done out res T T' hs hs' hT hTp hst hout h
    match stack, hst, h with
    | [], _, h =>
      simp only [closureGo, ModelIO.pure_iff, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, -⟩ := h
      exact hout
    | (m, true) :: rest, hst, h =>
      simp only [closureGo] at h
      refine ih rest _ _ _ res T T' hT hTp (fun x hx => hst x (List.mem_cons_of_mem _ hx))
        (fun x hx => ?_) h
      rcases Array.mem_push.mp hx with hx | rfl
      · exact hout x hx
      · exact hst _ List.mem_cons_self
    | (m, false) :: rest, hst, h =>
      simp only [closureGo] at h
      split at h
      · exact ih rest _ _ _ res T T' hT hTp (fun x hx => hst x (List.mem_cons_of_mem _ hx)) hout h
      · simp only [ModelIO.bind_ok] at h
        obtain ⟨T₁, _, hT₁, h⟩ := h
        obtain ⟨hT₁ok, hT₁p⟩ := Roots.resolve_ok hT hT₁
        obtain ⟨y, _, hy, h⟩ := h
        rcases y with e | imps
        · simp at h
        · simp only at h
          cases hf : (imps.map (·.module)).find?
              (fun i => (seen.insert m).contains i && !done.contains i) with
          | some c =>
            simp only [hf] at h
            simp at h
          | none =>
            simp only [hf] at h
            have hy' : ModelIO.CanGive (moduleImports sp m) fs (.ok imps) := by
              have := (moduleImports_sub hT₁ok m).canGive ⟨_, _, hy⟩
              rwa [hT₁p, hTp] at this
            refine ih _ _ _ _ res T₁ T' hT₁ok (hT₁p.trans hTp) (fun x hx => ?_) hout h
            rcases List.mem_append.mp hx with hx | hx
            · obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hx
              have hn := Array.mem_toList_iff.mp (List.mem_filter.mp hn).1
              obtain ⟨i, hi, rfl⟩ := Array.mem_map.mp hn
              exact .step (hst (m, false) List.mem_cons_self) hy' hi
            · rcases List.mem_cons.mp hx with rfl | hx
              · exact hst (m, false) List.mem_cons_self
              · exact hst x (List.mem_cons_of_mem _ hx)

/-- **What the walk reads is the closure**, where every module of the closure has its view. -/
theorem Reached.inClosure {sp : Roots} {fs : FS} {roots : Array Name}
    (hv : ∀ m, InClosure sp fs roots m → ∃ d, ViewOf sp fs m d) {m : Name}
    (h : Reached sp fs roots m) : InClosure sp fs roots m := by
  induction h with
  | root h => exact .root h
  | @step m imps i _ hi hm ih =>
    obtain ⟨d, hd⟩ := hv m ih
    obtain ⟨_, _, hr⟩ := readView_of_viewOf hd
    have : d.imports = imps := by simpa using ((moduleImports_of_view hr).eq hi).symm
    exact .step ih hd (this ▸ hm)

/-! ## The merged constants -/

/-- **Every merged constant is read off a module of the closure.** -/
theorem merged_source {sp : Roots} (hsp : sp.bare = sp) {roots : Array Name} {jobs : Nat}
    {pace : Pace} {lenient homes : Bool} {fs : FS} {rd : OleanRead} {hs hs' : HS}
    (h : (readOleansAt sp roots none jobs pace lenient homes : ModelIO _) fs hs (.ok (.ok rd)) hs')
    (hv : ∀ code ∈ rd.valueCodes, ∃ e, ValueAt sp fs rd.values code e) {n : Name} {e' : CEntry}
    (he : rd.merged.map[n]? = some e') :
    ∃ c, ClosureEntry sp fs roots c ∧ ReadOf sp fs rd.values e' c := by
  have hviews := readOleansAt_views hsp h hv
  obtain ⟨order, ls, mg, rs, ⟨T, ⟨_, _, ho⟩, -, -, -⟩, h1, h2, -, -, -, hm, -, -, -, hvals, hmg, -⟩ :=
    readOleansAt_ok hsp h
  subst hmg
  obtain ⟨-, l, hl, hel⟩ := (mergeAll_ok hm).2.1 n e' he
  have hl : l ∈ ls := by simpa using hl
  obtain ⟨i, f, hzip, hf, hload⟩ := h2 l hl
  have hcl : InClosure sp fs roots l.name := by
    refine Reached.inClosure hviews (closureGo_reached closureFuel _ {} {} #[] order sp T
      (hsp ▸ Roots.ok_bare fs sp) hsp (fun x hx => ?_) (fun _ h => by simp at h) ho _ ?_)
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      exact .root (Array.mem_toList_iff.mp hr)
    · rw [← Array.mem_toList_iff, ← h1]
      exact List.mem_map_of_mem hl
  obtain ⟨d, hd⟩ := hviews _ hcl
  obtain ⟨f', hf', hview⟩ := hd
  obtain rfl := readFiles_unique hf hf'
  obtain ⟨r, a, sk, skels, hreg, -, hsk, hskels, -, -, hlazy⟩ := loadAt_spec hload
  obtain ⟨sk', hsk', hspec⟩ := view_parts hreg hview
  rw [hsk] at hsk'
  cases hsk'
  obtain ⟨s, hs1, hent⟩ := hlazy.to_skel e' (Array.mem_toList_iff.mpr hel)
  obtain ⟨loc, hloc, hls⟩ := mapM_mem_inv hskels hs1
  obtain ⟨c, hc, hcs⟩ := mapM_mem hspec hloc
  obtain ⟨s', hs2, hs3⟩ := constSpec_parts hcs
  rw [hls] at hs2
  cases hs2
  refine ⟨c, ⟨_, d, hcl, ⟨f, hf, hview⟩, by simpa using hc⟩, ?_⟩
  by_cases h2c : c.kind.tag = 2
  · cases hck : c.kind with
    | thm v all =>
      obtain ⟨hn, hlp, hty, hth⟩ := lazyEntry_of_spec hs3 hent
      obtain ⟨p, g, all', hsk', hek, hv', hg⟩ := hth v all hck
      obtain ⟨p', g', all₀, hsk'', hw, hg', hi, -⟩ := lazyEntry_thm hent hek
      refine .inr ⟨by simp only [CEntryF.cv, hn, hlp, hty], v, g * refBase + i, all, hek, hck, ?_⟩
      have hzi : order.toList[i]? = some l.name := List.mem_zipIdx_iff_getElem?.mp hzip
      rw [← h1] at hzi
      simp only [List.getElem?_map, Option.map_eq_some_iff] at hzi
      obtain ⟨y, hy, hyn⟩ := hzi
      refine ⟨⟨y.name, y.frontier⟩, f, r, a, ?_, hyn ▸ hf, hreg, ?_⟩
      · rw [(refParts hi).1, hvals]
        simp only [Array.getElem?_map, List.getElem?_toArray, hy, Option.map_some]
      · rw [(refParts hi).2]
        simpa only [exprP, hg] using hv'
    | _ => rw [hck] at h2c; simp [CKindF.tag] at h2c
  · have he := lazyEntry_eq_of_spec hs3 hent h2c
    exact .inl ⟨by rw [← he] at h2c; exact h2c, he⟩

/-! ## An inductive block's constants depend on each other -/

/-- One step of a dependence between merged constants. -/
@[expose] def Link (a b : CEntry) : Prop :=
  b.name ∈ a.toCEntryF.mentions ∨ b.toCEntryF.RecursorOf a.toCEntryF

/-- **A block's constants, reached from its first type and back**: `z` is stored, a block's constant, and
within two steps of `c0` in each direction. -/
structure Member (mg : Merged) (c0 z : CEntry) : Prop where
  first : Stored mg c0 ∧ 5 ≤ c0.kind.tag
  stored : Stored mg z
  tag : 5 ≤ z.kind.tag
  up : ∃ t, Stored mg t ∧ 5 ≤ t.kind.tag ∧ (Link z t ∨ t = z) ∧ (Link t c0 ∨ t = c0)
  down : ∃ t, Stored mg t ∧ 5 ≤ t.kind.tag ∧ (Link c0 t ∨ t = c0) ∧ (Link t z ∨ t = z)

theorem isInd_mentions {c : CEntry} {all cs : List Name} (h : IsInd c all cs) :
    ∀ n ∈ all ++ cs, n ∈ c.toCEntryF.mentions := by
  obtain ⟨np, ni, nn, ir, iu, irf, hk⟩ := h
  intro n hn
  unfold CEntryF.mentions
  simp only [hk]
  exact List.mem_append_right _ hn

/-- **What a declaration of the reader is made of**: one merged constant, or a block's. -/
theorem decl_made {mg : Merged} {ds : Array Declaration} (F : MergeFacts mg ds) {d : Declaration}
    (hd : d ∈ ds) : (∃ e, Stored mg e ∧ entryDecl e = some d) ∨
      ∃ block nP c0, d = .indDecl block nP ∧ ∀ x ∈ block, ∃ z, Member mg c0 z ∧
        x.name = z.name ∧ ∀ n ∈ x.mentions, n ∈ z.toCEntryF.mentions := by
  have hG := blocksOk_good F.blocks F.order
  have hst : ∀ {n : Name} {c : CEntry}, mg.map[n]? = some c → Stored mg c := fun {n c} h => by
    unfold Stored; rw [F.names n c h]; exact h
  rcases declsOf_from F.names F.decls hd with h | ⟨ts, cts, rs, hr, -, hdr⟩
  · exact .inl h
  have hinds : ∀ r ∈ (emitAll mg mg.order).out, IndOk mg (recMapOf mg) (emitAll mg mg.order) r :=
    emitLoop_inds mg (recMapOf mg) (mg.order.toList.map Work.visit) {} (fun w hw => by
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp hw; trivial) (fun r hr => by simp at hr)
  obtain ⟨tys, ctors, recs, ⟨n0, c0, np0, ni0, all0, cs0, nn0, ir0, iu0, irf0, hc0, hk0, rfl, rfl,
    rfl⟩, h1, h2, h3⟩ := hinds _ hr
  obtain ⟨block, nP, rfl, -, -, -, hfrom⟩ :=
    declOfF_ind_records hdr (tys_res h1) (ctors_res h2) (recs_res h3)
  refine .inr ⟨block, nP, c0, rfl, fun x hx => ?_⟩
  obtain ⟨c, hc, hxn, hxm⟩ := hfrom x hx
  have hI0 : IsInd c0 all0 cs0 := ⟨_, _, _, _, _, _, hk0⟩
  have hs0 := hst hc0
  have hn0 : c0.name = n0 := F.names n0 c0 hc0
  obtain ⟨hself, hall, -⟩ := hG.ind hc0 hI0
  -- a type of the block, one step from the first and back
  have ty : ∀ t, t ∈ blockTys mg all0 → Stored mg t ∧ 5 ≤ t.kind.tag ∧ Link t c0 ∧ Link c0 t ∧
      ∃ cs, IsInd t all0 cs := by
    intro t ht
    obtain ⟨y, hy, hyt⟩ := List.mem_filterMap.mp ht
    obtain ⟨m, cs', hm, hmI, -⟩ := hall y hy
    rw [hyt] at hm; cases hm
    have hyn := F.names y t hyt
    refine ⟨hst hyt, ?_, .inl (isInd_mentions hmI _ (List.mem_append_left _ (hn0 ▸ hself))),
      .inl (isInd_mentions hI0 _ (List.mem_append_left _ (hyn ▸ hy))), cs', hmI⟩
    obtain ⟨_, _, _, _, _, _, hk⟩ := hmI
    rw [hk]; simp [CKindF.tag]
  have h02 : 5 ≤ c0.kind.tag := by rw [hk0]; simp [CKindF.tag]
  rcases List.mem_append.mp hc with hc | hc
  · rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hc
      obtain ⟨a1, a2, a3, a4, -⟩ := ty z (List.mem_filter.mp hz).1
      exact ⟨z, ⟨⟨hs0, h02⟩, a1, a2, ⟨z, a1, a2, .inr rfl, .inl a3⟩, ⟨c0, hs0, h02, .inr rfl, .inl a4⟩⟩,
        hxn, hxm⟩
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hc
      obtain ⟨t, ht, hz'⟩ := List.mem_flatMap.mp (List.mem_filter.mp hz).1
      obtain ⟨a1, a2, a3, a4, cs, hI⟩ := ty t ht
      have hI' := hI
      obtain ⟨_, _, _, _, _, _, hk⟩ := hI'
      rw [hk] at hz'
      obtain ⟨y, hy, hyz⟩ := List.mem_filterMap.mp hz'
      have hyn := F.names y z hyz
      obtain ⟨m, hm, ⟨cidx, np, nf, iu, hmk⟩, -⟩ := (hG.ind a1 hI).2.2 y hy
      rw [hyz] at hm; cases hm
      have hz2 : 5 ≤ z.kind.tag := by rw [hmk]; simp [CKindF.tag]
      refine ⟨z, ⟨⟨hs0, h02⟩, hst hyz, hz2, ⟨t, a1, a2, .inl (.inl ?_), .inl a3⟩,
        ⟨t, a1, a2, .inl a4, .inl (.inl (isInd_mentions hI _
          (List.mem_append_right _ (hyn ▸ hy))))⟩⟩, hxn, hxm⟩
      unfold CEntryF.mentions
      simp [hmk]
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hc
    have hz1 := (List.mem_filter.mp hz).1
    rw [blockRecs_order mg F.nodup n0] at hz1
    obtain ⟨y, hy, hyz⟩ := List.mem_filterMap.mp hz1
    have hu := (List.mem_filter.mp hy).2
    simp only [hyz, Option.any_some, recUnder] at hu
    split at hu
    · rename_i all np ni nmo nmi rules k iu hzk
      have hmem : n0 ∈ all := List.contains_iff_mem.mp hu
      have hz2 : 5 ≤ z.kind.tag := by rw [hzk]; simp [CKindF.tag]
      refine ⟨z, ⟨⟨hs0, h02⟩, hst hyz, hz2, ⟨z, hst hyz, hz2, .inr rfl, .inl (.inl ?_)⟩,
        ⟨c0, hs0, h02, .inr rfl, .inl (.inr ⟨all, np, ni, nmo, nmi, rules, k, iu, hzk,
          hn0 ▸ hmem⟩)⟩⟩, hxn, hxm⟩
      unfold CEntryF.mentions
      simp only [hzk, hn0]
      exact List.mem_append_right _ (List.mem_append_left _ hmem)
    · exact nomatch hu

/-! ## The records' axioms -/

/-- The declaration of one merged constant: its name, and what it mentions once the value of a theorem
is in place. -/
theorem entryDecl_facts {sp : Roots} {fs : FS} {values : Array ModRef} {e : CEntry}
    {c : CEntryF Name Expr} (hr : ReadOf sp fs values e c) {d : Declaration}
    (hd : entryDecl e = some d) : d.names = [e.name] ∧
      (∀ n ∈ (fillDecl (fillOf sp fs values) d).mentions, n ∈ c.mentions) ∧
      ∀ a, d = .axiomDecl a → (∃ u, c.kind = .ax u) ∧ c.cv = a := by
  rcases e with ⟨⟨name, lps, type, kind⟩, u⟩
  have ty : ∀ n ∈ type.readNames, n ∈ c.mentions := by
    have : c.type = type := by
      rcases hr with ⟨-, h⟩ | ⟨h, -⟩
      · rw [← h]
      · exact (congrArg ConstantVal.type h).symm
    intro n hn
    exact List.mem_append_left _ (this ▸ hn)
  have own : kind.tag ≠ 2 → c = ⟨name, lps, type, kind⟩ := by
    intro h
    rcases hr with ⟨-, h'⟩ | ⟨-, v, code, all, hk, -⟩
    · exact h'.symm
    · simp only at hk; rw [hk] at h; exact absurd rfl h
  cases kind with
  | ax u =>
    simp only [entryDecl, Option.some.injEq] at hd
    subst hd
    obtain rfl := own (by simp [CKindF.tag])
    exact ⟨rfl, ty, fun a h => by cases h; exact ⟨⟨u, rfl⟩, rfl⟩⟩
  | defn v h s =>
    obtain rfl := own (by simp [CKindF.tag])
    by_cases hs : s = "safe"
    · subst hs
      simp only [entryDecl, Option.some.injEq] at hd
      subst hd
      exact ⟨rfl, fun n hn => hn, fun a h => nomatch h⟩
    · simp [entryDecl, hs] at hd
  | thm v all =>
    simp only [entryDecl, Option.some.injEq] at hd
    subst hd
    refine ⟨rfl, fun n hn => ?_, fun a h => nomatch h⟩
    rcases List.mem_append.mp hn with hn | hn
    · exact ty n hn
    · rcases hr with ⟨h, -⟩ | ⟨-, w, code, all', hk, hck, hv⟩
      · exact absurd rfl h
      · simp only [CKindF.thm.injEq] at hk
        obtain ⟨rfl, -⟩ := hk
        rw [fillOf_value hv] at hn
        unfold CEntryF.mentions
        rw [hck]
        exact List.mem_append_right _ hn
  | opaq v b =>
    obtain rfl := own (by simp [CKindF.tag])
    simp only [entryDecl, Option.some.injEq] at hd
    subst hd
    exact ⟨rfl, fun n hn => hn, fun a h => nomatch h⟩
  | quot k =>
    obtain rfl := own (by simp [CKindF.tag])
    simp only [entryDecl] at hd
    split at hd
    all_goals first
      | (rename_i heq; cases heq; done)
      | (simp only [Option.some.injEq] at hd; subst hd; exact ⟨rfl, ty, fun _ h => nomatch h⟩)
      | (cases hd; done)
  | _ => exact nomatch hd

/-- **A reading of the closure's constants, and the matching one of the records**: `H` of a constant is
what `K` makes of its record, with a theorem's value in place.  A block is read as it is. -/
structure Reading (sp : Roots) (fs : FS) (values : Array ModRef)
    (H : CEntryF Name Expr → CEntryF Name Expr) (K : Declaration → Declaration) : Prop where
  name : ∀ c, (H c).name = c.name
  block : ∀ c, 5 ≤ c.kind.tag → H c = c
  names : ∀ d, (K d).names = d.names
  blockK : ∀ b n, K (.indDecl b n) = .indDecl b n
  one : ∀ {e : CEntry} {c d}, ReadOf sp fs values e c → entryDecl e = some d →
    (∀ n ∈ (K (fillDecl (fillOf sp fs values) d)).mentions, n ∈ (H c).mentions) ∧
    ∀ a, K (fillDecl (fillOf sp fs values) d) = .axiomDecl a → (∃ u, (H c).kind = .ax u) ∧ (H c).cv = a

/-- The constants as they stand. -/
theorem Reading.plain (sp : Roots) (fs : FS) (values : Array ModRef) :
    Reading sp fs values id id where
  name _ := rfl
  block _ _ := rfl
  names _ := rfl
  blockK _ _ := rfl
  one hr hd := by
    obtain ⟨-, h2, h3⟩ := entryDecl_facts hr hd
    exact ⟨h2, fun a h => h3 a (by cases ‹Declaration› <;> first | exact h | exact nomatch h)⟩

/-- The value of a constant's declaration is the constant's. -/
theorem entryDecl_value {sp : Roots} {fs : FS} {values : Array ModRef} {e : CEntry}
    {c : CEntryF Name Expr} (hr : ReadOf sp fs values e c) {d : Declaration}
    (hd : entryDecl e = some d) :
    ((fillDecl (fillOf sp fs values) d).asHole = fillDecl (fillOf sp fs values) d ∧ c.asHole = c) ∨
    ∃ v, (fillDecl (fillOf sp fs values) d).asHole =
        (if usesSorry v && !(standardAxioms.contains c.name || c.name == sorryAxName) then .axiomDecl c.cv
        else fillDecl (fillOf sp fs values) d) ∧
      c.asHole = if usesSorry v && !(standardAxioms.contains c.name || c.name == sorryAxName) then
        { c with kind := .ax false } else c := by
  rcases e with ⟨⟨name, lps, type, kind⟩, u⟩
  have own : kind.tag ≠ 2 → c = ⟨name, lps, type, kind⟩ := by
    intro h
    rcases hr with ⟨-, h'⟩ | ⟨-, v, code, all, hk, -⟩
    · exact h'.symm
    · simp only at hk; rw [hk] at h; exact absurd rfl h
  cases kind with
  | ax u =>
    simp only [entryDecl, Option.some.injEq] at hd
    subst hd
    obtain rfl := own (by simp [CKindF.tag])
    exact .inl ⟨rfl, rfl⟩
  | defn v h s =>
    obtain rfl := own (by simp [CKindF.tag])
    by_cases hs : s = "safe"
    · subst hs
      simp only [entryDecl, Option.some.injEq] at hd
      subst hd
      exact .inr ⟨v, rfl, rfl⟩
    · simp [entryDecl, hs] at hd
  | thm v all =>
    simp only [entryDecl, Option.some.injEq] at hd
    subst hd
    rcases hr with ⟨h, -⟩ | ⟨hcv, w, code, all', hk, hck, hv⟩
    · exact absurd rfl h
    · simp only [CKindF.thm.injEq] at hk
      obtain ⟨rfl, -⟩ := hk
      refine .inr ⟨w, ?_, by unfold CEntryF.asHole; rw [hck]⟩
      have hcv : (⟨name, lps, type⟩ : ConstantVal) = c.cv := hcv
      have hn : name = c.name := congrArg ConstantVal.name hcv
      simp only [fillDecl, fillOf_value hv, Declaration.asHole, ← hcv, ← hn]
  | opaq v b =>
    obtain rfl := own (by simp [CKindF.tag])
    simp only [entryDecl, Option.some.injEq] at hd
    subst hd
    exact .inr ⟨v, rfl, rfl⟩
  | quot k =>
    obtain rfl := own (by simp [CKindF.tag])
    simp only [entryDecl] at hd
    split at hd
    all_goals first
      | (rename_i heq; cases heq; done)
      | (simp only [Option.some.injEq] at hd; subst hd; exact .inl ⟨rfl, rfl⟩)
      | (cases hd; done)
  | _ => exact nomatch hd

theorem hole_facts {sp : Roots} {fs : FS} {values : Array ModRef} {e : CEntry}
    {c : CEntryF Name Expr} (hr : ReadOf sp fs values e c) {d : Declaration}
    (hd : entryDecl e = some d) :
    (∀ n ∈ (fillDecl (fillOf sp fs values) d).asHole.mentions, n ∈ c.asHole.mentions) ∧
    ∀ a, (fillDecl (fillOf sp fs values) d).asHole = .axiomDecl a →
      (∃ u, c.asHole.kind = .ax u) ∧ c.asHole.cv = a := by
  obtain ⟨-, h2, h3⟩ := entryDecl_facts hr hd
  have h3 : ∀ a, fillDecl (fillOf sp fs values) d = .axiomDecl a →
      (∃ u, c.kind = .ax u) ∧ c.cv = a := fun a h =>
    h3 a (by cases d <;> first | exact h | exact nomatch h)
  rcases entryDecl_value hr hd with ⟨h4, h5⟩ | ⟨v, h4, h5⟩
  · rw [h4, h5]; exact ⟨h2, h3⟩
  · rw [h4, h5]
    split
    · exact ⟨fun n hn => List.mem_append_left _ hn, fun a h => by cases h; exact ⟨⟨_, rfl⟩, rfl⟩⟩
    · exact ⟨h2, h3⟩

/-- The challenge's constants, each hole the axiom of its statement. -/
theorem Reading.holes (sp : Roots) (fs : FS) (values : Array ModRef) :
    Reading sp fs values CEntryF.asHole Declaration.asHole where
  name c := by unfold CEntryF.asHole; split <;> first | rfl | (split <;> rfl)
  block c hc := by unfold CEntryF.asHole; split <;> first | rfl | (rename_i hk; rw [hk] at hc; simp [CKindF.tag] at hc)
  names d := by cases d <;> simp only [Declaration.asHole] <;> first | rfl | (split <;> rfl)
  blockK _ _ := rfl
  one hr hd := hole_facts hr hd

section Transfer

variable {sp : Roots} {fs : FS} {rd : OleanRead} {C : CEntryF Name Expr → Prop}
  {H : CEntryF Name Expr → CEntryF Name Expr} {K : Declaration → Declaration}
  (R : Reading sp fs rd.values H K) (F : MergeFacts rd.merged rd.decls)
  (src : ∀ {n : Name} {e' : CEntry}, rd.merged.map[n]? = some e' →
    ∃ c, C c ∧ ReadOf sp fs rd.values e' c)
include R F src

omit F in
/-- A merged constant of a block is one of the closure as it stands. -/
theorem own_entry {z : CEntry} (hs : Stored rd.merged z) (ht : 5 ≤ z.kind.tag) :
    ∃ c, C c ∧ H c = z.toCEntryF := by
  obtain ⟨c, hc, hr⟩ := src hs
  rcases hr with ⟨-, h⟩ | ⟨-, v, code, all, hk, -⟩
  · exact ⟨c, hc, by rw [← h]; exact R.block _ ht⟩
  · rw [hk] at ht; exact absurd ht (by simp [CKindF.tag])

omit F in
theorem link_axioms {a b : CEntry} (hs : Stored rd.merged b) (ht : 5 ≤ b.kind.tag)
    (hl : Link a b ∨ b = a) {ax : ConstantVal}
    (h : EntryAxiomOf (fun x => ∃ c, C c ∧ H c = x) b.toCEntryF ax) :
    EntryAxiomOf (fun x => ∃ c, C c ∧ H c = x) a.toCEntryF ax := by
  have hb := own_entry R src hs ht
  rcases hl with (hl | hl) | rfl
  · exact .mention hb (.inl hl) h
  · exact .mention hb (.inr (.inr hl)) h
  · exact h

omit R in
/-- A name a record declares is a constant's of the closure. -/
theorem decl_entry {d : Declaration} (hd : d ∈ rd.decls) {n : Name} (hn : n ∈ d.names) :
    ∃ c, C c ∧ c.name = n := by
  rcases decl_made F hd with ⟨e, hs, he⟩ | ⟨block, nP, c0, rfl, hb⟩
  · obtain ⟨c, hc, hr⟩ := src hs
    rw [(entryDecl_facts hr he).1, List.mem_singleton] at hn
    exact ⟨c, hc, hn ▸ hr.name.symm⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hn
    obtain ⟨z, hz, hxz, -⟩ := hb x hx
    obtain ⟨c, hc, hr⟩ := src hz.stored
    exact ⟨c, hc, hr.name.symm.trans hxz.symm⟩

/-- What a record mentions, a constant of the closure mentions that every constant of the record's
names depends on. -/
theorem decl_mention {d : Declaration} (hd : d ∈ rd.decls) {c : CEntryF Name Expr}
    (hn : c.name ∈ d.names) {n : Name}
    (hm : n ∈ (K (fillDecl (fillOf sp fs rd.values) d)).mentions) :
    ∃ c', n ∈ c'.mentions ∧ ∀ a, EntryAxiomOf (fun x => ∃ c, C c ∧ H c = x) c' a →
      EntryAxiomOf (fun x => ∃ c, C c ∧ H c = x) (H c) a := by
  rcases decl_made F hd with ⟨e, hs, he⟩ | ⟨block, nP, c0, rfl, hb⟩
  · obtain ⟨c₀, hc₀, hr⟩ := src hs
    rw [(entryDecl_facts hr he).1, List.mem_singleton] at hn
    exact ⟨H c₀, (R.one hr he).1 n hm, fun a ha => .mention ⟨c₀, hc₀, rfl⟩
      (.inr (.inl (by rw [R.name, R.name]; exact hr.name.symm.trans hn.symm))) ha⟩
  · obtain ⟨x, hx, hn'⟩ := List.mem_map.mp hn
    obtain ⟨z, hz, hxz, -⟩ := hb x hx
    rw [show fillDecl (fillOf sp fs rd.values) (.indDecl block nP) = .indDecl block nP from rfl,
      R.blockK] at hm
    obtain ⟨y, hy, hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨w, hw, -, hyw⟩ := hb y hy
    refine ⟨w.toCEntryF, hyw n hm, fun a ha => ?_⟩
    obtain ⟨t, t1, t2, t3, t4⟩ := hz.up
    obtain ⟨t', t1', t2', t3', t4'⟩ := hw.down
    have hcz : c.name = z.name := hn'.symm.trans hxz
    refine .mention (own_entry R src hz.stored hz.tag)
      (.inr (.inl (by rw [R.name]; exact hcz.symm))) ?_
    -- z → t → c0 → t' → w
    have e1 := link_axioms R src hw.stored hw.tag (t4'.imp_right Eq.symm) ha
    have e2 := link_axioms R src t1' t2' t3' e1
    have e3 := link_axioms R src hz.first.1 hz.first.2 (t4.imp_right Eq.symm) e2
    exact link_axioms R src t1 t2 t3 e3

/-- **The records' axioms are the constants'.** -/
theorem axiomOf_entries {D : Declaration → Prop}
    (hD : ∀ d', D d' → (∃ d ∈ rd.decls, d' = K (fillDecl (fillOf sp fs rd.values) d)) ∨
      ∀ a, ¬ AxiomOf D d' a) {d' : Declaration} {a : ConstantVal} (h : AxiomOf D d' a) :
    ∀ d ∈ rd.decls, d' = K (fillDecl (fillOf sp fs rd.values) d) → ∀ c, c.name ∈ d.names →
      EntryAxiomOf (fun x => ∃ c, C c ∧ H c = x) (H c) a := by
  induction h with
  | @self d' a ha =>
    rintro d hd rfl c hn
    have hda : K (fillDecl (fillOf sp fs rd.values) d) = .axiomDecl a ∧
        standardAxioms.contains a.name = false := by
      generalize K (fillDecl (fillOf sp fs rd.values) d) = d at ha
      cases d with
      | axiomDecl cv =>
        cases hs : standardAxioms.contains cv.name with
        | true => simp only [nonStdAxioms, List.filterMap_cons, hs, ↓reduceIte] at ha; exact nomatch ha
        | false =>
          simp only [nonStdAxioms, List.filterMap_cons, hs, Bool.false_eq_true, ↓reduceIte] at ha
          obtain rfl := List.mem_singleton.mp ha
          exact ⟨rfl, hs⟩
      | _ => exact nomatch ha
    obtain ⟨hda, hstd⟩ := hda
    rcases decl_made F hd with ⟨e, hs, he⟩ | ⟨block, nP, c0, rfl, -⟩
    · obtain ⟨c₀, hc₀, hr⟩ := src hs
      obtain ⟨⟨u, hu⟩, rfl⟩ := (R.one hr he).2 a hda
      rw [(entryDecl_facts hr he).1, List.mem_singleton] at hn
      exact .mention ⟨c₀, hc₀, rfl⟩
        (.inr (.inl (by rw [R.name, R.name]; exact hr.name.symm.trans hn.symm))) (.self hu hstd)
    · rw [show fillDecl (fillOf sp fs rd.values) (.indDecl block nP) = .indDecl block nP from rfl,
        R.blockK] at hda
      exact nomatch hda
  | @mention d' d'' a hd'' hm ha ih =>
    rintro d hd rfl c hn
    obtain ⟨n, hm, hn''⟩ := hm
    obtain ⟨c', hmc, hlift⟩ := decl_mention R F src hd hn hm
    refine hlift a ?_
    rcases hD d'' hd'' with ⟨d₂, hd₂, rfl⟩ | hno
    · have hn₂ : n ∈ d₂.names := by rwa [R.names, names_fillDecl] at hn''
      obtain ⟨c₂, hc₂, hcn⟩ := decl_entry F src hd₂ hn₂
      exact .mention ⟨c₂, hc₂, rfl⟩ (.inl (by rw [R.name, hcn]; exact hmc))
        (ih d₂ hd₂ rfl c₂ (hcn ▸ hn₂))
    · exact absurd ha (hno a)

end Transfer

/-! ## What a read gives -/

/-- **What a read of the closure of `roots` says of the files**: its records are the merge's
(`MergeFacts`), every constant of the closure has its merged copy, and every merged copy is one of a
constant of the closure. -/
structure ClosureRead (sp : Roots) (fs : FS) (roots : Array Name) (rd : OleanRead) : Prop where
  merge : MergeFacts rd.merged rd.decls
  entry : ∀ {c : CEntryF Name Expr}, ClosureEntry sp fs roots c →
    ∃ e', rd.merged.map[c.name]? = some e' ∧ EntryStands e' c
  source : ∀ {n : Name} {e' : CEntry}, rd.merged.map[n]? = some e' →
    ∃ c, ClosureEntry sp fs roots c ∧ ReadOf sp fs rd.values e' c

/-- The reader's answer is one, where every value of a theorem reads. -/
theorem ClosureRead.of_read {sp : Roots} (hsp : sp.bare = sp) {roots : Array Name} {jobs : Nat}
    {pace : Pace} {lenient homes : Bool} {fs : FS} {rd : OleanRead} {hs hs' : HS}
    (h : (readOleansAt sp roots none jobs pace lenient homes : ModelIO _) fs hs (.ok (.ok rd)) hs')
    (hv : ∀ code ∈ rd.valueCodes, ∃ e, ValueAt sp fs rd.values code e) : ClosureRead sp fs roots rd := by
  obtain ⟨mg, hmg, F, hentry⟩ := readOleansAt_entry hsp h
  subst hmg
  exact ⟨F, fun ⟨_, _, hcl, hd, hc⟩ => hentry hcl hd hc, fun he => merged_source hsp h hv he⟩

/-- **Every record of the closure is stored by a record the reader read.** -/
theorem ClosureRead.covers {sp : Roots} {fs : FS} {roots : Array Name} {rd : OleanRead}
    (h : ClosureRead sp fs roots rd) {c : CEntryF Name Expr} (hc : ClosureEntry sp fs roots c)
    {r : ConstantInfo} (hrc : r ∈ entryConstants c) : CoveredAt rd.decls c.name r :=
  have ⟨_, he, hst⟩ := h.entry hc
  h.merge.covers he hst hrc

end ConLeche.Frontend.Olean
