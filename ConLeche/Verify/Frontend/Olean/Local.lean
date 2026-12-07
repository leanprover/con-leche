module

public import ConLeche.Frontend.Olean.Snapshot
import ConLeche.Verify.Frontend.ModelIO
import ConLeche.Verify.Frontend.Paths
import ConLeche.Verify.Frontend.Olean.Reads

/-!
# The reads through some directories see only those directories (task #607, T1)

A compared run reads the challenge's closure through the trusted directories alone
(`Driver.CmpReq.chalRoots`).  `readFiles_local`: on two snapshots that agree at every absolute
path below those directories (`FS.AgreeUnder`), the read of a module whose name is safe
(`safeModName`) has the same outcomes, failure included, and so has every read below it; so the
constants of a closure through the directories are a property of the files there alone
(`closureConstants_local`, `ConLeche/Verify/CompareInput.lean`).

Every path the reader forms is below the directory it starts from (`Under`): `modDir d m` and
`modFile d m ext` append the names of the module's components to `d`, the last with the
extension, and each is a safe name (`under_modFile`, the choke point), so the model's law
(`FS.abs_joinName`) says where it is.  Every module a closure reads has a safe name: the roots
from the command line (`parseModName_safe`) and every import, which the header decode checks
(`importsPre_safe`, `inClosure_safe`, `loadsAt_safe`).  Locality is a property of an
action (`ModelIO.LocalTo`): it is the same function of the handles on the two snapshots; every
ok value of it also satisfies a post-condition, what the next action needs (that a root is found
in one of the directories, `RootsIn`).  It is closed under `bind`, `tryCatch` and the list
traversals; its leaves are the file operations on paths `Under` the directories, a read from an
open handle (the handle holds its bytes), and `liftIO`, which may answer anything on both.
-/

public section

namespace ConLeche

/-! ## Local actions -/

/-- **An action local to a relation of snapshots**, with a post-condition: on two related
snapshots it is the same function of the handles, and every value it gives satisfies `Q`. -/
@[expose] def ModelIO.LocalTo {α : Type} (P : FS → FS → Prop) (Q : α → Prop) (x : ModelIO α) :
    Prop :=
  (∀ fs₁ fs₂, P fs₁ fs₂ → x fs₁ = x fs₂) ∧ ∀ fs hs a hs', x fs hs (.ok a) hs' → Q a

variable {P : FS → FS → Prop}

theorem ModelIO.LocalTo.weaken {α : Type} {Q Q' : α → Prop} {x : ModelIO α}
    (hx : x.LocalTo P Q) (h : ∀ a, Q a → Q' a) : x.LocalTo P Q' :=
  ⟨hx.1, fun fs hs a hs' ha => h a (hx.2 fs hs a hs' ha)⟩

theorem ModelIO.localTo_pure {α : Type} {Q : α → Prop} {a : α} (h : Q a) :
    (pure a : ModelIO α).LocalTo P Q :=
  ⟨fun _ _ _ => rfl, fun _ _ b _ hb => by
    simp only [ModelIO.pure_iff, Except.ok.injEq] at hb
    exact hb.1 ▸ h⟩

theorem ModelIO.localTo_pure_true {α : Type} {a : α} :
    (pure a : ModelIO α).LocalTo P (fun _ => True) :=
  ModelIO.localTo_pure trivial

theorem ModelIO.LocalTo.bind {α β : Type} {Q : α → Prop} {R : β → Prop} {x : ModelIO α}
    {f : α → ModelIO β} (hx : x.LocalTo P Q) (hf : ∀ a, Q a → (f a).LocalTo P R) :
    (x >>= f).LocalTo P R := by
  refine ⟨fun fs₁ fs₂ h => ?_, fun fs hs b hs'' hb => ?_⟩
  · funext hs o hs''
    show ((∃ a hs', x fs₁ hs (.ok a) hs' ∧ f a fs₁ hs' o hs'') ∨
        (∃ e, o = .error e ∧ x fs₁ hs (.error e) hs'')) =
      ((∃ a hs', x fs₂ hs (.ok a) hs' ∧ f a fs₂ hs' o hs'') ∨
        (∃ e, o = .error e ∧ x fs₂ hs (.error e) hs''))
    rw [hx.1 fs₁ fs₂ h]
    apply propext
    constructor <;> rintro (⟨a, hs', ha, hb⟩ | he)
    · have e := (hf a (hx.2 _ _ _ _ ha)).1 fs₁ fs₂ h
      exact .inl ⟨a, hs', ha, e ▸ hb⟩
    · exact .inr he
    · have e := (hf a (hx.2 _ _ _ _ ha)).1 fs₁ fs₂ h
      exact .inl ⟨a, hs', ha, e ▸ hb⟩
    · exact .inr he
  · obtain ⟨a, hs', ha, hb⟩ := (ModelIO.bind_ok _ _ _ _ _ _).1 hb
    exact (hf a (hx.2 _ _ _ _ ha)).2 _ _ _ _ hb

theorem ModelIO.LocalTo.map {α β : Type} {Q : α → Prop} {R : β → Prop} {x : ModelIO α}
    (g : α → β) (hx : x.LocalTo P Q) (hg : ∀ a, Q a → R (g a)) :
    (g <$> x : ModelIO β).LocalTo P R := by
  rw [map_eq_pure_bind]
  exact hx.bind fun a ha => ModelIO.localTo_pure (hg a ha)

theorem ModelIO.LocalTo.tryCatch {α : Type} {Q : α → Prop} {x : ModelIO α}
    {h : IO.Error → ModelIO α} (hx : x.LocalTo P Q) (hh : ∀ e, (h e).LocalTo P Q) :
    (tryCatchThe IO.Error x h : ModelIO α).LocalTo P Q := by
  refine ⟨fun fs₁ fs₂ hP => ?_, fun fs hs a hs' ha => ?_⟩
  · funext hs o hs'
    have hh' : ∀ e, h e fs₁ = h e fs₂ := fun e => (hh e).1 _ _ hP
    show ((∃ a, o = .ok a ∧ x fs₁ hs (.ok a) hs') ∨
        (∃ e hs₁, x fs₁ hs (.error e) hs₁ ∧ h e fs₁ hs₁ o hs')) =
      ((∃ a, o = .ok a ∧ x fs₂ hs (.ok a) hs') ∨
        (∃ e hs₁, x fs₂ hs (.error e) hs₁ ∧ h e fs₂ hs₁ o hs'))
    rw [hx.1 _ _ hP]
    simp only [hh']
  · rcases (ModelIO.tryCatch_ok x h fs hs a hs').1 ha with ha | ⟨e, hs₁, -, ha⟩
    · exact hx.2 _ _ _ _ ha
    · exact (hh e).2 _ _ _ _ ha

theorem ModelIO.localTo_mapM {α β : Type} {f : α → ModelIO β} {Q : α → β → Prop} :
    ∀ {xs : List α}, (∀ a ∈ xs, (f a).LocalTo P (Q a)) →
      (xs.mapM f).LocalTo P (fun ys => ∀ y ∈ ys, ∃ a ∈ xs, Q a y)
  | [], _ => ModelIO.localTo_pure (by simp)
  | x :: xs, h => by
    rw [List.mapM_cons]
    refine (h x List.mem_cons_self).bind fun b hb => ?_
    refine (ModelIO.localTo_mapM fun a ha => h a (List.mem_cons_of_mem _ ha)).bind
      fun bs hbs => ModelIO.localTo_pure ?_
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨x, List.mem_cons_self, hb⟩
    · obtain ⟨a, ha, hq⟩ := hbs y hy
      exact ⟨a, List.mem_cons_of_mem _ ha, hq⟩

/-! ## The file operations under the directories -/

variable {dirs : List System.FilePath}

/-- **Below the directories, two agreeing snapshots answer alike.** -/
theorem FS.AgreeUnder.at {fs₁ fs₂ : FS} (h : FS.AgreeUnder dirs fs₁ fs₂) {p : System.FilePath}
    (hp : Under dirs p) :
    fs₁.real p = fs₂.real p ∧ fs₁.dir p = fs₂.dir p ∧ fs₁.file p = fs₂.file p := by
  obtain ⟨d, hd, s, habs⟩ := hp
  simp only [FS.real, FS.dir, FS.file, habs fs₁, habs fs₂]
  exact h d hd s

theorem ModelIO.localTo_pathExists {p : System.FilePath} (hp : Under dirs p) :
    (CheckerIO.pathExists p : ModelIO Bool).LocalTo (FS.AgreeUnder dirs) (fun _ => True) :=
  ⟨fun fs₁ fs₂ h => by
    show (fun hs => ModelIO.ret (some (fs₁.real p).isSome) hs) =
      (fun hs => ModelIO.ret (some (fs₂.real p).isSome) hs)
    rw [(h.at hp).1], fun _ _ _ _ _ => trivial⟩

theorem ModelIO.localTo_isDir {p : System.FilePath} (hp : Under dirs p) :
    (CheckerIO.isDir p : ModelIO Bool).LocalTo (FS.AgreeUnder dirs) (fun _ => True) :=
  ⟨fun fs₁ fs₂ h => by
    show (fun hs => ModelIO.ret (some (fs₁.dir p)) hs) = (fun hs => ModelIO.ret (some (fs₂.dir p)) hs)
    rw [(h.at hp).2.1], fun _ _ _ _ _ => trivial⟩

theorem ModelIO.localTo_realPath {p : System.FilePath} (hp : Under dirs p) :
    (CheckerIO.realPath p : ModelIO System.FilePath).LocalTo (FS.AgreeUnder dirs)
      (fun _ => True) :=
  ⟨fun fs₁ fs₂ h => by
    show (fun hs => ModelIO.ret (fs₁.real p) hs) = (fun hs => ModelIO.ret (fs₂.real p) hs)
    rw [(h.at hp).1], fun _ _ _ _ _ => trivial⟩

theorem ModelIO.localTo_readBinFile {p : System.FilePath} (hp : Under dirs p) :
    (CheckerIO.readBinFile p : ModelIO ByteArray).LocalTo (FS.AgreeUnder dirs) (fun _ => True) :=
  ⟨fun fs₁ fs₂ h => by
    show (fun hs => ModelIO.ret (fs₁.file p) hs) = (fun hs => ModelIO.ret (fs₂.file p) hs)
    rw [(h.at hp).2.2], fun _ _ _ _ _ => trivial⟩

/-! ## The paths below the directories -/

theorem under_dir {d : System.FilePath} (hd : d ∈ dirs) : Under dirs d :=
  ⟨d, hd, [], fun _ => by simp⟩

/-- **A safe name appended to a path below the directories is below them**: the model's law. -/
theorem under_joinName {p : System.FilePath} (hp : Under dirs p) {c : String}
    (hc : safeName c = true) : Under dirs (joinName p c) := by
  obtain ⟨d, hd, s, habs⟩ := hp
  exact ⟨d, hd, s ++ [c], fun fs => by
    rw [fs.abs_joinName p c hc, habs fs, Option.map_map]
    congr 1
    funext x
    simp⟩

namespace Frontend.Olean

/-- **A lookup inside the directories**: its path and fallback among them, and every root it
resolved found in one of them. -/
@[expose] def RootsIn (dirs : List System.FilePath) (R : Roots) : Prop :=
  (∀ d ∈ R.path, d ∈ dirs) ∧ (∀ d ∈ R.fallback, d ∈ dirs) ∧
    ∀ (r : Name) d, R.map[r]? = some (RootAt.dir d) → d ∈ dirs

/-- **A module's directory is below the directory holding it**, its components safe. -/
theorem under_modDir {d : System.FilePath} (hd : d ∈ dirs) :
    ∀ {m : Name}, safeModPre m = true → Under dirs (modDir d m)
  | .anonymous, _ => under_dir hd
  | .str p s, hm => by
    simp only [safeModPre, Bool.and_eq_true] at hm
    exact under_joinName (under_modDir hd hm.1) (by simp only [safeComp, Bool.and_eq_true] at hm; exact hm.2.1)
  | .num _ _, hm => by simp [safeModPre] at hm

/-- **A module's files are below the directory holding it** (the choke point of the reads):
its name a `safeModName`, the file name its last component with one of the three extensions,
a safe name (`safeName_modExt`). -/
theorem under_modFile {d : System.FilePath} (hd : d ∈ dirs) {m : Name} (hm : safeModName m = true)
    {ext : String} (he : ext = "olean" ∨ ext = "olean.server" ∨ ext = "olean.private") :
    Under dirs (modFile d m ext) := by
  match m, hm with
  | .str p s, hm =>
    simp only [safeModName, Bool.and_eq_true] at hm
    exact under_joinName (under_modDir hd hm.1) (safeName_modExt hm.2 he)

theorem safeModPre_of {m : Name} (h : safeModName m = true) : safeModPre m = true := by
  match m, h with
  | .str p s, h =>
    simp only [safeModName, Bool.and_eq_true] at h
    simp [safeModPre, h.1, h.2]

/-- **A module name's root is one**: its first component. -/
theorem safeModName_root : ∀ {m : Name}, safeModName m = true → safeModName m.root = true
  | .str .anonymous s, h => by simpa [Name.root, safeModName, safeModPre] using h
  | .str (.str p t) s, h => by
    simp only [safeModName, safeModPre, Bool.and_eq_true] at h
    simp only [Name.root]
    exact safeModName_root (m := .str p t) (by simp [safeModName, h.1.1, h.1.2])
  | .str (.num _ _) _, h => by simp [safeModName, safeModPre] at h

theorem holdsRoot_local {d : System.FilePath} (hd : d ∈ dirs) {r : Name}
    (hr : safeModName r = true) :
    (holdsRoot r d : ModelIO Bool).LocalTo (FS.AgreeUnder dirs) (fun _ => True) := by
  simp only [holdsRoot]
  refine (ModelIO.localTo_isDir (under_modDir hd (safeModPre_of hr))).bind fun b _ => ?_
  split
  · exact ModelIO.localTo_pure_true
  · exact ModelIO.localTo_pathExists (under_modFile hd hr (.inl rfl))

theorem rootHits_local {sp : SearchPath} (hsp : ∀ d ∈ sp, d ∈ dirs) {r : Name}
    (hr : safeModName r = true) :
    (rootHits sp r : ModelIO RootAt).LocalTo (FS.AgreeUnder dirs)
      (fun a => ∀ d, a = RootAt.dir d → d ∈ sp) := by
  simp only [rootHits]
  refine (ModelIO.localTo_mapM (Q := fun d (y : System.FilePath × Bool) => y.1 = d)
    fun d hd => (holdsRoot_local (hsp d hd) hr).bind fun b _ => ModelIO.localTo_pure rfl).bind
    fun held hheld => ?_
  have hmem : ∀ d ∈ (held.filter (·.2)).map (·.1), d ∈ sp := by
    intro d hd
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hd
    obtain ⟨a, ha, he⟩ := hheld y (List.mem_filter.mp hy).1
    exact he ▸ ha
  split
  · exact ModelIO.localTo_pure (by simp)
  · rename_i d heq
    exact ModelIO.localTo_pure (by rintro _ ⟨⟩; exact hmem d (by rw [heq]; simp))
  · rename_i d tl _ heq
    have hd : d ∈ sp := hmem d (by rw [heq]; simp)
    have htl : ∀ x ∈ d :: tl, x ∈ dirs := fun x hx => hsp x (hmem x (by rw [heq]; exact hx))
    refine (ModelIO.localTo_mapM (Q := fun _ _ => True) fun x hx =>
      (ModelIO.localTo_realPath (under_dir (htl x hx))).bind fun _ _ =>
        ModelIO.localTo_pure_true).bind fun _ _ => ?_
    split
    · exact ModelIO.localTo_pure (by rintro _ ⟨⟩; exact hd)
    · exact ModelIO.localTo_pure (by rintro _ ⟨⟩)

theorem rootAt_local {sp : SearchPath} (hsp : ∀ d ∈ sp, d ∈ dirs) {r : Name}
    (hr : safeModName r = true) :
    (rootAt sp r : ModelIO RootAt).LocalTo (FS.AgreeUnder dirs)
      (fun a => ∀ d, a = RootAt.dir d → d ∈ dirs) :=
  ((rootHits_local hsp hr).weaken fun _ h d hd => hsp d (h d hd)).tryCatch fun _ =>
    ModelIO.localTo_pure (by rintro _ ⟨⟩)

theorem lookAt_local {path fallback : SearchPath} (hp : ∀ d ∈ path, d ∈ dirs)
    (hf : ∀ d ∈ fallback, d ∈ dirs) {r : Name} (hr : safeModName r = true) :
    (lookAt path fallback r : ModelIO RootAt).LocalTo (FS.AgreeUnder dirs)
      (fun a => ∀ d, a = RootAt.dir d → d ∈ dirs) := by
  simp only [lookAt]
  refine (rootAt_local hp hr).bind fun a ha => ?_
  cases a with
  | missing => exact rootAt_local hf hr
  | _ => exact ModelIO.localTo_pure ha

theorem Roots.rootOf_local {R : Roots} (hR : RootsIn dirs R) {r : Name}
    (hr : safeModName r = true) :
    (R.rootOf r : ModelIO RootAt).LocalTo (FS.AgreeUnder dirs)
      (fun a => ∀ d, a = RootAt.dir d → d ∈ dirs) := by
  simp only [Roots.rootOf]
  split
  · rename_i a ha
    exact ModelIO.localTo_pure fun d hd => hR.2.2 r d (hd ▸ ha)
  · exact lookAt_local hR.1 hR.2.1 hr

theorem findModule_local {R : Roots} (hR : RootsIn dirs R) {m : Name}
    (hm : safeModName m = true) :
    (findModule R m : ModelIO (Except CheckError Located)).LocalTo (FS.AgreeUnder dirs)
      (fun x => ∀ loc, x = .ok loc → loc.dir ∈ dirs) := by
  simp only [findModule]
  refine (Roots.rootOf_local hR (safeModName_root hm)).map _ fun a ha loc hl => ?_
  cases a <;> simp only [locatedOf, reduceCtorEq, Except.ok.injEq] at hl
  subst hl
  exact ha _ rfl

theorem oleanFailed_local {loc : Located} (hd : loc.dir ∈ dirs) {m : Name}
    (hm : safeModName m = true) (e : IO.Error) :
    (oleanFailed loc m e : ModelIO CheckError).LocalTo (FS.AgreeUnder dirs) (fun _ => True) := by
  simp only [oleanFailed]
  refine (ModelIO.localTo_pathExists (under_modFile hd hm (.inl rfl))).bind fun b _ => ?_
  split
  · exact ModelIO.localTo_pure_true
  · refine (ModelIO.localTo_pathExists (under_modFile hd hm (.inr (.inl rfl)))).bind fun _ _ =>
      (ModelIO.localTo_pathExists (under_modFile hd hm (.inr (.inr rfl)))).bind fun _ _ => ?_
    repeat' split
    all_goals exact ModelIO.localTo_pure_true

theorem partFailed_local {loc : Located} (hd : loc.dir ∈ dirs) {m : Name}
    (hm : safeModName m = true) {ext : String}
    (he : ext = "olean" ∨ ext = "olean.server" ∨ ext = "olean.private") (e : IO.Error) :
    (partFailed loc m ext e : ModelIO CheckError).LocalTo (FS.AgreeUnder dirs)
      (fun _ => True) := by
  simp only [partFailed]
  refine (ModelIO.localTo_pathExists (under_modFile hd hm he)).bind fun b _ => ?_
  split <;> exact ModelIO.localTo_pure_true

theorem readPartOr_local {ov : Option String} {p : System.FilePath} (hp : Under dirs p)
    {absent : IO.Error → ModelIO CheckError}
    (ha : ∀ e, (absent e).LocalTo (FS.AgreeUnder dirs) (fun _ => True)) :
    (readPartOr ov p absent : ModelIO (Except CheckError Part)).LocalTo (FS.AgreeUnder dirs)
      (fun _ => True) := by
  simp only [readPartOr, readPart]
  exact ((ModelIO.localTo_readBinFile hp).bind fun _ _ =>
    ModelIO.localTo_pure_true).tryCatch
      fun e => (ha e).map (R := fun _ => True) _ fun _ _ => trivial

theorem readFilesAt_local {ov : Option String} {loc : Located} (hd : loc.dir ∈ dirs) {m : Name}
    (hm : safeModName m = true) (level : OLeanLevel) :
    (readFilesAt ov loc m level : ModelIO (Except CheckError ModFiles)).LocalTo
      (FS.AgreeUnder dirs) (fun _ => True) := by
  simp only [readFilesAt]
  refine (readPartOr_local (under_modFile hd hm (.inl rfl)) (oleanFailed_local hd hm)).bind
    fun x _ => ?_
  split
  · exact ModelIO.localTo_pure_true
  · split
    · exact ModelIO.localTo_pure_true
    split
    · refine (ModelIO.localTo_pathExists (under_modFile hd hm (.inr (.inl rfl)))).bind fun _ _ =>
        (ModelIO.localTo_pathExists (under_modFile hd hm (.inr (.inr rfl)))).bind fun _ _ => ?_
      split <;> exact ModelIO.localTo_pure_true
    refine (readPartOr_local (under_modFile hd hm (.inr (.inl rfl)))
      (partFailed_local hd hm (.inr (.inl rfl)))).bind fun y _ => ?_
    split
    · exact ModelIO.localTo_pure_true
    · split
      · refine (ModelIO.localTo_pathExists (under_modFile hd hm (.inr (.inr rfl)))).bind
          fun _ _ => ?_
        split <;> exact ModelIO.localTo_pure_true
      refine (readPartOr_local (under_modFile hd hm (.inr (.inr rfl)))
        (partFailed_local hd hm (.inr (.inr rfl)))).bind fun z _ => ?_
      split <;> exact ModelIO.localTo_pure_true

theorem readFiles_local {R : Roots} (hR : RootsIn dirs R) {m : Name}
    (hm : safeModName m = true) (level : OLeanLevel) :
    (readFiles R m level : ModelIO (Except CheckError ModFiles)).LocalTo
      (FS.AgreeUnder dirs) (fun _ => True) := by
  simp only [readFiles]
  refine (findModule_local hR hm).bind fun x hx => ?_
  split
  · exact ModelIO.localTo_pure_true
  · exact readFilesAt_local (hx _ rfl) hm level

/-! ## Every module a closure reads has a safe name -/

/-- **An import of a header has a safe module name**: the decoder takes no other
(`importsIn`). -/
theorem importsPre_safe {b : ByteArray} {is : Array ImportRec} (h : importsPre b = some is) :
    ∀ i ∈ is, safeModName i.module = true := by
  unfold importsPre at h
  split at h
  · simp only [importsIn] at h
    generalize importsRaw _ _ = o at h
    cases o with
    | none => cases h
    | some raw =>
      simp at h
      obtain ⟨hall, rfl⟩ := h
      intro i hi
      obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hi
      exact hall j hj
  · cases h

/-- **An import of a view has a safe module name**: its imports are its header's. -/
theorem decodeModuleSpec_safe {f : ModFiles} {level : OLeanLevel} {d : ModDecoded}
    (h : decodeModuleSpec f level = some d) : ∀ i ∈ d.imports, safeModName i.module = true := by
  unfold decodeModuleSpec at h
  generalize f.viewRegion level = o at h
  cases o with
  | none => cases h
  | some ra =>
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    generalize decodeAt _ _ = o at h
    cases o with
    | none => cases h
    | some d' =>
      by_cases hpre : (importsAtStart f.exported && importsPre f.exported.bytes ==
          some d'.imports) = true
      · simp only [Option.bind_some, hpre, ite_true, Option.pure_def, Option.some.injEq] at h
        subst h
        exact importsPre_safe (eq_of_beq (Bool.and_eq_true _ _ ▸ hpre).2)
      · simp [hpre] at h

theorem partOf_safe {R : Roots} {fs : FS} {m : Name} {p : OLeanLevel} {d : ModDecoded}
    (h : PartOf R fs m p d) {i : ImportRec} (hi : i ∈ d.imports) : safeModName i.module = true := by
  obtain ⟨_, -, hd⟩ := h
  exact decodeModuleSpec_safe hd i hi

theorem viewOf_safe {R : Roots} {fs : FS} {m : Name} {d : ModDecoded} (h : ViewOf R fs m d)
    {i : ImportRec} (hi : i ∈ d.imports) : safeModName i.module = true :=
  partOf_safe h hi

/-- **A module name from the command line is safe.** -/
theorem parseModName_safe {s : String} {m : Name} (h : parseModName s = some m) :
    safeModName m = true := by
  unfold parseModName at h
  exact (Option.filter_eq_some_iff.mp h).2

/-- **Every module of a closure of safe roots has a safe name.** -/
theorem inClosure_safe {R : Roots} {fs : FS} {roots : Array Name}
    (hr : ∀ r ∈ roots, safeModName r = true) {m : Name} (h : InClosure R fs roots m) :
    safeModName m = true := by
  induction h with
  | root h => exact hr _ h
  | step _ hv hi _ => exact viewOf_safe hv hi

/-- **Every module a header of safe imports loads has a safe name.** -/
theorem loadsAt_safe {R : Roots} {fs : FS} {g : Bool} {imps : Array ImportRec}
    (hi : ∀ i ∈ imps, safeModName i.module = true) {m : Name} {b : Bool}
    (h : LoadsAt R fs g imps m b) : safeModName m = true := by
  induction h with
  | root h => exact hi _ h
  | step _ hv h _ _ => exact partOf_safe hv h

end Frontend.Olean

end ConLeche
