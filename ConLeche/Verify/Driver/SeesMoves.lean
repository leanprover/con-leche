module

public import ConLeche.Verify.Driver.SeesLoads
import ConLeche.Verify.Frontend.Olean.Local

public section

/-!
# What a module sees, moved between snapshots and lookups (task #619)

The specification's notions (`ViewOf`, `InClosure`, `LoadsAt`, `InModulePart`, `Sees`) read the
files through `readFiles` only, so

* **on two snapshots** whose `readFiles` answers agree at every safe module name they agree
  (`viewOf_iff`, `inClosure_of_files`, `loadsAt_iff`, `inModulePart_iff`, `sees_of_files`), every
  module they read having a safe name (`inClosure_safe`, `loadsAt_safe`), as they do on
  snapshots agreeing below the directories of a lookup without fallback
  (`readFiles_iff_of_agree`);
* **through a lookup and its fallback-free trim** (`Roots.Trims`), what the trim reads, the full
  lookup reads alike (`viewOf_trims`, `loadsAt_trims`, `inModulePart_trims`), so what a module sees
  through the trim it sees through the full lookup, with any imports added (`sees_trims`).
-/

namespace ConLeche.Driver.Compose

open ConLeche ConLeche.Frontend ConLeche.Frontend.Olean

/-- **`readFiles` on two snapshots agreeing below a lookup's directories** gives alike, at a
safe module name. -/
theorem readFiles_iff_of_agree {dirs : SearchPath} {fs₁ fs₂ : FS}
    (h : FS.AgreeUnder dirs fs₁ fs₂) {m : Name} (hm : safeModName m = true) (p : OLeanLevel)
    (f : ModFiles) :
    ModelIO.CanGive (readFiles (dirs : Roots) m p) fs₁ (.ok f) ↔
      ModelIO.CanGive (readFiles (dirs : Roots) m p) fs₂ (.ok f) := by
  have hR : RootsIn dirs (dirs : Roots) :=
    ⟨fun _ h => h, fun _ h => by simp at h, fun _ _ h => by simp at h⟩
  unfold ModelIO.CanGive
  rw [(readFiles_local hR hm p).1 fs₁ fs₂ h]

section Snapshots

variable {R : Roots} {fs₁ fs₂ : FS}
  (hf : ∀ m, safeModName m = true → ∀ p f, ModelIO.CanGive (readFiles R m p) fs₁ (.ok f) ↔
    ModelIO.CanGive (readFiles R m p) fs₂ (.ok f))
include hf

theorem partOf_iff {m : Name} (hm : safeModName m = true) {p : OLeanLevel} {d : ModDecoded} :
    PartOf R fs₁ m p d ↔ PartOf R fs₂ m p d := by
  unfold PartOf; simp only [hf m hm]

theorem viewOf_iff {m : Name} (hm : safeModName m = true) {d : ModDecoded} :
    ViewOf R fs₁ m d ↔ ViewOf R fs₂ m d :=
  partOf_iff hf hm

theorem inClosure_of_files {roots : Array Name} (hr : ∀ r ∈ roots, safeModName r = true)
    {m : Name} (h : InClosure R fs₂ roots m) : InClosure R fs₁ roots m := by
  induction h with
  | root hr => exact .root hr
  | step hm hv hi ih => exact .step ih ((viewOf_iff hf (inClosure_safe hr hm)).2 hv) hi

theorem loadsAt_iff {g : Bool} {imps : Array ImportRec}
    (hs : ∀ i ∈ imps, safeModName i.module = true) {m : Name} {b : Bool} :
    LoadsAt R fs₁ g imps m b ↔ LoadsAt R fs₂ g imps m b := by
  constructor
  · intro h
    induction h with
    | root hi => exact .root hi
    | step ha hv hi hx ih => exact .step ih ((partOf_iff hf (loadsAt_safe hs ha)).1 hv) hi hx
  · intro h
    induction h with
    | root hi => exact .root hi
    | step ha hv hi hx ih => exact .step ih ((partOf_iff hf (loadsAt_safe hs ha)).2 hv) hi hx

theorem inModulePart_iff {m : Name} (hm : safeModName m = true) {p : OLeanLevel}
    {c : ConstantInfo} : InModulePart R fs₁ m p c ↔ InModulePart R fs₂ m p c := by
  unfold InModulePart; simp only [hf m hm]

theorem sees_of_files {m n m' : Name} (hm : safeModName m = true) (h : Sees R fs₂ m n m') :
    Sees R fs₁ m n m' := by
  obtain ⟨p, c, ⟨d, hv, hl⟩, hc, hn⟩ := h
  have hi : ∀ i ∈ d.imports, safeModName i.module = true := fun _ => viewOf_safe hv
  have hm' : safeModName m' = true := by
    cases p with
    | «private» => exact loadsAt_safe hi hl
    | exported => exact loadsAt_safe hi hl.1
    | server => exact hl.elim
  refine ⟨p, c, ⟨d, (viewOf_iff hf hm).2 hv, ?_⟩, (inModulePart_iff hf hm').2 hc, hn⟩
  cases p with
  | «private» => exact (loadsAt_iff hf hi).2 hl
  | exported => exact ⟨(loadsAt_iff hf hi).2 hl.1, fun h' => hl.2 ((loadsAt_iff hf hi).1 h')⟩
  | server => exact hl

end Snapshots

/-- **The closure's views on two snapshots agreeing below a lookup's directories**: where every
module of the closure has its view on one, it has it on the other, the roots safe names. -/
theorem views_of_agree {dirs : SearchPath} {fs₁ fs₂ : FS} (h : FS.AgreeUnder dirs fs₁ fs₂)
    {roots : Array Name} (hr : ∀ r ∈ roots, safeModName r = true)
    (hv : ∀ m, InClosure (dirs : Roots) fs₁ roots m → ∃ d, ViewOf (dirs : Roots) fs₁ m d) :
    ∀ m, InClosure (dirs : Roots) fs₂ roots m → ∃ d, ViewOf (dirs : Roots) fs₂ m d := by
  have hf := fun m (hm : safeModName m = true) => readFiles_iff_of_agree h hm
  intro m hm
  obtain ⟨d, hd⟩ := hv m (inClosure_of_files hf hr hm)
  exact ⟨d, (viewOf_iff hf (inClosure_safe hr hm)).1 hd⟩

section Trims

variable {a L : Roots} (ha : a.Trims L) {fs : FS}
include ha

theorem partOf_trims {m : Name} {p : OLeanLevel} {d : ModDecoded} (h : PartOf a fs m p d) :
    PartOf L fs m p d := by
  obtain ⟨f, hf, hd⟩ := h
  exact ⟨f, readFiles_trims ha hf, hd⟩

theorem viewOf_trims {m : Name} {d : ModDecoded} (h : ViewOf a fs m d) : ViewOf L fs m d :=
  partOf_trims ha h

theorem loadsAt_trims {g : Bool} {imps : Array ImportRec} {m : Name} {b : Bool}
    (h : LoadsAt a fs g imps m b) : LoadsAt L fs g imps m b := by
  induction h with
  | root hi => exact .root hi
  | step _ hv hi hx ih => exact .step ih (partOf_trims ha hv) hi hx

theorem inModulePart_trims {m : Name} {p : OLeanLevel} {c : ConstantInfo}
    (h : InModulePart a fs m p c) : InModulePart L fs m p c := by
  obtain ⟨f, d, e, hf, hd, he, hc⟩ := h
  exact ⟨f, d, e, readFiles_trims ha hf, hd, he, hc⟩

/-- **What a module sees through the trim, it sees through the full lookup**, with any imports
added. -/
theorem sees_trims (x : Array ImportRec) {m n m' : Name} (h : Sees a fs m n m') :
    SeesX L fs x m n m' := by
  obtain ⟨p, c, hL, hc, hn⟩ := sees_toX x h
  obtain ⟨d, hv, hl⟩ := hL
  refine ⟨p, c, ⟨d, viewOf_trims ha hv, ?_⟩, inModulePart_trims ha hc, hn⟩
  cases p with
  | «private» => exact loadsAt_trims ha hl
  | exported => exact loadsAt_trims ha hl
  | server => exact hl

/-- **A module of a closure through a trimmed lookup is one through the full one.** -/
theorem hdrClosure_trims {roots : List Name} {m : Name} (h : Frontend.Olean.HdrClosure a fs roots m) :
    Frontend.Olean.HdrClosure L fs roots m := by
  induction h with
  | root hr => exact .root hr
  | step _ hc hi ih => exact .step ih (moduleImports_trims ha hc) hi

end Trims

/-- A module of the closure of some roots is one of the closure of more. -/
theorem hdrClosure_mono {sp : Roots} {fs : FS} {roots roots' : List Name}
    (hr : ∀ r ∈ roots, r ∈ roots') {m : Name} (h : Frontend.Olean.HdrClosure sp fs roots m) :
    Frontend.Olean.HdrClosure sp fs roots' m := by
  induction h with
  | root h => exact .root (hr _ h)
  | step _ hc hi ih => exact .step ih hc hi

end ConLeche.Driver.Compose
