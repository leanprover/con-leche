module

public import ConLeche.Model.Modular.Sees
public import ConLeche.Driver.Cli
import ConLeche.Verify.Driver.Main
import ConLeche.Verify.Driver.Graph

public section

/-!
# The modular theorem over what each module sees, at the driver (task #618)

Every exit 0 of `--check-graph` together with exits 0 of `--olean --module` for every module of
the headers' closure, and every exit 0 of the one-process `--olean --modular`, is an accepted run
over a closure (`Driver.Compose.Run.ofAccepted`); the closure of the specification
(`Olean.InClosure`, over the private views) is inside it, so `Run.sees_isModel` gives the family.
-/

namespace ConLeche.Driver.Compose

variable {lim : Nat}

variable {pins : List NatOpPinSet}

open ConLeche ConLeche.Frontend ConLeche.Frontend.Olean

universe w

/-- **The closure of the specification is inside the headers' closure.** -/
theorem inClosure_hdr {sp : Roots} {fs : FS} {roots : Array Name} {m : Name}
    (h : InClosure sp fs roots m) : Frontend.Olean.HdrClosure sp fs roots.toList m := by
  induction h with
  | root hr => exact .root (Array.mem_toList_iff.2 hr)
  | @step m d i _ hv hi ih =>
    obtain ⟨_, _, hrv⟩ := readView_of_viewOf hv
    exact .step ih (moduleImports_of_view hrv).canGive hi

/-- **What a module of the closure loads is in the closure**, where every module of the closure
has its view: a part's imports are the view's (`partOf_imports`). -/
theorem loads_inClosure {sp : Roots} {fs : FS} {roots : Array Name} {m m' : Name}
    {p : OLeanLevel} (hviews : ∀ x, InClosure sp fs roots x → ∃ d, ViewOf sp fs x d)
    (hm : InClosure sp fs roots m) (h : Loads sp fs m m' p) :
    InClosure sp fs roots m' := by
  obtain ⟨d, hv, hl⟩ := h
  have key : ∀ {g x b}, LoadsAt sp fs g d.imports x b → InClosure sp fs roots x := by
    intro g x b hx
    induction hx with
    | root hi => exact .step hm hv hi
    | step _ hv' hi _ ih =>
      obtain ⟨d', hd'⟩ := hviews _ ih
      exact .step ih hd' (partOf_imports hd' hv' ▸ hi)
  cases p with
  | «private» => exact key hl
  | exported => exact key hl.1
  | server => exact hl.elim

/-- **The family at an accepted closure** (`Run.sees_isModel`), over the specification's closure
of a module of it, with every module of it with its view and every part a module of it loads
decoding (task #651). -/
theorem closure_sees_isModel (V : Type w) [SetTheory V]
    {sp : Roots} {fs : FS}
    (C : List Graph.Node) (rk : Name → Nat)
    (good : ∀ e ∈ C, ModelIO.CanGive (moduleImports sp e.1) fs (.ok e.2))
    (edges : ∀ e ∈ C, ∀ i ∈ e.2, i.module ∈ C.map (·.1) ∧ rk i.module < rk e.1)
    (inj : (C.map fun e => rk e.1).Nodup)
    (acc : ∀ M ∈ C.map (·.1), ∃ jobs, WorkerAccepted lim pins sp fs M jobs)
    {r : Name} (hr : r ∈ C.map (·.1)) :
    (∀ m, InClosure sp fs #[r] m → ∃ d, ViewOf sp fs m d) ∧
    (∀ m m' p, InClosure sp fs #[r] m → Loads sp fs m m' p → ∃ d, PartOf sp fs m' p d) ∧
    ∃ model : Name → (Name → List Nat → V),
      (∀ m, InClosure sp fs #[r] m → IsModel V (model m) (moduleConstants sp fs m)) ∧
      (∀ m n m', InClosure sp fs #[r] m → Sees sp fs m n m' → model m n = model m' n) := by
  obtain ⟨_, w, -⟩ := acc r hr
  let R := Run.ofAccepted C rk good edges inj acc w
  have hnames : R.names = C.map (·.1) := Run.ofAccepted_names C rk good edges inj acc w
  obtain ⟨model, hM, hS⟩ := Run.sees_isModel V R
    (Run.ofAccepted_look C rk good edges inj acc w)
  have hmem : ∀ m, InClosure sp fs #[r] m → m ∈ R.names := fun m hm => by
    rw [hnames]
    refine hdrClosure_mem good (fun r' hr' => ?_) (fun e he i hi => (edges e he i hi).1)
      (inClosure_hdr hm)
    simp only [List.mem_singleton] at hr'
    rw [hr']; exact hr
  have hparts : ∀ m, InClosure sp fs #[r] m →
      (∃ d, PartOf sp fs m .private d) ∧ ∃ d, PartOf sp fs m .exported d := fun m hm => by
    have hM : m ∈ C.map (·.1) := hnames ▸ hmem m hm
    exact (acc m hM).choose_spec.parts
  refine ⟨fun m hm => (hparts m hm).1, fun m m' p hm hl => ?_, model, fun m hm => hM m (hmem m hm),
    fun m n m' hm hs => hS m (hmem m hm) n m' (sees_toX _ hs)⟩
  have hm' := loads_inClosure (fun x hx => (hparts x hx).1) hm hl
  cases p with
  | «private» => exact (hparts m' hm').1
  | exported => exact (hparts m' hm').2
  | server => exact (hl.choose_spec.2).elim

/-- **The modular theorem over what each module sees, run by run** (`--check-graph` and a worker
for every module of the headers' closure). -/
theorem modular_sees_graph (V : Type w) [SetTheory V]
    {dirs root : String} {r : Name} {fs : FS}
    (hr : parseModName root = some r)
    (h : ModelIO.CanGive (runArgs ["--check-graph", "--search-path=" ++ dirs, "--", root]) fs 0)
    (hwork : ∀ m', Frontend.Olean.HdrClosure (searchPathOf dirs) fs [r] m' → ∃ root',
      parseModName root' = some m' ∧ ModelIO.CanGive
        (runArgs ["--olean", "--module", "--search-path=" ++ dirs, "--", root']) fs 0) :
    (∀ m, InClosure (searchPathOf dirs) fs #[r] m → ∃ d, ViewOf (searchPathOf dirs) fs m d) ∧
    (∀ m m' p, InClosure (searchPathOf dirs) fs #[r] m → Loads (searchPathOf dirs) fs m m' p →
      ∃ d, PartOf (searchPathOf dirs) fs m' p d) ∧
    ∃ model : Name → (Name → List Nat → V),
      (∀ m, InClosure (searchPathOf dirs) fs #[r] m →
        IsModel V (model m) (moduleConstants (searchPathOf dirs) fs m)) ∧
      (∀ m n m', InClosure (searchPathOf dirs) fs #[r] m → Sees (searchPathOf dirs) fs m n m' →
        model m n = model m' n) := by
  obtain ⟨_, _, h⟩ := h
  obtain ⟨jobs, _, _, hg⟩ := runArgs_graph_accept hr h
  obtain ⟨C, rk, good, hroots, edges, inj, hhdr⟩ :=
    Graph.checkGraphG_ok rfl (fun _ h => h) (fun _ _ h => by simp at h) hg
  replace good := fun e he => (good e he).plain
  refine closure_sees_isModel (lim := maxNatSizeDefault) V (pins := natOpPinSets) C rk good edges inj
    (fun M hM => ?_) (hroots r List.mem_cons_self)
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hM
  obtain ⟨root', hp, _, _, hw⟩ := hwork e.1 (hhdr e he)
  obtain ⟨m', jobs', hp', hacc⟩ := runArgs_module_accept hw
  obtain rfl : m' = e.1 := Option.some.inj (hp'.symm.trans hp)
  exact ⟨jobs', hacc⟩

/-- **The modular theorem over what each module sees, in one process** (`--olean --modular`). -/
theorem modular_sees_one (V : Type w) [SetTheory V]
    {dirs root : String} {r : Name} {fs : FS}
    (hr : parseModName root = some r)
    (h : ModelIO.CanGive
      (runArgs ["--olean", "--modular", "--search-path=" ++ dirs, "--", root]) fs 0) :
    (∀ m, InClosure (searchPathOf dirs) fs #[r] m → ∃ d, ViewOf (searchPathOf dirs) fs m d) ∧
    (∀ m m' p, InClosure (searchPathOf dirs) fs #[r] m → Loads (searchPathOf dirs) fs m m' p →
      ∃ d, PartOf (searchPathOf dirs) fs m' p d) ∧
    ∃ model : Name → (Name → List Nat → V),
      (∀ m, InClosure (searchPathOf dirs) fs #[r] m →
        IsModel V (model m) (moduleConstants (searchPathOf dirs) fs m)) ∧
      (∀ m n m', InClosure (searchPathOf dirs) fs #[r] m → Sees (searchPathOf dirs) fs m n m' →
        model m n = model m' n) := by
  obtain ⟨_, _, h⟩ := h
  obtain ⟨m₀, hp, C, rk, good, hm₀, edges, inj, hacc⟩ := runArgs_modular_accept h
  obtain rfl : m₀ = r := Option.some.inj (hp.symm.trans hr)
  exact closure_sees_isModel V (pins := natOpPinSets) C rk good edges inj
    (fun M hM => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hM
      exact ⟨1, hacc e he⟩) hm₀

end ConLeche.Driver.Compose
