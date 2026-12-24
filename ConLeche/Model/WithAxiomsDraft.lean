module

public import ConLeche.IsModelWithAxioms
public import ConLeche.OleanInput
public import ConLeche.Accepts
public import ConLeche.Driver.Cli
import ConLeche.Semantics.IsModelBasis

public section

/-!
# DRAFT (task #683): what a run with `--allow-axioms` shows

Statements for review.  Those proved here are consequences of the definitions; every `sorry` is a
statement not yet proved.
-/

namespace ConLeche

open SetTheory
open ConLeche.Cached (checkDecls checkDeclsWith)

universe w

/-! ## A theorem of type `False` -/

/-- **A theorem of type `False` depends on an axiom whose type is empty**, where the input declares
the prelude's `False` and that declaration depends on no axiom. -/
theorem IsModelWithAxioms.false_axiom {V : Type w} [SetTheory V] {model : Name → List Nat → V}
    {D : Declaration → Prop} (hM : IsModelWithAxioms V model D)
    (hF : DeclaresFalse fun c => ∃ d, D d ∧ c ∈ d.constants ∧ ∀ a, ¬ AxiomOf D d a)
    {n : Name} {v : Expr} (hd : D (.thmDecl ⟨n, [], .const falseName []⟩ v)) :
    ∃ a, AxiomOf D (.thmDecl ⟨n, [], .const falseName []⟩ v) a ∧ ¬ Satisfiable model a := by
  rcases isModelWithAxioms_iff_or.mp hM _ hd with h | h
  · refine (IsModel.no_false_record (V := V) (model := model)
      (R := fun c => ModelOf model c) (fun _ h => h) ?_ (t := n) (ps := [])
      ⟨_, h _ (List.mem_singleton_self _), rfl⟩).elim
    obtain ⟨p, c, ⟨d, hD, hc, hax⟩, hcv⟩ := hF
    exact ⟨p, c, hM d hD (fun a ha => absurd ha (hax a)) c hc, hcv⟩
  · exact h

/-! ## The checking functions -/

/-- The names the checker reads for a constant it computes with, beyond the constant itself: the
constants of the certificates, and what its rules read (`pinFootprint`). -/
def certificateReads (pins : List NatOpPinSet) : List Name :=
  (natOpNames ++ natDivModNames ++ byteOpNames ++ ofListGateNames ++ reduceOpNames ++
      [stringName]).flatMap (fun n => n :: pinFootprint n) ++
    pins.flatMap fun ps =>
      (ps.divProofs ++ ps.modProofs ++ ps.gcdProofs ++ ps.landProofs ++ ps.lorProofs ++
        ps.xorProofs ++ ps.shiftLeftProofs ++ ps.shiftRightProofs ++ ps.stringProofs ++
        ps.ofListProofs ++ ps.charOfNatProofs).flatMap Expr.readNames

/-- **What the checker computes with rests on no non-standard axiom.**  The checker does not ask
this today, and without it the theorem below is false. -/
def ComputesWithoutAxioms (pins : List NatOpPinSet) (D : Declaration → Prop) : Prop :=
  ∀ d, D d → (∃ n ∈ d.names, n ∈ certificateReads pins) → ∀ a, ¬ AxiomOf D d a

/-- **What the checker accepts, axioms allowed, has a model as far as its axioms allow.** -/
theorem isModelWithAxioms_exists (V : Type w) [SetTheory V]
    (cfg : Cached.Config) (hv : cfg.mode = .verified) (pins : List NatOpPinSet)
    (ds : Array Declaration) (accepted : (checkDecls cfg pins ds).isOk)
    (computes : ComputesWithoutAxioms pins (· ∈ ds.toList)) :
    ∃ model, IsModelWithAxioms V model (· ∈ ds.toList) :=
  sorry

/-- **It implies the statement over prefixes**: an accepted stream's prefix is a closed part. -/
theorem IsModelWithAxioms.prefix {V : Type w} [SetTheory V] {model : Name → List Nat → V}
    {cfg : Cached.Config} {pins : List NatOpPinSet} {ds : Array Declaration}
    (accepted : (checkDecls cfg pins ds).isOk) (hM : IsModelWithAxioms V model (· ∈ ds.toList))
    (ds' : List Declaration) (hp : ds' <+: ds.toList)
    (hs : ∀ a ∈ nonStdAxioms ds', Satisfiable model a) :
    IsModel V model (· ∈ constantsOf ds') :=
  sorry

/-- **The holes of a challenge**, as the statements a solution justifies: its non-standard axioms
but `sorryAx`, and every declaration whose value uses `sorry`. -/
def holesOf (ds : List Declaration) : List ConstantVal :=
  ds.filterMap fun
    | .axiomDecl cv =>
      if standardAxioms.contains cv.name || cv.name == sorryAxName then none else some cv
    | .defnDecl cv v _ | .thmDecl cv v | .opaqueDecl cv v => if usesSorry v then some cv else none
    | _ => none

/-- **A hole read as what fills it**: the solution's declaration of its name.  Any other
declaration is itself. -/
def fillHole (S : List Declaration) (d : Declaration) : Declaration :=
  if (holesOf [d]).isEmpty then d
  else (S.find? fun d' => d.names.any d'.names.contains).getD d

/-- **`model` is a model of the challenge `C` with the solution `S`, as far as the axioms of `S`
allow**: every declaration of the challenge holds, its holes among them, that uses no `sorry` but
in a hole, and whose non-standard axioms, followed through what fills the holes, are all
satisfiable in the solution's model. -/
def IsModelOfSolved (V : Type w) [SetTheory V] (modelS model : Name → List Nat → V)
    (S C : List Declaration) : Prop :=
  ∀ d ∈ C, (∀ a, AxiomOf (fun d' => d' ∈ C.map (fillHole S) ∨ d' ∈ S) (fillHole S d) a →
    a.name ≠ sorryAxName ∧ Satisfiable modelS a) → ∀ c ∈ d.constants, ModelOf model c

/-- **A challenge accepted with an accepted solution**: a model of the solution as far as its axioms
allow, and one of the challenge as far as the solution's axioms allow, which agree at the holes. -/
theorem isModelOfSolved_exists (V : Type w) [SetTheory V]
    (cfg : Cached.Config) (hv : cfg.mode = .verified) (pins : List NatOpPinSet)
    (dsS ds : Array Declaration) (solution : (checkDecls cfg pins dsS).isOk)
    (challenge : (Cached.checkChallenge cfg pins dsS ds).isOk)
    (computesS : ComputesWithoutAxioms pins (· ∈ dsS.toList))
    (computes : ComputesWithoutAxioms pins fun d =>
      d ∈ ds.toList.map (fillHole dsS.toList) ∨ d ∈ dsS.toList) :
    ∃ modelS model, IsModelWithAxioms V modelS (· ∈ dsS.toList) ∧
      IsModelOfSolved V modelS model dsS.toList ds.toList ∧
      ∀ cv ∈ holesOf ds.toList, ∀ vals, vals.length = cv.levelParams.length →
        model cv.name vals = modelS cv.name vals :=
  sorry

end ConLeche

/-! ## The runs

From here on the checker is taken to refuse what `ComputesWithoutAxioms` excludes. -/

namespace ConLeche.Frontend.Olean

/-- **The declaration a stored constant is**, a constant of an inductive block as a block of its
own: a former mentions its constructors. -/
def entryDeclaration (c : CEntryF Name Expr) : Option Declaration :=
  match c.kind with
  | .induct np _ all ctors _ _ false fl => some (.indDecl [.indInfo c.cv { all, ctors, flags := fl }] np)
  | .ctor _ _ np _ false | .recur _ np _ _ _ _ _ false => some (.indDecl (entryConstants c) np)
  | _ => declOfEntry c

/-- **The declarations of module `m`**: its private part's, the whole module's. -/
def ModuleDecl (sp : Roots) (fs : FS) (m : Name) (d : Declaration) : Prop :=
  ∃ v e, ViewOf sp fs m v ∧ e ∈ v.constants ∧ entryDeclaration e = some d

/-- **The declarations of the closure of `roots`.** -/
def ClosureDecl (sp : Roots) (fs : FS) (roots : Array Name) (d : Declaration) : Prop :=
  ∃ m, InClosure sp fs roots m ∧ ModuleDecl sp fs m d

/-- **The declaration `d` of module `m` depends on the non-standard axiom `a` of module `m'`**:
through the constants it mentions, each at a module that `m` sees it as (`Sees`) or at `m`. -/
inductive ModuleAxiomOf (sp : Roots) (fs : FS) : Name → Declaration → Name → ConstantVal → Prop
  | self {m d a} : a ∈ nonStdAxioms [d] → ModuleAxiomOf sp fs m d m a
  | mention {m d n k d' m' a} : n ∈ d.mentions → (k = m ∨ Sees sp fs m n k) →
      ModuleDecl sp fs k d' → n ∈ d'.names → ModuleAxiomOf sp fs k d' m' a →
      ModuleAxiomOf sp fs m d m' a

end ConLeche.Frontend.Olean

namespace ConLeche

open SetTheory Frontend

universe w

/-- **A file, with `--allow-axioms`.** -/
theorem main_json_model_axioms (V : Type w) [SetTheory V] {file : String} {fs : FS}
    (h : ModelIO.CanGive (Driver.runArgs ["--allow-axioms", "--", file]) fs 0) :
    ∃ b r, fs.file file = some b ∧ parseChunks [b] = .ok r ∧
      ∃ model, IsModelWithAxioms V model (· ∈ r.decls.toList) :=
  sorry

/-- **A challenge file with its solution file, with `--allow-axioms`.** -/
theorem main_compare_json_model_axioms (V : Type w) [SetTheory V] {c s : String} {fs : FS}
    (h : ModelIO.CanGive (Driver.runArgs ["--allow-axioms", "--compare", "--", c, s]) fs 0) :
    ∃ bC rC bS rS, fs.file c = some bC ∧ parseChunks [bC] = .ok rC ∧
      fs.file s = some bS ∧ parseChunks [bS] = .ok rS ∧
      ∃ modelS model, IsModelWithAxioms V modelS (· ∈ rS.decls.toList) ∧
        IsModelOfSolved V modelS model rS.decls.toList rC.decls.toList :=
  sorry

/-- **A module and what it imports, in one process, with `--allow-axioms`.** -/
theorem main_oleans_axioms (V : Type w) [SetTheory V] {dirs root : String} {r : Name} {fs : FS}
    (hr : Olean.parseModName root = some r)
    (h : ModelIO.CanGive (Driver.runArgs
      ["--allow-axioms", "--olean", "--search-path=" ++ dirs, "--", root]) fs 0) :
    (∀ m, Olean.InClosure (Driver.searchPathOf dirs) fs #[r] m →
      ∃ d, Olean.ViewOf (Driver.searchPathOf dirs) fs m d) ∧
    ∃ model, IsModelWithAxioms V model (Olean.ClosureDecl (Driver.searchPathOf dirs) fs #[r]) :=
  sorry

/-- **Module by module, in one process, with `--allow-axioms`**: a family of models that agree on
what the modules see of each other; a declaration holds in its module's model if every axiom it
depends on is satisfiable in the model of the axiom's own module. -/
theorem main_modular_one_axioms (V : Type w) [SetTheory V] {dirs root : String} {r : Name} {fs : FS}
    (hr : Olean.parseModName root = some r)
    (h : ModelIO.CanGive (Driver.runArgs
      ["--allow-axioms", "--olean", "--modular", "--search-path=" ++ dirs, "--", root]) fs 0) :
    (∀ m, Olean.InClosure (Driver.searchPathOf dirs) fs #[r] m →
      ∃ d, Olean.ViewOf (Driver.searchPathOf dirs) fs m d) ∧
    (∀ m m' p, Olean.InClosure (Driver.searchPathOf dirs) fs #[r] m →
      Olean.Loads (Driver.searchPathOf dirs) fs m m' p →
      ∃ d, Olean.PartOf (Driver.searchPathOf dirs) fs m' p d) ∧
    ∃ model : Name → (Name → List Nat → V),
      (∀ m d, Olean.InClosure (Driver.searchPathOf dirs) fs #[r] m →
        Olean.ModuleDecl (Driver.searchPathOf dirs) fs m d →
        (∀ m' a, Olean.ModuleAxiomOf (Driver.searchPathOf dirs) fs m d m' a →
          Satisfiable (model m') a) → ∀ c ∈ d.constants, ModelOf (model m) c) ∧
      (∀ m n m', Olean.InClosure (Driver.searchPathOf dirs) fs #[r] m →
        Olean.Sees (Driver.searchPathOf dirs) fs m n m' → model m n = model m' n) :=
  sorry

end ConLeche
