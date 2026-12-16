module

public import ConLeche.MainTheorem
public import ConLecheTests.SetTheoryFO

public section

/-!
# The main theorems, from the old second-order set theory

`setTheoryOfSecondOrder` (`tests/ConLecheTests/SetTheoryFO.lean`) turns an instance of the old
second-order class, `ConLecheOld.SetTheory` (`tests/ConLecheTests/OldSetTheory.lean`), into
one of the current first-order class.  The main theorems are stated for every instance of the
current class, so they hold at that one.  The two below say so for the lean4export run: from
any model of the old set theory, an accepted file has a model, and no accepted file declares a
theorem of type `False`.  The other runs' theorems instantiate the same way.
-/

namespace ConLecheTests.SetTheoryFO

open ConLeche ConLeche.Frontend

universe u

/-- **From a model of the old second-order set theory, an accepted file has a model**:
`main_json_model` at the first-order instance the old one induces. -/
theorem main_json_model_of_old {V : Type u} (S : ConLecheOld.SetTheory V) {file : String}
    {fs : FS}
    (h : ModelIO.CanGive (Driver.runArgs ["--", file]) fs 0) :
    ∃ b r, fs.file file = some b ∧ parseChunks [b] = .ok r ∧
      ∃ model, @IsModel V (setTheoryOfSecondOrder S) model (· ∈ constantsOf r.decls.toList) :=
  @main_json_model V (setTheoryOfSecondOrder S) file fs h

/-- **From a model of the old second-order set theory, no accepted file declares a theorem of
type `False`**: the old model gives `ModelExists`, which is all `main_no_False` assumes. -/
theorem main_no_False_of_old {V : Type u} (S : ConLecheOld.SetTheory V) {file : String}
    {fs : FS} {b : ByteArray}
    (h : ModelIO.CanGive (Driver.runArgs ["--", file]) fs 0) (hb : fs.file file = some b)
    (hF : jsonWithTheoremFalse [b]) : False :=
  main_no_False ⟨⟨V, setTheoryOfSecondOrder S⟩⟩ h hb hF

/-- **From a model of the old second-order set theory, an accepted modular comparison has a
family of models**: `main_modular_compare` at the induced first-order instance. -/
theorem main_modular_compare_of_old {V : Type u} (S : ConLecheOld.SetTheory V)
    {T D c s : String} {C S_ : Name} {fs : FS}
    (hc : Olean.parseModName c = some C) (hs : Olean.parseModName s = some S_)
    (hgraph : ModelIO.CanGive (Driver.runArgs ["--check-graph", "--compare",
      "--trusted-search-path=" ++ T, "--search-path=" ++ D, "--", c, s]) fs 0)
    (hwork : ∀ m, Olean.HdrClosure
        (⟨C, S_, Driver.searchPathOf T, Driver.searchPathOf D, none, none⟩ : Driver.CmpReq).solRoots fs
        [C, S_] m → m ≠ C →
      ∃ root', Olean.parseModName root' = some m ∧ ModelIO.CanGive (Driver.runArgs
        ["--olean", "--module", "--trusted-search-path=" ++ T, "--search-path=" ++ D, "--",
          root']) fs 0)
    (hcmp : ModelIO.CanGive (Driver.runArgs ["--olean", "--module", "--compare",
      "--trusted-search-path=" ++ T, "--search-path=" ++ D, "--", c, s]) fs 0) :
    let sp := Driver.trustedOr (Driver.searchPathOf T) (Driver.searchPathOf D)
    ∀ fs', FS.AgreeUnder sp fs fs' →
      (∀ m, Olean.InClosure sp fs' #[C] m → ∃ d, Olean.ViewOf sp fs' m d) ∧
      (∀ m m' p, Olean.InClosure sp fs' #[C] m → Olean.Loads sp fs' m m' p →
        ∃ d, Olean.PartOf sp fs' m' p d) ∧
      ∃ model : Name → (Name → List Nat → V),
        (∀ m, Olean.InClosure sp fs' #[C] m →
          @IsModel V (setTheoryOfSecondOrder S) (model m) (Olean.moduleConstants sp fs' m)) ∧
        (∀ m n m', Olean.InClosure sp fs' #[C] m → Olean.Sees sp fs' m n m' →
          model m n = model m' n) :=
  @main_modular_compare V (setTheoryOfSecondOrder S) T D c s C S_ fs hc hs hgraph hwork hcmp

/-- **From a model of the old second-order set theory, a one-process modular comparison has a
family of models**: `main_modular_compare_one` at the induced first-order instance. -/
theorem main_modular_compare_one_of_old {V : Type u} (S : ConLecheOld.SetTheory V)
    {T D c s : String} {C S_ : Name} {fs : FS}
    (hc : Olean.parseModName c = some C) (hs : Olean.parseModName s = some S_)
    (h : ModelIO.CanGive (Driver.runArgs ["--olean", "--modular", "--compare",
      "--trusted-search-path=" ++ T, "--search-path=" ++ D, "--", c, s]) fs 0) :
    let sp := Driver.trustedOr (Driver.searchPathOf T) (Driver.searchPathOf D)
    ∀ fs', FS.AgreeUnder sp fs fs' →
      (∀ m, Olean.InClosure sp fs' #[C] m → ∃ d, Olean.ViewOf sp fs' m d) ∧
      (∀ m m' p, Olean.InClosure sp fs' #[C] m → Olean.Loads sp fs' m m' p →
        ∃ d, Olean.PartOf sp fs' m' p d) ∧
      ∃ model : Name → (Name → List Nat → V),
        (∀ m, Olean.InClosure sp fs' #[C] m →
          @IsModel V (setTheoryOfSecondOrder S) (model m) (Olean.moduleConstants sp fs' m)) ∧
        (∀ m n m', Olean.InClosure sp fs' #[C] m → Olean.Sees sp fs' m n m' →
          model m n = model m' n) :=
  @main_modular_compare_one V (setTheoryOfSecondOrder S) T D c s C S_ fs hc hs h

/-- **From a model of the old second-order set theory, no accepted modular comparison's challenge
module holds a constant of type `False`**: the old model gives `ModelExists`, which is all
`main_modular_compare_no_False` assumes. -/
theorem main_modular_compare_no_False_of_old {V : Type u} (S : ConLecheOld.SetTheory V)
    {T D c s : String} {C S_ : Name} {fs : FS} {ci : ConstantInfo}
    (hc : Olean.parseModName c = some C) (hs : Olean.parseModName s = some S_)
    (hgraph : ModelIO.CanGive (Driver.runArgs ["--check-graph", "--compare",
      "--trusted-search-path=" ++ T, "--search-path=" ++ D, "--", c, s]) fs 0)
    (hwork : ∀ m, Olean.HdrClosure
        (⟨C, S_, Driver.searchPathOf T, Driver.searchPathOf D, none, none⟩ : Driver.CmpReq).solRoots fs
        [C, S_] m → m ≠ C →
      ∃ root', Olean.parseModName root' = some m ∧ ModelIO.CanGive (Driver.runArgs
        ["--olean", "--module", "--trusted-search-path=" ++ T, "--search-path=" ++ D, "--",
          root']) fs 0)
    (hcmp : ModelIO.CanGive (Driver.runArgs ["--olean", "--module", "--compare",
      "--trusted-search-path=" ++ T, "--search-path=" ++ D, "--", c, s]) fs 0)
    (hci : Olean.InModulePart (Driver.trustedOr (Driver.searchPathOf T) (Driver.searchPathOf D))
      fs C .private ci)
    (hty : ci.type = .const falseName []) : False :=
  main_modular_compare_no_False ⟨⟨V, setTheoryOfSecondOrder S⟩⟩ hc hs hgraph hwork hcmp hci hty

/--
info: 'ConLecheTests.SetTheoryFO.main_json_model_of_old' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms main_json_model_of_old

/--
info: 'ConLecheTests.SetTheoryFO.main_no_False_of_old' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms main_no_False_of_old

/--
info: 'ConLecheTests.SetTheoryFO.main_modular_compare_of_old' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms main_modular_compare_of_old

/--
info: 'ConLecheTests.SetTheoryFO.main_modular_compare_one_of_old' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms main_modular_compare_one_of_old

/--
info: 'ConLecheTests.SetTheoryFO.main_modular_compare_no_False_of_old' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms main_modular_compare_no_False_of_old

end ConLecheTests.SetTheoryFO
