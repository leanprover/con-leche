module

public import ConLeche
meta import ConLeche
public meta import ConLeche.Kernel.CheckDecls
public meta import ConLeche.Cached.Decls

public section

/-!
# The specification of the whole checker, run

The axioms' check and the solution's justification of the specification (`checkDeclsPure`,
`checkChallengePure`) on small files, with the cached checker's answer beside it.
-/

namespace ConLecheTests.PureCheck

open ConLeche

meta def nm (s : String) : Name := .str .anonymous s
meta def prop : Expr := .sort .zero
meta def type : Expr := .sort (.succ .zero)
meta def ax (n : Name) (ty : Expr) (ps : List Name := []) : Declaration := .axiomDecl ⟨n, ps, ty⟩
meta def dfn (n : Name) (ty v : Expr) (ps : List Name := []) : Declaration := .defnDecl ⟨n, ps, ty⟩ v .opaque

/-! ## The axioms' check -/

meta def divName : Name := .str (nm "Nat") "div"

-- an axiom nothing built-in uses
#guard axiomBehind [] [ax (nm "a") prop] == none
-- the checker computes with `Nat.div`
#guard axiomBehind [] [ax divName prop] == some divName
#guard axiomBehind [] [ax (nm "a") prop, dfn divName prop (.const (nm "a") [])] == some (nm "a")
-- through a theorem's proof, and wherever the axiom is declared
#guard axiomBehind [] [.thmDecl ⟨nm "t", [], prop⟩ (.const (nm "a") []),
  dfn divName prop (.const (nm "t") []), ax (nm "a") prop] == some (nm "a")
-- a standard axiom does not count
#guard axiomBehind [] [ax propextName prop, dfn divName prop (.const propextName [])] == none

/-! ## Files -/

/-- Both tiers accept, or neither. -/
meta def both (cfg : Cached.Config) (ds : List Declaration) : Option Bool :=
  let p := (checkDeclsPure cfg.toCheckConfig [] ds).toBool
  if p == (Cached.checkDecls cfg [] ds.toArray).toBool then some p else none

#guard both {} [ax (nm "a") prop] == some false
#guard both { allowAxioms := true } [ax (nm "a") prop] == some true
#guard both { allowAxioms := true } [ax (nm "a") prop, ax divName prop] == some false

/-- Both tiers' answers to a comparison. -/
meta def compare (dsS ds : List Declaration) : Option Bool :=
  let p := (checkChallengePure {} [] dsS ds).toBool
  if p == (Cached.checkChallenge {} [] dsS.toArray ds.toArray).toBool then some p else none

-- the solution's constant has the statement
#guard compare [dfn (nm "a") type prop] [ax (nm "a") type] == some true
-- or it has another, or there is none
#guard compare [dfn (nm "a") type prop] [ax (nm "a") prop] == some false
#guard compare [dfn (nm "b") type prop] [ax (nm "a") type] == some false
-- up to the names of the level parameters
#guard compare [ax (nm "a") (.sort (.param (nm "u"))) [nm "u"]]
  [ax (nm "a") (.sort (.param (nm "v"))) [nm "v"]] == some true
-- what the type reads is the same in both, or is not
#guard compare [dfn (nm "T") type prop, dfn (nm "a") type (.const (nm "T") [])]
  [dfn (nm "T") type prop, ax (nm "a") type] == some true
meta def T : Declaration := dfn (nm "T") (.sort (.succ (.succ .zero))) type
meta def T' : Declaration := dfn (nm "T") (.sort (.succ (.succ .zero))) (.forallE type type)
#guard compare [T, dfn (nm "a") (.const (nm "T") []) prop]
  [T, ax (nm "a") (.const (nm "T") [])] == some true
#guard compare [T, dfn (nm "a") (.const (nm "T") []) prop]
  [T', ax (nm "a") (.const (nm "T") [])] == some false

end ConLecheTests.PureCheck
