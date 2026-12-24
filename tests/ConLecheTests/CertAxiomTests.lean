module

public import ConLeche
/- The `#guard`s below are EVALUATED, so the constants they name have to
be reachable from meta code too; a module needed at both levels is
imported twice. -/
meta import ConLeche
public import ConLeche.Frontend.Prelude
meta import ConLeche.Frontend.Prelude

public section

/-!
# A certificate that rests on a declared axiom (task #683)

A certified operation's certificates may be proved from an axiom the input declares, and the
operation does not mention it.  Here `Nat.div` is constantly zero, and a pin list of our own proves
the characteristic equations from `axiom bad : False`.  The literal fast path would then compute
`4 / 2 = 2` (`fast`), unfolding gives `4 / 2 = 0` (`slow`), and `boom : False` depends on no axiom.

With `--allow-axioms` every declaration here passes its own check; the axioms' check
(`Cached.axiomRule`) declines the input.  At the shipped pin list `Nat.div` declines already.
-/

namespace ConLecheTests.CertAxiom

open ConLeche

@[expose] def nm (s : String) : Name := (s.splitOn ".").foldl (fun n c => n.str c) .anonymous
@[expose] def c (s : String) (us : List Level := []) : Expr := .const (nm s) us
@[expose] def ap (f : Expr) (as : List Expr) : Expr := as.foldl .app f
@[expose] def pi := Expr.forallE
@[expose] def lam := Expr.lam
@[expose] def b := Expr.bvar
@[expose] def l (n : Nat) : Expr := .lit (.natVal n)
@[expose] def nat := c "Nat"
@[expose] def o : Level := .succ .zero
@[expose] def eqn (x y : Expr) : Expr := ap (c "Eq" [o]) [nat, x, y]
@[expose] def defn (s : String) (t v : Expr) : Declaration := .defnDecl ⟨nm s, [], t⟩ v .abbrev
@[expose] def thm (s : String) (t v : Expr) : Declaration := .thmDecl ⟨nm s, [], t⟩ v
@[expose] def recN (u : Level) (mot z s n : Expr) : Expr := ap (c "Nat.rec" [u]) [mot, z, s, n]
@[expose] def cN (t : Expr) : Expr := lam nat t
@[expose] def nn := pi nat (pi nat nat)
@[expose] def pred := defn "Nat.pred" (pi nat nat) (lam nat (recN o (cN nat) (c "Nat.zero") (lam nat (lam nat (b 1))) (b 0)))
@[expose] def sub := defn "Nat.sub" nn (lam nat (lam nat (recN o (cN nat) (b 1) (lam nat (lam nat (.app (c "Nat.pred") (b 0)))) (b 0))))
@[expose] def boo := c "Bool"
@[expose] def ble := defn "Nat.ble" (pi nat (pi nat boo))
  (lam nat (recN o (cN (pi nat boo)) (lam nat (c "Bool.true"))
    (lam nat (lam (pi nat boo) (lam nat (recN o (cN boo) (c "Bool.false") (lam nat (lam boo (.app (b 3) (b 1)))) (b 0))))) (b 0)))
@[expose] def divV := lam nat (lam nat (c "Nat.zero"))
@[expose] def div := defn "Nat.div" nn divV
@[expose] def bad : Declaration := .axiomDecl ⟨nm "bad", [], c "False"⟩
/-- A "certificate" by the axiom. -/
@[expose] def cert (p : List Expr × Expr) : Expr :=
  let body := ap (c "False.rec" [.zero]) [lam (c "False") p.2, c "bad"]
  let e := p.1.foldr (fun h e => lam h e) body
  lam nat ((lam nat (e.abstract1 1)).abstract1 0)
@[expose] def evil : NatOpPinSet := { (natOpPinSets.head (by simp [natOpPinSets])) with
  toolchain := "evil", divPin := divV, divTypePins := []
  divProofs := (divModCertStmts natDivName).map cert }
@[expose] def div42 := ap (c "Nat.div") [l 4, l 2]
/-- `P 0 = False`, `P (n+1) = (False → False)`. -/
@[expose] def P : Expr := lam nat (recN o (cN (.sort .zero)) (c "False") (lam nat (lam (.sort .zero) (pi (c "False") (c "False")))) (b 0))
@[expose] def transport (x y h p : Expr) : Expr :=
  ap (c "Eq.rec" [.zero, o]) [nat, x, lam nat (lam (eqn x (b 0)) (.app P (b 1))), p, y, h]
@[expose] def fast := thm "fast" (eqn (l 2) div42) (ap (c "Eq.refl" [o]) [nat, l 2])
@[expose] def slow := thm "slow" (pi nat (eqn (ap (c "Nat.div") [l 4, b 0]) (l 0))) (lam nat (ap (c "Eq.refl" [o]) [nat, l 0]))
@[expose] def boom := thm "boom" (c "False") (transport div42 (l 0) (.app (c "slow") (l 2))
  (transport (l 2) div42 (c "fast") (lam (c "False") (b 0))))
@[expose] def pre : Array Declaration := match Frontend.builtinPreludeE with | .ok p => p.decls | .error _ => #[]

/-- The verdict, axioms allowed. -/
@[expose] def verdict (pins : List NatOpPinSet) (ds : Array Declaration) :
    Except (CheckError × Nat) Env :=
  Cached.checkDecls { allowAxioms := true } pins (pre ++ ds)

@[expose] def records : Array Declaration := #[bad, pred, sub, ble, div, fast, slow, boom]

/-- Every record passes its own check. -/
@[expose] def recordsPass (pins : List NatOpPinSet) (ds : Array Declaration) : Bool :=
  ((pre ++ ds).foldlM (Cached.declStep { allowAxioms := true } pins none)
    (0, mkFEnv Env.empty)).isOk

#guard recordsPass [evil] records
#guard match verdict [evil] records with
  | .error (.notImplemented msg, i) =>
    i == pre.size && msg == "the checker computes with or relies on Nat.div, whose definition or \
      certificates depend on the axiom bad; --allow-axioms does not cover it"
  | _ => false
#guard !recordsPass natOpPinSets records
#guard !recordsPass [evil] #[pred, sub, ble, div, fast, slow, boom]

-- the axiom after the operations, and unused: no objection
#guard (verdict natOpPinSets #[pred, sub, ble, bad]).isOk
#guard (verdict natOpPinSets #[pred, bad, thm "of_bad" (c "False") (c "bad"), sub, ble]).isOk

end ConLecheTests.CertAxiom
