module

public import ConLeche.Frontend.Prelude
public import ConLeche.Frontend.Prepare
public import ConLeche.Cached.Decls
/- The tests below are EVALUATED, so the constants they name have to be
reachable from meta code too; a module needed at both levels is imported
twice. -/
meta import ConLeche.Frontend.Prelude
meta import ConLeche.Frontend.Prepare
meta import ConLeche.Cached.Decls

public section

/-!
# The rules that loops prepare (tasks #698, #699)

`tests/e2e/loop_rules.ndjson` has one compiled recursive function per theorem `r_f : f a⃗ = v`.  Each left-hand
side is evaluated here, and the rules that matter among those that the evaluation has prepared are pinned.

A rule is printed as `R4.1 (node a b c) x := …`: the recursor number 4, there for its first projection, at a
constructor application and further arguments; that of a marker as `M5 a b := …`, with its parameters.
-/

namespace ConLecheTests.LoopRules

open ConLeche ConLeche.Cached

private def last : Name → String
  | .str _ s => s
  | .num _ n => s!"{n}"
  | .anonymous => "_"

/-- A term, its variables named by `vs` (innermost first), its loops by number and projections.  Types are
not printed (neither a λ's domain nor the arguments of a pair but its components), nor are proofs by a theorem. -/
private partial def pp (env : Env) (specs : Array SpecRec) (vs : List String) (e : Expr) (atom : Bool := true) : String :=
  let par (s : String) := if atom then s!"({s})" else s
  match e with
  | .bvar i => vs[i]?.getD s!"#{i}"
  | .fvar .. =>
    match specNum? e with
    | some i => s!"{if (specs[i]?.bind (·.mark)).isSome then "M" else "R"}{i}" ++ String.join ((specs[i]?.map (·.projs)).getD [] |>.map fun p => s!".{p.2 + 1}")
    | none => "x"
  | .sort _ => "Sort"
  | .const c _ => last c
  | .lit (.natVal n) => s!"{n}"
  | .lit _ => "lit"
  | .proj _ j b => s!"{pp env specs vs b}.{j + 1}"
  | .lam _ b => let v := s!"y{vs.length}"; par s!"λ {v}, {pp env specs (v :: vs) b false}"
  | .forallE .. => "Π"
  | .letE _ v b => let x := s!"y{vs.length}"; par s!"let {x} := {pp env specs vs v false}; {pp env specs (x :: vs) b false}"
  | .app .. =>
    let args := e.getAppArgs
    match e.getAppFn, args with
    | .const (.str (.str .anonymous "PProd") "mk") _, [_, _, a, b] => s!"⟨{pp env specs vs a false}, {pp env specs vs b false}⟩"
    | .const (.str (.str .anonymous "OfNat") "ofNat") _, [_, n, _] => pp env specs vs n
    | .const c _, _ =>
      if env.find? c matches some (.thmInfo ..) then "_"
      else par (" ".intercalate (last c :: args.map (pp env specs vs ·)))
    | f, _ => par (" ".intercalate (pp env specs vs f :: args.map (pp env specs vs ·)))

private def letters : List String := (List.range 26).map fun i => String.singleton (Char.ofNat (97 + i))

/-- The rule at the key `(i, c, ex)`: parameters, fields, then the further arguments. -/
private def ppRule (env : Env) (specs : Array SpecRec) (sr : SpecRec) (i : Nat) (c : Name) (ex : Nat) (b : Expr) : String :=
  let nf := ((sr.rules.find? (·.ctor == c)).map (·.nfields)).getD 0
  let n := sr.k + nf
  let vs := letters.take n
  let head := pp env specs [] (specConst i) false
  let ctor := if sr.mark.isSome then [] else [if nf = 0 then last c else s!"({" ".intercalate (last c :: vs.drop sr.k)})"]
  let rec peel : Nat → List String → Expr → List String × Expr
    | m + 1, ws, .lam _ b => peel m (letters[ws.length]?.getD "?" :: ws) b
    | _, ws, b => (ws, b)
  let (ws, body) := peel ex vs.reverse (b.lamBody n)
  let lhs := " ".intercalate (head :: vs.take sr.k ++ ctor ++ ws.reverse.drop n)
  s!"{lhs} := {pp env specs ws body false}"

/-- The environment of the fixture, and the statements of its theorems. -/
private def load : IO (Env × List (Name × Expr)) := do
  let b ← IO.FS.readBinFile "tests/e2e/loop_rules.ndjson"
  let fail {ε α : Type} (what : String) : Except ε α → IO α
    | .ok a => pure a
    | .error _ => throw <| IO.userError what
  let pre ← fail "prelude" Frontend.builtinPreludeE
  let r ← fail "parse" (Frontend.parseBytes b)
  let env ← fail "check" (checkDecls {} natOpPinSets (Frontend.preparePrelude pre r.decls))
  pure (env, r.decls.toList.filterMap fun | .thmDecl cv _ => some (cv.name, cv.type) | _ => none)

/-- The rules prepared while `whnf` evaluates the left-hand side of `ty`, in the order of the recursors'
numbers; `none` where the answer is not the one without the loops' partial evaluation. -/
private def rulesOf (env : Env) (ty : Expr) : Option (List String) :=
  match ty.getAppArgs with
  | [_, lhs, _] =>
    let run (on : Bool) := (do return (← whnfI .verified (mkFEnv env) false 0 lhs, (← get).loops) : CheckCM _).run'
      (CState.init { loopPartialEval := on })
    match run true, run false with
    | .ok (w, l), .ok (w', _) =>
      if w != w' then none else
      let ks := l.ruleC.toList.filterMap fun ((i, c, ex), b) =>
        l.specs[i]?.map fun sr => ((i, last c, ex), ppRule env l.specs sr i c ex b)
      some ((ks.mergeSort fun a b => (compare a.1.1 b.1.1 |>.then (compare a.1.2.1 b.1.2.1) |>.then
        (compare a.1.2.2 b.1.2.2)).isLE).map (·.2))
    | _, _ => none
  | _ => none

/-- Rules that the evaluation for each theorem has to prepare. -/
private def expected : List (String × List String) := [
  -- a recursive call is the projected loop, called with all the function's arguments
  ("r_three", ["R6.1 (succ a) b c d := R6.1 a c d b"]),
  -- two and three recursive fields: `⟨R0 a, R0 b⟩.1.1` at the head is the call `R.1 a` too.  What is not
  -- demanded yet waits behind a marker.
  ("r_toList", ["R12.1 (node a b c) d := R12.1 a (cons Nat b (M13 a c d))"]),
  ("r_accum", ["R12.1 (node a b c) d := R12.1 c (M13 a b c d)"]),
  ("r_eval", ["R12.1 (bind a b) c := R12.1 b (M13 a b c)", "M13 a b c := R12.1 a c",
    "R12.1 (ite a b c) d := R16 a b c d (R12.1 a d)", "R16 a b c d (succ e) := R12.1 b d"]),
  -- the second tree is matched on with the pair as a further argument
  ("r_beq", ["R13.1 (node a b c) d := R12 a b c d ⟨R0 a, R0 c⟩",
    "R12 a b c (node d e f) g := R16 f g (R15 d g (beq b e))", "R15 a b true := b.1.1 a", "R16 a b true := b.2.1 a"]),
  -- mutual recursion alternates
  ("r_even", ["R9.1.2 (succ a) := R11.1.1 a", "R11.1.1 (succ a) := R9.1.2 a"]),
  -- a call two constructors down passes through the inner `match`
  ("r_half", ["R7.2.1 (succ a) := R8.1 a", "R8.1 (succ a) := R9 a (R0 a)", "R9 (succ a) b := succ b.2.1"]),
  -- a condition is reduced as far as the variables allow: an `if` on a comparison of `Nat`s.  Its proof waits.
  ("r_count", ["R9.1 (cons a b) := R8 a b (ble (succ a) 3) (M7 a)"]),
  ("r_lookup", ["R8 a b c false d := R10 a b c (ble (succ b) 5) (M11 b)",
    "R9.1 (node a b c) := R8 a b c (ble (succ 5) b) (M7 b)"]),
  -- on a `Bool`
  ("r_countB", ["R10.1 (cons a b) := R9 a b (R6 a (beq a 1)) (M8 a)", "R6 a false := beq a 3"]),
  -- the decidable equality of a structure
  ("r_findFin", ["R10.1 (cons a b) := R9 a b (beq (M8 a) (val 5 (mk 3 1))) (M7 a)", "M8 a := a.1"]),
  -- a `match` on a computed value
  ("r_classify", ["R8.1 (cons a b) c := R7 b c (sub a 2)"]),
  -- on a field: stored by its accessor, not as `b.1`
  ("r_field", ["R6.1 (succ a) b c := R7 a c (M8 b)", "M8 a := a.1"]),
  -- a `let` is reduced, whatever its value depends on
  ("r_letAcc", ["R6.1 (cons a b) c := R5 b c (sub a c)"]),
  -- an accumulator: the class-generic `a + x` is prepared to the operation, once
  ("r_accSum", ["R5.1 (cons a b) c := R5.1 b (M6 a c)", "M6 a b := add b a"]),
  -- the operands of an operation wait too, each for itself
  ("r_arith", ["M6 a b := add (M8 b) (M7 a)", "M7 a := mul (M9 a) 2", "M8 a := mul a 31", "M9 a := sub a 7"]),
  -- `List.elem` compares with the instance's comparison, not through the instance
  ("r_elem", ["R9.1 (cons a b) := R8 b (beq (id (mk 3)) (M7 a))", "M7 a := a.1"]),
  -- the key of a tree insert is a parameter of its recursor: one recursor for all the keys
  ("r_insert", ["M6 a b := R8.1 a b", "R8.1 a (node b c d) := R13 a b c d (ble (succ a) c) (M14 a c)",
    "R13 a b c d true e := node (M15 a b d) c d", "M15 a b c := R8.1 a b"]),
  -- a function that a rule passes on is prepared for its argument
  ("r_cps", ["R6.1 (succ a) b := R6.1 a (M7 a b)", "M7 a b c := add (b c) (M8 a c)"]),
  -- one that only wraps another stays as it is
  ("r_below", ["R9 a b true := R6.1 a (λ y2, λ y3, b y2 _)"]),
  -- the function with which a loop is entered has no parameters
  ("r_enter", ["R0 (succ a) b := R0 a (M2 a b)", "M1 a := add (M5 a) (M4 a)", "M5 a := sub (M6 a) a"]),
  -- the inner loop, at a variable, is recognised while the outer one's rule is prepared: `R15` goes over the list
  ("r_steps", ["R15.1 (cons a b) := R14 b a (R12 b)", "R14 a (mk b c) d := R16 b c d (beq b 3) (M17 b)",
    "R18.1 (succ a) b := R20 a (R19 b (beq 1 b) (M21 b))"])]

#eval show IO Unit from do
  let (env, thms) ← load
  for (n, ty) in thms do
    let thm := last n
    unless thm.startsWith "r_" do continue
    let some found := rulesOf env ty | throw <| IO.userError s!"{thm}: the answers differ"
    for r in (expected.lookup thm).getD [] do
      unless found.contains r do
        throw <| IO.userError s!"{thm}: no rule\n  {r}\namong\n  {"\n  ".intercalate found}"
  for (thm, _) in expected do
    unless thms.any (last ·.1 == thm) do throw <| IO.userError s!"no theorem {thm}"

end ConLecheTests.LoopRules
