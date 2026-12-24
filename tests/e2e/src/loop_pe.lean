--#export loopTuple loopOpen loopRespec loopStuck loopStuckSucc loopBigLit loopK loopStruct loopStuckArg loopSuccField loopPartialOp loopInduct loopArity loopClash
/- End-to-end fixture (task #682): the partial evaluation of loops
   (`--loop-partial-evaluation`, `ConLeche/Cached/LoopSpec.lean`), one theorem or
   inductive type per corner.  Accepted with the flag on and off.

   * `loopTuple`: compiled structural recursion (`brecOn`): the loop builds a tuple of
     which one component is demanded, applied to an accumulator.
   * `loopOpen`: a recursor stuck in the loop's rule on a prefix that mentions the
     constructor's fields: specialised with parameters.
   * `loopRespec`: a loop called at two values of an argument its rule passes on.
   * `loopStuck`, `loopStuckSucc`: a loop stuck on a variable, compared with the
     recursor's own term.
   * `loopBigLit`: a loop whose value is stuck on `(x + 4294967264) % 4294967296`,
     compared with that value.  A comparison that ran the loop's rules, normalised with δ, would peel the
     literal in unary (the stack overflow of the parked design on Batteries'
     `Char.isLower_toUpper_eq_false`).
   * `loopK`: a loop through a K-like recursor, whose rule fires on a type check: it is
     not specialised in the rule.
   * `loopStruct`: a loop that matches on a structure: the major premise is rescued by its
     projections, unreduced, as outside a loop.
   * `loopStuckArg`: a loop stuck on the projection of a variable, behind a scrutinee its
     rule has reduced: the answer has the scrutinee as it was.
   * `loopSuccField`: a loop that matches on `x + 1`, where `x` is `1 + 1`: the field is the
     literal `2`.
   * `loopPartialOp`: a loop whose value is `Nat.add Nat.zero`, applied to `Nat.zero`: the
     answer is the literal `0`, not `Nat.zero`, which the operation's definition gives.
   * `loopInduct`, `loopArity`: a constructor's and a type former's telescope computed by
     a loop: what the environment stores must mention no specialised recursor.
   * `loopClash`: a definition under the name of the first specialised recursor's
     constant, with a loop in its value and in its user.

   The theorems are added with `addDecl` under `debug.skipKernelTC`. -/
import Lean
open Lean Elab Command

def sumTo : Nat → Nat → Nat
  | 0, a => a
  | n + 1, a => sumTo n (a + n)

def pick : List Nat → Nat → Nat
  | [], d => d
  | x :: xs, d => match x with
    | 0 => pick xs d
    | y + 1 => match y with
      | 0 => pick xs (d + 1)
      | _ => pick xs (d + x)

def count (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | n + 1 => f (count f n)

inductive Tm where
  | var (i : Nat)
  | num (n : Nat)
  | add (a b : Tm)
  | mul (k : Int) (a : Tm)

noncomputable def Tm.eval (ρ : Nat → Int) (t : Tm) : Int :=
  Tm.rec (motive := fun _ => Int) ρ Int.ofNat (fun _ _ a b => Int.add a b)
    (fun k _ a => Int.mul k a) t

def castLoop (h : Nat = Nat) : Nat → Nat → Nat
  | 0, a => a
  | n + 1, a => castLoop h n (cast h (a + 1))

def pairWith (n : Nat) (p : Nat × Nat) : Nat × Nat := (p.1 + n, p.2)

def swaps : Nat → Nat × Nat
  | 0 => (1, 2)
  | n + 1 => match pairWith n (swaps n) with
    | (a, b) => (b, a)

def fstId : Nat → Nat × Nat → Nat
  | 0, q => (id q).1
  | n + 1, q => fstId n (id q)

def preds : List Nat → List Nat
  | [] => []
  | x :: xs => match x + 1 with
    | 0 => []
    | y + 1 => y :: preds xs

noncomputable def addZeroAfter (n : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (Nat.add Nat.zero) (fun _ ih => ih) n

def Arrows : Nat → Type → Type
  | 0, A => A
  | n + 1, A => Nat → Arrows n A

def Arity : Nat → Type 1
  | 0 => Type
  | n + 1 => Nat → Arity n

elab "#thm " n:ident " : " t:term " := " v:term : command => liftTermElabM do
  let t ← Term.elabTermEnsuringType t (mkSort .zero)
  Term.synthesizeSyntheticMVarsNoPostponing
  let t ← instantiateMVars t
  let v ← withOptions (debug.skipKernelTC.set · true) do
    let v ← Term.elabTerm v none
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars v
  withOptions (debug.skipKernelTC.set · true) do
    addDecl (.thmDecl { name := n.getId, levelParams := [], type := t, value := v })

#thm loopTuple : sumTo 100 3 = 4953 := Eq.refl 4953
#thm loopOpen : pick [0, 1, 5, 1, 0, 7, 2, 1] 1 = 18 := Eq.refl 18
#thm loopRespec : count (sumTo 5) 4 + count (sumTo 6) 4 = 125 := Eq.refl 125
#thm loopStuck : ∀ n a : Nat, sumTo (n + 3) a = sumTo n (a + (n + 2) + (n + 1) + n) :=
  fun n a : Nat => Eq.refl (sumTo n (a + (n + 2) + (n + 1) + n))
#thm loopStuckSucc : ∀ (f : Nat → Nat) (n : Nat), count f (n + 4) = f (f (f (f (count f n)))) :=
  fun (f : Nat → Nat) (n : Nat) => Eq.refl (f (f (f (f (count f n)))))
#thm loopBigLit : ∀ x : Nat,
    Tm.eval (fun _ => Int.ofNat ((x + 4294967264) % 4294967296))
      (.add (.num 1) (.mul (Int.negSucc 0) (.var 0))) =
    Int.add (Int.ofNat 1) (Int.mul (Int.negSucc 0) (Int.ofNat ((x + 4294967264) % 4294967296))) :=
  fun x : Nat => Eq.refl
    (Int.add (Int.ofNat 1) (Int.mul (Int.negSucc 0) (Int.ofNat ((x + 4294967264) % 4294967296))))
#thm loopK : ∀ h : Nat = Nat, castLoop h 20 1 = 21 := fun _ : Nat = Nat => Eq.refl 21
#thm loopStruct : swaps 5 = (6, 7) := Eq.refl (6, 7)
#thm loopStuckArg : ∀ q : Nat × Nat,
    Nat.rec (motive := fun _ => Nat) 0 (fun n _ => n) (fstId 6 q) = q.1.pred :=
  fun q : Nat × Nat => Eq.refl q.1.pred
#thm loopSuccField : preds [1 + 1, 3, 2 + 2, 0] = [2, 3, 4, 0] := Eq.refl [2, 3, 4, 0]
#thm loopPartialOp : Nat.succ (addZeroAfter 5 Nat.zero) = 1 := Eq.refl 1

run_cmd liftCoreM <| withOptions (debug.skipKernelTC.set · true) do
  let nat := mkConst ``Nat
  -- `inductive loopInduct | mk : Arrows 3 loopInduct`
  addDecl <| .inductDecl [] 0 [{
    name := `loopInduct, type := mkSort 1,
    ctors := [{ name := `loopInduct.mk,
                type := mkForall `x .default nat <|
                  mkForall `y .default (mkApp2 (mkConst ``Arrows) (mkRawNatLit 2) nat)
                    (mkConst `loopInduct) }] }] false
  -- `inductive loopArity : Arity 2 | mk : loopArity 0 1`
  addDecl <| .inductDecl [] 0 [{
    name := `loopArity, type := mkApp (mkConst ``Arity) (mkRawNatLit 2),
    ctors := [{ name := `loopArity.mk,
                type := mkApp2 (mkConst `loopArity) (mkRawNatLit 0) (mkRawNatLit 1) }] }] false
  -- the private name, declared by the input, and a loop beside it
  let nm := Name.num (.str .anonymous "_conleche_spec") 0
  let sum := mkApp2 (mkConst ``sumTo) (mkRawNatLit 30) (mkRawNatLit 0)
  addDecl <| .defnDecl { name := nm, levelParams := [], type := nat, value := sum,
                         hints := .regular 5, safety := .safe }
  let ty := mkApp3 (mkConst ``Eq [1]) nat sum (mkConst nm)
  let pf := mkApp2 (mkConst ``Eq.refl [1]) nat (mkRawNatLit 435)
  addDecl <| .thmDecl ⟨⟨`loopClash, [], ty⟩, pf, [`loopClash]⟩
