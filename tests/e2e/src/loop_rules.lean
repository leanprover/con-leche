--#export r_toList r_accum r_beq r_lookup r_eval r_three r_half r_fold2 r_even r_count r_countB r_classify r_findFin r_letAcc r_field r_letLam r_chain r_succ r_accSum r_arith r_elem r_insert r_cps r_below r_enter r_steps
/- End-to-end fixture (tasks #698, #699): one compiled recursive function per theorem, each evaluated by `rfl`.
   `tests/ConLecheTests/LoopRulesTests.lean` reads the file, evaluates the left-hand sides and pins the
   rules the loops prepare for them: recursive calls that are called directly, with all their arguments
   and without the pairs of `brecOn`, conditions reduced as far as the variables allow, and what is not
   evaluated yet behind markers.

   Exported with Lean v4.37.0 and its lean4export, where `Decidable` is the structure around a `Bool`:

     TOOLCHAIN=leanprover/lean4:v4.37.0 LEAN4EXPORT_DIR=... scripts/export-fixture.sh loop_rules -/

inductive T2 | leaf | node (l : T2) (k : Nat) (r : T2)
inductive T3 | leaf (k : Nat) | node (a b c : T3)

/-! ## Constructors with two and three recursive fields -/

def T2.full : Nat → T2 | 0 => .leaf | n + 1 => .node (T2.full n) n (T2.full n)
def T3.full : Nat → T3 | 0 => .leaf 1 | n + 1 => .node (T3.full n) (T3.full n) (T3.full n)

/- an accumulator -/
def T2.toList : T2 → List Nat → List Nat | .leaf, s => s | .node l k r, s => l.toList (k :: r.toList s)
theorem r_toList : (T2.full 4).toList [] = [0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0] := rfl

def T3.accum : T3 → List Nat → List Nat | .leaf k, s => k :: s | .node a b c, s => c.accum (b.accum (a.accum s))
theorem r_accum : (T3.full 4).accum [] = List.replicate 81 1 := rfl

/- a second argument that is matched on too -/
def T2.beq : T2 → T2 → Bool
  | .leaf, .leaf => true
  | .node l k r, .node l' k' r' => Nat.beq k k' && l.beq l' && r.beq r'
  | .leaf, .node .. => false
  | .node .., .leaf => false
theorem r_beq : (T2.full 3).beq (T2.full 3) = true := rfl

/- an `if` with a comparison of `Nat`s in a search tree -/
def T2.lookup (x : Nat) : T2 → Bool
  | .leaf => false
  | .node l k r => if x < k then l.lookup x else if k < x then r.lookup x else true
theorem r_lookup :
    T2.lookup 5 (.node .leaf 1 (.node .leaf 2 (.node .leaf 3 (.node (.node .leaf 5 .leaf) 6 .leaf)))) = true := rfl

/- expressions with an if-then-else, and an environment -/
inductive X | lit (n : Nat) | var | ite (c a b : X) | bind (a b : X)
def X.eval : X → Nat → Nat
  | .lit n, _ => n
  | .var, e => e
  | .ite c a b, e => match c.eval e with | 0 => b.eval e | _ + 1 => a.eval e
  | .bind a b, e => b.eval (a.eval e)
def X.deep : Nat → X | 0 => .var | n + 1 => .bind (.ite .var (.lit n) .var) (X.deep n)
theorem r_eval : (X.deep 4).eval 7 = 0 := rfl

/-! ## Several changing arguments, calls that go deeper than one constructor -/

def three : Nat → Nat → Nat → Nat → Nat | 0, a, _, _ => a | n + 1, a, b, c => three n b c a
theorem r_three : three 5 1 2 3 = 3 := rfl

def half : Nat → Nat | 0 => 0 | 1 => 0 | n + 2 => (half n).succ
theorem r_half : half 12 = 6 := rfl

def fold2 : Nat → Bool → Bool | 0, a => a | 1, a => !a | n + 2, a => fold2 (n + 1) (fold2 n a)
theorem r_fold2 : fold2 6 true = true := rfl

/-! ## Mutual recursion -/

mutual
def ev : Nat → Bool | 0 => true | n + 1 => od n
def od : Nat → Bool | 0 => false | n + 1 => ev n
end
theorem r_even : ev 9 = false := rfl

/-! ## Conditions -/

def count (p : Nat) : List Nat → Nat | [] => 0 | x :: xs => if x < p then (count p xs).succ else count p xs
theorem r_count : count 3 [1, 2, 3, 4, 1] = 3 := rfl

def countB (p : Nat) : List Nat → Nat | [] => 0 | x :: xs => if x == p || x == 3 then (countB p xs).succ else countB p xs
theorem r_countB : countB 1 [1, 2, 3, 4, 1] = 3 := rfl

/- a `match` on a computed value -/
def classify : List Nat → Nat → Nat
  | [], a => a
  | x :: xs, a => match Nat.sub x 2 with | 0 => classify xs a | y + 1 => classify xs y
theorem r_classify : classify [1, 5, 2, 4, 1] 0 = 1 := rfl

/- a `let` whose value depends on the variables -/
def letAcc : List Nat → Nat → Nat
  | [], a => a
  | x :: xs, a => let y := Nat.sub x a; match y with | 0 => letAcc xs a | z + 1 => letAcc xs z
theorem r_letAcc : letAcc [1, 5, 2, 4, 1] 0 = 4 := rfl

/- a `match` on a field, which the memo knows by its accessor -/
structure Buf where data : List Nat
def drain : Nat → Buf → Nat → Nat | 0, _, a => a | n + 1, b, a => match b.data with | [] => a | x :: xs => drain n ⟨xs⟩ x
theorem r_field : drain 6 ⟨[1, 5, 2, 4]⟩ 0 = 4 := rfl

/- the decidable equality of a structure -/
def findFin (n : Nat) (p : Fin n) : List (Fin n) → Bool | [] => false | x :: xs => if x = p then true else findFin n p xs
def mk (i n : Nat) : Fin (n + i + 1) := ⟨i, Nat.lt_succ_of_le (Nat.le_add_left i n)⟩
theorem r_findFin : findFin 5 (mk 3 1) [mk 0 4, mk 1 3, mk 2 2, mk 3 1] = true := rfl

/-! ## Corners -/

/- a `let` whose value, with its variables, goes under a binder -/
def letLam : List Nat → Nat → Nat | [], a => a | x :: xs, a => let y := Nat.sub x a; letLam xs ((fun z => Nat.sub z y) x)
theorem r_letLam : letLam [3, 5, 2, 4, 1] 1 = 1 := rfl

/- projections of projections that no constructor resolves in the rule -/
def chain : List Nat → (Nat × Nat) × Nat → Nat | [], s => s.1.1 | x :: xs, s => chain xs ((s.1.2, x), s.1.1)
theorem r_chain : chain [1, 2, 3, 4] ((0, 0), 0) = 3 := rfl

/- a scrutinee that reduces to `Nat.succ` of a computed term: its field is `Nat.sub x 1` only once that is computed -/
def succOf (x : Nat) : Nat := Nat.succ (Nat.sub x 1)
def viaSucc : List Nat → Nat → Nat | [], a => a | x :: xs, a => match succOf x with | 0 => a | y + 1 => viaSucc xs (Nat.sub y a)
theorem r_succ : viaSucc [3, 5, 2, 4] 0 = 3 := rfl

/-! ## What a rule does not evaluate yet -/

/- an accumulator: each round adds to a term that is evaluated at the end -/
def accSum : List Nat → Nat → Nat | [], a => a | x :: xs, a => accSum xs (a + x)
theorem r_accSum : accSum [1, 2, 3, 4] 0 = 10 := rfl

/- a larger term, whose operands are arithmetic too -/
def arith : List Nat → Nat → Nat | [], a => a | x :: xs, a => arith xs (a * 31 + (x - 7) * 2)
theorem r_arith : arith [10, 20, 30] 1 = 36409 := rfl

/- a class-generic loop at one instance, whose comparison looks at a field.  (`Fin`'s own instance comes from
   `Fin.instLinearOrderPackage`, 2 MB of order lemmas.) -/
structure Key where id : Nat
instance : BEq Key := ⟨fun a b => a.id == b.id⟩
theorem r_elem : List.elem (⟨3⟩ : Key) [⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩] = true := rfl

/- a loop called with many keys: they are a parameter of its recursor -/
def T2.insert (x : Nat) : T2 → T2
  | .leaf => .node .leaf x .leaf
  | .node l k r => if x < k then .node (l.insert x) k r else if k < x then .node l k (r.insert x) else .node l k r
def T2.ofList : List Nat → T2 → T2 | [], t => t | x :: xs, t => T2.ofList xs (t.insert x)
theorem r_insert : (T2.ofList [4, 2, 6, 1, 3, 5, 2] .leaf).toList [] = [1, 2, 3, 4, 5, 6] := rfl

/- a function that a rule passes on -/
def cps : Nat → (Nat → Nat) → Nat | 0, k => k 0 | n + 1, k => cps n (fun x => k x + x * n)
theorem r_cps : cps 4 (fun x => Nat.sub (x * 2 + 5) x) = 5 := rfl

/- a function that is only wrapped: there is nothing to prepare under its `λ`s -/
def allBelow : (n : Nat) → ((i : Nat) → i < n → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f n (Nat.lt_succ_self n) && allBelow n fun i h => f i (Nat.lt_succ_of_lt h)
theorem r_below : allBelow 5 (fun i _ => Nat.ble i 4) = true := rfl

/- a function with which a loop is entered; `cps` with the bare recursor, whose arguments include it -/
noncomputable def cpsRec (n : Nat) : (Nat → Nat) → Nat :=
  Nat.rec (motive := fun _ => (Nat → Nat) → Nat) (fun k => k 0) (fun n ih k => ih fun x => k x + x * n) n
theorem r_enter : cpsRec 4 (fun x => Nat.sub (x * 2 + 5) x) = 5 := rfl

/- the rule of the outer loop runs the inner one, over a list that is known, at a variable -/
def step (n : Nat) : List (Nat × Nat) → Option Nat | [] => none | (a, b) :: es => if a = n then some b else step n es
def steps : Nat → Nat → Option Nat
  | 0, n => some n
  | k + 1, n => match step n [(1, 2), (2, 3), (3, 1)] with | none => none | some m => steps k m
theorem r_steps : steps 7 1 = some 2 := rfl
