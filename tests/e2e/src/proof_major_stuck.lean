--#export demo_eq
/- Task #658: a recursor's major premise that is a proof is not
head-normalized (lean4#15371: `if (!is_prop(infer_type(major))) major =
whnf(major);` in `inductive_reduce_rec`).

`Idx` is a proposition with a large eliminator that is neither K-like
(its constructor has a field) nor a structure (it has an index), so no
rescue applies to its major.  `h := Ω (Idx 0) (Idx.mk True.intro)` is a
proof of `Idx 0` with no weak-head normal form (`Ω` as in
`k_rescue_stuck.lean`).  `demo` eliminates `h` into `Nat`.

Before task #658 the checker head-normalized `h` to fire the rule and
never returned (as the released kernel v4.36 does).  Now the recursor
application is stuck, and the claim `demo = 5` is rejected at once.

Hand-patched like `k_rescue_stuck`: the source proves `demo_eq` by
`sorry` (an `rfl` would hang the elaborator), and the committed stream
carries `@Eq.refl.{1} Nat 5` instead (`scripts/splice-rfl.py`).

Verdict: reject (exit 1), as lean4 master.  Target: reject. -/
def P : Prop := ∀ A : Prop, A → A

local notation "δ" => (fun z : P => z (P → P) (fun x => x) z)
local notation "Ω" =>
  (δ (fun (A : Prop) (a : A) =>
    @Eq.rec Prop (P → P)
      (fun (B : Prop) (_ : (P → P) = B) => B)
      δ A (propext (Iff.intro (fun _ => a) (fun _ x => x)))))

inductive Idx : Nat → Prop
  | mk (t : True) : Idx 0

def h : Idx 0 := Ω (Idx 0) (Idx.mk True.intro)

noncomputable def demo : Nat := @Idx.rec (fun _ _ => Nat) (fun _ => 5) 0 h

theorem demo_eq : demo = 5 := sorry
