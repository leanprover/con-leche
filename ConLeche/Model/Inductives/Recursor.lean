module

public import ConLeche.Model.Inductives.Positive

public section

namespace ConLeche.Model
open SetModel SetTheory Tower

universe w
variable {V : Type w} [SetTheory V] {k : Nat}

structure Call (V : Type w) (k : Nat) where
  cls : Fin k
  indices : List V
  major : V

structure RecField (V : Type w) (k : Nat) (fs : List V) where
  slot : Fin fs.length
  cls : Fin k
  arity : Nat
  args : TeleS V arity
  indices : List V → List V

namespace RecField

variable {fs : List V} (r : RecField V k fs)

@[expose] noncomputable def call (xs : List V) : Call V k :=
  ⟨r.cls, r.indices xs, appList (fs.get r.slot) xs⟩

@[expose] noncomputable def hypothesis (f : Call V k → V) : V :=
  lamTele r.args fun xs => f (r.call xs)

theorem beta (f : Call V k → V) {xs : List V} (hx : FitsS r.args xs) :
    appList (r.hypothesis f) xs = f (r.call xs) := appList_lamTele _ hx

end RecField

structure Algebra (V : Type w) (k : Nat) where
  count : Fin k → Nat
  indices : (c : Fin k) → TeleS V (count c)
  major : Fin k → List V → V
  motive : Fin k → V
  minor : Fin k → Nat → V
  fields : Fin k → Nat → (fs : List V) → List (RecField V k fs)
  ctor : Call V k → Nat → List V → Prop

namespace Algebra

variable (A : Algebra V k)

inductive Valid : Call V k → Prop where
  | intro {c xs x} : FitsS (A.indices c) xs → x ∈ˢ A.major c xs → Valid ⟨c, xs, x⟩

@[expose] noncomputable def result (a : Call V k) : V :=
  appList (A.motive a.cls) (a.indices ++ [a.major])

@[expose] noncomputable def step (c : Fin k) (j : Nat) (fs : List V) (f : Call V k → V) : V :=
  appList (A.minor c j) (fs ++ (A.fields c j fs).map fun r => r.hypothesis f)

inductive Eval : Call V k → V → Prop where
  | intro {a j fs} (f : Call V k → V) : A.ctor a j fs →
      (∀ r ∈ A.fields a.cls j fs, ∀ xs, FitsS r.args xs → Eval (r.call xs) (f (r.call xs))) →
      Eval a (A.step a.cls j fs f)

structure Sound : Prop where
  target : ∀ a, A.Valid a → IsTy (A.result a)
  child : ∀ a j fs, A.ctor a j fs →
    ∀ r ∈ A.fields a.cls j fs, ∀ xs, FitsS r.args xs → A.Valid (r.call xs)
  minor : ∀ a j fs, A.ctor a j fs → ∀ f : Call V k → V,
    (∀ r ∈ A.fields a.cls j fs, ∀ xs, FitsS r.args xs →
      f (r.call xs) ∈ˢ A.result (r.call xs)) → A.step a.cls j fs f ∈ˢ A.result a
  unique : ∀ a j fs j' fs', A.ctor a j fs → A.ctor a j' fs' →
    (j = j' ∧ fs = fs') ∨ ∀ x y, x ∈ˢ A.result a → y ∈ˢ A.result a → x = y
  induction : ∀ P : Call V k → Prop,
    (∀ a j fs, A.ctor a j fs →
      (∀ r ∈ A.fields a.cls j fs, ∀ xs, FitsS r.args xs → P (r.call xs)) → P a) →
    ∀ a, A.Valid a → P a

variable {A} (h : A.Sound)
include h

theorem Sound.mem {a : Call V k} {v : V} (e : A.Eval a v) : v ∈ˢ A.result a := by
  induction e with
  | intro f hc _ ih => exact h.minor _ _ _ hc f ih

theorem Sound.functional {a : Call V k} {v : V} (e : A.Eval a v) :
    ∀ {w}, A.Eval a w → v = w := by
  induction e with
  | @intro a j fs f hc children ih =>
    intro w other
    cases other with
    | @intro _ j' fs' g hc' children' =>
      rcases h.unique a j fs j' fs' hc hc' with ⟨rfl, rfl⟩ | sub
      · unfold step
        refine congrArg (fun ys => appList _ (fs ++ ys)) (List.map_congr_left fun r hr => ?_)
        exact lamTele_congr r.args fun xs hx => ih r hr xs hx (children' r hr xs hx)
      · exact sub _ _ (h.mem (.intro f hc children)) (h.mem (.intro g hc' children'))

theorem Sound.total (a : Call V k) (ha : A.Valid a) : ∃ v, A.Eval a v := by
  classical
  refine h.induction (fun b => ∃ v, A.Eval b v) (fun b j fs hc ih => ?_) a ha
  let f := fun x => if hx : ∃ v, A.Eval x v then Classical.choose hx else empty
  refine ⟨_, .intro f hc fun r hr xs hx => ?_⟩
  have ex := ih r hr xs hx
  unfold f
  rw [dite_eq_left ex]
  exact Classical.choose_spec ex

noncomputable def Sound.value (a : Call V k) : V := by
  classical
  exact if ha : A.Valid a then Classical.choose (h.total a ha) else empty

theorem Sound.eval (a : Call V k) (ha : A.Valid a) : A.Eval a (h.value a) := by
  unfold value
  rw [dite_eq_left ha]
  exact Classical.choose_spec (h.total a ha)

theorem Sound.iota {a : Call V k} {j : Nat} {fs : List V} (ha : A.Valid a)
    (hc : A.ctor a j fs) : h.value a = A.step a.cls j fs h.value :=
  h.functional (h.eval a ha)
    (.intro h.value hc fun r hr xs hx => h.eval _ (h.child _ _ _ hc r hr xs hx))

noncomputable def Sound.leaf (c : Fin k) : V :=
  lamTele (A.indices c) fun xs => lamV (A.major c xs) fun x => h.value ⟨c, xs, x⟩

theorem Sound.leaf_mem (c : Fin k) :
    h.leaf c ∈ˢ piTele (A.indices c) fun xs => piV (A.major c xs) fun x =>
      A.result ⟨c, xs, x⟩ :=
  lamTele_mem _ (fun _ hx => lamV_mem
    (fun _ hm => h.mem (h.eval _ (.intro hx hm)))
    (fun _ hm => h.target _ (.intro hx hm))) fun _ _ => IsTy_piV

theorem Sound.apply {c : Fin k} {xs : List V} {x : V}
    (hx : FitsS (A.indices c) xs) (hm : x ∈ˢ A.major c xs) :
    appList (h.leaf c) (xs ++ [x]) = h.value ⟨c, xs, x⟩ := by
  unfold leaf
  rw [appList_append, appList_lamTele _ hx, appList_cons, appList_nil, app_lamV hm]

end Algebra
end ConLeche.Model
