module

public import ConLeche.Kernel.Inductives.Positivity
public import ConLeche.Verify.Shift
import ConLeche.Verify.Inductives.TargetAuxFire

public section

/-!
# Member and level occurrences

`Expr.nestOcc ns lo hi` says that a term mentions a constant of `ns` or a free variable
in `lo ..< hi`.  How it behaves under replacement, abstraction, closing a telescope and
application, and what a closed spine's unused binders say about its domains.
-/

namespace ConLeche

/-- A replacement whose images off the holes mention no member keeps a term free of members when
the term mentions no hole. -/
theorem nestOcc_replaceFVars_false {g : Nat → Option Expr} {a : Expr} {names : List Name}
    {lo hi : Nat}
    (outside : ∀ i r, ¬ (lo ≤ i ∧ i < hi) → g i = some r → r.nestOcc names 0 0 = false)
    (free : a.nestOcc names lo hi = false) :
    (a.replaceFVars g).nestOcc names 0 0 = false := by
  induction a with
  | fvar i ty =>
    rw [Expr.nestOcc, decide_eq_false_iff_not] at free
    rw [Expr.replaceFVars]
    cases h : g i with
    | none => simp [Expr.nestOcc]
    | some z => exact outside i z free h
  | _ => simp_all [Expr.nestOcc, Expr.replaceFVars]

theorem nestOcc_abstract1_false {a : Expr} {names : List Name} (free : a.nestOcc names 0 0 = false) :
    ∀ i k, (a.abstract1 i k).nestOcc names 0 0 = false := by
  induction a with
  | fvar a ty => intro i k; by_cases h : a = i <;> simp [Expr.abstract1, Expr.nestOcc, h]
  | bvar a => intro i k; rfl
  | _ => simp_all [Expr.abstract1, Expr.nestOcc]

theorem nestOcc_closeTelescope_false {bs : List Expr} {d : Nat} {e : Expr} {names : List Name}
    (free : ∀ b ∈ bs, b.nestOcc names 0 0 = false) (h : e.nestOcc names 0 0 = false) :
    (closeTelescope bs d e).nestOcc names 0 0 = false := by
  induction bs generalizing d with
  | nil => exact h
  | cons a as ih =>
    simp only [closeTelescope, Expr.nestOcc, Bool.or_eq_false_iff]
    exact ⟨free a List.mem_cons_self,
        nestOcc_abstract1_false (ih (fun _ h => free _ (.tail _ h))) _ _⟩

theorem nestOcc_mkAppN_false_iff {a : Expr} {as : List Expr} {names : List Name} :
    (a.mkAppN as).nestOcc names 0 0 = false ↔
      a.nestOcc names 0 0 = false ∧ ∀ b ∈ as, b.nestOcc names 0 0 = false := by
  induction as generalizing a with
  | nil => simp [Expr.mkAppN]
  | cons b bs ih =>
    rw [show a.mkAppN (b :: bs) = (Expr.app a b).mkAppN bs from rfl, ih, List.forall_mem_cons]
    simp only [Expr.nestOcc, Bool.or_eq_false_iff, and_assoc]

section
variable {d : Nat} {e : Expr}

/-- Abstracting a level other than `i` keeps a mention of `i`. -/
theorem nestOcc_abstract1_level {i d : Nat} (ne : i ≠ d) (e : Expr) (k : Nat)
    (h : e.nestOcc [] i (i + 1) = true) : (e.abstract1 d k).nestOcc [] i (i + 1) = true := by
  induction e generalizing k with
  | fvar j t =>
    simp only [Expr.nestOcc, decide_eq_true_eq] at h
    have eq : j = i := by omega
    subst j
    simp [Expr.abstract1, ne, Expr.nestOcc]
  | _ => simp_all [Expr.abstract1, Expr.nestOcc] <;> grind

end

section
variable {d : Nat} {e : Expr}

/-- A term scoped below `d` mentions only levels below `d`. -/
theorem nestOcc_level_lt {j : Nat} (sc : Expr.WScoped d e) (occ : e.nestOcc [] j (j + 1) = true) :
    j < d := by
  induction e <;> simp_all [Expr.WScoped, Expr.nestOcc] <;> grind

end

section
variable {i : Nat} {d : Nat} {a : Expr} {e : Expr} {k : NestFieldKind}

/-- Closing a spine keeps a term free of the members and of the levels `lo ..< hi`, when the
spine's domains are. -/
theorem nestOcc_closeTelescope {ns : List Name} {lo hi : Nat} {bs : List Expr}
    (args : ∀ b ∈ bs, Expr.nestOcc ns lo hi b = false)
    (h : e.nestOcc ns lo hi = false) : (closeTelescope bs d e).nestOcc ns lo hi = false := by
  have sub : ∀ {x : Expr}, x.nestOcc ns lo hi = false → ∀ i k, (x.abstract1 i k).nestOcc ns lo hi = false := by
    intro x hx i k
    induction x generalizing k with
    | fvar => simp only [Expr.abstract1]; split <;> simp_all [Expr.nestOcc]
    | _ => simp_all [Expr.abstract1, Expr.nestOcc]
  induction bs generalizing d with
  | nil => exact h
  | cons b bs ih =>
    simp only [closeTelescope, Expr.nestOcc, Bool.or_eq_false_iff]
    exact ⟨args b List.mem_cons_self, sub (ih (fun _ hb => args _ (.tail _ hb))) _ _⟩

end

/-- A level below `d` that the spine closed at `d` does not mention is mentioned by none of its
domains. -/
theorem nestOcc_closeTelescope_domain {bs : List Expr} {b d i : Nat} {e t : Expr} (lt : b < d)
    (free : (closeTelescope bs d t).nestOcc [] b (b + 1) = false) (he : bs[i]? = some e) :
    e.nestOcc [] b (b + 1) = false := by
  induction bs generalizing d i with
  | nil => exact nomatch he
  | cons a bs ih =>
    simp only [closeTelescope, Expr.nestOcc, Bool.or_eq_false_iff] at free
    cases i with
    | zero => exact (Option.some.inj he : a = e) ▸ free.1
    | succ i => exact ih (d := d + 1) (by omega) (Expr.nestOcc_abstract1_earlier _ (by omega) _ free.2) he

end ConLeche
