module

public import ConLeche.Cached.AxiomRule
import ConLeche.Verify.Cached.Erase

public section

/-!
# The memoized walks list exactly what is read

`Lists x L`: the walk's state `x` holds the names of `L`, no others, and stays usable.  So the cached
lists of names (`needsGo`, `NeedsSt.const`, `NeedsSt.table`, `declReads`, `certReadsC`) have the
members of the specification's (`Expr.needs`, `ConstantInfo.needs`, `ProjTable.needs`,
`Declaration.reads`, `certReads`).
-/

namespace ConLeche.Cached

open ConLeche

private theorem mem_appendList {α : Type} {a : α} {xs : Array α} {l : List α} :
    a ∈ xs ++ l ↔ a ∈ xs ∨ a ∈ l := by
  simp only [Array.mem_def, Array.toList_appendList, List.mem_append]

/-- The names so far are those of `L`, and hold those of every subterm walked. -/
structure Lists (x : NeedsSt) (L : List Name) : Prop where
  seen : ∀ e, x.1.contains e = true → ∀ n ∈ e.needs, n ∈ x.2
  mem : ∀ n, n ∈ x.2 ↔ n ∈ L

theorem Lists.empty : Lists ({}, #[]) [] := ⟨fun e he => by simp at he, fun _ => by simp⟩

theorem Lists.congr {x : NeedsSt} {L L' : List Name} (h : Lists x L) (hL : ∀ n, n ∈ L ↔ n ∈ L') :
    Lists x L' := ⟨h.seen, fun n => (h.mem n).trans (hL n)⟩

theorem Lists.names {x : NeedsSt} {L : List Name} (h : Lists x L) (ns : List Name) :
    Lists (x.names ns) (L ++ ns) :=
  ⟨fun e he n hn => mem_appendList.mpr (.inl (h.seen e he n hn)), fun n => by
    rw [show (x.names ns).2 = x.2 ++ ns from rfl, mem_appendList, h.mem, List.mem_append]⟩

private theorem insert {x : NeedsSt} {L : List Name} (h : Lists x L) {e : Expr}
    (he : ∀ n ∈ e.needs, n ∈ L) : Lists (x.1.insert e, x.2) L :=
  ⟨fun k hk n hn => by
    simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at hk
    rcases hk with rfl | hk
    · exact (h.mem n).mpr (he n hn)
    · exact h.seen k hk n hn, h.mem⟩

/-- **The memoized walk of an expression adds the names it reads.** -/
theorem Lists.expr (e : Expr) : ∀ {x : NeedsSt} {L : List Name}, Lists x L →
    Lists (x.expr e) (L ++ e.needs) := by
  have hit : ∀ {x : NeedsSt} {L : List Name} {e : Expr}, Lists x L → x.1.contains e = true →
      Lists x (L ++ e.needs) := fun h hc => h.congr fun n =>
    ⟨fun hn => List.mem_append_left _ hn, fun hn => (List.mem_append.mp hn).elim id fun hn =>
      (h.mem n).mp (h.seen _ hc n hn)⟩
  have last : ∀ {x : NeedsSt} {L : List Name} {e : Expr}, Lists x (L ++ e.needs) →
      Lists (x.1.insert e, x.2) (L ++ e.needs) := fun h =>
    insert h fun n hn => List.mem_append_right _ hn
  unfold NeedsSt.expr
  induction e with
  | bvar i | sort u => intro x L h; simpa [needsGo, Expr.needs] using h
  | const n us =>
    intro x L h
    have := h.names [n]
    refine ⟨?_, ?_⟩
    · intro e he m hm
      exact Array.mem_push_of_mem _ (h.seen e he m hm)
    · intro m
      rw [needsGo, Array.mem_push, h.mem]; simp [Expr.needs]
  | lit l => intro x L h; exact h.names (litNeeds l)
  | fvar i ty ih =>
    intro x L h
    rw [needsGo]
    split
    · rename_i hc; exact hit h hc
    · exact last (ih h)
  | app f a ihf iha =>
    intro x L h
    rw [needsGo]
    split
    · rename_i hc; exact hit h hc
    · exact last ((iha (ihf h)).congr fun n => by simp [Expr.needs, List.append_assoc])
  | lam ty b iht ihb | forallE ty b iht ihb =>
    intro x L h
    rw [needsGo]
    split
    · rename_i hc; exact hit h hc
    · exact last ((ihb (iht h)).congr fun n => by simp [Expr.needs, List.append_assoc])
  | letE ty v b iht ihv ihb =>
    intro x L h
    rw [needsGo]
    split
    · rename_i hc; exact hit h hc
    · exact last ((ihb (ihv (iht h))).congr fun n => by simp [Expr.needs, List.append_assoc])
  | proj s i e ih =>
    intro x L h
    rw [needsGo]
    split
    · rename_i hc; exact hit h hc
    · have h1 : Lists (x.1, x.2.push s) (L ++ [s]) :=
        ⟨fun e he m hm => Array.mem_push_of_mem _ (h.seen e he m hm), fun m => by
          rw [Array.mem_push, h.mem]; simp⟩
      exact last ((ih h1).congr fun n => by simp [Expr.needs, List.append_assoc])

theorem Lists.foldl {α : Type} {f : NeedsSt → α → NeedsSt} {g : α → List Name}
    (hf : ∀ {x L} a, Lists x L → Lists (f x a) (L ++ g a)) : ∀ (l : List α) {x : NeedsSt}
    {L : List Name}, Lists x L → Lists (l.foldl f x) (L ++ l.flatMap g)
  | [], _, _, h => by simpa using h
  | a :: l, _, _, h => by
    simpa [List.append_assoc] using Lists.foldl hf l (hf a h)

theorem Lists.rule {x : NeedsSt} {L : List Name} (r : RecRule) (h : Lists x L) :
    Lists (x.rule r) (L ++ r.needs) := by
  have h1 := (Lists.expr r.rhs h).names [r.ctor]
  unfold NeedsSt.rule RecRule.needs
  cases hf : r.fire with
  | nested _ pins =>
    refine (Lists.foldl (fun e => Lists.expr e) pins h1).congr fun n => ?_
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    grind
  | _ =>
    refine h1.congr fun n => ?_
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    grind

theorem Lists.const {x : NeedsSt} {L : List Name} (ci : ConstantInfo) (h : Lists x L) :
    Lists (x.const ci) (L ++ ci.needs) := by
  have h1 := Lists.expr ci.toConstantVal.type h
  unfold NeedsSt.const ConstantInfo.needs
  cases ci with
  | defnInfo cv v _ =>
    simpa [List.append_assoc, ConstantInfo.toConstantVal] using (Lists.expr v h1).names (pinFootprint cv.name)
  | recInfo cv mI rP isK rules =>
    simpa [List.append_assoc, ConstantInfo.toConstantVal] using
      (Lists.foldl (fun r => Lists.rule r) rules h1).names (pinFootprint cv.name)
  | indInfo cv caps =>
    simpa [List.append_assoc, ConstantInfo.toConstantVal] using (h1.names caps.all).names (pinFootprint cv.name)
  | axiomInfo cv | thmInfo cv | ctorInfo cv =>
    simpa [List.append_assoc, ConstantInfo.toConstantVal] using h1.names (pinFootprint cv.name)

theorem Lists.table {x : NeedsSt} {L : List Name} (t : ProjTable) (h : Lists x L) :
    Lists (x.table t) (L ++ t.needs) := by
  refine (Lists.foldl (fun e => Lists.expr e) t.bodies.toList (h.names [t.structName, t.ctor])).congr
    fun n => ?_
  simp [ProjTable.needs]

theorem Lists.record {x : NeedsSt} {L : List Name} (ci : ConstantInfo) (h : Lists x L) :
    Lists (x.record ci) (L ++ ci.reads) := by
  have h1 := Lists.expr ci.toConstantVal.type h
  unfold NeedsSt.record ConstantInfo.reads
  cases ci with
  | recInfo cv mI rP isK rules =>
    have := Lists.foldl (f := fun x (r : RecRule) => (NeedsSt.expr x r.rhs).names [r.ctor])
      (g := fun r => r.ctor :: r.rhs.needs)
      (fun r h => ((Lists.expr r.rhs h).names [r.ctor]).congr fun n => by simp; grind) rules h1
    simpa [List.append_assoc] using this
  | _ => simpa using h1

/-- **What an expression's walk from scratch lists is what the expression reads.** -/
theorem mem_needsGo {e : Expr} {n : Name} : n ∈ (needsGo {} #[] e).2 ↔ n ∈ e.needs := by
  simpa [NeedsSt.expr] using (Lists.expr e Lists.empty).mem n

/-- **The walk of a declaration lists what it mentions.** -/
theorem mem_declReads {d : Declaration} {n : Name} : n ∈ declReads d ↔ n ∈ d.reads := by
  have key : ∀ {x : NeedsSt} {L : List Name}, Lists x L → (n ∈ x.2.toList ↔ n ∈ L) :=
    fun h => Array.mem_toList_iff.trans (h.mem n)
  cases d with
  | axiomDecl cv | quotDecl _ cv => exact (key (Lists.expr cv.type Lists.empty)).trans (by simp [Declaration.reads])
  | defnDecl cv v _ | thmDecl cv v | opaqueDecl cv v =>
    exact (key (Lists.expr v (Lists.expr cv.type Lists.empty))).trans (by simp [Declaration.reads])
  | indDecl block _ =>
    exact (key (Lists.foldl (fun c => Lists.record c) block Lists.empty)).trans
      (by simp [Declaration.reads])

/-- **The names the checker reads for an operation**, by the walk. -/
theorem mem_certReadsC {pins : List NatOpPinSet} {op n : Name} :
    n ∈ certReadsC pins op ↔ n ∈ certReads pins op := by
  have := (Lists.foldl (fun e => Lists.expr e) (pins.flatMap (certExprs · op)) Lists.empty).mem n
  simp only [List.nil_append] at this
  simp only [certReadsC, certReads, List.cons_append, List.mem_cons, List.mem_append,
    Array.mem_toList_iff, this]

end ConLeche.Cached
