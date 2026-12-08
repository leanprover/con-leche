module

public import ConLeche.Model.Inductives.BlockRecs
import ConLeche.Verify.InstallGuards
import ConLeche.Verify.Cached.Scoped
import ConLeche.Verify.Inductives.DirectInv

public section

/-!
# The model at a block's table push (task NOTERM, L5 Block install, sub-lane S)

A block's install ends with its projection tables pushed (`Env.pushDelta [] Q`): the constants
stay, so every law but the two that read the tables stays as it is; the projection-table
discipline `ProjOkT` takes each new table's head data (`TableHead`: its structure and
constructor stored, no reserved name), the tower law `TowerOk` is the tables' check
(`blockTables_towerOk_at`, sub-lane T).
-/

namespace ConLeche.Model
open ConLeche.Sem ConLeche.SetModel ConLeche.SetTheory
open ConLeche (Env Expr Name Level ConstantInfo ConstantVal BlockShape MemberShape ProjTable
  σ₀ ρ₀ pureOps)

universe w

variable {V : Type w} [SetTheory V]

omit [SetTheory V] in
/-- **A member's recursor name is reserved only if the member's is** (`reservedBasisNames` is
four `.str _ "rec"` names and twelve others, none of that shape). -/
theorem reservedBasisNames_str_rec' {T : Name}
    (h : ConLeche.reservedBasisNames.contains T = false) :
    ConLeche.reservedBasisNames.contains (T.str "rec") = false := by
  revert h
  simp +decide [ConLeche.reservedBasisNames, Name.str.injEq, ConLeche.eqName,
    ConLeche.eqReflName, ConLeche.natName, ConLeche.natZeroName, ConLeche.natSuccName,
    ConLeche.emptyName, ConLeche.falseName,
    ConLeche.quotName, ConLeche.quotMkName, ConLeche.quotLiftName, ConLeche.quotIndName,
    ConLeche.quotSoundName]
  intro h1 _ _ h4 _ _ _ h8 _ h10 _ _ _ _ _ _
  exact ⟨h1, h4, h8, h10⟩

omit [SetTheory V] in
/-- **The discipline across pushed tables**, each with its head data. -/
theorem ProjOkT.pushList {E : Env} (h : ConLeche.ProjOkT E) :
    ∀ (L : List ProjTable), (∀ t ∈ L, ConLeche.TableHead E t) →
      ConLeche.ProjOkT ⟨E.consts, L ++ E.tables⟩
  | [], _ => by cases E; exact h
  | t :: L, hL => by
    have ih := ProjOkT.pushList h L fun t ht => hL t (List.mem_cons_of_mem _ ht)
    exact ConLeche.Verify.ProjOkT.pushTable (env := ⟨E.consts, L ++ E.tables⟩) ih
      (ConLeche.TableHead.mono (fun _ _ _ hf => hf) (hL t List.mem_cons_self))

/-- **The model at a table push**: every law that reads no table is the model's, the
discipline takes the tables' head data, the tower law and the string literal's law are given. -/
theorem EnvModel.pushTables {E : Env} (m : EnvModel V E) {Q : List ProjTable}
    (hwf : ConLeche.EnvWF (E.pushDelta [] Q)) (hhead : ∀ t ∈ Q, ConLeche.TableHead E t)
    (htow : ∀ φ, TowerOk (E.pushDelta [] Q) m.M φ) (hstr : StrLaw (E.pushDelta [] Q) m.M) :
    ∃ m' : EnvModel V (E.pushDelta [] Q), m'.M = m.M ∧ m'.lfpBlocks = m.lfpBlocks :=
  ⟨{ wf := hwf
     M := m.M
     const_ty := m.const_ty
     defn := m.defn
     ctor_arity := m.ctor_arity
     laws :=
       { proj_ok := by
           have h := ProjOkT.pushList m.laws.proj_ok Q.reverse
             fun t ht => hhead t (List.mem_reverse.mp ht)
           exact h
         rec_ctors := m.laws.rec_ctors
         nat_heads := m.laws.nat_heads
         nat_ops := m.laws.nat_ops
         div_mod := m.laws.div_mod
         byte_ops := m.laws.byte_ops
         str_law := hstr
         str_of_list := m.laws.str_of_list
         char_of_nat := m.laws.char_of_nat
         eq_law := m.laws.eq_law
         rec_rules := m.laws.rec_rules
         reduce_ops := m.laws.reduce_ops
         tower_ok := htow
         basis_pinned := m.laws.basis_pinned }
     lfpBlocks := m.lfpBlocks
     lfp_ok := m.lfp_ok }, rfl, rfl⟩

end ConLeche.Model
