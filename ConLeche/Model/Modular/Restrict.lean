module

import ConLeche.Model.Modular.RestrictNat
import ConLeche.Model.Modular.RestrictRules
public import ConLeche.Model.Modular.RestrictLfp

public section

/-!
# A context's model, read from its sources' models

The first half of the modular theorem's amalgamation (`ConLeche/Modular.lean`): a context read
from its sources (`CtxRead`), with a covered model of each source whose values are the context's
on every name read alike, has a model (`CtxModel`): every law of a context constant is read off
its source's law (`Model/Modular/Restrict{Agree,Base,Nat,Rules,Lfp}.lean`), and the context
records its sources' blocks.
-/

namespace ConLeche.Model.Modular

open ConLeche ConLeche.Modular ConLeche.Model ConLeche.Verify ConLeche.Sem SetTheory

universe w

namespace CtxSrc

variable {V : Type w} [SetTheory V] {C : Env} {E R : Name → Env}
  {MC : Name → List Nat → V} (S : CtxSrc V C E R MC)
include S

/-- **The context's model**, at the values `MC`. -/
noncomputable def model : EnvModel V C where
  wf := S.wf
  M := MC
  const_ty := S.const_ty
  defn := S.defn
  ctor_arity := S.ctor_arity
  laws :=
    { proj_ok := S.proj_ok
      rec_ctors := S.rec_ctors
      nat_heads := S.nat_heads
      nat_ops := S.nat_ops
      div_mod := S.div_mod
      byte_ops := S.byte_ops
      str_law := S.str_law
      str_of_list := S.str_of_list
      char_of_nat := S.char_of_nat
      eq_law := S.eq_law
      rec_rules := S.rec_rules
      reduce_ops := S.reduce_ops
      tower_ok := S.tower_ok
      basis_pinned := S.basis_pinned }
  lfpBlocks := S.lfpList
  lfp_ok := S.lfp_ok

/-- **The context's model is covered.** -/
theorem model_cover : LfpCover S.model [] where
  cover := fun n cv caps hf _ hq => by
    obtain ⟨D, hD, mm, hmm, hmn⟩ :=
      (S.cover n).cover n cv caps (S.src_ind hf rfl) List.not_mem_nil hq
    have hmem : n ∈ D.names := hmn ▸ S.member_getD hD hmm
    exact ⟨D, S.lfpList_of hf hD hmem, mm, hmm, hmn⟩
  nodup := fun D hD => by
    obtain ⟨n, -, -, -, hDn, -⟩ := S.mem_lfpList hD; exact (S.cover n).nodup D hDn
  len := fun D hD => by
    obtain ⟨n, -, -, -, hDn, -⟩ := S.mem_lfpList hD; exact (S.cover n).len D hDn
  all := fun D hD mm hmm cv caps hf => by
    obtain ⟨n, cvn, capsn, hfn, hDn, hmem⟩ := S.mem_lfpList hD
    have hb := (S.blockNames hfn hDn hmem).1 mm hmm
    exact (S.cover n).all D hDn mm hmm cv caps (by rw [← hb.2]; exact hf)
  fresh := fun _ _ _ _ h => List.not_mem_nil h
  own := fun D hD => S.lfpOwn hD
  wid := fun D hD => by
    obtain ⟨n, -, -, -, hDn, -⟩ := S.mem_lfpList hD; exact (S.cover n).wid D hDn

end CtxSrc

/-- **THE CONTEXT'S MODEL**: a context read from its sources' covered models has a covered model
at the values `MC`, wherever they are the sources' on the names read alike. -/
theorem ctxModel {V : Type w} [SetTheory V] {C : Env} {E R : Name → Env}
    {MC : Name → List Nat → V}
    (hread : CtxRead C E R) (m : (n : Name) → EnvModel V (E n)) (hcov : ∀ n, LfpCover (m n) [])
    (hnat : ∀ n, NatFacts (E n))
    (hleaf : ∀ n, (C.find? n).isSome = true → ∀ d, ((R n).find? d).isSome = true →
      MC d = (m n).M d) :
    CtxModel V C MC := by
  let S : CtxSrc V C E R MC := ⟨hread, m, hcov, hnat, hleaf⟩
  exact ⟨S.model, S.model_cover, S.natFacts, fun _ _ => rfl⟩

end ConLeche.Model.Modular
