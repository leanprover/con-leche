module

public import ConLeche.Model.Inductives.GenRecAssembly

public section

/-!
# The generated calls' kit (lane GENREC-B2; model-free remainder)

The calls' readings (`openPis_stripPis_locOpen`'s reading half, `genFap_read`) went with the
`Term` semantics: on values a call is `genIhdS` (`GenRecAssembly.lean`).  The opening's syntax
(`openPis_stripPis_locOpen`) needs the target route's `LocList`/`locOpen`, unported; dropped.

* `genRecIdx_spec` — the recursor a generated rule calls at class `t`
  (`genRecIdx`) is a recursor at class `t`, below the family's length.
-/

namespace ConLeche.Model

open ConLeche (Env Expr Name Level ConstantInfo ConstantVal BlockShape BlockShape TargetMajor
  ClassGen ClassCtor ClassRead openPisAtFvars)

/-- **The generated rules' callee at class `t`** (`genRecIdx`, the
kernel's `classRecOf` as a position): a recursor at class `t`, below the
generated family's length. -/
theorem genRecIdx_spec {rd : ClassRead} {cvGs : List ConstantVal} {t : Nat} {n : Name}
    (h : ConLeche.classRecOf rd.recCls cvGs t = some n) (hle : cvGs.length ≤ rd.recCls.length) :
    rd.recCls[genRecIdx rd t]? = some t ∧ genRecIdx rd t < cvGs.length := by
  unfold ConLeche.classRecOf at h
  obtain ⟨r, hr, -⟩ := Option.map_eq_some_iff.mp h
  have hrl := List.mem_range.mp (List.mem_of_find?_eq_some hr)
  have hrt := List.find?_some hr
  have hfind : (List.range rd.recCls.length).find? (fun r => rd.recCls.getD r 0 == t) = some r := by
    rw [show rd.recCls.length = cvGs.length + (rd.recCls.length - cvGs.length) by omega,
      List.range_add, List.find?_append, hr]
    rfl
  have hg : genRecIdx rd t = r := by unfold genRecIdx; rw [hfind]; rfl
  rw [hg]
  simp only [beq_iff_eq] at hrt
  refine ⟨?_, hrl⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at hrt
  rw [List.getElem?_eq_getElem (by omega)]
  simpa using hrt

end ConLeche.Model
