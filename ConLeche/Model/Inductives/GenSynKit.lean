module

public import ConLeche.Kernel.Inductives.RecCheck
import ConLeche.Verify.InferLemmas
import ConLeche.Verify.Subst
import ConLeche.Verify.InstLevels

public section

/-!
# Syntactic kit for the generated stage's class readings (lane GENREC-CLS)

Restored from the deleted target check (`TargetOutConcl.lean`,
`TargetOutConv.lean`): `PiConcl` ("past `n` binders, the constant `I` at
`us` applied to `m` arguments", kept by instantiation and by opening),
model-free (`Term.mkAppN_inj_head` went with `Term`; `stripPis_isSome_of_piCount` needs `ContN2.piCount`, dropped).
-/

namespace ConLeche.Model


open ConLeche (Env Expr Name Level ConstantInfo ConstantVal BlockShape RecShape
  CheckMode)

/-! ## The conclusion's shape, syntactically -/

/-- Past `n` syntactic binders, the constant `I` at the levels `us`
applied to `m` arguments. -/
@[expose] def PiConcl (I : Name) (us : List Level) (m : Nat) : Nat → Expr → Prop
  | 0, e => ∃ args, e = Expr.mkAppN (.const I us) args ∧ args.length = m
  | n + 1, .forallE _ b => PiConcl I us m n b
  | _ + 1, _ => False

theorem piConcl_of_stripPis {I : Name} {us : List Level} {m : Nat} :
    ∀ (n : Nat) {e : Expr} {bs : List Expr} {args : List Expr},
      e.stripPis n = some (bs, Expr.mkAppN (.const I us) args) → args.length = m →
      PiConcl I us m n e
  | 0, e, bs, args, h, hl => by
    simp only [ConLeche.Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨args, h.2, hl⟩
  | n + 1, .forallE t b, bs, args, h, hl => by
    simp only [ConLeche.Expr.stripPis, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs', b'⟩, hs, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨-, rfl⟩ := he
    exact piConcl_of_stripPis n hs hl
  | _ + 1, .bvar _, _, _, h, _ | _ + 1, .fvar _ _, _, _, h, _ | _ + 1, .sort _, _, _, h, _
  | _ + 1, .const _ _, _, _, h, _ | _ + 1, .app _ _, _, _, h, _
  | _ + 1, .lam _ _, _, _, h, _ | _ + 1, .letE _ _ _, _, _, h, _ | _ + 1, .lit _, _, _, h, _
  | _ + 1, .proj _ _ _, _, _, h, _ => by simp [ConLeche.Expr.stripPis] at h

theorem piConcl_instantiate1 {I : Name} {us : List Level} {m : Nat} (v : Expr) :
    ∀ (n : Nat) (e : Expr) (k : Nat), PiConcl I us m n e → PiConcl I us m n (e.instantiate1 v k)
  | 0, e, k, ⟨args, he, hl⟩ => by
    subst he
    refine ⟨args.map (·.instantiate1 v k), ?_, by rw [List.length_map, hl]⟩
    rw [Expr.mkAppN_instantiate1]; rfl
  | n + 1, .forallE t b, k, h => piConcl_instantiate1 v n b (k + 1) h
  | _ + 1, .bvar _, _, h | _ + 1, .fvar _ _, _, h | _ + 1, .sort _, _, h
  | _ + 1, .const _ _, _, h | _ + 1, .app _ _, _, h | _ + 1, .lam _ _, _, h
  | _ + 1, .letE _ _ _, _, h | _ + 1, .lit _, _, h | _ + 1, .proj _ _ _, _, h => h.elim

theorem piConcl_instantiateLevelParams {I : Name} {us : List Level} {m : Nat}
    (ks : List Name) (vs : List Level) :
    ∀ (n : Nat) (e : Expr), PiConcl I us m n e →
      PiConcl I (us.map (Level.subst ks vs)) m n (e.instantiateLevelParams ks vs)
  | 0, e, ⟨args, he, hl⟩ => by
    subst he
    refine ⟨args.map (·.instantiateLevelParams ks vs), ?_, by rw [List.length_map, hl]⟩
    rw [instantiateLevelParams_mkAppN]; rfl
  | n + 1, .forallE t b, h => piConcl_instantiateLevelParams ks vs n b h
  | _ + 1, .bvar _, h | _ + 1, .fvar _ _, h | _ + 1, .sort _, h
  | _ + 1, .const _ _, h | _ + 1, .app _ _, h | _ + 1, .lam _ _, h
  | _ + 1, .letE _ _ _, h | _ + 1, .lit _, h | _ + 1, .proj _ _ _, h => h.elim

theorem piConcl_instPisWith {I : Name} {us : List Level} {m n : Nat} :
    ∀ (ds : List Expr) {e e' : Expr}, PiConcl I us m (ds.length + n) e →
      ConLeche.instPisWith ds e = some e' → PiConcl I us m n e'
  | [], e, e', h, hi => by
    simp only [ConLeche.instPisWith, Option.some.injEq] at hi
    subst hi; simpa using h
  | a :: ds, .forallE t b, e', h, hi => by
    have hi' : ConLeche.instPisWith ds (b.instantiate1 a) = some e' := hi
    have hb : PiConcl I us m (ds.length + n) b := by
      simp only [List.length_cons, show ds.length + 1 + n = (ds.length + n) + 1 by omega] at h
      exact h
    exact piConcl_instPisWith ds (piConcl_instantiate1 a _ b 0 hb) hi'
  | _ :: _, .bvar _, _, _, hi | _ :: _, .fvar _ _, _, _, hi | _ :: _, .sort _, _, _, hi
  | _ :: _, .const _ _, _, _, hi | _ :: _, .app _ _, _, _, hi | _ :: _, .lam _ _, _, _, hi
  | _ :: _, .letE _ _ _, _, _, hi | _ :: _, .lit _, _, _, hi
  | _ :: _, .proj _ _ _, _, _, hi => by simp [ConLeche.instPisWith] at hi

theorem piConcl_open {I : Name} {us : List Level} {m : Nat} :
    ∀ (n : Nat) {e : Expr} {d : Nat} {fvs : List Expr} {cb : Expr}, PiConcl I us m n e →
      ConLeche.openPisAtFvars n e d = some (fvs, cb) → PiConcl I us m 0 cb
  | 0, e, d, fvs, cb, h, ho => by
    simp only [ConLeche.openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at ho
    obtain ⟨-, rfl⟩ := ho
    exact h
  | n + 1, .forallE t b, d, fvs, cb, h, ho => by
    simp only [ConLeche.openPisAtFvars] at ho
    split at ho
    · next fvs' cb' hrec =>
      simp only [Option.some.injEq, Prod.mk.injEq] at ho
      obtain ⟨-, rfl⟩ := ho
      exact piConcl_open n (piConcl_instantiate1 _ n b 0 h) hrec
    · exact nomatch ho
  | _ + 1, .bvar _, _, _, _, _, ho | _ + 1, .fvar _ _, _, _, _, _, ho
  | _ + 1, .sort _, _, _, _, _, ho | _ + 1, .const _ _, _, _, _, _, ho
  | _ + 1, .app _ _, _, _, _, _, ho | _ + 1, .lam _ _, _, _, _, _, ho
  | _ + 1, .letE _ _ _, _, _, _, _, ho | _ + 1, .lit _, _, _, _, _, ho
  | _ + 1, .proj _ _ _, _, _, _, _, ho => by simp [ConLeche.openPisAtFvars] at ho

/-! ## Applications of one head -/

end ConLeche.Model
