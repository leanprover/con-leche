module

public import ConLeche.Frontend.ExportC
public import ConLeche.Frontend.Prepare
public import ConLeche.Kernel.Install

@[expose] public section

/-!
# The built-in prelude (task #191)

**What it is.**  The checker's own little prelude: the four pinned
inductive basis blocks (`Eq`, `Nat`, `Empty`, `False`), the `Bool` block — every declaration the
pin-certified `Nat` operations' install needs that is neither in the
operation's own dependency closure nor a stream-certified operation
itself.  `ConLeche/PinGen/Prelude.lean` computes the set
mechanically; the committed file is
`pins/<toolchain>.prelude.ndjson`, regenerated with
`lake exe natop-pins-export` and gated by `tests/pindump.sh`.

**Why.**  A user report (2026-09-06): the Nat-op pins were sensitive
to the stream's installation order — an export that emits
`Nat.shiftLeft` before the `Bool`/`Eq` blocks its certificate
statements are spelled over declined at the install.  The user's
directive: *"add Bool and what else is needed … and actually add them
to the env initially and unconditionally (our own little prelude).
when they come later in the stream, just compare and decline if
different."*

**How.**  The prelude is a lean4export-format stream, embedded here
with `include_str` and parsed by the ordinary direct parser
(`parseExportD`) into `Declaration` records.  `preparePrelude`
(`ConLeche/Frontend/Prepare.lean`) puts the prelude's declarations at
the front of every stream it prepares — **the stream's OWN record where
the stream has one**, and one of these only where it has none — so "in
the env initially and unconditionally" is "first in every fold", and a
stream that declares the toolchain's `Bool` is checked on its own
`Bool` record.  The records install by exactly the routes a stream's
records install by, the pinned blocks among them recognised by the fold
(`basisNameHit`, `ConLeche/Kernel/Basis.lean`).  The main theorem
quantifies over the prepared records; the frontend sits below it.

`builtinPreludeE` is a 0-ary definition, so the embedded text is parsed
once, at process initialisation (a few hundred lines).  A parse
failure — a corrupted committed file — is `.error`, which `Main.lean`
reports as exit 3 before reading any input; `tests/ConLecheTests` pins
that it parses, what it holds, and that the fold accepts it.
-/

namespace ConLeche.Frontend

/-- The committed prelude for the pinned toolchain
(`lean-toolchain`), embedded at build time.  A toolchain bump
regenerates it and re-points this path (`tests/pindump.sh` checks
both) — even when it adds no pin dump: the prelude is the repository
toolchain's, the dumps are not (task #328). -/
def builtinPreludeText : String :=
  include_str "../../pins/leanprover-lean4-v4.37.0.prelude.ndjson"

/-- The parsed, indexed prelude: `Except` because a committed file can
in principle be corrupted, and a prelude that does not parse must be a
loud error rather than a silently empty prelude.  Each of its declarations is of a constant the
checker knows (`builtinNames`); the proofs know the prelude by that and by nothing else. -/
def builtinPreludeE : Except (CheckError × Nat) PreludeIx := do
  let r ← parseExportD builtinPreludeText
  unless r.decls.all fun d => d.names.any builtinNames.contains do
    throw (.internal "the prelude declares a constant that is not built in", 0)
  pure ⟨r.decls⟩

/-- Every declaration of the prelude is of a built-in constant. -/
theorem builtinPreludeE_names {pre : PreludeIx} (h : builtinPreludeE = .ok pre) :
    ∀ d ∈ pre.decls.toList, ∃ n ∈ d.names, n ∈ builtinNames := by
  unfold builtinPreludeE at h
  cases hp : parseExportD builtinPreludeText with
  | error e => rw [hp] at h; exact nomatch h
  | ok r =>
    rw [hp] at h
    simp only [bind, Except.bind] at h
    split at h
    · rename_i ha
      cases h
      intro d hd
      obtain ⟨n, hn, hb⟩ := List.any_eq_true.mp
        (Array.all_eq_true_iff_forall_mem.mp ha d (Array.mem_toList_iff.mp hd))
      exact ⟨n, hn, List.contains_iff_mem.mp hb⟩
    · exact nomatch h

end ConLeche.Frontend
