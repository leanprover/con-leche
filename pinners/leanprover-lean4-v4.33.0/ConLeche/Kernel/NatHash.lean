module

/-!
# FORK of `ConLeche/Kernel/NatHash.lean` for this pinner

This pinner's toolchain predates v4.37.0, which brings three things the
shared `ConLeche/Kernel/Expr.lean` uses: the runtime's `lean_nat_hash`
(lean4#16146), the shared file's `@[extern]` target, and Init's
`mixHash32` (lean4#16107) and `withIsExclusive` (lean4#15323).  This copy
gives all three in plain Lean, under the names the shared files use:

* `ConLeche.natHash`, the hash itself: the number below `2^64`, its
  64-bit words folded with `mixHash` above, the runtime's value;
* `mixHash32`, the arithmetic of `lean_uint32_mix_hash`;
* `withIsExclusive`, its logical definition `k false` (never exclusive:
  the generator walks no memo whose skip it would decide).

The hashes have the runtime's values, so the dumps do not depend on the
toolchain.  The same copy serves the v4.33.0, v4.34.0-rc2 and
nightly-2026-09-10 pinners; see this pinner's `lakefile.lean` for how the
fork is wired in.
-/

@[expose] public section

/-- lean4#16107's `lean_uint32_mix_hash`: the block step of
MurmurHash3_x86_32 with `k = ROTL32(k, 15)` replaced by `k ^= k >> 15`. -/
@[inline] def mixHash32 (h k : UInt32) : UInt32 :=
  let k := k * 0xcc9e2d51
  let k := k ^^^ (k >>> 15)
  let k := k * 0x1b873593
  let h := h ^^^ k
  let h := (h <<< 13) ||| (h >>> 19)
  h * 5 + 0xe6546b64

set_option linter.unusedVariables false in
/-- lean4#15323's `withIsExclusive`, at its logical definition. -/
@[inline] def withIsExclusive {α : Type u} {β : Type v} (a : @& α) (k : Bool → β)
    (h : k true = k false) : β :=
  k false

namespace ConLeche

/-- The words of `m` above the first, folded into `h` with `mixHash`,
least significant first (`fuel` bounds the word count). -/
def natHashWords : Nat → Nat → UInt64 → UInt64
  | 0, _, h => h
  | fuel + 1, m, h => if m = 0 then h else natHashWords fuel (m >>> 64) (mixHash h (UInt64.ofNat m))

/-- The runtime's `lean_nat_hash`: `n` below `2^64`, all its 64-bit words
mixed with `mixHash` above. -/
def natHash (n : Nat) : UInt64 :=
  natHashWords (n.log2 / 64 + 1) (n >>> 64) (UInt64.ofNat n)

end ConLeche
