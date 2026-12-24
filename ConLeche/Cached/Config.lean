module

public import ConLeche.Kernel.Env

@[expose] public section

/-!
# The checker's configuration

One record for the settings a run checks with: the mode (`CheckMode`), the largest `Nat`
numeral in bytes the core takes in or computes (`--max-nat-size`).  `checkDecls` and the functions below it
take it in place of separate parameters.
-/

namespace ConLeche.Cached

open ConLeche

/-- The official kernel's default maximum `Nat` size, 128 MiB. -/
def maxNatSizeDefault : Nat := 134217728

/-- **The checker's configuration**; the defaults are the shipped checker's without flags. -/
structure Config where
  /-- The checking mode. -/
  mode : CheckMode := .verified
  /-- The largest `Nat` numeral, in bytes, the core takes in or computes. -/
  maxNatSize : Nat := maxNatSizeDefault

end ConLeche.Cached
