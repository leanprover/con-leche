#!/usr/bin/env bash
# tests/binary-link.sh — THE BINARY LINK GATE (task #498 L3).
#
# The shipped binary links every module `main` imports, proof modules included
# (`Driver/*` may import `Verify/*`).  A proof module that reaches the core's
# simulation modules (`Verify/Cached/DiscC*`, `Grind`, `GrindAttr`) brings
# `Lean.Meta` along, whose module initialisers then run at every start: once
# measured at 19 -> 135 MB of binary and +110..160 M instructions per run.  The
# checker itself needs no part of the `Lean` package, so the gate fails if the
# built binary carries any `initialize_Lean…` symbol.
#
# AND THE CORE IS SPECIALISED.  The bodies of the cached core take the record of
# its entry points (`CoreFnsC`).  The compiler makes an instance of each body with
# direct calls in the record's place, and the linker drops the body itself, which
# nothing calls.  Where the compiler does not specialise (it does so only because
# `CoreFnsC` is a `class`, see `Cached/CoreOrderC.lean`), a run builds the record
# and calls through its closures: right, but slower.  So the gate fails if a
# body, or the record `cachedFns`, is linked under its own name.
#
# Needs the built tree (`lake build`); seconds.
set -euo pipefail
cd "$(dirname "$0")/.."
BIN=.lake/build/bin/con-leche
if [ ! -x "$BIN" ]; then
  echo "binary-link: $BIN missing (run lake build)" >&2
  exit 1
fi
n=$(nm "$BIN" | awk '$3 ~ /^initialize_Lean/' | wc -l)
if [ "$n" -ne 0 ]; then
  echo "binary-link: FAIL: the binary links $n Lean package module initialisers, e.g.:" >&2
  nm "$BIN" | awk '$3 ~ /^initialize_Lean/ {print "  " $3}' | head -5 >&2
  echo "binary-link: a module the driver imports pulls in Lean.Meta (look for an import of Verify/Cached/DiscC*, Grind or GrindAttr)" >&2
  exit 1
fi
PRE=lp_con_x2dleche_ConLeche_Cached_
CORE=ConLeche/Cached/CoreC.lean
bodies=$(sed -n 's/^@\[specialize\] def \([A-Za-z0-9_]*\).*/\1/p' "$CORE")
symbols=$(nm "$BIN" | awk '{print $3}')
if ! grep -qx "${PRE}whnfI" <<< "$symbols"; then
  echo "binary-link: FAIL: no symbol ${PRE}whnfI: the core's names have changed, update this gate" >&2
  exit 1
fi
plain=$(grep -xE "$PRE($(echo $bodies cachedFns | tr ' ' '|'))(___redArg)?(___boxed)?" <<< "$symbols" || true)
if [ -n "$plain" ]; then
  echo "binary-link: FAIL: the compiler has not specialised the cached core to its entry points; linked:" >&2
  head -5 <<< "$plain" | sed 's/^/  /' >&2
  exit 1
fi
echo "binary-link: the cached core's $(wc -w <<< "$bodies") bodies are specialised"
echo "binary-link: no Lean package module linked ($(du -h "$BIN" | cut -f1) binary)"
