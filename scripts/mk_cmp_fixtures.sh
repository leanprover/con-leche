#!/usr/bin/env bash
# scripts/mk_cmp_fixtures.sh [NAME...] — the `--compare` fixtures of the e2e gate (task #612) and
# the `--allow-axioms` ones (task #683); with names, only those.
#
# Compiles every tests/e2e/src/{cmp,allow}_*.lean with the repository toolchain's `lean` and exports
# the names its `--#export` line lists with the toolchain's `leanexport` into tests/e2e/.
# A challenge and its solutions list the same names (a missing-constant solution lists its own),
# as leanprover/comparator exports both modules at the same targets.
set -euo pipefail
cd "$(dirname "$0")/.."
PREFIX=$(lean --print-prefix)
L4E=$PREFIX/bin/leanexport
[ -x "$L4E" ] || { echo "no leanexport in $PREFIX/bin"; exit 3; }
OUT=_tmp/cmp-fixtures
mkdir -p "$OUT"
[ $# -gt 0 ] || set -- $(cd tests/e2e/src && ls cmp_*.lean allow_*.lean | sed 's/\.lean$//')
for m in "$@"; do
  src=tests/e2e/src/$m.lean
  roots=$(sed -n 's/^--#export //p' "$src")
  timeout 300 lean -o "$OUT/$m.olean" "$src"
  LEAN_PATH="$OUT:$PREFIX/lib/lean" timeout 300 "$L4E" "$m" -- $roots > "tests/e2e/$m.ndjson"
  echo "$m: $(wc -l < "tests/e2e/$m.ndjson") lines"
done
