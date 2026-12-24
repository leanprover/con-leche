#!/usr/bin/env bash
# scripts/olean-matrix.sh — THE .olean READER ON ONE TOOLCHAIN'S Init
# (task #654).
#
# WHY THIS EXISTS.  The `.olean` reader reads the files a toolchain
# wrote: format versions 2, 4 and 5 (`ConLeche/Frontend/Olean/Region.lean`)
# and the object layouts of `ModuleData` and the kernel's records.
# A toolchain that changes the format or a layout makes the reader
# decline, or misread, every file it wrote, and `ci.yml` reads only the
# repository toolchain's.  This script reads another toolchain's `Init`
# with one con-leche binary:
#
#     scripts/olean-matrix.sh v4.36.0
#     scripts/olean-matrix.sh leanprover/lean4-nightly:nightly-2026-12-03
#
# It installs the toolchain if elan does not have it, takes its library
# directory (`lean --print-libdir`), runs
#
#     con-leche --olean --search-path=<libdir> Init
#     con-leche --olean --modular --search-path=<libdir> Init
#
# in verified mode, and prints ONE summary line on stdout:
#
#     toolchain | default verdict | modular verdict | first message
#
# Everything else goes to stderr.  Each run has a PINNED verdict, accept
# unless pinned otherwise below (`pinned`); the exit code is 0 when both
# runs give their pinned verdicts, otherwise the exit of the first run
# that does not (the checker's: 0 accept, 1 reject, 2 decline, 3 error;
# 124 a timeout), 4 for an accept where another verdict is pinned, and
# 3 when the toolchain cannot be had.  The checker's logs are left
# under <work>.
#
# THE PINS.  `--modular` on a stable release below v4.34.0 rejects
# (exit 1): those releases export a `partial` definition's stub as a
# SAFE axiom (lean4#14609, "mark exported stubs of `partial` definitions
# as unsafe", a soundness fix released in v4.34.0), and the private part
# holds the partial definition, so the exported view is no refinement of
# it ("Lean.Name.beq._unsafe_rec is not a refinement of its private
# constant").  The default run never compares the two parts and accepts.
#
# RESOURCES (CLAUDE.md): every checker run gets a `timeout` and an
# explicit `--jobs`; there is NO `ulimit -v` (each worker thread
# reserves address space, so a cap aborts the run at thread creation,
# exit 134, before it bounds anything).
#
# Usage:
#   scripts/olean-matrix.sh [OPTIONS] <toolchain>
#
#     <toolchain>          `v4.36.0`, `leanprover/lean4:v4.36.0`, or
#                          `leanprover/lean4-nightly:nightly-2026-12-03`
#     --binary PATH        the con-leche binary
#                          (default .lake/build/bin/con-leche)
#     --work DIR           scratch root (default _tmp/olean-matrix)
#     --jobs N             checker worker threads (default 4)
#     --timeout SECS       timeout of each run (default 900)
set -uo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"

BINARY="$ROOT/.lake/build/bin/con-leche"
WORK="$ROOT/_tmp/olean-matrix"
JOBS=4
CHECK_TIMEOUT=900
INSTALL_TIMEOUT=1800

TC_IN=""
while (($#)); do
  case "$1" in
    --binary) BINARY="$2"; shift 2 ;;
    --work) WORK="$2"; shift 2 ;;
    --jobs) JOBS="$2"; shift 2 ;;
    --timeout) CHECK_TIMEOUT="$2"; shift 2 ;;
    -h|--help) awk 'NR > 1 && /^#/ { print; next } NR > 1 { exit }' \
                 "${BASH_SOURCE[0]}"; exit 0 ;;
    -*) echo "olean-matrix: unknown option $1" >&2; exit 3 ;;
    *) TC_IN="$1"; shift ;;
  esac
done

[ -n "$TC_IN" ] || { echo "usage: olean-matrix.sh [OPTIONS] <toolchain>" >&2; exit 3; }

# `v4.36.0` is shorthand for `leanprover/lean4:v4.36.0`; a `nightly-...`
# name for `leanprover/lean4-nightly:...`; anything with a `/` or `:` is
# taken as written (as scripts/natop-matrix.sh does).
case "$TC_IN" in
  */*|*:*) TC="$TC_IN" ;;
  nightly-*) TC="leanprover/lean4-nightly:$TC_IN" ;;
  *) TC="leanprover/lean4:$TC_IN" ;;
esac

DEFAULT="n/a"
MODULAR="n/a"
MESSAGE="-"
summary() {
  printf '%s | %s | %s | %s\n' "$TC" "$DEFAULT" "$MODULAR" "$MESSAGE"
}
die() {  # die <message>
  echo "olean-matrix: $*" >&2
  MESSAGE="$*"
  summary
  exit 3
}

command -v elan >/dev/null || die "elan is not on PATH"
if ! elan toolchain list | awk '{print $1}' | grep -qxF "$TC"; then
  echo "olean-matrix: installing $TC" >&2
  timeout "$INSTALL_TIMEOUT" elan toolchain install "$TC" >&2 \
    || die "elan could not install $TC"
fi
LIBDIR="$(elan run "$TC" lean --print-libdir 2>/dev/null | tr -d '\r')"
[ -n "$LIBDIR" ] && [ -f "$LIBDIR/Init.olean" ] || die "no Init.olean in $TC's library directory"
echo "olean-matrix: $TC — $LIBDIR" >&2

# The version part, and whether the toolchain is a stable release below v4.34.0.
TC_VERSION="${TC##*:}"
old_stable=0
if [[ "$TC_VERSION" =~ ^v[0-9]+\.[0-9]+\.[0-9]+$ ]] \
   && [ "$(printf '%s\n%s\n' "$TC_VERSION" v4.34.0 | sort -V | head -1)" != v4.34.0 ]; then
  old_stable=1
fi
pinned() {  # pinned <run>: the pinned exit code and a pattern its output must hold
  if [ "$1" = MODULAR ] && [ "$old_stable" = 1 ]; then
    echo "1 is not a refinement of its private constant"   # lean4#14609
  else
    echo "0 "
  fi
}

verdict() {  # the name of a con-leche exit code
  case "$1" in
    0) echo accept ;; 1) echo reject ;; 2) echo decline ;; 3) echo error ;;
    124) echo timeout ;; *) echo "exit-$1" ;;
  esac
}

mkdir -p "$WORK"
LOGBASE="$WORK/$(printf '%s' "$TC" | tr '/:' '--')"
first=0
run() {  # run <name> <con-leche options...>: the verdict, into the variable <name>
  local name=$1; shift
  local log="$LOGBASE-$name.log"
  timeout "$CHECK_TIMEOUT" "$BINARY" --jobs="$JOBS" --olean "$@" --search-path="$LIBDIR" Init \
    > "$log" 2>&1
  local rc=$?
  echo "olean-matrix: $name: exit $rc" >&2
  tail -3 "$log" >&2
  local pin want pat
  pin="$(pinned "$name")"; want="${pin%% *}"; pat="${pin#* }"
  local v; v="$(verdict "$rc")"
  if [ "$want" != 0 ]; then v="$v (pinned $(verdict "$want"), lean4#14609)"; fi
  printf -v "$name" '%s' "$v"
  if [ "$rc" = "$want" ] && { [ -z "$pat" ] || grep -qF -- "$pat" "$log"; }; then return; fi
  if [ "$first" = 0 ]; then
    if [ "$rc" = 0 ]; then first=4; else first=$rc; fi
    MESSAGE="$(grep -v '^con-leche: stats:' "$log" | tail -1 | sed "s|$LIBDIR|<libdir>|g; s/|/\\\\|/g")"
  fi
}
run DEFAULT
run MODULAR --modular
summary
exit "$first"
