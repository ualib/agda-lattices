#!/usr/bin/env bash
# File: scripts/test-check-probes.sh
#
# The cases of scripts/check-probes.sh.  Each builds a tree with probe
# modules, runs the check there with a stub in place of Agda (through AGDA),
# and names the exit status the check must give and what its output must
# hold or must not.  The stub prints what the pinned Agda 2.9.0 prints: a
# "Checking" line for a module it checks, then the profile, each row ending
# in its time, and an error after the profile.  No case runs Agda, so the
# cases need no Nix: bash 4 and GNU coreutils 8.31 or later (timeout, and
# env --default-signal) are enough.  Some of them wait for a timeout (about
# 17 s in all).
#
#   bash scripts/test-check-probes.sh
set -u
CHECK=${CHECK:-$PWD/scripts/check-probes.sh}
SAFETY=${SAFETY:-$PWD/scripts/check-safety.sh}
PRAGMA='{-# OPTIONS --without-K --exact-split --safe #-}'
F='```'
if [ ! -f "$CHECK" ] || [ ! -f "$SAFETY" ]; then
  echo "test-check-probes: no script at $CHECK or at $SAFETY; run from the repository's root" >&2
  exit 2
fi
work=$(mktemp -d) || exit 2
trap 'rm -rf "$work"' EXIT
failures=0
stub="$work/agda-stub"
mkdir "$work/tmp"

# The stub: its last argument is the module's file.  STUB names what it
# does; it appends its arguments to STUB_ARGS, the module to STUB_CALLS and
# each process it leaves running to STUB_PIDS.
cat > "$stub" <<'STUB'
#!/usr/bin/env bash
for a in "$@"; do f=$a; done
rel=${f#probes/}
case "$rel" in *.lagda.md) base=${rel%.lagda.md} ;; *) base=${rel%.agda} ;; esac
m=${base//\//.}
echo "$*" >> "$STUB_ARGS"
echo "$m" >> "$STUB_CALLS"
interface="_build/2.9.0/agda/probes/$base.agdai"
beside="probes/$base.agdai"
checking() { echo "Checking $m ($PWD/$f)."; }
profile() { echo "Total         1,523ms "; echo "Miscellaneous 1,500ms "; }
case "${STUB:-ok}" in
  ok) checking; profile; echo "$m.S.meet₈       23ms " ;;
  silent) : ;;
  no-profile) checking ;;
  faithful)
    if [ ! -f "$interface" ] && [ ! -f "$beside" ]; then
      checking; profile; mkdir -p "$(dirname "$interface")"; : > "$interface"
    fi ;;
  slow-row) checking; profile; echo "$m.S.meet₂       11ms "; echo "$m.S.meet₁₂   25,000ms "; echo "$m.S.meet₃       12ms " ;;
  fail-one)
    checking; profile; echo "note from $m"
    [ "$m" != "$STUB_FAIL" ] || { echo "$PWD/$f:1.1-2: error: [Boom]"; exit 42; } ;;
  killed) checking; kill -KILL $$ ;;
  nap) sleep 1.5; checking; profile ;;
  library-sleep)
    for i in 1 2 3; do echo " Checking Lattices.M$i ($PWD/src/Lattices/M$i.lagda.md)."; done
    echo $$ >> "$STUB_PIDS"; exec sleep 30 ;;
  error)
    checking; profile
    for i in $(seq 1 25); do echo "$m.S.row$i      1${i}ms "; done
    echo "$PWD/$f:12.3-9: error: [UnequalTerms]"
    echo "x != y of type Fin 5"
    exit 42 ;;
  long-error)
    checking; profile
    echo "$PWD/$f:12.3-9: error: [UnsolvedConstraints]"
    for i in $(seq 1 60); do echo "  term line $i"; done
    echo "when checking the last line"
    exit 42 ;;
  warnings-then-error)
    checking; profile
    for i in $(seq 1 12); do echo "warning: -W[no]UnusedThing $i"; echo "  at line $i"; done
    echo "$PWD/$f:12.3-9: error: [UnequalTerms]"
    for i in $(seq 1 40); do echo "  term line $i"; done
    exit 42 ;;
  heap)
    checking
    for i in $(seq 1 12); do echo "warning: -W[no]UnusedThing $i"; echo "  at line $i"; done
    echo "agda: Heap exhausted;"
    echo "agda: Current maximum heap size is 4294967296 bytes (4096 MB)."
    exit 251 ;;
  library-one)
    checking
    echo " Checking Lattices.M1 ($PWD/src/Lattices/M1.lagda.md)."
    echo "$PWD/$f:3.1-2: error: [Boom]" >&2
    exit 42 ;;
  library)
    checking
    for i in 1 2 3; do echo " Checking Lattices.M$i ($PWD/src/Lattices/M$i.lagda.md)."; done
    echo "agda: Heap exhausted;"
    exit 251 ;;
  sleep) echo $$ >> "$STUB_PIDS"; exec sleep 30 ;;
  forker)
    sleep 30 &
    printf '%s\n' $$ $! >> "$STUB_PIDS"
    wait ;;
  term-proof)
    trap '' TERM
    sleep 30 &
    printf '%s\n' $$ $! >> "$STUB_PIDS"
    wait ;;
esac
STUB
chmod +x "$stub"

# tree NAME FILE...: a tree whose probes/ holds the files, each a module.
tree() {
  dir="$work/$1"; shift
  mkdir -p "$dir/probes"
  local f
  for f in "$@"; do
    mkdir -p "$(dirname "$dir/probes/$f")"
    case "$f" in
      *.lagda.md) printf '%s\n' "# M" "" "${F}agda" "$PRAGMA" "module M where" "$F" > "$dir/probes/$f" ;;
      *) printf '%s\n' "$PRAGMA" "module M where" > "$dir/probes/$f" ;;
    esac
  done
  : > "$work/args"; : > "$work/calls"; : > "$work/pids"
}
# check WANT [VAR=VALUE]...: run the check in the tree; fail the case unless
# it exits WANT.
# With STDOUT_ONLY set, what the check writes to standard error is dropped.
check() {
  local want=$1 got; shift
  started=$SECONDS
  if [ -n "${STDOUT_ONLY:-}" ]; then
    ( cd "$dir" && env TMPDIR="$work/tmp" STUB_ARGS="$work/args" STUB_CALLS="$work/calls" STUB_PIDS="$work/pids" \
        AGDA="$stub" "$@" bash "$CHECK" ) > "$work/out" 2>/dev/null
  else
    ( cd "$dir" && env TMPDIR="$work/tmp" STUB_ARGS="$work/args" STUB_CALLS="$work/calls" STUB_PIDS="$work/pids" \
        AGDA="$stub" "$@" bash "$CHECK" ) > "$work/out" 2>&1
  fi
  got=$?
  [ "$got" -eq "$want" ] || bad="$bad exit $got, expected $want;"
}
# within N: the check took under N seconds.
within() { [ $((SECONDS - started)) -lt "$1" ] || bad="$bad took $((SECONDS - started)) s;"; }
has()   { grep -F -q -e "$1" "$work/out" || bad="$bad no \"$1\";"; }
lacks() { ! grep -F -q -e "$1" "$work/out" || bad="$bad has \"$1\";"; }
calls() { [ "$(tr '\n' ' ' < "$work/calls")" = "$1" ] || bad="$bad called: $(tr '\n' ' ' < "$work/calls");"; }
# gone: no process the stub recorded is still running (two seconds' grace).
gone() {
  local p
  [ -s "$work/pids" ] || bad="$bad the stub recorded no process;"
  while read -r p; do
    for _ in 1 2 3 4 5 6 7 8 9 10; do
      kill -0 "$p" 2>/dev/null || continue 2
      case "$(ps -o stat= -p "$p" 2>/dev/null)" in Z*) continue 2 ;; esac
      sleep 0.2
    done
    bad="$bad process $p still runs;"; kill -KILL "$p" 2>/dev/null
  done < "$work/pids"
}
# verdict NAME: print the case's line.
verdict() {
  if [ -z "$bad" ]; then
    echo "ok    $1"
  else
    echo "FAIL  $1:$bad"; sed 's/^/      /' "$work/out"; failures=$((failures + 1))
  fi
  bad=
}
bad=

# Which modules are checked, and how Agda is run.
tree three Probes/Cases.agda Probes/Control.agda Probes/Tables.agda
check 0
has "probes: 3 modules checked"; has "== Probes.Tables"; has "   S.meet₈       23ms"
calls "Probes.Cases Probes.Control Probes.Tables "
[ "$(grep -c -F -e '+RTS -M4G -RTS -i probes --profile=definitions probes/Probes/' "$work/args")" -eq 3 ] \
  || bad="$bad not every run under the heap cap;"
verdict three-modules

tree depth Probes/Sub/Deep.agda Probes/Lit.lagda.md Top.agda Probes/Tables.agda
check 0
calls "Probes.Lit Probes.Sub.Deep Probes.Tables Top "
has "probes: 4 modules checked"
bash "$SAFETY" "$dir/probes" > "$work/safety.out" 2>&1
grep -q '^safety: 4 modules' "$work/safety.out" || bad="$bad the safety check counts otherwise: $(cat "$work/safety.out");"
verdict every-depth-both-extensions

tree aggregator Probes/Tables.agda Probes/EverythingLattices.agda
check 2
has "has the aggregator's name"
[ ! -s "$work/calls" ] || bad="$bad ran Agda;"
verdict aggregator-name-refused

tree names 'Probes/M[3].agda' 'Probes/N₅.agda' 'Probes/Tab.agda' 'Probes/Tables.agda'
check 0
has "probes: 4 modules checked"
[ "$(grep -c -F -e '   S.meet₈' "$work/out")" -eq 4 ] || bad="$bad not every module's rows;"
verdict odd-names

# An interface left in place, and a module that Agda loads.
tree faithful Probes/Tables.agda Probes/Lit.lagda.md
mkdir -p "$dir/_build/2.9.0/agda/probes/Probes" "$dir/_build/2.9.0/agda/src"
: > "$dir/_build/2.9.0/agda/probes/Probes/Tables.agdai"
: > "$dir/_build/2.9.0/agda/probes/Probes/Lit.agdai"
: > "$dir/_build/2.9.0/agda/src/Tables.agdai"
: > "$dir/probes/Probes/Tables.agdai"
check 0 STUB=faithful
has "probes: 2 modules checked"
[ -f "$dir/_build/2.9.0/agda/src/Tables.agdai" ] || bad="$bad removed an interface outside probes/;"
verdict interface-removed-first
check 0 STUB=faithful
verdict interface-removed-again

tree silent Probes/Tables.agda
check 1 STUB=silent
has "the module was loaded, not checked"; has "probes: 1 of 1 modules failed"
verdict loaded-not-checked
check 1 STUB=no-profile
has "no profile in Agda's output"
verdict checked-without-a-profile

# A failure shows its cause.
tree error Probes/Tables.agda
check 1 STUB=error
has "error: [UnequalTerms]"; has "x != y of type Fin 5"; has "failed (exit 42)"; has "   S.row25"
lacks "Miscellaneous"
verdict error-after-the-profile

check 1 STUB=long-error
has "error: [UnsolvedConstraints]"; has "term line 14"; lacks "term line 15"; has "(37 lines left out)"
has "term line 52"; has "when checking the last line"
verdict long-error-start-and-end

check 1 STUB=heap
has "Heap exhausted"; has "failed (exit 251)"
verdict heap-after-warnings

check 1 STUB=warnings-then-error
has "error: [UnequalTerms]"; has "warning: -W[no]UnusedThing 1"; has "term line 40"; lacks "term line 5"
verdict error-after-warnings

check 1 STUB=library
has "the run also checked 3 other modules"; has "make check"
verdict library-rechecked
STDOUT_ONLY=1 check 1 STUB=library-one
has "the run also checked 1 other module,"; has "error: [Boom]"
verdict one-other-module-and-an-error-on-stderr

tree mixed Probes/Cases.agda Probes/Control.agda Probes/Tables.agda
check 1 STUB=fail-one STUB_FAIL=Probes.Control
calls "Probes.Cases Probes.Control Probes.Tables "
has "probes: 1 of 3 modules failed"; has "note from Probes.Control"; lacks "note from Probes.Cases"
lacks "the run also checked"
verdict one-of-three-fails

tree error Probes/Tables.agda
check 1 STUB=killed
has "failed (exit 137)"; lacks "timed out"
verdict killed-is-not-a-timeout

# The ceiling on one definition.
check 1 STUB=slow-row
has "a definition took 20 s or more (PROBE_ROW_LIMIT): Probes.Tables.S.meet₁₂   25,000ms"
verdict row-limit
check 0 STUB=slow-row PROBE_ROW_LIMIT=26
verdict row-limit-raised
check 1 STUB=slow-row PROBE_ROW_LIMIT=25
verdict row-limit-exact

# The timeout stops Agda, a wrapper's child, and what ignores SIGTERM.
check 1 STUB=sleep PROBE_TIMEOUT=1
has "timed out after 1 s"; gone; within 8
verdict timeout
: > "$work/pids"
check 1 STUB=forker PROBE_TIMEOUT=1
has "timed out after 1 s"; gone; within 8
verdict timeout-wrapper-child
: > "$work/pids"
check 1 STUB=term-proof PROBE_TIMEOUT=1
has "timed out after 1 s"; gone; within 20
verdict timeout-ignored-sigterm

check 1 STUB=library-sleep PROBE_TIMEOUT=1
has "timed out after 1 s"; has "the run also checked 3 other modules"; gone
verdict timeout-after-library
check 0 STUB=nap PROBE_TIMEOUT=3
verdict timeout-is-the-setting

# An interrupt stops the run and Agda with it.  A signal that is ignored
# when a shell starts cannot be trapped, and a background command starts
# with SIGINT ignored, so env restores it first.
for sig in INT TERM HUP QUIT; do
  tree "signal-$sig" Probes/Cases.agda Probes/Tables.agda
  ( cd "$dir" && exec env --default-signal=INT,QUIT TMPDIR="$work/tmp" STUB=sleep STUB_ARGS="$work/args" STUB_CALLS="$work/calls" \
      STUB_PIDS="$work/pids" AGDA="$stub" bash "$CHECK" ) > "$work/out" 2>&1 &
  runner=$!
  for _ in $(seq 1 50); do [ -s "$work/pids" ] && break; sleep 0.1; done
  started=$SECONDS
  kill -"$sig" "$runner"
  wait "$runner"; got=$?
  [ "$got" -eq 130 ] || bad="$bad exit $got, expected 130;"
  within 8
  has "probes: interrupted"; lacks "== Probes.Tables"; gone
  verdict "interrupt-$sig"
done

# What it cannot run on.
tree settings Probes/Tables.agda
for value in 0 00 abc -1 1m 1.5; do
  check 2 PROBE_TIMEOUT="$value"
  has "PROBE_TIMEOUT must be a whole number of seconds"
  [ ! -s "$work/calls" ] || bad="$bad ran Agda;"
  verdict "timeout-setting-$value"
done
for value in 0 abc -1 1.5 1000000; do
  check 2 PROBE_ROW_LIMIT="$value"
  has "PROBE_ROW_LIMIT must be a whole number of seconds"
  verdict "row-limit-setting-$value"
done
check 0 PROBE_TIMEOUT=
verdict timeout-setting-empty-is-the-default
check 2 AGDA="$work/no-such-agda"
has "AGDA names no command"
verdict no-agda

tree empty; check 2; has "no modules under probes/"; verdict no-modules
tree nowhere; rmdir "$dir/probes"; check 2; has "no directory probes/"; verdict no-directory

left=$(find "$work/tmp" -mindepth 1)
[ -z "$left" ] || bad="$bad left in TMPDIR: $left;"
: > "$work/out"; verdict no-temporary-file-left

[ "$failures" -eq 0 ] || { echo "test-check-probes: $failures failures"; exit 1; }
echo "test-check-probes: all cases pass"
