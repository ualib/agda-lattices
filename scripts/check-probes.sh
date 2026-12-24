#!/usr/bin/env bash
# File: scripts/check-probes.sh
#
# Check each probe module under probes/ (probes/README.md) on its own, from
# a removed interface, under a 4 GB heap and a timeout, with
# --profile=definitions, and print each definition the profile lists with
# its time; a definition it does not list took under about 10 ms.
#
#   bash scripts/check-probes.sh
#
# Run it from the repository's root inside `nix develop`, after `make check`
# has built the interfaces of the library's modules (`make probes` runs the
# safety check over probes/ first).  It reads the following variables:
#
#   AGDA             the agda to run, one command with no arguments
#                    (default: the one on PATH)
#   PROBE_TIMEOUT    the timeout of each module, in whole seconds (default
#                    600)
#   PROBE_ROW_LIMIT  the time, in whole seconds, at which one definition
#                    fails its module (default 20)
#
# The modules are those the safety check reads (scripts/check-safety.sh):
# every .agda and .lagda.md file under probes/, at any depth, so that no
# module passes that check and is never type-checked.  A module's name is
# its path under probes/, the include path.  That check skips a file named
# EverythingLattices.agda, the aggregator's name under src/, so this script
# refuses to run when probes/ holds one.
#
# Agda loads a module whose interface is up to date instead of checking it,
# and then prints no "Checking" line for it and no profile, so every probe
# would read as under 10 ms.  So the interface is removed first, and a
# module whose log has no "Checking" line is a failure.  A module also fails
# when it does not check, exhausts the heap or times out, when the profile
# is missing (no row "Total"), and when one of its definitions takes
# PROBE_ROW_LIMIT seconds or more: the times of a shared runner mean little,
# but a probe that has grown tenfold is a change to look at before the heap
# or the timeout stops it.  The limit judges the definitions' rows, not the
# row "Miscellaneous", which holds the loading of the interfaces.  When a
# module times out or Agda exits with a failure, the script prints what Agda
# printed besides the rows: all of it up to 30 lines, and otherwise its
# start, its end and every line between them that holds "error:".
#
# timeout runs Agda in a process group of its own, and at the timeout it
# stops that whole group, a wrapper's children included, with SIGKILL ten
# seconds later for what ignores SIGTERM; the script then ends what is left
# of the group itself, since not every timeout does (the Rust coreutils'
# leaves a grandchild that ignored SIGTERM).  A terminal's interrupt does not
# reach that group, so the script waits for timeout in the background and,
# on SIGINT, SIGTERM, SIGHUP (the terminal closed) or SIGQUIT (which make
# dies of while a shell ignores it), stops timeout and what is left of its
# group, and exits 130.  On SIGINT it then dies of the signal itself, so
# that a shell that runs it in a loop stops too.
#
# It exits 1 when a module fails, and 2 when it cannot run: probes/ missing
# or empty, a file there with the aggregator's name, a variable above with a
# value it cannot use, or no temporary file.  It needs bash 4 and GNU
# coreutils (timeout).  scripts/test-check-probes.sh holds the cases.
set -u
AGDA=${AGDA:-agda}
TIMEOUT=${PROBE_TIMEOUT:-600}
LIMIT=${PROBE_ROW_LIMIT:-20}

quit() { echo "probes: $*" >&2; exit 2; }
seconds() {
  case "$2" in
    ''|0*|*[!0-9]*|???????*) quit "$1 must be a whole number of seconds, from 1 to 999999, not '$2'" ;;
  esac
}
seconds PROBE_TIMEOUT "$TIMEOUT"
seconds PROBE_ROW_LIMIT "$LIMIT"
command -v "$AGDA" >/dev/null 2>&1 || quit "AGDA names no command: '$AGDA'"
[ -d probes ] || quit "no directory probes/ here; run from the repository's root"

# The safety check's selection (scripts/check-safety.sh), so that the two
# count the same modules.
mapfile -t modules < <(find probes \( -name '*.lagda.md' -o -name '*.agda' \) \
                         ! -name 'EverythingLattices.agda' | LC_ALL=C sort)
[ "${#modules[@]}" -gt 0 ] || quit "no modules under probes/"
skipped=$(find probes -name 'EverythingLattices.agda' | head -1)
[ -z "$skipped" ] || quit "$skipped has the aggregator's name, which the safety check skips: rename it"

log=$(mktemp) || quit "mktemp failed"
pid=
trap 'rm -f "$log"' EXIT
# shellcheck disable=SC2317  # reached through the trap below
interrupted() {
  local p
  for p in $(jobs -p); do
    kill -TERM "$p" 2>/dev/null
    wait "$p" 2>/dev/null
    kill -KILL -- "-$p" 2>/dev/null  # what a timeout stopped at its start left of its group
  done
  echo "probes: interrupted" >&2
  # Die of the interrupt itself, so that a shell that runs this script stops too.
  [ "$1" != INT ] || { trap - INT; kill -INT $$; }
  exit 130
}
for s in INT TERM HUP QUIT; do
  # shellcheck disable=SC2064  # the signal's name is expanded now
  trap "interrupted $s" "$s"
done

# rows NAME: the profile's rows of the module NAME, without its name.
rows() {
  M="$1" LC_ALL=C awk 'BEGIN { p = ENVIRON["M"] "." }
    index($0, p) == 1 && $NF ~ /^[0-9,]+ms$/ { print "   " substr($0, length(p) + 1) }' "$log"
}
# slowest NAME: the slowest row of the module NAME, as "MILLISECONDS ROW".
slowest() {
  M="$1" LC_ALL=C awk 'BEGIN { p = ENVIRON["M"] "."; max = -1 }
    index($0, p) == 1 && $NF ~ /^[0-9,]+ms$/ {
      t = $NF; gsub(/[^0-9]/, "", t); t += 0
      if (t > max) { max = t; row = $0; sub(/[[:space:]]+$/, "", row) }
    }
    END { if (max >= 0) print max, row }' "$log"
}
# checked NAME: 0 when the log has the line "Checking NAME (".
checked() {
  M="$1" LC_ALL=C awk 'BEGIN { p = "Checking " ENVIRON["M"] " ("; found = 1 }
    index($0, p) > 0 { found = 0 } END { exit found }' "$log"
}
# others NAME: how many other modules the run checked.
others() {
  M="$1" LC_ALL=C awk 'BEGIN { p = "Checking " ENVIRON["M"] " ("; n = 0 }
    /^[[:space:]]*Checking / && index($0, p) == 0 { n++ } END { print n }' "$log"
}
# rest: what Agda printed besides the "Checking" lines and the profile's
# rows, the first 15 and the last 10 lines of it when it is over 30 lines.
rest() {
  LC_ALL=C awk '/^[[:space:]]*Checking / { next }
    $NF ~ /^[0-9,]+ms$/ { next }
    { line[++n] = $0 }
    END {
      if (n <= 30) { for (i = 1; i <= n; i++) print line[i]; exit }
      for (i = 1; i <= 15; i++) print line[i]
      for (i = 16; i <= n - 10; i++) if (line[i] ~ /error:/) kept++
      printf "   ... (%d lines left out)\n", n - 25 - kept
      for (i = 16; i <= n - 10; i++) if (line[i] ~ /error:/) print line[i]
      for (i = n - 9; i <= n; i++) print line[i]
    }' "$log"
}
explain() {
  local n
  rest
  n=$(others "$1")
  [ "$n" -ne 1 ] || echo "   the run also checked 1 other module, under the same heap and timeout: run \`make check\` first"
  [ "$n" -le 1 ] || echo "   the run also checked $n other modules, under the same heap and timeout: run \`make check\` first"
}

failures=0
for f in "${modules[@]}"; do
  rel=${f#probes/}
  case "$rel" in
    *.lagda.md) base=${rel%.lagda.md} ;;
    *) base=${rel%.agda} ;;
  esac
  m=${base//\//.}
  for i in _build/*/agda/"probes/$base.agdai" "probes/$base.agdai"; do
    [ ! -f "$i" ] || rm -f "$i"
  done
  echo "== $m"
  started=$SECONDS
  timeout -k 10 "$TIMEOUT" "$AGDA" +RTS -M4G -RTS -i probes --profile=definitions "$f" > "$log" 2>&1 &
  pid=$!
  wait "$pid" 2>/dev/null
  rc=$?
  # GNU timeout ends its whole group with the SIGKILL; another timeout may
  # leave in it a process that ignored SIGTERM and is not timeout's own child.
  kill -KILL -- "-$pid" 2>/dev/null
  pid=
  rows "$m"
  # 124 is timeout's own status; 137 is a SIGKILL, timeout's second signal
  # when the time has run out, and somebody else's before that.
  if [ "$rc" -eq 124 ] || { [ "$rc" -eq 137 ] && [ $((SECONDS - started)) -gt "$TIMEOUT" ]; }; then
    explain "$m"
    echo "   timed out after $TIMEOUT s (the profile of a check that times out is lost)"
    failures=$((failures + 1))
  elif [ "$rc" -ne 0 ]; then
    explain "$m"
    echo "   failed (exit $rc)"
    failures=$((failures + 1))
  elif ! checked "$m"; then
    echo "   no line \"Checking $m\" in Agda's output: the module was loaded, not checked"
    failures=$((failures + 1))
  elif ! LC_ALL=C grep -q -E '^Total +[0-9,]+ms *$' "$log"; then
    echo "   no profile in Agda's output (no row \"Total\"): the row limit cannot be judged"
    failures=$((failures + 1))
  else
    ms='' row=''
    read -r ms row < <(slowest "$m")
    if [ -n "$ms" ] && [ "$ms" -ge $((LIMIT * 1000)) ]; then
      echo "   a definition took $LIMIT s or more (PROBE_ROW_LIMIT): $row"
      failures=$((failures + 1))
    fi
  fi
done

if [ "$failures" -gt 0 ]; then
  echo "probes: $failures of ${#modules[@]} modules failed"
  exit 1
fi
echo "probes: ${#modules[@]} modules checked"
