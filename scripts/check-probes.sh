#!/usr/bin/env bash
# File: scripts/check-probes.sh
#
# Check each probe module of probes/Probes/ (probes/README.md) on its own,
# from a removed interface, under a 4 GB heap and a timeout, with
# --profile=definitions, and print each definition the profile lists with
# its time; a definition it does not list took under about 10 ms.
#
#   bash scripts/check-probes.sh
#
# Run it from the repository's root inside `nix develop`, after `make check`
# has built the interfaces of the library's modules (`make probes` runs the
# safety check over probes/ first).  AGDA names the agda to run (default:
# the one on PATH) and PROBE_TIMEOUT the timeout of each module in seconds
# (default 600).
#
# Agda loads a module whose interface is up to date instead of checking it,
# and then prints no "Checking" line for it and no profile, so every probe
# would read as under 10 ms.  So the interface is removed first, and a
# module whose log has no "Checking" line is a failure.  It also fails when
# a module does not check, exhausts the heap or times out.  It exits 1 on
# any failure, and 2 when probes/Probes/ holds no module.
set -u
AGDA=${AGDA:-agda}
TIMEOUT=${PROBE_TIMEOUT:-600}

mapfile -t modules < <(find probes/Probes -maxdepth 1 -name '*.agda' 2>/dev/null | LC_ALL=C sort)
[ "${#modules[@]}" -gt 0 ] || { echo "probes: no modules under probes/Probes" >&2; exit 2; }

log=$(mktemp) || exit 2
trap 'rm -f "$log"' EXIT
failures=0
for f in "${modules[@]}"; do
  m=$(basename "$f" .agda)
  find _build -path "*/probes/Probes/$m.agdai" -delete 2>/dev/null
  echo "== Probes.$m"
  timeout "$TIMEOUT" "$AGDA" +RTS -M4G -RTS -i probes --profile=definitions "$f" > "$log" 2>&1
  rc=$?
  LC_ALL=C grep "^Probes\.$m\." "$log" | LC_ALL=C sed "s/^Probes\.$m\./   /"
  if [ "$rc" -eq 124 ]; then
    echo "   timed out after $TIMEOUT s (the profile of a check that times out is lost)"
    failures=$((failures + 1))
  elif [ "$rc" -ne 0 ]; then
    grep -v '^ *Checking' "$log" | head -20
    echo "   failed (exit $rc)"
    failures=$((failures + 1))
  elif ! LC_ALL=C grep -q "^ *Checking Probes\.$m (" "$log"; then
    echo "   no line \"Checking Probes.$m\" in Agda's output: the module was loaded, not checked"
    failures=$((failures + 1))
  fi
done

if [ "$failures" -gt 0 ]; then
  echo "probes: $failures of ${#modules[@]} modules failed"
  exit 1
fi
echo "probes: ${#modules[@]} modules checked"
