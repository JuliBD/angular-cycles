#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ "${1:-}" != --inside ]]; then
  exec lake env bash ./build.sh --inside
fi
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
lean --version
check_modules() {
  for name in "$@"; do
    echo "Checking $name"
    lean -j4 -o "$name.olean" "$name.lean"
  done
}
check_modules PolygonSizes Radial Many angular Radii
check_modules FourPack Frame Optimum Degree Basis Contact Diagonal Cycle Contacts &
packing=$!
check_modules Cancel Tiny Ordinary Perimeter Direct &
angular=$!
check_modules LowAngle HighAngle Directions
wait "$packing"
wait "$angular"
check_modules AnalyticFive AngleTotals ScaledFive SharpAngle Optimal Ends
lean -j4 Audit.lean | tee Recheck.txt
if grep -q 'sorryAx' Recheck.txt; then exit 1; fi
test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' Recheck.txt)" = 14
