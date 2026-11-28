#!/usr/bin/env bash
set -euo pipefail

# Run in the pinned registry's Lake environment so its Mathlib paths resolve.
if [[ $# -lt 3 || $# -gt 4 ]]; then
  echo "Usage: bash check-small-sets.sh REGISTRY LEFTTOSOLVE PROOF_REPOSITORY [COMPILED_SEED_GROUPS]" >&2
  exit 2
fi
registry=$(cd "$1" && pwd)
upstream=$(cd "$2" && pwd)
proofs=$(cd "$3" && pwd)
prechecked=""
if [[ $# -eq 4 ]]; then prechecked=$(cd "$4" && pwd); fi
test "$(git -C "$registry" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
pin=32ec902e57c3970283d0d9d9dd3124370c38d666
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
mkdir -p "$scratch/OMAStatements" "$scratch/OMAReductions" "$scratch/Prize/Erdos132"
statement="$scratch/OMAStatements/S_erdos_132"
reduction="$scratch/OMAReductions/R_erdos_132_R1"
git -C "$upstream" show "$pin:statements/erdos-132.lean" > "$statement.lean"
git -C "$upstream" show "$pin:reductions/erdos-132.R1.lean" > "$reduction.lean"

cd "$registry"
lake env bash -eu -o pipefail -c '
  export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"
  lean -R "$1" -o "$2.olean" "$2.lean"
  lean -R "$1" -o "$3.olean" "$3.lean"
  modules=(
    SmallSets SevenPolynomials SevenMasks SevenData SevenShape SevenGraph SevenLabels SevenFastGram
    SevenTables SevenRules SevenSearch SevenTraversal SevenEncoding SevenDrawing SevenCounts
    SevenPoints EightPoints SevenSeed SevenEnumeration SevenConditional
  )
  for module in "${modules[@]}"; do
    echo "Checking Prize.Erdos132.$module"
    lean -j 1 -R "$4" -o "$1/Prize/Erdos132/$module.olean" "$4/Prize/Erdos132/$module.lean"
  done
  seed_args=()
  if [[ -n "$5" ]]; then seed_args+=(--prechecked "$5"); fi
  python3 "$4/Prize/Erdos132/check_seeds.py" "$1" "${seed_args[@]}"
  for module in SevenCertificates CheckedSets; do
    echo "Checking Prize.Erdos132.$module"
    lean -j 1 -R "$4" -o "$1/Prize/Erdos132/$module.olean" "$4/Prize/Erdos132/$module.lean"
  done
' bash "$scratch" "$statement" "$reduction" "$proofs" "$prechecked"
