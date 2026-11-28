#!/usr/bin/env bash
set -euo pipefail

if [[ $# -ne 2 ]]; then
  echo "Usage: bash Prize/Erdos470/check.sh FORMAL_CONJECTURES LEFTTOSOLVE" >&2
  exit 2
fi
registry=$(cd "$1" && pwd)
upstream=$(cd "$2" && pwd)
project=$(cd "$(dirname "$0")/../.." && pwd)
reg_pin=9097e2f90e66d2f6244209cb1c07f7120d17ec53
source_pin=2984144b7dce245fb9dea961d428de4809d60a39
test "$(git -C "$registry" rev-parse HEAD)" = "$reg_pin"
test "$(git -C "$upstream" rev-parse HEAD)" = "$source_pin"
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
mkdir -p "$scratch/OMAReductions" "$scratch/Registry470" "$scratch/Prize/Erdos470"
r3=Erdos470.erdos_470.parts.ii.R3
git -C "$upstream" show "$source_pin:reductions/$r3.lean" > "$scratch/OMAReductions/R_Erdos470_erdos_470_parts_ii_R3.lean"
git -C "$upstream" show "$source_pin:proofs/$r3.H1.lean" > "$scratch/Registry470/Criterion.lean"

cd "$registry"
lake build '+FormalConjectures.ErdosProblems.«470»:olean'
lake env bash -eu -o pipefail -c '
  scratch=$1
  project=$2
  export LEAN_PATH="$scratch${LEAN_PATH:+:$LEAN_PATH}"
  for module in OMAReductions/R_Erdos470_erdos_470_parts_ii_R3 Registry470/Criterion; do
    lean -R "$scratch" -o "$scratch/$module.olean" "$scratch/$module.lean"
  done
  for module in Windows Gap Examples; do
    lean -R "$project" -o "$scratch/Prize/Erdos470/$module.olean" "$project/Prize/Erdos470/$module.lean"
  done
' bash "$scratch" "$project"
