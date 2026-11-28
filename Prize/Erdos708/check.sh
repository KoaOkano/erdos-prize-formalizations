#!/usr/bin/env bash
set -euo pipefail
proofs=$(cd "$(dirname "$0")/../.." && pwd)
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
mkdir -p "$scratch/Prize/Erdos708"
export LEAN_PATH="$scratch${LEAN_PATH:+:$LEAN_PATH}"
for module in PrimeFactors IntegerIntervals Scaling Primitive ClosePrimes PrimeWeight Sharpness TwoFactorThreshold; do
  lean -j 1 -R "$proofs" -o "$scratch/Prize/Erdos708/$module.olean" "$proofs/Prize/Erdos708/$module.lean"
done
