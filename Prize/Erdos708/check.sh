#!/usr/bin/env bash
set -euo pipefail
proofs=$(cd "$(dirname "$0")/../.." && pwd)
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
mkdir -p "$scratch/Prize/Erdos708"
export LEAN_PATH="$scratch${LEAN_PATH:+:$LEAN_PATH}"
for module in PrimeFactors IntegerIntervals Scaling Primitive ClosePrimes PrimeWeight Sharpness TwoFactorThreshold SmallObstruction ExactSize; do
  lean -j 1 -R "$proofs" -o "$scratch/Prize/Erdos708/$module.olean" "$proofs/Prize/Erdos708/$module.lean"
done

if [[ $# -gt 0 ]]; then
  catalog="$scratch/Prize/Erdos708/Catalog.lean"
  git -C "$1" cat-file blob fbb32923020fd15d29271d916f208edb01d5a694 > "$scratch/registered.lean"
  sed '/^theorem main :/,$d' "$scratch/registered.lean" > "$catalog"
  printf '\nend OMA.S_erdos_708\n' >> "$catalog"
  lean -j 1 -R "$scratch" -o "$scratch/Prize/Erdos708/Catalog.olean" "$catalog"
  lean -j 1 -R "$proofs" "$proofs/Prize/Erdos708/RegistryExact.lean"
fi
