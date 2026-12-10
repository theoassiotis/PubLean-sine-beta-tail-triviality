#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
config=comparators/comparator.json
cloud=false
while (( $# )); do
  case "$1" in
    --independent) config=comparators/lean4lean.json ;;
    --cloud-mount) cloud=true ;;
    *) printf 'Usage: %s [--independent] [--cloud-mount]\n' "$0" >&2; exit 2 ;;
  esac
  shift
done
python3 verification/check.py
[[ $(cat lean-toolchain) == leanprover/lean4:v4.36.0-rc1 ]]
[[ $(lean --version) == *"commit c9afcddf514a6772bd4d649f7cfc04eff0b9f15e"* ]]
export COMPARATOR_BWRAP
COMPARATOR_BWRAP=$(command -v bwrap)
mkdir -p .lake/verification
scratch=$(mktemp -d "$PWD/.lake/verification/export.XXXXXX")
trap 'rmdir "$scratch" 2>/dev/null || true' EXIT
export TMPDIR="$scratch"
cpus=$(python3 -c 'import os; print(",".join(map(str,sorted(os.sched_getaffinity(0))[:2])))')
command=(taskset -c "$cpus" lake comparator --config "$config")
if "$cloud"; then
  bwrap --ro-bind / / --tmpfs /run --dir /run/user --tmpfs /tmp \
    --bind "$PWD" "$PWD" --dev-bind /dev /dev --proc /proc --chdir "$PWD" -- "${command[@]}"
else
  "${command[@]}"
fi
