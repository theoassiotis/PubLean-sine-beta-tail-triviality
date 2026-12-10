#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
python3 verification/check.py
lake build
lake build TailComparator.Solution
mkdir -p .lake/verification
lake env lean -DautoImplicit=false verification/Check.lean > .lake/verification/check.log 2>&1
cat .lake/verification/check.log
python3 verification/check.py --axiom-log .lake/verification/check.log
