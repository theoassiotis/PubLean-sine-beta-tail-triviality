# Verification commands and scope

Use the pinned Lean toolchain and Python 3.11 or later.

~~~sh
python3 verification/check.py
bash scripts/verify.sh
bash scripts/verify-comparator.sh
~~~

The Python check validates file hashes, executable token hashes, exact statement signatures, public and bundled dependency paths, and proof-placeholder isolation. It does not elaborate Lean.

The ordinary verification script builds the production library and the comparator solution, elaborates verification/Check.lean and checks its reported axiom closures. The comparator script invokes the toolchain's actual lake comparator with its supported Bubblewrap sandbox, comparing exported statements and checking allowed axioms and kernel acceptance.

~~~sh
bash scripts/verify-comparator.sh --independent
~~~

This additionally requests Lean4Lean on the proof export. Linux with usable Bubblewrap namespaces is required. The --cloud-mount option supplies temporary /run/user and scratch mount points for hosts requiring them. It leaves Lake's built-in sandbox enabled. Affinity is limited to two CPUs. Export scratch is stored under .lake.

The comparator library retains its TailComparator namespace and module paths. The ten intentional theorem placeholders occur only in comparators/TailComparator/Challenge.lean. The solution contains complete proofs. Challenges trust separately reviewed definitions in Statements, LipschitzConstant, DeformationJacobian, CutoffEstimates and ProofInputs and Mathlib relative entropy. Some support modules contain mathematical lemmas. In particular Lemma 3.1 is available through a trusted import, so that target is an interface replay.

The production library default target excludes the unfinished challenge. The configurations cover the numbered results and both proofs of Theorem 1.1. No definition holes are allowed. Only propext, Classical.choice and Quot.sound are permitted as proof axioms. Explicit literature estimates in conditional mathematical wrappers are described in CORRESPONDENCE.md.

[Recorded outcomes](VERIFICATION_REPORT.md) · [Clean-build evidence](verification/evidence/cloud-build.json) · [Exact signatures](verification/statements.json)
