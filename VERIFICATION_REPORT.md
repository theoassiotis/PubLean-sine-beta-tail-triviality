# Verification report

## Clean Cloud build — 10 December 2026

Source commit `560401b800304ac01dc0bba8751e65ad3a33f867` was checked in a fresh isolated Linux x86_64 checkout with `Lean (version 4.36.0-rc1, x86_64-unknown-linux-gnu, commit c9afcddf514a6772bd4d649f7cfc04eff0b9f15e, Release)` and Python 3.12.14. The root library and bundled companion packages initially had no build artifacts. Only the nine pinned public dependencies were fetched, with standard public dependency build caches reused where available. All companion mathematical source came from this repository. Lean worker and import-worker counts were limited to two.

All five checks completed with exit status zero. Equivalent reproduction commands, using a local path for captured consumer output, are:

~~~sh
python3 -B verification/check.py
lake --no-cache build
lake --no-cache build TailComparator.Solution
mkdir -p .lake/verification
lake env lean -DautoImplicit=false verification/Check.lean > .lake/verification/check.log
python3 -B verification/check.py --axiom-log .lake/verification/check.log
~~~

The consumer-log argument in the public command record is normalized to this relative path; the check used the captured output of the same consumer command. The production build compiled the default library and its required companion import closure freshly, the solution module compiled, and the ordinary consumer checked the displayed statement identities and reported the permitted axiom closures. The ten solution declarations use only `propext`, `Classical.choice` and `Quot.sound`. Measured command times totalled 1741.536 seconds. [Commands, timings and source binding](verification/evidence/cloud-build.json) and [selected output](verification/evidence/cloud-build.log) record the results.

The initial import commit `191ccc36533c4e148b68620de8ea75040036aa56` stopped at manifest parsing, before mathematical elaboration: hyphenated package names required Lean's quoted-name syntax. The tested source corrects that encoding and identifies each bundled manifest by its owning package. Package paths, toolchain, dependency revisions and every Lean source byte are unchanged. The ten statement contracts and mathematical token ledger match the imported package. No private companion checkout or prebuilt companion artifact was used.

This clean build is ordinary Lean compilation and statement/axiom consumption. It is not a new Comparator comparison, independent kernel replay or mathematical statement audit. The final report/evidence and byte-hash inventory are documentation additions to the tested source; they do not change its code or build inputs. Historical qualifications below remain in force.

## Historical mathematical source checks

The historical checked formalisation uses arXiv:2610.10849v1 and the toolchain and public pins listed in verification/source.json. Both proofs of Theorem 1.1, the three corollaries and the numbered supporting results passed the exact statement consumers, project build and transitive axiom checks.

The ten Comparator targets passed the actual lake comparator statement comparison, permitted-axiom check and default kernel replay. A separate clean source rebuild with the pinned package cache reached acceptance by Lean's paranoid checker. The ordinary build and solution-module kernel replay passed, and all ten solution declarations reported exactly propext, Classical.choice and Quot.sound.

The optional all-kernel suite was stopped after the paranoid checker accepted and a duplicate Lean4Lean phase began. Its exit status was 143. Nanoda, con-leche and con-ron were unreached. A standalone Lean4Lean replay timed out after 25 minutes with exit 124 and no verdict.

Initial sandbox launch attempts failed at UID mapping, a missing /run/user mount point, and read-only scratch space. Temporary parent mount points resolved these launcher issues while retaining the built-in Comparator sandbox. The evidence copies preserve those unsuccessful outcomes.

## Evidence binding

The mathematical Lean token content, theorem names and expanded comparator signatures are preserved from the checked sources. Comment cleanup changes no executable tokens. Comparator module paths and configurations retain their targets and allowed axioms.

The packaged source differs structurally by bundling eight companion libraries through local paths, aligning their fallback public pins to the historical resolved lock, moving comparator sources under comparators/, and replacing the verification entry points. Historical verdicts cover the original mathematical sources and resolved dependencies. They do not establish a new Comparator verdict for the bundled layout. The separate Cloud compilation result above covers the tested release source.

Historical evidence files under verification/evidence are excerpts of the earlier records. Environment paths, private revisions and process narratives were removed. Their original and excerpt hashes are recorded in verification/evidence/provenance.json. The new Cloud compilation record gives its raw-log and excerpt hashes separately in verification/evidence/cloud-build.json. Full raw records are retained outside this distribution.

## Preparation checks completed

Executable-token preservation, complete file inventory and SHA-256 hashes, TOML and JSON syntax, bundled import resolution, fixed public dependency consistency, statement-signature agreement and challenge-placeholder isolation were checked. Local documentation links and public-content scans were also checked. These are lightweight static checks.

These static checks alone do not establish compilation or kernel acceptance. The clean Cloud build above separately verifies compilation of the bundled-path arrangement; no new Comparator run or standalone proof replay is claimed.
