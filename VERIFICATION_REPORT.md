# Verification report

## Historical mathematical source checks

The historical checked formalisation uses arXiv:2610.10849v1 and the toolchain and public pins listed in verification/source.json. Both proofs of Theorem 1.1, the three corollaries and the numbered supporting results passed the exact statement consumers, project build and transitive axiom checks.

The ten Comparator targets passed the actual lake comparator statement comparison, permitted-axiom check and default kernel replay. A separate clean source rebuild with the pinned package cache reached acceptance by Lean's paranoid checker. The ordinary build and solution-module kernel replay passed, and all ten solution declarations reported exactly propext, Classical.choice and Quot.sound.

The optional all-kernel suite was stopped after the paranoid checker accepted and a duplicate Lean4Lean phase began. Its exit status was 143. Nanoda, con-leche and con-ron were unreached. A standalone Lean4Lean replay timed out after 25 minutes with exit 124 and no verdict.

Initial sandbox launch attempts failed at UID mapping, a missing /run/user mount point, and read-only scratch space. Temporary parent mount points resolved these launcher issues while retaining the built-in Comparator sandbox. The evidence copies preserve those unsuccessful outcomes.

## Evidence binding

The mathematical Lean token content, theorem names and expanded comparator signatures are preserved from the checked sources. Comment cleanup changes no executable tokens. Comparator module paths and configurations retain their targets and allowed axioms.

The packaged source differs structurally by bundling eight companion libraries through local paths, aligning their fallback public pins to the historical resolved lock, moving comparator sources under comparators/, and replacing the verification entry points. Historical verdicts cover the original mathematical sources and resolved dependencies. They do not establish a fresh build or Comparator verdict for this packaged snapshot.

Evidence files under verification/evidence are excerpts of existing records. Environment paths, private revisions and process narratives were removed. Original and excerpt hashes are recorded in verification/evidence/provenance.json. The original raw records are retained outside this distribution.

## Preparation checks completed

Executable-token preservation, complete file inventory and SHA-256 hashes, TOML and JSON syntax, bundled import resolution, fixed public dependency consistency, statement-signature agreement and challenge-placeholder isolation were checked. Local documentation links and public-content scans were also checked. These are lightweight static checks.

No fresh clean build, comparator run or standalone proof replay was performed for this packaged snapshot. The bundled-path arrangement requires a clean build before its own build-verification claim can be added.
