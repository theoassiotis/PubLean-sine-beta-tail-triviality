# Dependencies

The toolchain is leanprover/lean4:v4.36.0-rc1. All public package revisions match the historical checked root lockfile. Companion sources are included in this distribution and referenced through local paths.

The DLR compatibility libraries OV and OrbitalBetaRandomEntire use the bundled random-entire source within vendor/lean-orbital-beta/compat/random-entire. Their source directories point directly to this sibling package. FiniteTail.lean and WeightedRoots.lean contain the Lean 4.36-compatible source. All companion mathematical source is bundled; external public packages are pinned below.

## Bundled packages

| Package | Source directory |
|---|---|
| lean-col-non-col | vendor/lean-col-non-col |
| sine-beta-mom | vendor/sine-beta-mom |
| sine-beta-dlr | vendor/sine-beta-dlr |
| cbetae-moments | vendor/cbetae-moments |
| lean-orbital-beta | vendor/lean-orbital-beta |
| matrixBougerol | vendor/matrixBougerol |
| laguerrePilot | vendor/laguerrePilot |
| cauchyMoments | vendor/cauchyMoments |

These packages provide canonical DLR uniqueness and the circular Sineβ law, factorial moment estimates, the collision/noncollision form and diffusion, and the transitive orbital, Laguerre, matrix Bougerol and Cauchy moment mathematics. Their original namespaces and module paths are preserved. The orbital-beta source uses the characteristic-function and Gaussian-variance conventions documented in [CORRECTIONS.md](CORRECTIONS.md); its finite-positive O–V recovery is applied through the native Hua–Pickrell adapter as detailed in [CORRESPONDENCE.md](CORRESPONDENCE.md#bundled-orbital-beta-conventions).

## External public packages

| Package | Exact revision |
|---|---|
| mathlib | 625d8914199bc567cca9b91f90e8e5afafa5ae51 |
| plausible | c2d7840c65673533e15b499f25beecdc6227f7d8 |
| LeanSearchClient | 9d39f9bb0c30aa2f6200808805ff16e6ce950890 |
| importGraph | b3cc36c295aa5e3e3c0197b09a6556298e710447 |
| proofwidgets | 17137fad38a2cc782ff00b323a13c3a991d085ab |
| aesop | cbdde3aa2665915fb286c48bcd4cdf885c629511 |
| Qq | 6d26f8bb4b2bb78f929ad160feac508866821316 |
| batteries | 4453b52d2468f4c346a8711d728c0742e7483c9b |
| Cli | 34d2efffcb6dc8d5f3537cf6a7f88bfaa999ec49 |

The full dependency graph is locked by lake-manifest.json. Hyphenated package names use Lean’s quoted-name encoding in manifests, and each bundled manifest identifies its own package. All bundled manifests use the same public revisions. The release-level Mathlib pin takes precedence over older fallback revisions in the original companion configurations, matching the dependency graph already used for the checked formalisation. [Source metadata](verification/source.json) · [Notices](THIRD_PARTY_NOTICES.md)
