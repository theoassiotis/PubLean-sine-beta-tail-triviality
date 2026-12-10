# Mathematical differences and alternative proofs

The main-paper comparison concerns arXiv:2610.10849v1 and the declarations listed in CORRESPONDENCE.md. No consequential error in that paper’s numbered statements was identified. COMP-ORB-01 and COMP-ORB-02 concern the separate bundled orbital-beta input, Assiotis–Najnudel, *The boundary of the orbital beta process*, arXiv:1905.08684v2.

## ALT-01 — pp. 16–17, exponential count moment

The printed proof obtains the bounded-window moment E[4^N] < ∞ from the Holcomb–Valkó quantitative overcrowding theorem. The formalisation proves the required moment by the circular Morris integral, fixed-order factorial coefficients, Fatou transfer and finite subdivision. The implementation is SineBetaTailTriviality.sineBeta_localCountExponentialMoment in SineBetaTailTriviality/CircularCountMoment.lean. The input required for the count-polynomial density argument is identical, and Theorem 1.1 is unchanged.

## ALT-02 — pp. 16–17, count clustering

The printed argument uses the Dumaz–Malvy quantitative integrated correlation-density estimate. The formalisation proves the required qualitative count clustering through native phase rotation, finite-grid characteristic functions, endpoint decoupling and count observations. The implementation is SineBetaTailTriviality.sineBeta_countClusterDecay in SineBetaTailTriviality/PhaseCorrelationProof.lean. The original quantitative route remains conditional on its two explicit estimates. The final correlation proof of Theorem 1.1 is unconditional.

## REP-01 — pp. 1–2, angular endpoints and p. 7 equation (2)

The circular model uses the opposite half-open choice of the principal angular interval. The labelled laws agree because the endpoints have zero Lebesgue mass. The translation parameter negates the underlying Configuration.translate convention, yielding the printed action x ↦ x+t. These are equivalent representations with no effect on the results.

## SCOPE-01 — pp. 4–6 and p. 9 equation (8)

The labelled ISDE identification and drift convergence, the qualified strong uniqueness assertion, and the pathwise time-average conclusion are outside the complete coverage. The explicit auxiliary inequality in (8) is replaced by a checked integrable-majorant proof of the finiteness needed by Lemma 2.1. The scalar cylinder gradient is checked, while the arbitrary multivariate display and the generator/mild-solution exposition have partial coverage. The shifted-lattice counterexample has supporting lattice declarations but no complete tail-event proof. These limitations leave the numbered main results intact.

## COMP-ORB-01 — orbital-beta Definition 1.12, θ = ∞

In Assiotis–Najnudel, arXiv:1905.08684v2, the printed θ = ∞ characteristic-function expression omits the argument x. The formulation used here is exp(i γ₁ x). It is the characteristic function of the point mass at γ₁ and equals one at x = 0; the printed expression exp(i γ₁) does not have that normalization in general.

The implementation is [`OrbitalBeta.Draft.characteristic`](vendor/lean-orbital-beta/OrbitalBeta/Draft/Definitions.lean#L148), specifically its infinity branch. The proof [`OrbitalBeta.iidDiagonal_infinity_of_deterministicBoundary`](vendor/lean-orbital-beta/OrbitalBeta/Boundary/InfinityDiagonal.lean#L42) establishes the corresponding iid-diagonal specification for a deterministic boundary law. `OrbitalBeta.Draft.Classification` and `Theorem113` are proposition-valued specifications; the separate export [`OrbitalBeta.theorem113`](vendor/lean-orbital-beta/OrbitalBeta/Boundary/MainResults.lean#L28) supplies a proof of the latter.

Tail’s Sineβ construction uses finite θ = β/2 with β > 0 and does not directly instantiate this infinity branch. This companion convention changes none of the Sineβ main statements.

## COMP-ORB-02 — orbital-beta Theorem 1.13, finite-θ Gaussian coordinate

The Gaussian-series representation in Assiotis–Najnudel, arXiv:1905.08684v2, Theorem 1.13, pp. 7–8, prints Gaussian variance γ₂/(2θ). The formulation used here has variance γ₂/θ for every finite θ > 0. Including the mean γ₁, its characteristic factor is exp(i γ₁ x − γ₂ x²/(2θ)), agreeing with the finite branch of Definition 1.12. A variance γ₂/(2θ) would instead give the exponent −γ₂ x²/(4θ). At γ₂ = 0 the Gaussian coordinate is the point mass at γ₁.

[`OrbitalBeta.Draft.coordinateLaw`](vendor/lean-orbital-beta/OrbitalBeta/Draft/Definitions.lean#L171) uses `gaussianReal` with mean γ₁ and variance γ₂/θ. The existing proofs [`OrbitalBeta.Foundations.variance_gaussianCoordinate`](vendor/lean-orbital-beta/OrbitalBeta/Foundations/DiagonalMoments.lean#L31), [`charFun_signedSeriesTerm`](vendor/lean-orbital-beta/OrbitalBeta/Foundations/DiagonalCharacteristic.lean#L42) and [`charFun_finiteDiagonalLaw`](vendor/lean-orbital-beta/OrbitalBeta/Foundations/DiagonalCharacteristic.lean#L170) establish the variance and characteristic-function identities. The variance of the entire diagonal law also includes the Gamma terms: [`variance_id_finiteDiagonalLaw`](vendor/lean-orbital-beta/OrbitalBeta/Foundations/DiagonalMoments.lean#L229) gives δ/θ, where δ = γ₂ + Σ(α⁺)² + Σ(α⁻)².

Tail uses this finite diagonal law indirectly in scalar weighted-trace convergence and parameter identifiability, which yield the almost-sure O–V boundary limit used for its native Hua–Pickrell construction. The boundary configuration itself reads the two signed boundary sequences. These conventions are already implemented in the bundled definitions and proof bodies; the Sineβ statements and proof scope are unchanged. The source-level consumer chain is described in [CORRESPONDENCE.md](CORRESPONDENCE.md#bundled-orbital-beta-conventions).
