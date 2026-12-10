module

public import OrbitalBetaRandomEntire.Audit

public import OrbitalBetaRandomEntire.NativeRowExtension
public import OrbitalBetaRandomEntire.EnsembleApplicationAdapter

public import OrbitalBetaRandomEntire.EnsemblePointConfiguration

public import OrbitalBetaRandomEntire.BoundaryTheorems
public import OrbitalBetaRandomEntire.NativeDiagonalLaw
public import OrbitalBetaRandomEntire.PureDiagonalExport

public import OrbitalBetaRandomEntire.Theorem43Export

/-! All retained native sources are imported. The actual core classification
supplies the native boundary-law equivalence and prescribed boundary law;
at theta one the SAME pure mixture has the full iid Gaussian/Gamma diagonal
sequence law. No boundary interface inhabitant is assumed. -/


/-! The native Theorem 4.3 has its boundary hypothesis
supplied: coherent-array convergence and EVERY compact-open LP probability
law realisation hold at each fixed positive beta. -/
