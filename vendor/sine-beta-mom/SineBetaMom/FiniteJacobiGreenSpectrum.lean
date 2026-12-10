module

public import SineBetaMom.FiniteJacobiGreenBounds
public import SineBetaMom.FiniteJacobiCanonicalRealBoundary
public import SineBetaMom.FiniteJacobiCanonicalRealL2
public import SineBetaMom.FiniteJacobiSecularProduct

@[expose] public section

open Filter MeasureTheory Matrix Set
open scoped Matrix.Norms.Frobenius

namespace SineBetaMom

/-- The finite inverse in the common unweighted Hilbert space. -/
noncomputable abbrev finiteJacobiGreenOperator (γ : ℕ → ℂ) {N : ℕ} (hN : 0 < N) :=
  diracResolventOperator (finiteJacobiDiracPath γ N) (measurable_finiteJacobiDiracPath_x γ N)
    (measurable_finiteJacobiDiracPath_y γ N) (integrable_finiteJacobiDiracPath_kernel_sq γ hN)

/-- The finite canonical boundary roots are exactly the reciprocals of the
nonzero eigenvalues of the compact Green operator. -/
theorem finiteJacobiSecular_zero_iff_greenEigenvalue (γ : ℕ → ℂ) {N : ℕ} (hN : 0 < N)
    (hDisk : ∀ k, k+1 < N → ‖γ k‖ < 1) {z : ℝ} (hz : z ≠ 0) :
    finiteJacobiSecular γ N (z : ℂ) = 0 ↔
      Module.End.HasEigenvalue (finiteJacobiGreenOperator γ hN).toLinearMap z⁻¹ := by
  let P := finiteJacobiDiracPath γ N
  let H := finiteJacobiCanonicalReal γ N z
  have hX := measurable_finiteJacobiDiracPath_x γ N
  have hY := measurable_finiteJacobiDiracPath_y γ N
  have hK := integrable_finiteJacobiDiracPath_kernel_sq γ hN
  have hPos (t : ℝ) (_ : t ∈ Ico (0:ℝ) 1) := finiteJacobiDiracPath_y_pos γ hN hDisk t
  have hR := memLp_finiteJacobiDiracPath_greenVector γ hN true
  have hL := memLp_finiteJacobiDiracPath_greenVector γ hN false
  have hAC := absolutelyContinuousOnInterval_finiteJacobiCanonicalReal γ hN hDisk z
  have hD : ∀ᵐ t ∂volume, t ∈ Ioo (0:ℝ) 1 → HasDerivAt H (diracCanonicalRHS P z t (H t)) t := by
    simpa only [H,P,diracCanonicalRHS, smul_neg, neg_smul] using ae_hasDerivAt_finiteJacobiCanonicalReal γ hN hDisk z
  have h0 := finiteJacobiCanonicalReal_zero γ N z
  have hMem := memLp_finiteJacobiCanonicalRealFrame γ hN hDisk z
  have hNe := finiteJacobiCanonicalRealFrame_toLp_ne_zero γ hN hDisk z
  have hBoundary := finiteJacobiCanonicalReal_right_pairing_eq_zero_iff γ hN hDisk z
  obtain ⟨C,hC⟩ := exists_finiteJacobiDiracPath_canonicalRHS_bound γ hN z
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact Module.End.hasEigenvalue_of_hasEigenvector
      (diracResolventOperator_hasEigenvector_of_boundarySolution P hX hY hK hPos hR hL hz H hAC hD h0
        (hBoundary.mpr h) hMem hNe)
  · exact hBoundary.mp (dirac_boundary_zero_of_hasEigenvalue P hX hY hK hPos hR hL hz h H hAC hD h0
      (Filter.Eventually.of_forall fun t _ => hC t))

/-- The nonzero eigenvalues of the finite Jacobi Green operator have
multiplicity one. -/
theorem finiteJacobiGreenOperator_eigenspace_finrank_le_one (γ : ℕ → ℂ) {N : ℕ} (hN : 0 < N)
    (hDisk : ∀ k, k+1 < N → ‖γ k‖ < 1) {a : ℝ} (ha : a ≠ 0) :
    Module.finrank ℝ (Module.End.eigenspace (finiteJacobiGreenOperator γ hN).toLinearMap a) ≤ 1 := by
  let z := a⁻¹
  let P := finiteJacobiDiracPath γ N
  let H := finiteJacobiCanonicalReal γ N z
  have hz : z ≠ 0 := inv_ne_zero ha
  have hX := measurable_finiteJacobiDiracPath_x γ N
  have hY := measurable_finiteJacobiDiracPath_y γ N
  have hK := integrable_finiteJacobiDiracPath_kernel_sq γ hN
  have hPos (t : ℝ) (_ : t ∈ Ico (0:ℝ) 1) := finiteJacobiDiracPath_y_pos γ hN hDisk t
  have hR := memLp_finiteJacobiDiracPath_greenVector γ hN true
  have hL := memLp_finiteJacobiDiracPath_greenVector γ hN false
  have hAC := absolutelyContinuousOnInterval_finiteJacobiCanonicalReal γ hN hDisk z
  have hD : ∀ᵐ t ∂volume, t ∈ Ioo (0:ℝ) 1 → HasDerivAt H (diracCanonicalRHS P z t (H t)) t := by
    simpa only [H,P,diracCanonicalRHS, smul_neg, neg_smul] using ae_hasDerivAt_finiteJacobiCanonicalReal γ hN hDisk z
  have h0 := finiteJacobiCanonicalReal_zero γ N z
  have hMem := memLp_finiteJacobiCanonicalRealFrame γ hN hDisk z
  have hNe := finiteJacobiCanonicalRealFrame_toLp_ne_zero γ hN hDisk z
  obtain ⟨C,hC⟩ := exists_finiteJacobiDiracPath_canonicalRHS_bound γ hN z
  have hh := diracResolventOperator_eigenspace_finrank_le_one_of_solution P hX hY hK hPos hR hL hz
    H hAC hD h0 hMem hNe (Filter.Eventually.of_forall fun t _ => hC t)
  change Module.finrank ℝ (Module.End.eigenspace (finiteJacobiGreenOperator γ hN).toLinearMap (a⁻¹)⁻¹) ≤ 1 at hh
  rwa [inv_inv] at hh

/-- Exact finite characteristic-polynomial normalization through the
real resolvent. The spectral match and multiplicity are checked. -/
theorem centredQ_eq_finiteJacobiDiracResolventSecular_checked {N : ℕ} (hN : 0 < N)
    (θ : Angles N) (hθ : Function.Injective fun j => unitPoint (θ j))
    (hAtOne : ∀ j, unitPoint (θ j) ≠ 1) (w : Fin N → ℝ) (hw : ∀ j, 0 < w j) :
    let γ := modifiedVerblunsky (finiteVerblunsky (fun j => unitPoint (θ j)) w)
    centredQ θ = diracResolventSecular (finiteJacobiDiracPath γ N)
      (measurable_finiteJacobiDiracPath_x γ N) (measurable_finiteJacobiDiracPath_y γ N)
      (integrable_finiteJacobiDiracPath_kernel_sq γ hN) := by
  intro γ
  have hDisk : ∀ k, k+1 < N → ‖γ k‖ < 1 := by
    intro k hk
    dsimp [γ]
    rw [norm_modifiedVerblunsky]
    exact norm_finiteVerblunsky_lt_one (fun j => norm_unitPoint (θ j)) hθ hw hk
  exact (funext (finiteJacobiSecular_eq_centredQ hN θ hθ hAtOne w hw)).symm.trans
    (finiteJacobiSecular_eq_diracResolventSecular hN θ hθ hAtOne w hw
      (integrable_finiteJacobiDiracPath_kernel_sq γ hN)
      (fun _ hz => finiteJacobiSecular_zero_iff_greenEigenvalue γ hN hDisk hz)
      (fun _ ha => finiteJacobiGreenOperator_eigenspace_finrank_le_one γ hN hDisk ha))

end SineBetaMom

end
