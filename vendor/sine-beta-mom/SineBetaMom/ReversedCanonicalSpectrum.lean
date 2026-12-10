module

public import SineBetaMom.ReversedCanonicalFrameL2
public import SineBetaMom.DiracGreenLeftKernel
public import SineBetaMom.DiracGreenLeftPowerPrimitive
public import SineBetaMom.JacobiGreenReferenceSpectrum

@[expose] public section

open Filter MeasureTheory Matrix Set
open scoped Matrix.Norms.Frobenius Topology

namespace SineBetaMom

/-- On an upward path with the source power envelopes, the real spectrum
of the left-singular Green inverse is exactly the terminal phase level set.
The inverse parameter, original normalization and integer translates are
all explicit. -/
theorem reversedCanonicalGlobalPhase_realZero_iff {P : DiracPath} {a η C : ℝ}
    (ha : 0 ≤ a) (hC : 0 < C) (hη : 0 ≤ η) (hη₄ : 4*η < 1)
    (hxM : Measurable P.x) (hyM : Measurable P.y)
    (hx : ContinuousOn P.x (Ioc (0:ℝ) 1)) (hy : ContinuousOn P.y (Ioc (0:ℝ) 1))
    (hLower : ∀ t ∈ Ioc (0:ℝ) 1, C⁻¹*t^(-a+η) ≤ P.y t)
    (hUpper : ∀ t ∈ Ioc (0:ℝ) 1, P.y t ≤ C*t^(-a-η))
    (hX : ∀ t ∈ Ioc (0:ℝ) 1, |P.x t| ≤ C*t^(-a-η))
    (hA : IntervalIntegrable (reversedDiracWeightedCoefficient P a) volume 0 1)
    (hx₁ : P.x 1 = 0) (hy₁ : P.y 1 = 1) (z : ℝ) :
    let hη₃ : 3*η < 1 := by linarith
    let hK := integrable_diracResolventKernel_sq_of_leftPower hC ha hη hη₄ hxM hyM
      (fun t ht => hLower t (Ioo_subset_Ioc_self ht)) (fun t ht => hUpper t (Ioo_subset_Ioc_self ht))
      (fun t ht => hX t (Ioo_subset_Ioc_self ht))
    diracResolventSecular P hxM hyM hK (z : ℂ) = 0 ↔
      ∃ j : ℤ, reversedCanonicalGlobalPhase ha hC hη hη₃ hx hy hLower hUpper hX hA (z,1) =
        cjTerminalPhase P.endpoint + 2 * Real.pi * (j : ℝ) := by
  intro hη₃ hK
  rw [diracResolventSecular_real_zero_iff,
    ← reversedCanonicalGlobalPhase_terminal_zero_iff ha hC hη hη₃ hx hy hLower hUpper hX hA hx₁ hy₁]
  let G := reversedDiracWeightedGlobalSolution ha zero_le_one hA z
  let H := reversedDiracGlobalSolution ha hA z
  have hEq := reversedDiracWeightedGlobalSolution_eq ha zero_le_one hA z
  obtain ⟨hH0,hHAC,hHD⟩ := reversedDiracGlobalSolution_spec ha zero_le_one hA z
  change H 0 = diracLeftBoundary at hH0
  have hPos (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) : 0 < P.y t :=
    (mul_pos (inv_pos.mpr hC) (Real.rpow_pos_of_pos ht.1 _)).trans_le (hLower t ht)
  have hPos' (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < P.y t := hPos t (Ioo_subset_Ioc_self ht)
  have hl (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) := hLower t (Ioo_subset_Ioc_self ht)
  have hu (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) := hUpper t (Ioo_subset_Ioc_self ht)
  have hxx (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) := hX t (Ioo_subset_Ioc_self ht)
  have hp : -1 < a-η := by linarith
  have hLeft := memLp_diracGreenVector_left_of_leftPower hC hp hxM hyM hl
  have hRight (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :=
    memLp_diracGreenVector_right_on_of_leftPower hC ha hη ht hxM hyM hl hu hxx
  have hHLocal (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : AbsolutelyContinuousOnInterval H t 1 := by
    apply hHAC.mono
    rw [uIcc_of_le ht.2.le, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_left ht.1.le
  have hHlim : Tendsto H (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 diracLeftBoundary) := by
    have hHC := hHAC.continuousOn
    rw [uIcc_of_le zero_le_one] at hHC
    have h := (hHC 0 ⟨le_rfl,zero_le_one⟩).mono Ioo_subset_Icc_self
    exact hH0 ▸ h.tendsto
  have hNonzero (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : H t ≠ 0 :=
    reversedDiracUnscale_ne_zero ha hx hy hPos hA z hEq (Ioo_subset_Ioc_self ht)
  have hBound (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      ∃ R : ℝ, ∀ᵐ s ∂volume, s ∈ Icc t 1 →
        ∀ v : Fin 2 → ℝ, ‖diracCanonicalRHS P z s v‖ ≤ R*‖v‖ := by
    have hSub : Icc t 1 ⊆ Ioc (0 : ℝ) 1 := fun s hs => ⟨ht.1.trans_le hs.1,hs.2⟩
    obtain ⟨R,hR⟩ := exists_diracCanonicalRHS_bound_of_continuousOn P isCompact_Icc
      (hx.mono hSub) (hy.mono hSub) (fun s hs => hPos s (hSub hs)) z
    exact ⟨R,Eventually.of_forall hR⟩
  have hMixed (f : DiracHilbertSpace) : Tendsto (fun t => H t 1 * diracGreenPrimitive P f t 0)
      (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 0) := by
    let M := (|z| *((C+C^2)/2*‖G‖)/(a-2*η+1))
    have hDen : 0 < a-2*η+1 := by linarith
    have hM : 0 ≤ M := by dsimp [M]; positivity
    apply tendsto_diracGreenPrimitive_mixed_of_leftPower hC ha hη hη₄ hxM hyM hl hu hxx hM _ f
    intro t ht
    have h := abs_reversedDiracUnscale_second_le ha hC hη hη₃ hLower hX hA z hEq (Ioo_subset_Ioc_self ht)
    simpa only [H, reversedDiracGlobalSolution, M, G, show a+1-2*η = a-2*η+1 by ring] using h
  constructor
  · rintro ⟨hz,hE⟩
    exact dirac_boundary_zero_of_leftSingular_hasEigenvalue P hxM hyM hK hPos' hLeft hRight hz hE H
      hNonzero hHLocal hHD hHlim hMixed hBound
  · intro hTerm
    have hz : z ≠ 0 := by
      intro hz
      subst z
      have hG0 : reversedDiracWeightedGlobalSolution ha zero_le_one hA 0 = ContinuousMap.const _ (1,0) := by
        simpa only [zero_smul,add_zero] using reversedDiracWeightedGlobalSolution_eq ha zero_le_one hA 0
      have h01 : reversedDiracGlobalSolution ha hA 0 1 = diracLeftBoundary := by
        unfold reversedDiracGlobalSolution
        rw [hG0]
        ext i
        fin_cases i <;> simp [reversedDiracUnscale,reversedCanonicalExtend,diracLeftBoundary]
      rw [h01,diracBoundary_pairing_eq_one] at hTerm
      exact one_ne_zero hTerm
    have hLp := memLp_reversedDiracGlobalSolution_frameCoordinates ha hC hη hη₃ hxM hyM hx hy hLower hUpper hX hA z
    exact ⟨hz, Module.End.hasEigenvalue_of_hasEigenvector
      (diracResolventOperator_hasEigenvector_of_leftSingular_boundarySolution P hxM hyM hK hPos'
      hLeft hRight hz H hHLocal hHD hHlim hTerm hLp
      (reversedDiracGlobalSolution_frameCoordinates_toLp_ne_zero ha hx hy hPos hA z hLp))⟩

/-- The exact joint count observable comes from the same set of real
points. All compact windows of the continuous terminal phase have finite counts. -/
theorem reversedCanonicalGlobalPhase_levelSet_eq_spectrum {P : DiracPath} {a η C : ℝ}
    (ha : 0 ≤ a) (hC : 0 < C) (hη : 0 ≤ η) (hη₄ : 4*η < 1)
    (hxM : Measurable P.x) (hyM : Measurable P.y)
    (hx : ContinuousOn P.x (Ioc (0:ℝ) 1)) (hy : ContinuousOn P.y (Ioc (0:ℝ) 1))
    (hLower : ∀ t ∈ Ioc (0:ℝ) 1, C⁻¹*t^(-a+η) ≤ P.y t)
    (hUpper : ∀ t ∈ Ioc (0:ℝ) 1, P.y t ≤ C*t^(-a-η))
    (hX : ∀ t ∈ Ioc (0:ℝ) 1, |P.x t| ≤ C*t^(-a-η))
    (hA : IntervalIntegrable (reversedDiracWeightedCoefficient P a) volume 0 1)
    (hx₁ : P.x 1 = 0) (hy₁ : P.y 1 = 1) :
    let hη₃ : 3*η < 1 := by linarith
    let hK := integrable_diracResolventKernel_sq_of_leftPower hC ha hη hη₄ hxM hyM
      (fun t ht => hLower t (Ioo_subset_Ioc_self ht)) (fun t ht => hUpper t (Ioo_subset_Ioc_self ht))
      (fun t ht => hX t (Ioo_subset_Ioc_self ht))
    let points : Set ℝ := {z | ∃ j : ℤ,
      reversedCanonicalGlobalPhase ha hC hη hη₃ hx hy hLower hUpper hX hA (z,1) =
        cjTerminalPhase P.endpoint + 2 * Real.pi * (j : ℝ)}
    points = reciprocalSpectralPoints (diracResolventSpectrum P hxM hyM hK).intValue ∧
      ∀ R : ℝ, (points ∩ Icc (-R) R).Finite := by
  intro hη₃ hK points
  have hS := (hasSum_diracResolventSpectrum_intValue_sq P hxM hyM hK).summable
  have hEq : points = reciprocalSpectralPoints (diracResolventSpectrum P hxM hyM hK).intValue := by
    calc
      points = {z : ℝ | diracResolventSecular P hxM hyM hK (z : ℂ) = 0} := by
        ext z
        exact (reversedCanonicalGlobalPhase_realZero_iff ha hC hη hη₄ hxM hyM hx hy
          hLower hUpper hX hA hx₁ hy₁ z).symm
      _ = _ := normalizedReciprocalSecular_realZeroSet hS _
  exact ⟨hEq, fun R => hEq.symm ▸ locallyFinite_reciprocalSpectralPoints hS R⟩

end SineBetaMom

end
