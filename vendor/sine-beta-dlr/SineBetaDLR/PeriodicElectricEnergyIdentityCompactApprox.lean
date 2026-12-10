module

public import SineBetaDLR.TestPairingApproximation

@[expose] public section

open Filter Function MeasureTheory Set
open scoped Topology ContDiff

namespace SineBetaDLR

noncomputable section

/-- A smooth compact weight localizes a smooth approximation. Uniform bounds
and convergence are required only on the topological support of the weight. -/
theorem smoothTestApproximation_mul_of_localBounds {w H : Plane → ℝ}
    {D : Plane → Plane →L[ℝ] ℝ} {f : ℕ → Plane → ℝ}
    (hw : ContDiff ℝ ∞ w) (hSupport : HasCompactSupport w)
    (hSmooth : ∀ n X, X ∈ tsupport w → ContDiffAt ℝ ∞ (f n) X)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hValue : ∀ n X, X ∈ tsupport w → ‖f n X‖ ≤ A)
    (hDerivative : ∀ n X, X ∈ tsupport w → ‖fderiv ℝ (f n) X‖ ≤ B)
    (hLimit : ∀ X, X ∈ tsupport w → Tendsto (fun n => f n X) atTop (𝓝 (H X)))
    (hLimitDerivative : ∀ᵐ X ∂(volume : Measure Plane), X ∈ tsupport w →
      Tendsto (fun n => fderiv ℝ (f n) X) atTop (𝓝 (D X))) :
    Nonempty (SmoothTestApproximation (fun X => w X * H X)
      (fun X => w X • D X + H X • fderiv ℝ w X)) := by
  obtain ⟨R, _, hRadius⟩ := hSupport.isBounded.subset_closedBall_lt (0 : ℝ) (0 : Plane)
  obtain ⟨W, hW⟩ := hw.continuous.bounded_above_of_compact_support hSupport
  obtain ⟨W', hW'⟩ := (hw.continuous_fderiv (by norm_num)).bounded_above_of_compact_support
    (hSupport.fderiv ℝ)
  have hW0 : 0 ≤ W := (norm_nonneg (w 0)).trans (hW 0)
  have hW'0 : 0 ≤ W' := (norm_nonneg (fderiv ℝ w 0)).trans (hW' 0)
  let g (n : ℕ) (X : Plane) := w X * f n X
  have hOff {X : Plane} (hX : X ∉ tsupport w) (n : ℕ) :
      g n =ᶠ[𝓝 X] (fun _ => (0 : ℝ)) := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hX] with Y hY
    simp [g, show w Y = 0 from hY]
  have hZero {X : Plane} (hX : X ∉ tsupport w) : w X = 0 :=
    (notMem_tsupport_iff_eventuallyEq.mp hX).eq_of_nhds
  have hGSmooth (n : ℕ) : ContDiff ℝ ∞ (g n) := by
    apply contDiff_iff_contDiffAt.mpr
    intro X
    by_cases hX : X ∈ tsupport w
    · exact (hw.contDiffAt (x := X)).mul (hSmooth n X hX)
    · exact contDiffAt_const.congr_of_eventuallyEq (hOff hX n)
  have hGD (n : ℕ) (X : Plane) :
      fderiv ℝ (g n) X = w X • fderiv ℝ (f n) X + f n X • fderiv ℝ w X := by
    by_cases hX : X ∈ tsupport w
    · exact fderiv_fun_mul (hw.differentiable (by norm_num) X)
        ((hSmooth n X hX).differentiableAt (by norm_num))
    · have hgD : fderiv ℝ (g n) X = 0 :=
        fderiv_of_notMem_tsupport ℝ (notMem_tsupport_iff_eventuallyEq.mpr (hOff hX n))
      simp [hgD, hZero hX, fderiv_of_notMem_tsupport ℝ hX]
  refine ⟨⟨g, R, W * A, W * B + A * W', hGSmooth, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro n X hX
    change w X * f n X = 0
    rw [hZero (fun h => hX (hRadius h)), zero_mul]
  · intro X hX
    have hOut : X ∉ tsupport w := fun h => hX (hRadius h)
    simp [hZero hOut, fderiv_of_notMem_tsupport ℝ hOut]
  · intro n X
    by_cases hX : X ∈ tsupport w
    · exact (norm_mul _ _).trans_le (mul_le_mul (hW X) (hValue n X hX) (norm_nonneg _) hW0)
    · simp [g, hZero hX, mul_nonneg hW0 hA]
  · intro n X
    rw [hGD]
    by_cases hX : X ∈ tsupport w
    · refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul]
      exact add_le_add (mul_le_mul (hW X) (hDerivative n X hX) (norm_nonneg _) hW0)
        (mul_le_mul (hValue n X hX) (hW' X) (norm_nonneg _) hA)
    · simp [hZero hX, fderiv_of_notMem_tsupport ℝ hX,
        add_nonneg (mul_nonneg hW0 hB) (mul_nonneg hA hW'0)]
  · intro X
    by_cases hX : X ∈ tsupport w
    · exact tendsto_const_nhds.mul (hLimit X hX)
    · simpa only [g, hZero hX, zero_mul] using (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  · filter_upwards [hLimitDerivative] with X hX
    simp only [hGD]
    by_cases hMem : X ∈ tsupport w
    · exact (tendsto_const_nhds.smul (hX hMem)).add ((hLimit X hMem).smul tendsto_const_nhds)
    · simp [hZero hMem, fderiv_of_notMem_tsupport ℝ hMem]

end

end SineBetaDLR

end
