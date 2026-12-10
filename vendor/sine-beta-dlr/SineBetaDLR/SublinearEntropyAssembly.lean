module

public import SineBetaDLR.CircularRandomSectorMoment
public import SineBetaDLR.CandidateTripleEntropyMoment
public import SineBetaDLR.FiniteEnergyCountDiscrepancy
public import SineBetaDLR.BoundaryTripleEntropyMoment

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaDLR
noncomputable section

/-- The circular term in Proposition 7.3 is supplied by the checked
random-sector argument. Bounds for the candidate, dilation and boundary
moments can be passed directly on the same triple law. -/
theorem CanonicalDLR.tendsto_normalized_circularConditionalEntropy_of_moment_bounds
    {β : ℝ} {P : PointProcess} (hP : CanonicalDLR β P) (hI : UnitIntensity P)
    (hV : LogarithmicCircularCumulativeBound β)
    (r : ∀ L : ℝ, 0 < L → ℕ → Configuration)
    (hr : ∀ L hL j, r L hL j ∈ Configuration.fibre (box L) j)
    (n : ∀ L : ℝ, 0 < L → Configuration → ℕ)
    (hn : ∀ L hL, Measurable (n L hL))
    (hCount : ∀ L hL, ∀ᵐ γ ∂(P : Measure Configuration),
      n L hL (γ.restrict (box L)ᶜ (intervalWindow L hL).measurable.compl) = γ.count (box L))
    (A₁ A₃ A₄ : ℝ → ℝ)
    (hA₁ : Tendsto (fun L => A₁ L / L) atTop (𝓝 0))
    (hA₃ : Tendsto (fun L => A₃ L / L) atTop (𝓝 0))
    (hA₄ : Tendsto (fun L => A₄ L / L) atTop (𝓝 0))
    (hBounds : ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      let μ := circularReplacementTriple P β hL (r L hL) (hn L hL)
      0 ≤ A₁ L ∧ 0 ≤ A₃ L ∧ 0 ≤ A₄ L ∧
        (∫⁻ p, ENNReal.ofReal |neutralFibrePeriodicError L hL (n L hL p.1) p.2.1| ∂μ) ≤ ENNReal.ofReal (A₁ L) ∧
        (∫⁻ p, ENNReal.ofReal |neutralFibreWeightedStatistic L hL (n L hL p.1) p.2.1| ∂μ) ≤ ENNReal.ofReal (A₃ L) ∧
        (∫⁻ p, ENNReal.ofReal |boundaryPotential L hL (r L hL) (n L hL) p| ∂μ) ≤ ENNReal.ofReal (A₄ L)) :
    Tendsto (fun L : ℝ => if hL : 0 < L then
      (circularConditionalEntropy P β hL (r L hL) (n L hL)).toReal / L else 0)
      atTop (𝓝 0) := by
  let B := fun L : ℝ => if hL : 0 < L then
    (∫⁻ p, ENNReal.ofReal |neutralFibrePeriodicError L hL (n L hL p.1) p.2.2|
      ∂circularReplacementTriple P β hL (r L hL) (hn L hL)).toReal / L else 0
  have hB : Tendsto B atTop (𝓝 0) :=
    circularReplacementTriple_periodicError_moment_sublinear hP.1 hV hI r n hn hCount
  have hUpper : Tendsto (fun L => (β/2) * (A₁ L/L) + (β/2) * B L +
      β * (A₃ L/L) + β * (A₄ L/L)) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      ((((hA₁.const_mul (β/2)).add (hB.const_mul (β/2))).add (hA₃.const_mul β)).add (hA₄.const_mul β))
  apply squeeze_zero' ?_ ?_ hUpper
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    rw [dite_eq_left hL]
    positivity
  · filter_upwards [eventually_gt_atTop (0 : ℝ), hBounds] with L hL hLbound
    obtain ⟨h₁, h₃, h₄, hb₁, hb₃, hb₄⟩ := hLbound hL
    let M₂ : ℝ≥0∞ :=
      ∫⁻ p, ENNReal.ofReal |neutralFibrePeriodicError L hL (n L hL p.1) p.2.2|
        ∂circularReplacementTriple P β hL (r L hL) (hn L hL)
    have hM₂ : M₂ < ⊤ :=
      circularReplacementTriple_periodicError_moment_lt_top hP.1 hV hI hL
        (r L hL) (hn L hL) (hCount L hL)
    have hb₂ : M₂ ≤ ENNReal.ofReal M₂.toReal := (ENNReal.ofReal_toReal hM₂.ne).ge
    have he := (hP.circularConditionalEntropy_le_of_four_bounds hL (r L hL) (hr L hL)
      (hn L hL) (hCount L hL) (A₁ L) M₂.toReal (A₃ L) (A₄ L)
      h₁ ENNReal.toReal_nonneg h₃ h₄ hb₁ hb₂ hb₃ hb₄).2.2
    rw [dite_eq_left hL, show B L = M₂.toReal / L by simp only [B, dite_eq_left hL]; rfl]
    apply (div_le_div_of_nonneg_right he hL.le).trans_eq
    ring

/-- For an actual finite-energy DLR solution, the circular and affine terms
are proved sublinear. The two remaining assumptions concern the actual
candidate periodic term and compensated exterior difference. -/
theorem IsSolution.tendsto_normalized_circularConditionalEntropy_of_candidate_boundary
    {q β : ℝ} {P : PointProcess} (hP : IsSolution q β P) (hq : 1 ≤ q) (hq₂ : q < 2)
    (hV : LogarithmicCircularCumulativeBound β)
    (r : ∀ L : ℝ, 0 < L → ℕ → Configuration)
    (hr : ∀ L hL j, r L hL j ∈ Configuration.fibre (box L) j)
    (n : ∀ L : ℝ, 0 < L → Configuration → ℕ)
    (hn : ∀ L hL, Measurable (n L hL))
    (hCount : ∀ L hL, ∀ᵐ γ ∂(P : Measure Configuration),
      n L hL (γ.restrict (box L)ᶜ (intervalWindow L hL).measurable.compl) = γ.count (box L))
    (hCandidate : Tendsto (fun L : ℝ => if hL : 0 < L then
      (candidatePeriodicErrorFirstMoment P L hL).toReal / L else 0) atTop (𝓝 0))
    (B : ℝ → ℝ) (hB : Tendsto (fun L => B L / L) atTop (𝓝 0))
    (hBoundary : ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, 0 ≤ B L ∧
      (∫⁻ p, ENNReal.ofReal |boundaryPotential L hL (r L hL) (n L hL) p|
        ∂circularReplacementTriple P β hL (r L hL) (hn L hL)) ≤ ENNReal.ofReal (B L)) :
    Tendsto (fun L : ℝ => if hL : 0 < L then
      (circularConditionalEntropy P β hL (r L hL) (n L hL)).toReal / L else 0)
      atTop (𝓝 0) := by
  obtain ⟨hI, hLinear, hSub⟩ := hP.countDiscrepancies hq hq₂
  let hD := hP.2.2
  let A := fun L : ℝ => if hL : 0 < L then (candidatePeriodicErrorFirstMoment P L hL).toReal else 0
  let M := fun (L : ℝ) (hL : 0 < L) =>
    ∫⁻ p, ENNReal.ofReal |neutralFibreWeightedStatistic L hL (n L hL p.1) p.2.1|
      ∂circularReplacementTriple P β hL (r L hL) (hn L hL)
  let D := fun L : ℝ => if hL : 0 < L then (M L hL).toReal else 0
  have hA : Tendsto (fun L => A L / L) atTop (𝓝 0) := by
    apply hCandidate.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    simp only [A, dite_eq_left hL]
  have hDlim : Tendsto (fun L => D L / L) atTop (𝓝 0) := by
    apply (hD.circularReplacementTriple_weighted_moment_sublinear hP.1 hI hLinear hSub
      hD.ae_simple r hr n hn hCount).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    simp only [D, M, dite_eq_left hL]
  apply hD.tendsto_normalized_circularConditionalEntropy_of_moment_bounds hI hV r hr n hn hCount
    A D B hA hDlim hB
  filter_upwards [hBoundary] with L hb
  intro hL
  obtain ⟨hB₀, hBupper⟩ := hb hL
  have hfiniteA := hD.circularReplacementTriple_candidate_moment_lt_top hL (hr L hL) (hn L hL)
    (hCount L hL) hP.1 hI hLinear
  have hfiniteD := hD.circularReplacementTriple_weighted_moment_lt_top hL (hr L hL) (hn L hL)
    (hCount L hL) hP.1 hI hLinear hD.ae_simple
  refine ⟨by simp [A, hL], by simp [D, hL], hB₀, ?_, ?_, hBupper⟩
  · have he := hD.circularReplacementTriple_candidate_moment hL (hr L hL) (hn L hL)
      (hCount L hL)
    rw [he] at hfiniteA ⊢
    rw [show A L = (candidatePeriodicErrorFirstMoment P L hL).toReal by simp only [A, dite_eq_left hL],
      ENNReal.ofReal_toReal hfiniteA.ne]
  · rw [show D L = (M L hL).toReal by simp only [D, dite_eq_left hL], ENNReal.ofReal_toReal hfiniteD.ne]

/-- Once the compensated exterior moment is supplied, the checked circular,
candidate and affine estimates give the normalized entropy limit. The count
identity is the exterior version furnished by number rigidity. -/
theorem IsSolution.tendsto_normalized_circularConditionalEntropy_of_boundary
    {q β : ℝ} {P : PointProcess} (hP : IsSolution q β P) (hq : 1 ≤ q) (hq₂ : q < 2)
    (hV : LogarithmicCircularCumulativeBound β)
    (r : ∀ L : ℝ, 0 < L → ℕ → Configuration)
    (hr : ∀ L hL j, r L hL j ∈ Configuration.fibre (box L) j)
    (n : ∀ L : ℝ, 0 < L → Configuration → ℕ)
    (hn : ∀ L hL, Measurable (n L hL))
    (hCount : ∀ L hL, ∀ᵐ γ ∂(P : Measure Configuration),
      n L hL (γ.restrict (box L)ᶜ (intervalWindow L hL).measurable.compl) = γ.count (box L))
    (B : ℝ → ℝ) (hB : Tendsto (fun L => B L / L) atTop (𝓝 0))
    (hBoundary : ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, 0 ≤ B L ∧
      (∫⁻ p, ENNReal.ofReal |boundaryPotential L hL (r L hL) (n L hL) p|
        ∂circularReplacementTriple P β hL (r L hL) (hn L hL)) ≤ ENNReal.ofReal (B L)) :
    Tendsto (fun L : ℝ => if hL : 0 < L then
      (circularConditionalEntropy P β hL (r L hL) (n L hL)).toReal / L else 0)
      atTop (𝓝 0) := by
  obtain ⟨hI, hLinear, hSub⟩ := hP.countDiscrepancies hq hq₂
  exact hP.tendsto_normalized_circularConditionalEntropy_of_candidate_boundary hq hq₂ hV r hr n hn hCount
    (candidatePeriodicErrorFirstMoment_toReal_sublinear hP.1 hI hP.2.2.ae_simple hLinear hSub)
    B hB hBoundary

/-- Proposition 7.3 with the finite circular count estimates, a measurable
exterior count and the pathwise comparison from (45) supplied as inputs. -/
theorem IsSolution.tendsto_normalized_circularConditionalEntropy_of_side_domination
    {q β : ℝ} {P : PointProcess} (hP : IsSolution q β P) (hq : 1 ≤ q) (hq₂ : q < 2)
    (hV : LogarithmicCircularCumulativeBound β) (hCircular : LinearCircularArcCountBound β)
    (r : ∀ L : ℝ, 0 < L → ℕ → Configuration)
    (hr : ∀ L hL j, r L hL j ∈ Configuration.fibre (box L) j)
    (n : ∀ L : ℝ, 0 < L → Configuration → ℕ)
    (hn : ∀ L hL, Measurable (n L hL))
    (hCount : ∀ L hL, ∀ᵐ γ ∂(P : Measure Configuration),
      n L hL (γ.restrict (box L)ᶜ (intervalWindow L hL).measurable.compl) = γ.count (box L))
    (hPath : ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
      ∀ᵐ p ∂circularReplacementTriple P β hL (r L hL) (hn L hL),
        |boundaryPotential L hL (r L hL) (n L hL) p| ≤
          |boundarySideTail .left L (boundaryRecombinedPair p)| +
            |boundarySideTail .right L (boundaryRecombinedPair p)|) :
    Tendsto (fun L : ℝ => if hL : 0 < L then
      (circularConditionalEntropy P β hL (r L hL) (n L hL)).toReal / L else 0)
      atTop (𝓝 0) := by
  obtain ⟨hI, hLinear, hSub⟩ := hP.countDiscrepancies hq hq₂
  have hB := boundaryTailMomentSum_sublinear hP.2.2.1 hP.1 hI hLinear hSub hCircular
  apply hP.tendsto_normalized_circularConditionalEntropy_of_boundary hq hq₂ hV r hr n hn
    hCount (boundaryTailMomentSum P β) hB
  filter_upwards [hPath] with L hPathL hL
  exact ⟨boundaryTailMomentSum_nonneg P β L,
    hP.2.2.circularReplacementTriple_boundary_moment_le hP.1 hI hLinear hCircular hL
      (hr L hL) (hn L hL) (hCount L hL) (hPathL hL)⟩

end
end SineBetaDLR
end
