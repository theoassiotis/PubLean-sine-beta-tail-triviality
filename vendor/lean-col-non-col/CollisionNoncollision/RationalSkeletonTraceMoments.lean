module

public import CollisionNoncollision.StrongSemigroupGraphContinuityVersions
public import CollisionNoncollision.RationalMarkovShift
public import CollisionNoncollision.SeparatingCore

/-! Bounded first and second moments identify almost-sure state limits. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

noncomputable section

theorem ae_eq_const_of_bounded_moment_limits {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℕ → Ω → ℝ) (Y : Ω → ℝ)
    (hZ : ∀ n, AEStronglyMeasurable (Z n) P) {B c : ℝ} (_hB : 0 ≤ B)
    (hBound : ∀ n, ∀ᵐ ω ∂P, ‖Z n ω‖ ≤ B)
    (hLim : ∀ᵐ ω ∂P, Tendsto (fun n => Z n ω) atTop (𝓝 (Y ω)))
    (hFirst : Tendsto (fun n => ∫ ω, Z n ω ∂P) atTop (𝓝 c))
    (hSecond : Tendsto (fun n => ∫ ω, (Z n ω) ^ 2 ∂P) atTop (𝓝 (c ^ 2))) :
    Y =ᵐ[P] fun _ => c := by
  have hYm : AEStronglyMeasurable Y P := aestronglyMeasurable_of_tendsto_ae atTop hZ hLim
  have hYB : ∀ᵐ ω ∂P, ‖Y ω‖ ≤ B := by
    filter_upwards [hLim, ae_all_iff.mpr hBound] with ω hω hb
    exact le_of_tendsto hω.norm (Eventually.of_forall hb)
  have hYInt : Integrable Y P := Integrable.of_bound hYm B hYB
  have hBound2 (n : ℕ) : ∀ᵐ ω ∂P, ‖(Z n ω) ^ 2‖ ≤ B ^ 2 := by
    filter_upwards [hBound n] with ω hω
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hω 2
  have hYB2 : ∀ᵐ ω ∂P, ‖(Y ω) ^ 2‖ ≤ B ^ 2 := by
    filter_upwards [hYB] with ω hω
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hω 2
  have hYInt2 : Integrable (fun ω => (Y ω) ^ 2) P := Integrable.of_bound (hYm.pow 2) (B ^ 2) hYB2
  have h1 := tendsto_integral_of_dominated_convergence (fun _ => B) hZ (integrable_const B) hBound hLim
  have h2 := tendsto_integral_of_dominated_convergence (fun _ => B ^ 2)
    (fun n => (hZ n).pow 2) (integrable_const (B ^ 2)) hBound2
    (hLim.mono fun ω hω => hω.pow 2)
  have hFirstEq : (∫ ω, Y ω ∂P) = c := tendsto_nhds_unique h1 hFirst
  have hSecondEq : (∫ ω, (Y ω) ^ 2 ∂P) = c ^ 2 := tendsto_nhds_unique h2 hSecond
  have hAlgebra : (fun ω => (Y ω - c) ^ 2) =
      (fun ω => (Y ω) ^ 2 - (2 * c) * Y ω + c ^ 2) := by funext ω; ring
  have hVarInt : Integrable (fun ω => (Y ω - c) ^ 2) P := by
    rw [hAlgebra]
    exact (hYInt2.sub (hYInt.const_mul (2 * c))).add (integrable_const (c ^ 2))
  have hVar : (∫ ω, (Y ω - c) ^ 2 ∂P) = 0 := by
    have hAdd : (∫ ω, (Y ω) ^ 2 - (2 * c) * Y ω + c ^ 2 ∂P) =
        (∫ ω, (Y ω) ^ 2 - (2 * c) * Y ω ∂P) + (∫ _ : Ω, c ^ 2 ∂P) := by
      convert integral_add (hYInt2.sub (hYInt.const_mul (2 * c))) (integrable_const (c ^ 2)) using 1
    have hSub : (∫ ω, (Y ω) ^ 2 - (2 * c) * Y ω ∂P) =
        (∫ ω, (Y ω) ^ 2 ∂P) - (∫ ω, (2 * c) * Y ω ∂P) := by
      convert integral_sub hYInt2 (hYInt.const_mul (2 * c)) using 1
    rw [hAlgebra, hAdd, hSub, integral_const_mul, hFirstEq, hSecondEq]
    simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    ring
  have hz := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun ω => sq_nonneg (Y ω - c)) hVarInt).mp hVar
  filter_upwards [hz] with ω hω
  change (Y ω - c) ^ 2 = 0 at hω
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hω)

/-- Subsequence first and second moments for each countably many bounded
continuous separating tests identify any almost-sure state limit. The limit
map itself need not be assumed measurable. -/
theorem ae_stateLimit_eq_of_bounded_separating_moments {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → Configuration)
    (hX : ∀ n, Measurable (X n)) (Y : Ω → Configuration) (θ : Configuration)
    (hLim : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω)))
    {ι : Type*} [Countable ι] (g : ι → Configuration → ℝ)
    (hg : ∀ i, Continuous (g i)) (B : ι → ℝ) (hB : ∀ i, 0 ≤ B i)
    (hgB : ∀ i η, ‖g i η‖ ≤ B i)
    (hSep : ∀ η ζ : Configuration, η ≠ ζ → ∃ i, g i η ≠ g i ζ)
    (hMom : ∀ i, ∃ ns : ℕ → ℕ, StrictMono ns ∧
      Tendsto (fun n => ∫ ω, g i (X (ns n) ω) ∂P) atTop (𝓝 (g i θ)) ∧
      Tendsto (fun n => ∫ ω, (g i (X (ns n) ω)) ^ 2 ∂P) atTop (𝓝 ((g i θ) ^ 2))) :
    Y =ᵐ[P] fun _ => θ := by
  have hAll (i : ι) : (fun ω => g i (Y ω)) =ᵐ[P] fun _ => g i θ := by
    obtain ⟨ns, hns, hFirst, hSecond⟩ := hMom i
    apply ae_eq_const_of_bounded_moment_limits P (fun n ω => g i (X (ns n) ω))
      (fun ω => g i (Y ω)) (fun n => ((hg i).measurable.comp (hX (ns n))).aestronglyMeasurable)
      (hB i) (fun n => Eventually.of_forall fun ω => hgB i (X (ns n) ω))
      (hLim.mono fun ω hω => ((hg i).continuousAt.tendsto.comp hω).comp hns.tendsto_atTop)
      hFirst hSecond
  filter_upwards [ae_all_iff.mpr hAll] with ω hω
  by_contra hn
  obtain ⟨i, hi⟩ := hSep (Y ω) θ hn
  exact hi (hω i)

end

end CollisionNoncollision

end
