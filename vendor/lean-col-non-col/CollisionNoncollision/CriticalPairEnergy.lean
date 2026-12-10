module

public import CollisionNoncollision.CorrelationEnergyBounds
public import CollisionNoncollision.CriticalDerivativeBound
public import CollisionNoncollision.PairEnergy

/-! Application of (2.11) to the concrete logarithmic cutoff. The derivative
constants are independent of the gap scale and are pulled outside the two
correlation integrals. -/

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory Set Filter
open scoped Classical ContDiff ENNReal NNReal Topology

noncomputable section

/-- For the concrete cutoff, (2.11) is a uniform constant times the two
correlation profile integrals from (2.12) and (2.13). -/
theorem exists_criticalPairPreEnergy_bound {μ : Law} {ρ₂ : Tuple 2 → ℝ≥0}
    {ρ₃ : Tuple 3 → ℝ≥0} (hρ₂ : IsCorrelation μ 2 ρ₂) (hρ₃ : IsCorrelation μ 3 ρ₃)
    {m r R : ℝ} (hmr : m < r) (hrR : r < R) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 4 →
      preEnergy μ (criticalPairCutoff m r ε) ≤
        B * (twoPointCorrelationEnergy R ε ρ₂ + threePointCorrelationEnergy R ε ρ₃) := by
  obtain ⟨C, _, hC⟩ := exists_outerPairCutoff_deriv_bound
  obtain ⟨K, hK, hKb⟩ := exists_criticalPairDerivative_bound hmr hrR
  let c := ENNReal.ofReal K
  refine ⟨ENNReal.ofReal ((1 / 2 : ℝ) * (2 * C) ^ 2) * c ^ 2, ?_, ?_⟩
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  intro ε hε hε4
  have hε1 : ε < 1 := by linarith
  let A (x y : ℝ) := if x ∈ window R ∧ y ∈ window R ∧ |x - y| < Real.sqrt ε then
    K * twoPointProfile ε |x - y| else 0
  have hAEq : (fun x y => ENNReal.ofReal (A x y)) =
      fun x y => c * correlationEnergyProfile R ε x y := by
    funext x y
    by_cases hs : x ∈ window R ∧ y ∈ window R ∧ |x - y| < Real.sqrt ε
    <;> simp [A, correlationEnergyProfile, hs, c, ENNReal.ofReal_mul hK.le]
  have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (A p.1 p.2)) := by
    change Measurable (fun p : ℝ × ℝ => (fun x y => ENNReal.ofReal (A x y)) p.1 p.2)
    rw [hAEq]
    exact measurable_const.mul (measurable_correlationEnergyProfile R ε)
  have hsp := contDiff_spatialWindowCutoff m r
  have hg := logarithmicCutoff_contDiff hε hε1
  have hKernel : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
      spatialWindowCutoff m r p.1 * spatialWindowCutoff m r p.2 *
      logarithmicCutoff ε (p.1 - p.2)) :=
    ((hsp.comp contDiff_fst).mul (hsp.comp contDiff_snd)).mul
      (hg.comp (contDiff_fst.sub contDiff_snd))
  have hbound := preEnergy_pairCutoff_le_correlations hρ₂ hρ₃
    (spatialCut := spatialWindowCutoff m r) (A := A)
    (fun _ hx => spatialWindowCutoff_zero hmr hx)
    (fun x => (spatialWindowCutoff_mem_Icc m r x).1)
    (fun x => (logarithmicCutoff_mem_Icc ε x).1) hKernel (logarithmicCutoff_even ε)
    (contDiff_outerPairCutoff.differentiable (by simp)) hC (hKb ε hε hε4) hm
  have h₂ :
      (∫⁻ u, pairEnergyIntegrand (fun x y => c * correlationEnergyProfile R ε x y) u *
        (ρ₂ u : ℝ≥0∞)) = c ^ 2 * twoPointCorrelationEnergy R ε ρ₂ := by
    simp only [pairEnergyIntegrand, mul_pow, mul_assoc, twoPointCorrelationEnergy]
    exact lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have h₃ :
      (∫⁻ u, tripleEnergyIntegrand (fun x y => c * correlationEnergyProfile R ε x y) u *
        (ρ₃ u : ℝ≥0∞)) = c ^ 2 * threePointCorrelationEnergy R ε ρ₃ := by
    unfold tripleEnergyIntegrand threePointCorrelationEnergy
    rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
    congr 1
    funext u
    ring
  rw [hAEq, h₂, h₃, ← mul_add, ← mul_assoc] at hbound
  exact hbound

/-- The global pre-energy convergence (2.15) under Assumption 1.1. -/
theorem criticalPairCutoff_preEnergy_tendsto_zero {μ : Law} (hμ : Assumption11 μ)
    {m r : ℝ} (hr : 0 < r) (hmr : m < r) :
    Tendsto (fun ε => preEnergy μ (criticalPairCutoff m r ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let R : ℝ := r + 1
  have hrR : r < R := by dsimp [R]; linarith
  obtain ⟨_, ρ₂, ρ₃, hρ₂, hρ₃, hlocal⟩ := hμ
  obtain ⟨C, α, hα, hlin, hdiam⟩ := hlocal (-R) R (by linarith)
  have hlin' : ∀ x ∈ window R, ∀ y ∈ window R, |x - y| ≤ 1 →
      (ρ₂ (pairTuple x y) : ℝ) ≤ max C 0 * |x - y| := by
    intro x hx y hy hxy
    exact (hlin x hx y hy hxy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  have hdiam' : ∀ x ∈ window R, ∀ y ∈ window R, ∀ z ∈ window R, diameter3 x y z ≤ 1 →
      (ρ₃ (tripleTuple x y z) : ℝ) ≤ max C 0 * diameter3 x y z ^ α := by
    intro x hx y hy z hz hxyz
    exact (hdiam x hx y hy z hz hxyz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg ((abs_nonneg _).trans (le_max_left _ _)) _))
  have h₂ := twoPointCorrelationEnergy_tendsto_zero (le_max_right C 0) hρ₂.1 hlin'
  have h₃ := threePointCorrelationEnergy_tendsto_zero (le_max_right C 0) hα hρ₃.1 hdiam'
  obtain ⟨B, hB, hEb⟩ := exists_criticalPairPreEnergy_bound hρ₂ hρ₃ hmr hrR
  have ht := ENNReal.Tendsto.const_mul (a := B) (h₂.add h₃) (Or.inr hB)
  simp only [zero_add, mul_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun _ => bot_le
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0 : ℝ) < 1 / 4 by norm_num)).filter_mono nhdsWithin_le_nhds]
    with ε hε hε4
  exact hEb ε hε hε4

/-- Proposition 2.3 for the localized collision set. -/
theorem localizedCollision_capacity_zero {μ : Law} (hμ : Assumption11 μ) (m : ℝ) :
    capacity μ (localizedCollision m) = 0 := by
  let r := max m 0 + 1
  have hr : 0 < r := by dsimp [r]; linarith [le_max_right m (0 : ℝ)]
  have hmr : m < r := by dsimp [r]; linarith [le_max_left m (0 : ℝ)]
  exact localizedCollision_capacity_zero_of_criticalPairEnergy hμ hr hmr
    (criticalPairCutoff_preEnergy_tendsto_zero hμ hr hmr)

/-- The analytic conclusion of Theorem 1.2 after the standard countable
subadditivity of the closed-form capacity is supplied. -/
theorem collision_capacity_zero_of_countable_subadditivity {μ : Law} (hμ : Assumption11 μ)
    (hsub : ∀ A : ℕ → Set Configuration, capacity μ (⋃ n, A n) ≤ ∑' n, capacity μ (A n)) :
    capacity μ collision = 0 := by
  rw [collision_eq_iUnion_localizedCollision]
  apply le_antisymm _ bot_le
  calc
    _ ≤ ∑' n : ℕ, capacity μ (localizedCollision ((n : ℝ) + 1)) := hsub _
    _ = 0 := by simp only [localizedCollision_capacity_zero hμ, tsum_zero]

end

end CollisionNoncollision

end
