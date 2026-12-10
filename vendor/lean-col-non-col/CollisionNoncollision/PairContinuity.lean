module

public import CollisionNoncollision.Configuration
public import CollisionNoncollision.FactorialChart
public import CollisionNoncollision.OrderedEnergyExpansion
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Vague-continuous finite cutoffs and pair tests on the multiplicity carrier.
The cutoff-measure continuity and finite-square integral arguments
use compactly supported continuous tests and product measures
on the full counting-measure carrier.
The finite cutoff here uses `withDensity` of the counting measure, so it retains
all multiplicities, including configurations that are not simple.
Continuity is with respect to the vague topology on configurations.
The finite cutoffs and pair tests below use the same counting measure
throughout the comparison. -/

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology CompactlySupported BoundedContinuousFunction

noncomputable section

/-- Weight the actual configuration counting measure by a compact cutoff. -/
def compactCutoffMeasure (χ : ℝ →C_c ℝ) (θ : Configuration) : FiniteMeasure ℝ := by
  refine ⟨θ.measure.withDensity (fun x => ENNReal.ofReal (χ x)), ?_⟩
  apply isFiniteMeasure_withDensity
  have hi : Integrable χ θ.measure := χ.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport
  have hb : (∫⁻ x, ENNReal.ofReal (χ x) ∂θ.measure) ≤ ∫⁻ x, ‖χ x‖ₑ ∂θ.measure := by
    apply lintegral_mono
    intro x
    dsimp only
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  exact (hb.trans_lt (hasFiniteIntegral_iff_enorm.mp hi.2)).ne

/-- The weighted finite measure integrates by multiplying the test by the cutoff. -/
theorem integral_compactCutoffMeasure (χ : ℝ →C_c ℝ) (hχ : ∀ x, 0 ≤ χ x)
    (θ : Configuration) (g : ℝ → ℝ) :
    (∫ x, g x ∂compactCutoffMeasure χ θ) = ∫ x, χ x * g x ∂θ.measure := by
  change (∫ x, g x ∂θ.measure.withDensity (fun x => ENNReal.ofReal (χ x))) = _
  have hm : Measurable (fun x : ℝ => ENNReal.ofReal (χ x)) := χ.continuous.measurable.ennreal_ofReal
  have hi := integral_withDensity_eq_integral_toReal_smul (μ := θ.measure) hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) g
  simpa only [ENNReal.toReal_ofReal (hχ _), smul_eq_mul] using hi

/-- Vague convergence controls the weak finite measure obtained from a fixed
compact nonnegative cutoff, including configurations with repeated points. -/
theorem continuous_compactCutoffMeasure (χ : ℝ →C_c ℝ) (hχ : ∀ x, 0 ≤ χ x) :
    Continuous (compactCutoffMeasure χ) := by
  apply FiniteMeasure.continuous_iff_forall_continuous_integral.mpr
  intro g
  simp_rw [integral_compactCutoffMeasure χ hχ]
  exact SineBetaDLR.Configuration.continuous_integral_test
    (fun x => χ x * g x) (χ.continuous.mul g.continuous) χ.hasCompactSupport.mul_right

/-- Weak continuity of a finite square measure against a bounded continuous
test. The proof treats the zero-mass configuration explicitly. -/
theorem continuous_finiteMeasureSquareTest (f : (ℝ × ℝ) →ᵇ ℝ) :
    Continuous (fun μ : FiniteMeasure ℝ => ∫ z, f z ∂μ.prod μ) := by
  apply continuous_iff_continuousAt.2
  intro μ
  by_cases hμ : μ = 0
  · subst μ
    have ht : Tendsto (fun ν : FiniteMeasure ℝ => ν.mass * ν.mass) (𝓝 0) (𝓝 0) := by
      simpa only [FiniteMeasure.zero_mass, zero_mul] using
        (FiniteMeasure.continuous_mass.continuousAt (x := (0 : FiniteMeasure ℝ))).tendsto.mul
          (FiniteMeasure.continuous_mass.continuousAt (x := (0 : FiniteMeasure ℝ))).tendsto
    have hProd : Tendsto (fun ν : FiniteMeasure ℝ => ν.prod ν) (𝓝 0) (𝓝 0) :=
      FiniteMeasure.tendsto_zero_of_tendsto_zero_mass
        (by simpa only [FiniteMeasure.mass_prod] using ht)
    exact (FiniteMeasure.continuous_integral_boundedContinuousFunction f).continuousAt.tendsto.comp
      (by simpa only [FiniteMeasure.zero_prod] using hProd)
  · have hN : Tendsto (fun ν : FiniteMeasure ℝ => ν.normalize) (𝓝 μ) (𝓝 μ.normalize) :=
      FiniteMeasure.tendsto_normalize_of_tendsto tendsto_id hμ
    have hp : Tendsto (fun ν : FiniteMeasure ℝ => (ν.normalize.prod ν.normalize).toFiniteMeasure)
        (𝓝 μ) (𝓝 (μ.normalize.prod μ.normalize).toFiniteMeasure) :=
      ProbabilityMeasure.toFiniteMeasure_continuous.continuousAt.tendsto.comp
        (ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hN.prodMk_nhds hN))
    have hInt := (FiniteMeasure.continuous_integral_boundedContinuousFunction f).continuousAt.tendsto.comp hp
    have hmass : Continuous (fun ν : FiniteMeasure ℝ => (ν.mass : ℝ) ^ 2) :=
      (NNReal.continuous_coe.comp FiniteMeasure.continuous_mass).pow 2
    have he (ν : FiniteMeasure ℝ) : (∫ z, f z ∂ν.prod ν) =
        (ν.mass : ℝ) ^ 2 * (∫ z, f z ∂(ν.normalize.prod ν.normalize).toFiniteMeasure) := by
      have hM : (ν : Measure ℝ) = ν.mass • (ν.normalize : Measure ℝ) :=
        congrArg (fun ρ : FiniteMeasure ℝ => (ρ : Measure ℝ)) ν.self_eq_mass_smul_normalize
      have hh : (ν.prod ν : Measure (ℝ × ℝ)) =
          (ν.mass ^ 2) • ((ν.normalize.prod ν.normalize).toFiniteMeasure : Measure (ℝ × ℝ)) := by
        rw [FiniteMeasure.toMeasure_prod, hM, Measure.prod_smul_right,
          Measure.prod_smul_left, smul_smul, pow_two]
        rfl
      rw [hh]
      change ∫ z, f z ∂((↑(ν.mass ^ 2) : ℝ≥0∞) •
        ((ν.normalize.prod ν.normalize).toFiniteMeasure : Measure (ℝ × ℝ))) = _
      simp only [integral_smul_measure, ENNReal.coe_toReal, NNReal.coe_pow, smul_eq_mul]
    simpa only [ContinuousAt, he, Function.comp_apply] using hmass.continuousAt.tendsto.mul hInt

/-- A compactly weighted continuous pair test against the full counting square
is vague-continuous. -/
theorem continuous_compactCutoffSquareTest (χ : ℝ →C_c ℝ) (hχ : ∀ x, 0 ≤ χ x)
    (f : (ℝ × ℝ) →ᵇ ℝ) :
    Continuous (fun θ : Configuration =>
      ∫ z, f z ∂(compactCutoffMeasure χ θ).prod (compactCutoffMeasure χ θ)) :=
  (continuous_finiteMeasureSquareTest f).comp (continuous_compactCutoffMeasure χ hχ)

/-- Product counting integral minus one copy of each labelled diagonal.
The diagonal has coefficient `χ(x)²`, as required by the product weighting. -/
def compactFactorialPairTest (χ : ℝ →C_c ℝ) (f : (ℝ × ℝ) →ᵇ ℝ)
    (θ : Configuration) : ℝ :=
  (∫ z, f z ∂(compactCutoffMeasure χ θ).prod (compactCutoffMeasure χ θ)) -
    ∫ x, χ x * χ x * f (x, x) ∂θ.measure

/-- The diagonal-corrected compact pair test is vague-continuous on the
full configuration carrier, including configurations with multiplicity. -/
theorem continuous_compactFactorialPairTest (χ : ℝ →C_c ℝ) (hχ : ∀ x, 0 ≤ χ x)
    (f : (ℝ × ℝ) →ᵇ ℝ) : Continuous (compactFactorialPairTest χ f) := by
  apply (continuous_compactCutoffSquareTest χ hχ f).sub
  exact SineBetaDLR.Configuration.continuous_integral_test
    (fun x => χ x * χ x * f (x, x))
    ((χ.continuous.mul χ.continuous).mul
      (f.continuous.comp (continuous_id.prodMk continuous_id)))
    ((χ.hasCompactSupport.mul_right).mul_right)

/-- In a finite labelled chart, the diagonal correction removes only equal
labels. Distinct labels at the same position remain in the ordered pair sum. -/
theorem compactFactorialPairTest_ofTuple {n : ℕ} (χ : ℝ →C_c ℝ)
    (hχ : ∀ x, 0 ≤ χ x) (f : (ℝ × ℝ) →ᵇ ℝ) (y : Fin n → ℝ) :
    compactFactorialPairTest χ f (SineBetaDLR.Configuration.ofTuple y) =
      ∑ p : Fin 2 ↪ Fin n, χ (y (p 0)) * χ (y (p 1)) * f (y (p 0), y (p 1)) := by
  classical
  let θ := SineBetaDLR.Configuration.ofTuple y
  let μ := compactCutoffMeasure χ θ
  have hInt : Integrable f ((μ : Measure ℝ).prod μ) := by
    exact f.integrable _
  have hSquare : (∫ z, f z ∂μ.prod μ) =
      ∑ i : Fin n, ∑ j : Fin n, χ (y i) * χ (y j) * f (y i, y j) := by
    change (∫ z, f z ∂((μ : Measure ℝ).prod μ)) = _
    rw [integral_prod _ hInt]
    change (∫ x, (∫ z, f (x, z) ∂compactCutoffMeasure χ θ) ∂compactCutoffMeasure χ θ) = _
    rw [integral_compactCutoffMeasure χ hχ]
    simp_rw [integral_compactCutoffMeasure χ hχ]
    change (∫ x, χ x * (∫ z, χ z * f (x, z) ∂θ.measure) ∂θ.measure) = _
    dsimp only [θ]
    simp_rw [SineBetaDLR.Configuration.integral_ofTuple, Finset.mul_sum, mul_assoc]
  have hsplit : (∑ i : Fin n, ∑ j : Fin n, χ (y i) * χ (y j) * f (y i, y j)) =
      (∑ i : Fin n, χ (y i) * χ (y i) * f (y i, y i)) +
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, χ (y i) * χ (y j) * f (y i, y j) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact (Finset.add_sum_erase Finset.univ
      (fun j => χ (y i) * χ (y j) * f (y i, y j)) (Finset.mem_univ i)).symm
  change (∫ z, f z ∂μ.prod μ) -
    (∫ x, χ x * χ x * f (x, x) ∂θ.measure) = _
  rw [hSquare]
  dsimp only [θ]
  rw [SineBetaDLR.Configuration.integral_ofTuple, hsplit,
    sum_pair_embeddings (fun i j : Fin n => χ (y i) * χ (y j) * f (y i, y j))]
  ring

/-- Exact factorial-integral identification in every finite labelled chart.
This confirms the diagonal subtraction for repeated positions. -/
theorem compactFactorialPairTest_eq_factorialIntegral_ofTuple {n : ℕ}
    (χ : ℝ →C_c ℝ) (hχ : ∀ x, 0 ≤ χ x) (f : (ℝ × ℝ) →ᵇ ℝ) (y : Tuple n) :
    compactFactorialPairTest χ f (SineBetaDLR.Configuration.ofTuple y) =
      ∫ z, χ (z 0) * χ (z 1) * f (z 0, z 1)
        ∂factorialMeasure (SineBetaDLR.Configuration.ofTuple y) 2 := by
  classical
  rw [compactFactorialPairTest_ofTuple χ hχ f y, factorialMeasure_ofTuple,
    Measure.sum_fintype, integral_finsetSum_measure
      (fun _ _ => integrable_dirac (by
        rw [Real.enorm_eq_ofReal_abs]
        exact ENNReal.ofReal_lt_top))]
  simp only [integral_dirac, Function.comp_apply]


/-- The compact diagonal-corrected pair test equals the genuine second
factorial integral on every locally finite configuration. -/
theorem compactFactorialPairTest_eq_factorialIntegral
    (χ : ℝ →C_c ℝ) (hχ : ∀ x, 0 ≤ χ x) (f : (ℝ × ℝ) →ᵇ ℝ) (θ : Configuration) :
    compactFactorialPairTest χ f θ =
      ∫ z, χ (z 0) * χ (z 1) * f (z 0, z 1) ∂factorialMeasure θ 2 := by
  classical
  let K := tsupport χ
  have hK : MeasurableSet K := (isClosed_tsupport χ).measurableSet
  let η := θ.restrict K hK
  have hzero (x : ℝ) (hx : x ∉ K) : χ x = 0 := by
    by_contra hn
    exact hx (subset_tsupport χ hn)
  have hweight : K.indicator (fun x => ENNReal.ofReal (χ x)) = fun x => ENNReal.ofReal (χ x) := by
    funext x
    by_cases hx : x ∈ K
    · exact indicator_of_mem hx _
    · simp [indicator_of_notMem hx, hzero x hx]
  have hcut : compactCutoffMeasure χ η = compactCutoffMeasure χ θ := by
    apply FiniteMeasure.toMeasure_injective
    change (θ.measure.restrict K).withDensity (fun x => ENNReal.ofReal (χ x)) = _
    rw [← withDensity_indicator hK, hweight]
    rfl
  have hdiag : (∫ x, χ x * χ x * f (x, x) ∂η.measure) =
      ∫ x, χ x * χ x * f (x, x) ∂θ.measure := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp [hzero x hx]
  have htest : compactFactorialPairTest χ f η = compactFactorialPairTest χ f θ := by
    unfold compactFactorialPairTest
    rw [hcut, hdiag]
  have hz : ∀ z : Tuple 2, z ∉ Set.pi univ (fun _ => K) →
      χ (z 0) * χ (z 1) * f (z 0, z 1) = 0 := by
    intro z hn
    by_cases h0 : z 0 ∈ K
    · by_cases h1 : z 1 ∈ K
      · exfalso
        apply hn
        intro i _
        fin_cases i
        · exact h0
        · exact h1
      · simp [hzero _ h1]
    · simp [hzero _ h0]
  have hfactor : (∫ z, χ (z 0) * χ (z 1) * f (z 0, z 1) ∂factorialMeasure η 2) =
      ∫ z, χ (z 0) * χ (z 1) * f (z 0, z 1) ∂factorialMeasure θ 2 := by
    rw [← factorialMeasure_restrict θ hK 2]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero hz
  have hη := θ.restrict_fibre hK χ.hasCompactSupport.isBounded
  obtain ⟨y, hy⟩ := SineBetaDLR.Configuration.exists_tuple_of_mem_fibre hK hη
  have hrepr : SineBetaDLR.Configuration.ofTuple (fun i => (y i : ℝ)) = η := hy
  rw [← htest, ← hfactor, ← hrepr]
  exact compactFactorialPairTest_eq_factorialIntegral_ofTuple χ hχ f _

/-- Compactly weighted bounded continuous second factorial tests are continuous
for the vague topology on the actual multiplicity carrier. -/
theorem continuous_compactFactorialIntegral
    (χ : ℝ →C_c ℝ) (hχ : ∀ x, 0 ≤ χ x) (f : (ℝ × ℝ) →ᵇ ℝ) :
    Continuous (fun θ : Configuration =>
      ∫ z, χ (z 0) * χ (z 1) * f (z 0, z 1) ∂factorialMeasure θ 2) := by
  have heq : (fun θ : Configuration =>
      ∫ z, χ (z 0) * χ (z 1) * f (z 0, z 1) ∂factorialMeasure θ 2) =
      compactFactorialPairTest χ f := by
    funext θ
    exact (compactFactorialPairTest_eq_factorialIntegral χ hχ f θ).symm
  rw [heq]
  exact continuous_compactFactorialPairTest χ hχ f

end
end CollisionNoncollision
