module

public import SineBetaTailTriviality.ParticleEnergyMeasurable
public import SineBetaTailTriviality.LocalizedTranslation
public import SineBetaTailTriviality.SymmetricCost
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal BigOperators Topology ContDiff

namespace SineBetaTailTriviality

open SineBetaDLR

/-- A bounded smooth function of one compactly supported linear particle statistic. -/
noncomputable def smoothCylinder (φ ψ : ℝ → ℝ) (γ : Configuration) : ℝ :=
  ψ (∫ x, φ x ∂γ.measure)

theorem measurable_smoothCylinder {φ ψ : ℝ → ℝ} (hφ : Continuous φ)
    (hc : HasCompactSupport φ) (hψ : Continuous ψ) : Measurable (smoothCylinder φ ψ) :=
  hψ.measurable.comp (Configuration.measurable_integral_test φ hφ hc)

private theorem statistic_add_ofTuple {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hc : HasCompactSupport φ) (η : Configuration) {n : ℕ} (x : Fin n → ℝ) :
    (∫ u, φ u ∂(η.add (Configuration.ofTuple x)).measure) =
      (∫ u, φ u ∂η.measure) + ∑ i, φ (x i) := by
  change (∫ u, φ u ∂(η.measure + (Configuration.ofTuple x).measure)) = _
  rw [integral_add_measure (hφ.integrable_of_hasCompactSupport hc)
    (hφ.integrable_of_hasCompactSupport hc), Configuration.integral_ofTuple]

private theorem exists_support_in_open_box {φ : ℝ → ℝ} (hc : HasCompactSupport φ) :
    ∃ r : ℝ, 0 < r ∧ Function.support φ ⊆ Ioo (-r) r := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hc.isBounded
  refine ⟨max 1 (C+1), zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro x hx
  have hh := hC x (subset_tsupport φ hx)
  rw [Real.norm_eq_abs] at hh
  obtain ⟨hlo, hhi⟩ := abs_le.mp hh
  have hr := le_max_right 1 (C+1)
  constructor <;> linarith

                                                                                                
theorem smoothLocal_smoothCylinder {φ ψ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hψ : ContDiff ℝ ∞ ψ)
    (hbound : Bornology.IsBounded (range ψ)) : SmoothLocal (smoothCylinder φ ψ) := by
  refine ⟨hbound.subset (by rintro _ ⟨γ, rfl⟩; exact mem_range_self _), ?_, ?_⟩
  · obtain ⟨r, hr, hsupport⟩ := exists_support_in_open_box hc
    refine ⟨r, hr, ?_⟩
    have hrestrict : @Measurable Configuration Configuration (regionSigma (Ioo (-r) r))
        Configuration.instMeasurableSpace (fun γ => γ.restrict (Ioo (-r) r) measurableSet_Ioo) := by
      rw [regionSigma_eq_comap measurableSet_Ioo]
      exact measurable_iff_comap_le.mpr le_rfl
    have he (γ : Configuration) : smoothCylinder φ ψ γ =
        smoothCylinder φ ψ (γ.restrict (Ioo (-r) r) measurableSet_Ioo) := by
      unfold smoothCylinder
      congr 1
      change (∫ u, φ u ∂γ.measure) = ∫ u in Ioo (-r) r, φ u ∂γ.measure
      rw [← integral_indicator measurableSet_Ioo, Set.indicator_eq_self.mpr hsupport]
    have hmeas := (measurable_smoothCylinder hφ.continuous hc hψ.continuous).comp hrestrict
    have heFun : smoothCylinder φ ψ = smoothCylinder φ ψ ∘
        (fun γ => γ.restrict (Ioo (-r) r) measurableSet_Ioo) := funext he
    rw [heFun]
    exact hmeas
  · intro s hs η hη n
    have he : (fun x : Fin n → ℝ => smoothCylinder φ ψ (η.add (Configuration.ofTuple x))) =
        fun x : Fin n → ℝ => ψ ((∫ u, φ u ∂η.measure) + ∑ i, φ (x i)) := by
      funext x
      exact congrArg ψ (statistic_add_ofTuple hφ.continuous hc η x)
    rw [he]
    apply ContDiff.contDiffOn
    apply hψ.comp
    apply ContDiff.add contDiff_const
    exact ContDiff.sum fun i _ => hφ.comp (contDiff_apply ℝ (fun _ : Fin n => ℝ) i)

/-- The particle derivative of a scalar cylinder, evaluated through the reset configuration. -/
theorem particleGradient_smoothCylinder {φ ψ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hψ : ContDiff ℝ ∞ ψ) (γ : Configuration) (x : ℝ) :
    particleGradient (smoothCylinder φ ψ) γ x =
      deriv ψ ((∫ u, φ u ∂(removeParticle γ x).measure) + φ x) * deriv φ x := by
  have he : (fun y => smoothCylinder φ ψ
      ((removeParticle γ x).add (Configuration.ofTuple (fun _ : Fin 1 => y)))) =
      fun y => ψ ((∫ u, φ u ∂(removeParticle γ x).measure) + φ y) := by
    funext y
    unfold smoothCylinder
    rw [statistic_add_ofTuple hφ.continuous hc]
    simp only [Fin.sum_univ_one]
  unfold particleGradient
  rw [he]
  exact (((hψ.differentiable (by simp)) _).hasDerivAt.comp x
    (((hφ.differentiable (by simp)) x).hasDerivAt.const_add _)).deriv

/-- A global derivative bound on the outer function controls every particle derivative. -/
theorem abs_particleGradient_smoothCylinder_le {φ ψ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hψ : ContDiff ℝ ∞ ψ) {M : ℝ}
    (hM : ∀ t, |deriv ψ t| ≤ M) (γ : Configuration) (x : ℝ) :
    |particleGradient (smoothCylinder φ ψ) γ x| ≤ M * |deriv φ x| := by
  rw [particleGradient_smoothCylinder hφ hc hψ, abs_mul]
  exact mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _)

/-- Compact smooth tests have square-integrable ordinary derivatives. -/
theorem integrable_sq_deriv_smooth_test {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) : Integrable (fun x => deriv φ x ^ 2) := by
  have hd : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
  have hs : HasCompactSupport (fun x => deriv φ x ^ 2) := by
    apply hc.deriv.mono'
    intro x hx
    apply subset_tsupport _
    intro h
    exact hx (by simp [h])
  exact (hd.pow 2).integrable_of_hasCompactSupport hs

/-- Unit intensity bounds the pre-energy of a bounded smooth scalar cylinder by its test
function's Dirichlet integral. -/
theorem preEnergy_smoothCylinder_le {P : PointProcess} (hP : UnitIntensity P)
    {φ ψ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hψ : ContDiff ℝ ∞ ψ) {M : ℝ} (hM : ∀ t, |deriv ψ t| ≤ M) :
    preEnergy P (smoothCylinder φ ψ) ≤
      (2 : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (M ^ 2) *
        ∫⁻ x, ENNReal.ofReal (deriv φ x ^ 2)) := by
  have hm : Measurable (fun x => ENNReal.ofReal (deriv φ x ^ 2)) :=
    ((hφ.continuous_deriv (by simp)).measurable.pow_const 2).ennreal_ofReal
  unfold preEnergy
  apply mul_le_mul_right
  calc
    _ ≤ ∫⁻ γ, ∫⁻ x, ENNReal.ofReal (M ^ 2) * ENNReal.ofReal (deriv φ x ^ 2)
        ∂γ.measure ∂(P : Measure Configuration) := by
      apply lintegral_mono
      intro γ
      apply lintegral_mono
      intro x
      change ENNReal.ofReal (|particleGradient (smoothCylinder φ ψ) γ x| ^ 2) ≤
        ENNReal.ofReal (M ^ 2) * ENNReal.ofReal (deriv φ x ^ 2)
      rw [← ENNReal.ofReal_mul (sq_nonneg M)]
      apply ENNReal.ofReal_le_ofReal
      have hh := pow_le_pow_left₀ (abs_nonneg _) (abs_particleGradient_smoothCylinder_le hφ hc hψ hM γ x) 2
      simpa only [mul_pow, sq_abs] using hh
    _ = ENNReal.ofReal (M ^ 2) * ∫⁻ x, ENNReal.ofReal (deriv φ x ^ 2) := by
      simp_rw [lintegral_const_mul _ hm]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rw [← Measure.lintegral_bind Configuration.measurable_measure.aemeasurable hm.aemeasurable]
      rw [← intensityMeasure, intensityMeasure_eq_volume_of_unitIntensity hP]

theorem preEnergy_smoothCylinder_lt_top {P : PointProcess} (hP : UnitIntensity P)
    {φ ψ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hψ : ContDiff ℝ ∞ ψ) {M : ℝ} (hM : ∀ t, |deriv ψ t| ≤ M) :
    preEnergy P (smoothCylinder φ ψ) < ⊤ := by
  have hi := integrable_sq_deriv_smooth_test hφ hc
  have hfin : (∫⁻ x, ENNReal.ofReal (deriv φ x ^ 2)) < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => sq_nonneg _)]
    exact ENNReal.ofReal_lt_top
  exact (preEnergy_smoothCylinder_le hP hφ hc hψ hM).trans_lt
    (ENNReal.mul_lt_top (by norm_num) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin))

/-- The bounded scalar cylinders belong to L² for every point process. -/
theorem memLp_smoothCylinder (P : PointProcess) {φ ψ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hψ : ContDiff ℝ ∞ ψ)
    (hbound : Bornology.IsBounded (range ψ)) : MemLp (smoothCylinder φ ψ) 2 (P : Measure Configuration) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbound
  apply MemLp.of_bound (measurable_smoothCylinder hφ.continuous hc hψ.continuous).aestronglyMeasurable C
  exact ae_of_all _ fun γ => hC _ (mem_range_self _)

                                                                                          
noncomputable def smoothCylinderCore {P : PointProcess} (hP : UnitIntensity P)
    (φ ψ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hψ : ContDiff ℝ ∞ ψ) (hbound : Bornology.IsBounded (range ψ))
    (M : ℝ) (hM : ∀ t, |deriv ψ t| ≤ M) : CoreFunction P where
  toFun := smoothCylinder φ ψ
  smoothLocal := smoothLocal_smoothCylinder hφ hc hψ hbound
  memL2 := memLp_smoothCylinder P hφ hc hψ hbound
  finiteEnergy := preEnergy_smoothCylinder_lt_top hP hφ hc hψ hM

end SineBetaTailTriviality
end
