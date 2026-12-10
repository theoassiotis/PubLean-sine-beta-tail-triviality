module

public import SineBetaDLR.VagueRootContinuity
public import SineBetaDLR.DilationLaws

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Classical ENNReal CompactlySupported

namespace SineBetaDLR.Configuration
noncomputable section

local instance instVagueTopologyDilation : TopologicalSpace Configuration := vagueTopology

/-- A compact test has a uniform dilation modulus, with its error multiplied
only by the configuration's mass in one fixed compact interval. -/
theorem exists_uniform_dilation_test_modulus (f : VagueTest) :
    ∃ R : ℝ, 0 < R ∧
      (∀ (a : ℝ), (1/2 : ℝ) ≤ a → ∀ x ∉ Icc (-R) R, f.val (a*x) = 0) ∧
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ (γ : Configuration) (a : ℝ) (ha : (1/2 : ℝ) ≤ a), |a-1| < δ →
          |(∫ x, f.val x ∂(γ.dilate a (by linarith : 0 < a)).measure) -
            ∫ x, f.val x ∂γ.measure| ≤ ε * (γ.measure (Icc (-R) R)).toReal := by
  obtain ⟨r, hr, hfr⟩ := f.property.2.isBounded.subset_closedBall_lt (0 : ℝ) (0 : ℝ)
  let K : Set ℝ := Icc (-(2*r)) (2*r)
  have hz (b : ℝ) (hb : (1/2 : ℝ) ≤ b) (x : ℝ) (hx : x ∉ K) : f.val (b*x) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hs
    have hnorm : |b*x| ≤ r := by
      simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hfr hs
    rw [abs_mul, abs_of_pos (by linarith : 0 < b)] at hnorm
    apply hx
    change -(2*r) ≤ x ∧ x ≤ 2*r
    have hxabs : |x| ≤ 2*r := by nlinarith [abs_nonneg x]
    exact abs_le.mp hxabs
  refine ⟨2*r,by positivity,hz,?_⟩
  intro ε hε
  have hu : UniformContinuous f.val :=
    CompactlySupportedContinuousMapClass.uniformContinuous (⟨⟨f.val,f.property.1⟩,f.property.2⟩ : ℝ →C_c ℝ)
  obtain ⟨d,hd,hdU⟩ := Metric.uniformContinuous_iff.mp hu ε hε
  refine ⟨d/(2*r+1),by positivity,?_⟩
  intro γ a ha hδ
  have ha' : 0 < a := by linarith
  have hK : IsCompact K := isCompact_Icc
  let : IsFiniteMeasure (γ.measure.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have hbound (x : ℝ) (hx : x ∈ K) : ‖f.val (a*x)-f.val x‖ ≤ ε := by
    apply le_of_lt
    have hxabs : |x| ≤ 2*r := abs_le.mpr hx
    have hsmall : |a-1| *(2*r+1) < d := (lt_div_iff₀ (by positivity : 0 < 2*r+1)).mp hδ
    have hdist : dist (a*x) x < d := by
      rw [Real.dist_eq, show a*x-x = (a-1)*x by ring, abs_mul]
      exact (mul_le_mul_of_nonneg_left (by linarith : |x| ≤ 2*r+1) (abs_nonneg _)).trans_lt hsmall
    simpa only [Real.dist_eq, Real.norm_eq_abs] using hdU hdist
  have hcomp : HasCompactSupport (fun x : ℝ => f.val (a*x)) :=
    f.property.2.comp_homeomorph (Homeomorph.mulLeft₀ a ha'.ne')
  have hi : Integrable (fun x : ℝ => f.val (a*x)) γ.measure :=
    (f.property.1.comp (continuous_const.mul continuous_id)).integrable_of_hasCompactSupport hcomp
  have hi₀ : Integrable f.val γ.measure := f.property.1.integrable_of_hasCompactSupport f.property.2
  have he₁ : (∫ x in K, f.val (a*x) ∂γ.measure) = ∫ x, f.val (a*x) ∂γ.measure :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (hz a ha)
  have he₀ : (∫ x in K, f.val x ∂γ.measure) = ∫ x, f.val x ∂γ.measure :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (by simpa only [one_mul] using hz 1 (by norm_num))
  rw [show (∫ x, f.val x ∂(γ.dilate a ha').measure) = ∫ x, f.val (a*x) ∂γ.measure from
    integral_map (by fun_prop) f.property.1.aestronglyMeasurable,
    ← he₁, ← he₀, ← integral_sub hi.integrableOn hi₀.integrableOn]
  have h := norm_integral_le_of_norm_le_const (μ := γ.measure.restrict K)
    ((ae_restrict_mem measurableSet_Icc).mono hbound)
  simpa only [Real.norm_eq_abs, Measure.real, Measure.restrict_apply_univ] using h

end
end SineBetaDLR.Configuration
end
