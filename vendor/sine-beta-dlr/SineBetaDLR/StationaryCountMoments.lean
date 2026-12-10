module

public import SineBetaDLR.FieldDensity

@[expose] public section

open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal Topology

namespace SineBetaDLR
namespace StationaryCountMoments
noncomputable section

/-- Dirichlet energy of the fixed radial bump with inner radius one and outer radius two. -/
def bumpDirichlet : ℝ := ∫ X : Plane, ‖fderiv ℝ (densityBump 2 (by norm_num)) X‖^2

theorem bumpDirichlet_nonneg : 0 ≤ bumpDirichlet := integral_nonneg fun _ => sq_nonneg _

/-- The compact support on which the local field energy is tested. -/
def testSupport (R : ℝ) : Set Plane := tsupport (densityTest 2 (by norm_num) R)

theorem testSupport_compact {R : ℝ} (hR : 0 < R) : IsCompact (testSupport R) :=
  densityTest_compact 2 (by norm_num) hR

/-- The support lies in the explicit radius-`2 R` disk. -/
theorem testSupport_subset_closedBall {R : ℝ} (hR : 0 < R) :
    testSupport R ⊆ Metric.closedBall (0 : Plane) (2*R) := by
  apply closure_minimal _ (isCompact_closedBall (0 : Plane) (2*R)).isClosed
  intro X hX
  by_contra hn
  have hnorm : 2*R < ‖X‖ := by
    simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hn
  apply hX
  apply (densityBump 2 (by norm_num)).zero_of_le_dist
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
  change 2 ≤ R⁻¹ * ‖X‖
  nlinarith [inv_pos.mpr hR, inv_mul_cancel₀ hR.ne']

theorem testSupport_subset_strip {R : ℝ} (hR : 0 < R) :
    testSupport R ⊆ strip (2*R) :=
  (testSupport_subset_closedBall hR).trans (closedBall_subset_strip le_rfl)

def localFieldMass (F : Plane → Plane) (R : ℝ) : ℝ≥0∞ :=
  ∫⁻ X in testSupport R, ENNReal.ofReal (‖F X‖^2)

/-- A fixed strip bound controls the compact test-support energy. -/
theorem localFieldMass_le_strip (F : Plane → Plane) {R : ℝ} (hR : 0 < R) :
    localFieldMass F R ≤ vacuumStripNorm F (2*R) :=
  lintegral_mono_set (testSupport_subset_strip hR)

/-- An explicit strictly positive local-count coefficient. -/
def countConstant (R : ℝ) : ℝ :=
  32 * R^2 + 2 * bumpDirichlet / (2*Real.pi)^2 + 1

theorem countConstant_pos (R : ℝ) : 0 < countConstant R := by
  dsimp [countConstant]
  positivity [bumpDirichlet_nonneg]

private theorem count_pairing_arithmetic {n A B p R c : ℝ}
    (hn : 0 ≤ n) (hR : 0 ≤ R) (hc : 0 < c)
    (hnA : n ≤ A) (hB : B ≤ 4*R) (hp : p = c*(A-B)) :
    n^2 ≤ 32*R^2 + 2*p^2/c^2 := by
  have hn' : n ≤ 4*R + |p|/c := by
    have hpa : p ≤ |p| := le_abs_self p
    apply (mul_le_mul_iff_of_pos_right hc).mp
    rw [add_mul, div_mul_cancel₀ _ hc.ne']
    nlinarith
  have hpos : 0 ≤ 4*R + |p|/c := by positivity
  have hs := (sq_le_sq₀ hn hpos).mpr hn'
  have hab : (4*R + |p|/c)^2 ≤ 2*(4*R)^2 + 2*(|p|/c)^2 := by
    nlinarith [sq_nonneg (4*R - |p|/c)]
  calc
    n^2 ≤ 2*(4*R)^2 + 2*(|p|/c)^2 := hs.trans hab
    _ = _ := by rw [div_pow, sq_abs]; ring

/-- The actual smeared divergence identity and a compact bump give a local
count-square bound by a bounded-support fixed-cutoff field energy. No
stationarity or selection hypothesis is used in this deterministic estimate. -/
theorem count_sq_le_localFieldMass {γ : Configuration} {F : Plane → Plane}
    {ε r : ℝ} (hε : 0 < ε) (hr : 0 ≤ r)
    (hD : SmearedDivergenceCompatible ε γ F)
    (hF : AEStronglyMeasurable F (volume : Measure Plane)) :
    ENNReal.ofReal ((γ.count (Icc (-r) r) : ℝ)^2) ≤
      ENNReal.ofReal (countConstant (r+ε)) * (1 + localFieldMass F (r+ε)) := by
  let R : ℝ := r+ε
  have hR : 0 < R := by dsimp [R]; linarith
  let φ : Plane → ℝ := densityTest 2 (by norm_num) R
  let p : ℝ := ∫ X, fderiv ℝ φ X (F X)
  let A : ℝ := ∫ x, smearedChargeTest ε φ x ∂γ.measure
  let B : ℝ := ∫ x : ℝ, φ (onAxis x)
  have htest := densityTest_contDiff 2 (by norm_num) R
  have hcompact := densityTest_compact 2 (by norm_num) hR
  have hcount : (γ.count (Icc (-r) r) : ℝ) ≤ A := by
    have hh := (integral_smeared_densityTest_count_bounds γ 2 (by norm_num) hR hε).1
    simpa [R, φ, A] using hh
  have hback : B ≤ 4*R := by
    dsimp [B, φ]
    rw [integral_densityTest_axis 2 (by norm_num) hR]
    have hh := (integral_densityBump_axis_bounds 2 (by norm_num)).2
    nlinarith
  have hpair : p = (2*Real.pi)*(A-B) := hD φ htest hcompact
  have harith : (γ.count (Icc (-r) r) : ℝ)^2 ≤ 32*R^2 + 2*p^2/(2*Real.pi)^2 :=
    count_pairing_arithmetic (by positivity) hR.le (by positivity) hcount hback hpair
  have hS := (testSupport_compact hR).measurableSet
  have hcs := sq_pairing_le_dirichlet_mul_field hS
    (htest.continuous_fderiv (by simp)).aestronglyMeasurable hF
  have hp : (∫ X in testSupport R, fderiv ℝ φ X (F X)) = p := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro X hX
    change fderiv ℝ φ X (F X) = 0
    rw [fderiv_of_notMem_tsupport ℝ hX]
    rfl
  change ENNReal.ofReal ((∫ X in testSupport R, fderiv ℝ φ X (F X))^2) ≤ _ at hcs
  rw [hp] at hcs
  have hgrad : (∫⁻ X in testSupport R, ENNReal.ofReal (‖fderiv ℝ φ X‖^2)) ≤
      ENNReal.ofReal bumpDirichlet := by
    calc
      _ ≤ ∫⁻ X, ENNReal.ofReal (‖fderiv ℝ φ X‖^2) :=
        lintegral_mono' Measure.restrict_le_self le_rfl
      _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal
          (integrable_sq_fderiv_densityTest 2 (by norm_num) hR) (ae_of_all _ fun _ => sq_nonneg _),
          integral_sq_fderiv_densityTest 2 (by norm_num) hR]
        rfl
  have henergy : ENNReal.ofReal (p^2) ≤ ENNReal.ofReal bumpDirichlet * localFieldMass F R :=
    hcs.trans (mul_le_mul_left hgrad _)
  by_cases ht : localFieldMass F R = ⊤
  · change _ ≤ ENNReal.ofReal (countConstant R) * (1 + localFieldMass F R)
    rw [ht, add_top, ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr (countConstant_pos R)))]
    exact le_top
  · have he := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ht) henergy
    rw [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal bumpDirichlet_nonneg] at he
    have hC := (countConstant_pos R).le
    have hh : (γ.count (Icc (-r) r) : ℝ)^2 ≤
        countConstant R * (1 + (localFieldMass F R).toReal) := by
      have hterm : 2*p^2/(2*Real.pi)^2 ≤
          (2*bumpDirichlet/(2*Real.pi)^2)*(localFieldMass F R).toReal := by
        apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num)) (sq_nonneg _)).trans
        exact le_of_eq (by ring)
      have hnon : 0 ≤ 2*bumpDirichlet/(2*Real.pi)^2 := by positivity [bumpDirichlet_nonneg]
      dsimp [countConstant]
      nlinarith [sq_nonneg R, ENNReal.toReal_nonneg (a := localFieldMass F R),
        mul_nonneg (sq_nonneg R) (ENNReal.toReal_nonneg (a := localFieldMass F R))]
    change _ ≤ ENNReal.ofReal (countConstant R) * (1 + localFieldMass F R)
    rw [← ENNReal.ofReal_toReal ht, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1) ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul hC]
    exact ENNReal.ofReal_le_ofReal hh

/-- The estimate applies to the actual truncated field of every compatible
locally-Lq original field, using the proved smeared divergence bridge. -/
theorem count_sq_le_truncatedField_mass {q ε r : ℝ} {γ : Configuration} {E : Plane → Plane}
    (hq : 1 ≤ q) (hq₂ : q < 2) (hε : 0 < ε) (hr : 0 ≤ r)
    (hL : LocallyLq q E) (hD : DivergenceCompatible γ E) :
    ENNReal.ofReal ((γ.count (Icc (-r) r) : ℝ)^2) ≤
      ENNReal.ofReal (countConstant (r+ε)) *
        (1 + localFieldMass (truncatedField γ E ε) (r+ε)) :=
  count_sq_le_localFieldMass hε hr (hD.truncated hL hq hq₂ hε)
    (hL.truncatedField (zero_lt_one.trans_le hq) hq₂).aestronglyMeasurable

/-- Every bounded Borel set contained in the central interval satisfies the
same deterministic estimate. -/
theorem count_sq_le_localFieldMass_of_subset {γ : Configuration} {F : Plane → Plane}
    {ε r : ℝ} (hε : 0 < ε) (hr : 0 ≤ r)
    (hD : SmearedDivergenceCompatible ε γ F)
    (hF : AEStronglyMeasurable F (volume : Measure Plane))
    {I : Set ℝ} (hI : MeasurableSet I) (hIb : Bornology.IsBounded I)
    (hIr : I ⊆ Icc (-r) r) :
    ENNReal.ofReal ((γ.count I : ℝ)^2) ≤
      ENNReal.ofReal (countConstant (r+ε)) * (1 + localFieldMass F (r+ε)) := by
  have hmono := measure_mono (μ := γ.measure) hIr
  rw [γ.measure_eq_count hI hIb,
    γ.measure_eq_count measurableSet_Icc (Metric.isBounded_Icc _ _)] at hmono
  have hn : (γ.count I : ℝ) ≤ (γ.count (Icc (-r) r) : ℝ) := by exact_mod_cast hmono
  apply (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hn 2)).trans
  exact count_sq_le_localFieldMass hε hr hD hF

section ExpectedMoments

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Integrating the actual deterministic bound over a probability coupling.
Neither stationarity nor a new field-space measurable structure is assumed. -/
theorem lintegral_count_sq_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    (γ : Ω → Configuration) (F : Ω → Plane → Plane)
    {ε r : ℝ} (hε : 0 < ε) (hr : 0 ≤ r)
    (hD : ∀ᵐ ω ∂μ, SmearedDivergenceCompatible ε (γ ω) (F ω))
    (hF : ∀ᵐ ω ∂μ, AEStronglyMeasurable (F ω) (volume : Measure Plane)) :
    (∫⁻ ω, ENNReal.ofReal (((γ ω).count (Icc (-r) r) : ℝ)^2) ∂μ) ≤
      ENNReal.ofReal (countConstant (r+ε)) *
        (1 + ∫⁻ ω, localFieldMass (F ω) (r+ε) ∂μ) := by
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (countConstant (r+ε)) *
        (1 + localFieldMass (F ω) (r+ε)) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hD, hF] with ω hDω hFω
      exact count_sq_le_localFieldMass hε hr hDω hFω
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const]
      simp

/-- Quantitative count second moment of the actual configuration marginal,
controlled by a fixed strip of the coupled smeared field. -/
theorem lintegral_configuration_count_sq_le_strip (μ : Measure Ω) [IsProbabilityMeasure μ]
    (γ : Ω → Configuration) (hγ : Measurable γ) (F : Ω → Plane → Plane)
    (P : PointProcess) (hLaw : μ.map γ = (P : Measure Configuration))
    {ε r : ℝ} (hε : 0 < ε) (hr : 0 ≤ r)
    (hD : ∀ᵐ ω ∂μ, SmearedDivergenceCompatible ε (γ ω) (F ω))
    (hF : ∀ᵐ ω ∂μ, AEStronglyMeasurable (F ω) (volume : Measure Plane)) :
    (∫⁻ η, ENNReal.ofReal ((η.count (Icc (-r) r) : ℝ)^2) ∂(P : Measure Configuration)) ≤
      ENNReal.ofReal (countConstant (r+ε)) *
        (1 + ∫⁻ ω, vacuumStripNorm (F ω) (2*(r+ε)) ∂μ) := by
  have hm : Measurable (fun η : Configuration => (η.count (Icc (-r) r) : ℝ)^2) :=
    ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
      (Configuration.measurable_count measurableSet_Icc)).pow_const 2
  rw [← hLaw, lintegral_map' hm.ennreal_ofReal.aemeasurable hγ.aemeasurable]
  apply (lintegral_count_sq_le μ γ F hε hr hD hF).trans
  have hi : (∫⁻ ω, localFieldMass (F ω) (r+ε) ∂μ) ≤
      ∫⁻ ω, vacuumStripNorm (F ω) (2*(r+ε)) ∂μ :=
    lintegral_mono (fun ω => localFieldMass_le_strip (F ω) (by linarith : 0 < r+ε))
  exact mul_le_mul_right (add_le_add le_rfl hi) _

/-- A finite expected local field energy gives a finite count second moment. -/
theorem lintegral_count_sq_lt_top (μ : Measure Ω) [IsProbabilityMeasure μ]
    (γ : Ω → Configuration) (F : Ω → Plane → Plane)
    {ε r : ℝ} (hε : 0 < ε) (hr : 0 ≤ r)
    (hD : ∀ᵐ ω ∂μ, SmearedDivergenceCompatible ε (γ ω) (F ω))
    (hF : ∀ᵐ ω ∂μ, AEStronglyMeasurable (F ω) (volume : Measure Plane))
    (hEnergy : (∫⁻ ω, localFieldMass (F ω) (r+ε) ∂μ) < ⊤) :
    (∫⁻ ω, ENNReal.ofReal (((γ ω).count (Icc (-r) r) : ℝ)^2) ∂μ) < ⊤ := by
  apply (lintegral_count_sq_le μ γ F hε hr hD hF).trans_lt
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨by norm_num, hEnergy⟩)

/-- The second moment belongs to the actual configuration marginal of the
coupling; field-space selection and compactness are not hidden hypotheses. -/
theorem configuration_count_sq_integrable (μ : Measure Ω) [IsProbabilityMeasure μ]
    (γ : Ω → Configuration) (hγ : Measurable γ) (F : Ω → Plane → Plane)
    (P : PointProcess) (hLaw : μ.map γ = (P : Measure Configuration))
    {ε r : ℝ} (hε : 0 < ε) (hr : 0 ≤ r)
    (hD : ∀ᵐ ω ∂μ, SmearedDivergenceCompatible ε (γ ω) (F ω))
    (hF : ∀ᵐ ω ∂μ, AEStronglyMeasurable (F ω) (volume : Measure Plane))
    (hEnergy : (∫⁻ ω, localFieldMass (F ω) (r+ε) ∂μ) < ⊤) :
    Integrable (fun η : Configuration => (η.count (Icc (-r) r) : ℝ)^2)
      (P : Measure Configuration) := by
  have hm : Measurable (fun η : Configuration => (η.count (Icc (-r) r) : ℝ)^2) :=
    ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
      (Configuration.measurable_count measurableSet_Icc)).pow_const 2
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have he (η : Configuration) : ‖(η.count (Icc (-r) r) : ℝ)^2‖ =
      (η.count (Icc (-r) r) : ℝ)^2 := Real.norm_of_nonneg (sq_nonneg _)
  simp_rw [he]
  rw [← hLaw, lintegral_map' hm.ennreal_ofReal.aemeasurable hγ.aemeasurable]
  exact lintegral_count_sq_lt_top μ γ F hε hr hD hF hEnergy

                                                                        
                                                                       
                                                                               
theorem configuration_count_sq_integrable_of_strip (μ : Measure Ω) [IsProbabilityMeasure μ]
    (γ : Ω → Configuration) (hγ : Measurable γ) (F : Ω → Plane → Plane)
    (P : PointProcess) (hLaw : μ.map γ = (P : Measure Configuration))
    {ε r : ℝ} (hε : 0 < ε) (hr : 0 ≤ r)
    (hD : ∀ᵐ ω ∂μ, SmearedDivergenceCompatible ε (γ ω) (F ω))
    (hF : ∀ᵐ ω ∂μ, AEStronglyMeasurable (F ω) (volume : Measure Plane))
    (hEnergy : (∫⁻ ω, vacuumStripNorm (F ω) (2*(r+ε)) ∂μ) < ⊤) :
    Integrable (fun η : Configuration => (η.count (Icc (-r) r) : ℝ)^2)
      (P : Measure Configuration) := by
  apply configuration_count_sq_integrable μ γ hγ F P hLaw hε hr hD hF
  apply (lintegral_mono (fun ω => localFieldMass_le_strip (F ω) (by linarith : 0 < r+ε))).trans_lt
  exact hEnergy

                                                                           
                                                                              
theorem configuration_count_sq_integrable_of_truncated_strip
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (γ : Ω → Configuration) (hγ : Measurable γ) (E : Ω → Plane → Plane)
    (P : PointProcess) (hLaw : μ.map γ = (P : Measure Configuration))
    {q ε r : ℝ} (hq : 1 ≤ q) (hq₂ : q < 2) (hε : 0 < ε) (hr : 0 ≤ r)
    (hL : ∀ᵐ ω ∂μ, LocallyLq q (E ω))
    (hD : ∀ᵐ ω ∂μ, DivergenceCompatible (γ ω) (E ω))
    (hEnergy : (∫⁻ ω, vacuumStripNorm (truncatedField (γ ω) (E ω) ε) (2*(r+ε)) ∂μ) < ⊤) :
    Integrable (fun η : Configuration => (η.count (Icc (-r) r) : ℝ)^2)
      (P : Measure Configuration) := by
  apply configuration_count_sq_integrable_of_strip μ γ hγ
    (fun ω => truncatedField (γ ω) (E ω) ε) P hLaw hε hr ?_ ?_ hEnergy
  · filter_upwards [hL, hD] with ω hLω hDω
    exact hDω.truncated hLω hq hq₂ hε
  · filter_upwards [hL] with ω hLω
    exact (hLω.truncatedField (zero_lt_one.trans_le hq) hq₂).aestronglyMeasurable

end ExpectedMoments

end
end StationaryCountMoments
end SineBetaDLR
end
