module

public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import SineBetaTailTriviality.ParticleEnergyMeasurable
import Mathlib.Tactic

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace SineBetaTailTriviality

/-- Select a strict subsequence with a summable geometric bound. -/
theorem exists_strictMono_geometric_bound {v : ℕ → ℝ≥0∞}
    (hv : Tendsto v atTop (𝓝 0)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ k, v (s k) ≤ (2 : ℝ≥0∞)⁻¹ ^ k := by
  apply extraction_forall_of_eventually (P := fun k n => v n ≤ (2 : ℝ≥0∞)⁻¹ ^ k)
  intro k
  have hk : 0 < (2 : ℝ≥0∞)⁻¹ ^ k := ENNReal.pow_pos (by norm_num) k
  obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.mp hv _ hk
  exact eventually_atTop.mpr ⟨N, hN⟩

/-- Summable global discrepancies give almost surely vanishing conditional discrepancies.
Stationarity transfers each global integral to the conditional kernel by Tonelli. -/
theorem ae_conditional_lintegral_tendsto_zero_of_tsum {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {κ : Kernel X X} (hstationary : μ.bind κ = μ)
    {u : ℕ → X → ℝ≥0∞} (hu : ∀ n, Measurable (u n))
    (hsum : (∑' n, ∫⁻ x, u n x ∂μ) < ∞) :
    ∀ᵐ γ ∂μ, Tendsto (fun n => ∫⁻ ζ, u n ζ ∂κ γ) atTop (𝓝 0) := by
  have hm (n : ℕ) : Measurable (fun γ => ∫⁻ ζ, u n ζ ∂κ γ) :=
    (hu n).lintegral_kernel
  have heq (n : ℕ) : (∫⁻ γ, ∫⁻ ζ, u n ζ ∂κ γ ∂μ) = ∫⁻ ζ, u n ζ ∂μ := by
    rw [← Measure.lintegral_bind κ.aemeasurable (hu n).aemeasurable, hstationary]
  have hint : (∫⁻ γ, ∑' n, ∫⁻ ζ, u n ζ ∂κ γ ∂μ) < ∞ := by
    rw [lintegral_tsum (fun n => (hm n).aemeasurable)]
    simpa only [heq] using hsum
  filter_upwards [ae_lt_top (Measurable.tsum hm) hint.ne] with γ hγ
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top hγ.ne

/-- Convergence of global nonnegative integrals has an almost surely conditionally convergent
strict subsequence, with its global integrals bounded by `2^{-k}`. -/
theorem exists_subseq_ae_conditional_lintegral_tendsto_zero
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {κ : Kernel X X} [IsMarkovKernel κ] (hstationary : μ.bind κ = μ)
    {u : ℕ → X → ℝ≥0∞} (hu : ∀ n, Measurable (u n))
    (hlim : Tendsto (fun n => ∫⁻ x, u n x ∂μ) atTop (𝓝 0)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧
      (∀ k, (∫⁻ x, u (s k) x ∂μ) ≤ (2 : ℝ≥0∞)⁻¹ ^ k) ∧
      ∀ᵐ γ ∂μ, Tendsto (fun k => ∫⁻ ζ, u (s k) ζ ∂κ γ) atTop (𝓝 0) := by
  obtain ⟨s, hs, hbound⟩ := exists_strictMono_geometric_bound hlim
  refine ⟨s, hs, hbound, ?_⟩
  apply ae_conditional_lintegral_tendsto_zero_of_tsum hstationary (fun k => hu (s k))
  exact (ENNReal.tsum_le_tsum hbound).trans_lt (by rw [ENNReal.tsum_geometric_two]; norm_num)

/-- A single geometric subsequence works simultaneously for any countable family of
stationary conditional kernels. -/
theorem exists_subseq_ae_forall_conditional_lintegral_tendsto_zero
    {X I : Type*} [MeasurableSpace X] [Countable I]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {κ : I → Kernel X X} (hstationary : ∀ i, μ.bind (κ i) = μ)
    {u : ℕ → X → ℝ≥0∞} (hu : ∀ n, Measurable (u n))
    (hlim : Tendsto (fun n => ∫⁻ x, u n x ∂μ) atTop (𝓝 0)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧
      (∀ k, (∫⁻ x, u (s k) x ∂μ) ≤ (2 : ℝ≥0∞)⁻¹ ^ k) ∧
      ∀ᵐ γ ∂μ, ∀ i, Tendsto (fun k => ∫⁻ ζ, u (s k) ζ ∂κ i γ) atTop (𝓝 0) := by
  obtain ⟨s, hs, hbound⟩ := exists_strictMono_geometric_bound hlim
  refine ⟨s, hs, hbound, ae_all_iff.mpr (fun i => ?_)⟩
  apply ae_conditional_lintegral_tendsto_zero_of_tsum (hstationary i) (fun k => hu (s k))
  exact (ENNReal.tsum_le_tsum hbound).trans_lt (by rw [ENNReal.tsum_geometric_two]; norm_num)

/-- The squared global discrepancy of two real L² classes is the square of their extended
distance, using the measurable representatives chosen by `Lp`. -/
theorem lintegral_sq_sub_eq_edist_sq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (f g : Lp ℝ 2 μ) :
    (∫⁻ x, ENNReal.ofReal (|f x - g x| ^ 2) ∂μ) = edist f g ^ 2 := by
  rw [Lp.edist_def]
  have he (x : X) : ENNReal.ofReal (|f x - g x| ^ 2) = ‖f x - g x‖ₑ ^ 2 := by
    rw [ENNReal.ofReal_pow (abs_nonneg _), ← Real.norm_eq_abs, ofReal_norm]
  simp_rw [he]
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num)
    ((Lp.aestronglyMeasurable f).sub (Lp.aestronglyMeasurable g))
  simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_ofNat, Pi.sub_apply] using h.symm

/-- Formal L² convergence implies convergence to zero of the global squared discrepancy. -/
theorem tendsto_lintegral_sq_sub_of_L2_tendsto {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {v : ℕ → Lp ℝ 2 μ} {f : Lp ℝ 2 μ}
    (hv : Tendsto v atTop (𝓝 f)) :
    Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (|v n x - f x| ^ 2) ∂μ) atTop (𝓝 0) := by
  simp_rw [lintegral_sq_sub_eq_edist_sq]
  have hd : Tendsto (fun n => edist (v n) f) atTop (𝓝 0) := by
    simpa only [edist_self] using hv.edist (tendsto_const_nhds (x := f))
  simpa only [zero_pow (by decide : 2 ≠ 0)] using ENNReal.Tendsto.pow (n := 2) hd

                                                                                         
                                                             
theorem tendsto_lintegral_sq_sub_of_toLp_tendsto {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {v : ℕ → X → ℝ} (hv : ∀ n, MemLp (v n) 2 μ) {f : Lp ℝ 2 μ}
    (hlim : Tendsto (fun n => (hv n).toLp (v n)) atTop (𝓝 f)) :
    Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (|v n x - f x| ^ 2) ∂μ) atTop (𝓝 0) := by
  have he (n : ℕ) : (∫⁻ x, ENNReal.ofReal (|v n x - f x| ^ 2) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (|(hv n).toLp (v n) x - f x| ^ 2) ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [(hv n).coeFn_toLp] with x hx
    rw [hx]
  simp_rw [he]
  exact tendsto_lintegral_sq_sub_of_L2_tendsto hlim

open SineBetaDLR

/-- Finite extended energies converge to zero whenever their real parts do. -/
theorem tendsto_ennreal_zero_of_toReal_tendsto {v : ℕ → ℝ≥0∞}
    (hfinite : ∀ n, v n < ∞) (hlim : Tendsto (fun n => (v n).toReal) atTop (𝓝 0)) :
    Tendsto v atTop (𝓝 0) := by
  have h := ENNReal.tendsto_ofReal hlim
  simpa only [ENNReal.ofReal_toReal (hfinite _).ne, ENNReal.ofReal_zero] using h

                                                                          
theorem particleEnergy_integral_eq_two_preEnergy (P : PointProcess) (F : Configuration → ℝ) :
    (∫⁻ γ, ∫⁻ x, ENNReal.ofReal (|particleGradient F γ x| ^ 2) ∂γ.measure
      ∂(P : Measure Configuration)) = 2 * preEnergy P F := by
  unfold preEnergy
  rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞), one_mul]

/-- Real convergence of finite pre-energies controls the full raw energy integral in ENNReal. -/
theorem tendsto_particleEnergy_integral_zero {P : PointProcess}
    {F : ℕ → Configuration → ℝ} (hfinite : ∀ n, preEnergy P (F n) < ∞)
    (hlim : Tendsto (fun n => (preEnergy P (F n)).toReal) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ γ, ∫⁻ x, ENNReal.ofReal (|particleGradient (F n) γ x| ^ 2)
      ∂γ.measure ∂(P : Measure Configuration)) atTop (𝓝 0) := by
  simp_rw [particleEnergy_integral_eq_two_preEnergy]
  have h := ((ENNReal.continuous_const_mul (a := (2 : ℝ≥0∞)) (by norm_num)).tendsto 0).comp
    (tendsto_ennreal_zero_of_toReal_tendsto hfinite hlim)
  simpa only [Function.comp_def, mul_zero] using h

/-- A single nonnegative measurable discrepancy combines L² approximation and particle energy. -/
noncomputable def coreApproximationDiscrepancy {P : PointProcess} (F : CoreFunction P)
    (f : L2 P) (γ : Configuration) : ℝ≥0∞ :=
  ENNReal.ofReal (|F.toFun γ - f γ| ^ 2) +
    ∫⁻ x, ENNReal.ofReal (|particleGradient F.toFun γ x| ^ 2) ∂γ.measure

theorem measurable_coreApproximationDiscrepancy {P : PointProcess} (F : CoreFunction P)
    (f : L2 P) : Measurable (coreApproximationDiscrepancy F f) := by
  unfold coreApproximationDiscrepancy
  exact (((continuous_abs.measurable.comp
    (F.smoothLocal.measurable.sub (Lp.stronglyMeasurable f).measurable)).pow_const 2).ennreal_ofReal).add
      F.smoothLocal.measurable_particleEnergy

/-- The combined global discrepancy tends to zero along any core witness of zero energy. -/
theorem tendsto_lintegral_coreApproximationDiscrepancy_zero {P : PointProcess}
    (F : ℕ → CoreFunction P) {f : L2 P}
    (hL2 : Tendsto (fun n => (F n).memL2.toLp (F n).toFun) atTop (𝓝 f))
    (hEnergy : Tendsto (fun n => (preEnergy P (F n).toFun).toReal) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ γ, coreApproximationDiscrepancy (F n) f γ
      ∂(P : Measure Configuration)) atTop (𝓝 0) := by
  have hmeas (n : ℕ) : Measurable (F n).toFun := by
    obtain ⟨r, _, hlocal⟩ := (F n).smoothLocal.2.1
    exact hlocal.mono (exteriorSigma_le _) le_rfl
  have he (n : ℕ) : (∫⁻ γ, coreApproximationDiscrepancy (F n) f γ ∂(P : Measure Configuration)) =
      (∫⁻ γ, ENNReal.ofReal (|(F n).toFun γ - f γ| ^ 2) ∂(P : Measure Configuration)) +
      ∫⁻ γ, ∫⁻ x, ENNReal.ofReal (|particleGradient (F n).toFun γ x| ^ 2) ∂γ.measure
        ∂(P : Measure Configuration) := by
    unfold coreApproximationDiscrepancy
    apply lintegral_add_left
    exact ((continuous_abs.measurable.comp
      ((hmeas n).sub (Lp.stronglyMeasurable f).measurable)).pow_const 2).ennreal_ofReal
  simp_rw [he]
  have hL2' := tendsto_lintegral_sq_sub_of_toLp_tendsto (fun n => (F n).memL2) hL2
  have hE' := tendsto_particleEnergy_integral_zero (fun n => (F n).finiteEnergy) hEnergy
  simpa only [add_zero] using hL2'.add hE'

                                                                                                  
theorem ClosedEnergyGraph.exists_core_discrepancy_tendsto_zero {P : PointProcess}
    {f : L2 P} (hf : ClosedEnergyGraph P f 0) :
    ∃ F : ℕ → CoreFunction P,
      Tendsto (fun n => (F n).memL2.toLp (F n).toFun) atTop (𝓝 f) ∧
      Tendsto (fun n => ∫⁻ γ, coreApproximationDiscrepancy (F n) f γ
        ∂(P : Measure Configuration)) atTop (𝓝 0) := by
  obtain ⟨F, hL2, _, hE⟩ := hf
  exact ⟨F, hL2, tendsto_lintegral_coreApproximationDiscrepancy_zero F hL2 hE⟩

/-- A zero-energy closed-form element has one core approximation sequence whose combined
L² and energy discrepancy vanishes almost surely under every kernel in a countable
stationary family. -/
theorem ClosedEnergyGraph.exists_core_ae_conditional_discrepancy_tendsto_zero
    {P : PointProcess} {f : L2 P} (hf : ClosedEnergyGraph P f 0)
    {I : Type*} [Countable I] {κ : I → Kernel Configuration Configuration}
    (hstationary : ∀ i, (P : Measure Configuration).bind (κ i) = P) :
    ∃ F : ℕ → CoreFunction P,
      Tendsto (fun n => (F n).memL2.toLp (F n).toFun) atTop (𝓝 f) ∧
      (∀ k, (∫⁻ γ, coreApproximationDiscrepancy (F k) f γ ∂(P : Measure Configuration)) ≤
        (2 : ℝ≥0∞)⁻¹ ^ k) ∧
      ∀ᵐ γ ∂(P : Measure Configuration), ∀ i,
        Tendsto (fun k => ∫⁻ ζ, coreApproximationDiscrepancy (F k) f ζ ∂κ i γ) atTop (𝓝 0) := by
  obtain ⟨F, hL2, hint⟩ := hf.exists_core_discrepancy_tendsto_zero
  obtain ⟨s, hs, hbound, hconditional⟩ :=
    exists_subseq_ae_forall_conditional_lintegral_tendsto_zero hstationary
      (fun n => measurable_coreApproximationDiscrepancy (F n) f) hint
  exact ⟨fun n => F (s n), hL2.comp hs.tendsto_atTop, hbound, hconditional⟩

end SineBetaTailTriviality
end
