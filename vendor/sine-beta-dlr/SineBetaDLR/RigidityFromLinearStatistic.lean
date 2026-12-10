module

public import SineBetaDLR.ConfigurationVague
public import SineBetaDLR.RigidityInterface
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaDLR

noncomputable section

private theorem integral_eq_count_add_restrict_of_eq_one {Λ : Set ℝ}
    (hΛ : MeasurableSet Λ) (hB : Bornology.IsBounded Λ) (γ : Configuration)
    {f : ℝ → ℝ} (hf : Continuous f) (hs : HasCompactSupport f)
    (hOne : ∀ x ∈ Λ, f x = 1) :
    (∫ x, f x ∂γ.measure) =
      (γ.count Λ : ℝ) + ∫ x, f x ∂(γ.restrict Λᶜ hΛ.compl).measure := by
  have hInt : Integrable f γ.measure := hf.integrable_of_hasCompactSupport hs
  have hInterior : (∫ x in Λ, f x ∂γ.measure) = (γ.count Λ : ℝ) := by
    rw [setIntegral_congr_fun hΛ hOne, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, γ.measure_eq_count hΛ hB, ENNReal.toReal_natCast]
  calc
    _ = ∫ x, f x ∂(γ.measure.restrict Λ + γ.measure.restrict Λᶜ) := by
      rw [Measure.restrict_add_restrict_compl hΛ]
    _ = _ := by
      rw [integral_add_measure hInt.integrableOn hInt.integrableOn, hInterior]
      rfl

private theorem eLpNorm_two_sub_eq_lintegral_sq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f g : Ω → ℝ) (h : AEStronglyMeasurable (f - g) μ) :
    eLpNorm (f - g) 2 μ =
      (∫⁻ x, ENNReal.ofReal ((f x - g x) ^ 2) ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) h, ENNReal.toReal_ofNat]
  congr 1
  apply lintegral_congr
  intro x
  change ‖f x - g x‖ₑ ^ (2 : ℝ) = _
  rw [ENNReal.rpow_two, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- Vanishing centered square error of compact tests equal to one on `Λ`
makes its count a Borel function of the exterior configuration. -/
theorem exists_measurable_exterior_count_of_linearStatistics {P : PointProcess}
    {Λ : Set ℝ} (hΛ : MeasurableSet Λ) (hB : Bornology.IsBounded Λ)
    (f : ℕ → ℝ → ℝ) (c : ℕ → ℝ)
    (hf : ∀ n, Continuous (f n)) (hs : ∀ n, HasCompactSupport (f n))
    (hOne : ∀ n, ∀ x ∈ Λ, f n x = 1)
    (hV : Tendsto (fun n => ∫⁻ γ, ENNReal.ofReal (((∫ x, f n x ∂γ.measure) - c n) ^ 2)
      ∂(P : Measure Configuration)) atTop (𝓝 0)) :
    ∃ k : Configuration → ℕ, Measurable k ∧
      (fun γ : Configuration => γ.count Λ) =ᵐ[(P : Measure Configuration)]
        fun γ => k (γ.restrict Λᶜ hΛ.compl) := by
  let μ := (P : Measure Configuration)
  let u := fun n (ξ : Configuration) => c n - ∫ x, f n x ∂ξ.measure
  let U := fun n (γ : Configuration) => u n (γ.restrict Λᶜ hΛ.compl)
  let N := fun γ : Configuration => (γ.count Λ : ℝ)
  have hu (n : ℕ) : Measurable (u n) :=
    measurable_const.sub (Configuration.measurable_integral_test (f n) (hf n) (hs n))
  have hSq :
      Tendsto (fun n => ∫⁻ γ, ENNReal.ofReal ((U n γ - N γ) ^ 2) ∂μ) atTop (𝓝 0) := by
    apply hV.congr'
    apply Eventually.of_forall
    intro n
    apply lintegral_congr
    intro γ
    rw [integral_eq_count_add_restrict_of_eq_one hΛ hB γ (hf n) (hs n) (hOne n)]
    change ENNReal.ofReal ((N γ + (∫ x, f n x ∂(γ.restrict Λᶜ hΛ.compl).measure) - c n) ^ 2) =
      ENNReal.ofReal ((U n γ - N γ) ^ 2)
    have hNeg : N γ + (∫ x, f n x ∂(γ.restrict Λᶜ hΛ.compl).measure) - c n =
        -(U n γ - N γ) := by dsimp [U, u]; ring
    rw [hNeg, neg_sq]
  have hN : Measurable N := (measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
    (Configuration.measurable_count hΛ)
  have hNorm (n : ℕ) : eLpNorm (U n - N) 2 μ =
      (∫⁻ x, ENNReal.ofReal ((U n x - N x) ^ 2) ∂μ) ^ (1 / 2 : ℝ) :=
    eLpNorm_two_sub_eq_lintegral_sq μ (U n) N
      (((hu n).comp (Configuration.measurable_restrict hΛ.compl)).sub hN).aestronglyMeasurable
  have hSmall : Tendsto (fun n => eLpNorm (U n - N) 2 μ) atTop (𝓝 0) := by
    simp_rw [hNorm]
    simpa only [ENNReal.zero_rpow_of_pos (by norm_num : 0 < (1 / 2 : ℝ))] using hSq.ennrpow_const (1 / 2)
  have hMeasure : TendstoInMeasure μ U atTop N :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) hSmall
  obtain ⟨a, -, ha⟩ := hMeasure.exists_seq_tendsto_ae
  let v := fun ξ : Configuration => limsup (fun n => (u (a n) ξ : EReal)) atTop
  have hv : Measurable v :=
    Measurable.limsup (fun n => continuous_coe_real_ereal.measurable.comp (hu (a n)))
  let k := fun ξ => ⌊(v ξ).toReal⌋₊
  refine ⟨k, Nat.measurable_floor.comp hv.ereal_toReal, ?_⟩
  filter_upwards [ha] with γ hγ
  have hLim : v (γ.restrict Λᶜ hΛ.compl) = (N γ : EReal) :=
    (continuous_coe_real_ereal.continuousAt.tendsto.comp hγ).limsup_eq
  change γ.count Λ = ⌊(v (γ.restrict Λᶜ hΛ.compl)).toReal⌋₊
  rw [hLim, EReal.toReal_coe, show N γ = (γ.count Λ : ℝ) from rfl, Nat.floor_natCast]

/-- Compact unit tests with vanishing centered squared statistics on every
symmetric compact interval imply number rigidity on every bounded Borel set. -/
theorem numberRigid_of_centeredLinearStatistics {P : PointProcess}
    (h : ∀ R : ℝ, 0 < R → ∃ (f : ℕ → ℝ → ℝ) (c : ℕ → ℝ),
      (∀ n, Continuous (f n)) ∧ (∀ n, HasCompactSupport (f n)) ∧
      (∀ n, ∀ x ∈ Icc (-R) R, f n x = 1) ∧
      Tendsto (fun n => ∫⁻ γ, ENNReal.ofReal (((∫ x, f n x ∂γ.measure) - c n) ^ 2)
        ∂(P : Measure Configuration)) atTop (𝓝 0)) :
    NumberRigid P := by
  intro Λ hΛ hB
  obtain ⟨R, hR, hSub⟩ := hB.exists_pos_norm_lt
  obtain ⟨f, c, hf, hs, hOne, hV⟩ := h R hR
  have hOneΛ (n : ℕ) (x : ℝ) (hx : x ∈ Λ) : f n x = 1 := by
    apply hOne n x
    exact abs_le.mp (by simpa only [Real.norm_eq_abs] using (hSub x hx).le)
  obtain ⟨k, hk, he⟩ := exists_measurable_exterior_count_of_linearStatistics hΛ hB
    f c hf hs hOneΛ hV
  exact completedExterior_measurable_count_of_borel_version hΛ hk he

end

end SineBetaDLR

end
