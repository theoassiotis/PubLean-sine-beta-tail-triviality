module

public import SineBetaMom.HyperbolicWeightedStepLimits
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace SineBetaMom

private theorem uniformHyperbolicCells {a b : ℝ} (hab : a ≤ b) (n : ℕ) :
    NonoverlappingTimeCells (Finset.univ : Finset (Fin n))
      (fun j => phaseEulerUniformGrid a b n j.val) (fun j => phaseEulerUniformGrid a b n (j.val+1)) := by
  have hτ := monotone_phaseEulerUniformGrid hab n
  refine ⟨fun j _ => hτ (Nat.le_succ j.val),?_⟩
  intro i _ j _ hij
  rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with h | h
  · exact Or.inl (hτ (Nat.succ_le_of_lt h))
  · exact Or.inr (Or.inl (hτ (Nat.succ_le_of_lt h)))

private theorem uniformHyperbolicWidth_le {a b : ℝ} (hab : a ≤ b) (n j : ℕ) :
    phaseEulerUniformGrid a b n (j+1) - phaseEulerUniformGrid a b n j ≤ b-a := by
  rw [phaseEulerUniformGrid_step]
  by_cases hn : n = 0
  · subst n
    simpa only [Nat.cast_zero,div_zero] using sub_nonneg.mpr hab
  · exact div_le_self (sub_nonneg.mpr hab) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)

private theorem sum_uniformHyperbolicWidth_sq (a b : ℝ) (n : ℕ) :
    (∑ j : Fin n, (phaseEulerUniformGrid a b n (j.val+1) - phaseEulerUniformGrid a b n j.val)^2) =
      (b-a)^2 / (n:ℝ) := by
  simp only [phaseEulerUniformGrid_step,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  by_cases hn : n = 0
  · simp [hn]
  · have hnr : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    field_simp [hnr]

private theorem tendstoInMeasure_zero_of_lintegral_nonneg_control {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℝ}
    (hF : ∀ n, AEMeasurable (f n) μ) (hFn : ∀ n ω, 0 ≤ f n ω)
    {C : ℝ} (hL : ∀ n, (∫⁻ ω, ENNReal.ofReal (f n ω) ∂μ) ≤ ENNReal.ofReal (C/(n:ℝ))) :
    TendstoInMeasure μ f atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hε₀ : ENNReal.ofReal ε ≠ 0 := (ENNReal.ofReal_pos.mpr hε).ne'
  have hC : Tendsto (fun n : ℕ => C/(n:ℝ)) atTop (𝓝 0) := by
    have hInv : Tendsto (fun n : ℕ => ((n:ℝ)⁻¹)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [mul_zero,div_eq_mul_inv] using hInv.const_mul C
  have hU : Tendsto (fun n : ℕ => ENNReal.ofReal (C/(n:ℝ)) / ENNReal.ofReal ε) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal hC
    rw [ENNReal.ofReal_zero] at h
    simpa only [ENNReal.zero_div] using ENNReal.Tendsto.div_const h (Or.inr hε₀)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hU (fun _ => zero_le) ?_
  intro n
  simp only [sub_zero]
  have hM := meas_ge_le_lintegral_div (μ := μ) (hF n).ennreal_ofReal hε₀ ENNReal.ofReal_ne_top
  refine (measure_mono (t := {ω | ENNReal.ofReal ε ≤ ENNReal.ofReal (f n ω)}) ?_).trans
    (hM.trans (by gcongr; exact hL n))
  intro ω hω
  apply ENNReal.ofReal_le_ofReal
  change ε ≤ ‖f n ω‖ at hω
  simpa only [Real.norm_of_nonneg (hFn n ω)] using hω

private theorem tendstoInMeasure_zero_of_lintegral_sq_control {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℝ} (hF : ∀ n, AEMeasurable (f n) μ)
    {C : ℝ} (hL : ∀ n, (∫⁻ ω, ENNReal.ofReal ((f n ω)^2) ∂μ) ≤ ENNReal.ofReal (C/(n:ℝ))) :
    TendstoInMeasure μ f atTop (fun _ => 0) := by
  have h := tendstoInMeasure_zero_of_lintegral_nonneg_control (fun n => (hF n).pow_const 2)
    (fun _ _ => sq_nonneg _) hL
  rw [tendstoInMeasure_iff_norm] at h ⊢
  intro ε hε
  specialize h (ε^2) (by positivity)
  apply h.congr' (Eventually.of_forall fun n => ?_)
  congr 1
  ext ω
  change ε ^ 2 ≤ ‖f n ω ^ 2 - 0‖ ↔ ε ≤ ‖f n ω - 0‖
  simp only [sub_zero,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (f n ω))]
  rw [← sq_abs (f n ω)]
  exact pow_le_pow_iff_left₀ hε.le (abs_nonneg _) (by decide : (2:ℕ) ≠ 0)

/-- The sum of squared normalized horizontal errors tends to zero in
probability on each deterministic uniform mesh. -/
theorem tendstoInMeasure_hyperbolicWeightedStepError_sum_sq
    {P : PhaseModel} [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P)
    {a b c : ℝ} (hab : a ≤ b) {J : ℝ → ℝ → P.Sample → ℝ}
    (hJ : HyperbolicNormalizedLeftLimit P c J) :
    TendstoInMeasure P.law (fun n ω =>
      let τ := phaseEulerUniformGrid a b n
      ∑ j ∈ Finset.range n, (hyperbolicWeightedStepError P J (τ j) (τ (j+1)) ω)^2)
      atTop (fun _ => 0) := by
  let τ (n : ℕ) := phaseEulerUniformGrid a b n
  let E (n j : ℕ) := hyperbolicWeightedStepError P J (τ n j) (τ n (j+1))
  let K := hyperbolicRelativeWeightMomentBound c (b-a)
  have hm (n j : ℕ) : AEMeasurable (E n j) P.law :=
    aemeasurable_hyperbolicWeightedStepError hNoise
      (monotone_phaseEulerUniformGrid hab n (Nat.le_succ j)) hJ
  apply tendstoInMeasure_zero_of_lintegral_nonneg_control
    (f := fun n ω => ∑ j ∈ Finset.range n, (E n j ω)^2)
    (fun n => Finset.aemeasurable_fun_sum _ fun j _ => (hm n j).pow_const 2)
    (fun n ω => Finset.sum_nonneg fun j _ => sq_nonneg (E n j ω)) (C := K*(b-a)^2)
  intro n
  have hOne (j : ℕ) : (∫⁻ ω, ENNReal.ofReal ((E n j ω)^2) ∂P.law) ≤
      ENNReal.ofReal (K * (τ n (j+1)-τ n j)^2) :=
    lintegral_hyperbolicWeightedStepError_sq_le hNoise
      (monotone_phaseEulerUniformGrid hab n (Nat.le_succ j)) (uniformHyperbolicWidth_le hab n j) hJ
  calc
    _ = ∑ j ∈ Finset.range n, ∫⁻ ω, ENNReal.ofReal ((E n j ω)^2) ∂P.law := by
      simp_rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
      exact lintegral_finsetSum' _ fun i _ => ((hm n i).pow_const 2).ennreal_ofReal
    _ ≤ ∑ j ∈ Finset.range n, ENNReal.ofReal (K*(τ n (j+1)-τ n j)^2) :=
      Finset.sum_le_sum fun j _ => hOne j
    _ = _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg
        (hyperbolicRelativeWeightMomentBound_nonneg c (b-a)) (sq_nonneg _)), ← Finset.mul_sum]
      congr 1
      rw [← Fin.sum_univ_eq_sum_range, show (∑ j : Fin n, (τ n (j.val+1)-τ n j.val)^2) = (b-a)^2/(n:ℝ)
        from sum_uniformHyperbolicWidth_sq a b n, mul_div_assoc]

/-- Every bounded raw-past predictable linear combination of the normalized
horizontal errors on a deterministic uniform mesh tends to zero in probability. -/
theorem tendstoInMeasure_hyperbolicWeightedStepError_weighted
    {P : PhaseModel} [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P)
    {a b c : ℝ} (hab : a ≤ b) {J : ℝ → ℝ → P.Sample → ℝ}
    (hJ : HyperbolicNormalizedLeftLimit P c J)
    (F : ℕ → ℕ → P.Sample → ℝ)
    (hF : ∀ n j, @Measurable P.Sample ℝ (noisePast P (phaseEulerUniformGrid a b n j)) _ (F n j))
    {R : ℝ} (hR : 0 ≤ R) (hFb : ∀ n j ω, |F n j ω| ≤ R) :
    TendstoInMeasure P.law (fun n ω =>
      let τ := phaseEulerUniformGrid a b n
      ∑ j ∈ Finset.range n, F n j ω * hyperbolicWeightedStepError P J (τ j) (τ (j+1)) ω)
      atTop (fun _ => 0) := by
  let τ (n : ℕ) := phaseEulerUniformGrid a b n
  let E (n j : ℕ) := hyperbolicWeightedStepError P J (τ n j) (τ n (j+1))
  let K := hyperbolicRelativeWeightMomentBound c (b-a)
  have hm (n j : ℕ) : AEMeasurable (E n j) P.law :=
    aemeasurable_hyperbolicWeightedStepError hNoise
      (monotone_phaseEulerUniformGrid hab n (Nat.le_succ j)) hJ
  have hFm (n j : ℕ) : Measurable (F n j) := (hF n j).mono (noisePast_le_space hNoise (τ n j)) le_rfl
  apply tendstoInMeasure_zero_of_lintegral_sq_control
    (f := fun n ω => ∑ j ∈ Finset.range n, F n j ω * E n j ω)
    (fun n => Finset.aemeasurable_fun_sum _ fun j _ => (hFm n j).aemeasurable.mul (hm n j))
    (C := R^2*K*(b-a)^2)
  intro n
  have h := lintegral_hyperbolicWeightedStepError_weighted_sq_le hNoise (uniformHyperbolicCells hab n)
    (fun (j : Fin n) => uniformHyperbolicWidth_le hab n j.val) hR hJ
    (F := fun (j : Fin n) => F n j.val) (fun j => hF n j.val) (fun j => hFb n j.val)
  change (∫⁻ ω, ENNReal.ofReal ((∑ j : Fin n, F n j.val ω * E n j.val ω)^2) ∂P.law) ≤
    ENNReal.ofReal (R^2*K*(∑ j : Fin n, (τ n (j.val+1)-τ n j.val)^2)) at h
  simp_rw [show ∀ ω, (∑ j : Fin n, F n j.val ω * E n j.val ω) =
    ∑ j ∈ Finset.range n, F n j ω * E n j ω from
      fun ω => Fin.sum_univ_eq_sum_range (fun j => F n j ω * E n j ω) n] at h
  have hMass : R^2*K*(∑ j : Fin n, (τ n (j.val+1)-τ n j.val)^2) =
      R^2*K*(b-a)^2/(n:ℝ) := by
    rw [sum_uniformHyperbolicWidth_sq a b n, mul_div_assoc]
  simpa only [hMass] using h

end SineBetaMom

end
