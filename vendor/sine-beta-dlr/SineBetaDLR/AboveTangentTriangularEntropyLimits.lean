module

public import SineBetaDLR.AboveTangentTriangularEntropyApprox
public import SineBetaDLR.AboveTangentTriangularMeasures

@[expose] public section

open Filter MeasureTheory Set InformationTheory
open scoped ENNReal Topology

namespace SineBetaDLR

noncomputable section

private theorem abs_integral_sub_le_integral_abs {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    |(∫ x, f x ∂μ) - ∫ x, g x ∂μ| ≤ ∫ x, |f x - g x| ∂μ := by
  rw [← integral_sub hf hg]
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x => f x - g x)

/-- Finite-entropy targets are weak limits of positive continuous bounded-ratio targets,
with convergence of their relative entropies for the same reference law. -/
theorem exists_positiveContinuousEntropyLimit {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ ρ : ProbabilityMeasure X)
    [μ.toMeasure.WeaklyRegular] (hKL : klDiv ρ.toMeasure μ.toMeasure ≠ ⊤) :
    ∃ (s : ℕ → X → ℝ) (ρs : ℕ → ProbabilityMeasure X),
      (∀ n, Continuous (s n) ∧ (∃ c C : ℝ, 0 < c ∧ ∀ x, s n x ∈ Icc c C) ∧
        (ρs n).toMeasure = realDensityMeasure μ.toMeasure (s n)) ∧
      Tendsto ρs atTop (𝓝 ρ) ∧
      Tendsto (fun n => klDiv (ρs n).toMeasure μ.toMeasure) atTop
        (𝓝 (klDiv ρ.toMeasure μ.toMeasure)) := by
  let m := μ.toMeasure
  let ν := ρ.toMeasure
  have : IsProbabilityMeasure m := μ.prop
  have : IsProbabilityMeasure ν := ρ.prop
  have : m.WeaklyRegular := inferInstanceAs μ.toMeasure.WeaklyRegular
  obtain ⟨hAC, hLI⟩ := klDiv_ne_top_iff.mp hKL
  let r : X → ℝ := fun x => (ν.rnDeriv m x).toReal
  have hr : Measurable r := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hr₀ (x : X) : 0 ≤ r x := ENNReal.toReal_nonneg
  have hrMeas : realDensityMeasure m r = ν := by
    calc
      _ = m.withDensity (ν.rnDeriv m) := by
        unfold realDensityMeasure
        apply withDensity_congr_ae
        filter_upwards [Measure.rnDeriv_ne_top ν m] with x hx
        exact ENNReal.ofReal_toReal hx
      _ = _ := by
        have hAC' : ν ≪ m := hAC
        simpa only [Measure.singularPart_eq_zero_of_ac hAC', add_zero] using
          Measure.rnDeriv_add_singularPart ν m
  have hrI : Integrable r m := by
    have h₁ : Integrable (fun _ : X => (1 : ℝ)) (realDensityMeasure m r) :=
      hrMeas ▸ integrable_const _
    have h := (integrable_realDensityMeasure_iff hr.aemeasurable (ae_of_all _ hr₀)).mp h₁
    simpa only [one_mul] using h
  have hrMass : (∫ x, r x ∂m) = 1 := by
    have h := integral_realDensityMeasure (μ := m) hr.aemeasurable (ae_of_all _ hr₀) (fun _ => (1 : ℝ))
    simpa only [hrMeas, one_mul, integral_const, probReal_univ, smul_eq_mul] using h.symm
  have hrK : Integrable (fun x => klFun (r x)) m :=
    (integrable_klFun_rnDeriv_iff hAC).mpr hLI
  let ε (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp only [ε]; positivity
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hAp (n : ℕ) := exists_continuous_positive_entropyApprox hr₀ hrI hrK (hε n)
  choose q hq hqB hqL hqK using hAp
  choose c C hc hBounds using hqB
  have hqpos (n : ℕ) (x : X) : 0 < q n x := (hc n).trans_le (hBounds n x).1
  have hqI (n : ℕ) : Integrable (q n) m := by
    refine (integrable_const (C n)).mono' (hq n).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (hqpos n x).le]
    exact (hBounds n x).2
  let Q (n : ℕ) := ∫ x, q n x ∂m
  have hQ (n : ℕ) : 0 < Q n := by
    apply (hc n).trans_le
    calc
      _ = ∫ _ : X, c n ∂m := by simp
      _ ≤ _ := integral_mono (integrable_const _) (hqI n) (fun x => (hBounds n x).1)
  have hQlim : Tendsto Q atTop (𝓝 1) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    filter_upwards [hεlim.eventually (gt_mem_nhds hδ)] with n hn
    rw [Real.dist_eq, ← hrMass]
    exact ((abs_integral_sub_le_integral_abs (hqI n) hrI).trans_lt (hqL n)).trans hn
  let s (n : ℕ) (x : X) := q n x / Q n
  have hs (n : ℕ) : Continuous (s n) := (hq n).div_const _
  have hspos (n : ℕ) (x : X) : 0 < s n x := div_pos (hqpos n x) (hQ n)
  have hsI (n : ℕ) : Integrable (s n) m := (hqI n).div_const _
  have hsMass (n : ℕ) : (∫ x, s n x ∂m) = 1 := by
    simp only [s, integral_div]
    exact div_self (hQ n).ne'
  let ρs (n : ℕ) : ProbabilityMeasure X :=
    ⟨realDensityMeasure m (s n), realDensityMeasure_isProbability (hsI n)
      (ae_of_all _ fun x => (hspos n x).le) (hsMass n)⟩
  refine ⟨s, ρs, ?_, ?_, ?_⟩
  · intro n
    refine ⟨hs n, ⟨c n / Q n, C n / Q n, div_pos (hc n) (hQ n), fun x => ?_⟩, rfl⟩
    exact ⟨div_le_div_of_nonneg_right (hBounds n x).1 (hQ n).le,
      div_le_div_of_nonneg_right (hBounds n x).2 (hQ n).le⟩
  · rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro H
    have hH : AEStronglyMeasurable (H : X → ℝ) m := H.continuous.aestronglyMeasurable
    have hHB : ∀ᵐ x ∂m, ‖H x‖ ≤ ‖H‖ := ae_of_all _ H.norm_coe_le_norm
    let A (n : ℕ) := ∫ x, H x * q n x ∂m
    have hAlim : Tendsto A atTop (𝓝 (∫ x, H x * r x ∂m)) := by
      have hb (n : ℕ) : dist (A n) (∫ x, H x * r x ∂m) ≤ ‖H‖ * ε n := by
        have hnear := abs_integral_sub_le_integral_abs ((hqI n).bdd_mul hH hHB)
          (hrI.bdd_mul hH hHB)
        rw [Real.dist_eq]
        refine hnear.trans ?_
        have hInt : Integrable (fun x => |H x * q n x - H x * r x|) m :=
          (((hqI n).bdd_mul hH hHB).sub (hrI.bdd_mul hH hHB)).abs
        have hInt' : Integrable (fun x => ‖H‖ * |q n x - r x|) m :=
          (((hqI n).sub hrI).abs).const_mul _
        have h := integral_mono_ae hInt hInt' (hHB.mono fun x hx => by
          change |H x * q n x - H x * r x| ≤ ‖H‖ * |q n x - r x|
          rw [← mul_sub, abs_mul, ← Real.norm_eq_abs (H x)]
          exact mul_le_mul_of_nonneg_right hx (abs_nonneg _))
        rw [integral_const_mul] at h
        exact h.trans (mul_le_mul_of_nonneg_left (hqL n).le (norm_nonneg _))
      exact tendsto_iff_dist_tendsto_zero.mpr
        (squeeze_zero (fun _ => dist_nonneg) hb (by simpa only [mul_zero] using hεlim.const_mul ‖H‖))
    have hT := hAlim.div hQlim (one_ne_zero : (1 : ℝ) ≠ 0)
    simp only [div_one] at hT
    have hρs (n : ℕ) : (∫ x, H x ∂(ρs n).toMeasure) = A n / Q n := by
      change (∫ x, H x ∂realDensityMeasure m (s n)) = _
      rw [integral_realDensityMeasure (hs n).measurable.aemeasurable
        (ae_of_all _ fun x => (hspos n x).le)]
      simp only [s, ← mul_div_assoc, integral_div, A]
    have hρ : (∫ x, H x ∂ν) = ∫ x, H x * r x ∂m := by
      rw [← hrMeas]
      exact integral_realDensityMeasure hr.aemeasurable (ae_of_all _ hr₀) H
    change Tendsto (fun n => ∫ x, H x ∂(ρs n).toMeasure) atTop (𝓝 (∫ x, H x ∂ν))
    simp only [hρs, hρ]
    exact hT
  · let L (n : ℕ) := ∫ x, klFun (q n x) ∂m
    let K := ∫ x, klFun (r x) ∂m
    have hLlim : Tendsto L atTop (𝓝 K) := by
      apply Metric.tendsto_nhds.mpr
      intro δ hδ
      filter_upwards [hεlim.eventually (gt_mem_nhds hδ)] with n hn
      rw [Real.dist_eq]
      exact (hqK n).trans hn
    have hLId (n : ℕ) : (∫ x, q n x * Real.log (q n x) ∂m) = L n - 1 + Q n := by
      obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image
        (continuous_klFun.norm.continuousOn (s := Icc (c n) (C n)))
      have hL : Integrable (fun x => klFun (q n x)) m :=
        (integrable_const M).mono' (continuous_klFun.comp (hq n)).aestronglyMeasurable
          (ae_of_all _ fun x => hM (mem_image_of_mem _ (hBounds n x)))
      have hEq (x : X) : q n x * Real.log (q n x) = klFun (q n x) - 1 + q n x := by
        rw [klFun_apply]
        ring
      simp_rw [hEq]
      have hL₁ : Integrable (fun x => klFun (q n x) - 1) m := hL.sub (integrable_const _)
      rw [integral_add hL₁ (hqI n), integral_sub hL (integrable_const (1 : ℝ))]
      simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, L, Q]
    have hLog (n : ℕ) : Integrable (fun x => Real.log (s n x)) (ρs n).toMeasure := by
      have hCont : Continuous (fun x => Real.log (s n x)) :=
        (hs n).log fun x => (hspos n x).ne'
      have hcont : ContinuousOn (fun z : ℝ => ‖Real.log z‖) (Icc (c n / Q n) (C n / Q n)) :=
        (Real.continuousOn_log.mono (t := Icc _ _) fun z hz =>
          ((div_pos (hc n) (hQ n)).trans_le hz.1).ne').norm
      obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hcont
      exact (integrable_const M).mono' hCont.aestronglyMeasurable (ae_of_all _ fun x =>
        hM (mem_image_of_mem _ ⟨div_le_div_of_nonneg_right (hBounds n x).1 (hQ n).le,
          div_le_div_of_nonneg_right (hBounds n x).2 (hQ n).le⟩))
    have hEnt (n : ℕ) : klDiv (ρs n).toMeasure m =
        ENNReal.ofReal ((L n - 1 + Q n) / Q n - Real.log (Q n)) := by
      change klDiv (realDensityMeasure m (s n)) m = _
      have : IsProbabilityMeasure (realDensityMeasure m (s n)) := (ρs n).prop
      rw [klDiv_realDensityMeasure_eq (hs n).measurable
        (ae_of_all _ fun x => (hspos n x).le) (hLog n),
        integral_realDensityMeasure (hs n).measurable.aemeasurable
          (ae_of_all _ fun x => (hspos n x).le)]
      congr 1
      have hIntegrable : Integrable (fun x => Real.log (s n x) * s n x) m :=
        (integrable_realDensityMeasure_iff (hs n).measurable.aemeasurable
          (ae_of_all _ fun x => (hspos n x).le)).mp (hLog n)
      have hFormula (x : X) : Real.log (s n x) * s n x =
          (Real.log (q n x) * q n x) / Q n - Real.log (Q n) * s n x := by
        rw [show s n x = q n x / Q n from rfl, Real.log_div (hqpos n x).ne' (hQ n).ne']
        ring
      have hTerm : Integrable (fun x => (Real.log (q n x) * q n x) / Q n) m := by
        have hE := hIntegrable.add ((hsI n).const_mul (Real.log (Q n)))
        refine hE.congr (ae_of_all _ fun x => ?_)
        change Real.log (s n x) * s n x + Real.log (Q n) * s n x =
          (Real.log (q n x) * q n x) / Q n
        rw [hFormula, sub_add_cancel]
      simp_rw [hFormula]
      rw [integral_sub hTerm ((hsI n).const_mul _), integral_div, integral_const_mul, hsMass n, mul_one]
      simp_rw [mul_comm (Real.log (q n _)) (q n _)]
      rw [hLId n]
    have hK : klDiv ν m = ENNReal.ofReal K := by
      rw [klDiv_eq_lintegral_klFun_of_ac hAC,
        ← ofReal_integral_eq_lintegral_ofReal hrK (ae_of_all _ fun x => klFun_nonneg (hr₀ x))]
    have hLogQ := (Real.continuousAt_log one_ne_zero).tendsto.comp hQlim
    have hT := ((((hLlim.sub_const 1).add hQlim).div hQlim (one_ne_zero : (1 : ℝ) ≠ 0)).sub hLogQ)
    have hT' := (ENNReal.continuous_ofReal.tendsto _).comp hT
    change Tendsto (fun n => klDiv (ρs n).toMeasure m) atTop (𝓝 (klDiv ν m))
    rw [hK]
    simp only [hEnt]
    simp only [Function.comp_def, Pi.div_apply, Real.log_one, sub_add_cancel, div_one, sub_zero] at hT'
    exact hT'

end

end SineBetaDLR

end
