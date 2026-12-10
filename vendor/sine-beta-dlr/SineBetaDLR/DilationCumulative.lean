module

public import SineBetaDLR.DilationIntegrals
public import SineBetaDLR.DilationAlgebra
public import SineBetaDLR.FiniteConfigurations

@[expose] public section

open MeasureTheory Set
open scoped Classical ENNReal BigOperators

namespace SineBetaDLR
noncomputable section

/-- The logarithmic derivative of the interval potential is integrable, despite
its endpoint singularities. -/
theorem intervalIntegrable_log_ratio {L : ℝ} (hL : 0 < L) :
    IntervalIntegrable (fun u : ℝ => Real.log ((L - u) / u)) volume 0 L := by
  have hc : IntervalIntegrable (fun s : ℝ => Real.log (L - s)) volume 0 L := by
    simpa only [sub_zero, sub_self] using
      ((intervalIntegral.intervalIntegrable_log' :
        IntervalIntegrable Real.log volume 0 L).comp_sub_left L).symm
  apply (hc.sub intervalIntegral.intervalIntegrable_log').congr_uIoo
  rw [uIoo_of_le hL.le]
  intro u hu
  exact (Real.log_div (ne_of_gt (sub_pos.mpr hu.2)) (ne_of_gt hu.1)).symm

theorem integrableOn_log_ratio {L : ℝ} (hL : 0 < L) :
    IntegrableOn (fun u : ℝ => Real.log ((L - u) / u)) (box L) := by
  rw [box_of_pos hL]
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mp
    (intervalIntegrable_log_ratio hL)

/-- The first moment of the logarithmic derivative. -/
theorem integral_mul_log_ratio {L : ℝ} (hL : 0 < L) :
    (∫ u in box L, u * Real.log ((L - u)/u)) = -(L ^ 2 / 2) := by
  have hl : IntervalIntegrable Real.log volume 0 L := intervalIntegral.intervalIntegrable_log'
  have hm : IntervalIntegrable (fun u : ℝ => u * Real.log u) volume 0 L :=
    Real.continuous_mul_log.intervalIntegrable 0 L
  have hc : IntervalIntegrable (fun u : ℝ => Real.log (L - u)) volume 0 L := by
    simpa only [sub_zero, sub_self] using (hl.comp_sub_left L).symm
  rw [box_of_pos hL, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hL.le]
  calc
    _ = ∫ u in (0 : ℝ)..L, u * Real.log (L - u) - u * Real.log u := by
      apply intervalIntegral.integral_congr_Ioo_of_le hL.le
      intro u hu
      change u * Real.log ((L - u)/u) = u * Real.log (L - u) - u * Real.log u
      rw [Real.log_div (ne_of_gt (sub_pos.mpr hu.2)) (ne_of_gt hu.1)]
      ring
    _ = (∫ u in (0 : ℝ)..L, (L - u) * Real.log u) -
        (∫ u in (0 : ℝ)..L, u * Real.log u) := by
      have huc : IntervalIntegrable (fun u : ℝ => u * Real.log (L - u)) volume 0 L := by
        simpa using hc.continuousOn_mul continuousOn_id
      rw [intervalIntegral.integral_sub huc hm]
      congr 1
      have he := intervalIntegral.integral_comp_sub_left
        (fun u : ℝ => (L - u) * Real.log u) (a := 0) (b := L) L
      simpa only [sub_sub_cancel, sub_self, sub_zero] using he
    _ = -(L ^ 2 / 2) := by
      have he : (fun u : ℝ => (L - u) * Real.log u) =
          (fun u : ℝ => L * Real.log u - u * Real.log u) := by
        ext u
        ring
      rw [he, intervalIntegral.integral_sub (hl.const_mul L) hm,
        intervalIntegral.integral_const_mul, integral_log, integral_mul_log hL.le]
      simp only [Real.log_zero, zero_mul, sub_zero, add_zero]
      ring

private theorem cumulative_finset_dirac (X : Finset ℝ) (u : ℝ) :
    ((∑ x ∈ X, Measure.dirac x) (Icc 0 u)).toReal =
      ∑ x ∈ X, if x ∈ Icc 0 u then (1 : ℝ) else 0 := by
  rw [Measure.finsetSum_apply]
  rw [ENNReal.toReal_sum (fun x hx => by finiteness)]
  apply Finset.sum_congr rfl
  intro x hx
  simp only [Measure.dirac_apply' x measurableSet_Icc, Set.indicator_apply, Pi.one_apply]
  split_ifs <;> simp

private theorem cumulative_finset_log_ratio_eq {L : ℝ} (hL : 0 < L)
    (X : Finset ℝ) (hX : (X : Set ℝ) ⊆ box L) :
    ∀ u ∈ box L,
      ((∑ x ∈ X, Measure.dirac x) (Icc 0 u)).toReal * Real.log ((L - u)/u) =
      ∑ x ∈ X, (Icc x L).indicator (fun u : ℝ => Real.log ((L - u)/u)) u := by
  intro u hu
  rw [cumulative_finset_dirac, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  have hx0 := (show x ∈ Icc 0 L by simpa [box_of_pos hL] using hX hx).1
  have huL := (show u ∈ Icc 0 L by simpa [box_of_pos hL] using hu).2
  simp only [Set.indicator_apply, mem_Icc]
  by_cases hxu : x ≤ u
  · simp [hx0, huL, hxu]
  · simp [hxu]

private theorem integrableOn_cumulative_log_ratio_finset {L : ℝ} (hL : 0 < L)
    (X : Finset ℝ) (hX : (X : Set ℝ) ⊆ box L) :
    IntegrableOn (fun u : ℝ => ((∑ x ∈ X, Measure.dirac x) (Icc 0 u)).toReal *
      Real.log ((L - u)/u)) (box L) := by
  have hi (x : ℝ) : IntegrableOn
      ((Icc x L).indicator (fun u : ℝ => Real.log ((L - u)/u))) (box L) :=
    (integrableOn_log_ratio hL).indicator measurableSet_Icc
  apply (integrable_finsetSum X (fun x hx => hi x)).congr
  exact ae_restrict_of_forall_mem (measurableSet_box L)
    (fun u hu => (cumulative_finset_log_ratio_eq hL X hX u hu).symm)

/-- Integrating a cumulative count amounts to summing the tail integrals of
individual atoms. Atoms at zero and at the right endpoint are allowed. -/
theorem integral_cumulative_log_ratio_finset {L : ℝ} (hL : 0 < L)
    (X : Finset ℝ) (hX : (X : Set ℝ) ⊆ box L) :
    (∫ u in box L, ((∑ x ∈ X, Measure.dirac x) (Icc 0 u)).toReal *
      Real.log ((L - u)/u)) =
      (X.card : ℝ) * intervalPotential L L - ∑ x ∈ X, intervalPotential L x := by
  have hr := integrableOn_log_ratio hL
  have hi (x : ℝ) : IntegrableOn
      ((Icc x L).indicator (fun u : ℝ => Real.log ((L - u)/u))) (box L) :=
    hr.indicator measurableSet_Icc
  have hc := cumulative_finset_log_ratio_eq hL X hX
  calc
    _ = ∫ u in box L, ∑ x ∈ X,
        (Icc x L).indicator (fun u : ℝ => Real.log ((L - u)/u)) u := by
      apply setIntegral_congr_fun (measurableSet_box L) hc
    _ = ∑ x ∈ X, ∫ u in box L,
        (Icc x L).indicator (fun u : ℝ => Real.log ((L - u)/u)) u :=
      integral_finsetSum X (fun x hx => hi x)
    _ = ∑ x ∈ X, (intervalPotential L L - intervalPotential L x) := by
      apply Finset.sum_congr rfl
      intro x hx
      have hx' : x ∈ Icc 0 L := by simpa [box_of_pos hL] using hX hx
      rw [setIntegral_indicator measurableSet_Icc,
        show box L ∩ Icc x L = Icc x L by
          rw [box_of_pos hL]
          exact inter_eq_right.mpr (Icc_subset_Icc_left hx'.1),
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx'.2,
        integral_log_ratio hL hx'.1 hx'.2]
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]

/-- Integration by parts for a finite simple configuration and a uniform
background of the same total mass, with no restriction on endpoint atoms. -/
theorem centeredPotential_eq_integral_cumulative {L : ℝ} (hL : 0 < L)
    {n : ℕ} (ζ : Configuration) (hζ : ζ ∈ Configuration.fibre (box L) n)
    (hs : ζ.Simple) :
    (∫ x, intervalPotential L x ∂ζ.measure) - (n : ℝ) / L * backgroundEnergy L =
      -(∫ u in box L, ((ζ.measure (Icc 0 u)).toReal - u / L * n) *
        Real.log ((L - u)/u)) := by
  obtain ⟨X, hX, hcard, hrepr⟩ :=
    ζ.exists_finset_sum_dirac_of_inside (measurableSet_box L) hζ.1 hζ.2 hs
  have hi := integrableOn_cumulative_log_ratio_finset hL X hX
  have hu : IntegrableOn (fun u : ℝ => u * Real.log ((L - u)/u)) (box L) := by
    rw [box_of_pos hL]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mp
      ((intervalIntegrable_log_ratio hL).continuousOn_mul continuousOn_id)
  have he : (fun u : ℝ =>
      (((∑ x ∈ X, Measure.dirac x) (Icc 0 u)).toReal - u / L * n) *
        Real.log ((L - u)/u)) =
      (fun u : ℝ => ((∑ x ∈ X, Measure.dirac x) (Icc 0 u)).toReal *
        Real.log ((L - u)/u) - (n : ℝ) / L * (u * Real.log ((L - u)/u))) := by
    ext u
    ring
  have hsum : (∫ x, intervalPotential L x ∂(∑ x ∈ X, Measure.dirac x)) =
      ∑ x ∈ X, intervalPotential L x := by
    simpa only [id_eq] using integral_finset_dirac X id (intervalPotential L)
  rw [hrepr, hsum, he,
    integral_sub hi (hu.const_mul ((n : ℝ)/L)), integral_const_mul,
    integral_cumulative_log_ratio_finset hL X hX, integral_mul_log_ratio hL,
    hcard, backgroundEnergy_eq hL, intervalPotential_eq hL]
  simp only [sub_self, Real.log_zero, mul_zero, sub_zero]
  field_simp
  ring

/-- The neutral-scale cumulative representation in Section 3.2, equation (25). -/
theorem dilationStatistic_eq_integral_cumulative {n : ℕ} (hn : 0 < n)
    (ζ : Configuration) (hζ : ζ ∈ Configuration.fibre (box n) n) (hs : ζ.Simple) :
    dilationStatistic n ζ =
      -(∫ u in box n, ((ζ.measure (Icc 0 u)).toReal - u) *
        Real.log (((n : ℝ) - u)/u)) := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have he := centeredPotential_eq_integral_cumulative hnR ζ hζ hs
  rw [div_self hnR.ne', one_mul] at he
  simpa only [dilationStatistic, div_mul_cancel₀ _ hnR.ne'] using he

/-- Neutral dilation turns the centered potential at scale `L` into the
neutral dilation statistic. -/
theorem dilationStatistic_dilate_eq_centeredPotential {a L : ℝ}
    (ha : 0 < a) (hL : 0 < L) {n : ℕ} (han : a * L = (n : ℝ))
    (η : Configuration) (hη : η ∈ Configuration.fibre (box L) n) (hs : η.Simple) :
    dilationStatistic n (η.dilate a ha) =
      a * ((∫ x, intervalPotential L x ∂η.measure) - a * backgroundEnergy L) := by
  obtain ⟨X, hX, hcard, hrepr⟩ :=
    η.exists_finset_sum_dirac_of_inside (measurableSet_box L) hη.1 hη.2 hs
  have hdrepr := Configuration.dilate_measure_eq_finset_dirac hrepr ha
  have hsum : (∫ x, intervalPotential L x ∂(∑ x ∈ X, Measure.dirac x)) =
      ∑ x ∈ X, intervalPotential L x := by
    simpa only [id_eq] using integral_finset_dirac X id (intervalPotential L)
  rw [dilationStatistic, ← han, hdrepr,
    integral_finset_dirac X (fun x => a * x) (intervalPotential (a * L)), hrepr, hsum]
  simp_rw [intervalPotential_mul ha hL]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    hcard, ← han, backgroundEnergy_eq (mul_pos ha hL), backgroundEnergy_eq hL,
    Real.log_mul ha.ne' hL.ne']
  ring

/-- Equation (25) in the original coordinates, with uniform density `n/L`. -/
theorem dilationStatistic_dilate_eq_integral_cumulative {L : ℝ} (hL : 0 < L)
    {n : ℕ} (hn : 0 < n) (η : Configuration)
    (hη : η ∈ Configuration.fibre (box L) n) (hs : η.Simple) :
    dilationStatistic n (η.dilate ((n : ℝ) / L) (div_pos (Nat.cast_pos.mpr hn) hL)) =
      -((n : ℝ) / L) *
        (∫ s in box L, ((η.measure (Icc 0 s)).toReal - s / L * n) *
          Real.log ((L - s)/s)) := by
  rw [dilationStatistic_dilate_eq_centeredPotential
    (div_pos (Nat.cast_pos.mpr hn) hL) hL
    (div_mul_cancel₀ (n : ℝ) hL.ne') η hη hs,
    centeredPotential_eq_integral_cumulative hL η hη hs]
  ring

end
end SineBetaDLR
end
