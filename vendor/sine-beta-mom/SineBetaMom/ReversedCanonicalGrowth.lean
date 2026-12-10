module

public import SineBetaMom.ReversedCanonicalCoefficient
public import SineBetaMom.FiniteJacobiCanonicalRealODE

@[expose] public section

open Filter Matrix MeasureTheory Set
open scoped Interval Matrix

namespace SineBetaMom

private theorem intervalIntegrable_reversedCanonical_of_powerBound {T C r : ℝ}
    (hT : 0 ≤ T) (hr : -1 < r) {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioc 0 T)))
    (hF : ∀ t ∈ Ioc 0 T, |f t| ≤ C * t^r) :
    IntervalIntegrable f volume 0 T := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp
    ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := T) hr).const_mul C)
  apply hi.mono' hf
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := T))] with t ht
  exact hF t ht

/-- The exact weighted coefficient is integrable near the reversed
left endpoint under the standard power envelopes. No restriction on the
growth exponent a enters. -/
theorem intervalIntegrable_reversedDiracWeightedCoefficient_of_powerBounds {P : DiracPath} {a η T C : ℝ}
    (hT : 0 ≤ T) (hC : 0 < C) (hη₃ : 3*η < 1)
    (hx : Measurable P.x) (hy : Measurable P.y)
    (hLower : ∀ t ∈ Ioc (0:ℝ) T, C⁻¹*t^(-a+η) ≤ P.y t)
    (hUpper : ∀ t ∈ Ioc (0:ℝ) T, P.y t ≤ C*t^(-a-η))
    (hX : ∀ t ∈ Ioc (0:ℝ) T, |P.x t| ≤ C*t^(-a-η)) :
    IntervalIntegrable (reversedDiracWeightedCoefficient P a) volume 0 T := by
  have hPos (t : ℝ) (ht : t ∈ Ioc (0:ℝ) T) : 0 < P.y t :=
    (mul_pos (inv_pos.mpr hC) (Real.rpow_pos_of_pos ht.1 _)).trans_le (hLower t ht)
  have hInv (t : ℝ) (ht : t ∈ Ioc (0:ℝ) T) : (P.y t)⁻¹ ≤ C*t^(a-η) := by
    calc
      _ ≤ (C⁻¹*t^(-a+η))⁻¹ := inv_anti₀
        (mul_pos (inv_pos.mpr hC) (Real.rpow_pos_of_pos ht.1 _)) (hLower t ht)
      _ = _ := by
        rw [mul_inv, inv_inv, ← Real.rpow_neg ht.1.le]
        congr 2
        ring
  let f00 (t : ℝ) := t^(-a)*(1/(2*P.y t))
  let f01 (t : ℝ) := -P.x t/(2*P.y t)
  let f11 (t : ℝ) := t^a*((P.x t)^2+(P.y t)^2)/(2*P.y t)
  have hm00 : Measurable f00 := by dsimp [f00]; fun_prop
  have hm01 : Measurable f01 := by dsimp [f01]; fun_prop
  have hm11 : Measurable f11 := by dsimp [f11]; fun_prop
  have hb00 (t : ℝ) (ht : t ∈ Ioc (0:ℝ) T) : |f00 t| ≤ (C/2)*t^(-η) := by
    have htP := ht.1
    rw [abs_of_nonneg (show 0 ≤ f00 t by dsimp [f00]; positivity [hPos t ht])]
    calc
      f00 t = (t^(-a)/2)*(P.y t)⁻¹ := by dsimp [f00]; rw [div_eq_mul_inv (1:ℝ), mul_inv]; ring
      _ ≤ (t^(-a)/2)*(C*t^(a-η)) := mul_le_mul_of_nonneg_left (hInv t ht) (by positivity)
      _ = _ := by
        rw [show -η = -a+(a-η) by ring, Real.rpow_add htP]
        ring
  have hb01 (t : ℝ) (ht : t ∈ Ioc (0:ℝ) T) : |f01 t| ≤ (C^2/2)*t^(-2*η) := by
    have htP := ht.1
    dsimp [f01]
    rw [abs_div, abs_neg, abs_of_nonneg (by positivity [hPos t ht] : 0 ≤ 2*P.y t)]
    calc
      _ = (|P.x t|/2)*(P.y t)⁻¹ := by rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
      _ ≤ (C*t^(-a-η)/2)*(C*t^(a-η)) :=
        mul_le_mul (div_le_div_of_nonneg_right (hX t ht) (by norm_num))
          (hInv t ht) (inv_pos.mpr (hPos t ht)).le (by positivity)
      _ = _ := by
        rw [show -2*η = (-a-η)+(a-η) by ring, Real.rpow_add htP]
        ring
  have hb11 (t : ℝ) (ht : t ∈ Ioc (0:ℝ) T) : |f11 t| ≤ C^3*t^(-3*η) := by
    have htP := ht.1
    have hyP := hPos t ht
    have hS : (P.x t)^2+(P.y t)^2 ≤ 2*(C*t^(-a-η))^2 := by
      have hx2 := pow_le_pow_left₀ (abs_nonneg (P.x t)) (hX t ht) 2
      rw [sq_abs] at hx2
      have hy2 := pow_le_pow_left₀ hyP.le (hUpper t ht) 2
      linarith
    rw [abs_of_nonneg (show 0 ≤ f11 t by dsimp [f11]; positivity)]
    calc
      f11 t = (t^a*((P.x t)^2+(P.y t)^2)/2)*(P.y t)⁻¹ := by
        dsimp [f11]
        rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]
        ring
      _ ≤ (t^a*(2*(C*t^(-a-η))^2)/2)*(C*t^(a-η)) :=
        mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hS (by positivity)) (by norm_num))
          (hInv t ht) (by positivity) (by positivity)
      _ = _ := by
        rw [show -3*η = a+((-a-η)+(-a-η))+(a-η) by ring,
          Real.rpow_add htP, Real.rpow_add htP, Real.rpow_add htP]
        ring
  have hi00 := intervalIntegrable_reversedCanonical_of_powerBound hT (show -1 < -η by linarith)
    hm00.aestronglyMeasurable hb00
  have hi01 := intervalIntegrable_reversedCanonical_of_powerBound hT (show -1 < -2*η by linarith)
    hm01.aestronglyMeasurable hb01
  have hi11 := intervalIntegrable_reversedCanonical_of_powerBound hT (show -1 < -3*η by linarith)
    hm11.aestronglyMeasurable hb11
  have hEq : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) T),
      diracHamiltonian P t =
        !![1/(2*P.y t), -P.x t/(2*P.y t);
          -P.x t/(2*P.y t), ((P.x t)^2+(P.y t)^2)/(2*P.y t)] :=
    (ae_restrict_mem measurableSet_Ioc).mono fun t ht => diracHamiltonian_eq_entries_of_pos (hPos t ht)
  apply intervalIntegrable_reversedDiracWeightedCoefficient hT
  · apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
    apply ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hi00).congr
    exact hEq.mono fun t ht => by simp [f00,ht]
  · apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
    apply ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hi01).congr
    exact hEq.mono fun t ht => by simp [f01,ht]
  · apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
    apply ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hi01).congr
    exact hEq.mono fun t ht => by simp [f01,ht]
  · apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
    apply ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hi11).congr
    exact hEq.mono fun t ht => by simp [f11,ht,div_eq_mul_inv,mul_assoc]

end SineBetaMom

end
