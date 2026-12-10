module

public import SineBetaDLR.PeriodicElectricCompatibilityCotangent

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators Gradient ComplexConjugate

namespace SineBetaDLR

noncomputable section

private theorem norm_exp_twice_I (w : ℂ) :
    ‖Complex.exp (2 * Complex.I * w)‖ = Real.exp (-2 * w.im) := by
  rw [show (2 : ℂ) * Complex.I * w = (2 * w) * Complex.I by ring, Complex.norm_exp_mul_I]
  simp [Complex.mul_im]

private theorem norm_two_mul_sin_exp (w : ℂ) :
    ‖(2 : ℂ) * Complex.sin w‖ =
      Real.exp w.im * ‖1 - Complex.exp (2 * Complex.I * w)‖ := by
  have hExp : Complex.exp (w * Complex.I) =
      Complex.exp (-w * Complex.I) * Complex.exp (2 * Complex.I * w) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have hSin : (2 : ℂ) * Complex.sin w =
      Complex.exp (-w * Complex.I) * (1 - Complex.exp (2 * Complex.I * w)) * Complex.I := by
    rw [Complex.sin, hExp]
    ring
  rw [hSin, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_exp_mul_I, Complex.neg_im, neg_neg]

private theorem norm_cot_add_I_le_exp {w : ℂ} (h : Real.exp (-2 * w.im) ≤ 1 / 2) :
    ‖Complex.cot w + Complex.I‖ ≤ 4 * Real.exp (-2 * w.im) := by
  have hlow : 1 / 2 ≤ ‖1 - Complex.exp (2 * Complex.I * w)‖ := by
    have hb := norm_sub_norm_le (1 : ℂ) (Complex.exp (2 * Complex.I * w))
    rw [norm_one, norm_exp_twice_I] at hb
    linarith
  have hSin : Real.exp w.im / 4 ≤ ‖Complex.sin w‖ := by
    have hEq := norm_two_mul_sin_exp w
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by simp] at hEq
    linarith [mul_le_mul_of_nonneg_left hlow (Real.exp_pos w.im).le]
  have hSin₀ : 0 < ‖Complex.sin w‖ := (by positivity : 0 < Real.exp w.im / 4).trans_le hSin
  have heq : Complex.cot w + Complex.I = Complex.exp (w * Complex.I) / Complex.sin w := by
    rw [Complex.cot, Complex.exp_mul_I]
    field_simp [norm_pos_iff.mp hSin₀]
  rw [heq, norm_div, Complex.norm_exp_mul_I]
  apply (div_le_iff₀ hSin₀).mpr
  calc
    Real.exp (-w.im) = (4 * Real.exp (-2 * w.im)) * (Real.exp w.im / 4) := by
      rw [show (4 * Real.exp (-2 * w.im)) * (Real.exp w.im / 4) =
        Real.exp (-2 * w.im) * Real.exp w.im by ring, ← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hSin (by positivity)

private theorem norm_cot_compensated_le_exp {w : ℂ} (h : Real.exp (-2 * |w.im|) ≤ 1 / 2) :
    ‖Complex.cot w + (if 0 < w.im then Complex.I else -Complex.I)‖ ≤
      4 * Real.exp (-2 * |w.im|) := by
  by_cases hw : 0 < w.im
  · rw [ite_eq_left hw, abs_of_pos hw] at *
    exact norm_cot_add_I_le_exp h
  have hw₀ : w.im ≤ 0 := le_of_not_gt hw
  have h' : Real.exp (-2 * (conj w).im) ≤ 1 / 2 := by
    simpa only [Complex.conj_im, abs_of_nonpos hw₀] using h
  rw [ite_eq_right hw, ← Complex.norm_conj, map_add, map_neg, Complex.conj_I, neg_neg,
    ← Complex.cot_conj]
  simpa only [Complex.conj_im, abs_of_nonpos hw₀] using norm_cot_add_I_le_exp h'

private theorem abs_log_norm_one_sub_le {a : ℂ} (h : ‖a‖ ≤ 1 / 2) :
    |Real.log ‖1 - a‖| ≤ 2 * ‖a‖ := by
  let t := ‖1 - a‖
  have hlo : 1 - ‖a‖ ≤ t := by simpa using norm_sub_norm_le (1 : ℂ) a
  have hhi : t ≤ 1 + ‖a‖ := by simpa using norm_sub_le (1 : ℂ) a
  have ht' : 1 / 2 ≤ t := by linarith
  have ht : 0 < t := (show (0 : ℝ) < 1 / 2 by norm_num).trans_le ht'
  have hup : Real.log t ≤ ‖a‖ := (Real.log_le_sub_one_of_pos ht).trans (by linarith)
  have hneg : -Real.log t ≤ 2 * ‖a‖ := calc
    _ = Real.log t⁻¹ := (Real.log_inv t).symm
    _ ≤ t⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
    _ = (1 - t) / t := by field_simp
    _ ≤ ‖a‖ / t := div_le_div_of_nonneg_right (by linarith) ht.le
    _ ≤ ‖a‖ / (1 / 2) := div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) ht'
    _ = _ := by ring
  exact abs_le.mpr ⟨by linarith, by linarith [norm_nonneg a]⟩

private theorem abs_log_normalized_sin_upper {w : ℂ} (h : Real.exp (-2 * w.im) ≤ 1 / 2) :
    |-Real.log ‖(2 : ℂ) * Complex.sin w‖ + w.im| ≤ 2 * Real.exp (-2 * w.im) := by
  have hA : ‖Complex.exp (2 * Complex.I * w)‖ ≤ 1 / 2 := by rwa [norm_exp_twice_I]
  have ht : ‖1 - Complex.exp (2 * Complex.I * w)‖ ≠ 0 := by
    have hb := norm_sub_norm_le (1 : ℂ) (Complex.exp (2 * Complex.I * w))
    rw [norm_one] at hb
    linarith
  rw [norm_two_mul_sin_exp, Real.log_mul (Real.exp_ne_zero _) ht, Real.log_exp,
    show -(w.im + Real.log ‖1 - Complex.exp (2 * Complex.I * w)‖) + w.im =
      -Real.log ‖1 - Complex.exp (2 * Complex.I * w)‖ by ring, abs_neg]
  simpa only [norm_exp_twice_I] using abs_log_norm_one_sub_le hA

private theorem abs_log_normalized_sin_le {w : ℂ} (h : Real.exp (-2 * |w.im|) ≤ 1 / 2) :
    abs (-Real.log ‖(2 : ℂ) * Complex.sin w‖ + |w.im|) ≤ 2 * Real.exp (-2 * |w.im|) := by
  rcases le_or_gt 0 w.im with hw | hw
  · rw [abs_of_nonneg hw] at *
    exact abs_log_normalized_sin_upper h
  have h' : Real.exp (-2 * (conj w).im) ≤ 1 / 2 := by
    simpa only [Complex.conj_im, abs_of_neg hw] using h
  have hn : ‖(2 : ℂ) * Complex.sin (conj w)‖ = ‖(2 : ℂ) * Complex.sin w‖ := by
    calc
      _ = ‖conj ((2 : ℂ) * Complex.sin w)‖ := by simp [Complex.sin_conj]
      _ = _ := Complex.norm_conj _
  simpa only [hn, Complex.conj_im, abs_of_neg hw] using abs_log_normalized_sin_upper h'

private theorem periodicScaledArgument_im (p u : ℝ) (X : Plane) :
    ((((Real.pi / p : ℝ) : ℂ)) * (planeToComplex X - (u : ℂ))).im = Real.pi / p * X 1 := by
  simp [Complex.mul_im]

private theorem periodicScaledArgument_abs_im {p : ℝ} (hp : 0 < p) (u : ℝ) (X : Plane) :
    |((((Real.pi / p : ℝ) : ℂ)) * (planeToComplex X - (u : ℂ))).im| = Real.pi / p * |X 1| := by
  rw [periodicScaledArgument_im, abs_mul, abs_of_pos (div_pos Real.pi_pos hp)]

private theorem periodicParticleSineFactor_ne_zero_of_ne_axis {p : ℝ} (hp : 0 < p)
    (u : ℝ) {X : Plane} (hX : X 1 ≠ 0) :
    periodicParticleSineFactor p u (planeToComplex X) ≠ 0 := by
  intro hz
  obtain ⟨k, hk⟩ := (periodicParticleSineFactor_eq_zero_iff hp u _).mp hz
  apply hX
  simpa only [planeToComplex_im, Complex.ofReal_im] using congrArg Complex.im hk

/-- At sufficiently large height the neutral field has a bound uniform in the
horizontal coordinate and in every labelled row of length `N`. -/
theorem norm_periodicPlanarField_le_exp {N : ℕ} (hN : 0 < N) (u : Fin N → ℝ) (X : Plane)
    (hsmall : Real.exp (-(2 * Real.pi / (N : ℝ)) * |X 1|) ≤ 1 / 2) :
    ‖periodicPlanarField u X‖ ≤ 4 * Real.pi * Real.exp (-(2 * Real.pi / (N : ℝ)) * |X 1|) := by
  have hp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hc : 0 < Real.pi / (N : ℝ) := div_pos Real.pi_pos hp
  have hX : X 1 ≠ 0 := by
    intro hX
    norm_num [hX] at hsmall
  let c := ((Real.pi / (N : ℝ) : ℝ) : ℂ)
  let w (i : Fin N) := c * (planeToComplex X - (u i : ℂ))
  let B : ℂ := if 0 < X 1 then Complex.I else -Complex.I
  let a := Real.exp (-(2 * Real.pi / (N : ℝ)) * |X 1|)
  have hB : conj B = -B := by
    dsimp [B]
    split_ifs <;> simp [Complex.conj_I]
  have hVertical : planeToComplex planeVerticalVector = Complex.I := by
    rw [planeToComplex, Complex.orthonormalBasisOneI_repr_symm_apply]
    simp [planeVerticalVector]
  have hBg : planeToComplex (planarAxisBackgroundField X) = (Real.pi : ℂ) * B := by
    unfold planarAxisBackgroundField
    rw [map_smul, hVertical]
    dsimp [B]
    split_ifs <;> simp
  have hBgSum : (Real.pi : ℂ) * B = ∑ _i : Fin N, c * B := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp [c]
    push_cast
    field_simp [show (N : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr hN.ne']
  have hP (i : Fin N) : planeToComplex (∇ (periodicPlanarParticlePotential (N : ℝ) (u i)) X) =
      -conj (c * Complex.cot (w i)) :=
    periodicPlanarParticleGradient_complex (N : ℝ) (u i)
      (periodicParticleSineFactor_ne_zero_of_ne_axis hp (u i) hX)
  have hField : planeToComplex (periodicPlanarField u X) =
      ∑ i : Fin N, -conj (c * (Complex.cot (w i) + B)) := by
    rw [periodicPlanarField, map_add, map_sum, hBg, hBgSum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hP, mul_add, map_add, map_mul (starRingEnd ℂ) c B, hB, show conj c = c by simp [c]]
    ring
  have hBound (i : Fin N) : ‖Complex.cot (w i) + B‖ ≤ 4 * a := by
    have hExp : Real.exp (-2 * |(w i).im|) = a := by
      rw [show |(w i).im| = Real.pi / (N : ℝ) * |X 1| from periodicScaledArgument_abs_im hp (u i) X]
      dsimp [a]
      congr 1
      ring
    have hPos : (0 < (w i).im) = (0 < X 1) := by
      apply propext
      rw [show (w i).im = Real.pi / (N : ℝ) * X 1 from periodicScaledArgument_im (N : ℝ) (u i) X]
      exact mul_pos_iff_of_pos_left hc
    have h := norm_cot_compensated_le_exp (w := w i) (hExp.trans_le hsmall)
    simpa only [hExp, hPos, B] using h
  rw [← planeToComplex.norm_map, hField]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin N, (Real.pi / (N : ℝ)) * (4 * a) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_neg, Complex.norm_conj, norm_mul, show ‖c‖ = Real.pi / (N : ℝ) by
        exact (Complex.norm_real _).trans (Real.norm_of_nonneg hc.le)]
      exact mul_le_mul_of_nonneg_left (hBound i) hc.le
    _ = 4 * Real.pi * a := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp

/-- The neutral scalar potential has a uniformly decaying vertical tail for
all horizontal observation points and all labelled rows. -/
theorem abs_periodicElectricPotential_le_exp {N : ℕ} (hN : 0 < N) (u : Fin N → ℝ) (X : Plane)
    (hsmall : Real.exp (-(2 * Real.pi / (N : ℝ)) * |X 1|) ≤ 1 / 2) :
    |periodicElectricPotential u (planeToComplex X)| ≤
      2 * (N : ℝ) * Real.exp (-(2 * Real.pi / (N : ℝ)) * |X 1|) := by
  have hp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let w (i : Fin N) := (((Real.pi / (N : ℝ) : ℝ) : ℂ)) * (planeToComplex X - (u i : ℂ))
  let a := Real.exp (-(2 * Real.pi / (N : ℝ)) * |X 1|)
  have hIm (i : Fin N) : |(w i).im| = Real.pi / (N : ℝ) * |X 1| :=
    periodicScaledArgument_abs_im hp (u i) X
  have hPole (i : Fin N) : abs (-Real.log ‖(2 : ℂ) * Complex.sin (w i)‖ + |(w i).im|) ≤ 2 * a := by
    have hExp : Real.exp (-2 * |(w i).im|) = a := by
      rw [hIm]
      dsimp [a]
      congr 1
      ring
    simpa only [hExp] using abs_log_normalized_sin_le (w := w i) (hExp.trans_le hsmall)
  have hPot : periodicElectricPotential u (planeToComplex X) =
      ∑ i : Fin N, (-Real.log ‖(2 : ℂ) * Complex.sin (w i)‖ + |(w i).im|) := by
    rw [periodicElectricPotential, planeToComplex_im, Finset.sum_add_distrib]
    congr 1
    simp_rw [hIm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [hPot, ← Real.norm_eq_abs]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin N, 2 * a := Finset.sum_le_sum (fun i _ => by
      simpa only [Real.norm_eq_abs] using hPole i)
    _ = 2 * (N : ℝ) * a := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-- Both vertical tails above the height at which the exponential remainder
has modulus at most one half. -/
def periodicVerticalTail (N : ℕ) : Set Plane :=
  {X | Real.log 2 / (2 * Real.pi / (N : ℝ)) ≤ |X 1|}

theorem measurableSet_periodicVerticalTail (N : ℕ) : MeasurableSet (periodicVerticalTail N) := by
  have h1 : Measurable (fun X : Plane => X 1) := (PiLp.continuous_apply 2 _ _).measurable
  exact measurableSet_le measurable_const (by simpa only [Real.norm_eq_abs] using h1.norm)

theorem exp_small_of_mem_periodicVerticalTail {N : ℕ} (hN : 0 < N) {X : Plane}
    (hX : X ∈ periodicVerticalTail N) :
    Real.exp (-(2 * Real.pi / (N : ℝ)) * |X 1|) ≤ 1 / 2 := by
  have hA : 0 < 2 * Real.pi / (N : ℝ) := by positivity
  change Real.log 2 / (2 * Real.pi / (N : ℝ)) ≤ |X 1| at hX
  rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num]
  exact Real.exp_le_exp.mpr (by linarith [(div_le_iff₀ hA).mp hX])


end

end SineBetaDLR

end
