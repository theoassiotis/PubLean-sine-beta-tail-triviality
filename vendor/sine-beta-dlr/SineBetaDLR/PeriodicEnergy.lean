module

public import SineBetaDLR.CircularGibbs
public import Mathlib.Analysis.SpecialFunctions.Integrals.Log

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal BigOperators Topology Interval

namespace SineBetaDLR
noncomputable section

def periodicLogSineKernel (p z : ℝ) : ℝ :=
  -Real.log |2 * Real.sin (Real.pi * z / p)|

def periodicNormalization (p : ℝ) : ℝ := Real.log (p / (2 * Real.pi))

/-- The normalized kernel agrees away from the diagonal with
`−log |(p/π) sin(πz/p)|`. Its off-diagonal energy is used below. -/
def normalizedPeriodicKernel (p z : ℝ) : ℝ :=
  periodicLogSineKernel p z - periodicNormalization p

private theorem log_two_sin_eq_on_Ioo {x : ℝ} (hx : x ∈ Ioo 0 Real.pi) :
    Real.log |2 * Real.sin x| = Real.log 2 + Real.log (Real.sin x) := by
  rw [Real.log_abs, Real.log_mul two_ne_zero (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne']

private theorem intervalIntegrable_log_two_sin :
    IntervalIntegrable (fun x : ℝ => Real.log |2 * Real.sin x|) volume 0 Real.pi := by
  apply (intervalIntegrable_const.add intervalIntegrable_log_sin).congr_uIoo
  intro x hx
  have hx' : x ∈ Ioo 0 Real.pi := by simpa only [uIoo_of_le Real.pi_pos.le] using hx
  exact (log_two_sin_eq_on_Ioo hx').symm

private theorem integral_log_two_sin_zero_pi :
    (∫ x in (0 : ℝ)..Real.pi, Real.log |2 * Real.sin x|) = 0 := by
  calc
    _ = ∫ x in (0 : ℝ)..Real.pi, Real.log 2 + Real.log (Real.sin x) :=
      intervalIntegral.integral_congr_Ioo_of_le Real.pi_pos.le (fun _ hx => log_two_sin_eq_on_Ioo hx)
    _ = 0 := by
      rw [intervalIntegral.integral_add (f := fun _ : ℝ => Real.log 2)
        (g := fun x : ℝ => Real.log (Real.sin x)) intervalIntegrable_const intervalIntegrable_log_sin,
        intervalIntegral.integral_const, integral_log_sin_zero_pi]
      simp only [sub_zero, smul_eq_mul]
      ring

theorem periodicLogSineKernel_periodic (p : ℝ) (hp : 0 < p) :
    Function.Periodic (periodicLogSineKernel p) p := by
  intro z
  have harg : Real.pi * (z + p) / p = Real.pi * z / p + Real.pi := by
    field_simp
  simp only [periodicLogSineKernel, harg, Real.sin_add_pi, mul_neg, abs_neg]

theorem periodicLogSineKernel_even (p z : ℝ) :
    periodicLogSineKernel p (-z) = periodicLogSineKernel p z := by
  simp [periodicLogSineKernel, mul_neg, neg_div, Real.sin_neg]

theorem periodicLogSineKernel_intervalIntegrable_zero (p : ℝ) (hp : 0 < p) :
    IntervalIntegrable (periodicLogSineKernel p) volume 0 p := by
  have h := intervalIntegrable_log_two_sin.neg.comp_mul_left (c := Real.pi / p)
  have hend : Real.pi / (Real.pi / p) = p := by field_simp
  change IntervalIntegrable (fun z : ℝ => -Real.log |2 * Real.sin (Real.pi * z / p)|) volume 0 p
  simpa only [zero_div, hend, periodicLogSineKernel, div_mul_eq_mul_div, Pi.neg_apply] using h

theorem periodicLogSineKernel_intervalIntegral_zero (p : ℝ) (hp : 0 < p) :
    (∫ z in (0 : ℝ)..p, periodicLogSineKernel p z) = 0 := by
  have heq : periodicLogSineKernel p = (fun t : ℝ => -Real.log |2 * Real.sin t|) ∘
      (fun z : ℝ => (Real.pi / p) * z) := by
    funext z
    simp only [periodicLogSineKernel, Function.comp_apply]
    congr 3
    ring_nf
  rw [heq]
  change (∫ z in (0 : ℝ)..p, -Real.log |2 * Real.sin ((Real.pi / p) * z)|) = 0
  rw [intervalIntegral.integral_comp_mul_left (f := fun t : ℝ => -Real.log |2 * Real.sin t|)
      (div_ne_zero Real.pi_ne_zero hp.ne'),
    mul_zero, div_mul_cancel₀ _ hp.ne', intervalIntegral.integral_neg,
    integral_log_two_sin_zero_pi]
  simp

/-- The same periodic kernel on the quotient circle of circumference `p`. -/
def circlePeriodicLogSineKernel (p : ℝ) (hp : 0 < p) : AddCircle p → ℝ :=
  (periodicLogSineKernel_periodic p hp).lift

@[simp] theorem circlePeriodicLogSineKernel_coe (p : ℝ) (hp : 0 < p) (x : ℝ) :
    circlePeriodicLogSineKernel p hp (x : AddCircle p) = periodicLogSineKernel p x :=
  Function.Periodic.lift_coe _ _

/-- Mathlib's circle volume has mass `p`; its periodic log-sine mean is zero.
The same conclusion holds after normalizing this volume to Haar probability. -/
theorem circlePeriodicLogSineKernel_integral_zero (p : ℝ) [hp : Fact (0 < p)] :
    (∫ θ : AddCircle p, circlePeriodicLogSineKernel p hp.out θ) = 0 := by
  rw [← AddCircle.integral_preimage p 0]
  simp only [zero_add, circlePeriodicLogSineKernel_coe]
  rw [← intervalIntegral.integral_of_le hp.out.le,
    periodicLogSineKernel_intervalIntegral_zero p hp.out]

theorem circlePeriodicLogSineKernel_haar_integral_zero (p : ℝ) [hp : Fact (0 < p)] :
    (∫ θ : AddCircle p, circlePeriodicLogSineKernel p hp.out θ
      ∂((ENNReal.ofReal p)⁻¹ • (volume : Measure (AddCircle p)))) = 0 := by
  rw [integral_smul_measure, circlePeriodicLogSineKernel_integral_zero]
  simp

theorem normalizedPeriodicKernel_eq_log_scaled_sine (p : ℝ) (hp : 0 < p) (z : ℝ)
    (hz : Real.sin (Real.pi * z / p) ≠ 0) :
    normalizedPeriodicKernel p z = -Real.log |(p / Real.pi) * Real.sin (Real.pi * z / p)| := by
  have hprod : |(p / Real.pi) * Real.sin (Real.pi * z / p)| =
      |2 * Real.sin (Real.pi * z / p)| * (p / (2 * Real.pi)) := by
    rw [abs_mul, abs_mul, abs_of_pos (div_pos hp Real.pi_pos)]
    norm_num
    field_simp
  have hne : |2 * Real.sin (Real.pi * z / p)| ≠ 0 := abs_ne_zero.mpr (mul_ne_zero two_ne_zero hz)
  rw [hprod, Real.log_mul hne (div_ne_zero hp.ne' Real.two_pi_pos.ne')]
  unfold normalizedPeriodicKernel periodicLogSineKernel periodicNormalization
  ring

theorem periodicLogSineKernel_intervalIntegrable (p : ℝ) (hp : 0 < p) (a b : ℝ) :
    IntervalIntegrable (periodicLogSineKernel p) volume a b :=
  (periodicLogSineKernel_periodic p hp).intervalIntegrable₀ hp.ne'
    (periodicLogSineKernel_intervalIntegrable_zero p hp) a b

theorem periodicLogSineKernel_point_background (p : ℝ) (hp : 0 < p) (x : ℝ) :
    (∫ y in Ico 0 p, periodicLogSineKernel p (x - y)) = 0 := by
  rw [setIntegral_congr_set (Ico_ae_eq_Ioc : Ico (0 : ℝ) p =ᵐ[volume] Ioc 0 p),
    ← intervalIntegral.integral_of_le hp.le, intervalIntegral.integral_comp_sub_left]
  have hshift := (periodicLogSineKernel_periodic p hp).intervalIntegral_add_eq (x - p) 0
  rw [sub_add_cancel, zero_add] at hshift
  rw [sub_zero, hshift, periodicLogSineKernel_intervalIntegral_zero p hp]

theorem normalizedPeriodicKernel_point_background (p : ℝ) (hp : 0 < p) (x : ℝ) :
    (∫ y in Ico 0 p, normalizedPeriodicKernel p (x - y)) = -p * periodicNormalization p := by
  have hi : IntegrableOn (fun y => periodicLogSineKernel p (x - y)) (Ico 0 p) volume := by
    change Integrable _ (volume.restrict (Ico 0 p))
    rw [Measure.restrict_congr_set (Ico_ae_eq_Ioc : Ico (0 : ℝ) p =ᵐ[volume] Ioc 0 p)]
    have h := (periodicLogSineKernel_intervalIntegrable p hp (x - p) x).comp_sub_left x
    have h' : IntervalIntegrable (fun y => periodicLogSineKernel p (x - y)) volume 0 p := by
      simpa only [sub_self, sub_sub_cancel] using h.symm
    exact h'.1
  change (∫ y in Ico 0 p, periodicLogSineKernel p (x - y) - periodicNormalization p) = _
  rw [integral_sub hi (integrableOn_const (Metric.isBounded_Ico (0 : ℝ) p).measure_lt_top.ne),
    periodicLogSineKernel_point_background p hp, integral_const]
  simp [Measure.real, Real.volume_Ico, hp.le]

theorem normalizedPeriodicKernel_background_background (p : ℝ) (hp : 0 < p) :
    (∫ x in Ico 0 p, ∫ y in Ico 0 p, normalizedPeriodicKernel p (x - y)) =
      -(p ^ 2) * periodicNormalization p := by
  simp_rw [normalizedPeriodicKernel_point_background p hp]
  rw [integral_const]
  simp [Measure.real, Real.volume_Ico, hp.le]
  ring

private theorem ordered_sum_eq_two_upper {N : ℕ} (f : Fin N → Fin N → ℝ)
    (hsym : ∀ i j, f i j = f j i) :
    (∑ i : Fin N, ∑ j : Fin N, if i ≠ j then f i j else 0) =
      2 * ∑ i : Fin N, ∑ j : Fin N, if i < j then f i j else 0 := by
  have hpoint (i j : Fin N) : (if i ≠ j then f i j else 0) =
      (if i < j then f i j else 0) + (if j < i then f i j else 0) := by
    rcases lt_trichotomy i j with h | h | h
    · simp [h, (ne_of_lt h), not_lt_of_ge h.le]
    · subst j; simp
    · simp [h, (ne_of_gt h), not_lt_of_ge h.le]
  have hrev : (∑ i : Fin N, ∑ j : Fin N, if j < i then f i j else 0) =
      ∑ i : Fin N, ∑ j : Fin N, if i < j then f i j else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hsym j i]
  simp_rw [hpoint, Finset.sum_add_distrib]
  rw [hrev]
  ring

private theorem ordered_sum_const {N : ℕ} (c : ℝ) :
    (∑ i : Fin N, ∑ j : Fin N, if i ≠ j then c else 0) =
      (N : ℝ) ^ 2 * c - (N : ℝ) * c := by
  have hrow (i : Fin N) : (∑ j : Fin N, if i ≠ j then c else 0) = (N : ℝ) * c - c := by
    calc
      _ = ∑ j : Fin N, (c - if i = j then c else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : i = j <;> simp [h]
      _ = _ := by rw [Finset.sum_sub_distrib]; simp [nsmul_eq_mul]
  simp_rw [hrow]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem normalizedPeriodicKernel_atomic_sum {N : ℕ} (p : ℝ) (u : Fin N → ℝ) :
    (∑ i : Fin N, ∑ j : Fin N, if i ≠ j then normalizedPeriodicKernel p (u i - u j) else 0) =
      2 * periodicHamiltonianValue p u -
        ((N : ℝ) ^ 2 - (N : ℝ)) * periodicNormalization p := by
  have hsplit : (∑ i : Fin N, ∑ j : Fin N,
      if i ≠ j then normalizedPeriodicKernel p (u i - u j) else 0) =
      (∑ i : Fin N, ∑ j : Fin N, if i ≠ j then periodicLogSineKernel p (u i - u j) else 0) -
      ∑ i : Fin N, ∑ j : Fin N, if i ≠ j then periodicNormalization p else 0 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i = j <;> simp [hij, normalizedPeriodicKernel]
  rw [hsplit, ordered_sum_const,
    ordered_sum_eq_two_upper (fun i j => periodicLogSineKernel p (u i - u j))
      (fun i j => by rw [← neg_sub (u i) (u j), periodicLogSineKernel_even])]
  change 2 * periodicHamiltonianValue p u -
    ((N : ℝ) ^ 2 * periodicNormalization p - (N : ℝ) * periodicNormalization p) = _
  ring

/-- The point/background expansion with its atomic diagonal explicitly removed. -/
def periodicEnergyValue (N : ℕ) (u : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, ∑ j : Fin N,
    if i ≠ j then normalizedPeriodicKernel (N : ℝ) (u i - u j) else 0) -
    2 * (∑ i : Fin N, ∫ y in Ico 0 (N : ℝ), normalizedPeriodicKernel (N : ℝ) (u i - y)) +
    ∫ x in Ico 0 (N : ℝ), ∫ y in Ico 0 (N : ℝ), normalizedPeriodicKernel (N : ℝ) (x - y)

/-- Equation (31), in labelled real coordinates. -/
theorem periodicEnergyValue_eq_two_hamiltonian (N : ℕ) (hN : 0 < N) (u : Fin N → ℝ) :
    periodicEnergyValue N u = 2 * periodicHamiltonianValue (N : ℝ) u +
      (N : ℝ) * periodicNormalization (N : ℝ) := by
  unfold periodicEnergyValue
  rw [normalizedPeriodicKernel_atomic_sum,
    normalizedPeriodicKernel_background_background (N : ℝ) (Nat.cast_pos.mpr hN)]
  simp_rw [normalizedPeriodicKernel_point_background (N : ℝ) (Nat.cast_pos.mpr hN)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

def periodicCoordinateEnergy (N : ℕ) (u : Fin N → ℝ) : EReal :=
  if Function.Injective (fun i => (u i : AddCircle (N : ℝ))) then
    (periodicEnergyValue N u : EReal) else ⊤

theorem periodicCoordinateEnergy_eq_two_hamiltonian (N : ℕ) (hN : 0 < N) (u : Fin N → ℝ) :
    periodicCoordinateEnergy N u = 2 * periodicCoordinateHamiltonian N u +
      (((N : ℝ) * Real.log ((N : ℝ) / (2 * Real.pi)) : ℝ) : EReal) := by
  unfold periodicCoordinateEnergy periodicCoordinateHamiltonian
  split_ifs
  · rw [periodicEnergyValue_eq_two_hamiltonian N hN]
    norm_cast
  · rw [EReal.mul_top_of_pos (by norm_num : (0 : EReal) < 2), EReal.top_add_coe]

theorem integrable_periodicEnergyValue_gibbs {β : ℝ} (hβ : 0 < β) (N : ℕ) (hN : 0 < N) :
    Integrable (periodicEnergyValue N) (periodicCoordinateGibbs β N) := by
  have := periodicCoordinateGibbs_probability hβ N hN
  have heq : periodicEnergyValue N = fun u => 2 * periodicHamiltonianValue (N : ℝ) u +
      (N : ℝ) * periodicNormalization (N : ℝ) := funext (periodicEnergyValue_eq_two_hamiltonian N hN)
  rw [heq]
  exact ((integrable_periodicHamiltonianValue_gibbs hβ N hN).const_mul 2).add (integrable_const _)

theorem integrable_periodicCoordinateEnergy_toReal {β : ℝ} (hβ : 0 < β) (N : ℕ) (hN : 0 < N) :
    Integrable (fun u => (periodicCoordinateEnergy N u).toReal) (periodicCoordinateGibbs β N) := by
  apply (integrable_periodicEnergyValue_gibbs hβ N hN).congr
  filter_upwards [ae_periodicCoordinateHamiltonian_finite β N hN] with u hu
  have hinj : Function.Injective (fun i => (u i : AddCircle (N : ℝ))) := by
    by_contra h
    simp [periodicCoordinateHamiltonian, h] at hu
  simp [periodicCoordinateEnergy, hinj]

@[simp] theorem periodicEnergyValue_zero (u : Fin 0 → ℝ) : periodicEnergyValue 0 u = 0 := by
  simp [periodicEnergyValue]

@[simp] theorem periodicCoordinateEnergy_zero (u : Fin 0 → ℝ) : periodicCoordinateEnergy 0 u = 0 := by
  have hinj : Function.Injective (fun i => (u i : AddCircle ((0 : ℕ) : ℝ))) :=
    Function.injective_of_subsingleton _
  rw [periodicCoordinateEnergy, ite_eq_left hinj, periodicEnergyValue_zero]
  rfl

theorem integrable_periodicCoordinateEnergy_toReal_all {β : ℝ} (hβ : 0 < β) (N : ℕ) :
    Integrable (fun u => (periodicCoordinateEnergy N u).toReal) (periodicCoordinateGibbs β N) := by
  by_cases hN : N = 0
  · subst N
    simp only [periodicCoordinateEnergy_zero, EReal.toReal_zero]
    exact integrable_zero (Fin 0 → ℝ) ℝ _
  · exact integrable_periodicCoordinateEnergy_toReal hβ N (Nat.pos_of_ne_zero hN)

end
end SineBetaDLR

end
