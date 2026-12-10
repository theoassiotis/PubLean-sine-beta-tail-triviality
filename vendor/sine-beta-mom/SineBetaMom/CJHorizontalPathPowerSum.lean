module

public import SineBetaMom.CJHorizontalPathFinite
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace SineBetaMom

/-- The uniform power-harmonic sum driving the weighted horizontal variance.
The exponent may be arbitrarily small, as is needed for small β or near the
source's endpoint exponent. -/
theorem cjHorizontal_power_sum_le {p : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1) (N : ℕ) :
    (∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ (p - 1)) ≤ (N : ℝ) ^ p / p := by
  have hAnti : AntitoneOn (fun x : ℝ => x ^ (p - 1)) (Ioc 0 (0 + (N : ℝ))) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos hx.1 hxy (by linarith)
  have hInt : IntegrableOn (fun x : ℝ => x ^ (p - 1)) (Icc 0 (0 + (N : ℝ))) := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le (by positivity)).mp
    exact intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p - 1)
  have h := hAnti.sum_le_integral_of_integrableOn hInt
  simp only [zero_add] at h
  have hIntegral : (∫ x : ℝ in (0 : ℝ)..(N : ℝ), x ^ (p - 1)) = (N : ℝ) ^ p / p := by
    rw [integral_rpow (Or.inl (by linarith : -1 < p - 1)),
      sub_add_cancel, Real.zero_rpow hp.ne', sub_zero]
  rw [hIntegral] at h
  exact h


/-- Uniform variance weight at the exact finite mesh, with the last
preterminal distance 1/N retained rather than replaced by zero. -/
theorem cjHorizontal_mesh_power_harmonic_le {p : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1)
    {N : ℕ} (hN : 0 < N) :
    (∑ j : Fin N, ((((N - j.val : ℕ) : ℝ) / (N : ℝ)) ^ p) /
      ((N - j.val : ℕ) : ℝ)) ≤ 1 / p := by
  have hNr : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNp : 0 < (N : ℝ) ^ p := Real.rpow_pos_of_pos hNr p
  have hTerm (j : Fin N) : ((((N - j.val : ℕ) : ℝ) / (N : ℝ)) ^ p) /
      ((N - j.val : ℕ) : ℝ) = ((N : ℝ) ^ p)⁻¹ * ((N - j.val : ℕ) : ℝ) ^ (p - 1) := by
    have hr : 0 < ((N - j.val : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt j.isLt)
    rw [Real.div_rpow hr.le hNr.le, Real.rpow_sub hr p 1, Real.rpow_one]
    ring
  have hRev : (∑ j : Fin N, ((N - j.val : ℕ) : ℝ) ^ (p - 1)) =
      ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ (p - 1) := by
    calc
      _ = ∑ j : Fin N, ((N - (Fin.rev j).val : ℕ) : ℝ) ^ (p - 1) :=
        (Equiv.sum_comp (Fin.revPerm : Fin N ≃ Fin N) (fun j =>
          ((N - j.val : ℕ) : ℝ) ^ (p - 1))).symm
      _ = ∑ j : Fin N, ((j.val + 1 : ℕ) : ℝ) ^ (p - 1) := by
        apply Finset.sum_congr rfl
        intro j _
        congr 2
        simp only [Fin.val_rev]
        omega
      _ = _ := Fin.sum_univ_eq_sum_range (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (p - 1)) N
  simp_rw [hTerm]
  rw [← Finset.mul_sum, hRev]
  calc
    _ ≤ ((N : ℝ) ^ p)⁻¹ * ((N : ℝ) ^ p / p) :=
      mul_le_mul_of_nonneg_left (cjHorizontal_power_sum_le hp hp₁ N) (inv_nonneg.mpr hNp.le)
    _ = _ := by field_simp [hNp.ne']

end SineBetaMom

end
