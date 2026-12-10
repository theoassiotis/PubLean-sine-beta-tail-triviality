module

public import SineBetaMom.DiracGreenLeftBoundaryReverse
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

@[expose] public section

open Filter MeasureTheory Matrix Set
open scoped Matrix.Norms.Frobenius Topology

namespace SineBetaMom

private theorem inverse_two_height_le_leftPower {P : DiracPath} {C a η t : ℝ} (hC : 0 < C) (ht : 0 < t)
    (hLow : C⁻¹ * t^(-a+η) ≤ P.y t) :
    (2*P.y t)⁻¹ ≤ (C/2)*t^(a-η) := by
  have hLowPos : 0 < 2 * (C⁻¹ * t^(-a+η)) := by positivity
  refine (inv_anti₀ hLowPos (mul_le_mul_of_nonneg_left hLow (by norm_num))).trans_eq ?_
  rw [show -a+η = -(a-η) by ring, Real.rpow_neg ht.le, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, inv_inv]
  ring

theorem diracGreenVector_left_sq_le_leftPower {P : DiracPath} {C a η t : ℝ} (hC : 0 < C) (ht : 0 < t)
    (hLow : C⁻¹ * t^(-a+η) ≤ P.y t) (i : Fin 2) :
    (diracGreenVector P false t i)^2 ≤ (C/2)*t^(a-η) := by
  have hy : 0 < P.y t := lt_of_lt_of_le (by positivity) hLow
  rw [diracGreenVector_left]
  fin_cases i
  · change (Real.sqrt (2*P.y t))⁻¹ ^ 2 ≤ _
    rw [inv_pow, Real.sq_sqrt (by positivity)]
    exact inverse_two_height_le_leftPower hC ht hLow
  · change (0 : ℝ)^2 ≤ _
    rw [zero_pow (by decide : (2 : ℕ) ≠ 0)]
    positivity

theorem diracGreenVector_right_sq_le_leftPower {P : DiracPath} {C a η t : ℝ} (hC : 0 < C) (ha : 0 ≤ a)
    (hη : 0 ≤ η) (ht : t ∈ Ioc (0 : ℝ) 1) (hLow : C⁻¹ * t^(-a+η) ≤ P.y t)
    (hHigh : P.y t ≤ C * t^(-a-η)) (hX : |P.x t| ≤ C * t^(-a-η)) (i : Fin 2) :
    (diracGreenVector P true t i)^2 ≤ ((C+|P.endpoint|)^2+1)*(C/2)*t^(-a-3*η) := by
  have hy : 0 < P.y t := lt_of_lt_of_le (by positivity [ht.1]) hLow
  have hE : -a-η ≤ 0 := by linarith
  have hPow : 1 ≤ t^(-a-η) := by
    rw [← Real.one_rpow (-a-η)]
    exact Real.rpow_le_rpow_of_nonpos ht.1 ht.2 hE
  have hDelta : |P.x t - P.endpoint| ≤ (C+|P.endpoint|)*t^(-a-η) := by
    have hq := mul_le_mul_of_nonneg_left hPow (abs_nonneg P.endpoint)
    calc
      _ ≤ |P.x t| + |P.endpoint| := abs_sub _ _
      _ ≤ _ := by linarith [mul_add (t^(-a-η)) C |P.endpoint|, add_mul C |P.endpoint| (t^(-a-η))]
  let K := (C+|P.endpoint|)^2
  have hK : 0 ≤ K := sq_nonneg _
  rw [diracGreenVector_right]
  fin_cases i
  · change ((P.x t-P.endpoint)/Real.sqrt (2*P.y t))^2 ≤ _
    rw [div_pow, Real.sq_sqrt (by positivity), div_eq_mul_inv]
    have hSq := pow_le_pow_left₀ (abs_nonneg (P.x t-P.endpoint)) hDelta 2
    rw [sq_abs] at hSq
    calc
      _ ≤ ((C+|P.endpoint|)*t^(-a-η))^2 * ((C/2)*t^(a-η)) :=
        mul_le_mul hSq (inverse_two_height_le_leftPower hC ht.1 hLow) (by positivity) (by positivity)
      _ = K*(C/2)*t^(-a-3*η) := by
        rw [mul_pow, ← Real.rpow_mul_natCast ht.1.le]
        norm_num only [Nat.cast_ofNat]
        calc
          _ = K*(C/2)*(t^((-a-η)*2) * t^(a-η)) := by dsimp [K]; ring
          _ = _ := by rw [← Real.rpow_add ht.1, show (-a-η)*2+(a-η) = -a-3*η by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (by positivity)) (Real.rpow_nonneg ht.1.le _)
  · change (-P.y t/Real.sqrt (2*P.y t))^2 ≤ _
    rw [div_pow, neg_sq, Real.sq_sqrt (by positivity)]
    rw [show (P.y t)^2/(2*P.y t) = P.y t/2 by field_simp [hy.ne']]
    have hY : P.y t / 2 ≤ (C/2)*t^(-a-η) := by linarith
    have hPow' : t^(-a-η) ≤ t^(-a-3*η) := Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by linarith)
    refine hY.trans ((mul_le_mul_of_nonneg_left
      hPow' (by positivity : 0 ≤ C/2)).trans ?_)
    have h1 : 1 ≤ K+1 := le_add_of_nonneg_left hK
    calc
      _ = 1*(C/2)*t^(-a-3*η) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity))
        (Real.rpow_nonneg ht.1.le _)

private theorem ae_diracHilbert_leftPower_interior : ∀ᵐ p ∂diracHilbertVolume, p.1 ∈ Ioo (0 : ℝ) 1 := by
  have he : Ioo (0 : ℝ) 1 =ᵐ[diracTimeVolume] Ico (0 : ℝ) 1 :=
    (Ioo_ae_eq_Ico (μ := volume)).filter_mono (ae_mono Measure.restrict_le_self)
  exact (Measure.quasiMeasurePreserving_fst (μ := diracTimeVolume) (ν := Measure.count)).ae
    ((he.and ae_diracTimeVolume_mem).mono fun _ h => h.1.mpr h.2)

theorem memLp_diracGreenVector_left_of_leftPower {P : DiracPath} {C a η : ℝ} (hC : 0 < C)
    (hPow : -1 < a-η) (hx : Measurable P.x) (hy : Measurable P.y)
    (hLow : ∀ t ∈ Ioo (0 : ℝ) 1, C⁻¹*t^(-a+η) ≤ P.y t) :
    MemLp (fun p : ℝ × Fin 2 => diracGreenVector P false p.1 p.2) 2 diracHilbertVolume := by
  have hM := measurable_diracGreenVector_flat P hx hy false
  have hI : Integrable (fun t : ℝ => (C/2)*t^(a-η)) diracTimeVolume := by
    unfold diracTimeVolume
    rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ico (μ := volume) (a := (0:ℝ)) (b := 1))]
    exact ((intervalIntegral.integrableOn_Ioo_rpow_iff (s := a-η) zero_lt_one).mpr hPow).const_mul _
  apply (memLp_two_iff_integrable_sq hM.aestronglyMeasurable).mpr
  refine (hI.comp_fst (Measure.count : Measure (Fin 2))).mono' (hM.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_diracHilbert_leftPower_interior] with p hp
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact diracGreenVector_left_sq_le_leftPower hC hp.1 (hLow _ hp) p.2

theorem memLp_diracGreenVector_right_on_of_leftPower {P : DiracPath} {C a η s : ℝ} (hC : 0 < C)
    (ha : 0 ≤ a) (hη : 0 ≤ η) (hs : s ∈ Ioo (0 : ℝ) 1) (hx : Measurable P.x) (hy : Measurable P.y)
    (hLow : ∀ t ∈ Ioo (0 : ℝ) 1, C⁻¹*t^(-a+η) ≤ P.y t)
    (hHigh : ∀ t ∈ Ioo (0 : ℝ) 1, P.y t ≤ C*t^(-a-η))
    (hX : ∀ t ∈ Ioo (0 : ℝ) 1, |P.x t| ≤ C*t^(-a-η)) :
    MemLp (fun p : ℝ × Fin 2 => diracGreenVector P true p.1 p.2) 2
      (diracHilbertVolume.restrict (Ioi s ×ˢ univ)) := by
  let M := ((C+|P.endpoint|)^2+1)*(C/2)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hMeas := measurable_diracGreenVector_flat P hx hy true
  apply (memLp_two_iff_integrable_sq hMeas.aestronglyMeasurable).mpr
  refine (integrable_const (M*s^(-a-3*η))).mono' (hMeas.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_diracHilbert_leftPower_interior.filter_mono (ae_mono Measure.restrict_le_self),
    ae_restrict_mem (μ := diracHilbertVolume) (measurableSet_Ioi.prod MeasurableSet.univ)] with p hp hps
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (diracGreenVector_right_sq_le_leftPower hC ha hη ⟨hp.1,hp.2.le⟩ (hLow _ hp) (hHigh _ hp)
    (hX _ hp) p.2).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hs.1 hps.1.le (by linarith)) hM)

end SineBetaMom

end
