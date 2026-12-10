module

public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace SineBetaMom

/-- The scaled primitive of the second, vanishing coordinate of a
canonical solution at a singular left endpoint. -/
noncomputable def reversedCanonicalPrimitive (a : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  t ^ (-a) * ∫ s in 0..t, s ^ a * f s

@[simp] theorem reversedCanonicalPrimitive_zero (a : ℝ) (f : ℝ → ℝ) :
    reversedCanonicalPrimitive a f 0 = 0 := by simp [reversedCanonicalPrimitive]

@[simp] theorem reversedCanonicalPrimitive_zero_exponent (f : ℝ → ℝ) (t : ℝ) :
    reversedCanonicalPrimitive 0 f t = ∫ s in 0..t, f s := by simp [reversedCanonicalPrimitive]

theorem intervalIntegrable_reversedCanonical_weightedIntegrand {a T : ℝ}
    (ha : 0 ≤ a) (hT : 0 ≤ T) {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 T) :
    IntervalIntegrable (fun s => s ^ a * f s) volume 0 T := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
  have hF := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp hf
  refine (hF.norm.const_mul (T^a)).mono' ((measurable_id.pow_const a).aestronglyMeasurable.mul hF.1) ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := T))] with s hs
  have hx := Real.rpow_le_rpow hs.1 hs.2 ha
  rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hs.1 _)]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

theorem norm_reversedCanonicalPrimitive_le {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 t) :
    ‖reversedCanonicalPrimitive a f t‖ ≤ ∫ s in 0..t, ‖f s‖ := by
  rcases eq_or_lt_of_le ht with he | hp
  · rw [← he]
    simp
  have hW := intervalIntegrable_reversedCanonical_weightedIntegrand ha ht hf
  have htNonneg := Real.rpow_nonneg ht (-a)
  have hCancel : t^(-a) * t^a = 1 := by rw [← Real.rpow_add hp, neg_add_cancel, Real.rpow_zero]
  calc
    _ = t^(-a) * ‖∫ s in 0..t, s^a * f s‖ := by
      rw [reversedCanonicalPrimitive, norm_mul, Real.norm_of_nonneg htNonneg]
    _ ≤ t^(-a) * ∫ s in 0..t, ‖s^a * f s‖ :=
      mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm ht) htNonneg
    _ = ∫ s in 0..t, t^(-a) * ‖s^a * f s‖ := (intervalIntegral.integral_const_mul _ _).symm
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_on ht (hW.norm.const_mul _) hf.norm
      intro s hs
      have hPow := Real.rpow_le_rpow hs.1 hs.2 ha
      have hRatio : t^(-a)*s^a ≤ 1 :=
        (mul_le_mul_of_nonneg_left hPow htNonneg).trans_eq hCancel
      rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hs.1 _), ← mul_assoc]
      exact mul_le_of_le_one_left (norm_nonneg _) hRatio

theorem continuousOn_reversedCanonicalPrimitive {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 T) :
    ContinuousOn (reversedCanonicalPrimitive a f) (Icc 0 T) := by
  have hZ : (0:ℝ) ∈ uIcc 0 T := left_mem_uIcc
  have hW := intervalIntegral.continuousOn_primitive_interval'
    (intervalIntegrable_reversedCanonical_weightedIntegrand ha hT hf) hZ
  have hN := intervalIntegral.continuousOn_primitive_interval' hf.norm hZ
  rw [uIcc_of_le hT] at hW hN
  intro t ht
  rcases eq_or_lt_of_le ht.1 with he | hPos
  · subst t
    apply Metric.continuousWithinAt_iff.mpr
    intro ε hε
    obtain ⟨δ,hδ,hBound⟩ := Metric.continuousWithinAt_iff.mp (hN 0 ht) ε hε
    refine ⟨δ,hδ,fun s hs hNear => ?_⟩
    have hh := hBound hs hNear
    have hInt₀ := intervalIntegral.integral_nonneg (μ := volume) hs.1 (fun u _ => norm_nonneg (f u))
    rw [intervalIntegral.integral_same, dist_zero_right, Real.norm_of_nonneg hInt₀] at hh
    have hSub : uIcc 0 s ⊆ uIcc 0 T := by
      rw [uIcc_of_le hs.1, uIcc_of_le hT]
      exact Icc_subset_Icc le_rfl hs.2
    rw [reversedCanonicalPrimitive_zero, dist_zero_right]
    exact (norm_reversedCanonicalPrimitive_le ha hs.1 (hf.mono_set hSub)).trans_lt hh
  · exact (Real.continuousAt_rpow_const t (-a) (Or.inl hPos.ne')).continuousWithinAt.mul (hW t ht)

theorem reversedCanonicalPrimitive_add {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 t) (hg : IntervalIntegrable g volume 0 t) :
    reversedCanonicalPrimitive a (fun s => f s + g s) t =
      reversedCanonicalPrimitive a f t + reversedCanonicalPrimitive a g t := by
  simp only [reversedCanonicalPrimitive, mul_add]
  rw [intervalIntegral.integral_add (intervalIntegrable_reversedCanonical_weightedIntegrand ha ht hf)
    (intervalIntegrable_reversedCanonical_weightedIntegrand ha ht hg), mul_add]

theorem reversedCanonicalPrimitive_const_mul (a c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    reversedCanonicalPrimitive a (fun s => c * f s) t =
      c * reversedCanonicalPrimitive a f t := by
  unfold reversedCanonicalPrimitive
  simp_rw [show ∀ s, s^a*(c*f s) = c*(s^a*f s) from fun s => by ring]
  rw [intervalIntegral.integral_const_mul]
  ring

end SineBetaMom

end
