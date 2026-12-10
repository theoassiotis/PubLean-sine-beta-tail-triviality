module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace SineBetaMom

/-- Grönwall uniqueness for an absolutely continuous finite-dimensional path
whose derivative is bounded by its norm almost everywhere. -/
theorem eq_zero_of_ac_ae_norm_deriv_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {a b C : ℝ} (hab : a ≤ b) {H D : ℝ → ι → ℝ}
    (hH : AbsolutelyContinuousOnInterval H a b) (h₀ : H a = 0)
    (hD : ∀ᵐ t ∂volume, t ∈ Icc a b → HasDerivAt H (D t) t ∧ ‖D t‖ ≤ C*‖H t‖) :
    ∀ t ∈ Icc a b, H t = 0 := by
  let clip (t : ℝ) := max a (min b t)
  have hclip : Continuous clip := continuous_const.max (continuous_const.min continuous_id)
  have hClipMem (t : ℝ) : clip t ∈ Icc a b :=
    ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hClipEq (t : ℝ) (ht : t ∈ Icc a b) : clip t = t := by
    simp [clip, min_eq_right ht.2, max_eq_right ht.1]
  let g (t : ℝ) := ‖H (clip t)‖
  have hCont : Continuous g := by
    have hHC : ContinuousOn H (Icc a b) := by simpa [uIcc_of_le hab] using hH.continuousOn
    exact (hHC.comp_continuous hclip hClipMem).norm
  let G (t : ℝ) := ∫ u in a..t, g u
  have hGD (t : ℝ) : HasDerivAt G (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hCont.intervalIntegrable a t)
      hCont.stronglyMeasurable.stronglyMeasurableAtFilter hCont.continuousAt
  have hNorm (t : ℝ) (ht : t ∈ Icc a b) : ‖H t‖ ≤ C*G t := by
    apply (pi_norm_le_iff_of_nonempty (H t)).mpr
    intro i
    let proj : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have hAC : AbsolutelyContinuousOnInterval (fun u => H u i) a t := by
      apply (proj.lipschitzWith.comp_absolutelyContinuousOnInterval hH).mono
      rw [uIcc_of_le ht.1, uIcc_of_le hab]
      exact Icc_subset_Icc_right ht.2
    have hFTC := hAC.integral_deriv_eq_sub
    simp only [h₀, Pi.zero_apply, sub_zero] at hFTC
    have hBound : ∀ᵐ u ∂volume.restrict (Icc a t),
        ‖deriv (fun s => H s i) u‖ ≤ C*g u := by
      apply (ae_restrict_iff' measurableSet_Icc).mpr
      filter_upwards [hD] with u hu hut
      have hub : u ∈ Icc a b := Icc_subset_Icc_right ht.2 hut
      obtain ⟨hDeriv, hNormD⟩ := hu hub
      rw [(hasDerivAt_pi.mp hDeriv i).deriv]
      change ‖D u i‖ ≤ C*‖H (clip u)‖
      rw [hClipEq u hub]
      exact (norm_le_pi_norm _ i).trans hNormD
    calc
      ‖H t i‖ = ‖∫ u in a..t, deriv (fun s => H s i) u‖ := by rw [hFTC]
      _ ≤ ∫ u in a..t, ‖deriv (fun s => H s i) u‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ ∫ u in a..t, C*g u :=
        intervalIntegral.integral_mono_ae_restrict ht.1 hAC.intervalIntegrable_deriv.norm
          ((hCont.intervalIntegrable a t).const_mul _) hBound
      _ = C*G t := intervalIntegral.integral_const_mul _ _
  have hZG : ∀ t ∈ Icc a b, G t = 0 := by
    apply eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f' := g)
      (fun t _ => (hGD t).continuousAt.continuousWithinAt)
      (fun t _ => (hGD t).hasDerivWithinAt) (by simp [G])
    intro t ht
    have ht' : t ∈ Icc a b := ⟨ht.1,ht.2.le⟩
    have hGnonneg : 0 ≤ G t := intervalIntegral.integral_nonneg ht.1 fun u _ => norm_nonneg _
    change ‖‖H (clip t)‖‖ ≤ C*‖G t‖
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg hGnonneg, hClipEq t ht']
    exact hNorm t ht'
  intro t ht
  apply norm_le_zero_iff.mp
  simpa only [hZG t ht, mul_zero] using hNorm t ht

end SineBetaMom

end
