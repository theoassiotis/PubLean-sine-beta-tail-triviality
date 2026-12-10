module

public import SineBetaMom.ReversedCanonicalGlobal
public import SineBetaMom.DiracGreenContinuous
import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace SineBetaMom

/-- Backward uniqueness for an absolutely continuous finite-dimensional
path with an almost-everywhere linear norm bound on its derivative. -/
theorem eq_zero_of_ac_ae_norm_deriv_le_right {ι : Type*} [Fintype ι] [Nonempty ι]
    {a b C : ℝ} (hab : a ≤ b) {H D : ℝ → ι → ℝ}
    (hH : AbsolutelyContinuousOnInterval H a b) (hb : H b = 0)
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
  let G (r : ℝ) := ∫ u in (b-r)..b, g u
  have hGD (r : ℝ) : HasDerivAt G (g (b-r)) r := by
    have hJ : HasDerivAt (fun t => ∫ u in t..b, g u) (-g (b-r)) (b-r) :=
      intervalIntegral.integral_hasDerivAt_left (hCont.intervalIntegrable (b-r) b)
        hCont.stronglyMeasurable.stronglyMeasurableAtFilter hCont.continuousAt
    have hR : HasDerivAt (fun t : ℝ => b-t) (-1) r := by
      exact (hasDerivAt_id r).const_sub b
    change HasDerivAt ((fun t => ∫ u in t..b, g u) ∘ (fun t : ℝ => b-t)) (g (b-r)) r
    simpa only [smul_eq_mul, mul_neg, mul_one, neg_neg] using hJ.comp r hR
  have hNorm (t : ℝ) (ht : t ∈ Icc a b) : ‖H t‖ ≤ C*(∫ u in t..b, g u) := by
    apply (pi_norm_le_iff_of_nonempty (H t)).mpr
    intro i
    let proj : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have hAC : AbsolutelyContinuousOnInterval (fun u => H u i) t b := by
      apply (proj.lipschitzWith.comp_absolutelyContinuousOnInterval hH).mono
      rw [uIcc_of_le ht.2, uIcc_of_le hab]
      exact Icc_subset_Icc_left ht.1
    have hFTC := hAC.integral_deriv_eq_sub
    simp only [hb, Pi.zero_apply, zero_sub] at hFTC
    have hBound : ∀ᵐ u ∂volume.restrict (Icc t b),
        ‖deriv (fun s => H s i) u‖ ≤ C*g u := by
      apply (ae_restrict_iff' measurableSet_Icc).mpr
      filter_upwards [hD] with u hu hut
      have hua : u ∈ Icc a b := Icc_subset_Icc_left ht.1 hut
      obtain ⟨hDeriv,hNormD⟩ := hu hua
      rw [(hasDerivAt_pi.mp hDeriv i).deriv]
      change ‖D u i‖ ≤ C*‖H (clip u)‖
      rw [hClipEq u hua]
      exact (norm_le_pi_norm _ i).trans hNormD
    calc
      ‖H t i‖ = ‖∫ u in t..b, deriv (fun s => H s i) u‖ := by rw [hFTC,norm_neg]
      _ ≤ ∫ u in t..b, ‖deriv (fun s => H s i) u‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht.2
      _ ≤ ∫ u in t..b, C*g u :=
        intervalIntegral.integral_mono_ae_restrict ht.2 hAC.intervalIntegrable_deriv.norm
          ((hCont.intervalIntegrable t b).const_mul _) hBound
      _ = C*(∫ u in t..b, g u) := intervalIntegral.integral_const_mul _ _
  have hZG : ∀ r ∈ Icc (0:ℝ) (b-a), G r = 0 := by
    apply eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f' := fun r => g (b-r))
      (fun r _ => (hGD r).continuousAt.continuousWithinAt)
      (fun r _ => (hGD r).hasDerivWithinAt) (by simp [G])
    intro r hr
    have ht : b-r ∈ Icc a b := ⟨by linarith [hr.2],by linarith [hr.1]⟩
    have hG_nonneg : 0 ≤ G r :=
      intervalIntegral.integral_nonneg (μ := volume) ht.2 fun _ _ => norm_nonneg _
    change ‖‖H (clip (b-r))‖‖ ≤ C*‖G r‖
    rw [Real.norm_of_nonneg (norm_nonneg _),Real.norm_of_nonneg hG_nonneg,hClipEq _ ht]
    exact hNorm _ ht
  intro t ht
  have hr : b-t ∈ Icc (0:ℝ) (b-a) := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hZ : (∫ u in t..b, g u) = 0 := by
    have h := hZG (b-t) hr
    simpa only [G,sub_sub_cancel] using h
  exact norm_le_zero_iff.mp (by simpa only [hZ,mul_zero] using hNorm t ht)

/-- The reversed canonical solution never vanishes at positive physical
time, including the regular terminal point. -/
theorem reversedDiracUnscale_ne_zero {P : DiracPath} {a : ℝ}
    (ha : 0 ≤ a) (hx : ContinuousOn P.x (Ioc (0:ℝ) 1)) (hy : ContinuousOn P.y (Ioc (0:ℝ) 1))
    (hPos : ∀ t ∈ Ioc (0:ℝ) 1, 0 < P.y t)
    (hA : IntervalIntegrable (reversedDiracWeightedCoefficient P a) volume 0 1)
    (z : ℝ) {g : ReversedCanonicalPath 1}
    (hg : g = ContinuousMap.const _ (1,0) + z • reversedCanonicalVolterra ha zero_le_one hA g)
    {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    reversedDiracUnscale a zero_le_one g t ≠ 0 := by
  let H := reversedDiracUnscale a zero_le_one g
  obtain ⟨hZero,hAC,hDER⟩ := reversedDiracUnscale_spec ha zero_le_one hA z hg
  have h₀ : H 0 0 = 1 := congrFun hZero 0
  have hCont : Continuous (fun t => H t 0) := (continuous_reversedCanonicalExtend zero_le_one g).fst
  have hNear : ∀ᶠ r in 𝓝 (0:ℝ), 0 < H r 0 := by
    have h := hCont.tendsto 0
    rw [h₀] at h
    exact h (Ioi_mem_nhds zero_lt_one)
  obtain ⟨d,hd,hD⟩ := Metric.eventually_nhds_iff_ball.mp hNear
  let s := min (t/2) (d/2)
  have hs : 0 < s := lt_min (half_pos ht.1) (half_pos hd)
  have hst : s < t := (min_le_left _ _).trans_lt (half_lt_self ht.1)
  have hsD : s < d := (min_le_right _ _).trans_lt (half_lt_self hd)
  have hSPos : 0 < H s 0 := hD s (show s ∈ Metric.ball (0:ℝ) d from by
    rw [Metric.mem_ball,dist_zero_right,Real.norm_of_nonneg hs.le]
    exact hsD)
  have hSub : Icc s t ⊆ Ioc (0:ℝ) 1 := fun r hr => ⟨hs.trans_le hr.1,hr.2.trans ht.2⟩
  obtain ⟨C,hC⟩ := exists_diracCanonicalRHS_bound_of_continuousOn P isCompact_Icc
    (hx.mono hSub) (hy.mono hSub) (fun r hr => hPos r (hSub hr)) z
  have hInt : ∀ᵐ r ∂volume, r ∈ Icc s t → r ∈ Ioo (0:ℝ) 1 := by
    filter_upwards [(Ioo_ae_eq_Icc (μ := volume) (a := s) (b := t))] with r hr hrt
    have he := hr.mpr hrt
    exact ⟨hs.trans he.1,he.2.trans_le ht.2⟩
  have hDer : ∀ᵐ r ∂volume, r ∈ Icc s t →
      HasDerivAt H (diracCanonicalRHS P z r (H r)) r ∧
        ‖diracCanonicalRHS P z r (H r)‖ ≤ C*‖H r‖ := by
    filter_upwards [hDER,hInt] with r hr hJ hrt
    exact ⟨hr (hJ hrt),hC r hrt (H r)⟩
  have hAC' : AbsolutelyContinuousOnInterval H s t := by
    apply hAC.mono
    rw [uIcc_of_le hst.le,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc hs.le ht.2
  change H t ≠ 0
  intro hbad
  have hZ := eq_zero_of_ac_ae_norm_deriv_le_right hst.le hAC' hbad hDer s ⟨le_rfl,hst.le⟩
  have hE : H s 0 = 0 := congrFun hZ 0
  linarith

end SineBetaMom

end
