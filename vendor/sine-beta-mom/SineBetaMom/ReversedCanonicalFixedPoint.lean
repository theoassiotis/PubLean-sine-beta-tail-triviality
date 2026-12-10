module

public import SineBetaMom.ReversedCanonicalVolterra
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

open Filter Function MeasureTheory Set
open scoped Interval Topology

namespace SineBetaMom

section FixedPoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Picard map with a fixed left normalization and spectral parameter. -/
def reversedCanonicalPicard (L : E →L[ℝ] E) (u : E) (z : ℝ) (g : E) : E := u + z • L g

omit [CompleteSpace E] in
theorem contractingWith_reversedCanonicalPicard (L : E →L[ℝ] E) (u : E) {z : ℝ}
    (hz : |z| * ‖L‖ < 1) :
    ContractingWith (|z| * ‖L‖).toNNReal (reversedCanonicalPicard L u z) := by
  have hk : 0 ≤ |z| * ‖L‖ := mul_nonneg (abs_nonneg _) (norm_nonneg _)
  refine ⟨?_, LipschitzWith.of_dist_le_mul (fun x y => ?_)⟩
  · apply NNReal.coe_lt_coe.mp
    simpa only [Real.coe_toNNReal _ hk, NNReal.coe_one] using hz
  · rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hk]
    have he : reversedCanonicalPicard L u z x - reversedCanonicalPicard L u z y = z • L (x-y) := by
      simp [reversedCanonicalPicard, map_sub, smul_sub]
    rw [he, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (L.le_opNorm (x-y)) (abs_nonneg _)

/-- The unique normalized fixed point on an interval where the weighted
Volterra mass is small enough for the given spectral parameter. -/
noncomputable def reversedCanonicalFixedPoint (L : E →L[ℝ] E) (u : E) (z : ℝ)
    (hz : |z| * ‖L‖ < 1) : E :=
  (contractingWith_reversedCanonicalPicard L u hz).fixedPoint (reversedCanonicalPicard L u z)

theorem reversedCanonicalFixedPoint_eq (L : E →L[ℝ] E) (u : E) (z : ℝ)
    (hz : |z| * ‖L‖ < 1) :
    reversedCanonicalFixedPoint L u z hz = u + z • L (reversedCanonicalFixedPoint L u z hz) :=
  (contractingWith_reversedCanonicalPicard L u hz).fixedPoint_isFixedPt.eq.symm

theorem reversedCanonicalFixedPoint_unique (L : E →L[ℝ] E) (u : E) (z : ℝ)
    (hz : |z| * ‖L‖ < 1) {g : E} (hg : g = u + z • L g) :
    g = reversedCanonicalFixedPoint L u z hz :=
  (contractingWith_reversedCanonicalPicard L u hz).fixedPoint_unique hg.symm

theorem norm_reversedCanonicalFixedPoint_le (L : E →L[ℝ] E) (u : E) (z : ℝ)
    (hz : |z| * ‖L‖ < 1) : ‖reversedCanonicalFixedPoint L u z hz‖ ≤ ‖u‖ / (1 - |z| *‖L‖) := by
  have h := (contractingWith_reversedCanonicalPicard L u hz).dist_fixedPoint_le 0
  simpa only [reversedCanonicalFixedPoint, reversedCanonicalPicard, map_zero, smul_zero, add_zero,
    dist_zero_left, Real.coe_toNNReal _ (mul_nonneg (abs_nonneg _) (norm_nonneg _))] using h

/-- Uniform local spectral dependence from the same Volterra contraction.
The proof involves only the weighted operator norm. -/
theorem norm_reversedCanonicalFixedPoint_sub_le (L : E →L[ℝ] E) (u : E) {z w : ℝ}
    (hz : |z| * ‖L‖ < 1) (hw : |w| * ‖L‖ < 1) :
    ‖reversedCanonicalFixedPoint L u z hz - reversedCanonicalFixedPoint L u w hw‖ ≤
      |z-w| * (‖L‖ * (‖u‖/(1 - |w| *‖L‖))) / (1 - |z| *‖L‖) := by
  let X := reversedCanonicalFixedPoint L u z hz
  let Y := reversedCanonicalFixedPoint L u w hw
  have hD := (contractingWith_reversedCanonicalPicard L u hz).dist_fixedPoint_le Y
  have hY := reversedCanonicalFixedPoint_eq L u w hw
  have hYn := norm_reversedCanonicalFixedPoint_le L u w hw
  change Y = u + w • L Y at hY
  have hR : Y - reversedCanonicalPicard L u z Y = (w-z) • L Y := by
    calc
      _ = (u + w • L Y) - reversedCanonicalPicard L u z Y :=
        congrArg (fun v => v - reversedCanonicalPicard L u z Y) hY
      _ = _ := by simp [reversedCanonicalPicard, sub_smul]
  change ‖X-Y‖ ≤ _
  calc
    _ = dist Y X := by rw [dist_comm, dist_eq_norm]
    _ ≤ dist Y (reversedCanonicalPicard L u z Y) / (1 - |z| *‖L‖) := by
      simpa only [X, reversedCanonicalFixedPoint,
        Real.coe_toNNReal _ (mul_nonneg (abs_nonneg _) (norm_nonneg _))] using hD
    _ = |z-w| * ‖L Y‖ / (1 - |z| *‖L‖) := by rw [dist_eq_norm, hR, norm_smul, Real.norm_eq_abs, abs_sub_comm]
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((L.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hYn (norm_nonneg _))) (abs_nonneg _)) (sub_nonneg.mpr hz.le)

end FixedPoint

/-- Any bounded spectral window admits a positive cutoff on which the
weighted canonical integral map is a strict contraction for the whole
window. -/
theorem exists_reversedCanonicalVolterra_mass_window {T : ℝ} (hT : 0 < T)
    {A : ℝ → ReversedCanonicalCoefficient} (hA : IntervalIntegrable A volume 0 T) (B : ℝ) :
    ∃ t ∈ Ioc (0:ℝ) T, |B| * (∫ s in 0..t, ‖A s‖) < 1 := by
  have hC := intervalIntegral.continuousOn_primitive_interval' hA.norm
    (left_mem_uIcc : (0:ℝ) ∈ uIcc 0 T)
  rw [uIcc_of_le hT.le] at hC
  have hC₀ : ContinuousWithinAt (fun t => ∫ s in 0..t, ‖A s‖) (Icc 0 T) 0 :=
    hC 0 ⟨le_rfl,hT.le⟩
  have hBC : ContinuousWithinAt (fun t => |B| * ∫ s in 0..t, ‖A s‖) (Icc 0 T) 0 :=
    continuousWithinAt_const.mul hC₀
  obtain ⟨d,hd,hD⟩ := Metric.continuousWithinAt_iff.mp hBC (1:ℝ) zero_lt_one
  let t := min (T/2) (d/2)
  have ht₀ : 0 < t := lt_min (half_pos hT) (half_pos hd)
  have htT : t ≤ T := (min_le_left _ _).trans (half_le_self hT.le)
  have htD : dist t 0 < d := by
    rw [dist_zero_right, Real.norm_of_nonneg ht₀.le]
    exact (min_le_right _ _).trans_lt (half_lt_self hd)
  refine ⟨t,⟨ht₀,htT⟩,?_⟩
  have he := hD (show t ∈ Icc (0:ℝ) T from ⟨ht₀.le,htT⟩) htD
  have hN : 0 ≤ |B| * (∫ s in 0..t, ‖A s‖) :=
    mul_nonneg (abs_nonneg _) (reversedCanonicalVolterraMass_nonneg ht₀.le A)
  simpa only [intervalIntegral.integral_same, mul_zero, dist_zero_right, Real.norm_of_nonneg hN] using he

end SineBetaMom

end
