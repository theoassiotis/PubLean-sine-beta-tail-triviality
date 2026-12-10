module

public import SineBetaTailTriviality.ClosedParticleGradient
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! Time averages give differentiable orbits. Polarization identifies the
mixed derivatives from the common quadratic form, so the inner product of two
averaged orbits at complementary times is constant. -/

@[expose] public section

namespace SineBetaTailTriviality
namespace PaperSemigroup

open Filter MeasureTheory Set
open scoped NNReal RealInnerProductSpace Topology

noncomputable section

variable {P : SineBetaDLR.PointProcess}

private def orbit (T : PaperSemigroup P) (f : L2 P) (t : ℝ) : L2 P :=
  T.apply t.toNNReal f

private theorem continuous_orbit (T : PaperSemigroup P) (f : L2 P) :
    Continuous (T.orbit f) :=
  (T.stronglyContinuous f).comp continuous_real_toNNReal

private def orbitIntegral (T : PaperSemigroup P) (f : L2 P) (a s : ℝ) : L2 P :=
  ∫ r in s..s + a, T.orbit f r

private theorem apply_orbitIntegral (T : PaperSemigroup P) (f : L2 P) (a s : ℝ≥0) :
    T.apply s (T.orbitIntegral f a 0) = T.orbitIntegral f a s := by
  have hcont := T.continuous_orbit f
  unfold orbitIntegral
  simp only [zero_add]
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ (hcont.intervalIntegrable _ _)]
  calc
    _ = ∫ r in (0 : ℝ)..(a : ℝ), T.orbit f (r + s) := by
      apply intervalIntegral.integral_congr
      intro r hr
      have hr0 : 0 ≤ r := by
        rw [uIcc_of_le (NNReal.coe_nonneg a)] at hr
        exact hr.1
      simp only [orbit, ← T.add, Real.toNNReal_add hr0 (NNReal.coe_nonneg s),
        Real.toNNReal_coe, add_comm s]
    _ = _ := by
      simpa only [zero_add, add_comm (a : ℝ) (s : ℝ)] using
        (intervalIntegral.integral_comp_add_right (T.orbit f) (s : ℝ) (a := 0) (b := a))

private theorem hasDerivAt_orbitIntegral (T : PaperSemigroup P) (f : L2 P) (a s : ℝ) :
    HasDerivAt (T.orbitIntegral f a) (T.orbit f (s + a) - T.orbit f s) s := by
  have hcont := T.continuous_orbit f
  have primitive (u : ℝ) :
      HasDerivAt (fun z => ∫ r in (0 : ℝ)..z, T.orbit f r) (T.orbit f u) u :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
      hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
  have heq (u : ℝ) :
      T.orbitIntegral f a u = (∫ r in (0 : ℝ)..u + a, T.orbit f r) -
        (∫ r in (0 : ℝ)..u, T.orbit f r) :=
    eq_sub_of_add_eq (by
      rw [add_comm]
      exact intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _))
  rw [show T.orbitIntegral f a = _ from funext heq]
  exact ((primitive (s + a)).comp_add_const s a).sub (primitive s)

private def formDifference (T : PaperSemigroup P) (x : L2 P) (h : ℝ≥0) : L2 P :=
  (h : ℝ)⁻¹ • (x - T.apply h x)

private theorem tendsto_coe_nhdsGT_zero :
    Tendsto ((↑) : ℝ≥0 → ℝ) (𝓝[>] 0) (𝓝[>] (0 : ℝ)) :=
  tendsto_nhdsWithin_iff.2
    ⟨by
      have h := NNReal.continuous_coe.continuousAt (x := (0 : ℝ≥0))
      exact h.tendsto.mono_left nhdsWithin_le_nhds,
      mem_of_superset self_mem_nhdsWithin (fun _ h => NNReal.coe_pos.mpr h)⟩

private theorem tendsto_formDifference_apply_orbitIntegral (T : PaperSemigroup P)
    (f : L2 P) (a s : ℝ≥0) :
    Tendsto (T.formDifference (T.apply s (T.orbitIntegral f a 0))) (𝓝[>] 0)
      (𝓝 (-(T.orbit f ((s : ℝ) + a) - T.orbit f s))) := by
  have hd : HasDerivAt (T.orbitIntegral f a) (T.orbit f ((s : ℝ) + a) - T.orbit f s)
      ((s : ℝ) + 0) := by
    rw [add_zero]
    exact T.hasDerivAt_orbitIntegral f a s
  have hdiff := hd.comp_const_add (s : ℝ) 0
  have hlim := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Ioi 0)).1
    hdiff.hasDerivWithinAt
  have hneg := (hlim.comp tendsto_coe_nhdsGT_zero).neg
  convert hneg using 1
  funext h
  simp only [Function.comp_apply, slope_def_module, sub_zero, add_zero]
  rw [← T.apply_orbitIntegral f a s, ← NNReal.coe_add, ← T.apply_orbitIntegral f a (s + h),
    add_comm s h, T.add, ← smul_neg, neg_sub]
  rfl

private theorem closedEnergyGraph_of_tendsto_formDifference (T : PaperSemigroup P)
    {x v : L2 P} (h : Tendsto (T.formDifference x) (𝓝[>] 0) (𝓝 v)) :
    ClosedEnergyGraph P x ⟪v, x⟫ := by
  apply (T.realizesForm x _).2
  simpa only [formDifference, real_inner_smul_left, div_eq_inv_mul]
    using (h.inner tendsto_const_nhds : Tendsto (fun t => ⟪T.formDifference x t, x⟫) _ _)

private theorem exists_closedEnergyGraph_add {x y : L2 P} {ex ey : ℝ}
    (hx : ClosedEnergyGraph P x ex) (hy : ClosedEnergyGraph P y ey) :
    ∃ e, ClosedEnergyGraph P (x + y) e := by
  obtain ⟨dx, hx, _⟩ := (closedEnergyGraph_iff_closedParticleGradient x ex).1 hx
  obtain ⟨dy, hy, _⟩ := (closedEnergyGraph_iff_closedParticleGradient y ey).1 hy
  rw [closedParticleGradientGraph_eq_submodule_closure] at hx hy
  refine ⟨_, (closedEnergyGraph_iff_closedParticleGradient _ _).2 ⟨dx + dy, ?_, rfl⟩⟩
  rw [closedParticleGradientGraph_eq_submodule_closure]
  exact Submodule.add_mem _ hx hy

private theorem inner_formDifference_swap (T : PaperSemigroup P) (x y : L2 P) (h : ℝ≥0) :
    ⟪T.formDifference x h, y⟫ = ⟪x, T.formDifference y h⟫ := by
  simp only [formDifference, real_inner_smul_left, real_inner_smul_right, inner_sub_left,
    inner_sub_right, T.symmetric]

private theorem tendsto_polarized_formDifference (T : PaperSemigroup P)
    {x y : L2 P} {ex ey es : ℝ}
    (hx : ClosedEnergyGraph P x ex) (hy : ClosedEnergyGraph P y ey)
    (hs : ClosedEnergyGraph P (x + y) es) :
    Tendsto (fun t => 2 * ⟪T.formDifference x t, y⟫) (𝓝[>] 0) (𝓝 (es - ex - ey)) := by
  have hlim := (((T.realizesForm (x + y) es).1 hs).sub ((T.realizesForm x ex).1 hx)).sub
    ((T.realizesForm y ey).1 hy)
  convert hlim using 1
  ext t
  have hadd : T.formDifference (x + y) t = T.formDifference x t + T.formDifference y t := by
    simp only [formDifference, map_add, ← smul_add]
    abel_nf
  have hdiag (z : L2 P) : ⟪z - T.apply t z, z⟫ / (t : ℝ) = ⟪T.formDifference z t, z⟫ := by
    rw [formDifference, real_inner_smul_left, div_eq_inv_mul]
  rw [hdiag (x + y), hdiag x, hdiag y, hadd]
  simp only [inner_add_left, inner_add_right]
  rw [real_inner_comm x (T.formDifference y t), ← T.inner_formDifference_swap x y t]
  ring

private theorem inner_velocity_eq (T U : PaperSemigroup P) {x y vx vy : L2 P}
    (hx : Tendsto (T.formDifference x) (𝓝[>] 0) (𝓝 vx))
    (hy : Tendsto (U.formDifference y) (𝓝[>] 0) (𝓝 vy)) :
    ⟪vx, y⟫ = ⟪x, vy⟫ := by
  have hx' := T.closedEnergyGraph_of_tendsto_formDifference hx
  have hy' := U.closedEnergyGraph_of_tendsto_formDifference hy
  obtain ⟨e, he⟩ := exists_closedEnergyGraph_add hx' hy'
  have hT := T.tendsto_polarized_formDifference hx' hy' he
  have hU := U.tendsto_polarized_formDifference hx' hy' he
  have hvT : Tendsto (fun t => 2 * ⟪T.formDifference x t, y⟫) (𝓝[>] 0)
      (𝓝 (2 * ⟪vx, y⟫)) := (hx.inner tendsto_const_nhds).const_mul 2
  have hvU : Tendsto (fun t => 2 * ⟪U.formDifference x t, y⟫) (𝓝[>] 0)
      (𝓝 (2 * ⟪x, vy⟫)) := by
    simp only [U.inner_formDifference_swap]
    exact (tendsto_const_nhds.inner hy).const_mul 2
  linarith [tendsto_nhds_unique hvT hT, tendsto_nhds_unique hvU hU]

private theorem inner_orbitIntegral_apply_eq (T U : PaperSemigroup P) (t : ℝ≥0)
    (ht : 0 < t) (f g : L2 P) (a b : ℝ≥0) :
    ⟪T.apply t (T.orbitIntegral f a 0), U.orbitIntegral g b 0⟫ =
      ⟪T.orbitIntegral f a 0, U.apply t (U.orbitIntegral g b 0)⟫ := by
  let m (s : ℝ) := ⟪T.orbitIntegral f a s, U.orbitIntegral g b ((t : ℝ) - s)⟫
  have hcont : Continuous m := by
    apply Differentiable.continuous (𝕜 := ℝ)
    intro s
    exact (((T.hasDerivAt_orbitIntegral f a s).inner ℝ
      ((U.hasDerivAt_orbitIntegral g b ((t : ℝ) - s)).comp_const_sub (t : ℝ) s))).differentiableAt
  have hd (s : ℝ) (hs : s ∈ Ioo 0 (t : ℝ)) : HasDerivAt m 0 s := by
    let u := s.toNNReal
    let v := ((t : ℝ) - s).toNNReal
    have hu : (u : ℝ) = s := Real.coe_toNNReal s hs.1.le
    have hv : (v : ℝ) = (t : ℝ) - s := Real.coe_toNNReal _ (sub_nonneg.2 hs.2.le)
    have hbalance := inner_velocity_eq T U
      (T.tendsto_formDifference_apply_orbitIntegral f a u)
      (U.tendsto_formDifference_apply_orbitIntegral g b v)
    rw [T.apply_orbitIntegral, U.apply_orbitIntegral, hu, hv, inner_neg_left,
      inner_neg_right, neg_inj] at hbalance
    have hinner := (T.hasDerivAt_orbitIntegral f a s).inner ℝ
      ((U.hasDerivAt_orbitIntegral g b ((t : ℝ) - s)).comp_const_sub (t : ℝ) s)
    rw [inner_neg_right, ← hbalance, neg_add_cancel] at hinner
    exact hinner
  obtain ⟨s, hs, h⟩ := exists_hasDerivAt_eq_slope m (fun _ => 0) (NNReal.coe_pos.mpr ht)
    hcont.continuousOn hd
  have hzero : m (t : ℝ) - m 0 = 0 :=
    (div_eq_zero_iff.mp h.symm).resolve_right (sub_ne_zero.2 (NNReal.coe_pos.mpr ht).ne')
  simpa only [m, sub_self, sub_zero, ← T.apply_orbitIntegral f a t,
    ← U.apply_orbitIntegral g b t] using sub_eq_zero.mp hzero

private theorem tendsto_normalized_orbitIntegral (T : PaperSemigroup P) (f : L2 P) :
    Tendsto (fun a : ℝ≥0 => (a : ℝ)⁻¹ • T.orbitIntegral f a 0) (𝓝[>] 0) (𝓝 f) := by
  have hc := T.continuous_orbit f
  have hd : HasDerivAt (fun a : ℝ => ∫ r in (0 : ℝ)..a, T.orbit f r) f 0 := by
    simpa only [orbit, Real.toNNReal_zero, T.atZero] using
      (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 0)
        hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt)
  have hlim := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Ioi 0)).1
    hd.hasDerivWithinAt
  simpa only [Function.comp_def, slope_def_module, sub_zero, intervalIntegral.integral_same,
    orbitIntegral, zero_add] using hlim.comp tendsto_coe_nhdsGT_zero

/-- The full diagonal association with the exact closed energy graph determines the
semigroup operators at every time. -/
theorem apply_eq_of_realizesForm (T U : PaperSemigroup P) (t : ℝ≥0) :
    T.apply t = U.apply t := by
  by_cases ht : t = 0
  · subst t
    apply ContinuousLinearMap.ext
    intro f
    rw [T.atZero, U.atZero]
  have htpos : 0 < t := pos_iff_ne_zero.2 ht
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_right ℝ
  intro g
  let avg (V : PaperSemigroup P) (z : L2 P) (a : ℝ≥0) :=
    (a : ℝ)⁻¹ • V.orbitIntegral z a 0
  have hAvg (a b : ℝ≥0) : ⟪T.apply t (avg T f a), avg U g b⟫ =
      ⟪avg T f a, U.apply t (avg U g b)⟫ := by
    simp only [avg, map_smul, real_inner_smul_left, real_inner_smul_right,
      inner_orbitIntegral_apply_eq T U t htpos]
  have hT := T.tendsto_normalized_orbitIntegral f
  have hU := U.tendsto_normalized_orbitIntegral g
  have hA (b : ℝ≥0) : ⟪T.apply t f, avg U g b⟫ = ⟪f, U.apply t (avg U g b)⟫ := by
    have htL := ((T.apply t).continuous.tendsto f).comp hT
    exact tendsto_nhds_unique (htL.inner tendsto_const_nhds)
      ((hT.inner tendsto_const_nhds).congr (fun a => (hAvg a b).symm))
  have huL := ((U.apply t).continuous.tendsto g).comp hU
  have hEq : ⟪T.apply t f, g⟫ = ⟪f, U.apply t g⟫ :=
    tendsto_nhds_unique (tendsto_const_nhds.inner hU)
      ((tendsto_const_nhds.inner huL).congr (fun b => (hA b).symm))
  exact hEq.trans (U.symmetric t f g).symm

end

end PaperSemigroup
end SineBetaTailTriviality

end
