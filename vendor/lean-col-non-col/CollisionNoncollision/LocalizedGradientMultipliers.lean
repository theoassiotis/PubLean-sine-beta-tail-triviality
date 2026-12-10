module

public import CollisionNoncollision.LocalizedGradientClosed
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Bounded measurable multipliers on the actual marked-gradient L² space. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory ProbabilityTheory Set SineBetaDLR
open scoped Classical ENNReal NNReal Topology

noncomputable section

/-- A law-almost-everywhere predicate lifts to the Campbell measure, even
when the predicate itself was not assumed measurable. -/
theorem marked_ae_fst {μ : Law} {p : Configuration → Prop}
    (h : ∀ᵐ θ ∂(μ : Measure Configuration), p θ) :
    ∀ᵐ z ∂markedCountingMeasure μ, p z.1 := by
  obtain ⟨N, hN, hmN, hμN⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  have hgood : ∀ᵐ θ ∂(μ : Measure Configuration), θ ∉ N := by
    exact ae_iff.mpr (by simpa using hμN)
  have hm : ∀ᵐ z ∂markedCountingMeasure μ, z.1 ∉ N :=
    Measure.ae_compProd_of_ae_fst countingKernel hmN.compl hgood
  exact hm.mono fun z hz => Classical.byContradiction fun hn => hz (hN hn)

theorem ae_marked_occupied (μ : Law) :
    ∀ᵐ z ∂markedCountingMeasure μ, 1 ≤ z.1.measure {z.2} := by
  apply Measure.ae_compProd_of_ae_ae
    (measurableSet_le measurable_const measurable_particleMultiplicity)
  exact ae_of_all _ fun θ => by
    have hs : ∀ᵐ x ∂θ.measure, x ∈ θ.measure.support := Measure.support_mem_ae
    exact hs.mono fun _ hx => θ.one_le_measure_singleton_of_mem_support hx

theorem AEStronglyMeasurable.marked_fst {μ : Law} {f : Configuration → ℝ}
    (hf : AEStronglyMeasurable f (μ : Measure Configuration)) :
    AEStronglyMeasurable (fun z : Configuration × ℝ => f z.1) (markedCountingMeasure μ) := by
  have he : (fun z : Configuration × ℝ => f z.1) =ᵐ[markedCountingMeasure μ]
      (fun z => hf.mk f z.1) := marked_ae_fst hf.ae_eq_mk
  exact ((hf.stronglyMeasurable_mk.comp_measurable measurable_fst).aestronglyMeasurable).congr he.symm

section General

variable {X : Type*} [MeasurableSpace X] {ν : Measure X}

theorem memLp_bounded_mul {a : X → ℝ} (ha : AEStronglyMeasurable a ν)
    (v : Lp ℝ 2 ν) {B : ℝ} (hB : ∀ᵐ x ∂ν, |a x| ≤ B) :
    MemLp (fun x => a x * v x) 2 ν := by
  apply (Lp.memLp v).of_le_mul (c := B) (f := fun x => a x * v x) (ha.mul (Lp.aestronglyMeasurable v))
  filter_upwards [hB] with x hx
  simpa only [Real.norm_eq_abs, abs_mul] using
    mul_le_mul_of_nonneg_right hx (abs_nonneg (v x))

/-- Bounded multiplication, represented on actual L² equivalence classes. -/
def boundedMul (a : X → ℝ) (ha : AEStronglyMeasurable a ν)
    (B : ℝ) (hB : ∀ᵐ x ∂ν, |a x| ≤ B) (v : Lp ℝ 2 ν) : Lp ℝ 2 ν :=
  (memLp_bounded_mul ha v hB).toLp (fun x => a x * v x)

theorem boundedMul_ae (a : X → ℝ) (ha : AEStronglyMeasurable a ν)
    (B : ℝ) (hB : ∀ᵐ x ∂ν, |a x| ≤ B) (v : Lp ℝ 2 ν) :
    boundedMul a ha B hB v =ᵐ[ν] fun x => a x * v x :=
  (memLp_bounded_mul ha v hB).coeFn_toLp

theorem norm_boundedMul_sub_le (a : X → ℝ) (ha : AEStronglyMeasurable a ν)
    {B : ℝ} (hB : ∀ᵐ x ∂ν, |a x| ≤ B) (v w : Lp ℝ 2 ν) :
    ‖boundedMul a ha B hB v - boundedMul a ha B hB w‖ ≤ B * ‖v - w‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [boundedMul_ae a ha B hB v, boundedMul_ae a ha B hB w,
    Lp.coeFn_sub (boundedMul a ha B hB v) (boundedMul a ha B hB w),
    Lp.coeFn_sub v w, hB] with x hv hw hsub hvw hb
  rw [hsub, Pi.sub_apply, hv, hw, hvw, Pi.sub_apply]
  simp only [Real.norm_eq_abs, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)

/-- Dominated convergence for a uniformly bounded sequence of scalar
multipliers, with a fixed L² vector. -/
theorem tendsto_boundedMul_fixed {a : ℕ → X → ℝ} {b : X → ℝ}
    (ha : ∀ n, AEStronglyMeasurable (a n) ν) (hb : AEStronglyMeasurable b ν)
    {B : ℝ} (_hB0 : 0 ≤ B) (hA : ∀ n, ∀ᵐ x ∂ν, |a n x| ≤ B)
    (hB : ∀ᵐ x ∂ν, |b x| ≤ B)
    (hlim : ∀ᵐ x ∂ν, Tendsto (fun n => a n x) atTop (𝓝 (b x))) (v : Lp ℝ 2 ν) :
    Tendsto (fun n => boundedMul (a n) (ha n) B (hA n) v) atTop
      (𝓝 (boundedMul b hb B hB v)) := by
  let F (n : ℕ) (x : X) := ENNReal.ofReal (((a n x - b x) * v x) ^ 2)
  let C (x : X) := ENNReal.ofReal ((2 * B) ^ 2) * ENNReal.ofReal (v x ^ 2)
  have hm (n : ℕ) : AEMeasurable (F n) ν :=
    (((ha n).sub hb).mul (Lp.aestronglyMeasurable v)).aemeasurable.pow_const 2 |>.ennreal_ofReal
  have hbound (n : ℕ) : F n ≤ᵐ[ν] C := by
    filter_upwards [hA n, hB] with x hx hy
    have hh : |a n x - b x| ≤ 2 * B := (abs_sub _ _).trans (by linarith)
    dsimp only [F, C]
    rw [← ENNReal.ofReal_mul (sq_nonneg _), mul_pow]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hh 2) (sq_nonneg _))
  have hfin : (∫⁻ x, C x ∂ν) ≠ ⊤ := by
    rw [show C = fun x => ENNReal.ofReal ((2 * B) ^ 2) * ENNReal.ofReal (v x ^ 2) from rfl,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    have hh := (Lp.memLp v).integrable_sq
    have hh' : (∫⁻ x, ENNReal.ofReal (v x ^ 2) ∂ν) < ⊤ := by
      simpa only [HasFiniteIntegral, Real.enorm_eq_ofReal_abs, abs_sq] using hh.2
    exact hh'.ne
  have ht : Tendsto (fun n => ∫⁻ x, F n x ∂ν) atTop (𝓝 0) := by
    have hh := tendsto_lintegral_of_dominated_convergence' C hm hbound hfin
      (hlim.mono fun x hx => by
        simpa only [sub_self, zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0), ENNReal.ofReal_zero] using
          ENNReal.tendsto_ofReal ((((hx.sub tendsto_const_nhds).mul_const (v x)).pow (2 : ℕ))))
    simpa only [sub_self, zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0), ENNReal.ofReal_zero, lintegral_zero] using hh
  apply EMetric.tendsto_nhds.mpr
  intro ε hε
  have he2 : 0 < ε ^ 2 := ENNReal.pow_pos hε _
  have hsmall := ht (Iio_mem_nhds he2)
  filter_upwards [hsmall] with n hn
  have heq : edist (boundedMul (a n) (ha n) B (hA n) v)
      (boundedMul b hb B hB v) ^ 2 = ∫⁻ x, F n x ∂ν := by
    rw [← lintegral_sq_sub_eq_edist_sq]
    apply lintegral_congr_ae
    filter_upwards [boundedMul_ae (a n) (ha n) B (hA n) v, boundedMul_ae b hb B hB v] with x hx hy
    simp only [hx, hy, F, ← sub_mul, sq_abs]
  change (∫⁻ x, F n x ∂ν) < ε ^ 2 at hn
  by_contra hh
  have hp := pow_le_pow_left' (le_of_not_gt hh) 2
  rw [heq] at hp
  exact (not_le_of_gt hn) hp

/-- Uniformly bounded multipliers may vary along a convergent L² vector. -/
theorem tendsto_boundedMul {a : ℕ → X → ℝ} {b : X → ℝ}
    (ha : ∀ n, AEStronglyMeasurable (a n) ν) (hb : AEStronglyMeasurable b ν)
    {B : ℝ} (hB0 : 0 ≤ B) (hA : ∀ n, ∀ᵐ x ∂ν, |a n x| ≤ B)
    (hB : ∀ᵐ x ∂ν, |b x| ≤ B)
    (hlim : ∀ᵐ x ∂ν, Tendsto (fun n => a n x) atTop (𝓝 (b x)))
    {v : ℕ → Lp ℝ 2 ν} {w : Lp ℝ 2 ν} (hv : Tendsto v atTop (𝓝 w)) :
    Tendsto (fun n => boundedMul (a n) (ha n) B (hA n) (v n)) atTop
      (𝓝 (boundedMul b hb B hB w)) := by
  have hfixed := tendsto_boundedMul_fixed ha hb hB0 hA hB hlim w
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hfirst : Tendsto (fun n => ‖boundedMul (a n) (ha n) B (hA n) (v n) -
      boundedMul (a n) (ha n) B (hA n) w‖) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => norm_nonneg _)
      (fun n => norm_boundedMul_sub_le (a n) (ha n) (hA n) (v n) w)
    simpa only [sub_self, norm_zero, mul_zero] using
      ((hv.sub (tendsto_const_nhds (x := w))).norm.const_mul B)
  have hlast := (tendsto_iff_norm_sub_tendsto_zero.mp hfixed)
  apply squeeze_zero (fun _ => norm_nonneg _)
    (fun n => norm_sub_le_norm_sub_add_norm_sub _ (boundedMul (a n) (ha n) B (hA n) w) _)
  simpa only [add_zero] using hfirst.add hlast


/-- A vanishing squared integral gives convergence of the actual L² classes. -/
theorem tendsto_toLp_zero_of_lintegral_sq_tendsto {F : ℕ → X → ℝ}
    (hF : ∀ n, MemLp (F n) 2 ν)
    (hlim : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (F n x ^ 2) ∂ν) atTop (𝓝 0)) :
    Tendsto (fun n => (hF n).toLp (F n)) atTop (𝓝 (0 : Lp ℝ 2 ν)) := by
  have heq (n : ℕ) : edist ((hF n).toLp (F n)) 0 ^ 2 =
      ∫⁻ x, ENNReal.ofReal (F n x ^ 2) ∂ν := by
    rw [Lp.edist_toLp_zero]
    have hh := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num)
      (hF n).aestronglyMeasurable
    simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_ofNat,
      Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs] using hh
  apply EMetric.tendsto_nhds.mpr
  intro ε hε
  have hs := hlim (Iio_mem_nhds (ENNReal.pow_pos hε 2))
  filter_upwards [hs] with n hn
  change (∫⁻ x, ENNReal.ofReal (F n x ^ 2) ∂ν) < ε ^ 2 at hn
  by_contra h
  have hp := pow_le_pow_left' (le_of_not_gt h) 2
  rw [heq] at hp
  exact (not_le_of_gt hn) hp

end General

end
end CollisionNoncollision
