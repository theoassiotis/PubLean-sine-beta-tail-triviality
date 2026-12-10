module

public import CollisionNoncollision.SectorLimits
public import CollisionNoncollision.CapacityBasics

/-! Passing the two labelled gradient components and the value norm
to the limit in the variational estimate (3.7). -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

theorem tendsto_lintegral_enorm_sq_of_l2 {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {v : ℕ → X → ℝ} {f : X → ℝ} (hv : ∀ j, MemLp (v j) 2 ν) (hf : MemLp f 2 ν)
    (hlim : Tendsto (fun j => ∫⁻ x, ‖v j x - f x‖ₑ ^ (2 : ℕ) ∂ν) atTop (𝓝 0)) :
    Tendsto (fun j => ∫⁻ x, ‖v j x‖ₑ ^ (2 : ℕ) ∂ν) atTop
      (𝓝 (∫⁻ x, ‖f x‖ₑ ^ (2 : ℕ) ∂ν)) := by
  have hLp : Tendsto (fun j => (hv j).toLp (v j)) atTop (𝓝 (hf.toLp f)) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' v hv f hf).2
    apply ENNReal.tendsto_nhds_zero.2
    intro ε hε
    filter_upwards [ENNReal.tendsto_nhds_zero.1 hlim (ε ^ (2 : ℕ)) (by positivity)] with j hj
    change (∫⁻ x, ‖(v j - f) x‖ₑ ^ (2 : ℕ) ∂ν) ≤ _ at hj
    rw [← eLpNorm_two_sq ((hv j).sub hf).aestronglyMeasurable] at hj
    apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
    simpa only [ENNReal.rpow_ofNat] using hj
  have hN (w : X → ℝ) (hw : MemLp w 2 ν) :
      ‖hw.toLp w‖ₑ ^ (2 : ℕ) = ∫⁻ x, ‖w x‖ₑ ^ (2 : ℕ) ∂ν := by
    rw [Lp.enorm_def, eLpNorm_congr_ae hw.coeFn_toLp, eLpNorm_two_sq hw.aestronglyMeasurable]
  have hc : Continuous (fun a : Lp ℝ 2 ν => ‖a‖ₑ) := continuous_enorm
  have hh := ((hc.tendsto (hf.toLp f)).comp hLp).ennrpow_const (2 : ℝ)
  simpa only [Function.comp_apply, ENNReal.rpow_ofNat, hN] using hh

theorem isCore_measurable {μ : Law} {f : Configuration → ℝ} (hf : IsCore μ f) :
    Measurable f := measurable_of_isLocal hf.1.1

theorem memLp_sectorGlue {μ : Law} {r : ℝ} {p : SectorDensities}
    (hreg : ∀ n, IsSectorDensity μ r n (p r n)) (n : ℕ)
    {f : Configuration → ℝ} (hf : MemLp f 2 (μ : Measure Configuration)) :
    MemLp (fun x => f (sectorGlue x)) 2 (sectorMeasure μ r (p r n)) :=
  (hf.mono_measure (map_sectorMeasure_le hreg n)).comp_of_map (measurable_sectorGlue n).aemeasurable

def pairGraphEnergy (v dx dy : ℝ) : ℝ≥0∞ := ‖v‖ₑ ^ (2 : ℕ) + ‖dx‖ₑ ^ (2 : ℕ) + ‖dy‖ₑ ^ (2 : ℕ)

theorem pairGraphEnergy_eq (v dx dy : ℝ) :
    pairGraphEnergy v dx dy = ENNReal.ofReal (v ^ 2 + dx ^ 2 + dy ^ 2) := by
  simp only [pairGraphEnergy, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [ENNReal.ofReal_add (by positivity : 0 ≤ v ^ 2 + dx ^ 2) (sq_nonneg dy),
    ENNReal.ofReal_add (sq_nonneg v) (sq_nonneg dx)]

theorem measurable_pairGraphEnergy {X : Type*} [MeasurableSpace X]
    {v dx dy : X → ℝ} (hv : Measurable v) (hx : Measurable dx) (hy : Measurable dy) :
    Measurable (fun x => pairGraphEnergy (v x) (dx x) (dy x)) :=
  ((hv.enorm.pow_const 2).add (hx.enorm.pow_const 2)).add (hy.enorm.pow_const 2)

theorem lintegral_pairGraphEnergy {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {v dx dy : X → ℝ} (hv : Measurable v) (hx : Measurable dx) :
    (∫⁻ x, pairGraphEnergy (v x) (dx x) (dy x) ∂ν) =
      (∫⁻ x, ‖v x‖ₑ ^ (2 : ℕ) ∂ν) + (∫⁻ x, ‖dx x‖ₑ ^ (2 : ℕ) ∂ν) +
        (∫⁻ x, ‖dy x‖ₑ ^ (2 : ℕ) ∂ν) := by
  unfold pairGraphEnergy
  have hA : Measurable (fun x => ‖v x‖ₑ ^ (2 : ℕ) + ‖dx x‖ₑ ^ (2 : ℕ)) :=
    (hv.enorm.pow_const 2).add (hx.enorm.pow_const 2)
  rw [lintegral_add_left hA,
    lintegral_add_left (hv.enorm.pow_const 2)]

private theorem half_pairGraphEnergy_le {μ : Law} {r : ℝ} {p : SectorDensities}
    (hr : 0 < r) (hreg : ∀ n, IsSectorDensity μ r n (p r n)) {n : ℕ} {i j : Fin n}
    (hij : i ≠ j) {f : Configuration → ℝ} (hf : IsCore μ f) :
    (2 : ℝ≥0∞)⁻¹ * (∫⁻ x, pairGraphEnergy (f (sectorGlue x))
      (sectorPartial r f i x) (sectorPartial r f j x) ∂(sectorMeasure μ r (p r n))) ≤
      preEnergy μ f + l2DistanceSq μ f 0 := by
  let ν := sectorMeasure μ r (p r n)
  have hF : Measurable (fun x : Configuration × Tuple n => ‖f (sectorGlue x)‖ₑ ^ (2 : ℕ)) :=
    ((isCore_measurable hf).comp (measurable_sectorGlue n)).enorm.pow_const 2
  have hpoint (x : Configuration × Tuple n) :
      (2 : ℝ≥0∞)⁻¹ * pairGraphEnergy (f (sectorGlue x))
        (sectorPartial r f i x) (sectorPartial r f j x) ≤
        sectorEnergyDensity r f x + ‖f (sectorGlue x)‖ₑ ^ (2 : ℕ) := by
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg (s := {i, j}) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _) (fun a _ _ => sq_nonneg (sectorPartial r f a x))
    rw [Finset.sum_pair hij] at hsub
    have h₂ : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    have hn (t : ℝ) : ‖t‖ₑ ^ (2 : ℕ) = ENNReal.ofReal (t ^ 2) := by
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [h₂, pairGraphEnergy_eq, ← ENNReal.ofReal_mul (by norm_num), hn]
    change _ ≤ ENNReal.ofReal (1 / 2 * ∑ l : Fin n, (sectorPartial r f l x) ^ 2) +
      ENNReal.ofReal (f (sectorGlue x) ^ 2)
    rw [← ENNReal.ofReal_add (by positivity) (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (f (sectorGlue x))])
  have hval : (∫⁻ x, ‖f (sectorGlue x)‖ₑ ^ (2 : ℕ) ∂ν) ≤ l2DistanceSq μ f 0 := by
    simpa only [Pi.zero_apply, sub_zero] using
      lintegral_sectorGlue_difference_sq_le hreg n (isCore_measurable hf)
        (show Measurable (0 : Configuration → ℝ) from measurable_const)
  calc
    _ = ∫⁻ x, (2 : ℝ≥0∞)⁻¹ * pairGraphEnergy (f (sectorGlue x))
        (sectorPartial r f i x) (sectorPartial r f j x) ∂ν :=
      (lintegral_const_mul' _ _ (by norm_num)).symm
    _ ≤ (∫⁻ x, sectorEnergyDensity r f x ∂ν) +
        (∫⁻ x, ‖f (sectorGlue x)‖ₑ ^ (2 : ℕ) ∂ν) := by
      rw [← lintegral_add_right (μ := ν) (f := sectorEnergyDensity r f) hF]
      exact lintegral_mono hpoint
    _ ≤ _ := add_le_add (lintegral_sectorMeasure_energy_le hr hreg _ hf.1) hval

theorem half_pairGraphEnergy_limit_le {μ : Law} {r : ℝ} {p : SectorDensities}
    (hr : 0 < r) (hreg : ∀ n, IsSectorDensity μ r n (p r n)) {n : ℕ} {i j : Fin n}
    (hij : i ≠ j) {f : Configuration → ℝ} (hf : Measurable f)
    (hMf : MemLp f 2 (μ : Measure Configuration)) {u : ℕ → Core μ} {E : ℝ≥0∞}
    (hu : ApproximatesL2 μ u f) (hE : Tendsto (fun l => preEnergy μ (u l).val) atTop (𝓝 E))
    {dx dy : Configuration × Tuple n → ℝ}
    (hx : Measurable dx)
    (hMx : MemLp dx 2 (sectorMeasure μ r (p r n))) (hMy : MemLp dy 2 (sectorMeasure μ r (p r n)))
    (hX : Tendsto (fun l => ∫⁻ x, ‖sectorPartial r (u l).val i x - dx x‖ₑ ^ (2 : ℕ)
      ∂(sectorMeasure μ r (p r n))) atTop (𝓝 0))
    (hY : Tendsto (fun l => ∫⁻ x, ‖sectorPartial r (u l).val j x - dy x‖ₑ ^ (2 : ℕ)
      ∂(sectorMeasure μ r (p r n))) atTop (𝓝 0)) :
    (2 : ℝ≥0∞)⁻¹ * (∫⁻ x, pairGraphEnergy (f (sectorGlue x)) (dx x) (dy x)
      ∂(sectorMeasure μ r (p r n))) ≤ E + l2DistanceSq μ f 0 := by
  have hV := tendsto_lintegral_enorm_sq_of_l2
    (fun l => memLp_sectorGlue hreg n (u l).property.2.1) (memLp_sectorGlue hreg n hMf)
    (sectorGlue_L2_tendsto_zero hreg n u hf hu)
  have hDx := tendsto_lintegral_enorm_sq_of_l2 (fun l => memLp_sectorPartial hr hreg i (u l).property) hMx hX
  have hDy := tendsto_lintegral_enorm_sq_of_l2 (fun l => memLp_sectorPartial hr hreg j (u l).property) hMy hY
  have hL : Tendsto (fun l => (2 : ℝ≥0∞)⁻¹ * (∫⁻ x, pairGraphEnergy ((u l).val (sectorGlue x))
      (sectorPartial r (u l).val i x) (sectorPartial r (u l).val j x)
      ∂(sectorMeasure μ r (p r n)))) atTop
      (𝓝 ((2 : ℝ≥0∞)⁻¹ * (∫⁻ x, pairGraphEnergy (f (sectorGlue x)) (dx x) (dy x)
        ∂(sectorMeasure μ r (p r n))))) := by
    have hF : Measurable (fun x : Configuration × Tuple n => f (sectorGlue x)) :=
      hf.comp (measurable_sectorGlue n)
    rw [lintegral_pairGraphEnergy (ν := sectorMeasure μ r (p r n)) (dy := dy) hF hx]
    refine (ENNReal.Tendsto.const_mul ((hV.add hDx).add hDy) (a := (2 : ℝ≥0∞)⁻¹)
      (Or.inr (by norm_num))).congr ?_
    intro l
    have hU : Measurable (fun x : Configuration × Tuple n => (u l).val (sectorGlue x)) :=
      (isCore_measurable (u l).property).comp (measurable_sectorGlue n)
    rw [lintegral_pairGraphEnergy (dy := sectorPartial r (u l).val j) hU
      (measurable_sectorPartial (u l).property.1 hr i)]
  have hN : Tendsto (fun l => l2DistanceSq μ (u l).val 0) atTop (𝓝 (l2DistanceSq μ f 0)) := by
    rw [l2DistanceSq_zero_eq_lintegral μ hMf.aestronglyMeasurable]
    have hD : Tendsto (fun l => ∫⁻ x, ‖(u l).val x - f x‖ₑ ^ (2 : ℕ)
        ∂(μ : Measure Configuration)) atTop (𝓝 0) := by
      refine hu.congr ?_
      intro l
      exact eLpNorm_two_sq ((u l).property.2.1.aestronglyMeasurable.sub hMf.aestronglyMeasurable)
    exact (tendsto_lintegral_enorm_sq_of_l2 (fun l => (u l).property.2.1) hMf hD).congr
      fun l => (l2DistanceSq_zero_eq_lintegral μ (u l).property.2.1.aestronglyMeasurable).symm
  exact le_of_tendsto_of_tendsto hL (hE.add hN)
    (Eventually.of_forall fun l => half_pairGraphEnergy_le hr hreg hij (u l).property)

end

end CollisionNoncollision

end
