module

public import SineBetaTailTriviality.ExteriorDLR
public import SineBetaTailTriviality.SymmetricCost

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SineBetaTailTriviality

open SineBetaDLR

/-- Pairing the two displacements cancels the linear exterior logarithm. -/
theorem symmetric_exterior_log_identity {x d u : ℝ} (hu : u ≠ 0) (hxu : x ≠ u)
    (hq : |d / (x-u)| < 1) :
    2 * Real.log |1 - x/u| - Real.log |1 - (x+d)/u| -
      Real.log |1 - (x-d)/u| = symmetricLogCost (d / (x-u)) := by
  have hb : 1 - x/u ≠ 0 := by
    intro h
    have hh := (div_eq_one_iff_eq hu).mp (show x/u = 1 by linarith)
    exact hxu hh
  have hplus : 0 < 1 + d/(x-u) := by linarith [(abs_lt.mp hq).1]
  have hminus : 0 < 1 - d/(x-u) := by linarith [(abs_lt.mp hq).2]
  have hfacplus : 1 - (x+d)/u = (1-x/u) * (1+d/(x-u)) := by
    field_simp [hu, sub_ne_zero.mpr hxu]
    ring
  have hfacminus : 1 - (x-d)/u = (1-x/u) * (1-d/(x-u)) := by
    field_simp [hu, sub_ne_zero.mpr hxu]
    ring
  rw [hfacplus, hfacminus, abs_mul, abs_mul, abs_of_pos hplus, abs_of_pos hminus,
    Real.log_mul (abs_pos.mpr hb).ne' hplus.ne',
    Real.log_mul (abs_pos.mpr hb).ne' hminus.ne',
    symmetricLogCost_eq_neg_log_add_neg_log hq]
  ring

/-- The finite symmetric cutoff identity retains all atomic multiplicities. -/
theorem exteriorWeightCutoff_symmetric_log (β : ℝ) (η : Configuration) (x d : ℝ)
    (hzero : η.measure {0} = 0) (hx : η.measure {x} = 0)
    (hplus : η.measure {x+d} = 0) (hminus : η.measure {x-d} = 0)
    (hq : ∀ᵐ u ∂η.measure, |d / (x-u)| < 1) (m : ℕ) :
    2 * Real.log (exteriorWeightCutoff β η x m) -
      Real.log (exteriorWeightCutoff β η (x+d) m) -
      Real.log (exteriorWeightCutoff β η (x-d) m) =
      β * ∫ u in Icc (-(m : ℝ)) m, symmetricLogCost (d / (x-u)) ∂η.measure := by
  rw [exteriorWeightCutoff_eq_exp_integral β η x m hx,
    exteriorWeightCutoff_eq_exp_integral β η (x+d) m hplus,
    exteriorWeightCutoff_eq_exp_integral β η (x-d) m hminus,
    Real.log_exp, Real.log_exp, Real.log_exp]
  have hi (f : ℝ → ℝ) : Integrable f
      (η.measure.restrict (Icc (-(m : ℝ)) m)) :=
    η.integrable_restrict_bounded measurableSet_Icc (Metric.isBounded_Icc _ _) f
  have hnonzero : ∀ᵐ u ∂η.measure, u ≠ 0 := ae_iff.mpr (by simpa using hzero)
  have hnex : ∀ᵐ u ∂η.measure, x ≠ u := by
    have hh : ∀ᵐ u ∂η.measure, u ≠ x := ae_iff.mpr (by simpa using hx)
    exact hh.mono fun _ hu => hu.symm
  have he : (∫ u in Icc (-(m : ℝ)) m,
      2 * Real.log |1-x/u| - Real.log |1-(x+d)/u| - Real.log |1-(x-d)/u| ∂η.measure) =
      ∫ u in Icc (-(m : ℝ)) m, symmetricLogCost (d/(x-u)) ∂η.measure := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hnonzero, ae_restrict_of_ae hnex,
      ae_restrict_of_ae hq] with u hu hux huq
    exact symmetric_exterior_log_identity hu hux huq
  simp only [integral_sub (hi _) (hi _), integral_const_mul] at he
  rw [← he]
  ring

/-- The nonnegative form of the finite exterior cancellation. -/
theorem exteriorWeightCutoff_symmetric_log_ofReal {β : ℝ} (hβ : 0 ≤ β)
    (η : Configuration) (x d : ℝ)
    (hzero : η.measure {0} = 0) (hx : η.measure {x} = 0)
    (hplus : η.measure {x+d} = 0) (hminus : η.measure {x-d} = 0)
    (hq : ∀ᵐ u ∂η.measure, |d / (x-u)| < 1) (m : ℕ) :
    ENNReal.ofReal (2 * Real.log (exteriorWeightCutoff β η x m) -
      Real.log (exteriorWeightCutoff β η (x+d) m) -
      Real.log (exteriorWeightCutoff β η (x-d) m)) =
      ENNReal.ofReal β * ∫⁻ u in Icc (-(m : ℝ)) m,
        ENNReal.ofReal (symmetricLogCost (d/(x-u))) ∂η.measure := by
  rw [exteriorWeightCutoff_symmetric_log β η x d hzero hx hplus hminus hq m,
    ENNReal.ofReal_mul hβ]
  congr 1
  apply ofReal_integral_eq_lintegral_ofReal
  · exact η.integrable_restrict_bounded measurableSet_Icc (Metric.isBounded_Icc _ _) _
  · exact (ae_restrict_of_ae hq).mono fun u hu => symmetricLogCost_nonneg hu

/-- Increasing symmetric integer cutoffs exhaust the nonnegative exterior cost. -/
theorem tendsto_exterior_cost_cutoff (η : Configuration) (f : ℝ → ℝ≥0∞) :
    Tendsto (fun m : ℕ => ∫⁻ u in Icc (-(m : ℝ)) m, f u ∂η.measure) atTop
      (𝓝 (∫⁻ u, f u ∂η.measure)) := by
  have hMono : Monotone (fun m : ℕ => Icc (-(m : ℝ)) (m : ℝ)) := by
    intro i j hij
    exact Icc_subset_Icc (neg_le_neg (show (i : ℝ) ≤ j by exact_mod_cast hij)) (by exact_mod_cast hij)
  have hUnion : (⋃ m : ℕ, Icc (-(m : ℝ)) (m : ℝ)) = (univ : Set ℝ) := by
    ext u
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨m, hm⟩ := exists_nat_gt |u|
    exact ⟨m, abs_le.mp hm.le⟩
  have ht := tendsto_atTop_iSup (fun i j hij => lintegral_mono_set (hMono hij) :
    Monotone (fun m : ℕ => ∫⁻ u in Icc (-(m : ℝ)) m, f u ∂η.measure))
  rw [← setLIntegral_iUnion_of_directed f hMono.directed_le, hUnion,
    Measure.restrict_univ] at ht
  exact ht

/-- Equation (11) becomes the nonnegative exterior term of equation (12)
after the two signs are combined and the positive cutoff weights converge. -/
theorem exteriorWeight_symmetric_log_of_limits {β : ℝ} (hβ : 0 ≤ β)
    (η : Configuration) (x d w₀ wPlus wMinus : ℝ)
    (hzero : η.measure {0} = 0) (hx : η.measure {x} = 0)
    (hplus : η.measure {x+d} = 0) (hminus : η.measure {x-d} = 0)
    (hq : ∀ᵐ u ∂η.measure, |d / (x-u)| < 1)
    (hw₀ : 0 < w₀) (hwPlus : 0 < wPlus) (hwMinus : 0 < wMinus)
    (hlim₀ : Tendsto (exteriorWeightCutoff β η x) atTop (𝓝 w₀))
    (hlimPlus : Tendsto (exteriorWeightCutoff β η (x+d)) atTop (𝓝 wPlus))
    (hlimMinus : Tendsto (exteriorWeightCutoff β η (x-d)) atTop (𝓝 wMinus)) :
    0 ≤ 2 * Real.log w₀ - Real.log wPlus - Real.log wMinus ∧
    ENNReal.ofReal (2 * Real.log w₀ - Real.log wPlus - Real.log wMinus) =
      ENNReal.ofReal β * ∫⁻ u, ENNReal.ofReal (symmetricLogCost (d/(x-u))) ∂η.measure := by
  have hReal := (((Real.continuousAt_log hw₀.ne').tendsto.comp hlim₀).const_mul 2).sub
    ((Real.continuousAt_log hwPlus.ne').tendsto.comp hlimPlus) |>.sub
      ((Real.continuousAt_log hwMinus.ne').tendsto.comp hlimMinus)
  have hCost := ((ENNReal.continuous_const_mul (a := ENNReal.ofReal β)
    ENNReal.ofReal_ne_top).tendsto _).comp (tendsto_exterior_cost_cutoff η
      (fun u => ENNReal.ofReal (symmetricLogCost (d/(x-u)))))
  have hEq : (fun m => ENNReal.ofReal (2 * Real.log (exteriorWeightCutoff β η x m) -
      Real.log (exteriorWeightCutoff β η (x+d) m) - Real.log (exteriorWeightCutoff β η (x-d) m))) =
      (fun m : ℕ => ENNReal.ofReal β * ∫⁻ u in Icc (-(m : ℝ)) m,
        ENNReal.ofReal (symmetricLogCost (d/(x-u))) ∂η.measure) := by
    funext m
    exact exteriorWeightCutoff_symmetric_log_ofReal hβ η x d hzero hx hplus hminus hq m
  refine ⟨?_, tendsto_nhds_unique (ENNReal.tendsto_ofReal hReal) (hEq.symm ▸ hCost)⟩
  apply ge_of_tendsto hReal
  exact Eventually.of_forall fun m => by
    simp only [Function.comp_apply]
    rw [exteriorWeightCutoff_symmetric_log β η x d hzero hx hplus hminus hq m]
    exact mul_nonneg hβ (integral_nonneg_of_ae
      ((ae_restrict_of_ae hq).mono fun u hu => symmetricLogCost_nonneg hu))

/-- A strict difference-quotient bound prevents either displacement from
meeting the fixed exterior point. -/
theorem symmetric_displacements_ne {x d u : ℝ} (hxu : x ≠ u)
    (hq : |d/(x-u)| < 1) : x+d ≠ u ∧ x-d ≠ u := by
  have hd : |d| < |x-u| := (div_lt_one (abs_pos.mpr (sub_ne_zero.mpr hxu))).mp
    (by simpa only [abs_div] using hq)
  constructor
  · intro hh
    have he : x-u = -d := by linarith
    rw [he, abs_neg] at hd
    exact hd.false
  · intro hh
    have he : x-u = d := by linarith
    rw [he] at hd
    exact hd.false

/-- The difference-quotient condition supplies the two moved singleton-null
hypotheses from the unmoved one. -/
theorem measure_symmetric_displacements_eq_zero (η : Configuration) (x d : ℝ)
    (hx : η.measure {x} = 0) (hq : ∀ᵐ u ∂η.measure, |d/(x-u)| < 1) :
    η.measure {x+d} = 0 ∧ η.measure {x-d} = 0 := by
  have hnex : ∀ᵐ u ∂η.measure, x ≠ u := by
    have hh : ∀ᵐ u ∂η.measure, u ≠ x := ae_iff.mpr (by simpa using hx)
    exact hh.mono fun _ hu => hu.symm
  have hBoth : ∀ᵐ u ∂η.measure, x+d ≠ u ∧ x-d ≠ u := by
    filter_upwards [hnex, hq] with u hux huq
    exact symmetric_displacements_ne hux huq
  constructor
  · simpa using ae_iff.mp (hBoth.mono fun u hu => hu.1.symm)
  · simpa using ae_iff.mp (hBoth.mono fun u hu => hu.2.symm)

/-- The exterior contribution of v1 equations (11)–(12), for one interior
point and a perturbation which vanishes almost everywhere on the exterior. -/
theorem exterior_log_ratio_cancellation {β : ℝ} (hβ : 0 ≤ β)
    (η : Configuration) (φ ω : ℝ → ℝ) (a x : ℝ)
    (hzero : η.measure {0} = 0) (hx : η.measure {x} = 0)
    (hφ : ∀ᵐ u ∂η.measure, φ u = 0)
    (hq : ∀ᵐ u ∂η.measure, |a * ((φ x - φ u)/(x-u))| < 1)
    (hw₀ : 0 < ω x) (hwPlus : 0 < ω (x+a*φ x)) (hwMinus : 0 < ω (x-a*φ x))
    (hlim₀ : Tendsto (exteriorWeightCutoff β η x) atTop (𝓝 (ω x)))
    (hlimPlus : Tendsto (exteriorWeightCutoff β η (x+a*φ x)) atTop (𝓝 (ω (x+a*φ x))))
    (hlimMinus : Tendsto (exteriorWeightCutoff β η (x-a*φ x)) atTop (𝓝 (ω (x-a*φ x)))) :
    0 ≤ -Real.log (ω (x+a*φ x)/ω x) - Real.log (ω (x-a*φ x)/ω x) ∧
    ENNReal.ofReal (-Real.log (ω (x+a*φ x)/ω x) - Real.log (ω (x-a*φ x)/ω x)) =
      ENNReal.ofReal β * ∫⁻ u,
        ENNReal.ofReal (symmetricLogCost (a * ((φ x - φ u)/(x-u)))) ∂η.measure := by
  have hq' : ∀ᵐ u ∂η.measure, |(a*φ x)/(x-u)| < 1 := by
    filter_upwards [hφ, hq] with u hu huq
    simpa only [hu, sub_zero, mul_div_assoc] using huq
  obtain ⟨hplus, hminus⟩ := measure_symmetric_displacements_eq_zero η x (a*φ x) hx hq'
  have h := exteriorWeight_symmetric_log_of_limits hβ η x (a*φ x)
    (ω x) (ω (x+a*φ x)) (ω (x-a*φ x)) hzero hx hplus hminus hq'
    hw₀ hwPlus hwMinus hlim₀ hlimPlus hlimMinus
  have hLog : -Real.log (ω (x+a*φ x)/ω x) - Real.log (ω (x-a*φ x)/ω x) =
      2 * Real.log (ω x) - Real.log (ω (x+a*φ x)) - Real.log (ω (x-a*φ x)) := by
    rw [Real.log_div hwPlus.ne' hw₀.ne', Real.log_div hwMinus.ne' hw₀.ne']
    ring
  rw [hLog]
  refine ⟨h.1, h.2.trans ?_⟩
  congr 1
  apply lintegral_congr_ae
  filter_upwards [hφ] with u hu
  simp only [hu, sub_zero, mul_div_assoc]

/-- For the paper's Lipschitz cutoff, the amplitude restriction supplies the
strict difference-quotient bound uniformly in both locations. -/
theorem exterior_cutoff_log_ratio_cancellation {β R a : ℝ}
    (hβ : 0 ≤ β) (hR : 0 < R) (ha : |a| < R)
    (η : Configuration) (ω : ℝ → ℝ) (x : ℝ)
    (hzero : η.measure {0} = 0) (hx : η.measure {x} = 0)
    (hφ : ∀ᵐ u ∂η.measure, cutoff R u = 0)
    (hw₀ : 0 < ω x) (hwPlus : 0 < ω (x+a*cutoff R x))
    (hwMinus : 0 < ω (x-a*cutoff R x))
    (hlim₀ : Tendsto (exteriorWeightCutoff β η x) atTop (𝓝 (ω x)))
    (hlimPlus : Tendsto (exteriorWeightCutoff β η (x+a*cutoff R x)) atTop
      (𝓝 (ω (x+a*cutoff R x))))
    (hlimMinus : Tendsto (exteriorWeightCutoff β η (x-a*cutoff R x)) atTop
      (𝓝 (ω (x-a*cutoff R x)))) :
    0 ≤ -Real.log (ω (x+a*cutoff R x)/ω x) - Real.log (ω (x-a*cutoff R x)/ω x) ∧
    ENNReal.ofReal (-Real.log (ω (x+a*cutoff R x)/ω x) -
      Real.log (ω (x-a*cutoff R x)/ω x)) =
      ENNReal.ofReal β * ∫⁻ u, pairCost R a (x,u) ∂η.measure := by
  have hq (u : ℝ) : |a * cutoffQuotient R x u| < 1 := calc
    _ = |a| * |cutoffQuotient R x u| := abs_mul _ _
    _ ≤ |a| * (1/R) := mul_le_mul_of_nonneg_left (abs_cutoffQuotient_le hR x u) (abs_nonneg a)
    _ = |a| / R := by ring
    _ < 1 := (div_lt_one hR).mpr ha
  simpa only [pairCost, cutoffQuotient] using exterior_log_ratio_cancellation hβ η
    (cutoff R) ω a x hzero hx hφ (ae_of_all _ hq) hw₀ hwPlus hwMinus
      hlim₀ hlimPlus hlimMinus

/-- Sum the exterior cancellation over all interior labels. -/
theorem exterior_cutoff_log_ratio_cancellation_sum {β R a : ℝ} {n : ℕ}
    (hβ : 0 ≤ β) (hR : 0 < R) (ha : |a| < R)
    (η : Configuration) (ω : ℝ → ℝ) (x : Fin n → ℝ)
    (hzero : η.measure {0} = 0) (hx : ∀ i, η.measure {x i} = 0)
    (hφ : ∀ᵐ u ∂η.measure, cutoff R u = 0)
    (hw : ∀ i, 0 < ω (x i) ∧ 0 < ω (x i+a*cutoff R (x i)) ∧
      0 < ω (x i-a*cutoff R (x i)))
    (hlim₀ : ∀ i, Tendsto (exteriorWeightCutoff β η (x i)) atTop (𝓝 (ω (x i))))
    (hlimPlus : ∀ i, Tendsto (exteriorWeightCutoff β η (x i+a*cutoff R (x i))) atTop
      (𝓝 (ω (x i+a*cutoff R (x i)))))
    (hlimMinus : ∀ i, Tendsto (exteriorWeightCutoff β η (x i-a*cutoff R (x i))) atTop
      (𝓝 (ω (x i-a*cutoff R (x i))))) :
    0 ≤ ∑ i, (-Real.log (ω (x i+a*cutoff R (x i))/ω (x i)) -
      Real.log (ω (x i-a*cutoff R (x i))/ω (x i))) ∧
    ENNReal.ofReal (∑ i, (-Real.log (ω (x i+a*cutoff R (x i))/ω (x i)) -
      Real.log (ω (x i-a*cutoff R (x i))/ω (x i)))) =
      ENNReal.ofReal β * ∫⁻ u, ∑ i, pairCost R a (x i,u) ∂η.measure := by
  have hPoint (i : Fin n) := exterior_cutoff_log_ratio_cancellation hβ hR ha η ω (x i)
    hzero (hx i) hφ (hw i).1 (hw i).2.1 (hw i).2.2 (hlim₀ i) (hlimPlus i) (hlimMinus i)
  refine ⟨Finset.sum_nonneg (fun i _ => (hPoint i).1), ?_⟩
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => (hPoint i).1)]
  simp_rw [(hPoint _).2]
  have hm (i : Fin n) : Measurable (fun u : ℝ => pairCost R a (x i,u)) :=
    (measurable_pairCost R a).comp (measurable_const.prodMk measurable_id)
  rw [lintegral_finsetSum _ (fun i _ => hm i), Finset.mul_sum]

end SineBetaTailTriviality

end
