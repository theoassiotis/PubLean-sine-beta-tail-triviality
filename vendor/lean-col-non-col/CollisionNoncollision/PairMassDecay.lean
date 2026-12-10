module

public import CollisionNoncollision.PairMassEstimate
public import CollisionNoncollision.LogarithmicCutoff
public import CollisionNoncollision.TwoPointEstimate
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The geometric mass estimate behind Assiotis–Suzuki, arXiv:2607.22333v1,
(2.7). A slice in the second coordinate becomes the symmetric gap interval
`(-√ε, √ε)` after translation by the first coordinate. -/

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

noncomputable section

/-- The linear repulsion weight on the shrinking gap strip of a fixed window. -/
def gapMassKernel (r ε : ℝ) (p : ℝ × ℝ) : ℝ≥0∞ :=
  if p.1 ∈ Ioo (-r) r ∧ |p.1 - p.2| < Real.sqrt ε then ENNReal.ofReal |p.1 - p.2| else 0

theorem measurable_gapMassKernel (r ε : ℝ) : Measurable (gapMassKernel r ε) := by
  unfold gapMassKernel
  have hm : Measurable (fun p : ℝ × ℝ => |p.1 - p.2|) :=
    (continuous_fst.sub continuous_snd).abs.measurable
  exact Measurable.ite
    ((measurableSet_Ioo.preimage measurable_fst).inter (measurableSet_lt hm measurable_const))
    hm.ennreal_ofReal measurable_const

/-- Translation of the gap support into an interval in the second coordinate. -/
theorem gap_support_iff (x y δ : ℝ) : |x - y| < δ ↔ y ∈ Ioo (x - δ) (x + δ) := by
  rw [abs_lt]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

/-- The geometric gap mass in each fibre is at most `2ε`. -/
theorem lintegral_gap_slice_le {ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) :
    (∫⁻ y : ℝ, if |x - y| < Real.sqrt ε then ENNReal.ofReal |x - y| else 0) ≤
      ENNReal.ofReal (2 * ε) := by
  calc
    _ ≤ ∫⁻ y : ℝ, (Ioo (x - Real.sqrt ε) (x + Real.sqrt ε)).indicator
        (fun _ => ENNReal.ofReal (Real.sqrt ε)) y := by
      apply lintegral_mono
      intro y
      dsimp only
      by_cases hy : |x - y| < Real.sqrt ε
      · rw [ite_eq_left hy, indicator_of_mem ((gap_support_iff ..).mp hy)]
        exact ENNReal.ofReal_le_ofReal hy.le
      · rw [ite_eq_right hy]
        exact bot_le
    _ = ENNReal.ofReal (2 * ε) := by
      rw [lintegral_indicator measurableSet_Ioo, lintegral_const,
        Measure.restrict_apply_univ, Real.volume_Ioo, ← ENNReal.ofReal_mul (Real.sqrt_nonneg ε)]
      congr 1
      nlinarith [Real.sq_sqrt hε]

/-- The geometric double integral in (2.7) is bounded by a fixed window
constant times `ε`. The factor `2` in the slice estimate is inessential. -/
theorem lintegral_gapMassKernel_le {r ε : ℝ} (_hr : 0 ≤ r) (hε : 0 ≤ ε) :
    (∫⁻ p : ℝ × ℝ, gapMassKernel r ε p) ≤ ENNReal.ofReal (4 * r * ε) := by
  rw [Measure.volume_eq_prod, lintegral_prod _ (measurable_gapMassKernel r ε).aemeasurable]
  calc
    _ ≤ ∫⁻ x : ℝ, (Ioo (-r) r).indicator (fun _ => ENNReal.ofReal (2 * ε)) x := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ Ioo (-r) r
      · rw [indicator_of_mem hx]
        simpa only [gapMassKernel, hx, true_and] using lintegral_gap_slice_le hε x
      · rw [indicator_of_notMem hx]
        simp [gapMassKernel, hx]
    _ = _ := by
      rw [lintegral_indicator measurableSet_Ioo, lintegral_const,
        Measure.restrict_apply_univ, Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * ε)]
      congr 1
      ring

/-- The geometric strip mass vanishes as its gap scale shrinks to zero. -/
theorem gapMassKernel_tendsto_zero {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun ε : ℝ => ∫⁻ p : ℝ × ℝ, gapMassKernel r ε p) (𝓝[>] 0) (𝓝 0) := by
  have he : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht : Tendsto (fun ε : ℝ => ENNReal.ofReal (4 * r * ε)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (he.const_mul (4 * r))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Filter.Eventually.of_forall fun _ => bot_le
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact lintegral_gapMassKernel_le hr hε.le

/-- Local linear repulsion and the two cutoff bounds give the geometric
majorant used in (2.7). Both labels may occupy the same position. -/
theorem pairMass_integrand_le {spatialCut h : ℝ → ℝ} {ρ : ℝ × ℝ → ℝ≥0}
    {r ε M C : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hs : ∀ x ∉ Ioo (-r) r, spatialCut x = 0)
    (hSpatial : ∀ x, spatialCut x ∈ Icc (0 : ℝ) M)
    (hh : ∀ t, h t ∈ Icc (0 : ℝ) 1)
    (hzero : ∀ t, Real.sqrt ε ≤ |t| → h t = 0)
    (hρ : ∀ x ∈ Ioo (-r) r, ∀ y ∈ Ioo (-r) r, |x - y| ≤ 1 →
      (ρ (x, y) : ℝ) ≤ C * |x - y|) (p : ℝ × ℝ) :
    ENNReal.ofReal (spatialCut p.1 * spatialCut p.2 * h (p.1 - p.2)) * (ρ p : ℝ≥0∞) ≤
      ENNReal.ofReal (M ^ 2 * C) * gapMassKernel r ε p := by
  by_cases hx : p.1 ∈ Ioo (-r) r
  · by_cases hy : p.2 ∈ Ioo (-r) r
    · by_cases hgap : |p.1 - p.2| < Real.sqrt ε
      · have hsqrt : Real.sqrt ε < 1 := by
          nlinarith [Real.sq_sqrt hε.le, Real.sqrt_nonneg ε]
        have hab : 0 ≤ spatialCut p.1 * spatialCut p.2 * h (p.1 - p.2) :=
          mul_nonneg (mul_nonneg (hSpatial _).1 (hSpatial _).1) (hh _).1
        have habM : spatialCut p.1 * spatialCut p.2 * h (p.1 - p.2) ≤ M ^ 2 := by
          calc
            _ ≤ M * M * 1 := mul_le_mul
              (mul_le_mul (hSpatial _).2 (hSpatial _).2 (hSpatial _).1 hM)
              (hh _).2 (hh _).1 (mul_nonneg hM hM)
            _ = M ^ 2 := by ring
        rw [gapMassKernel, ite_eq_left ⟨hx, hgap⟩, ENNReal.coe_nnreal_eq,
          ← ENNReal.ofReal_mul hab,
          ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg M) hC)]
        apply ENNReal.ofReal_le_ofReal
        have hp := mul_le_mul habM (hρ p.1 hx p.2 hy (hgap.trans hsqrt).le)
          (NNReal.coe_nonneg _) (sq_nonneg M)
        simpa only [mul_assoc] using hp
      · simp [hzero _ (le_of_not_gt hgap)]
    · simp [hs _ hy]
  · simp [hs _ hx]

/-- Quantitative mass estimate after identifying a pair density with Cartesian
coordinates. This is the geometric integral on the right of (2.6). -/
theorem lintegral_pairMass_le {spatialCut h : ℝ → ℝ} {ρ : ℝ × ℝ → ℝ≥0}
    {r ε M C : ℝ} (hr : 0 ≤ r) (hε : 0 < ε) (hε1 : ε < 1) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hs : ∀ x ∉ Ioo (-r) r, spatialCut x = 0)
    (hSpatial : ∀ x, spatialCut x ∈ Icc (0 : ℝ) M)
    (hh : ∀ t, h t ∈ Icc (0 : ℝ) 1)
    (hzero : ∀ t, Real.sqrt ε ≤ |t| → h t = 0)
    (hρ : ∀ x ∈ Ioo (-r) r, ∀ y ∈ Ioo (-r) r, |x - y| ≤ 1 →
      (ρ (x, y) : ℝ) ≤ C * |x - y|) :
    (∫⁻ p : ℝ × ℝ,
      ENNReal.ofReal (spatialCut p.1 * spatialCut p.2 * h (p.1 - p.2)) * (ρ p : ℝ≥0∞)) ≤
      ENNReal.ofReal (4 * r * M ^ 2 * C * ε) := by
  calc
    _ ≤ ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (M ^ 2 * C) * gapMassKernel r ε p :=
      lintegral_mono (pairMass_integrand_le hε hε1 hM hC hs hSpatial hh hzero hρ)
    _ = ENNReal.ofReal (M ^ 2 * C) * ∫⁻ p : ℝ × ℝ, gapMassKernel r ε p :=
      lintegral_const_mul _ (measurable_gapMassKernel r ε)
    _ ≤ ENNReal.ofReal (M ^ 2 * C) * ENNReal.ofReal (4 * r * ε) :=
      mul_le_mul' le_rfl (lintegral_gapMassKernel_le hr hε.le)
    _ = _ := by
      rw [← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg M) hC)]
      congr 1
      ring

/-- Transport the second-correlation mass to Cartesian coordinates and apply
the geometric `O(ε)` bound to the paper's logarithmic cutoff. -/
theorem lintegral_pairWeight_logarithmicCutoff_le {μ : Law} {ρ : Tuple 2 → ℝ≥0}
    (hρ : IsCorrelation μ 2 ρ) {spatialCut : ℝ → ℝ} {r ε M C : ℝ}
    (hr : 0 ≤ r) (hε : 0 < ε) (hε1 : ε < 1) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hs : ∀ x ∉ window r, spatialCut x = 0) (hSpatialMeas : Measurable spatialCut)
    (hSpatial : ∀ x, spatialCut x ∈ Icc (0 : ℝ) M)
    (hρlinear : ∀ x ∈ window r, ∀ y ∈ window r, |x - y| ≤ 1 →
      (ρ (pairTuple x y) : ℝ) ≤ C * |x - y|) :
    (∫⁻ q, pairWeight spatialCut (logarithmicCutoff ε) q * (ρ q : ℝ≥0∞)) ≤
      ENNReal.ofReal (4 * r * M ^ 2 * C * ε) := by
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)
  have hm : Measurable (fun p : ℝ × ℝ =>
      pairWeight spatialCut (logarithmicCutoff ε) (e.symm p) * (ρ (e.symm p) : ℝ≥0∞)) :=
    ((measurable_pairWeight hSpatialMeas
      (logarithmicCutoff_contDiff hε hε1).continuous.measurable).comp e.symm.measurable).mul
      (hρ.1.coe_nnreal_ennreal.comp e.symm.measurable)
  have hmap := (volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ)).lintegral_comp hm
  change (∫⁻ q : Tuple 2, pairWeight spatialCut (logarithmicCutoff ε) (e.symm (e q)) *
    (ρ (e.symm (e q)) : ℝ≥0∞)) = _ at hmap
  simp only [MeasurableEquiv.symm_apply_apply] at hmap
  rw [hmap]
  exact lintegral_pairMass_le hr hε hε1 hM hC hs hSpatial
    (logarithmicCutoff_mem_Icc ε)
    (fun t ht => logarithmicCutoff_eq_zero hε hε1
      (le_trans (by nlinarith [Real.sqrt_nonneg ε] : Real.sqrt ε / 2 ≤ Real.sqrt ε) ht))
    hρlinear

/-- Equation (2.7), quantitatively: the squared `L²` mass is `O(ε)`. -/
theorem l2DistanceSq_logarithmicPairCutoff_le {μ : Law} {ρ : Tuple 2 → ℝ≥0}
    (hρ : IsCorrelation μ 2 ρ) {spatialCut Φ : ℝ → ℝ} {r ε M C : ℝ}
    (hr : 0 ≤ r) (hε : 0 < ε) (hε1 : ε < 1) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hs : ∀ x ∉ window r, spatialCut x = 0) (hSpatialMeas : Measurable spatialCut)
    (hSpatial : ∀ x, spatialCut x ∈ Icc (0 : ℝ) M)
    (hPhi : Measurable Φ) (hPhi0 : ∀ t, Φ t ∈ Icc (0 : ℝ) 1)
    (hPhiLow : ∀ t ∈ Icc (0 : ℝ) (1 / 2), Φ t = 0)
    (hρlinear : ∀ x ∈ window r, ∀ y ∈ window r, |x - y| ≤ 1 →
      (ρ (pairTuple x y) : ℝ) ≤ C * |x - y|) :
    l2DistanceSq μ (pairCutoff spatialCut (logarithmicCutoff ε) Φ) 0 ≤
      ENNReal.ofReal (8 * r * M ^ 2 * C * ε) := by
  calc
    _ ≤ 2 * ∫⁻ q, pairWeight spatialCut (logarithmicCutoff ε) q * (ρ q : ℝ≥0∞) :=
      l2DistanceSq_pairCutoff_le hρ hs hSpatialMeas
        (logarithmicCutoff_contDiff hε hε1).continuous.measurable hPhi hPhi0 hPhiLow
    _ ≤ 2 * ENNReal.ofReal (4 * r * M ^ 2 * C * ε) :=
      mul_le_mul' le_rfl
        (lintegral_pairWeight_logarithmicCutoff_le hρ hr hε hε1 hM hC hs hSpatialMeas hSpatial hρlinear)
    _ = _ := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring

/-- Vanishing `L²` mass of the actual pair cutoff in (2.7). -/
theorem pairCutoff_l2_tendsto_zero {μ : Law} {ρ : Tuple 2 → ℝ≥0}
    (hρ : IsCorrelation μ 2 ρ) {spatialCut Φ : ℝ → ℝ} {r M C : ℝ}
    (hr : 0 ≤ r) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hs : ∀ x ∉ window r, spatialCut x = 0) (hSpatialMeas : Measurable spatialCut)
    (hSpatial : ∀ x, spatialCut x ∈ Icc (0 : ℝ) M)
    (hPhi : Measurable Φ) (hPhi0 : ∀ t, Φ t ∈ Icc (0 : ℝ) 1)
    (hPhiLow : ∀ t ∈ Icc (0 : ℝ) (1 / 2), Φ t = 0)
    (hρlinear : ∀ x ∈ window r, ∀ y ∈ window r, |x - y| ≤ 1 →
      (ρ (pairTuple x y) : ℝ) ≤ C * |x - y|) :
    Tendsto (fun ε : ℝ => l2DistanceSq μ
      (pairCutoff spatialCut (logarithmicCutoff ε) Φ) 0) (𝓝[>] 0) (𝓝 0) := by
  have he : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht : Tendsto (fun ε : ℝ => ENNReal.ofReal (8 * r * M ^ 2 * C * ε))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (he.const_mul (8 * r * M ^ 2 * C))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Filter.Eventually.of_forall fun _ => bot_le
  · filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds]
      with ε hε hε1
    exact l2DistanceSq_logarithmicPairCutoff_le hρ hr hε hε1 hM hC
      hs hSpatialMeas hSpatial hPhi hPhi0 hPhiLow hρlinear

end
end CollisionNoncollision
