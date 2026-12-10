module

public import SineBetaDLR.GibbsEntropy
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal Topology

namespace SineBetaDLR

noncomputable section

variable {X : Type*} [MeasurableSpace X]

/-- The probability obtained by normalizing an integrable nonnegative weight. -/
def normalizedWeightLaw (base : Measure X) (w : X → ℝ)
    (hw : Integrable w base) (hw₀ : 0 ≤ w) (hZ : 0 < ∫ x, w x ∂base) :
    ProbabilityMeasure X := by
  let Z := ∫ x, w x ∂base
  refine ⟨base.withDensity (fun x => ENNReal.ofReal (w x / Z)), ⟨?_⟩⟩
  have hInt : Integrable (fun x => w x / Z) base := hw.div_const _
  have h₀ (x : X) : 0 ≤ w x / Z := div_nonneg (hw₀ x) hZ.le
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall h₀), integral_div,
    div_self hZ.ne', ENNReal.ofReal_one]

/-- An integrable envelope for the unnormalised densities gives convergence of
the partition functions and L¹ convergence of the normalised densities in (72). -/
theorem normalizedWeight_tendsto_of_dominated
    {base : Measure X} {wN : ℕ → X → ℝ} {w bound : X → ℝ}
    (hN : ∀ n, Measurable (wN n)) (hw : Measurable w)
    (hN₀ : ∀ n, 0 ≤ wN n) (hw₀ : 0 ≤ w)
    (hB : Integrable bound base)
    (hNB : ∀ n, ∀ᵐ x ∂base, wN n x ≤ bound x)
    (hwB : ∀ᵐ x ∂base, w x ≤ bound x)
    (hpt : ∀ᵐ x ∂base, Tendsto (fun n => wN n x) atTop (𝓝 (w x)))
    (hZ₀ : 0 < ∫ x, w x ∂base) :
    let ZN (n : ℕ) := ∫ x, wN n x ∂base
    let Z := ∫ x, w x ∂base
    Tendsto ZN atTop (𝓝 Z) ∧
      Tendsto (fun n => ∫ x, |wN n x / ZN n - w x / Z| ∂base) atTop (𝓝 0) := by
  let ZN (n : ℕ) := ∫ x, wN n x ∂base
  let Z := ∫ x, w x ∂base
  have hZ : Tendsto ZN atTop (𝓝 Z) :=
    tendsto_integral_of_dominated_convergence bound (fun n => (hN n).aestronglyMeasurable) hB
      (fun n => (hNB n).mono fun x h => by simpa [Real.norm_of_nonneg (hN₀ n x)] using h) hpt
  have hNZ : ∀ᶠ n in atTop, Z / 2 < ZN n :=
    (tendsto_order.mp hZ).1 _ (half_lt_self hZ₀)
  obtain ⟨N, hAfter⟩ := eventually_atTop.mp hNZ
  let g (n : ℕ) (x : X) := |wN (N + n) x / ZN (N + n) - w x / Z|
  have hSm : Tendsto (fun n : ℕ => N + n) atTop atTop :=
    tendsto_atTop_atTop.mpr fun n => ⟨n, fun m hm => by omega⟩
  have hMeas (n : ℕ) : AEStronglyMeasurable (g n) base :=
    (continuous_abs.measurable.comp (((hN (N + n)).div_const _).sub
      (hw.div_const _))).aestronglyMeasurable
  have hBd (n : ℕ) : ∀ᵐ x ∂base, ‖g n x‖ ≤ (3 / Z) * bound x := by
    have hA := hAfter (N + n) (by omega)
    have hPos : 0 < ZN (N + n) := by linarith
    filter_upwards [hNB (N + n), hwB] with x hx hy
    have h₁ : wN (N + n) x / ZN (N + n) ≤ (2 / Z) * bound x := by
      calc
        _ ≤ bound x / ZN (N + n) := div_le_div_of_nonneg_right hx hPos.le
        _ ≤ bound x / (Z / 2) := div_le_div_of_nonneg_left ((hN₀ (N + n) x).trans hx)
          (by positivity) hA.le
        _ = _ := by ring
    have h₂ : w x / Z ≤ bound x / Z := div_le_div_of_nonneg_right hy hZ₀.le
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    calc
      _ ≤ |wN (N + n) x / ZN (N + n)| + |w x / Z| := abs_sub _ _
      _ ≤ (2 / Z) * bound x + bound x / Z := by
        rw [abs_of_nonneg (div_nonneg (hN₀ _ _) hPos.le),
          abs_of_nonneg (div_nonneg (hw₀ _) hZ₀.le)]
        exact add_le_add h₁ h₂
      _ = _ := by ring
  have hCon : ∀ᵐ x ∂base, Tendsto (fun n => g n x) atTop (𝓝 ((fun _ : X => (0 : ℝ)) x)) := by
    filter_upwards [hpt] with x hx
    have hQuot := (hx.comp hSm).div (hZ.comp hSm) hZ₀.ne'
    simpa [g, Function.comp_def] using (hQuot.sub_const (w x / Z)).abs
  have hShift := tendsto_integral_of_dominated_convergence (fun x => (3 / Z) * bound x)
    hMeas (hB.const_mul _) hBd hCon
  refine ⟨hZ, ?_⟩
  have hDrop : Tendsto (fun n : ℕ => n - N) atTop atTop :=
    tendsto_atTop_atTop.mpr fun n => ⟨N + n, fun m hm => by omega⟩
  have hTail : ∀ᶠ n in atTop, N ≤ n := eventually_ge_atTop _
  refine (show Tendsto (fun n => (∫ x, g (n - N) x ∂base)) atTop (𝓝 0) by
    change Tendsto ((fun n => ∫ x, g n x ∂base) ∘ (fun n => n - N)) atTop (𝓝 0)
    simpa only [integral_zero] using hShift.comp hDrop).congr' ?_
  filter_upwards [hTail] with n hn
  have hn' : N + (n - N) = n := by omega
  simp [g, hn', Z, ZN]


private theorem integral_normalizedWeightLaw {base : Measure X} {w : X → ℝ}
    (hw : Integrable w base) (hw₀ : 0 ≤ w) (hZ : 0 < ∫ x, w x ∂base) (f : X → ℝ) :
    (∫ x, f x ∂(normalizedWeightLaw base w hw hw₀ hZ).toMeasure) =
      ∫ x, (w x / (∫ y, w y ∂base)) * f x ∂base := by
  let Z := ∫ x, w x ∂base
  change (∫ x, f x ∂base.withDensity (fun y => ENNReal.ofReal (w y / Z))) =
    ∫ x, (w x / Z) * f x ∂base
  rw [integral_withDensity_eq_integral_toReal_smul₀
    (hw.aestronglyMeasurable.aemeasurable.div_const Z).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change (ENNReal.ofReal (w x / Z)).toReal • f x = (w x / Z) * f x
    rw [ENNReal.toReal_ofReal (div_nonneg (hw₀ x) hZ.le), smul_eq_mul]

/-- The L¹ difference of normalized densities bounds the difference of
expectations uniformly over bounded measurable tests. -/
theorem abs_integral_normalizedWeightLaw_sub_le
    {base : Measure X} {w v : X → ℝ} (hw : Integrable w base) (hv : Integrable v base)
    (hw₀ : 0 ≤ w) (hv₀ : 0 ≤ v)
    (hZw : 0 < ∫ x, w x ∂base) (hZv : 0 < ∫ x, v x ∂base)
    {f : X → ℝ} (hf : Measurable f) {C : ℝ} (hBound : ∀ x, |f x| ≤ C) :
    |(∫ x, f x ∂(normalizedWeightLaw base w hw hw₀ hZw).toMeasure) -
      (∫ x, f x ∂(normalizedWeightLaw base v hv hv₀ hZv).toMeasure)| ≤
      C * ∫ x, |w x / (∫ y, w y ∂base) - v x / (∫ y, v y ∂base)| ∂base := by
  let a (x : X) := w x / (∫ y, w y ∂base)
  let b (x : X) := v x / (∫ y, v y ∂base)
  have hIntA : Integrable a base := hw.div_const _
  have hIntB : Integrable b base := hv.div_const _
  have hMul (d : X → ℝ) (hd : Integrable d base) :
      Integrable (fun x => d x * f x) base :=
    (hd.abs.const_mul C).mono' (hd.aestronglyMeasurable.mul hf.aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul, mul_comm C]
        exact mul_le_mul_of_nonneg_left (hBound x) (abs_nonneg _))
  rw [integral_normalizedWeightLaw hw hw₀ hZw, integral_normalizedWeightLaw hv hv₀ hZv]
  change |(∫ x, a x * f x ∂base) - (∫ x, b x * f x ∂base)| ≤
    C * ∫ x, |a x - b x| ∂base
  rw [← integral_sub (hMul a hIntA) (hMul b hIntB), ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono ?_ ?_ fun x => ?_)
  · convert (hMul (a - b) (hIntA.sub hIntB)).abs using 1
    ext x
    simp [sub_mul]
  · exact (hIntA.sub hIntB).abs.const_mul _
  · rw [← sub_mul, abs_mul, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hBound x) (abs_nonneg _)

/-- For measurable sets the preceding bound is uniform with constant one.
This is the total variation convergence in (72). -/
theorem abs_measure_normalizedWeightLaw_sub_le
    {base : Measure X} {w v : X → ℝ} (hw : Integrable w base) (hv : Integrable v base)
    (hw₀ : 0 ≤ w) (hv₀ : 0 ≤ v)
    (hZw : 0 < ∫ x, w x ∂base) (hZv : 0 < ∫ x, v x ∂base)
    {A : Set X} (hA : MeasurableSet A) :
    |(normalizedWeightLaw base w hw hw₀ hZw).toMeasure.real A -
      (normalizedWeightLaw base v hv hv₀ hZv).toMeasure.real A| ≤
      ∫ x, |w x / (∫ y, w y ∂base) - v x / (∫ y, v y ∂base)| ∂base := by
  let f : X → ℝ := A.indicator 1
  have hf : Measurable f := measurable_const.indicator hA
  have hB (x : X) : |f x| ≤ 1 := by
    by_cases hx : x ∈ A <;> simp [f, hx]
  simpa only [f, integral_indicator_one hA, one_mul] using
    abs_integral_normalizedWeightLaw_sub_le hw hv hw₀ hv₀ hZw hZv hf hB

/-- The L¹ control in (72) implies convergence of the Gibbs laws in the weak
topology used to take a limiting coupling. -/
theorem normalizedWeightLaw_tendsto_of_densityL1
    [TopologicalSpace X] [OpensMeasurableSpace X]
    {base : Measure X} {wN : ℕ → X → ℝ} {w : X → ℝ}
    (hN : ∀ n, Integrable (wN n) base) (hw : Integrable w base)
    (hN₀ : ∀ n, 0 ≤ wN n) (hw₀ : 0 ≤ w)
    (hZN : ∀ n, 0 < ∫ x, wN n x ∂base) (hZ : 0 < ∫ x, w x ∂base)
    (hL1 : Tendsto (fun n => ∫ x, |wN n x / (∫ y, wN n y ∂base) -
      w x / (∫ y, w y ∂base)| ∂base) atTop (𝓝 0)) :
    Tendsto (fun n => normalizedWeightLaw base (wN n) (hN n) (hN₀ n) (hZN n)) atTop
      (𝓝 (normalizedWeightLaw base w hw hw₀ hZ)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [Real.dist_eq]
  apply squeeze_zero (fun _ => abs_nonneg _)
  · intro n
    exact abs_integral_normalizedWeightLaw_sub_le (hN n) hw (hN₀ n) hw₀ (hZN n) hZ
      f.continuous.measurable (fun x => by
        simpa only [← Real.norm_eq_abs] using f.norm_coe_le_norm x)
  · simpa only [mul_zero] using hL1.const_mul ‖f‖


theorem normalizedWeightLaw_exp_toMeasure {base : Measure X} {W : X → ℝ}
    (hW : Integrable (fun x => Real.exp (-W x)) base)
    (hp : 0 < ∫ x, Real.exp (-W x) ∂base) :
    (normalizedWeightLaw base (fun x => Real.exp (-W x)) hW
      (fun _x => Real.exp_nonneg _) hp).toMeasure = base.tilted (fun x => -W x) := rfl

theorem normalizedWeightLaw_indicator_exp_toMeasure {base : Measure X} {Ω : Set X}
    (hΩ : MeasurableSet Ω) {V : X → ℝ}
    (hV : Integrable (Ω.indicator fun x => Real.exp (-V x)) base)
    (h₀ : 0 ≤ Ω.indicator fun x => Real.exp (-V x))
    (hp : 0 < ∫ x, Ω.indicator (fun y => Real.exp (-V y)) x ∂base) :
    (normalizedWeightLaw base _ hV h₀ hp).toMeasure =
      (base.restrict Ω).tilted (fun x => -V x) := by
  change base.withDensity (fun x => ENNReal.ofReal
    (Ω.indicator (fun y => Real.exp (-V y)) x /
      (∫ y, Ω.indicator (fun z => Real.exp (-V z)) y ∂base))) =
    (base.restrict Ω).tilted (fun x => -V x)
  rw [integral_indicator hΩ]
  let Z := ∫ y in Ω, Real.exp (-V y) ∂base
  change base.withDensity (fun x => ENNReal.ofReal (Ω.indicator (fun y => Real.exp (-V y)) x / Z)) =
    (base.restrict Ω).withDensity (fun x => ENNReal.ofReal (Real.exp (-V x) / Z))
  rw [← withDensity_indicator hΩ]
  congr 1
  funext x
  by_cases hx : x ∈ Ω <;> simp [hx]

end
end SineBetaDLR
end
