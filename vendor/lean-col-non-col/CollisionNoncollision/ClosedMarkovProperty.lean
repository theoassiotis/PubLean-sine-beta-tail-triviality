module

public import CollisionNoncollision.CoreCalculus
public import CollisionNoncollision.ClosedEnergyLowerSemicontinuity
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Mul

                                                                                 

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology ContDiff

noncomputable section

/-- Unit clipping, in the paper's usual normal-contraction convention. -/
def unitClip (x : ℝ) : ℝ := min 1 (max 0 x)

/-- Smooth positive part used to approximate unit clipping. -/
def smoothPositive (ε x : ℝ) : ℝ := (x + Real.sqrt (x ^ 2 + ε ^ 2)) / 2

/-- Smooth clipping family with uniform derivative bound one. -/
def smoothClip (ε x : ℝ) : ℝ := smoothPositive ε x - smoothPositive ε (x - 1)

private theorem positive_sqrt_arg {ε : ℝ} (hε : 0 < ε) (x : ℝ) : 0 < x ^ 2 + ε ^ 2 := by
  positivity

theorem contDiff_smoothPositive {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (smoothPositive ε) := by
  have hs : ContDiff ℝ ∞ (fun x : ℝ => Real.sqrt (x ^ 2 + ε ^ 2)) :=
    ((contDiff_id.pow 2).add contDiff_const).sqrt (fun x => (positive_sqrt_arg hε x).ne')
  exact (contDiff_id.add hs).div_const 2

theorem contDiff_smoothClip {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (smoothClip ε) :=
  (contDiff_smoothPositive hε).sub ((contDiff_smoothPositive hε).comp (contDiff_id.sub contDiff_const))

theorem hasDerivAt_smoothPositive {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (smoothPositive ε) ((1 + x / Real.sqrt (x ^ 2 + ε ^ 2)) / 2) x := by
  have hh := (((hasDerivAt_id x).pow 2).add_const (ε ^ 2)).sqrt (positive_sqrt_arg hε x).ne'
  convert ((hasDerivAt_id x).add hh).div_const 2 using 1
  · funext y; rfl
  · simp only [id_eq, Pi.pow_apply, Nat.reduceSub, pow_one]; ring

theorem hasDerivAt_smoothClip {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (smoothClip ε)
      ((x / Real.sqrt (x ^ 2 + ε ^ 2) - (x - 1) / Real.sqrt ((x - 1) ^ 2 + ε ^ 2)) / 2) x := by
  have hh := (hasDerivAt_smoothPositive hε x).sub
    ((hasDerivAt_smoothPositive hε (x - 1)).comp x ((hasDerivAt_id x).sub_const 1))
  convert hh using 1
  · rfl
  · ring

private theorem ratio_sqrt_abs_le_one {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    |x / Real.sqrt (x ^ 2 + ε ^ 2)| ≤ 1 := by
  rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (positive_sqrt_arg hε x))]
  exact (div_le_one₀ (Real.sqrt_pos.mpr (positive_sqrt_arg hε x))).mpr
    (Real.abs_le_sqrt (by nlinarith [sq_nonneg ε]))

theorem abs_deriv_smoothClip_le_one {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    |deriv (smoothClip ε) x| ≤ 1 := by
  rw [(hasDerivAt_smoothClip hε x).deriv, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply (div_le_one₀ (by norm_num : (0 : ℝ) < 2)).mpr
  exact (abs_sub _ _).trans (by linarith [ratio_sqrt_abs_le_one hε x, ratio_sqrt_abs_le_one hε (x - 1)])

private theorem max_zero_formula (x : ℝ) : max 0 x = (x + |x|) / 2 := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_right hx, abs_of_nonneg hx]; ring
  · rw [max_eq_left (le_of_not_ge hx), abs_of_nonpos (le_of_not_ge hx)]; ring

private theorem sqrt_regularization_error {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    0 ≤ Real.sqrt (x ^ 2 + ε ^ 2) - |x| ∧
      Real.sqrt (x ^ 2 + ε ^ 2) - |x| ≤ ε := by
  constructor
  · exact sub_nonneg.mpr (Real.abs_le_sqrt (by nlinarith [sq_nonneg ε]))
  · have hh : Real.sqrt (x ^ 2 + ε ^ 2) ≤ |x| + ε :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_abs x, abs_nonneg x]⟩
    linarith

theorem smoothPositive_error_le {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    |smoothPositive ε x - max 0 x| ≤ ε / 2 := by
  rw [smoothPositive, max_zero_formula]
  have h := sqrt_regularization_error hε x
  rw [abs_of_nonneg (by linarith : 0 ≤ (x + Real.sqrt (x ^ 2 + ε ^ 2)) / 2 - (x + |x|) / 2)]
  linarith

theorem unitClip_eq_positive_difference (x : ℝ) :
    unitClip x = max 0 x - max 0 (x - 1) := by
  unfold unitClip
  rcases le_total x 0 with hx | hx
  · rw [max_eq_left hx, max_eq_left (by linarith : x - 1 ≤ 0), min_eq_right (by norm_num)]; ring
  · rcases le_total x 1 with hx1 | hx1
    · rw [max_eq_right hx, max_eq_left (by linarith : x - 1 ≤ 0), min_eq_right hx1]; ring
    · rw [max_eq_right hx, max_eq_right (by linarith : 0 ≤ x - 1), min_eq_left hx1]; ring

theorem smoothClip_error_le {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    |smoothClip ε x - unitClip x| ≤ ε := by
  rw [smoothClip, unitClip_eq_positive_difference]
  have heq : smoothPositive ε x - smoothPositive ε (x - 1) - (max 0 x - max 0 (x - 1)) =
      (smoothPositive ε x - max 0 x) - (smoothPositive ε (x - 1) - max 0 (x - 1)) := by ring
  rw [heq]
  exact (abs_sub _ _).trans (by linarith [smoothPositive_error_le hε x, smoothPositive_error_le hε (x - 1)])

theorem lipschitzWith_unitClip : LipschitzWith 1 unitClip :=
  (LipschitzWith.id.const_max 0).const_min 1

@[simp] theorem unitClip_zero : unitClip 0 = 0 := by norm_num [unitClip]


private theorem l2DistanceSq_eq_lintegral_sq {μ : Law} {f g : Configuration → ℝ}
    (hf : MemLp f 2 (μ : Measure Configuration)) (hg : MemLp g 2 (μ : Measure Configuration)) :
    l2DistanceSq μ f g = ∫⁻ θ, ENNReal.ofReal ((f θ - g θ) ^ 2) ∂(μ : Measure Configuration) := by
  have hh := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num)
    (hf.aestronglyMeasurable.sub hg.aestronglyMeasurable)
  have htwo : (eLpNorm (fun θ => f θ - g θ) 2 (μ : Measure Configuration)) ^ (2 : ℕ) =
      ∫⁻ θ, ‖f θ - g θ‖ₑ ^ (2 : ℕ) ∂(μ : Measure Configuration) := by
    convert hh using 1 <;> norm_num
    rfl
  rw [l2DistanceSq, htwo]
  apply lintegral_congr
  intro θ
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

private theorem smoothClip_difference_sq_le {ε : ℝ} (hε : 0 < ε) (x y : ℝ) :
    (smoothClip ε x - unitClip y) ^ 2 ≤ 2 * ε ^ 2 + 2 * (x - y) ^ 2 := by
  have hclip : |unitClip x - unitClip y| ≤ |x - y| := by
    simpa only [Real.norm_eq_abs, NNReal.coe_one, one_mul] using lipschitzWith_unitClip.norm_sub_le x y
  have htotal : |smoothClip ε x - unitClip y| ≤ ε + |x - y| := by
    calc
      _ = |(smoothClip ε x - unitClip x) + (unitClip x - unitClip y)| := by congr 1; ring
      _ ≤ |smoothClip ε x - unitClip x| + |unitClip x - unitClip y| := abs_add_le _ _
      _ ≤ ε + |x - y| := add_le_add (smoothClip_error_le hε x) hclip
  nlinarith [sq_abs (smoothClip ε x - unitClip y), sq_abs (x - y),
    abs_nonneg (smoothClip ε x - unitClip y), abs_nonneg (x - y), sq_nonneg (ε - |x - y|)]

theorem l2DistanceSq_smoothClip_le {μ : Law} {ε : ℝ} (hε : 0 < ε)
    {f g : Configuration → ℝ} (hf : IsCore μ f) (hg : MemLp g 2 (μ : Measure Configuration)) :
    l2DistanceSq μ (smoothClip ε ∘ f) (unitClip ∘ g) ≤
      2 * ENNReal.ofReal (ε ^ 2) + 2 * l2DistanceSq μ f g := by
  have hsm := hf.comp (contDiff_smoothClip hε) (abs_deriv_smoothClip_le_one hε)
  have hcl := lipschitzWith_unitClip.comp_memLp unitClip_zero hg
  rw [l2DistanceSq_eq_lintegral_sq hsm.2.1 hcl, l2DistanceSq_eq_lintegral_sq hf.2.1 hg]
  calc
    _ ≤ ∫⁻ θ, ENNReal.ofReal (2 * ε ^ 2 + 2 * (f θ - g θ) ^ 2) ∂(μ : Measure Configuration) :=
      lintegral_mono fun θ => ENNReal.ofReal_le_ofReal (smoothClip_difference_sq_le hε (f θ) (g θ))
    _ = _ := by
      have hpoint (θ : Configuration) :
          ENNReal.ofReal (2 * ε ^ 2 + 2 * (f θ - g θ) ^ 2) =
            2 * ENNReal.ofReal (ε ^ 2) + 2 * ENNReal.ofReal ((f θ - g θ) ^ 2) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      simp_rw [hpoint]
      rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
      simp
      rw [lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]

/-- The smooth contractions used for the diagonal approximation. -/
def smoothClipCore (μ : Law) (u : ℕ → Core μ) (n : ℕ) : Core μ :=
  ⟨smoothClip (1 / ((n : ℝ) + 1)) ∘ (u n).val,
    (u n).property.comp (contDiff_smoothClip (by positivity))
      (abs_deriv_smoothClip_le_one (by positivity))⟩

theorem preEnergy_smoothClipCore_le (μ : Law) (u : ℕ → Core μ) (n : ℕ) :
    preEnergy μ (smoothClipCore μ u n).val ≤ preEnergy μ (u n).val := by
  change preEnergy μ (smoothClip (1 / ((n : ℝ) + 1)) ∘ (u n).val) ≤ _
  have hh := preEnergy_comp_le (μ := μ) (u n).property.1 (contDiff_smoothClip (by positivity :
    0 < 1 / ((n : ℝ) + 1))) (abs_deriv_smoothClip_le_one (by positivity))
  simpa only [one_pow, ENNReal.ofReal_one, one_mul] using hh

theorem ApproximatesL2.smoothClipCore {μ : Law} {u : ℕ → Core μ} {f : Configuration → ℝ}
    (hf : MemLp f 2 (μ : Measure Configuration)) (hu : ApproximatesL2 μ u f) :
    ApproximatesL2 μ (smoothClipCore μ u) (unitClip ∘ f) := by
  have hε : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) ^ (2 : ℕ)) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow (2 : ℕ)
  have hεE := ENNReal.tendsto_ofReal hε
  have hb := (ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞)) hεE (Or.inr (by norm_num))).add
    (ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞)) hu (Or.inr (by norm_num)))
  have hb' : Tendsto (fun n : ℕ => 2 * ENNReal.ofReal ((1 / ((n : ℝ) + 1)) ^ (2 : ℕ)) +
      2 * l2DistanceSq μ (u n).val f) atTop (𝓝 0) := by simpa only [ENNReal.ofReal_zero, mul_zero, zero_add] using hb
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb'
  · exact Eventually.of_forall fun _ => bot_le
  · exact Eventually.of_forall fun n => l2DistanceSq_smoothClip_le (by positivity) (u n).property hf


private theorem HasClosedEnergy.unitClip_witness_le_add {μ : Law} {f : Configuration → ℝ}
    {e : ℝ≥0∞} (hf : HasClosedEnergy μ f e) (δ : ℝ≥0) (hδ : 0 < δ) :
    ∃ e' ≤ e + (δ : ℝ≥0∞), HasClosedEnergy μ (unitClip ∘ f) e' := by
  obtain ⟨hfLp, he, u, huf, _, hE⟩ := hf
  have hlt : e < e + (δ : ℝ≥0∞) := ENNReal.lt_add_right he.ne (ENNReal.coe_pos.mpr hδ).ne'
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hE (Iio_mem_nhds hlt))
  let v : ℕ → Core μ := fun j => u (j + N)
  have hv : ApproximatesL2 μ v f := huf.comp (tendsto_add_atTop_nat N)
  have hclipLp := lipschitzWith_unitClip.comp_memLp unitClip_zero hfLp
  have hC : e + (δ : ℝ≥0∞) ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨he.ne, ENNReal.coe_ne_top⟩
  apply HasClosedEnergy.of_tendsto_of_bound hclipLp (smoothClipCore μ v)
    (hv.smoothClipCore hfLp) hC
  intro j
  exact (preEnergy_smoothClipCore_le μ v j).trans (hN (j + N) (Nat.le_add_left N j)).le

/-- Unit clipping preserves the actual sequential closed domain. -/
theorem ClosedDomain.unitClip {μ : Law} {f : Configuration → ℝ} (hf : ClosedDomain μ f) :
    ClosedDomain μ (unitClip ∘ f) := by
  obtain ⟨e, he⟩ := hf
  obtain ⟨e', _, he'⟩ := he.unitClip_witness_le_add 1 zero_lt_one
  exact ⟨e', he'⟩

/-- Unit clipping has an actual closed-energy witness bounded by the supplied
energy, under the explicit closability assumption. -/
theorem HasClosedEnergy.unitClip {μ : Law} (hclos : Closable μ)
    {f : Configuration → ℝ} {e : ℝ≥0∞} (hf : HasClosedEnergy μ f e) :
    ∃ e' ≤ e, HasClosedEnergy μ (unitClip ∘ f) e' := by
  obtain ⟨e', _, he'⟩ := hf.unitClip_witness_le_add 1 zero_lt_one
  refine ⟨e', ?_, he'⟩
  apply ENNReal.le_of_forall_pos_le_add
  intro δ hδ _
  obtain ⟨eδ, hbound, heδ⟩ := hf.unitClip_witness_le_add δ hδ
  rwa [he'.unique hclos heδ]

                                                                       
                                               
theorem closedEnergy_unitClip_le {μ : Law} (hclos : Closable μ)
    {f : Configuration → ℝ} (hf : ClosedDomain μ f) :
    closedEnergy μ (unitClip ∘ f) ≤ closedEnergy μ f := by
  obtain ⟨e, he⟩ := hf
  obtain ⟨e', hbound, he'⟩ := he.unitClip hclos
  rwa [closedEnergy_eq_of_hasClosedEnergy hclos he', closedEnergy_eq_of_hasClosedEnergy hclos he]

/-- Domain and energy formulation of the unit Markov contraction. -/
theorem closed_markov_unitClip {μ : Law} (hclos : Closable μ)
    {f : Configuration → ℝ} (hf : ClosedDomain μ f) :
    ClosedDomain μ (fun θ => min 1 (max 0 (f θ))) ∧
      closedEnergy μ (fun θ => min 1 (max 0 (f θ))) ≤ closedEnergy μ f :=
  ⟨hf.unitClip, closedEnergy_unitClip_le hclos hf⟩


theorem unitClip_nonneg (x : ℝ) : 0 ≤ unitClip x :=
  le_min (by norm_num) (le_max_left _ _)

theorem unitClip_le_one (x : ℝ) : unitClip x ≤ 1 := min_le_left _ _

@[simp] theorem unitClip_of_one_le {x : ℝ} (hx : 1 ≤ x) : unitClip x = 1 := by
  rw [unitClip, min_eq_left]
  exact hx.trans (le_max_right _ _)

@[simp] theorem unitClip_of_mem_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : unitClip x = x := by
  rw [unitClip, max_eq_right hx.1, min_eq_right hx.2]

theorem abs_unitClip_le_abs (x : ℝ) : |unitClip x| ≤ |x| := by
  simpa only [unitClip_zero, sub_zero, NNReal.coe_one, one_mul, Real.norm_eq_abs] using
    lipschitzWith_unitClip.norm_sub_le x 0

theorem l2DistanceSq_unitClip_zero_le {μ : Law} {f : Configuration → ℝ}
    (hf : MemLp f 2 (μ : Measure Configuration)) :
    l2DistanceSq μ (unitClip ∘ f) 0 ≤ l2DistanceSq μ f 0 := by
  have hcl := lipschitzWith_unitClip.comp_memLp unitClip_zero hf
  have hnorm : eLpNorm (unitClip ∘ f) 2 (μ : Measure Configuration) ≤
      eLpNorm f 2 (μ : Measure Configuration) :=
    eLpNorm_mono hcl.aestronglyMeasurable (fun θ => abs_unitClip_le_abs (f θ))
  simp only [l2DistanceSq, Pi.zero_apply, sub_zero]
  change eLpNorm (unitClip ∘ f) 2 (μ : Measure Configuration) ^ (2 : ℕ) ≤
    eLpNorm f 2 (μ : Measure Configuration) ^ (2 : ℕ)
  exact pow_le_pow_left' hnorm 2

/-- The unit Markov contraction decreases the actual closed graph norm too. -/
theorem formNormSq_unitClip_le {μ : Law} (hclos : Closable μ)
    {f : Configuration → ℝ} (hf : ClosedDomain μ f) :
    formNormSq μ (unitClip ∘ f) ≤ formNormSq μ f :=
  add_le_add (closedEnergy_unitClip_le hclos hf) (l2DistanceSq_unitClip_zero_le hf.choose_spec.1)

end
end CollisionNoncollision
