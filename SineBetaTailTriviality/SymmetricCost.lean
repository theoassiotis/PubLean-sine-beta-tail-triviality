module

public import SineBetaTailTriviality.CutoffEstimates
public import SineBetaTailTriviality.ProofInputs
public import SineBetaTailTriviality.TailInvariance
public import SineBetaDLR.Intensity
import Mathlib.Tactic

@[expose] public section

open Filter InformationTheory MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaTailTriviality

open SineBetaDLR

/-- The real logarithmic cost of a pair of signed changes of variables. -/
noncomputable def symmetricLogCost (u : ℝ) : ℝ := -Real.log (1 - u ^ 2)

/-- The Jacobian term in the symmetric identity, v1 equations (7) and (12). -/
noncomputable def jacobianCost (R a x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (symmetricLogCost (a * cutoffDerivative R x))

/-- The logarithmic difference quotient, extended by zero on the diagonal. -/
noncomputable def cutoffQuotient (R x y : ℝ) : ℝ := (cutoff R x - cutoff R y) / (x - y)

/-- The symmetric interaction term, v1 equations (8) and (13). -/
noncomputable def pairCost (R a : ℝ) (z : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (symmetricLogCost (a * cutoffQuotient R z.1 z.2))

theorem measurable_symmetricLogCost : Measurable symmetricLogCost := by
  unfold symmetricLogCost
  fun_prop

theorem measurable_jacobianCost (R a : ℝ) : Measurable (jacobianCost R a) :=
  (measurable_symmetricLogCost.comp ((measurable_cutoffDerivative R).const_mul a)).ennreal_ofReal

theorem continuous_cutoff (R : ℝ) : Continuous (cutoff R) :=
  lipschitz_unitCutoff.continuous.comp (continuous_id.div_const R)

theorem measurable_cutoffQuotient (R : ℝ) :
    Measurable (fun z : ℝ × ℝ => cutoffQuotient R z.1 z.2) :=
  (((continuous_cutoff R).measurable.comp measurable_fst).sub
    ((continuous_cutoff R).measurable.comp measurable_snd)).div (measurable_fst.sub measurable_snd)

theorem measurable_pairCost (R a : ℝ) : Measurable (pairCost R a) :=
  (measurable_symmetricLogCost.comp ((measurable_cutoffQuotient R).const_mul a)).ennreal_ofReal

theorem abs_cutoffQuotient_le {R : ℝ} (hR : 0 < R) (x y : ℝ) :
    |cutoffQuotient R x y| ≤ 1 / R := by
  by_cases hxy : x = y
  · simp [cutoffQuotient, hxy, hR.le]
  rw [cutoffQuotient, abs_div, div_le_iff₀ (abs_pos.2 (sub_ne_zero.2 hxy))]
  calc
    |cutoff R x - cutoff R y| ≤ |x - y| / R := abs_cutoff_sub_le hR _ _
    _ = 1 / R * |x - y| := by ring

theorem symmetricLogCost_nonneg {u : ℝ} (hu : |u| < 1) : 0 ≤ symmetricLogCost u := by
  have hu' := abs_lt.mp hu
  have hs : 0 < 1 - u ^ 2 := by nlinarith [mul_pos (by linarith : 0 < 1 + u) (by linarith : 0 < 1 - u)]
  exact neg_nonneg.mpr (Real.log_nonpos hs.le (by nlinarith [sq_nonneg u]))

/-- Sum the signs before estimating the logarithms, as in v1 Lemma 2.1. -/
theorem symmetricLogCost_eq_neg_log_add_neg_log {u : ℝ} (hu : |u| < 1) :
    symmetricLogCost u = -Real.log (1 + u) - Real.log (1 - u) := by
  obtain ⟨h₁, h₂⟩ := abs_lt.mp hu
  rw [symmetricLogCost, show 1 - u ^ 2 = (1 + u) * (1 - u) by ring,
    Real.log_mul (by linarith : 1 + u ≠ 0) (by linarith : 1 - u ≠ 0)]
  ring

theorem symmetricLogCost_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    symmetricLogCost u ≤ (4 / 3) * u ^ 2 := by
  have hs : 3 / 4 ≤ 1 - u ^ 2 := by
    have h₁ := abs_le.mp hu
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 / 2 + u) (by linarith : 0 ≤ 1 / 2 - u)]
  have hp : 0 < 1 - u ^ 2 := by linarith
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.2 hp)
  rw [Real.log_inv] at hlog
  calc
    symmetricLogCost u ≤ (1 - u ^ 2)⁻¹ - 1 := hlog
    _ = u ^ 2 / (1 - u ^ 2) := by field_simp; ring
    _ ≤ u ^ 2 / (3 / 4) := div_le_div_of_nonneg_left (sq_nonneg u) (by norm_num) hs
    _ = (4 / 3) * u ^ 2 := by ring

theorem jacobianCost_le {R a : ℝ} (hR : 0 < R) (ha : 2 * |a| ≤ R) (x : ℝ) :
    jacobianCost R a x ≤ ENNReal.ofReal ((4 / 3) * a ^ 2) *
      ENNReal.ofReal ((cutoffDerivative R x) ^ 2) := by
  have h : |a * cutoffDerivative R x| ≤ 1 / 2 := calc
    _ ≤ |a| * (1 / R) := by rw [abs_mul]; gcongr; exact abs_cutoffDerivative_le hR x
    _ ≤ 1 / 2 := by rw [mul_one_div, div_le_iff₀ hR]; linarith
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  simpa [jacobianCost, mul_pow, mul_assoc] using symmetricLogCost_le h

theorem pairCost_le {R a : ℝ} (hR : 0 < R) (ha : 2 * |a| ≤ R) (z : ℝ × ℝ) :
    pairCost R a z ≤ ENNReal.ofReal ((4 / 3) * a ^ 2) *
      ENNReal.ofReal ((cutoff R z.1 - cutoff R z.2) ^ 2 / (z.1 - z.2) ^ 2) := by
  have h : |a * cutoffQuotient R z.1 z.2| ≤ 1 / 2 := calc
    _ ≤ |a| * (1 / R) := by rw [abs_mul]; gcongr; exact abs_cutoffQuotient_le hR _ _
    _ ≤ 1 / 2 := by rw [mul_one_div, div_le_iff₀ hR]; linarith
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  simpa [pairCost, cutoffQuotient, mul_pow, div_pow, mul_assoc] using symmetricLogCost_le h

/-- The exact form of (5) after applying the first and factorial second
Campbell identities to the terms of (12) and (13). -/
def LocalizedSymmetricEntropyIdentity (β : ℝ) (P : PointProcess) : Prop :=
  ∀ (R a : ℝ) (ha : |a| < R),
    klDiv ((P : Measure Configuration).map (localizedShift R a ha)) P +
      klDiv ((P : Measure Configuration).map
        (localizedShift R (-a) ((abs_neg a).trans_lt ha))) P =
      (∫⁻ x, jacobianCost R a x ∂intensityMeasure P) +
        ENNReal.ofReal (β / 2) * ∫⁻ z, pairCost R a z ∂meanSimpleOrderedPairs P

/-- Extend the unit-intensity identity from bounded regions to all Borel sets. -/
theorem intensityMeasure_eq_volume_of_unitIntensity {P : PointProcess} (hP : UnitIntensity P) :
    intensityMeasure P = (volume : Measure ℝ) := by
  ext s hs
  let b : ℕ → Set ℝ := fun n => s ∩ Icc (-(n : ℝ)) n
  have hmono : Monotone b := by
    intro i j hij x hx
    have hij' : (i : ℝ) ≤ j := Nat.cast_le.mpr hij
    exact ⟨hx.1, (neg_le_neg hij').trans hx.2.1, hx.2.2.trans hij'⟩
  have hunion : (⋃ n, b n) = s := by
    ext x
    constructor
    · rintro hx
      obtain ⟨n, hn⟩ := mem_iUnion.1 hx
      exact hn.1
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_ge |x|
      exact mem_iUnion.2 ⟨n, hx, abs_le.mp hn⟩
  have hb (n : ℕ) : intensityMeasure P (b n) = volume (b n) := by
    rw [intensityMeasure_apply _ (hs.inter measurableSet_Icc)]
    exact hP _ (hs.inter measurableSet_Icc) (isCompact_Icc.isBounded.subset inter_subset_right)
  calc
    intensityMeasure P s = ⨆ n, intensityMeasure P (b n) :=
      hunion ▸ hmono.measure_iUnion (μ := intensityMeasure P)
    _ = ⨆ n, volume (b n) := by simp only [hb]
    _ = volume s := (hunion ▸ hmono.measure_iUnion (μ := volume)).symm

theorem lintegral_jacobianCost_le {P : PointProcess} (hP : UnitIntensity P)
    {R a : ℝ} (hR : 0 < R) (ha : 2 * |a| ≤ R) :
    (∫⁻ x, jacobianCost R a x ∂intensityMeasure P) ≤
      ENNReal.ofReal ((4 / 3) * a ^ 2) * ENNReal.ofReal (2 / R) := by
  rw [intensityMeasure_eq_volume_of_unitIntensity hP, ← lintegral_sq_cutoffDerivative hR,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono (jacobianCost_le hR ha)

theorem lintegral_pairCost_le {R a : ℝ} (hR : 0 < R) (ha : 2 * |a| ≤ R)
    {P : PointProcess} {M : ℝ≥0∞}
    (hPair : meanSimpleOrderedPairs P ≤ M • (volume : Measure (ℝ × ℝ))) :
    (∫⁻ z, pairCost R a z ∂meanSimpleOrderedPairs P) ≤
      M * (ENNReal.ofReal ((4 / 3) * a ^ 2) * halfSobolevEnergy unitCutoff) := by
  apply (lintegral_mono' hPair le_rfl).trans
  rw [lintegral_smul_measure]
  apply mul_le_mul_right
  rw [← halfSobolevEnergy_cutoff hR, halfSobolevEnergy, Measure.volume_eq_prod ℝ ℝ]
  have hm : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal
      ((cutoff R z.1 - cutoff R z.2) ^ 2 / (z.1 - z.2) ^ 2)) := by
    have hc := (continuous_cutoff R).measurable
    exact (((hc.comp measurable_fst).sub (hc.comp measurable_snd)).pow_const 2 |>.div
      ((measurable_fst.sub measurable_snd).pow_const 2)).ennreal_ofReal
  rw [← lintegral_prod _ hm.aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono (pairCost_le hR ha)

/-- Proposition 2.3 from the cutoff instance of equation (5).
The coefficient `4/3` bounds `1/(1-δ²)` for `R ≥ max(1,2|a|)`. -/
theorem uniformLocalizedEntropyBound_of_symmetricIdentity {β : ℝ} {P : PointProcess}
    (hP : UnitIntensity P) (hPair : BoundedTwoPointDensity P)
    (hSymmetric : LocalizedSymmetricEntropyIdentity β P) : UniformLocalizedEntropyBound P := by
  obtain ⟨_, ρ, M, hρm, hM, hρb, hρ⟩ := hPair
  have hBound : meanSimpleOrderedPairs P ≤ M • (volume : Measure (ℝ × ℝ)) := by
    rw [hρ, ← withDensity_const]
    exact withDensity_mono hρb
  intro a
  let c := ENNReal.ofReal ((4 / 3) * a ^ 2)
  let C := c * ENNReal.ofReal 2 + ENNReal.ofReal (β / 2) *
    (M * (c * halfSobolevEnergy unitCutoff))
  have hc : c < ⊤ := ENNReal.ofReal_lt_top
  have hC : C < ⊤ := ENNReal.add_lt_top.2
    ⟨ENNReal.mul_lt_top hc ENNReal.ofReal_lt_top, ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top hM (ENNReal.mul_lt_top hc halfSobolevEnergy_unitCutoff_lt_top))⟩
  refine ⟨C, hC, fun R ha hR => ?_⟩
  have h1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hRp : 0 < R := zero_lt_one.trans_le h1
  have h2 : 2 * |a| ≤ R := (le_max_right _ _).trans hR
  have hJ := lintegral_jacobianCost_le hP hRp h2
  have hK := lintegral_pairCost_le hRp h2 hBound
  have hScale : (2 : ℝ) / R ≤ 2 := (div_le_iff₀ hRp).2 (by linarith only [h1])
  rw [hSymmetric R a ha]
  exact add_le_add (hJ.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal hScale) c))
    (mul_le_mul_right hK _)

end SineBetaTailTriviality

end
