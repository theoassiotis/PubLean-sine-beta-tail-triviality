module

public import SineBetaDLR.AveragedFieldMean
public import SineBetaDLR.FiniteEnergyFieldAverages
public import SineBetaDLR.StripFieldLp

@[expose] public section

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology RealInnerProductSpace

namespace SineBetaDLR

noncomputable section

variable (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)]

/-- Expected energy of the good part of any chosen field on a strip covered
by the defining good event. The retained mass is left unnormalized. -/
theorem lintegral_goodSelectedStrip_le (P : PointProcess)
    {g : Configuration → CompatibleLocalFieldCode q} (hg : Measurable g)
    {n m : ℕ} (hnm : n ≤ m) {r : ℝ} (hr : r ≤ selectedCutoffRadius m) :
    (∫⁻ γ, ∫⁻ X in strip r,
      ENNReal.ofReal (‖goodSelectedTruncatedField q g (selectedCutoffGood q n)
        selectedFieldCutoff (γ, X)‖ ^ 2) ∂volume ∂(P : Measure Configuration)) ≤
      ENNReal.ofReal ((2 * selectedCutoffRadius m) * (2 * Real.pi)) *
      ∫⁻ z, ENNReal.ofReal (selectedCutoffBudget q z) ∂selectedFieldLaw q P g := by
  let A := selectedCutoffRadius m
  let B := fun z => ENNReal.ofReal (selectedCutoffBudget q z)
  let C := ENNReal.ofReal ((2 * A) * (2 * Real.pi))
  have hB : Measurable B := (measurable_selectedCutoffBudget q).ennreal_ofReal
  have hC : 0 ≤ (2 * A) * (2 * Real.pi) := by
    have hA : 0 < A := selectedCutoffRadius_pos m
    positivity
  have hs : Measurable (fun γ : Configuration => (γ, g γ)) := measurable_id.prodMk hg
  change _ ≤ C * ∫⁻ z, B z ∂selectedFieldLaw q P g
  have hBs : Measurable (fun γ : Configuration => B (γ, g γ)) := hB.comp hs
  rw [selectedFieldLaw, lintegral_map hB hs, ← lintegral_const_mul _ hBs]
  apply lintegral_mono
  intro γ
  by_cases hγ : selectedFieldPair q g γ ∈ selectedCutoffGood q n
  · have hraw := hγ.2.2 m hnm
    simp only [goodSelectedTruncatedField, ite_eq_left hγ]
    change selectedStripNorm q r (γ, g γ) ≤ C * B (γ, g γ)
    calc
      _ ≤ selectedStripNorm q A (γ, g γ) := lintegral_mono_set (strip_mono hr)
      _ ≤ ENNReal.ofReal ((2 * A) * (2 * Real.pi) * selectedCutoffBudget q (γ, g γ)) := hraw
      _ = _ := by dsimp [C, B]; rw [ENNReal.ofReal_mul hC]
  · simp [goodSelectedTruncatedField, hγ]

/-- The normalized time-and-strip square energy is uniformly bounded when
the averaging radius is increased by a fixed amount. -/
theorem lintegral_averagedFieldIntegrand_good_le (P : PointProcess) (hS : IsStationary P)
    {g : Configuration → CompatibleLocalFieldCode q} (hg : Measurable g)
    (n k : ℕ) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hk : r+s ≤ (k : ℝ) + 1) :
    let R := (n : ℝ) + 1 + s
    (∫⁻ γ, ∫⁻ X in strip r, ∫⁻ t,
      ENNReal.ofReal (‖averagedFieldIntegrand q g (selectedCutoffGood q n) selectedFieldCutoff
        ((γ, X), t)‖ ^ 2) ∂StationaryFieldAverages.HorizontalAction.timeLaw R
        ∂volume ∂(P : Measure Configuration)) ≤
      ENNReal.ofReal (4 * Real.pi * r * ((k : ℝ) + 2)) *
      ∫⁻ z, ENNReal.ofReal (selectedCutoffBudget q z) ∂selectedFieldLaw q P g := by
  let R := (n : ℝ) + 1 + s
  let L := selectedCutoffRadius (n+k)
  have hR : 0 < R := by dsimp [R]; positivity
  have hl : R+r ≤ L := by
    dsimp [R, L, selectedCutoffRadius]
    push_cast
    linarith
  have hL : L ≤ ((k : ℝ) + 2) * R := by
    dsimp [R, L, selectedCutoffRadius]
    push_cast
    nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) by positivity) (show 0 ≤ (k : ℝ) by positivity),
      mul_nonneg hs (show 0 ≤ (k : ℝ) by positivity)]
  have hPosL : 0 < L := selectedCutoffRadius_pos _
  have hIR := lintegral_averagedFieldIntegrand_strip_le q P hS hg
    (measurableSet_selectedCutoffGood q n) selectedFieldCutoff r hR
  refine hIR.trans ?_
  have hG := lintegral_goodSelectedStrip_le q P hg (Nat.le_add_right n k) hl
  have hM : (ENNReal.ofReal (2 * R))⁻¹ * ENNReal.ofReal (2*r) *
        ENNReal.ofReal ((2 * L) * (2 * Real.pi)) ≤
      ENNReal.ofReal (4 * Real.pi * r * ((k : ℝ) + 2)) := by
    have hHR : 0 < 2 * R := by positivity
    have hm : ENNReal.ofReal (2*r) * ENNReal.ofReal ((2 * L) * (2 * Real.pi)) ≤
        ENNReal.ofReal (2*R) * ENNReal.ofReal (4 * Real.pi * r * ((k : ℝ) + 2)) := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*r), ← ENNReal.ofReal_mul hHR.le]
      apply ENNReal.ofReal_le_ofReal
      nlinarith [mul_le_mul_of_nonneg_left hL (mul_nonneg Real.pi_pos.le hr)]
    calc
      _ ≤ (ENNReal.ofReal (2 * R))⁻¹ * (ENNReal.ofReal (2*R) *
          ENNReal.ofReal (4 * Real.pi * r * ((k : ℝ) + 2))) := by
        rw [mul_assoc]
        exact mul_le_mul_right hm _
      _ = _ := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr hHR)
          ENNReal.ofReal_ne_top, one_mul]
  refine (mul_le_mul_right hG _).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_left hM _

end

section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem memLp_two_of_sq_lintegral {F : Ω → Plane} (hF : Measurable F)
    (h : (∫⁻ z, ENNReal.ofReal (‖F z‖ ^ 2) ∂μ) < ⊤) :
    MemLp F 2 μ := by
  apply (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mpr
  refine ⟨(hF.norm.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have hn (z : Ω) : ‖‖F z‖ ^ 2‖ = ‖F z‖ ^ 2 := Real.norm_of_nonneg (sq_nonneg _)
  simpa only [hn] using h

theorem ofReal_norm_sq_lp_eq_lintegral (f : Lp Plane 2 μ) :
    ENNReal.ofReal (‖f‖ ^ 2) = ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2) ∂μ := by
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have he : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  rw [he, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]

theorem ofReal_norm_sq_toLp_eq_lintegral {F : Ω → Plane} (hF : MemLp F 2 μ) :
    ENNReal.ofReal (‖hF.toLp F‖ ^ 2) =
      ∫⁻ z, ENNReal.ofReal (‖F z‖ ^ 2) ∂μ := by
  rw [ofReal_norm_sq_lp_eq_lintegral]
  apply lintegral_congr_ae
  filter_upwards [hF.coeFn_toLp] with z hz
  exact congrArg (fun v : Plane => ENNReal.ofReal (‖v‖ ^ 2)) hz

end

end SineBetaDLR

end
