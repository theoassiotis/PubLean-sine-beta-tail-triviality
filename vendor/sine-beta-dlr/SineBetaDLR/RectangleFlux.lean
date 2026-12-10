module

public import SineBetaDLR.StationaryCountMoments
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section

open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal Topology

namespace SineBetaDLR
namespace RectangleFlux
noncomputable section

/-- Horizontal cutoff with inner interval `[-L,L]` and edge width one. -/
def horizontalCutoff (L x : ℝ) : ℝ :=
  Real.smoothTransition (x+L+1) * Real.smoothTransition (L+1-x)

/-- Vertical cutoff with inner height `T` and outer height `2 T`. -/
def verticalCutoff (T y : ℝ) : ℝ := horizontalCutoff 1 (y/T)

def rectangleTest (L T : ℝ) (X : Plane) : ℝ :=
  horizontalCutoff L (X 0) * verticalCutoff T (X 1)

theorem horizontalCutoff_contDiff (L : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (horizontalCutoff L) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).add contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.add contDiff_const).sub contDiff_id))

theorem verticalCutoff_contDiff (T : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (verticalCutoff T) :=
  (horizontalCutoff_contDiff 1).comp (contDiff_id.div_const T)

theorem rectangleTest_contDiff (L T : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (rectangleTest L T) := by
  have h0 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun X : Plane => X 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun X : Plane => X 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff
  exact ((horizontalCutoff_contDiff L).comp h0).mul ((verticalCutoff_contDiff T).comp h1)

theorem horizontalCutoff_bounds (L x : ℝ) :
    0 ≤ horizontalCutoff L x ∧ horizontalCutoff L x ≤ 1 := by
  constructor
  · exact mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  · exact (mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _)).trans (by simpa using Real.smoothTransition.le_one (L+1-x))

theorem horizontalCutoff_one {L x : ℝ} (hx : |x| ≤ L) : horizontalCutoff L x = 1 := by
  have hh := abs_le.mp hx
  rw [horizontalCutoff, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), mul_one]

theorem horizontalCutoff_zero {L x : ℝ} (hx : L+1 ≤ |x|) : horizontalCutoff L x = 0 := by
  rcases le_or_gt 0 x with hs | hs
  · rw [abs_of_nonneg hs] at hx
    rw [horizontalCutoff, Real.smoothTransition.zero_of_nonpos (by linarith : L+1-x ≤ 0), mul_zero]
  · rw [abs_of_neg hs] at hx
    rw [horizontalCutoff, Real.smoothTransition.zero_of_nonpos (by linarith : x+L+1 ≤ 0), zero_mul]

theorem verticalCutoff_one {T y : ℝ} (hT : 0 < T) (hy : |y| ≤ T) : verticalCutoff T y = 1 := by
  apply horizontalCutoff_one
  rw [abs_div, abs_of_pos hT]
  exact (div_le_one hT).mpr hy

theorem verticalCutoff_zero {T y : ℝ} (hT : 0 < T) (hy : 2*T ≤ |y|) : verticalCutoff T y = 0 := by
  apply horizontalCutoff_zero
  rw [abs_div, abs_of_pos hT]
  norm_num only at *
  exact (le_div_iff₀ hT).mpr (by linarith)

theorem rectangleTest_bounds (L T : ℝ) (X : Plane) :
    0 ≤ rectangleTest L T X ∧ rectangleTest L T X ≤ 1 := by
  obtain ⟨ha,hb⟩ := horizontalCutoff_bounds L (X 0)
  obtain ⟨hc,hd⟩ := horizontalCutoff_bounds 1 (X 1/T)
  exact ⟨mul_nonneg ha hc, (mul_le_mul_of_nonneg_right hb hc).trans (by simpa using hd)⟩

theorem rectangleTest_one {L T : ℝ} (hT : 0 < T) {X : Plane}
    (hx : |X 0| ≤ L) (hy : |X 1| ≤ T) : rectangleTest L T X = 1 := by
  rw [rectangleTest, horizontalCutoff_one hx, verticalCutoff_one hT hy, mul_one]

theorem rectangleTest_compact {L T : ℝ} (_hL : 0 ≤ L) (hT : 0 < T) :
    HasCompactSupport (rectangleTest L T) := by
  let e : Plane ≃L[ℝ] ℝ × ℝ := (EuclideanSpace.equiv (Fin 2) ℝ).trans
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
  let K : Set (ℝ × ℝ) := Icc (-(L+1)) (L+1) ×ˢ Icc (-(2*T)) (2*T)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  apply HasCompactSupport.intro (hK.image e.symm.continuous)
  intro X hX
  by_cases hx : L+1 ≤ |X 0|
  · rw [rectangleTest, horizontalCutoff_zero hx, zero_mul]
  by_cases hy : 2*T ≤ |X 1|
  · rw [rectangleTest, verticalCutoff_zero hT hy, mul_zero]
  exfalso
  apply hX
  refine ⟨e X, ?_, e.symm_apply_apply X⟩
  change X 0 ∈ Icc (-(L+1)) (L+1) ∧ X 1 ∈ Icc (-(2*T)) (2*T)
  exact ⟨abs_le.mp (not_le.mp hx).le, abs_le.mp (not_le.mp hy).le⟩

/-- Circle-smearing preserves the cutoff bounds. -/
theorem smeared_rectangle_bounds (L T ε x : ℝ) :
    0 ≤ smearedChargeTest ε (rectangleTest L T) x ∧
      smearedChargeTest ε (rectangleTest L T) x ≤ 1 := by
  rw [smearedChargeTest_eq_integral ε (rectangleTest_contDiff L T).continuous.measurable]
  constructor
  · exact integral_nonneg fun X => (rectangleTest_bounds L T _).1
  · exact (integral_mono_of_nonneg (ae_of_all _ fun X => (rectangleTest_bounds L T _).1)
      (integrable_const (μ := truncationCircleMeasure ε) (1 : ℝ))
      (ae_of_all _ fun X => (rectangleTest_bounds L T _).2)).trans_eq (by simp)

/-- If the complete cutoff circle lies in the inner rectangle, its mass is one. -/
theorem smeared_rectangle_one {L T ε x : ℝ} (hε : 0 < ε) (hT : ε ≤ T)
    (hx : |x| ≤ L-ε) : smearedChargeTest ε (rectangleTest L T) x = 1 := by
  have hTp : 0 < T := hε.trans_le hT
  rw [smearedChargeTest_eq_integral ε (rectangleTest_contDiff L T).continuous.measurable]
  apply integral_eq_const
  filter_upwards [ae_truncationCircleMeasure_norm ε] with X hX
  apply rectangleTest_one hTp
  · have hh : |X 0| ≤ ε := by
      simpa only [Real.norm_eq_abs, hX, abs_of_pos hε] using PiLp.norm_apply_le X 0
    change |X 0+x| ≤ L
    exact (abs_add_le _ _).trans (by linarith)
  · have hh : |X 1| ≤ ε := by
      simpa only [Real.norm_eq_abs, hX, abs_of_pos hε] using PiLp.norm_apply_le X 1
    simpa [onAxis] using hh.trans hT

/-- Outside the expanded horizontal interval the smeared mass is zero. -/
theorem smeared_rectangle_zero {L T ε x : ℝ} (hε : 0 < ε)
    (hx : L+1+ε ≤ |x|) : smearedChargeTest ε (rectangleTest L T) x = 0 := by
  rw [smearedChargeTest_eq_integral ε (rectangleTest_contDiff L T).continuous.measurable]
  apply integral_eq_const
  filter_upwards [ae_truncationCircleMeasure_norm ε] with X hX
  rw [rectangleTest, horizontalCutoff_zero, zero_mul]
  have hh : |X 0| ≤ ε := by
    simpa only [Real.norm_eq_abs, hX, abs_of_pos hε] using PiLp.norm_apply_le X 0
  change L+1 ≤ |X 0+x|
  have ht := abs_add_le (X 0+x) (-(X 0))
  have he : X 0 + x + -(X 0) = x := by ring
  rw [he, abs_neg] at ht
  linarith

/-- Fixed-width boundary windows, translated to the two endpoints. -/
def leftBoundary (L ε : ℝ) : Set ℝ := Icc (-L-1-ε) (-L+ε)
def rightBoundary (L ε : ℝ) : Set ℝ := Icc (L-ε) (L+1+ε)

/-- Outside the two endpoint windows the smeared test is the exact interval indicator. -/
theorem smeared_rectangle_eq_indicator_off_boundary {L T ε x : ℝ}
    (hL : 0 ≤ L) (hε : 0 < ε) (hT : ε ≤ T)
    (hleft : x ∉ leftBoundary L ε) (hright : x ∉ rightBoundary L ε) :
    smearedChargeTest ε (rectangleTest L T) x = (Icc (-L) L).indicator (fun _ => (1 : ℝ)) x := by
  simp only [leftBoundary, mem_Icc, not_and_or, not_le] at hleft
  simp only [rightBoundary, mem_Icc, not_and_or, not_le] at hright
  by_cases hx : x ∈ Icc (-L) L
  · rw [indicator_of_mem hx]
    apply smeared_rectangle_one hε hT
    apply abs_le.mpr
    rcases hleft with hl | hl <;> rcases hright with hr | hr <;>
      constructor <;> linarith [hx.1, hx.2]
  · rw [indicator_of_notMem hx]
    apply smeared_rectangle_zero hε
    have hh : x < -L ∨ L < x := by
      simpa only [mem_Icc, not_and_or, not_le] using hx
    rcases hh with hh | hh
    · rw [abs_of_neg (by linarith)]
      rcases hleft with hl | hl <;> linarith
    · rw [abs_of_nonneg (by linarith)]
      rcases hright with hr | hr <;> linarith

/-- Pointwise boundary control, valid also when the two windows overlap. -/
theorem smeared_rectangle_indicator_error {L T ε : ℝ}
    (hL : 0 ≤ L) (hε : 0 < ε) (hT : ε ≤ T) (x : ℝ) :
    |smearedChargeTest ε (rectangleTest L T) x - (Icc (-L) L).indicator (fun _ => (1 : ℝ)) x| ≤
      (leftBoundary L ε).indicator (fun _ => (1 : ℝ)) x +
        (rightBoundary L ε).indicator (fun _ => (1 : ℝ)) x := by
  have hb := smeared_rectangle_bounds L T ε x
  have herror : |smearedChargeTest ε (rectangleTest L T) x - (Icc (-L) L).indicator (fun _ => (1 : ℝ)) x| ≤ 1 := by
    by_cases hx : x ∈ Icc (-L) L
    · rw [indicator_of_mem hx]
      apply abs_le.mpr
      constructor <;> linarith
    · rw [indicator_of_notMem hx, sub_zero, abs_of_nonneg hb.1]
      exact hb.2
  by_cases hl : x ∈ leftBoundary L ε
  · apply herror.trans
    rw [indicator_of_mem hl]
    have hn : 0 ≤ (rightBoundary L ε).indicator (fun _ => (1 : ℝ)) x := by
      by_cases hr : x ∈ rightBoundary L ε <;> simp [hr]
    linarith
  by_cases hr : x ∈ rightBoundary L ε
  · apply herror.trans
    rw [indicator_of_mem hr, indicator_of_notMem hl]
    norm_num
  rw [smeared_rectangle_eq_indicator_off_boundary hL hε hT hl hr,
    sub_self, abs_zero, indicator_of_notMem hl, indicator_of_notMem hr, add_zero]

private theorem integral_count_indicator (γ : Configuration) {I : Set ℝ}
    (hI : MeasurableSet I) (hb : Bornology.IsBounded I) :
    (∫ x, I.indicator (fun _ => (1 : ℝ)) x ∂γ.measure) = (γ.count I : ℝ) := by
  rw [integral_indicator hI, setIntegral_const, measureReal_def, γ.measure_eq_count hI hb]
  simp

private theorem integrable_count_indicator (γ : Configuration) {I : Set ℝ}
    (hI : MeasurableSet I) (hb : Bornology.IsBounded I) :
    Integrable (I.indicator (fun _ => (1 : ℝ))) γ.measure := by
  rw [integrable_indicator_iff hI]
  exact integrableOn_const (γ.measure_ne_top_of_bounded hI hb)

/-- The exact interval count differs from the smooth smeared mass only by
counts in the two endpoint windows, whose width is `1+2 ε` independent of `L,T`. -/
theorem count_sub_smeared_rectangle_le_boundary (γ : Configuration) {L T ε : ℝ}
    (hL : 0 ≤ L) (hε : 0 < ε) (hT : ε ≤ T) :
    |(∫ x, smearedChargeTest ε (rectangleTest L T) x ∂γ.measure) -
      (γ.count (Icc (-L) L) : ℝ)| ≤
      (γ.count (leftBoundary L ε) : ℝ) + (γ.count (rightBoundary L ε) : ℝ) := by
  have hTp := hε.trans_le hT
  have hi := integrable_smearedChargeTest γ hε (rectangleTest_compact hL hTp)
  have hI := integrable_count_indicator γ (I := Icc (-L) L) measurableSet_Icc (Metric.isBounded_Icc _ _)
  have hleft := integrable_count_indicator γ (I := leftBoundary L ε) measurableSet_Icc (Metric.isBounded_Icc _ _)
  have hright := integrable_count_indicator γ (I := rightBoundary L ε) measurableSet_Icc (Metric.isBounded_Icc _ _)
  rw [← integral_count_indicator γ measurableSet_Icc (Metric.isBounded_Icc _ _), ← integral_sub hi hI]
  have hbound := norm_integral_le_of_norm_le
    (f := fun x => smearedChargeTest ε (rectangleTest L T) x - (Icc (-L) L).indicator (fun _ => (1 : ℝ)) x)
    (g := fun x => (leftBoundary L ε).indicator (fun _ => (1 : ℝ)) x +
      (rightBoundary L ε).indicator (fun _ => (1 : ℝ)) x) (hleft.add hright)
    (ae_of_all γ.measure fun x => by
      simpa only [Real.norm_eq_abs] using smeared_rectangle_indicator_error hL hε hT x)
  rw [integral_add hleft hright,
    integral_count_indicator γ (I := leftBoundary L ε) measurableSet_Icc (Metric.isBounded_Icc _ _),
    integral_count_indicator γ (I := rightBoundary L ε) measurableSet_Icc (Metric.isBounded_Icc _ _)] at hbound
  simpa only [Real.norm_eq_abs] using hbound

/-- The horizontal and vertical pieces of the exact smooth-rectangle flux. -/
def horizontalIntegrand (L T : ℝ) (F : Plane → Plane) (X : Plane) : ℝ :=
  deriv (horizontalCutoff L) (X 0) * verticalCutoff T (X 1) * (F X 0)

def verticalIntegrand (L T : ℝ) (F : Plane → Plane) (X : Plane) : ℝ :=
  horizontalCutoff L (X 0) * deriv (verticalCutoff T) (X 1) * (F X 1)

theorem fderiv_rectangleTest_apply (L T : ℝ) (X V : Plane) :
    fderiv ℝ (rectangleTest L T) X V =
      deriv (horizontalCutoff L) (X 0) * verticalCutoff T (X 1) * V 0 +
        horizontalCutoff L (X 0) * deriv (verticalCutoff T) (X 1) * V 1 := by
  have hc := (horizontalCutoff_contDiff L).differentiable (by simp)
  have hv := (verticalCutoff_contDiff T).differentiable (by simp)
  have h0 := (hc (X 0)).hasDerivAt.comp_hasFDerivAt X
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt
  have h1 := (hv (X 1)).hasDerivAt.comp_hasFDerivAt X
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt
  have h := (h0.mul h1).fderiv
  change fderiv ℝ (rectangleTest L T) X = _ at h
  rw [h]
  simp only [add_apply, smul_apply, smul_eq_mul, Function.comp_apply]
  change horizontalCutoff L (X 0) * (deriv (verticalCutoff T) (X 1) * V 1) +
    verticalCutoff T (X 1) * (deriv (horizontalCutoff L) (X 0) * V 0) = _
  ring

private def basis (i : Fin 2) : Plane := WithLp.toLp 2 (Pi.single i 1)

private theorem integrable_partial_pairing {φ : Plane → ℝ} {F : Plane → Plane}
    (hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hc : HasCompactSupport φ)
    (hF : LocallyIntegrable F volume) (i : Fin 2) :
    Integrable (fun X => (fderiv ℝ φ X (basis i)) * F X i) := by
  let K := tsupport φ
  have hK : IsCompact K := hc
  have hFi := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i).integrable_comp
    (hF.integrableOn_isCompact hK)
  have hcoef : Continuous (fun X => fderiv ℝ φ X (basis i)) :=
    (hd.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨C,hC⟩ := hK.bddAbove_image hcoef.norm.continuousOn
  have hi : IntegrableOn (fun X => (fderiv ℝ φ X (basis i)) * F X i) K :=
    hFi.bdd_mul hcoef.aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem hK.measurableSet] with X hX
      exact hC (mem_image_of_mem _ hX))
  apply (integrableOn_iff_integrable_of_support_subset (s := K) ?_).mp hi
  intro X hX
  by_contra hn
  apply hX
  change (fderiv ℝ φ X (basis i)) * F X i = 0
  rw [fderiv_of_notMem_tsupport ℝ hn]
  simp

/-- Both flux terms are actual integrable volume functions for every locally
integrable field. -/
theorem integrable_rectangle_flux {L T : ℝ} (hL : 0 ≤ L) (hT : 0 < T)
    {F : Plane → Plane} (hF : LocallyIntegrable F volume) :
    Integrable (horizontalIntegrand L T F) ∧ Integrable (verticalIntegrand L T F) := by
  have h0 := integrable_partial_pairing (rectangleTest_contDiff L T) (rectangleTest_compact hL hT) hF 0
  have h1 := integrable_partial_pairing (rectangleTest_contDiff L T) (rectangleTest_compact hL hT) hF 1
  constructor
  · convert h0 using 1
    funext X
    simp [fderiv_rectangleTest_apply, basis, horizontalIntegrand]
  · convert h1 using 1
    funext X
    simp [fderiv_rectangleTest_apply, basis, verticalIntegrand]

                                                                       
                            
theorem rectangle_flux_identity {L T ε : ℝ} (hL : 0 ≤ L) (hT : 0 < T)
    {γ : Configuration} {F : Plane → Plane}
    (hD : SmearedDivergenceCompatible ε γ F) (hF : LocallyIntegrable F volume) :
    (∫ X, horizontalIntegrand L T F X) + (∫ X, verticalIntegrand L T F X) =
      2*Real.pi*((∫ x, smearedChargeTest ε (rectangleTest L T) x ∂γ.measure) -
        ∫ x : ℝ, rectangleTest L T (onAxis x)) := by
  have hi := integrable_rectangle_flux hL hT hF
  rw [← integral_add hi.1 hi.2]
  have hp := hD (rectangleTest L T) (rectangleTest_contDiff L T) (rectangleTest_compact hL hT)
  rw [show (fun X => horizontalIntegrand L T F X + verticalIntegrand L T F X) =
      (fun X => fderiv ℝ (rectangleTest L T) X (F X)) by
    funext X
    exact (fderiv_rectangleTest_apply L T X (F X)).symm]
  exact hp

private theorem transition_deriv_zero {x : ℝ} (hx : x < 0 ∨ 1 < x) :
    deriv Real.smoothTransition x = 0 := by
  rcases hx with hx | hx
  · apply HasDerivAt.deriv
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact Real.smoothTransition.zero_of_nonpos hy.le
  · apply HasDerivAt.deriv
    apply (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact Real.smoothTransition.one_of_one_le hy.le

/-- A fixed finite bound for the derivative of Mathlib's transition. -/
theorem exists_transition_derivative_bound :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ x, ‖deriv Real.smoothTransition x‖ ≤ M := by
  have hd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
  have hc := hd.continuous_deriv (by simp)
  obtain ⟨B,hB⟩ := isBounded_iff_forall_norm_le.mp (isCompact_Icc.image hc).isBounded
  refine ⟨max 1 B, le_max_left _ _, ?_⟩
  intro x
  by_cases hx0 : x < 0
  · rw [transition_deriv_zero (Or.inl hx0), norm_zero]
    exact (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  by_cases hx1 : 1 < x
  · rw [transition_deriv_zero (Or.inr hx1), norm_zero]
    exact (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  exact (hB _ ⟨x, ⟨not_lt.mp hx0, not_lt.mp hx1⟩, rfl⟩).trans (le_max_right _ _)

theorem deriv_horizontalCutoff (L x : ℝ) :
    deriv (horizontalCutoff L) x =
      deriv Real.smoothTransition (x+L+1) * Real.smoothTransition (L+1-x) -
        Real.smoothTransition (x+L+1) * deriv Real.smoothTransition (L+1-x) := by
  have hd := (Real.smoothTransition.contDiff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) _).differentiable (by simp)
  have h0 : HasDerivAt (fun y => Real.smoothTransition (y+L+1))
      (deriv Real.smoothTransition (x+L+1)) x := by
    simpa [Function.comp_def] using
      (hd (x+L+1)).hasDerivAt.comp x (((hasDerivAt_id x).add_const L).add_const 1)
  have h1 : HasDerivAt (fun y => Real.smoothTransition (L+1-y))
      (-deriv Real.smoothTransition (L+1-x)) x := by
    simpa [Function.comp_def] using
      (hd (L+1-x)).hasDerivAt.comp x ((hasDerivAt_id x).const_sub (L+1))
  have h := (h0.mul h1).deriv
  change deriv (horizontalCutoff L) x = _ at h
  rw [h]
  ring

theorem deriv_verticalCutoff (T y : ℝ) :
    deriv (verticalCutoff T) y = deriv (horizontalCutoff 1) (y/T) / T := by
  have hd := (horizontalCutoff_contDiff 1).differentiable (by simp)
  have h := ((hd (y/T)).hasDerivAt.comp y ((hasDerivAt_id y).div_const T)).deriv
  change deriv (fun x => horizontalCutoff 1 (x/T)) y = _
  simpa [Function.comp_def, div_eq_mul_inv] using h

/-- Uniform derivative bounds: horizontal size `2 M`, vertical size `2 M / T`. -/
theorem cutoff_derivative_bounds {M : ℝ} (hM : ∀ x, ‖deriv Real.smoothTransition x‖ ≤ M)
    (L : ℝ) {T : ℝ} (hT : 0 < T) :
    (∀ x, ‖deriv (horizontalCutoff L) x‖ ≤ 2*M) ∧
      (∀ y, ‖deriv (verticalCutoff T) y‖ ≤ 2*M/T) := by
  have hs (z : ℝ) : ‖Real.smoothTransition z‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg z)]
    exact Real.smoothTransition.le_one z
  have hMn : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hh (K x : ℝ) : ‖deriv (horizontalCutoff K) x‖ ≤ 2*M := by
    rw [deriv_horizontalCutoff]
    calc
      _ ≤ ‖deriv Real.smoothTransition (x+K+1) * Real.smoothTransition (K+1-x)‖ +
          ‖Real.smoothTransition (x+K+1) * deriv Real.smoothTransition (K+1-x)‖ := norm_sub_le _ _
      _ ≤ M*1 + 1*M := by
        simp only [norm_mul]
        exact add_le_add (mul_le_mul (hM _) (hs _) (norm_nonneg _) hMn)
          (mul_le_mul (hs _) (hM _) (norm_nonneg _) (by norm_num))
      _ = _ := by ring
  refine ⟨hh L, ?_⟩
  intro y
  rw [deriv_verticalCutoff, norm_div, Real.norm_of_nonneg hT.le]
  exact div_le_div_of_nonneg_right (hh 1 (y/T)) hT.le

/-- The horizontal derivative vanishes off the two unit-width boundary columns. -/
theorem deriv_horizontalCutoff_zero {L x : ℝ} (hx : |x| < L ∨ L+1 < |x|) :
    deriv (horizontalCutoff L) x = 0 := by
  rcases hx with hx | hx
  · apply HasDerivAt.deriv
    apply (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq
    filter_upwards [(continuous_abs.tendsto x).eventually (Iio_mem_nhds hx)] with y hy
    exact horizontalCutoff_one hy.le
  · apply HasDerivAt.deriv
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [(continuous_abs.tendsto x).eventually (Ioi_mem_nhds hx)] with y hy
    exact horizontalCutoff_zero hy.le

/-- The vertical derivative is confined to the two vertical tails. -/
theorem deriv_verticalCutoff_zero {T y : ℝ} (hT : 0 < T)
    (hy : |y| < T ∨ 2*T < |y|) : deriv (verticalCutoff T) y = 0 := by
  rw [deriv_verticalCutoff]
  suffices deriv (horizontalCutoff 1) (y/T) = 0 by rw [this, zero_div]
  apply deriv_horizontalCutoff_zero
  rw [abs_div, abs_of_pos hT]
  rcases hy with hy | hy
  · exact Or.inl ((div_lt_one hT).mpr hy)
  · apply Or.inr
    norm_num only
    exact (lt_div_iff₀ hT).mpr (by linarith)

theorem horizontalIntegrand_zero {L T : ℝ} (hT : 0 < T) (F : Plane → Plane) (X : Plane)
    (hX : (|X 0| < L ∨ L+1 < |X 0|) ∨ 2*T ≤ |X 1|) :
    horizontalIntegrand L T F X = 0 := by
  rcases hX with hx | hy
  · simp [horizontalIntegrand, deriv_horizontalCutoff_zero hx]
  · simp [horizontalIntegrand, verticalCutoff_zero hT hy]

theorem verticalIntegrand_zero {L T : ℝ} (hT : 0 < T) (F : Plane → Plane) (X : Plane)
    (hX : (|X 1| < T ∨ 2*T < |X 1|) ∨ L+1 ≤ |X 0|) :
    verticalIntegrand L T F X = 0 := by
  rcases hX with hy | hx
  · simp [verticalIntegrand, deriv_verticalCutoff_zero hT hy]
  · simp [verticalIntegrand, horizontalCutoff_zero hx]

/-- The two unit-width horizontal boundary columns, truncated vertically. -/
def horizontalRegion (L T : ℝ) : Set Plane :=
  {X | L ≤ |X 0| ∧ |X 0| ≤ L+1 ∧ |X 1| ≤ 2*T}

/-- The two vertical tails between heights `T` and `2 T`. -/
def verticalRegion (L T : ℝ) : Set Plane :=
  {X | |X 0| ≤ L+1 ∧ T ≤ |X 1| ∧ |X 1| ≤ 2*T}

theorem support_horizontalIntegrand_subset {L T : ℝ} (hT : 0 < T) (F : Plane → Plane) :
    support (horizontalIntegrand L T F) ⊆ horizontalRegion L T := by
  intro X hX
  by_contra hn
  have hh : |X 0| < L ∨ L+1 < |X 0| ∨ 2*T < |X 1| := by
    simpa only [horizontalRegion, mem_ofPred_eq, not_and_or, not_le] using hn
  apply hX
  rcases hh with hx | hx | hy
  · exact horizontalIntegrand_zero hT F X (Or.inl (Or.inl hx))
  · exact horizontalIntegrand_zero hT F X (Or.inl (Or.inr hx))
  · exact horizontalIntegrand_zero hT F X (Or.inr hy.le)

theorem support_verticalIntegrand_subset {L T : ℝ} (hT : 0 < T) (F : Plane → Plane) :
    support (verticalIntegrand L T F) ⊆ verticalRegion L T := by
  intro X hX
  by_contra hn
  have hh : L+1 < |X 0| ∨ |X 1| < T ∨ 2*T < |X 1| := by
    simpa only [verticalRegion, mem_ofPred_eq, not_and_or, not_le] using hn
  apply hX
  rcases hh with hx | hy | hy
  · exact verticalIntegrand_zero hT F X (Or.inr hx.le)
  · exact verticalIntegrand_zero hT F X (Or.inl (Or.inl hy))
  · exact verticalIntegrand_zero hT F X (Or.inl (Or.inr hy))

/-- Explicit field-norm bounds for the two actual flux integrands. -/
theorem flux_integrand_norm_bounds {M : ℝ} (hM : ∀ x, ‖deriv Real.smoothTransition x‖ ≤ M)
    (L : ℝ) {T : ℝ} (hT : 0 < T) (F : Plane → Plane) (X : Plane) :
    ‖horizontalIntegrand L T F X‖ ≤ (2*M)*‖F X‖ ∧
      ‖verticalIntegrand L T F X‖ ≤ (2*M/T)*‖F X‖ := by
  have hMn : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hd := cutoff_derivative_bounds hM L hT
  have hh : ‖horizontalCutoff L (X 0)‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (horizontalCutoff_bounds L (X 0)).1]
    exact (horizontalCutoff_bounds L (X 0)).2
  have hv : ‖verticalCutoff T (X 1)‖ ≤ 1 := by
    change ‖horizontalCutoff 1 (X 1/T)‖ ≤ 1
    rw [Real.norm_of_nonneg (horizontalCutoff_bounds 1 (X 1/T)).1]
    exact (horizontalCutoff_bounds 1 (X 1/T)).2
  have hc (i : Fin 2) : ‖F X i‖ ≤ ‖F X‖ := PiLp.norm_apply_le (F X) i
  constructor
  · simp only [horizontalIntegrand, norm_mul]
    calc
      _ ≤ (2*M)*1*‖F X‖ := mul_le_mul
        (mul_le_mul (hd.1 _) hv (norm_nonneg _) (by positivity)) (hc 0)
        (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · simp only [verticalIntegrand, norm_mul]
    calc
      _ ≤ 1*(2*M/T)*‖F X‖ := mul_le_mul
        (mul_le_mul hh (hd.2 _) (norm_nonneg _) (by norm_num)) (hc 1)
        (norm_nonneg _) (by positivity)
      _ = _ := by ring

/-- Squared bounds in precisely the form required by volume Cauchy–Schwarz. -/
theorem flux_integrand_sq_bounds {M : ℝ} (hM : ∀ x, ‖deriv Real.smoothTransition x‖ ≤ M)
    (L : ℝ) {T : ℝ} (hT : 0 < T) (F : Plane → Plane) (X : Plane) :
    (horizontalIntegrand L T F X)^2 ≤ (2*M)^2*‖F X‖^2 ∧
      (verticalIntegrand L T F X)^2 ≤ (2*M/T)^2*‖F X‖^2 := by
  have h := flux_integrand_norm_bounds hM L hT F X
  constructor
  · simpa only [Real.norm_eq_abs, sq_abs, mul_pow] using
      pow_le_pow_left₀ (norm_nonneg _) h.1 2
  · simpa only [Real.norm_eq_abs, sq_abs, mul_pow] using
      pow_le_pow_left₀ (norm_nonneg _) h.2 2

/-- Axis background charge lies between the interval length and its expansion
by two unit edges. This error is uniform in the vertical scale. -/
theorem rectangle_background_bounds {L T : ℝ} (hL : 0 ≤ L) (hT : 0 < T) :
    2*L ≤ (∫ x : ℝ, rectangleTest L T (onAxis x)) ∧
      (∫ x : ℝ, rectangleTest L T (onAxis x)) ≤ 2*L+2 := by
  have hi := integrable_backgroundTest (rectangleTest_contDiff L T).continuous (rectangleTest_compact hL hT)
  have haxis (x : ℝ) : rectangleTest L T (onAxis x) = horizontalCutoff L x := by
    change horizontalCutoff L x * verticalCutoff T 0 = _
    rw [verticalCutoff_one hT (by simpa using hT.le), mul_one]
  constructor
  · calc
      2*L = ∫ x in Icc (-L) L, (1 : ℝ) := by simp [hL]; ring
      _ = ∫ x in Icc (-L) L, rectangleTest L T (onAxis x) := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro x hx
        change 1 = rectangleTest L T (onAxis x)
        rw [haxis, horizontalCutoff_one (abs_le.mpr hx)]
      _ ≤ _ := setIntegral_le_integral hi (ae_of_all _ fun x => (rectangleTest_bounds L T _).1)
  · calc
      _ = ∫ x in Icc (-(L+1)) (L+1), rectangleTest L T (onAxis x) := by
        apply (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
        intro x hx
        rw [haxis]
        apply horizontalCutoff_zero
        exact le_of_lt (lt_of_not_ge (fun h => hx (abs_le.mp h)))
      _ ≤ ∫ x in Icc (-(L+1)) (L+1), (1 : ℝ) :=
        setIntegral_mono hi.integrableOn (integrableOn_const (by simp [Real.volume_Icc]))
          (fun x => (rectangleTest_bounds L T _).2)
      _ = _ := by
        simp only [setIntegral_const, measureReal_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith : 0 ≤ (L+1) - -(L+1)), smul_eq_mul, mul_one]
        ring

/-- Exact discrepancy-versus-flux error: only two fixed-width endpoint counts
and the deterministic background error two remain. -/
theorem discrepancy_sub_flux_le_boundary {L T ε : ℝ}
    (hL : 0 ≤ L) (hε : 0 < ε) (hT : ε ≤ T)
    {γ : Configuration} {F : Plane → Plane}
    (hD : SmearedDivergenceCompatible ε γ F) (hF : LocallyIntegrable F volume) :
    |((γ.count (Icc (-L) L) : ℝ)-2*L) -
      ((∫ X, horizontalIntegrand L T F X) + ∫ X, verticalIntegrand L T F X)/(2*Real.pi)| ≤
      (γ.count (leftBoundary L ε) : ℝ) + (γ.count (rightBoundary L ε) : ℝ) + 2 := by
  have hTp := hε.trans_le hT
  rw [rectangle_flux_identity hL hTp hD hF, mul_div_cancel_left₀ _ (by positivity : 2*Real.pi ≠ 0)]
  have hc := count_sub_smeared_rectangle_le_boundary γ hL hε hT
  have hb := rectangle_background_bounds hL hTp
  have hB : |(∫ x : ℝ, rectangleTest L T (onAxis x)) - 2*L| ≤ 2 := by
    apply abs_le.mpr
    constructor <;> linarith
  have heq : ((γ.count (Icc (-L) L) : ℝ)-2*L) -
      ((∫ x, smearedChargeTest ε (rectangleTest L T) x ∂γ.measure) -
        ∫ x : ℝ, rectangleTest L T (onAxis x)) =
      -((∫ x, smearedChargeTest ε (rectangleTest L T) x ∂γ.measure) -
        (γ.count (Icc (-L) L) : ℝ)) +
      ((∫ x : ℝ, rectangleTest L T (onAxis x))-2*L) := by ring
  rw [heq]
  exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith)

end
end RectangleFlux
end SineBetaDLR
end
