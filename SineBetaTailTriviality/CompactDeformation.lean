module

public import SineBetaTailTriviality.LocalizedTranslation
public import SineBetaTailTriviality.Gibbs
public import Mathlib.Analysis.BoundedVariation
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace SineBetaTailTriviality

/-- A real compactly supported Lipschitz perturbation, with an explicit
Lipschitz bound and a support radius. -/
structure CompactLipschitzDeformation where
  toFun : ℝ → ℝ
  lip : ℝ≥0
  lipschitz : LipschitzWith lip toFun
  radius : ℝ
  radius_pos : 0 < radius
  zero_off_radius : ∀ x, radius ≤ |x| → toFun x = 0

namespace CompactLipschitzDeformation

theorem exists_radius {φ : ℝ → ℝ} (hφ : HasCompactSupport φ) :
    ∃ R : ℝ, 0 < R ∧ ∀ x, R ≤ |x| → φ x = 0 := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hφ.isBounded
  refine ⟨max 1 (C+1), zero_lt_one.trans_le (le_max_left _ _), fun x hx => ?_⟩
  by_contra hn
  have hbound := hC x (subset_tsupport φ hn)
  rw [Real.norm_eq_abs] at hbound
  have hh := le_max_right 1 (C+1)
  linarith

/-- Package any compactly supported Lipschitz function into the geometric data. -/
noncomputable def ofCompactSupport (φ : ℝ → ℝ) (L : ℝ≥0)
    (hφ : HasCompactSupport φ) (hL : LipschitzWith L φ) : CompactLipschitzDeformation where
  toFun := φ
  lip := L
  lipschitz := hL
  radius := (exists_radius hφ).choose
  radius_pos := (exists_radius hφ).choose_spec.1
  zero_off_radius := (exists_radius hφ).choose_spec.2

theorem continuous (D : CompactLipschitzDeformation) : Continuous D.toFun := D.lipschitz.continuous

theorem measurable (D : CompactLipschitzDeformation) : Measurable D.toFun := D.continuous.measurable

theorem hasCompactSupport (D : CompactLipschitzDeformation) : HasCompactSupport D.toFun := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -D.radius) (b := D.radius))
  intro x hx
  exact abs_le.mp (le_of_lt (lt_of_not_ge fun hh => hx (D.zero_off_radius x hh)))

end CompactLipschitzDeformation

/-- The support lies strictly inside this centered bounded Borel window. -/
def deformationWindow (D : CompactLipschitzDeformation) : BoundedRegion where
  carrier := Ioo (-(D.radius+1)) (D.radius+1)
  measurable := measurableSet_Ioo
  bounded := isCompact_Icc.isBounded.subset Ioo_subset_Icc_self

noncomputable def deformationMap (D : CompactLipschitzDeformation) (a x : ℝ) : ℝ :=
  x + a * D.toFun x

theorem deformationMap_eq_self (D : CompactLipschitzDeformation) (a x : ℝ)
    (hx : D.radius ≤ |x|) : deformationMap D a x = x := by
  simp [deformationMap, D.zero_off_radius x hx]

theorem continuous_deformationMap (D : CompactLipschitzDeformation) (a : ℝ) :
    Continuous (deformationMap D a) := continuous_id.add (continuous_const.mul D.continuous)

theorem abs_deformation_sub_le (D : CompactLipschitzDeformation) (x y : ℝ) :
    |D.toFun x - D.toFun y| ≤ (D.lip : ℝ) * |x-y| := by
  simpa only [Real.dist_eq] using D.lipschitz.dist_le_mul x y

theorem lipschitz_deformationMap (D : CompactLipschitzDeformation) (a : ℝ) :
    LipschitzWith ((1 + |a| * (D.lip : ℝ)).toNNReal) (deformationMap D a) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  calc
    |deformationMap D a x - deformationMap D a y| =
        |(x-y) + a * (D.toFun x - D.toFun y)| := by unfold deformationMap; ring_nf
    _ ≤ |x-y| + |a * (D.toFun x - D.toFun y)| := abs_add_le _ _
    _ ≤ |x-y| + |a| * ((D.lip : ℝ) * |x-y|) := by
      rw [abs_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (abs_deformation_sub_le D x y) (abs_nonneg a)) _
    _ = _ := by ring

theorem deformationMap_difference_bounds (D : CompactLipschitzDeformation) (a : ℝ)
    {x y : ℝ} (hxy : x ≤ y) :
    (1 - |a| * (D.lip : ℝ)) * (y-x) ≤ deformationMap D a y - deformationMap D a x ∧
    deformationMap D a y - deformationMap D a x ≤ (1 + |a| * (D.lip : ℝ)) * (y-x) := by
  have hh := abs_deformation_sub_le D y x
  rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at hh
  have hBound : |a * (D.toFun y - D.toFun x)| ≤ |a| * (D.lip : ℝ) * (y-x) := by
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hh (abs_nonneg a)
  obtain ⟨hlo, hhi⟩ := abs_le.mp hBound
  unfold deformationMap
  constructor <;> linarith only [hlo, hhi]

theorem strictMono_deformationMap (D : CompactLipschitzDeformation) {a : ℝ}
    (ha : |a| * (D.lip : ℝ) < 1) : StrictMono (deformationMap D a) := by
  intro x y hxy
  exact sub_pos.mp ((mul_pos (sub_pos.mpr ha) (sub_pos.mpr hxy)).trans_le
    (deformationMap_difference_bounds D a hxy.le).1)

theorem surjective_deformationMap (D : CompactLipschitzDeformation) (a : ℝ) :
    Function.Surjective (deformationMap D a) := by
  intro z
  let M := max |z| D.radius
  have hM : 0 ≤ M := (abs_nonneg z).trans (le_max_left _ _)
  have hMmap : deformationMap D a M = M :=
    deformationMap_eq_self D a M (by rw [abs_of_nonneg hM]; exact le_max_right _ _)
  have hNegMap : deformationMap D a (-M) = -M :=
    deformationMap_eq_self D a (-M) (by rw [abs_neg, abs_of_nonneg hM]; exact le_max_right _ _)
  have hz : z ∈ Icc (deformationMap D a (-M)) (deformationMap D a M) := by
    rw [hMmap, hNegMap]
    exact abs_le.mp (le_max_left _ _)
  obtain ⟨x, _, heq⟩ := intermediate_value_Icc (by linarith only [hM])
    (continuous_deformationMap D a).continuousOn hz
  exact ⟨x, heq⟩

noncomputable def deformationHomeomorph (D : CompactLipschitzDeformation) (a : ℝ)
    (ha : |a| * (D.lip : ℝ) < 1) : ℝ ≃ₜ ℝ :=
  ((strictMono_deformationMap D ha).orderIsoOfSurjective (deformationMap D a)
    (surjective_deformationMap D a)).toHomeomorph

@[simp] theorem deformationHomeomorph_apply (D : CompactLipschitzDeformation) (a : ℝ)
    (ha : |a| * (D.lip : ℝ) < 1) (x : ℝ) :
    deformationHomeomorph D a ha x = deformationMap D a x := rfl

theorem deformationHomeomorph_eq_id_on_window_compl (D : CompactLipschitzDeformation) (a : ℝ)
    (ha : |a| * (D.lip : ℝ) < 1) :
    EqOn (deformationHomeomorph D a ha) id (deformationWindow D).carrierᶜ := by
  intro x hx
  apply deformationMap_eq_self D a x
  apply le_of_not_gt
  intro hh
  obtain ⟨h₁, h₂⟩ := abs_lt.mp hh
  exact hx ⟨by linarith only [h₁], by linarith only [h₂]⟩

noncomputable def deformationQuotient (D : CompactLipschitzDeformation) (x y : ℝ) : ℝ :=
  (D.toFun x - D.toFun y) / (x-y)

theorem abs_deformationQuotient_le (D : CompactLipschitzDeformation) (x y : ℝ) :
    |deformationQuotient D x y| ≤ (D.lip : ℝ) := by
  by_cases hxy : x = y
  · simp [deformationQuotient, hxy]
  rw [deformationQuotient, abs_div, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hxy))]
  exact abs_deformation_sub_le D x y

/-- The ordinary derivative, including its default zero value at points of
nondifferentiability, obeys the global Lipschitz bound. -/
theorem abs_deriv_deformation_le (D : CompactLipschitzDeformation) (x : ℝ) :
    |deriv D.toFun x| ≤ (D.lip : ℝ) := by
  simpa only [Real.norm_eq_abs] using (norm_deriv_le_of_lipschitz (x₀ := x) D.lipschitz)

theorem measurable_deriv_deformation (D : CompactLipschitzDeformation) :
    Measurable (deriv D.toFun) := measurable_deriv D.toFun

theorem deriv_deformation_eq_zero (D : CompactLipschitzDeformation) {x : ℝ}
    (hx : D.radius < |x|) : deriv D.toFun x = 0 := by
  have hNhds : ∀ᶠ y : ℝ in 𝓝 x, D.radius < |y| :=
    continuous_abs.continuousAt.eventually (Ioi_mem_nhds hx)
  have hEq : D.toFun =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) :=
    hNhds.mono fun y hy => D.zero_off_radius y hy.le
  simpa using hEq.deriv_eq

noncomputable def deformationDerivative (D : CompactLipschitzDeformation) (a x : ℝ) : ℝ :=
  1 + a * deriv D.toFun x

theorem measurable_deformationDerivative (D : CompactLipschitzDeformation) (a : ℝ) :
    Measurable (deformationDerivative D a) :=
  ((measurable_deriv_deformation D).const_mul a).const_add 1

theorem abs_mul_deriv_deformation_lt_one (D : CompactLipschitzDeformation) {a : ℝ}
    (ha : |a| * (D.lip : ℝ) < 1) (x : ℝ) : |a * deriv D.toFun x| < 1 := calc
  _ = |a| * |deriv D.toFun x| := abs_mul _ _
  _ ≤ |a| * (D.lip : ℝ) := mul_le_mul_of_nonneg_left (abs_deriv_deformation_le D x) (abs_nonneg a)
  _ < 1 := ha

theorem deformationDerivative_pos (D : CompactLipschitzDeformation) {a : ℝ}
    (ha : |a| * (D.lip : ℝ) < 1) (x : ℝ) : 0 < deformationDerivative D a x := by
  have hh := (abs_lt.mp (abs_mul_deriv_deformation_lt_one D ha x)).1
  unfold deformationDerivative
  linarith only [hh]

theorem hasDerivAt_deformationMap (D : CompactLipschitzDeformation) (a : ℝ) {x : ℝ}
    (hx : DifferentiableAt ℝ D.toFun x) :
    HasDerivAt (deformationMap D a) (deformationDerivative D a x) x :=
  (hasDerivAt_id x).add (hx.hasDerivAt.const_mul a)

theorem ae_hasDerivAt_deformationMap (D : CompactLipschitzDeformation) (a : ℝ) :
    ∀ᵐ x ∂(volume : Measure ℝ),
      HasDerivAt (deformationMap D a) (deformationDerivative D a x) x :=
  D.lipschitz.ae_differentiableAt_real.mono fun _ hx => hasDerivAt_deformationMap D a hx

/-- Remove a Borel null superset of the exceptional nondifferentiability set.
The resulting Borel set works simultaneously for every deformation amplitude. -/
theorem exists_borel_deformation_derivative_set (D : CompactLipschitzDeformation) :
    ∃ S : Set ℝ, MeasurableSet S ∧ (∀ᵐ x ∂(volume : Measure ℝ), x ∈ S) ∧
      ∀ a : ℝ, ∀ x ∈ S,
        HasDerivAt (deformationMap D a) (deformationDerivative D a x) x := by
  have hNull : (volume : Measure ℝ) {x | ¬DifferentiableAt ℝ D.toFun x} = 0 :=
    ae_iff.mp D.lipschitz.ae_differentiableAt_real
  obtain ⟨N, hSub, hNm, hN⟩ := exists_measurable_superset_of_null hNull
  refine ⟨Nᶜ, hNm.compl, ?_, fun a x hx => ?_⟩
  · exact ae_iff.mpr (by simpa using hN)
  · apply hasDerivAt_deformationMap D a
    by_contra hn
    exact hx (hSub hn)

theorem measurable_deformationQuotient (D : CompactLipschitzDeformation) :
    Measurable (fun z : ℝ × ℝ => deformationQuotient D z.1 z.2) :=
  ((D.measurable.comp measurable_fst).sub (D.measurable.comp measurable_snd)).div
    (measurable_fst.sub measurable_snd)

theorem lipschitz_deformationHomeomorph (D : CompactLipschitzDeformation) (a : ℝ)
    (ha : |a| * (D.lip : ℝ) < 1) :
    LipschitzWith ((1 + |a| * (D.lip : ℝ)).toNNReal) (deformationHomeomorph D a ha) :=
  lipschitz_deformationMap D a

theorem strictMono_deformationHomeomorph (D : CompactLipschitzDeformation) (a : ℝ)
    (ha : |a| * (D.lip : ℝ) < 1) : StrictMono (deformationHomeomorph D a ha) :=
  strictMono_deformationMap D ha

theorem support_deriv_deformation_subset (D : CompactLipschitzDeformation) :
    Function.support (deriv D.toFun) ⊆ Icc (-D.radius) D.radius := by
  intro x hx
  exact abs_le.mp (le_of_not_gt fun hh => hx (deriv_deformation_eq_zero D hh))

theorem hasCompactSupport_deriv_deformation (D : CompactLipschitzDeformation) :
    HasCompactSupport (deriv D.toFun) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc (support_deriv_deformation_subset D)

end SineBetaTailTriviality

end
