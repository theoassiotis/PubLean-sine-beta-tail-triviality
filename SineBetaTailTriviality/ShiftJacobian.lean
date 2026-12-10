module

public import SineBetaTailTriviality.TupleTransport
public import SineBetaTailTriviality.CutoffEstimates
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace SineBetaTailTriviality

/-- A centered window with the support strictly in its interior. -/
def shiftWindow (R : ℝ) : BoundedRegion where
  carrier := Ioo (-(2 * R + 1)) (2 * R + 1)
  measurable := measurableSet_Ioo
  bounded := isCompact_Icc.isBounded.subset Ioo_subset_Icc_self

theorem shiftHomeomorph_eq_id_on_shiftWindow_compl {R a : ℝ} (ha : |a| < R) :
    EqOn (shiftHomeomorph R a ha) id (shiftWindow R).carrierᶜ := by
  intro x hx
  apply shiftMap_eq_self ((abs_nonneg a).trans_lt ha)
  apply le_of_not_gt
  intro hx'
  obtain ⟨h₁, h₂⟩ := abs_lt.mp hx'
  exact hx ⟨by linarith only [h₁], by linarith only [h₂]⟩

/-- The signed scalar Jacobian appearing in equation (11). -/
noncomputable def shiftDerivative (R a x : ℝ) : ℝ := 1 + a * cutoffDerivative R x

theorem measurable_shiftDerivative (R a : ℝ) : Measurable (shiftDerivative R a) :=
  ((measurable_cutoffDerivative R).const_mul a).const_add 1

theorem abs_mul_cutoffDerivative_lt_one {R a : ℝ} (ha : |a| < R) (x : ℝ) :
    |a * cutoffDerivative R x| < 1 := by
  have hR := (abs_nonneg a).trans_lt ha
  calc
    |a * cutoffDerivative R x| ≤ |a| * (1 / R) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_cutoffDerivative_le hR x) (abs_nonneg a)
    _ < 1 := by rw [mul_one_div, div_lt_one hR]; exact ha

theorem shiftDerivative_pos {R a : ℝ} (ha : |a| < R) (x : ℝ) :
    0 < shiftDerivative R a x := by
  have h := (abs_lt.mp (abs_mul_cutoffDerivative_lt_one ha x)).1
  unfold shiftDerivative
  linarith only [h]

theorem measurable_tupleJacobian {n : ℕ} {d : ℝ → ℝ} (hd : Measurable d) :
    Measurable (@tupleJacobian n d) := by
  unfold tupleJacobian
  apply Finset.measurable_prod
  intro i _
  have hi : Measurable (fun x : Fin n → ℝ => x i) := measurable_pi_apply i
  exact (continuous_abs.measurable.comp (hd.comp hi)).ennreal_ofReal

theorem tupleJacobian_ne_zero_of_pos {n : ℕ} {d : ℝ → ℝ} (hd : ∀ x, 0 < d x)
    (x : Fin n → ℝ) : tupleJacobian d x ≠ 0 := by
  exact Finset.prod_ne_zero_iff.2 fun i _ => (ENNReal.ofReal_pos.2 ((hd _).trans_le (le_abs_self _))).ne'

theorem tupleJacobian_ne_top {n : ℕ} (d : ℝ → ℝ) (x : Fin n → ℝ) :
    tupleJacobian d x ≠ ⊤ :=
  ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top

/-- The Lebesgue change of variables for the concrete cutoff. -/
theorem map_labelledInteriorVolume_withDensity_shiftJacobian {R a : ℝ} (ha : |a| < R)
    (n : ℕ) :
    ((labelledInteriorVolume (shiftWindow R) n).withDensity (tupleJacobian (shiftDerivative R a))).map
      (tupleTransport (shiftHomeomorph R a ha) n) = labelledInteriorVolume (shiftWindow R) n := by
  let D : Set ℝ := {x | x ≠ -2 * R ∧ x ≠ -R ∧ x ≠ R ∧ x ≠ 2 * R}
  apply map_labelledInteriorVolume_withDensity_jacobian (D := D) _
    (lipschitz_shiftMap ((abs_nonneg a).trans_lt ha) a) _
    (image_eq_self_of_fixed_compl _ (shiftHomeomorph_eq_id_on_shiftWindow_compl ha))
  · simp only [D, ofPred_and]
    exact (measurableSet_singleton _).compl.inter ((measurableSet_singleton _).compl.inter
      ((measurableSet_singleton _).compl.inter (measurableSet_singleton _).compl))
  · filter_upwards [volume.ae_ne (-2 * R), volume.ae_ne (-R),
      volume.ae_ne R, volume.ae_ne (2 * R)] with x hx₁ hx₂ hx₃ hx₄
    exact ⟨hx₁, hx₂, hx₃, hx₄⟩
  · intro x hx
    obtain ⟨hx₁, hx₂, hx₃, hx₄⟩ := hx
    have h := (hasDerivAt_cutoff ((abs_nonneg a).trans_lt ha) hx₁ hx₂ hx₃ hx₄).const_mul a
    exact (hasDerivAt_id x).add h

/-- Restrict a Jacobian identity to an invariant measurable chamber. -/
theorem map_restrict_withDensity_of_preimage_eq {X : Type*} [MeasurableSpace X]
    {e : X ≃ᵐ X} {μ : Measure X} {J : X → ℝ≥0∞}
    (hJac : (μ.withDensity J).map e = μ) {s : Set X} (hs : MeasurableSet s)
    (he : e ⁻¹' s = s) : ((μ.restrict s).withDensity J).map e = μ.restrict s := by
  rw [← restrict_withDensity hs]
  conv_lhs => rw [← he, ← Measure.restrict_map e.measurable hs, hJac]

/-- A positive Jacobian implies that the deformation preserves null sets in the
forward direction needed to compare the weights at `x` and `H x`. -/
theorem quasiMeasurePreserving_of_withDensity_jacobian {X : Type*} [MeasurableSpace X]
    {e : X → X} {μ : Measure X} {J : X → ℝ≥0∞} (he : Measurable e) (hJ : Measurable J)
    (hJ₀ : ∀ᵐ x ∂μ, J x ≠ 0) (hMap : (μ.withDensity J).map e = μ) :
    QuasiMeasurePreserving e μ μ := by
  refine ⟨he, ?_⟩
  have h := (withDensity_absolutelyContinuous' hJ.aemeasurable hJ₀).map he
  rwa [hMap] at h

end SineBetaTailTriviality

end
