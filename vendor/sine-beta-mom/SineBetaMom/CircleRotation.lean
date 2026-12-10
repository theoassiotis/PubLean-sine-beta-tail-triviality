module

public import SineBetaMom.FiniteLaws
public import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Set

namespace SineBetaMom

noncomputable abbrev radianPeriod : ℝ := 2 * Real.pi

local instance : Fact (0 < radianPeriod) := ⟨Real.two_pi_pos⟩

private theorem angleVolume_eq_restrict_Ioc :
    angleVolume = volume.restrict (Ioc (-Real.pi) (-Real.pi + radianPeriod)) := by
  have h : -Real.pi + radianPeriod = Real.pi := by ring
  rw [h, angleVolume, angleInterval, restrict_Ico_eq_restrict_Ioc]

noncomputable def radianRepresentative (x : AddCircle radianPeriod) : ℝ :=
  AddCircle.equivIoc radianPeriod (-Real.pi) x

private theorem measurePreserving_radianRepresentative :
    MeasurePreserving radianRepresentative volume angleVolume := by
  rw [angleVolume_eq_restrict_Ioc]
  exact (measurePreserving_subtype_coe (μa := volume) measurableSet_Ioc).comp
    (AddCircle.measurePreserving_equivIoc radianPeriod)

private theorem measurePreserving_radianQuotient :
    MeasurePreserving (fun x : ℝ => (x : AddCircle radianPeriod)) angleVolume
      (volume : Measure (AddCircle radianPeriod)) := by
  rw [angleVolume_eq_restrict_Ioc]
  exact AddCircle.measurePreserving_mk radianPeriod (-Real.pi)

private theorem unitPoint_eq_of_radianQuotient {x y : ℝ}
    (h : (x : AddCircle radianPeriod) = (y : AddCircle radianPeriod)) :
    unitPoint x = unitPoint y := by
  have hh : ((x - y : ℝ) : AddCircle radianPeriod) = 0 := by
    rw [AddCircle.coe_sub, h, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := radianPeriod)).mp hh
  rw [unitPoint_eq_circleExp, unitPoint_eq_circleExp]
  exact congrArg Subtype.val (Circle.exp_eq_exp.mpr ⟨n, by
    rw [zsmul_eq_mul] at hn
    dsimp only [radianPeriod] at hn
    linarith⟩)

/-- Add an angle and select a representative in the radian chart. The two
endpoint conventions give the same angular measure. -/
noncomputable def rotateAngle (a x : ℝ) : ℝ :=
  radianRepresentative ((x : AddCircle radianPeriod) + (a : AddCircle radianPeriod))

theorem measurePreserving_rotateAngle (a : ℝ) :
    MeasurePreserving (rotateAngle a) angleVolume angleVolume :=
  measurePreserving_radianRepresentative.comp
    ((measurePreserving_add_right volume (a : AddCircle radianPeriod)).comp
      measurePreserving_radianQuotient)

theorem unitPoint_rotateAngle (a x : ℝ) : unitPoint (rotateAngle a x) = unitPoint (x + a) := by
  apply unitPoint_eq_of_radianQuotient
  unfold rotateAngle radianRepresentative
  rw [AddCircle.coe_equivIoc, AddCircle.coe_add]

theorem measurePreserving_rotateAngles (N : ℕ) (a : ℝ) :
    MeasurePreserving (fun (θ : Angles N) j => rotateAngle a (θ j))
      (anglesVolume N) (anglesVolume N) :=
  measurePreserving_pi _ _ (fun _ => measurePreserving_rotateAngle a)

theorem circularWeight_rotate {N : ℕ} (β a : ℝ) (θ : Angles N) :
    circularWeight β (fun j => rotateAngle a (θ j)) = circularWeight β θ := by
  simp only [circularWeight, unitPoint_rotateAngle, unitPoint_add, ← sub_mul, norm_mul,
    norm_unitPoint, mul_one]

theorem characteristic_rotate_unitPoint {N : ℕ} (θ : Angles N) (a t : ℝ) :
    characteristic (fun j => rotateAngle a (θ j)) (unitPoint (t + a)) =
      characteristic θ (unitPoint t) := by
  unfold characteristic
  apply Finset.prod_congr rfl
  intro j _
  rw [unitPoint_neg, unitPoint_rotateAngle, unitPoint_add, unitPoint_add]
  have ha : unitPoint a ≠ 0 := by exact Complex.exp_ne_zero _
  rw [unitPoint_neg, mul_inv_rev]
  calc
    _ = 1 - unitPoint t * (unitPoint a * (unitPoint a)⁻¹) * (unitPoint (θ j))⁻¹ := by ring
    _ = _ := by rw [mul_inv_cancel₀ ha, mul_one]

theorem characteristic_rotate {N : ℕ} (θ : Angles N) (a t : ℝ) :
    characteristic (fun j => rotateAngle a (θ j)) (unitPoint t) =
      characteristic θ (unitPoint (t - a)) := by
  simpa only [sub_add_cancel] using characteristic_rotate_unitPoint θ a (t - a)

theorem integral_rotateAngle (a : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ x, f (rotateAngle a x) ∂angleVolume) = ∫ x, f x ∂angleVolume := by
  have h := measurePreserving_rotateAngle a
  calc
    _ = ∫ x, f x ∂angleVolume.map (rotateAngle a) :=
      (integral_map h.measurable.aemeasurable hf.aestronglyMeasurable).symm
    _ = _ := by rw [h.map_eq]

theorem integral_rotateAngles (N : ℕ) (a : ℝ) {f : Angles N → ℝ} (hf : Measurable f) :
    (∫ θ, f (fun j => rotateAngle a (θ j)) ∂anglesVolume N) =
      ∫ θ, f θ ∂anglesVolume N := by
  have h := measurePreserving_rotateAngles N a
  calc
    _ = ∫ x, f x ∂(anglesVolume N).map (fun (θ : Angles N) j => rotateAngle a (θ j)) :=
      (integral_map h.measurable.aemeasurable hf.aestronglyMeasurable).symm
    _ = _ := by rw [h.map_eq]

end SineBetaMom

end
