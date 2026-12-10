module

public import SineBetaDLR.ExteriorCompensated
public import SineBetaDLR.GibbsEntropy
public import SineBetaDLR.DilationAlgebra

@[expose] public section

open InformationTheory MeasureTheory Set
open scoped Classical ENNReal BigOperators

namespace SineBetaDLR

noncomputable section

theorem Configuration.measurable_dilate {a : ℝ} (ha : 0 < a) :
    Measurable (Configuration.dilate a ha) :=
  Configuration.measurable_of_measure
    ((Measure.measurable_map _ (measurable_id.const_mul a)).comp Configuration.measurable_measure)

theorem Configuration.dilate_ofTuple {a : ℝ} (ha : 0 < a) {n : ℕ} (x : Fin n → ℝ) :
    (Configuration.ofTuple x).dilate a ha = Configuration.ofTuple (fun i => a * x i) := by
  apply Configuration.ext_measure
  change (∑ i, Measure.dirac (x i)).map (fun x => a * x) = _
  have hf : Measurable (fun x : ℝ => a * x) := measurable_id.const_mul a
  rw [Measure.map_finset_sum hf.aemeasurable]
  simp_rw [Measure.map_dirac' hf]
  rfl

theorem Configuration.dilate_inverse {a : ℝ} (ha : 0 < a) (γ : Configuration) :
    (γ.dilate a ha).dilate a⁻¹ (inv_pos.mpr ha) = γ := by
  apply Configuration.ext_measure
  change (γ.measure.map (fun x => a * x)).map (fun x => a⁻¹ * x) = γ.measure
  have hf : Measurable (fun x : ℝ => a * x) := measurable_id.const_mul a
  have hg : Measurable (fun x : ℝ => a⁻¹ * x) := measurable_id.const_mul a⁻¹
  rw [Measure.map_map hg hf]
  rw [show (fun x : ℝ => a⁻¹ * x) ∘ (fun x : ℝ => a * x) = id from by
    funext x
    change a⁻¹ * (a * x) = x
    rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul], Measure.map_id]

def Configuration.dilationEquiv {a : ℝ} (ha : 0 < a) : Configuration ≃ᵐ Configuration where
  toFun := Configuration.dilate a ha
  invFun := Configuration.dilate a⁻¹ (inv_pos.mpr ha)
  left_inv := Configuration.dilate_inverse ha
  right_inv := by
    intro γ
    simpa only [inv_inv] using Configuration.dilate_inverse (inv_pos.mpr ha) γ
  measurable_toFun := Configuration.measurable_dilate ha
  measurable_invFun := Configuration.measurable_dilate (inv_pos.mpr ha)

theorem uniformOn_box_map_mul {a L : ℝ} (ha : 0 < a) (hL : 0 < L) :
    (uniformOn (box L)).map (fun x => a * x) = uniformOn (box (a * L)) := by
  let f := fun x : ℝ => a * x
  have hf : Measurable f := measurable_id.const_mul a
  have hpre : f ⁻¹' box (a * L) = box L := preimage_box_mul ha hL
  have hV (t : ℝ) (ht : 0 < t) : volume (box t) = ENNReal.ofReal t := by
    simp [box, ht, Real.volume_Icc]
  have hAV : ENNReal.ofReal (a * L) = ENNReal.ofReal a * ENNReal.ofReal L :=
    ENNReal.ofReal_mul ha.le
  change (uniformOn (box L)).map f = _
  have hBox : MeasurableSet (box (a * L)) :=
    (intervalWindow (a * L) (mul_pos ha hL)).measurable
  have hMap := Measure.restrict_map (μ := volume) hf hBox
  rw [hpre] at hMap
  rw [uniformOn, Measure.map_smul _ hf.aemeasurable, ← hMap]
  change (volume (box L))⁻¹ • (volume.map f).restrict (box (a * L)) = _
  rw [show volume.map f = ENNReal.ofReal |a⁻¹| • volume from Real.map_volume_mul_left ha.ne',
    Measure.restrict_smul, abs_of_pos (inv_pos.mpr ha), smul_smul, uniformOn,
    hV L hL, hV _ (mul_pos ha hL), hAV, ENNReal.ofReal_inv_of_pos ha,
    ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top) (Or.inl ENNReal.ofReal_ne_top),
    mul_comm ((ENNReal.ofReal L)⁻¹)]

/-- Dilation maps the canonical normalized binomial reference exactly. -/
theorem binomial_intervalWindow_map_dilate {a L : ℝ} (ha : 0 < a) (hL : 0 < L) (n : ℕ) :
    (binomial (intervalWindow L hL) n).map (Configuration.dilate a ha) =
      binomial (intervalWindow (a * L) (mul_pos ha hL)) n := by
  let μ := uniformOn (box L)
  let ν := uniformOn (box (a * L))
  let _ : IsProbabilityMeasure ν := uniformOn_probability (intervalWindow (a * L) (mul_pos ha hL))
  let f := fun x : Fin n → ℝ => fun i => a * x i
  have hf : MeasurePreserving f (independentCoordinates n μ) (independentCoordinates n ν) :=
    measurePreserving_pi (fun _ => μ) (fun _ => ν) (fun _ =>
      ⟨measurable_id.const_mul a, uniformOn_box_map_mul ha hL⟩)
  change ((independentCoordinates n μ).map Configuration.ofTuple).map
    (Configuration.dilate a ha) = (independentCoordinates n ν).map Configuration.ofTuple
  rw [← hf.map_eq, Measure.map_map (Configuration.measurable_dilate ha)
    (Configuration.measurable_ofTuple n), Measure.map_map (Configuration.measurable_ofTuple n)
    hf.measurable]
  congr 1
  funext x
  exact Configuration.dilate_ofTuple ha x

theorem klDiv_map_dilation {a : ℝ} (ha : 0 < a) (μ ν : Measure Configuration)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv (μ.map (Configuration.dilate a ha)) (ν.map (Configuration.dilate a ha)) =
      klDiv μ ν := by
  have hForward := Configuration.measurable_dilate ha
  have hBack := Configuration.measurable_dilate (inv_pos.mpr ha)
  apply le_antisymm (klDiv_map_le μ ν hForward)
  have h := klDiv_map_le (μ.map (Configuration.dilate a ha))
    (ν.map (Configuration.dilate a ha)) hBack
  have hId : (Configuration.dilate a⁻¹ (inv_pos.mpr ha)) ∘ (Configuration.dilate a ha) = id :=
    funext (Configuration.dilate_inverse ha)
  simpa only [Measure.map_map hBack hForward, hId, Measure.map_id] using h

end

end SineBetaDLR

end
