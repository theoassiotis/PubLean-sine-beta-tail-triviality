module

public import SineBetaDLR.PeriodicFieldCompactnessRepresentative
public import SineBetaDLR.PeriodicFieldCompactnessConfiguration
public import SineBetaDLR.StationaryTruncatedFieldLift
public import SineBetaDLR.PalmInversion
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped Classical ENNReal

namespace SineBetaDLR

noncomputable section

/-- Half-open unit horizontal cells, with unrestricted vertical coordinate. -/
def periodicFieldCell (j : ℤ) : Set Plane := {X | X 0 ∈ Ico (j : ℝ) ((j : ℝ) + 1)}

abbrev PeriodicFieldCellL2 := Lp Plane 2 (volume.restrict (periodicFieldCell 0))

instance periodicFieldCellL2_secondCountable : SecondCountableTopology PeriodicFieldCellL2 := by
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  infer_instance

instance periodicFieldCellL2_measurableSpace : MeasurableSpace PeriodicFieldCellL2 := borel _
instance periodicFieldCellL2_borelSpace : BorelSpace PeriodicFieldCellL2 := ⟨rfl⟩

private theorem continuous_horizontalCoordinate : Continuous (fun X : Plane => X 0) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous

theorem measurableSet_periodicFieldCell (j : ℤ) : MeasurableSet (periodicFieldCell j) :=
  measurableSet_Ico.preimage continuous_horizontalCoordinate.measurable

theorem mem_periodicFieldCell_iff {j : ℤ} {X : Plane} :
    X ∈ periodicFieldCell j ↔ ⌊X 0⌋ = j :=
  Int.floor_eq_iff.symm

theorem preimage_periodicFieldCell_add_onAxis (j k : ℤ) :
    (fun X : Plane => X + onAxis (k : ℝ)) ⁻¹' periodicFieldCell (j + k) =
      periodicFieldCell j := by
  ext X
  simp only [mem_preimage, mem_periodicFieldCell_iff]
  change ⌊X 0 + (k : ℝ)⌋ = j + k ↔ ⌊X 0⌋ = j
  rw [Int.floor_add_intCast, add_right_cancel_iff]

theorem measurePreserving_periodicFieldCell_add_onAxis (j k : ℤ) :
    MeasurePreserving (fun X : Plane => X + onAxis (k : ℝ))
      (volume.restrict (periodicFieldCell j)) (volume.restrict (periodicFieldCell (j + k))) := by
  have h := (measurePreserving_add_right (volume : Measure Plane) (onAxis (k : ℝ))).restrict_preimage
    (measurableSet_periodicFieldCell (j+k))
  rwa [preimage_periodicFieldCell_add_onAxis] at h

theorem measurePreserving_periodicFieldCell_shift (j : ℤ) :
    MeasurePreserving (fun X : Plane => X + onAxis (j : ℝ))
      (volume.restrict (periodicFieldCell 0)) (volume.restrict (periodicFieldCell j)) := by
  simpa only [zero_add] using measurePreserving_periodicFieldCell_add_onAxis 0 j

/-- Useful for transferring moment budgets from the cell mass to squared Hilbert norms. -/
theorem ofReal_sq_norm_toLp_eq_lintegral {A E : Type*} [MeasurableSpace A]
    {μ : Measure A} [NormedAddCommGroup E] {F : A → E} (hF : MemLp F 2 μ) :
    ENNReal.ofReal (‖hF.toLp F‖ ^ 2) = ∫⁻ X, ENNReal.ofReal (‖F X‖ ^ 2) ∂μ := by
  rw [ENNReal.ofReal_pow (norm_nonneg _) , ofReal_norm, Lp.enorm_toLp,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hF.aestronglyMeasurable,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  simp only [ENNReal.toReal_ofNat]
  norm_num

/-- The physical field reconstructed from strip rows using the integer
coordinate of the horizontal position. -/
def periodicFieldOfRows (u : ℤ → PeriodicFieldCellL2) (X : Plane) : Plane :=
  borelL2Representative (u ⌊X 0⌋, X - onAxis (⌊X 0⌋ : ℝ))

theorem measurable_periodicFieldOfRows : Measurable (fun p : (ℤ → PeriodicFieldCellL2) × Plane =>
    periodicFieldOfRows p.1 p.2) := by
  apply measurable_borelL2Representative.comp
  have hJ : Measurable (fun p : (ℤ → PeriodicFieldCellL2) × Plane => ⌊p.2 0⌋) :=
    (continuous_horizontalCoordinate.measurable.comp measurable_snd).floor
  have heval : Measurable (fun p : ℤ × (ℤ → PeriodicFieldCellL2) => p.2 p.1) :=
    measurable_from_prod_countable_right measurable_pi_apply
  have hcast : Measurable (fun j : ℤ => (j : ℝ)) := measurable_of_countable _
  exact (heval.comp (hJ.prodMk measurable_fst)).prodMk
    (measurable_snd.sub (continuous_onAxis.measurable.comp (hcast.comp hJ)))

theorem periodicFieldOfRows_shift (u : ℤ → PeriodicFieldCellL2) (j : ℤ) :
    (fun X => periodicFieldOfRows u (X + onAxis (j : ℝ))) =ᵐ[volume.restrict (periodicFieldCell 0)] u j := by
  filter_upwards [ae_restrict_mem (measurableSet_periodicFieldCell 0),
    borelL2Representative_ae (u j)] with X hX hU
  have hFloor : ⌊(X + onAxis (j : ℝ)) 0⌋ = j := by
    change ⌊X 0 + (j : ℝ)⌋ = j
    rw [Int.floor_add_intCast, mem_periodicFieldCell_iff.mp hX, zero_add]
  simpa only [periodicFieldOfRows, hFloor, add_sub_cancel_right] using hU

theorem periodicFieldOfRows_translate (u : ℤ → PeriodicFieldCellL2) (t : ℤ) (X : Plane) :
    periodicFieldOfRows (fun j => u (j+t)) X =
      periodicFieldOfRows u (X + onAxis (t : ℝ)) := by
  have hFloor : ⌊(X + onAxis (t : ℝ)) 0⌋ = ⌊X 0⌋ + t := Int.floor_add_intCast (X 0) t
  have hAxis (s r : ℝ) : onAxis (s+r) = onAxis s + onAxis r := by
    ext i
    fin_cases i <;> simp [onAxis]
  rw [periodicFieldOfRows, periodicFieldOfRows, hFloor, Int.cast_add, hAxis, add_sub_add_right_eq_sub]

abbrev PeriodicFieldCoordinateIndex := ℕ × ℤ
abbrev PeriodicFieldWeakCode := HilbertFamilyCoordinateSpace PeriodicFieldCoordinateIndex
abbrev PeriodicFieldSample := Configuration × PeriodicFieldWeakCode

local instance periodicFieldCells_configurationTopology : TopologicalSpace Configuration := Configuration.vagueTopology

/-- Integer horizontal transport of the configuration and all recentered field cells. -/
def translatePeriodicFieldSample (t : ℤ) (z : PeriodicFieldSample) : PeriodicFieldSample :=
  (z.1.translate (t : ℝ), fun i => z.2 (i.1, i.2 + t))

theorem continuous_translatePeriodicFieldSample (t : ℤ) :
    Continuous (translatePeriodicFieldSample t) := by
  apply Continuous.prodMk
  · exact Configuration.continuous_translate_joint.comp (continuous_fst.prodMk continuous_const)
  · exact continuous_pi fun i => (continuous_apply (i.1, i.2 + t)).comp continuous_snd

theorem measurable_translatePeriodicFieldSample (t : ℤ) :
    Measurable (translatePeriodicFieldSample t) :=
  (continuous_translatePeriodicFieldSample t).measurable

@[simp]
theorem translatePeriodicFieldSample_zero (z : PeriodicFieldSample) :
    translatePeriodicFieldSample 0 z = z := by
  rcases z with ⟨γ, u⟩
  simp [translatePeriodicFieldSample, Configuration.translate_zero]

theorem translatePeriodicFieldSample_add (s t : ℤ) (z : PeriodicFieldSample) :
    translatePeriodicFieldSample s (translatePeriodicFieldSample t z) =
      translatePeriodicFieldSample (s + t) z := by
  refine Prod.ext ?_ ?_
  · simp only [translatePeriodicFieldSample, Int.cast_add, Configuration.translate_translate, add_comm]
  · funext i
    change z.2 (i.1, (i.2 + s) + t) = z.2 (i.1, i.2 + (s+t))
    rw [add_assoc]

/-- Decode a whole cutoff field from a configuration-field sample. Only its
countable code range will be charged by the compactness limit. -/
def periodicTruncatedFieldOfCode (k : ℕ) (p : PeriodicFieldSample × Plane) : Plane :=
  periodicFieldOfRows (fun j => hilbertWeakCoordinateDecode (p.1.2 (k,j))) p.2

theorem measurable_periodicTruncatedFieldOfCode (k : ℕ) :
    Measurable (periodicTruncatedFieldOfCode k) := by
  have hRow : Measurable (fun p : PeriodicFieldSample × Plane => fun j : ℤ =>
      (hilbertWeakCoordinateDecode (p.1.2 (k,j)) : PeriodicFieldCellL2)) :=
    Measurable.of_eval fun j => (measurable_hilbertWeakCoordinateDecode (H := PeriodicFieldCellL2)).comp
      ((measurable_pi_apply (k,j)).comp (measurable_snd.comp measurable_fst))
  exact measurable_periodicFieldOfRows.comp (hRow.prodMk measurable_snd)

theorem periodicTruncatedFieldOfCode_translate
    (k : ℕ) (t : ℤ) (z : PeriodicFieldSample) (X : Plane) :
    periodicTruncatedFieldOfCode k (translatePeriodicFieldSample t z, X) =
      periodicTruncatedFieldOfCode k (z, X + onAxis (t : ℝ)) :=
  periodicFieldOfRows_translate (fun j => hilbertWeakCoordinateDecode (z.2 (k,j))) t X

end

end SineBetaDLR

end
