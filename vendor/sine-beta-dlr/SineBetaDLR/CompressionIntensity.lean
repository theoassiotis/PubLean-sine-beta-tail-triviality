module

public import SineBetaDLR.CompressionDLR
public import SineBetaDLR.Intensity

@[expose] public section

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators Topology

namespace SineBetaDLR
noncomputable section

/-- Translating the compressed process corresponds to translating by `m*t`
before compression. -/
theorem Configuration.compress_translate {m : ℕ} (hm : 0 < m)
    (γ : Configuration) (t : ℝ) :
    (γ.compress m hm).translate t = (γ.translate ((m : ℝ)*t)).compress m hm := by
  apply Configuration.ext_measure
  have hf : Measurable (fun x : ℝ => integerCompressionFactor m*x) := measurable_id.const_mul _
  change (γ.measure.map (fun x => integerCompressionFactor m*x)).map (fun x => x-t) =
    (γ.measure.map (fun x => x-(m : ℝ)*t)).map (fun x => integerCompressionFactor m*x)
  have hg : Measurable (fun x : ℝ => x-t) := measurable_id.sub_const _
  have hg' : Measurable (fun x : ℝ => x-(m : ℝ)*t) := measurable_id.sub_const _
  rw [Measure.map_map hg hf, Measure.map_map hf hg']
  congr 1
  funext x
  change integerCompressionFactor m*x-t = integerCompressionFactor m*(x-(m : ℝ)*t)
  rw [mul_sub, integerCompressionFactor_mul_expand hm]

/-- Integer compression preserves stationarity. -/
theorem IsStationary.compress {P : PointProcess} (hP : IsStationary P)
    {m : ℕ} (hm : 0 < m) : IsStationary (compressProcess hm P) := by
  intro t
  change ((P : Measure Configuration).map (Configuration.compress m hm)).map
      (Configuration.translate t) = (P : Measure Configuration).map (Configuration.compress m hm)
  rw [Measure.map_map (Configuration.measurable_translate t) (Configuration.measurable_compress hm)]
  have he : (Configuration.translate t) ∘ (Configuration.compress m hm) =
      (Configuration.compress m hm) ∘ (Configuration.translate ((m : ℝ)*t)) :=
    funext (fun γ => Configuration.compress_translate hm γ t)
  rw [he, ← Measure.map_map (Configuration.measurable_compress hm)
    (Configuration.measurable_translate _), hP]

/-- The intensity measure is pushed forward by the same spatial compression. -/
theorem intensityMeasure_compress {m : ℕ} (hm : 0 < m) (P : PointProcess) :
    intensityMeasure (compressProcess hm P) =
      (intensityMeasure P).map (fun x : ℝ => integerCompressionFactor m*x) := by
  rw [intensityMeasure, compressProcess_toMeasure,
    Measure.bind_map (Configuration.measurable_compress hm).aemeasurable
      Configuration.measurable_measure.aemeasurable, intensityMeasure,
    Measure.map_bind (g := fun x : ℝ => integerCompressionFactor m*x)
      Configuration.measurable_measure.aemeasurable (measurable_id.const_mul _).aemeasurable]
  rfl

private theorem bounded_preimage_compress {m : ℕ} (hm : 0 < m) {B : Set ℝ}
    (hb : Bornology.IsBounded B) :
    Bornology.IsBounded ((fun x : ℝ => integerCompressionFactor m*x) ⁻¹' B) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hb
  refine isBounded_iff_forall_norm_le.mpr ⟨C/integerCompressionFactor m, fun x hx => ?_⟩
  apply (le_div_iff₀ (integerCompressionFactor_pos hm)).mpr
  simpa only [norm_mul, Real.norm_eq_abs, abs_of_pos (integerCompressionFactor_pos hm), mul_comm]
    using hC (integerCompressionFactor m*x) hx

/-- A process of unit intensity acquires intensity `m` under `Comp_m`.
The assertion holds on every bounded Borel set and requires no stationarity. -/
theorem UnitIntensity.lintegral_compress {P : PointProcess} (hP : UnitIntensity P)
    {m : ℕ} (hm : 0 < m) {B : Set ℝ} (hB : MeasurableSet B)
    (hb : Bornology.IsBounded B) :
    (∫⁻ γ, γ.measure B ∂(compressProcess hm P : Measure Configuration)) =
      (m : ℝ≥0∞)*volume B := by
  change (∫⁻ γ, γ.measure B ∂(P : Measure Configuration).map
      (Configuration.compressionEquiv hm)) = _
  rw [lintegral_map_equiv]
  have hf : Measurable (fun x : ℝ => integerCompressionFactor m*x) := measurable_id.const_mul _
  have he : (fun γ : Configuration => ((Configuration.compressionEquiv hm) γ).measure B) =
      (fun γ => γ.measure ((fun x : ℝ => integerCompressionFactor m*x) ⁻¹' B)) := by
    funext γ
    exact Measure.map_apply hf hB
  rw [he, hP _ (hB.preimage hf) (bounded_preimage_compress hm hb)]
  have hv := congrArg (fun μ : Measure ℝ => μ B)
    (Real.map_volume_mul_left (integerCompressionFactor_pos hm).ne')
  rw [Measure.map_apply hf hB, Measure.smul_apply, smul_eq_mul] at hv
  simpa only [integerCompressionFactor, inv_inv, abs_of_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ (m : ℝ)),
    ENNReal.ofReal_natCast] using hv

/-- Compression by an integer other than one violates the necessary
unit-intensity condition. -/
theorem UnitIntensity.not_unitIntensity_compress {P : PointProcess} (hP : UnitIntensity P)
    {m : ℕ} (hm : 0 < m) (hm1 : m ≠ 1) : ¬ UnitIntensity (compressProcess hm P) := by
  intro hQ
  have h := hP.lintegral_compress hm measurableSet_Icc (Metric.isBounded_Icc (0 : ℝ) 1)
  rw [hQ _ measurableSet_Icc (Metric.isBounded_Icc _ _), Real.volume_Icc] at h
  simp only [sub_zero, ENNReal.ofReal_one, mul_one] at h
  have hr := congrArg ENNReal.toReal h
  have hnat : (1 : ℕ) = m := by exact_mod_cast (by simpa using hr : (1 : ℝ) = (m : ℝ))
  exact hm1 hnat.symm

/-- Energy exclusion conditional on the still separate energy-to-intensity
implication. No such implication is asserted by this theorem. -/
theorem processEnergy_compress_eq_top_of_unitIntensity_transfer {q : ℝ}
    (htransfer : ∀ Q : PointProcess, IsStationary Q → processEnergy q Q < ⊤ → UnitIntensity Q)
    {P : PointProcess} (hS : IsStationary P) (hI : UnitIntensity P)
    {m : ℕ} (hm : 0 < m) (hm1 : m ≠ 1) :
    processEnergy q (compressProcess hm P) = ⊤ := by
  by_contra hne
  exact hI.not_unitIntensity_compress hm hm1
    (htransfer _ (hS.compress hm) (lt_top_iff_ne_top.mpr hne))

/-- The same exclusion with the explicit energy-to-linear-discrepancy
transfer as its only unproved analytic input. -/
theorem processEnergy_compress_eq_top_of_linearDiscrepancy_transfer {q : ℝ}
    (htransfer : ∀ Q : PointProcess, IsStationary Q → processEnergy q Q < ⊤ →
      LinearCountDiscrepancy Q)
    {P : PointProcess} (hS : IsStationary P) (hI : UnitIntensity P)
    {m : ℕ} (hm : 0 < m) (hm1 : m ≠ 1) :
    processEnergy q (compressProcess hm P) = ⊤ := by
  apply processEnergy_compress_eq_top_of_unitIntensity_transfer _ hS hI hm hm1
  intro Q hQ hE
  exact unitIntensity_of_stationary_linearCountDiscrepancy hQ (htransfer Q hQ hE)

/-- Section 9's stationary DLR examples and their conditional energy exclusion. -/
theorem CanonicalDLR.compress_stationary_nonfiniteEnergy {q β : ℝ}
    (htransfer : ∀ Q : PointProcess, IsStationary Q → processEnergy q Q < ⊤ → UnitIntensity Q)
    {P : PointProcess} (hP : CanonicalDLR β P) (hS : IsStationary P) (hI : UnitIntensity P)
    {m : ℕ} (hm : 0 < m) (hm1 : m ≠ 1) :
    IsStationary (compressProcess hm P) ∧ CanonicalDLR β (compressProcess hm P) ∧
      ¬ UnitIntensity (compressProcess hm P) ∧ processEnergy q (compressProcess hm P) = ⊤ :=
  ⟨hS.compress hm, hP.compress hm, hI.not_unitIntensity_compress hm hm1,
    processEnergy_compress_eq_top_of_unitIntensity_transfer htransfer hS hI hm hm1⟩

end
end SineBetaDLR
end
