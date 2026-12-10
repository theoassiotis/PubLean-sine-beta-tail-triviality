module

public import SineBetaMom.KNChart
public import SineBetaMom.SpectralWeightGammaLaw
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

@[expose] public section

open MeasureTheory Set

namespace SineBetaMom

private theorem volume_preserving_curry_real (ι κ : Type*) [Fintype ι] [Fintype κ] :
    MeasurePreserving (MeasurableEquiv.curry ι κ ℝ) := by
  let e := MeasurableEquiv.curry ι κ ℝ
  apply (MeasurePreserving.symm (e := e.symm))
  refine ⟨e.symm.measurable, ?_⟩
  rw [volume_pi (α := fun _ : ι × κ => ℝ)]
  apply Eq.symm
  apply Measure.pi_eq
  intro s hs
  let t (i : ι) := univ.pi (fun j : κ => s (i,j))
  have hPre : e.symm ⁻¹' univ.pi s = univ.pi t := by
    ext f
    simp only [mem_preimage, mem_univ_pi, e, MeasurableEquiv.coe_curry_symm, t]
    exact ⟨fun h i j => h (i,j),fun h ij => h ij.1 ij.2⟩
  rw [MeasurableEquiv.map_apply, hPre, volume_pi_pi]
  simp only [t, volume_pi_pi, Fintype.prod_prod_type]

noncomputable def physicalUncurry (n : ℕ) :
    KNChart n ≃ᵐ (Fin (n+1) → Fin 2 → ℝ) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin (n+1) × Fin 2 => ℝ) (knMomentEquiv n)).trans
    (MeasurableEquiv.curry (Fin (n+1)) (Fin 2) ℝ)

/-- Repack the ambient real coordinates as the angle tuple and raw weights. -/
noncomputable def knPhysicalCoordinateEquiv (n : ℕ) :
    KNChart n ≃ᵐ (Angles (n+1) × (Fin (n+1) → ℝ)) :=
  (physicalUncurry n).trans <|
    (MeasurableEquiv.arrowCongr' (Equiv.refl _) (@MeasurableEquiv.finTwoArrow ℝ _)).trans <|
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin (n+1))).trans MeasurableEquiv.prodComm

@[simp] theorem knPhysicalCoordinateEquiv_apply {n : ℕ} (x : KNChart n) :
    knPhysicalCoordinateEquiv n x = (knChartAngle x, knChartWeight x) := by
  simp [knPhysicalCoordinateEquiv, physicalUncurry, MeasurableEquiv.arrowCongr',
    MeasurableEquiv.arrowProdEquivProdArrow, MeasurableEquiv.finTwoArrow,
    MeasurableEquiv.piFinTwo, MeasurableEquiv.prodComm, MeasurableEquiv.coe_piCongrLeft,
    MeasurableEquiv.coe_curry, Equiv.arrowCongr', Equiv.arrowCongr, Equiv.piCongrLeft,
    Equiv.piCongrLeft', Equiv.arrowProdEquivProdArrow, Equiv.prodComm]
  exact ⟨rfl, rfl⟩

theorem volume_preserving_knPhysicalCoordinateEquiv (n : ℕ) :
    MeasurePreserving (knPhysicalCoordinateEquiv n) := by
  have h0 : MeasurePreserving (physicalUncurry n) :=
    (volume_preserving_curry_real _ _).comp
      (volume_measurePreserving_piCongrLeft (fun _ => ℝ) (knMomentEquiv n))
  have h1 := volume_preserving_arrowCongr' (Equiv.refl (Fin (n+1))) (@MeasurableEquiv.finTwoArrow ℝ _)
    (volume_preserving_finTwoArrow ℝ)
  exact (Measure.measurePreserving_swap (μ := (volume : Measure (Fin (n+1) → ℝ)))
    (ν := (volume : Measure (Fin (n+1) → ℝ)))).comp
      ((volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin (n+1))).comp (h1.comp h0))

noncomputable def complexDiskCoordinates (n : ℕ) :
    ((Fin n × Fin 2) → ℝ) ≃ᵐ (Fin n → ℂ) :=
  (MeasurableEquiv.curry (Fin n) (Fin 2) ℝ).trans
    (MeasurableEquiv.arrowCongr' (Equiv.refl _) Complex.measurableEquivPi.symm)

private theorem volume_preserving_complexDiskCoordinates (n : ℕ) :
    MeasurePreserving (complexDiskCoordinates n) :=
  (volume_preserving_arrowCongr' (Equiv.refl (Fin n)) Complex.measurableEquivPi.symm
    Complex.volume_preserving_equiv_pi.symm).comp (volume_preserving_curry_real _ _)

/-- Repack the coefficient coordinates as mass, disk coefficients, and a
terminal angle. Lebesgue measure on each real pair is planar Lebesgue measure. -/
noncomputable def knCoefficientCoordinateEquiv (n : ℕ) :
    KNChart n ≃ᵐ SpectralGammaTarget n :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : KNChartIndex n => ℝ)).trans <|
    (MeasurableEquiv.funUnique Unit ℝ).prodCongr <|
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : (Fin n × Fin 2) ⊕ Unit => ℝ)).trans <|
        (complexDiskCoordinates n).prodCongr (MeasurableEquiv.funUnique Unit ℝ)

theorem volume_preserving_knCoefficientCoordinateEquiv (n : ℕ) :
    MeasurePreserving (knCoefficientCoordinateEquiv n) := by
  have hP := (volume_preserving_complexDiskCoordinates n).prod (volume_preserving_funUnique Unit ℝ)
  exact ((volume_preserving_funUnique Unit ℝ).prod
    (hP.comp (volume_measurePreserving_sumPiEquivProdPi (fun _ : (Fin n × Fin 2) ⊕ Unit => ℝ)))).comp
      (volume_measurePreserving_sumPiEquivProdPi (fun _ : KNChartIndex n => ℝ))

theorem knCoefficientCoordinateEquiv_apply {n : ℕ} (x : KNChart n) :
    knCoefficientCoordinateEquiv n x =
      (x (knMassIndex n), (fun j : Fin n => knChartCoefficient x j.val), x (knTerminalIndex n)) := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · funext j
      change (knCoefficientCoordinateEquiv n x).2.1 j = knChartCoefficient x j.val
      rw [knChartCoefficient_disk]
      change (x (knDiskIndex j 0) : ℂ) + (x (knDiskIndex j 1) : ℂ) * Complex.I = _
      rw [mul_comm]
    · rfl

end SineBetaMom

end
