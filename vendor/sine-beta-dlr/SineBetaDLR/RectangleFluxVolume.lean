module

public import SineBetaDLR.RectangleFlux
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace SineBetaDLR.RectangleFlux
noncomputable section

private def coordinateBox (a b c d : ℝ) : Set Plane :=
  {X | X 0 ∈ Icc a b ∧ X 1 ∈ Icc c d}

private theorem volume_coordinateBox (a b c d : ℝ) :
    volume (coordinateBox a b c d) = ENNReal.ofReal (b-a) * ENNReal.ofReal (d-c) := by
  have hp : MeasurePreserving (fun X : Plane => (X 0, X 1)) := by
    convert (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2)) using 1
    rfl
  have hm : MeasurableSet (Icc a b ×ˢ Icc c d) := measurableSet_Icc.prod measurableSet_Icc
  have he : coordinateBox a b c d = (fun X : Plane => (X 0, X 1)) ⁻¹' (Icc a b ×ˢ Icc c d) := rfl
  rw [he, hp.measure_preimage hm.nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Icc, Real.volume_Icc]

/-- The two unit-width boundary columns have planar area at most `8T`.
No assumption on a field or on stationarity is needed. -/
theorem volume_horizontalRegion_le (L : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    volume (horizontalRegion L T) ≤ ENNReal.ofReal (8*T) := by
  have hsub : horizontalRegion L T ⊆
      coordinateBox (-L-1) (-L) (-(2*T)) (2*T) ∪
        coordinateBox L (L+1) (-(2*T)) (2*T) := by
    intro X hX
    obtain ⟨hlo, hhi, hy⟩ := hX
    have hy' := abs_le.mp hy
    by_cases hx : 0 ≤ X 0
    · apply Or.inr
      change X 0 ∈ Icc L (L+1) ∧ X 1 ∈ Icc (-(2*T)) (2*T)
      rw [abs_of_nonneg hx] at hlo hhi
      exact ⟨⟨hlo,hhi⟩,hy'⟩
    · apply Or.inl
      change X 0 ∈ Icc (-L-1) (-L) ∧ X 1 ∈ Icc (-(2*T)) (2*T)
      rw [abs_of_neg (lt_of_not_ge hx)] at hlo hhi
      exact ⟨⟨by linarith,by linarith⟩,hy'⟩
  apply (measure_mono hsub).trans (measure_union_le _ _ |>.trans ?_)
  rw [volume_coordinateBox, volume_coordinateBox]
  have hwidth : -L - (-L-1) = 1 := by ring
  have hwidth' : L+1-L = 1 := by ring
  have hheight : 2*T - -(2*T) = 4*T := by ring
  rw [hwidth,hwidth',hheight,ENNReal.ofReal_one,one_mul,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith

/-- The two vertical bands have planar area at most `4(L+1)T`.
The bound permits `L=0` and `T=0`. -/
theorem volume_verticalRegion_le {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) :
    volume (verticalRegion L T) ≤ ENNReal.ofReal (4*(L+1)*T) := by
  have hsub : verticalRegion L T ⊆
      coordinateBox (-(L+1)) (L+1) (-(2*T)) (-T) ∪
        coordinateBox (-(L+1)) (L+1) T (2*T) := by
    intro X hX
    obtain ⟨hx,hlo,hhi⟩ := hX
    have hx' := abs_le.mp hx
    by_cases hy : 0 ≤ X 1
    · apply Or.inr
      change X 0 ∈ Icc (-(L+1)) (L+1) ∧ X 1 ∈ Icc T (2*T)
      rw [abs_of_nonneg hy] at hlo hhi
      exact ⟨hx',⟨hlo,hhi⟩⟩
    · apply Or.inl
      change X 0 ∈ Icc (-(L+1)) (L+1) ∧ X 1 ∈ Icc (-(2*T)) (-T)
      rw [abs_of_neg (lt_of_not_ge hy)] at hlo hhi
      exact ⟨hx',⟨by linarith,by linarith⟩⟩
  apply (measure_mono hsub).trans (measure_union_le _ _ |>.trans ?_)
  rw [volume_coordinateBox, volume_coordinateBox]
  have hwidth : L+1 - -(L+1) = 2*(L+1) := by ring
  have hh : -T - -(2*T) = T := by ring
  have hh' : 2*T-T = T := by ring
  rw [hwidth,hh,hh',← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith

end
end SineBetaDLR.RectangleFlux

end
