/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.TriangularArrayCoordinates
public import CBetaE.RightOrbitalArrayIntegral

/-! # Tonelli over all entries of a fixed-top triangular array -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Classical

namespace CBetaE
open CBetaE.Continuous

abbrev ArrayEdge := (m : ℕ) → (Fin m → ℝ) → (Fin (m + 1) → ℝ) → ℝ≥0∞

/-- The full-coordinate density, zero outside strict interlacing. No triangular
coordinate has been integrated out in this definition. -/
noncomputable def triangularArrayWeight (edge : ArrayEdge) :
    (m : ℕ) → (Fin m → ℝ) → (LowerArrayIndex m → ℝ) → ℝ≥0∞
  | 0, _, _ => 1
  | m + 1, z, x => if lowerArrayTop x ∈ interlacingBox z then
      triangularArrayWeight edge m (lowerArrayTop x) (lowerArrayTail x) * edge m (lowerArrayTop x) z
    else 0

noncomputable def iteratedArrayIntegral (edge : ArrayEdge) : (m : ℕ) → (Fin m → ℝ) → ℝ≥0∞
  | 0, _ => 1
  | m + 1, z => ∫⁻ y in interlacingBox z, iteratedArrayIntegral edge m y * edge m y z

theorem measurable_interlacingBox_pair (m : ℕ) :
    MeasurableSet {p : (Fin m → ℝ) × (Fin (m + 1) → ℝ) | p.1 ∈ interlacingBox p.2} := by
  change MeasurableSet {p : (Fin m → ℝ) × (Fin (m + 1) → ℝ) | ∀ i : Fin m, p.2 i.succ < p.1 i ∧ p.1 i < p.2 i.castSucc}
  simp only [Set.ofPred_forall, Set.ofPred_and]
  apply MeasurableSet.iInter
  intro i
  have hl : Measurable (fun p : (Fin m → ℝ) × (Fin (m + 1) → ℝ) => p.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have hu : Measurable (fun p : (Fin m → ℝ) × (Fin (m + 1) → ℝ) => p.2 i.succ) :=
    (measurable_pi_apply i.succ).comp measurable_snd
  have hv : Measurable (fun p : (Fin m → ℝ) × (Fin (m + 1) → ℝ) => p.2 i.castSucc) :=
    (measurable_pi_apply i.castSucc).comp measurable_snd
  exact (measurableSet_lt hu hl).inter (measurableSet_lt hl hv)

theorem measurable_triangularArrayWeight (edge : ArrayEdge)
    (he : ∀ m, Measurable (fun p : (Fin m → ℝ) × (Fin (m + 1) → ℝ) => edge m p.1 p.2))
    (m : ℕ) : Measurable (fun p : (Fin m → ℝ) × (LowerArrayIndex m → ℝ) =>
      triangularArrayWeight edge m p.1 p.2) := by
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    have htop : Measurable (fun p : (Fin (m + 1) → ℝ) × (LowerArrayIndex (m + 1) → ℝ) => lowerArrayTop p.2) := (measurable_lowerArrayTop m).comp measurable_snd
    have htail : Measurable (fun p : (Fin (m + 1) → ℝ) × (LowerArrayIndex (m + 1) → ℝ) => lowerArrayTail p.2) := (measurable_lowerArrayTail m).comp measurable_snd
    exact Measurable.ite ((measurable_interlacingBox_pair m).preimage (htop.prodMk measurable_fst))
      ((ih.comp (htop.prodMk htail)).mul ((he m).comp (htop.prodMk measurable_fst))) measurable_const

/-- Literal product Lebesgue integration equals the repeated orbital integrals.
This is the full-array Tonelli step, proved for every measurable edge kernel. -/
theorem lintegral_triangularArrayWeight (edge : ArrayEdge)
    (he : ∀ m, Measurable (fun p : (Fin m → ℝ) × (Fin (m + 1) → ℝ) => edge m p.1 p.2))
    (m : ℕ) (z : Fin m → ℝ) :
    (∫⁻ x : LowerArrayIndex m → ℝ, triangularArrayWeight edge m z x) = iteratedArrayIntegral edge m z := by
  induction m with
  | zero =>
    have : IsEmpty (LowerArrayIndex 0) := ⟨fun p => Fin.elim0 p.1⟩
    simp [triangularArrayWeight, iteratedArrayIntegral, volume_pi]
  | succ m ih =>
    have hw : Measurable (triangularArrayWeight edge (m + 1) z) :=
      (measurable_triangularArrayWeight edge he (m + 1)).comp (measurable_const.prodMk measurable_id)
    rw [lintegral_lowerArray _ hw]
    change (∫⁻ y : Fin m → ℝ, ∫⁻ t : LowerArrayIndex m → ℝ, _) = _
    simp only [triangularArrayWeight, lowerArrayTop_insert, lowerArrayTail_insert]
    rw [iteratedArrayIntegral, ← lintegral_indicator (isOpen_interlacingBox z).measurableSet]
    apply lintegral_congr
    intro y
    by_cases hy : y ∈ interlacingBox z
    · simp only [ite_eq_left hy, indicator_of_mem hy]
      have hwm : Measurable (triangularArrayWeight edge m y) :=
        (measurable_triangularArrayWeight edge he m).comp (measurable_const.prodMk measurable_id)
      rw [lintegral_mul_const _ hwm, ih y]
    · simp only [ite_eq_right hy, lintegral_zero, indicator_of_notMem hy]

noncomputable def leftArrayEdge (delta : ℝ) (hd : 0 < delta) : ArrayEdge :=
  fun _ y z => branchingDensity delta hd y z

noncomputable def rightArrayEdge (delta : ℝ) (hd : 0 < delta) : ArrayEdge :=
  fun _ y z => branchingDensity delta hd z (Continuous.edgeExtension y)

theorem measurable_leftArrayEdge (delta : ℝ) (hd : 0 < delta) (m : ℕ) :
    Measurable (fun p : (Fin m → ℝ) × (Fin (m + 1) → ℝ) => leftArrayEdge delta hd m p.1 p.2) :=
  Continuous.measurable_branchingDensity (n := m) delta hd

theorem measurable_rightArrayEdge (delta : ℝ) (hd : 0 < delta) (m : ℕ) :
    Measurable (fun p : (Fin m → ℝ) × (Fin (m + 1) → ℝ) => rightArrayEdge delta hd m p.1 p.2) := by
  simp only [rightArrayEdge]
  have hg : Measurable (fun p : (Fin m → ℝ) × (Fin (m + 1) → ℝ) =>
      (p.2, Continuous.edgeExtension p.1)) :=
    measurable_snd.prodMk ((Continuous.continuous_edgeExtension m).measurable.comp measurable_fst)
  exact (Continuous.measurable_branchingDensity (n := m + 1) delta hd).comp
    (f := fun p : (Fin m → ℝ) × (Fin (m + 1) → ℝ) => (p.2, Continuous.edgeExtension p.1)) hg

theorem iteratedArrayIntegral_left (delta : ℝ) (hd : 0 < delta) (m : ℕ) (z : Fin m → ℝ) :
    iteratedArrayIntegral (leftArrayEdge delta hd) m z = orbitalArrayIntegral delta hd m z := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [iteratedArrayIntegral, orbitalArrayIntegral, leftArrayEdge]
    congr 1
    funext y
    rw [ih y]

theorem iteratedArrayIntegral_right (delta : ℝ) (hd : 0 < delta) (m : ℕ) (z : Fin m → ℝ) :
    iteratedArrayIntegral (rightArrayEdge delta hd) m z = rightOrbitalArrayIntegral delta hd m z := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [iteratedArrayIntegral, rightOrbitalArrayIntegral, rightArrayEdge]
    congr 1
    funext y
    rw [ih y]

end CBetaE

end
