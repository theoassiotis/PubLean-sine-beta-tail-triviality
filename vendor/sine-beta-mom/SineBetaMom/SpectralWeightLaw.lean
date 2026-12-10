module

public import CBetaE.DirichletIntegral
public import SineBetaMom.Ensembles
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace SineBetaMom

/-- The first n weights of a probability distribution on n+1 labelled
points. The last weight is eliminated in the Lebesgue coordinates. -/
abbrev SpectralWeightCoordinates (n : ℕ) := Fin n → ℝ

abbrev spectralSimplex (n : ℕ) : Set (SpectralWeightCoordinates n) :=
  CBetaE.positiveSimplex n 1

/-- Restore the eliminated final weight. -/
noncomputable def spectralWeights {n : ℕ} (x : SpectralWeightCoordinates n) : Fin (n + 1) → ℝ :=
  Fin.snoc x (1 - ∑ i, x i)

@[simp] theorem spectralWeights_castSucc {n : ℕ} (x : SpectralWeightCoordinates n) (i : Fin n) :
    spectralWeights x i.castSucc = x i := Fin.snoc_castSucc _ _ i

@[simp] theorem spectralWeights_last {n : ℕ} (x : SpectralWeightCoordinates n) :
    spectralWeights x (Fin.last n) = 1 - ∑ i, x i := Fin.snoc_last _ _

theorem spectralWeights_sum {n : ℕ} (x : SpectralWeightCoordinates n) :
    ∑ i, spectralWeights x i = 1 := by
  rw [Fin.sum_univ_castSucc, spectralWeights_last]
  simp

theorem spectralWeights_pos_iff {n : ℕ} (x : SpectralWeightCoordinates n) :
    (∀ i, 0 < spectralWeights x i) ↔ x ∈ spectralSimplex n := by
  change (∀ i, 0 < spectralWeights x i) ↔ (∀ i, 0 < x i) ∧ ∑ i, x i < 1
  rw [Fin.forall_fin_succ', spectralWeights_last, sub_pos]
  simp

theorem isOpen_spectralSimplex (n : ℕ) : IsOpen (spectralSimplex n) :=
  CBetaE.isOpen_positiveSimplex n 1

theorem measurableSet_spectralSimplex (n : ℕ) : MeasurableSet (spectralSimplex n) :=
  (isOpen_spectralSimplex n).measurableSet

theorem measurable_spectralWeights (n : ℕ) :
    Measurable (spectralWeights (n := n)) := by
  apply Measurable.of_eval
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [spectralWeights_last]
    exact measurable_const.sub (Finset.measurable_sum _ fun _ _ => measurable_pi_apply _)
  · simpa only [spectralWeights_castSucc] using
      (measurable_pi_apply j : Measurable (fun x : SpectralWeightCoordinates n => x j))

/-- The unnormalised symmetric Dirichlet factor for n+1 weights. -/
noncomputable def spectralWeightPower (a : ℝ) {n : ℕ} (x : SpectralWeightCoordinates n) : ℝ :=
  ∏ i, spectralWeights x i ^ (a - 1)

theorem measurable_spectralWeightPower (a : ℝ) (n : ℕ) :
    Measurable (spectralWeightPower a (n := n)) := by
  unfold spectralWeightPower
  apply Finset.measurable_prod
  intro i _
  have hEval := (measurable_spectralWeights n).eval (a := i)
  fun_prop

@[simp] theorem spectralWeightPower_one {n : ℕ} (x : SpectralWeightCoordinates n) :
    spectralWeightPower 1 x = 1 := by simp [spectralWeightPower]

theorem spectralWeightPower_pos {a : ℝ} {n : ℕ} {x : SpectralWeightCoordinates n}
    (hx : x ∈ spectralSimplex n) : 0 < spectralWeightPower a x :=
  Finset.prod_pos fun i _ => Real.rpow_pos_of_pos ((spectralWeights_pos_iff x).mpr hx i) _

/-- Dirichlet mass in free Lebesgue coordinates, with no surface measure
factor. The rank is n+1, including the eliminated final weight. -/
noncomputable def spectralWeightZ (a : ℝ) (n : ℕ) : ℝ :=
  Real.Gamma a ^ (n + 1) / Real.Gamma ((n + 1 : ℕ) * a)

theorem spectralWeightZ_pos {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 < spectralWeightZ a n := by
  apply div_pos (pow_pos (Real.Gamma_pos_of_pos ha) _)
  exact Real.Gamma_pos_of_pos (mul_pos (by positivity) ha)

/-- The Dirichlet integral at the symmetric parameter, converted
from its split free-coordinate kernel to the spectral weight product. -/
theorem lintegral_spectralWeightPower {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (∫⁻ x in spectralSimplex n, ENNReal.ofReal (spectralWeightPower a x)) =
      ENNReal.ofReal (spectralWeightZ a n) := by
  have hPower (x : SpectralWeightCoordinates n) :
      ENNReal.ofReal (spectralWeightPower a x) =
        CBetaE.simplexPowerKernel (fun _ : Fin n => a) a 1 x := by
    rw [spectralWeightPower, Fin.prod_univ_castSucc, CBetaE.simplexPowerKernel,
      spectralWeights_last]
    simp
  simp_rw [hPower]
  have hSum : (∑ _ : Fin n, a) + a = (n + 1 : ℕ) * a := by
    simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_succ, add_mul]
  rw [CBetaE.lintegral_dirichlet_simplex n (fun _ : Fin n => a) (fun _ => ha) a ha 1 (by norm_num),
    Real.one_rpow, one_mul, hSum, spectralWeightZ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← pow_succ]

/-- Dirichlet probability law on the n free coordinates. -/
noncomputable def spectralWeightLaw (a : ℝ) (n : ℕ) : Measure (SpectralWeightCoordinates n) :=
  (volume.restrict (spectralSimplex n)).withDensity
    (fun x => ENNReal.ofReal (spectralWeightPower a x / spectralWeightZ a n))

theorem spectralWeightLaw_isProbabilityMeasure {a : ℝ} (ha : 0 < a) (n : ℕ) :
    IsProbabilityMeasure (spectralWeightLaw a n) := by
  refine ⟨?_⟩
  rw [spectralWeightLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hZ := spectralWeightZ_pos ha n
  have hScale (x : SpectralWeightCoordinates n) :
      ENNReal.ofReal (spectralWeightPower a x / spectralWeightZ a n) =
        (ENNReal.ofReal (spectralWeightZ a n))⁻¹ * ENNReal.ofReal (spectralWeightPower a x) := by
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le), ENNReal.ofReal_inv_of_pos hZ]
  simp_rw [hScale]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hZ).ne'),
    lintegral_spectralWeightPower ha,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hZ).ne' ENNReal.ofReal_ne_top]

theorem spectralWeightLaw_ae_spectralSimplex (a : ℝ) (n : ℕ) :
    ∀ᵐ x ∂spectralWeightLaw a n, x ∈ spectralSimplex n :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem (measurableSet_spectralSimplex n))

/-- Closed free-coordinate simplex. Its boundary has zero Lebesgue mass. -/
def spectralClosedSimplex (n : ℕ) : Set (SpectralWeightCoordinates n) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

theorem volume_spectralCoordinate_linearLevel_eq_zero {n : ℕ} (L : (Fin n → ℝ) →ₗ[ℝ] ℝ)
    (hL : L ≠ 0) (a : ℝ) : volume {x | L x = a} = 0 := by
  let E : Set (Fin n → ℝ) := {x | L x = a}
  change volume E = 0
  by_cases hE : E.Nonempty
  · obtain ⟨x, hx⟩ := hE
    have he : E = (fun y => y + -x) ⁻¹' (L.ker : Set (Fin n → ℝ)) := by
      ext y
      change L y = a ↔ L (y + -x) = 0
      change L x = a at hx
      rw [map_add, map_neg, hx, add_neg_eq_zero]
    rw [he, measure_preimage_add_right]
    exact Measure.addHaar_submodule volume L.ker (fun h => hL (LinearMap.ker_eq_top.mp h))
  · rw [Set.not_nonempty_iff_eq_empty.mp hE, measure_empty]

theorem volume_spectralSimplex_boundary_eq_zero (n : ℕ) :
    volume (spectralClosedSimplex n \ spectralSimplex n) = 0 := by
  have hZeroCoordinate (i : Fin n) : volume {x : Fin n → ℝ | x i = 0} = 0 := by
    rw [volume_pi]
    exact Measure.pi_hyperplane (fun _ : Fin n => (volume : Measure ℝ)) i 0
  have hSum : volume {x : Fin n → ℝ | ∑ i, x i = 1} = 0 := by
    cases n with
    | zero => simp
    | succ n =>
      let L : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ := ∑ i, LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) i
      have hApply (x : Fin (n + 1) → ℝ) : L x = ∑ i, x i := by simp [L]
      have hNonzero : L ≠ 0 := by
        intro h
        have hEval := LinearMap.congr_fun h (fun _ => (1 : ℝ))
        rw [hApply] at hEval
        simp at hEval
        exact (show 0 < (n : ℝ) + 1 by positivity).ne' hEval
      simpa only [hApply] using volume_spectralCoordinate_linearLevel_eq_zero L hNonzero 1
  have hBoundary : spectralClosedSimplex n \ spectralSimplex n ⊆
      (⋃ i : Fin n, {x : Fin n → ℝ | x i = 0}) ∪ {x : Fin n → ℝ | ∑ i, x i = 1} := by
    rintro x ⟨⟨hNonneg, hTotal⟩, hNot⟩
    by_contra hx
    apply hNot
    have hNo := not_or.mp hx
    exact ⟨fun i => lt_of_le_of_ne (hNonneg i) (fun h => hNo.1 (Set.mem_iUnion.mpr ⟨i, h.symm⟩)),
      lt_of_le_of_ne hTotal hNo.2⟩
  exact measure_mono_null hBoundary
    (measure_union_null (measure_iUnion_null hZeroCoordinate) hSum)

theorem volume_restrict_spectralClosedSimplex_eq (n : ℕ) :
    (volume : Measure (SpectralWeightCoordinates n)).restrict (spectralClosedSimplex n) =
      volume.restrict (spectralSimplex n) := by
  apply Measure.restrict_congr_set
  have hSub : spectralSimplex n ⊆ spectralClosedSimplex n :=
    fun _ hx => ⟨fun i => (hx.1 i).le, hx.2.le⟩
  rw [ae_eq_set]
  exact ⟨volume_spectralSimplex_boundary_eq_zero n, by
    rw [Set.sdiff_eq_empty.mpr hSub, measure_empty]⟩

end SineBetaMom

end
