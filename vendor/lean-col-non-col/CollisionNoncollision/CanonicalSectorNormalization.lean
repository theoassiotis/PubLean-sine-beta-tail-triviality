module

public import CollisionNoncollision.Statements
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! The `n!` normalization between canonical labelled probability densities
and the paper's sector densities in (1.9). The canonical conditional identity
is an explicit input; no external Gibbs or DLR assertion is made. -/

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section

/-- Canonical labelled density times the paper's single factorial factor. -/
def factorialSectorDensity (n : ℕ) (q : Density n) : Density n :=
  fun x => (n.factorial : ℝ≥0) * q x

@[simp] theorem factorialSectorDensity_zero (q : Density 0) : factorialSectorDensity 0 q = q := by
  funext x
  simp [factorialSectorDensity]

/-- An exact canonical labelled-sector identity gives the exact sector-density
normalization in (1.9), preserving the sector's actual mass. This includes `n=0`. -/
theorem isSectorDensity_factorial_of_canonical
    {μ : Law} {r : ℝ} {n : ℕ} {q : Density n} (hqm : Measurable q)
    (hq : ∀ᵐ η ∂exteriorLaw μ r,
      Symmetric (fun x => q (η, x)) ∧
      ContinuousOn (fun x => q (η, x)) (Set.pi univ (fun _ : Fin n => Icc (-r) r)) ∧
      (insideGivenOutside μ r η).restrict (insideSector r n) =
        (((windowVolume r n).withDensity (fun x => (q (η, x) : ℝ≥0∞))).map
          SineBetaDLR.Configuration.ofTuple)) :
    IsSectorDensity μ r n (fun x => (n.factorial : ℝ≥0) * q x) := by
  refine ⟨measurable_const.mul hqm, ?_⟩
  filter_upwards [hq] with η hη
  have hηm : Measurable (fun x => q (η, x)) := hqm.comp (measurable_const.prodMk measurable_id)
  have hinc : windowTuples r n ⊆ Set.pi univ (fun _ : Fin n => Icc (-r) r) := by
    intro x hx i hi
    exact ⟨(hx i hi).1.le, (hx i hi).2.le⟩
  have hc : ContinuousOn (fun x => (n.factorial : ℝ≥0) * q (η, x))
      (Set.pi univ (fun _ : Fin n => Icc (-r) r)) := continuousOn_const.mul hη.2.1
  have hb : Bornology.IsBounded ((fun x => (n.factorial : ℝ≥0) * q (η, x)) '' windowTuples r n) :=
    ((isCompact_univ_pi fun _ : Fin n => isCompact_Icc).image_of_continuousOn hc).isBounded.subset
      (Set.image_mono hinc)
  refine ⟨?_, hb, (hc.mono hinc).lowerSemicontinuousOn, ?_⟩
  · intro σ x
    change (n.factorial : ℝ≥0) * q (η, x ∘ σ) = (n.factorial : ℝ≥0) * q (η, x)
    exact congrArg (fun v : ℝ≥0 => (n.factorial : ℝ≥0) * v) (hη.1 σ x)
  · rw [hη.2.2]
    let c : ℝ≥0∞ := (n.factorial : ℝ≥0∞)
    have hwd : (windowVolume r n).withDensity (fun x =>
        (((n.factorial : ℝ≥0) * q (η, x) : ℝ≥0) : ℝ≥0∞)) =
        c • (windowVolume r n).withDensity (fun x => (q (η, x) : ℝ≥0∞)) := by
      simp only [ENNReal.coe_mul, ENNReal.coe_natCast]
      exact withDensity_smul c hηm.coe_nnreal_ennreal
    rw [hwd, Measure.map_smul c (SineBetaDLR.Configuration.measurable_ofTuple n).aemeasurable,
      smul_smul]
    have hc0 : c ≠ 0 := by dsimp [c]; exact_mod_cast Nat.factorial_ne_zero n
    have hcfin : c ≠ ⊤ := by dsimp [c]; simp
    change _ = (c⁻¹ * c) • _
    rw [ENNReal.inv_mul_cancel hc0 hcfin, one_smul]

/-- Direct zero-particle check: the canonical density already is the paper's
density, since `0! = 1`; symmetry and continuity on its one-point tuple space
require no separate assumptions. -/
theorem isSectorDensity_zero_of_canonical {μ : Law} {r : ℝ} {q : Density 0}
    (hqm : Measurable q)
    (hq : ∀ᵐ η ∂exteriorLaw μ r,
      (insideGivenOutside μ r η).restrict (insideSector r 0) =
        (((windowVolume r 0).withDensity (fun x => (q (η, x) : ℝ≥0∞))).map
          SineBetaDLR.Configuration.ofTuple)) :
    IsSectorDensity μ r 0 q := by
  have ha : ∀ᵐ η ∂exteriorLaw μ r,
      Symmetric (fun x => q (η, x)) ∧
      ContinuousOn (fun x => q (η, x)) (Set.pi univ (fun _ : Fin 0 => Icc (-r) r)) ∧
      (insideGivenOutside μ r η).restrict (insideSector r 0) =
        (((windowVolume r 0).withDensity (fun x => (q (η, x) : ℝ≥0∞))).map
          SineBetaDLR.Configuration.ofTuple) := by
    filter_upwards [hq] with η hη
    have hc : Continuous (fun x : Tuple 0 => q (η, x)) :=
      continuous_of_const (fun x y => congrArg (fun z => q (η, z)) (Subsingleton.elim x y))
    refine ⟨?_, hc.continuousOn, hη⟩
    intro σ x
    congr 1
    ext i
    exact Fin.elim0 i
  simpa only [Nat.factorial_zero, Nat.cast_one, one_mul] using
    isSectorDensity_factorial_of_canonical hqm ha

end
end CollisionNoncollision
