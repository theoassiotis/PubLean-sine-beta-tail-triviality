module

public import CollisionNoncollision.SectorEnergy
public import CollisionNoncollision.GlobalNoncollision
public import SineBetaDLR.BinomialLaw

/-! Absolute continuity of the labelled sectors implies simplicity under the
initial law. This is a law-null statement, not a capacity-null statement. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal

noncomputable section

private def initialNullWindow (r : ℝ) (hr : 0 < r) : SineBetaDLR.Window where
  carrier := window r
  measurable := measurableSet_window r
  bounded := Metric.isBounded_Ioo _ _
  volume_pos := by simp only [window, Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)

/-- Diffuse independent coordinates avoid all pairs of equal labels; restriction
to a bounded window and its normalization preserve this null-set statement.
The empty tuple is included. -/
theorem ae_windowVolume_injective (r : ℝ) (hr : 0 < r) (n : ℕ) :
    ∀ᵐ x ∂windowVolume r n, Function.Injective x := by
  let Λ := initialNullWindow r hr
  have h := SineBetaDLR.ae_independentCoordinates_injective n
    (SineBetaDLR.uniformOn Λ.carrier)
  have he : SineBetaDLR.independentCoordinates n (SineBetaDLR.uniformOn Λ.carrier) =
      ((volume Λ.carrier)⁻¹ ^ n) • windowVolume r n := by
    change Measure.pi (fun _ : Fin n => SineBetaDLR.uniformOn Λ.carrier) =
      ((volume Λ.carrier)⁻¹ ^ n) •
        (Measure.pi (fun _ : Fin n => (volume : Measure ℝ))).restrict
          (univ.pi fun _ => Λ.carrier)
    rw [Measure.restrict_pi_pi]
    apply Measure.pi_eq
    intro A hA
    rw [Measure.smul_apply, Measure.pi_pi]
    simp only [SineBetaDLR.uniformOn, Measure.smul_apply, smul_eq_mul,
      Finset.prod_mul_distrib]
    simp
  rw [he, Measure.ae_ennreal_smul_measure_iff] at h
  · exact h
  · exact pow_ne_zero _ (ENNReal.inv_ne_zero.mpr Λ.bounded.measure_lt_top.ne)

/-- Every absolutely continuous labelled sector is almost surely collision-free,
including sectors with fewer than two labels. -/
theorem IsSectorDensity.ae_not_collision {μ : Law} {r : ℝ} (hr : 0 < r)
    {n : ℕ} {p : Density n} (hp : IsSectorDensity μ r n p) :
    ∀ᵐ η ∂exteriorLaw μ r,
      ∀ᵐ ξ ∂(insideGivenOutside μ r η).restrict (insideSector r n), ξ ∉ collision := by
  filter_upwards [hp.2] with η hη
  rw [hη.2.2.2]
  apply Measure.ae_smul_measure
  apply (ae_map_iff (SineBetaDLR.Configuration.measurable_ofTuple n).aemeasurable
    measurableSet_collision.compl).mpr
  have htuple := (withDensity_absolutelyContinuous (windowVolume r n)
    (fun x => (p (η, x) : ℝ≥0∞))).ae_le (ae_windowVolume_injective r hr n)
  filter_upwards [htuple] with x hx
  rintro ⟨y, hy⟩
  exact (by norm_num : ¬ (2 : ℝ≥0∞) ≤ 1)
    (hy.trans (SineBetaDLR.ofTuple_simple_of_injective x hx y))

/-- Sector absolute continuity makes the actual interior configuration simple
for almost every exterior, with its full conditional law. -/
theorem SectorRegularity.ae_insideGivenOutside_not_collision {μ : Law} {p : SectorDensities}
    (hreg : SectorRegularity μ p) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ η ∂exteriorLaw μ r, ∀ᵐ ξ ∂insideGivenOutside μ r η, ξ ∉ collision := by
  have hs := ae_all_iff.mpr fun n => (hreg r hr n).ae_not_collision hr
  filter_upwards [hs, insideGivenOutside_ae_inside μ r] with η hη hinside
  have hu := (ae_restrict_iUnion_iff (insideSector r)
    (fun ξ => ξ ∉ collision)).mpr hη
  rw [iUnion_insideSector, Measure.restrict_eq_self_of_ae_mem hinside] at hu
  exact hu

/-- The paper's open-window interior is almost surely simple under the initial
law; this uses its canonical split disintegration. -/
theorem SectorRegularity.ae_interior_not_collision {μ : Law} {p : SectorDensities}
    (hreg : SectorRegularity μ p) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ θ ∂(μ : Measure Configuration), interior r θ ∉ collision := by
  have hj : ∀ᵐ q ∂((exteriorLaw μ r) ⊗ₘ insideGivenOutside μ r), q.2 ∉ collision :=
    Measure.ae_compProd_of_ae_ae (measurable_snd measurableSet_collision.compl)
      (hreg.ae_insideGivenOutside_not_collision hr)
  rw [← splitLaw_eq_compProd] at hj
  exact ae_of_ae_map (measurable_split r).aemeasurable hj

/-- Assumption 1.3(1) alone forces the collision set to have zero initial-law
mass. It does not force its capacity to vanish. -/
theorem collision_measure_eq_zero_of_sectorRegularity {μ : Law} {p : SectorDensities}
    (hreg : SectorRegularity μ p) : (μ : Measure Configuration) collision = 0 := by
  have h := ae_all_iff.mpr fun n : ℕ => hreg.ae_interior_not_collision
    (show (0 : ℝ) < (n : ℝ) + 1 by positivity)
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [h] with θ hθ
  rintro ⟨x, hx⟩
  obtain ⟨n, hn⟩ := exists_nat_gt |x|
  have hxin : x ∈ window ((n : ℝ) + 1) := by
    have hh := abs_lt.mp hn
    exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
  apply hθ n
  refine ⟨x, ?_⟩
  change 2 ≤ θ.measure.restrict (window ((n : ℝ) + 1)) {x}
  rwa [Measure.restrict_apply (measurableSet_singleton x),
    inter_eq_left.mpr (singleton_subset_iff.mpr hxin)]

theorem collision_measure_eq_zero_of_assumption13 {μ : Law} (hμ : Assumption13 μ) :
    (μ : Measure Configuration) collision = 0 := by
  obtain ⟨p, hp, _⟩ := hμ
  exact collision_measure_eq_zero_of_sectorRegularity hp

theorem collision_measure_eq_zero_of_assumption11 {μ : Law} (hμ : Assumption11 μ) :
    (μ : Measure Configuration) collision = 0 :=
  le_antisymm ((measure_le_capacity μ collision).trans_eq (collision_capacity_eq_zero hμ)) bot_le

end
end CollisionNoncollision
