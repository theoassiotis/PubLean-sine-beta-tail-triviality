module

public import SineBetaDLR.ReplacementMoments
public import SineBetaDLR.CircularLift

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaDLR
noncomputable section

/-- Restrict the periodic configuration to its centered cell and shift that
cell by `+N/2` into the uncentered circular interval. -/
def circularCenteredToUncentered (N : ℕ) (γ : Configuration) : Configuration :=
  (γ.restrict (circularCell N) measurableSet_Ico).translate (-(N : ℝ) / 2)

theorem measurable_circularCenteredToUncentered (N : ℕ) :
    Measurable (circularCenteredToUncentered N) :=
  (Configuration.measurable_translate _).comp (Configuration.measurable_restrict measurableSet_Ico)

theorem periodicGibbsConfigurationLaw_eq_periodic_restrict_shift (β : ℝ) (N : ℕ) (hN : 0 < N) :
    periodicGibbsConfigurationLaw β N =
      (periodicCircularLaw β N hN).map (circularCenteredToUncentered N) := by
  rw [periodicGibbsConfigurationLaw_eq_translated_circular β N hN,
    ← periodicCircularLaw_restrict_cell β N hN]
  exact Measure.map_map (Configuration.measurable_translate _)
    (Configuration.measurable_restrict measurableSet_Ico)

/-- The closed local window remains strictly inside the centered half-open
cell, so restriction and shifting preserve its count exactly, including atoms
at either endpoint of the local window. -/
theorem count_circularCenteredToUncentered (N : ℕ) {r : ℝ} (hrN : r < (N : ℝ) / 2)
    (γ : Configuration) :
    (circularCenteredToUncentered N γ).count (Icc ((N : ℝ) / 2 - r) ((N : ℝ) / 2 + r)) =
      γ.count (Icc (-r) r) := by
  have hf : Measurable (fun x : ℝ => x - (-(N : ℝ) / 2)) := measurable_id.sub_const _
  have hpre : (fun x : ℝ => x - (-(N : ℝ) / 2)) ⁻¹'
      Icc ((N : ℝ) / 2 - r) ((N : ℝ) / 2 + r) = Icc (-r) r := by
    ext x
    change ((N : ℝ) / 2 - r ≤ x - (-(N : ℝ) / 2) ∧
      x - (-(N : ℝ) / 2) ≤ (N : ℝ) / 2 + r) ↔ (-r ≤ x ∧ x ≤ r)
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hsub : Icc (-r) r ⊆ circularCell N := by
    intro x hx
    change -(N : ℝ) / 2 ≤ x ∧ x < (N : ℝ) / 2
    constructor <;> linarith [hx.1, hx.2]
  unfold Configuration.count
  change ⌊(((γ.measure.restrict (circularCell N)).map (fun x : ℝ => x - (-(N : ℝ) / 2)))
    (Icc ((N : ℝ) / 2 - r) ((N : ℝ) / 2 + r))).toReal⌋₊ = _
  rw [Measure.map_apply hf measurableSet_Icc, Measure.restrict_apply (hf measurableSet_Icc),
    hpre, inter_eq_left.mpr hsub]

/-- The circular arc variance estimate transports exactly to a centered local
window in the stationary periodic extension. -/
theorem periodicCircularProcess_count_discrepancy_secondMoment_le
    {β C : ℝ} (hβ : 0 < β)
    (hVar : ∀ N : ℕ, 0 < N → ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ N →
      (∫⁻ γ : Configuration, ENNReal.ofReal (((γ.count (Icc a b) : ℝ) - (b - a)) ^ 2)
        ∂periodicGibbsConfigurationLaw β N) ≤ ENNReal.ofReal (C * (b - a)))
    (N : ℕ) (hN : 0 < N) {r : ℝ} (hr : 0 ≤ r) (hrN : r < (N : ℝ) / 2) :
    (∫⁻ γ : Configuration, ENNReal.ofReal (((γ.count (Icc (-r) r) : ℝ) - 2 * r) ^ 2)
      ∂(periodicCircularProcess β hβ N hN : Measure Configuration)) ≤ ENNReal.ofReal (2 * C * r) := by
  have ha : 0 ≤ (N : ℝ) / 2 - r := by linarith
  have hab : (N : ℝ) / 2 - r ≤ (N : ℝ) / 2 + r := by linarith
  have hb : (N : ℝ) / 2 + r ≤ N := by linarith
  have hv := hVar N hN _ _ ha hab hb
  have hm : Measurable (fun γ : Configuration => ENNReal.ofReal
      (((γ.count (Icc ((N : ℝ) / 2 - r) ((N : ℝ) / 2 + r)) : ℝ) -
        (((N : ℝ) / 2 + r) - ((N : ℝ) / 2 - r))) ^ 2)) :=
    ((((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
      (Configuration.measurable_count measurableSet_Icc)).sub_const _).pow_const 2).ennreal_ofReal
  rw [periodicGibbsConfigurationLaw_eq_periodic_restrict_shift β N hN,
    lintegral_map hm (measurable_circularCenteredToUncentered N)] at hv
  simp only [count_circularCenteredToUncentered N hrN] at hv
  have hlength : (N : ℝ) / 2 + r - ((N : ℝ) / 2 - r) = 2 * r := by ring
  simpa only [periodicCircularProcess, ProbabilityMeasure.coe_mk, hlength,
    mul_left_comm C 2 r, mul_assoc] using hv

theorem periodicCircularProcess_count_secondMoment_le {β C : ℝ} (hβ : 0 < β) (hC : 0 ≤ C)
    (hVar : ∀ N : ℕ, 0 < N → ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ N →
      (∫⁻ γ : Configuration, ENNReal.ofReal (((γ.count (Icc a b) : ℝ) - (b - a)) ^ 2)
        ∂periodicGibbsConfigurationLaw β N) ≤ ENNReal.ofReal (C * (b - a)))
    (N : ℕ) (hN : 0 < N) {r : ℝ} (hr : 0 ≤ r) (hrN : r < (N : ℝ) / 2) :
    (∫⁻ γ : Configuration, ENNReal.ofReal ((γ.count (Icc (-r) r) : ℝ) ^ 2)
      ∂(periodicCircularProcess β hβ N hN : Measure Configuration)) ≤
        ENNReal.ofReal (4 * C * r + 8 * r ^ 2) := by
  let P := periodicCircularProcess β hβ N hN
  have hm : Measurable (fun γ : Configuration =>
      ENNReal.ofReal (((γ.count (Icc (-r) r) : ℝ) - 2 * r) ^ 2)) :=
    ((((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
      (Configuration.measurable_count measurableSet_Icc)).sub_const _).pow_const 2).ennreal_ofReal
  calc
    _ ≤ ∫⁻ γ : Configuration,
        2 * ENNReal.ofReal (((γ.count (Icc (-r) r) : ℝ) - 2 * r) ^ 2) +
          ENNReal.ofReal (8 * r ^ 2) ∂(P : Measure Configuration) := by
      apply lintegral_mono
      intro γ
      dsimp only
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      nlinarith [sq_nonneg ((γ.count (Icc (-r) r) : ℝ) - 4 * r)]
    _ = 2 * (∫⁻ γ : Configuration, ENNReal.ofReal (((γ.count (Icc (-r) r) : ℝ) - 2 * r) ^ 2)
        ∂(P : Measure Configuration)) + ENNReal.ofReal (8 * r ^ 2) := by
      have htwo : Measurable (fun γ : Configuration => (2 : ℝ≥0∞) * ENNReal.ofReal
          (((γ.count (Icc (-r) r) : ℝ) - 2 * r) ^ 2)) := measurable_const.mul hm
      rw [lintegral_add_left htwo, lintegral_const_mul _ hm]
      simp
    _ ≤ 2 * ENNReal.ofReal (2 * C * r) + ENNReal.ofReal (8 * r ^ 2) := by
      gcongr
      exact periodicCircularProcess_count_discrepancy_secondMoment_le hβ hVar N hN hr hrN
    _ = _ := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

/-- The uniform local square-count bound required by the Palm UI step. -/
theorem LinearCircularArcCountBound.eventually_periodic_square_count_bound {β : ℝ}
    (hVar : LinearCircularArcCountBound β) (hβ : 0 < β) {r : ℝ} (hr : 0 ≤ r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      (∫⁻ γ : Configuration, ENNReal.ofReal ((γ.count (Icc (-r) r) : ℝ) ^ 2)
        ∂(periodicCircularProcess β hβ (n + 1) (Nat.succ_pos n) : Measure Configuration)) ≤ ENNReal.ofReal K := by
  obtain ⟨C, hC, hbound⟩ := hVar
  refine ⟨4 * C * r + 8 * r ^ 2, by positivity, ?_⟩
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_gt_atTop (2 * r))] with n hn
  apply periodicCircularProcess_count_secondMoment_le hβ hC hbound (n + 1) (Nat.succ_pos n) hr
  push_cast
  linarith

end
end SineBetaDLR

end
