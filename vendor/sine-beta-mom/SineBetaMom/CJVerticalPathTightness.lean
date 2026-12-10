module

public import SineBetaMom.CJVerticalPathKappa
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace SineBetaMom

theorem cjVertical_tail_bound_eq {R lam C : ℝ} (hR : 0 < R) :
    (ENNReal.ofReal (R ^ lam / Real.exp C))⁻¹ +
      (ENNReal.ofReal (R ^ lam / Real.exp C))⁻¹ =
      ENNReal.ofReal (2 * Real.exp C / R ^ lam) := by
  have hT : 0 < R ^ lam / Real.exp C := div_pos (Real.rpow_pos_of_pos hR _) (Real.exp_pos _)
  rw [← ENNReal.ofReal_inv_of_pos hT,
    ← ENNReal.ofReal_add (inv_nonneg.mpr hT.le) (inv_nonneg.mpr hT.le)]
  congr 1
  field_simp
  ring

/-- A bound uniform in rank implies tightness of the positive envelope constants.
This is stated as the exact probability-tail quantifier used for random variables
on possibly different finite-dimensional probability spaces. -/
theorem cjVertical_tightness_of_tail {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) (κ : ∀ n, Ω n → ℝ) {lam C : ℝ} (hlam : 0 < lam)
    (hTail : ∀ n R, 1 ≤ R → μ n {x | R < κ n x} ≤
      ENNReal.ofReal (2 * Real.exp C / R ^ lam)) :
    ∀ η : ℝ, 0 < η → ∃ R : ℝ, 1 ≤ R ∧ ∀ n, μ n {x | R < κ n x} ≤ ENNReal.ofReal η := by
  intro η hη
  have hLim : Tendsto (fun R : ℝ => 2 * Real.exp C / R ^ lam) atTop (𝓝 0) :=
    (tendsto_rpow_atTop hlam).const_div_atTop _
  have hh : ∀ᶠ R : ℝ in atTop, 2 * Real.exp C / R ^ lam < η :=
    hLim.eventually (eventually_lt_nhds hη)
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 hh
  refine ⟨max 1 R₀, le_max_left _ _, fun n => ?_⟩
  exact (hTail n _ (le_max_left _ _)).trans
    (ENNReal.ofReal_le_ofReal (hR₀ _ (le_max_right _ _)).le)

end SineBetaMom

end
