module

public import SineBetaDLR.FiniteCutoffComparison
public import SineBetaDLR.TruncationComparisonLimit
public import SineBetaDLR.ProcessEnergySemantics

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaDLR

noncomputable section

/-- Raising the cutoff in a compatible field costs at most (4η) per unit
length. The bound also covers infinite energies at the smaller cutoff. -/
theorem DivergenceCompatible.cutoffEnergy_le_add {q α η : ℝ}
    {γ : Configuration} {E : Plane → Plane} (hD : DivergenceCompatible γ E)
    (hL : LocallyLq q E) (hq : 1 ≤ q) (hq₂ : q < 2) (hα : 0 < α) (hαη : α < η) :
    cutoffEnergy γ E η ≤ cutoffEnergy γ E α + ((4 * η : ℝ) : EReal) := by
  by_cases hf : cutoffEnergy γ E α = ⊤
  · rw [hf, EReal.top_add_coe]
    exact le_top
  apply cutoffEnergy_le_add_of_raw_truncation_comparison hα hαη (lt_top_iff_ne_top.mpr hf)
  · exact tendsto_symmetricCountDensity_of_cutoffEnergy_lt_top hq hq₂ hα hL hD
      (lt_top_iff_ne_top.mpr hf)
  · exact fun r _ => raw_truncation_comparison hα hαη hq hq₂ hL hD
      (lt_top_iff_ne_top.mpr hf) r

theorem DivergenceCompatible.planarCutoffComparison {q : ℝ}
    {γ : Configuration} {E : Plane → Plane} (hD : DivergenceCompatible γ E)
    (hL : LocallyLq q E) (hq : 1 ≤ q) (hq₂ : q < 2) :
    PlanarCutoffComparison γ E 4 := by
  intro α η hα hαη hη1 hf
  exact cutoffEnergy_le_sqrt_add_of_raw_truncation_comparison hα hαη hη1 hf
    (tendsto_symmetricCountDensity_of_cutoffEnergy_lt_top hq hq₂ hα hL hD hf)
    (fun r _ => raw_truncation_comparison hα hαη hq hq₂ hL hD hf r)

theorem DivergenceCompatible.tendsto_cutoffEnergy {q : ℝ}
    {γ : Configuration} {E : Plane → Plane} (hD : DivergenceCompatible γ E)
    (hL : LocallyLq q E) (hq : 1 ≤ q) (hq₂ : q < 2) :
    Tendsto (cutoffEnergy γ E) (𝓝[>] (0 : ℝ))
      (𝓝 (liminf (cutoffEnergy γ E) (𝓝[>] (0 : ℝ)))) :=
  (hD.planarCutoffComparison hL hq hq₂).tendsto_liminf (tendsto_sqrt_error_zero 4)

theorem ge_electricCutoffLowerBound_of_isFieldEnergy {q : ℝ}
    {γ : Configuration} {E : Plane → Plane} {e : EReal}
    (hq : 1 ≤ q) (hq₂ : q < 2) (hL : LocallyLq q E)
    (hD : DivergenceCompatible γ E) (he : IsFieldEnergy γ E e) :
    (electricCutoffLowerBound 4 : EReal) ≤ e :=
  he.ge_electricCutoffLowerBound (hD.planarCutoffComparison hL hq hq₂)

theorem pointEnergy_ge_electricCutoffLowerBound {q : ℝ} (hq : 1 ≤ q) (hq₂ : q < 2)
    (γ : Configuration) :
    (electricCutoffLowerBound 4 : EReal) ≤ pointEnergy q γ :=
  pointEnergy_ge_of_planarCutoffComparison q γ 4
    (fun _ hL hD => hD.planarCutoffComparison hL hq hq₂)

theorem processEnergy_gt_bot_of_exponent {q : ℝ} (hq : 1 ≤ q) (hq₂ : q < 2)
    (P : PointProcess) :
    ⊥ < processEnergy q P :=
  processEnergy_gt_bot q P _ (pointEnergy_ge_electricCutoffLowerBound hq hq₂)

theorem exists_real_fieldEnergy_of_pointEnergy_lt_top {q : ℝ}
    (hq : 1 ≤ q) (hq₂ : q < 2) (γ : Configuration) (hf : pointEnergy q γ < ⊤) :
    ∃ E : Plane → Plane, ∃ e : ℝ,
      LocallyLq q E ∧ DivergenceCompatible γ E ∧ IsFieldEnergy γ E (e : EReal) :=
  exists_real_isFieldEnergy_of_pointEnergy_lt_top q γ 4
    (fun _ hL hD => hD.planarCutoffComparison hL hq hq₂) hf

end

end SineBetaDLR

end
