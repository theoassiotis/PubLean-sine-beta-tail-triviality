module

public import SineBetaTailTriviality.LocalApproximation
public import SineBetaTailTriviality.EntropyControl
public import SineBetaTailTriviality.Statements
public import SineBetaDLR.VagueLocalConvergence
import Mathlib.Tactic

@[expose] public section

open Filter InformationTheory MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaTailTriviality

open SineBetaDLR

/-- The precise uniform entropy input in Proposition 2.3, with the paper's threshold. -/
def UniformLocalizedEntropyBound (P : PointProcess) : Prop :=
  ∀ a : ℝ, ∃ C : ℝ≥0∞, C < ⊤ ∧
    ∀ (R : ℝ) (hR : |a| < R), max 1 (2 * |a|) ≤ R →
      klDiv ((P : Measure Configuration).map (localizedShift R a hR)) P +
        klDiv ((P : Measure Configuration).map
          (localizedShift R (-a) ((abs_neg a).trans_lt hR))) P ≤ C

/-- Proposition 3.2 from stationarity and the entropy bound of Proposition 2.3.
The localized maps and approximation are those of equations (21)–(24). -/
theorem tailTranslationInvariant_of_uniformLocalizedEntropyBound
    {P : PointProcess} (hStationary : IsStationary P)
    (hEntropy : UniformLocalizedEntropyBound P) : TailTranslationInvariant P := by
  classical
  intro A hAtail a
  let μ := (P : Measure Configuration)
  let h := A.indicator (fun _ => (1 : ℝ))
  have hA : MeasurableSet A :=
    ((tailSigma_le_exterior (B := (∅ : Set ℝ)) Bornology.isBounded_empty).trans
      (exteriorSigma_le _)) _ hAtail
  have hh : Measurable h := measurable_const.indicator hA
  have hhb (γ : Configuration) : h γ ∈ Icc (0 : ℝ) 1 := by
    by_cases hγ : γ ∈ A <;> simp [h, hγ]
  obtain ⟨f, hflocal, hfb, hconverge⟩ := tail_local_approximation P hA
  obtain ⟨C, hC, hEnt⟩ := hEntropy a
  let R : ℕ → ℝ := fun n => max (max 1 (2 * |a|)) ((n : ℝ) + |a| + 1)
  have hR (n : ℕ) : |a| < R n := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    exact (by linarith only [hn] : |a| < (n : ℝ) + |a| + 1).trans_le (le_max_right _ _)
  let T : ℕ → Configuration → Configuration := fun n => localizedShift (R n) a (hR n)
  let ν : ℕ → Measure Configuration := fun n => μ.map (T n)
  have hTm (n : ℕ) : Measurable (T n) := measurable_localizedShift _ _ _
  let (n : ℕ) : IsFiniteMeasure (ν n) := μ.isFiniteMeasure_map (T n)
  have hν (n : ℕ) : klDiv (ν n) μ ≤ C := by
    have h := hEnt (R n) (hR n) (le_max_left _ _)
    exact le_self_add.trans h
  let g : ℕ → Configuration → ℝ≥0∞ := fun n γ => ‖f n γ - h γ‖ₑ
  have hf (n : ℕ) : Measurable (f n) := (hflocal n).mono (insideFiltration.le n) le_rfl
  have hg (n : ℕ) : Measurable (g n) := ((hf n).sub hh).enorm
  have hgb (n : ℕ) (γ : Configuration) : g n γ ≤ 1 := by
    have hr : |f n γ - h γ| ≤ 1 := abs_le.mpr
      ⟨by linarith only [(hfb n γ).1, (hhb γ).2],
        by linarith only [(hfb n γ).2, (hhb γ).1]⟩
    simpa [g, Real.enorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal hr
  have hChange := tendsto_lintegral_of_uniform_klDiv hC hν hg hgb hconverge
  let τ := translate a
  have hτm : Measurable τ := Configuration.measurable_translate (-a)
  have hτmap : μ.map τ = μ := hStationary (-a)
  have hfix (n : ℕ) (γ : Configuration) : h (T n γ) = h γ := by
    have heq : T n ⁻¹' A = A := localizedShift_preimage_tail hAtail (hR n)
    by_cases hγ : γ ∈ A
    · have hTγ : T n γ ∈ A := by
        change γ ∈ T n ⁻¹' A
        rwa [heq]
      simp [h, hγ, hTγ]
    · have hTγ : T n γ ∉ A := by
        change γ ∉ T n ⁻¹' A
        rwa [heq]
      simp [h, hγ, hTγ]
  have hagree (n : ℕ) (γ : Configuration) : f n (τ γ) = f n (T n γ) := by
    apply eq_of_region_measurable_of_restrict_eq (measurableSet_configurationBox n) (hflocal n)
    exact (restrict_localizedShift_eq_translate (hR n)
      ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)) γ).symm
  let d := fun γ => ‖h (τ γ) - h γ‖ₑ
  have hdm : Measurable d := ((hh.comp hτm).sub hh).enorm
  have hbound (n : ℕ) : (∫⁻ γ, d γ ∂μ) ≤ (∫⁻ γ, g n γ ∂μ) + ∫⁻ γ, g n γ ∂ν n := by
    have hp (γ : Configuration) : d γ ≤ g n (τ γ) + g n (T n γ) := by
      change ‖h (τ γ) - h γ‖ₑ ≤ _
      calc
        _ ≤ ‖h (τ γ) - f n (τ γ)‖ₑ + ‖f n (τ γ) - h γ‖ₑ := by
          simpa only [edist_eq_enorm_sub] using edist_triangle (h (τ γ)) (f n (τ γ)) (h γ)
        _ = _ := by
          change _ = ‖f n (τ γ) - h (τ γ)‖ₑ + ‖f n (T n γ) - h (T n γ)‖ₑ
          rw [← hagree n γ, hfix n γ, enorm_sub_rev (h (τ γ))]
    calc
      (∫⁻ γ, d γ ∂μ) ≤ ∫⁻ γ, g n (τ γ) + g n (T n γ) ∂μ := lintegral_mono hp
      _ = (∫⁻ γ, g n γ ∂μ) + ∫⁻ γ, g n γ ∂ν n := by
        have hm : Measurable (fun γ => g n (τ γ)) := (hg n).comp hτm
        have hmap₁ := lintegral_map (μ := μ) (hg n) hτm
        have hmap₂ := lintegral_map (μ := μ) (hg n) (hTm n)
        rw [lintegral_add_left hm, ← hmap₁, hτmap, ← hmap₂]
  have hsum : Tendsto (fun n => (∫⁻ γ, g n γ ∂μ) + ∫⁻ γ, g n γ ∂ν n) atTop (𝓝 0) := by
    simpa only [add_zero] using hconverge.add hChange
  have hd0 : (∫⁻ γ, d γ ∂μ) = 0 :=
    le_antisymm (ge_of_tendsto hsum (Eventually.of_forall hbound)) bot_le
  filter_upwards [(lintegral_eq_zero_iff hdm).1 hd0] with γ hγ
  have heq : h (τ γ) = h γ := sub_eq_zero.mp (enorm_eq_zero.mp hγ)
  apply propext
  by_cases hγA : γ ∈ A <;> by_cases hτγ : τ γ ∈ A <;>
    simp_all [h, τ, Set.mem_preimage]

/-- The exact target of Proposition 3.2 follows once Proposition 2.3 is
proved for the paper's Sineβ law. -/
theorem proposition_3_2_of_uniformLocalizedEntropyBound
    (hEntropy : ∀ (β : ℝ) (hβ : 0 < β), UniformLocalizedEntropyBound (sineBetaLaw β hβ)) :
    proposition_3_2 := by
  intro β hβ
  exact tailTranslationInvariant_of_uniformLocalizedEntropyBound
    ((isSineBeta_nativeHuaPickrell β hβ).isStationary hβ) (hEntropy β hβ)

end SineBetaTailTriviality

end
