module

public import SineBetaTailTriviality.LocalizedTranslation
public import Mathlib.Probability.Martingale.Convergence
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory MeasurableSpace Set
open scoped ENNReal Topology

namespace SineBetaTailTriviality

open SineBetaDLR

theorem regionSigma_mono {B D : Set ℝ} (hBD : B ⊆ D) : regionSigma B ≤ regionSigma D := by
  apply iSup_le
  intro U
  let V : {V : Set ℝ // MeasurableSet V ∧ Bornology.IsBounded V ∧ V ⊆ Dᶜᶜ} :=
    ⟨U.val, U.property.1, U.property.2.1,
      U.property.2.2.trans (by simpa only [compl_compl] using hBD)⟩
  exact le_iSup (fun V : {V : Set ℝ // MeasurableSet V ∧ Bornology.IsBounded V ∧ V ⊆ Dᶜᶜ} =>
    (inferInstance : MeasurableSpace ℝ≥0∞).comap (fun γ : Configuration => γ.measure V.val)) V

/-- The inside boxes used for the martingale in Proposition 3.2. -/
def configurationBox (n : ℕ) : Set ℝ := Icc (-(n : ℝ)) n

theorem measurableSet_configurationBox (n : ℕ) : MeasurableSet (configurationBox n) :=
  measurableSet_Icc

theorem configurationBox_mono : Monotone configurationBox := by
  intro n m h
  exact Icc_subset_Icc (neg_le_neg (Nat.cast_le.mpr h)) (Nat.cast_le.mpr h)

theorem exists_subset_configurationBox {B : Set ℝ} (hB : Bornology.IsBounded B) :
    ∃ n, B ⊆ configurationBox n := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hB
  obtain ⟨n, hn⟩ := exists_nat_gt C
  refine ⟨n, fun x hx => abs_le.mp ?_⟩
  simpa only [Real.norm_eq_abs] using (hC x hx).trans hn.le

/-- The increasing inside filtration in v1 (22). -/
noncomputable def insideFiltration : Filtration ℕ Configuration.instMeasurableSpace where
  seq n := regionSigma (configurationBox n)
  mono' := fun _ _ h => regionSigma_mono (configurationBox_mono h)
  le' := fun n => exteriorSigma_le (configurationBox n)ᶜ

theorem iSup_insideFiltration :
    (⨆ n, insideFiltration n) = Configuration.instMeasurableSpace := by
  apply le_antisymm (iSup_le insideFiltration.le)
  change Configuration.instMeasurableSpace ≤ ⨆ n, regionSigma (configurationBox n)
  rw [Configuration.measurableSpace_eq_comap_rationalIntervalCounts]
  let : MeasurableSpace Configuration := ⨆ n, regionSigma (configurationBox n)
  apply Measurable.comap_le
  apply measurable_pi_iff.mpr
  intro p
  let B := Icc (p.1 : ℝ) (p.2 : ℝ)
  obtain ⟨n, hn⟩ := exists_subset_configurationBox (B := B) (Metric.isBounded_Icc _ _)
  have hB : MeasurableSet B := measurableSet_Icc
  let D : {D : Set ℝ // MeasurableSet D ∧ Bornology.IsBounded D ∧
      D ⊆ (configurationBox n)ᶜᶜ} :=
    ⟨B, hB, Metric.isBounded_Icc _ _, by simpa only [compl_compl] using hn⟩
  have hEval : @Measurable Configuration ℝ≥0∞ (regionSigma (configurationBox n)) _
      (fun γ => γ.measure B) :=
    (comap_measurable (fun γ : Configuration => γ.measure D.val)).mono
      (le_iSup (fun V : {V : Set ℝ // MeasurableSet V ∧ Bornology.IsBounded V ∧
        V ⊆ (configurationBox n)ᶜᶜ} =>
        (inferInstance : MeasurableSpace ℝ≥0∞).comap (fun γ : Configuration => γ.measure V.val)) D)
      le_rfl
  exact (Nat.measurable_floor.comp hEval.ennreal_toReal).mono (le_iSup (fun n => regionSigma (configurationBox n)) n) le_rfl

theorem eq_of_region_measurable_of_restrict_eq {B : Set ℝ} (hB : MeasurableSet B)
    {f : Configuration → ℝ} (hf : @Measurable Configuration ℝ (regionSigma B) _ f)
    {γ η : Configuration} (h : γ.restrict B hB = η.restrict B hB) : f γ = f η := by
  rw [regionSigma_eq_comap hB] at hf
  obtain ⟨D, _, hD⟩ := measurableSet_comap.mp (hf (measurableSet_singleton (f η)))
  have hη : η ∈ (fun γ : Configuration => γ.restrict B hB) ⁻¹' D := hD.symm ▸ rfl
  have hγ : γ ∈ (fun γ : Configuration => γ.restrict B hB) ⁻¹' D := by
    change η.restrict B hB ∈ D at hη
    change γ.restrict B hB ∈ D
    rwa [h]
  rw [hD] at hγ
  exact hγ

/-- The bounded raw versions in equation (22), expressed by measurability in the
inside fields and convergence of the L¹ distance. -/
theorem tail_local_approximation (P : PointProcess) {A : Set Configuration} (hA : MeasurableSet A) :
    ∃ f : ℕ → Configuration → ℝ,
      (∀ n, @Measurable Configuration ℝ (insideFiltration n) _ (f n)) ∧
      (∀ n γ, f n γ ∈ Icc (0 : ℝ) 1) ∧
      Tendsto (fun n => ∫⁻ γ, ‖f n γ - A.indicator (fun _ => (1 : ℝ)) γ‖ₑ
        ∂(P : Measure Configuration)) atTop (𝓝 0) := by
  let μ := (P : Measure Configuration)
  let h := A.indicator (fun _ => (1 : ℝ))
  have hh : Measurable h := measurable_const.indicator hA
  have hh₀ (γ : Configuration) : 0 ≤ h γ := indicator_nonneg (fun _ _ => zero_le_one) _
  have hh₁ (γ : Configuration) : h γ ≤ 1 := indicator_le_self' (fun _ _ => zero_le_one) _
  have hInt : Integrable h μ := (integrable_const (1 : ℝ)).indicator hA
  let f : ℕ → Configuration → ℝ := fun n γ => min 1 (max 0 (μ[h | insideFiltration n] γ))
  have hfm (n : ℕ) : @Measurable Configuration ℝ (insideFiltration n) _ (f n) :=
    measurable_const.min (measurable_const.max stronglyMeasurable_condExp.measurable)
  refine ⟨f, hfm, fun n γ => ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩, ?_⟩
  have heq (n : ℕ) : f n =ᵐ[μ] μ[h | insideFiltration n] := by
    have hlo := condExp_nonneg (m := insideFiltration n) (ae_of_all μ hh₀)
    have hhi : μ[h | insideFiltration n] ≤ᵐ[μ] fun _ => (1 : ℝ) := by
      simpa only [condExp_const (insideFiltration.le n)] using
        (condExp_mono (m := insideFiltration n) hInt (integrable_const (1 : ℝ)) (ae_of_all μ hh₁))
    filter_upwards [hlo, hhi] with γ h0 h1
    exact (min_eq_right ((max_eq_right h0).symm ▸ h1)).trans (max_eq_right h0)
  have hs := hInt.tendsto_eLpNorm_condExp (ℱ := insideFiltration)
    (by rw [iSup_insideFiltration]; exact hh.stronglyMeasurable)
  refine hs.congr' (Eventually.of_forall fun n => ?_)
  rw [eLpNorm_congr_ae ((heq n).symm.sub (EventuallyEq.rfl : h =ᵐ[μ] h)),
    eLpNorm_one_eq_lintegral_enorm
      (((hfm n).mono (insideFiltration.le n) le_rfl).sub hh).aestronglyMeasurable]
  rfl

end SineBetaTailTriviality

end
