module

public import CollisionNoncollision.SectorEnergy

/-! Domination of a single labelled sector by the full configuration form,
as used when passing from global approximants to §3.1. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

def sectorGlue {n : ℕ} (x : Configuration × Tuple n) : Configuration :=
  x.1.add (SineBetaDLR.Configuration.ofTuple x.2)

theorem measurable_sectorGlue (n : ℕ) : Measurable (sectorGlue (n := n)) :=
  SineBetaDLR.Configuration.measurable_add.comp
    (measurable_fst.prodMk ((SineBetaDLR.Configuration.measurable_ofTuple n).comp measurable_snd))

/-- The joint measure on the exterior and one labelled sector. The factor in
(1.9) is included so its pushforward is a submeasure of the original law. -/
def sectorMeasure (μ : Law) (r : ℝ) {n : ℕ} (p : Density n) :
    Measure (Configuration × Tuple n) :=
  (↑(n.factorial) : ℝ≥0∞)⁻¹ •
    ((exteriorLaw μ r).prod (windowVolume r n)).withDensity (fun x => (p x : ℝ≥0∞))

theorem lintegral_sectorMeasure {μ : Law} {r : ℝ} {n : ℕ} {p : Density n}
    (hp : Measurable p) {F : Configuration × Tuple n → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, F x ∂(sectorMeasure μ r p)) =
      ∫⁻ η, (↑(n.factorial) : ℝ≥0∞)⁻¹ *
        (∫⁻ x, (p (η, x) : ℝ≥0∞) * F (η, x) ∂(windowVolume r n)) ∂(exteriorLaw μ r) := by
  let : IsFiniteMeasure (exteriorLaw μ r) := by
    unfold exteriorLaw
    infer_instance
  let : SigmaFinite (windowVolume r n) := by
    unfold windowVolume
    infer_instance
  rw [sectorMeasure, lintegral_smul_measure,
    lintegral_withDensity_eq_lintegral_mul _ hp.coe_nnreal_ennreal hF,
    lintegral_prod _ (hp.coe_nnreal_ennreal.mul hF).aemeasurable, smul_eq_mul,
    lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (by exact_mod_cast Nat.factorial_ne_zero n))]
  rfl

theorem map_sectorMeasure_le {μ : Law} {r : ℝ} {p : SectorDensities}
    (hreg : ∀ n, IsSectorDensity μ r n (p r n)) (n : ℕ) :
    (sectorMeasure μ r (p r n)).map sectorGlue ≤ (μ : Measure Configuration) := by
  refine Measure.le_iff.mpr fun A hA => ?_
  have hF : Measurable (A.indicator (1 : Configuration → ℝ≥0∞)) := measurable_const.indicator hA
  rw [← lintegral_indicator_one hA, ← lintegral_indicator_one hA,
    lintegral_map hF (measurable_sectorGlue n)]
  have hS : Measurable (fun x : Configuration × Tuple n => A.indicator 1 (sectorGlue x)) :=
    hF.comp (measurable_sectorGlue n)
  rw [lintegral_sectorMeasure (hreg n).1 hS,
    lintegral_disintegrate_sectors hreg hF]
  apply lintegral_mono
  intro η
  exact ENNReal.le_tsum (f := fun m : ℕ => (↑(m.factorial) : ℝ≥0∞)⁻¹ *
    ∫⁻ x, (p r m (η, x) : ℝ≥0∞) * A.indicator 1 (sectorGlue (η, x)) ∂(windowVolume r m)) n

theorem lintegral_sectorMeasure_energy_le {μ : Law} {r : ℝ} {p : SectorDensities}
    (hr : 0 < r) (hreg : ∀ n, IsSectorDensity μ r n (p r n)) (n : ℕ)
    {f : Configuration → ℝ} (hf : IsLocalSmooth f) :
    (∫⁻ x, sectorEnergyDensity r f x ∂(sectorMeasure μ r (p r n))) ≤ preEnergy μ f := by
  rw [lintegral_sectorMeasure (hreg n).1 (measurable_sectorEnergyDensity hf hr n)]
  calc
    _ ≤ ∫⁻ θ, windowSquare r f θ ∂(μ : Measure Configuration) := by
      rw [lintegral_windowSquare_disintegrate hr hreg hf]
      apply lintegral_mono
      intro η
      exact ENNReal.le_tsum (f := fun m : ℕ => (↑(m.factorial) : ℝ≥0∞)⁻¹ *
        ∫⁻ x, (p r m (η, x) : ℝ≥0∞) * sectorEnergyDensity r f (η, x) ∂(windowVolume r m)) n
    _ ≤ preEnergy μ f := lintegral_mono (windowSquare_le_squareField hf hr)

theorem lintegral_sectorPartial_sq_le {μ : Law} {r : ℝ} {p : SectorDensities}
    (hr : 0 < r) (hreg : ∀ n, IsSectorDensity μ r n (p r n)) {n : ℕ} (i : Fin n)
    {f : Configuration → ℝ} (hf : IsLocalSmooth f) :
    (∫⁻ x, ‖sectorPartial r f i x‖ₑ ^ (2 : ℕ) ∂(sectorMeasure μ r (p r n))) ≤
      2 * preEnergy μ f := by
  calc
    _ ≤ ∫⁻ x, (2 : ℝ≥0∞) * sectorEnergyDensity r f x ∂(sectorMeasure μ r (p r n)) := by
      apply lintegral_mono
      intro x
      have hsum : (sectorPartial r f i x) ^ 2 ≤ ∑ j : Fin n, (sectorPartial r f j x) ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (sectorPartial r f j x)) (Finset.mem_univ i)
      change ‖sectorPartial r f i x‖ₑ ^ 2 ≤
        2 * ENNReal.ofReal (1 / 2 * ∑ j : Fin n, (sectorPartial r f j x) ^ 2)
      rw [Real.enorm_eq_ofReal_abs]
      rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num)]
      rw [show (2 : ℝ) * (1 / 2 * ∑ j : Fin n, (sectorPartial r f j x) ^ 2) =
        ∑ j : Fin n, (sectorPartial r f j x) ^ 2 by ring]
      rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      exact ENNReal.ofReal_le_ofReal hsum
    _ = 2 * (∫⁻ x, sectorEnergyDensity r f x ∂(sectorMeasure μ r (p r n))) :=
      lintegral_const_mul _ (measurable_sectorEnergyDensity hf hr n)
    _ ≤ _ := mul_le_mul_right (lintegral_sectorMeasure_energy_le hr hreg n hf) _

theorem ae_sector_of_ae_restrict {μ : Law} {r : ℝ} {p : SectorDensities}
    (hreg : ∀ n, IsSectorDensity μ r n (p r n)) (n : ℕ) {O : Set Configuration}
    (hO : MeasurableSet O) {P : Configuration → Prop} (hP : MeasurableSet {θ | P θ})
    (h : ∀ᵐ θ ∂((μ : Measure Configuration).restrict O), P θ) :
    ∀ᵐ x ∂((sectorMeasure μ r (p r n)).restrict (sectorGlue ⁻¹' O)), P (sectorGlue x) := by
  apply (ae_map_iff (measurable_sectorGlue n).aemeasurable hP).mp
  rw [← Measure.restrict_map (measurable_sectorGlue n) hO]
  exact ae_mono (Measure.restrict_mono Subset.rfl (map_sectorMeasure_le hreg n)) h

end

end CollisionNoncollision

end
