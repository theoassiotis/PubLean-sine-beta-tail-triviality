module

public import SineBetaMom.SpectralWeightLaw
public import SineBetaMom.SpectralMeasureDeterminant
public import SineBetaMom.FiniteLaws
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace SineBetaMom

/-- Rank n+1 spectral coordinates, with labelled angles and n free weights. -/
abbrev SpectralCoordinates (n : ℕ) := Angles (n + 1) × SpectralWeightCoordinates n

noncomputable def spectralCoordinateVolume (n : ℕ) : Measure (SpectralCoordinates n) :=
  (anglesVolume (n + 1)).prod (volume.restrict (spectralSimplex n))

/-- The independent circular and symmetric Dirichlet laws in normalized
spectral coordinates of Killip–Nenciu, Proposition 4.2. -/
noncomputable def spectralCoordinateLaw (β : ℝ) (n : ℕ) : Measure (SpectralCoordinates n) :=
  (circularLaw β (n + 1)).prod (spectralWeightLaw (β / 2) n)

theorem spectralCoordinateLaw_isProbabilityMeasure {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    IsProbabilityMeasure (spectralCoordinateLaw β n) := by
  have := circularLaw_isProbabilityMeasure hβ.le (n + 1)
  have := spectralWeightLaw_isProbabilityMeasure (half_pos hβ) n
  unfold spectralCoordinateLaw
  infer_instance

noncomputable def spectralCoordinateZ (β : ℝ) (n : ℕ) : ℝ :=
  circularZ β (n + 1) * spectralWeightZ (β / 2) n

theorem spectralCoordinateZ_pos {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    0 < spectralCoordinateZ β n :=
  mul_pos (circularZ_pos hβ.le (n + 1)) (spectralWeightZ_pos (half_pos hβ) n)

noncomputable def spectralCoordinateWeight (β : ℝ) {n : ℕ} (p : SpectralCoordinates n) : ℝ :=
  circularWeight β p.1 * spectralWeightPower (β / 2) p.2

theorem measurable_spectralCoordinateWeight {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) :
    Measurable (spectralCoordinateWeight β (n := n)) :=
  ((continuous_circularWeight hβ (n + 1)).measurable.comp measurable_fst).mul
    ((measurable_spectralWeightPower (β / 2) n).comp measurable_snd)

/-- The density (4.3) before applying its common scalar or normalizing. -/
noncomputable def spectralCoordinateUnnormalized (β : ℝ) (n : ℕ) : Measure (SpectralCoordinates n) :=
  (spectralCoordinateVolume n).withDensity
    (fun p => ENNReal.ofReal (spectralCoordinateWeight β p))

theorem spectralCoordinateLaw_eq_withDensity {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    spectralCoordinateLaw β n = (spectralCoordinateVolume n).withDensity
      (fun p => ENNReal.ofReal (spectralCoordinateWeight β p / spectralCoordinateZ β n)) := by
  have hC := circularZ_pos hβ.le (n + 1)
  have hCircle : Measurable (fun θ : Angles (n + 1) =>
      ENNReal.ofReal (circularWeight β θ / circularZ β (n + 1))) :=
    ((continuous_circularWeight hβ.le (n + 1)).measurable.div_const _).ennreal_ofReal
  have hDirichlet : Measurable (fun x : SpectralWeightCoordinates n =>
      ENNReal.ofReal (spectralWeightPower (β / 2) x / spectralWeightZ (β / 2) n)) :=
    ((measurable_spectralWeightPower (β / 2) n).div_const _).ennreal_ofReal
  rw [spectralCoordinateLaw, circularLaw, spectralWeightLaw, prod_withDensity hCircle hDirichlet,
    spectralCoordinateVolume]
  congr 1
  funext p
  rw [← ENNReal.ofReal_mul (div_nonneg (circularWeight_nonneg β p.1) hC.le),
    spectralCoordinateWeight, spectralCoordinateZ, div_mul_div_comm]

theorem spectralCoordinateLaw_eq_inv_smul {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    spectralCoordinateLaw β n =
      (ENNReal.ofReal (spectralCoordinateZ β n))⁻¹ • spectralCoordinateUnnormalized β n := by
  have hZ := spectralCoordinateZ_pos hβ n
  rw [spectralCoordinateLaw_eq_withDensity hβ, spectralCoordinateUnnormalized,
    ← withDensity_smul _ (measurable_spectralCoordinateWeight hβ.le n).ennreal_ofReal]
  congr 1
  funext p
  rw [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul,
    ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le), ENNReal.ofReal_inv_of_pos hZ]

theorem spectralCoordinateUnnormalized_eq_smul {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    spectralCoordinateUnnormalized β n =
      ENNReal.ofReal (spectralCoordinateZ β n) • spectralCoordinateLaw β n := by
  rw [spectralCoordinateLaw_eq_inv_smul hβ, smul_smul, ENNReal.mul_inv_cancel
    (ENNReal.ofReal_pos.mpr (spectralCoordinateZ_pos hβ n)).ne' ENNReal.ofReal_ne_top, one_smul]

/-- Distinct angles have full measure in each finite radian chart. -/
theorem ae_anglesVolume_distinct (N : ℕ) :
    ∀ᵐ θ ∂anglesVolume N, Function.Injective θ := by
  have hAC : anglesVolume N ≪ (volume : Measure (Angles N)) := by
    rw [anglesVolume_eq_restrict]
    exact Measure.restrict_le_self.absolutelyContinuous
  apply hAC.ae_le
  change ∀ᵐ θ ∂(volume : Measure (Angles N)), ∀ i j : Fin N, θ i = θ j → i = j
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  by_cases hij : i = j
  · exact Eventually.of_forall fun _ _ => hij
  · let L : (Fin N → ℝ) →ₗ[ℝ] ℝ :=
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i -
        LinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) j
    have hL (θ : Angles N) : L θ = θ i - θ j := by simp [L]
    have hNonzero : L ≠ 0 := by
      classical
      intro h
      let θ (k : Fin N) : ℝ := if k = i then 1 else 0
      have he := LinearMap.congr_fun h θ
      rw [hL] at he
      simp [θ, Ne.symm hij] at he
    have hNull : volume {θ : Angles N | θ i = θ j} = 0 := by
      simpa only [hL, sub_eq_zero] using volume_spectralCoordinate_linearLevel_eq_zero L hNonzero 0
    have hAE : ∀ᵐ θ ∂(volume : Measure (Angles N)), θ i ≠ θ j := by
      rw [ae_iff]
      simpa using hNull
    exact hAE.mono fun _ hh he => (hh he).elim

private theorem ae_spectralCoordinateSupport (n : ℕ) :
    ∀ᵐ p ∂spectralCoordinateVolume n,
      (∀ i, p.1 i ∈ angleInterval) ∧ Function.Injective p.1 ∧ (∀ i, 0 < spectralWeights p.2 i) := by
  have hAngle : ∀ᵐ θ ∂anglesVolume (n + 1), ∀ i, θ i ∈ angleInterval := by
    rw [anglesVolume_eq_restrict]
    have hChart := ae_restrict_mem (μ := (volume : Measure (Angles (n + 1))))
      (MeasurableSet.univ_pi fun _ : Fin (n + 1) => measurableSet_Ico (a := -Real.pi) (b := Real.pi))
    exact hChart.mono fun θ hθ i => hθ i (mem_univ i)
  have hA := Measure.quasiMeasurePreserving_fst (μ := anglesVolume (n + 1))
    (ν := volume.restrict (spectralSimplex n))
  have hB := Measure.quasiMeasurePreserving_snd (μ := anglesVolume (n + 1))
    (ν := volume.restrict (spectralSimplex n))
  filter_upwards [hA.ae hAngle, hA.ae (ae_anglesVolume_distinct (n + 1)),
    hB.ae (ae_restrict_mem (measurableSet_spectralSimplex n))] with p hp hDistinct hx
  exact ⟨hp, hDistinct, (spectralWeights_pos_iff p.2).mpr hx⟩

/-- The real Toeplitz determinant, using its product expression (4.2). -/
noncomputable def spectralDeterminantFactor {n : ℕ} (p : SpectralCoordinates n) : ℝ :=
  (∏ i, spectralWeights p.2 i) * circularWeight 2 p.1

theorem det_spectralCoordinateToeplitz {n : ℕ} (p : SpectralCoordinates n) :
    (Matrix.of fun i j : Fin (n + 1) =>
      ∑ k, (spectralWeights p.2 k : ℂ) * unitPoint (p.1 k) ^ ((i.val : ℤ) - (j.val : ℤ))).det =
      (spectralDeterminantFactor p : ℂ) := by
  simpa only [spectralDeterminantFactor, Complex.ofReal_mul] using
    det_circularToeplitzMomentMatrix p.1 (spectralWeights p.2)

theorem spectralDeterminantFactor_pos_ae (n : ℕ) :
    ∀ᵐ p ∂spectralCoordinateVolume n, 0 < spectralDeterminantFactor p := by
  filter_upwards [ae_spectralCoordinateSupport n] with p hp
  exact mul_pos (Finset.prod_pos fun i _ => hp.2.2 i) (circularWeight_pos 2 hp.1 hp.2.1)

/-- Tilt exponent in (4.5), relative to the rank n+1 beta=2 law. -/
noncomputable def spectralCoordinateTilt (β : ℝ) {n : ℕ} (p : SpectralCoordinates n) : ℝ≥0∞ :=
  ENNReal.ofReal (spectralDeterminantFactor p ^ (β / 2 - 1))

theorem measurable_spectralCoordinateTilt (β : ℝ) (n : ℕ) :
    Measurable (spectralCoordinateTilt β (n := n)) := by
  have hWeights : Measurable (fun p : SpectralCoordinates n => ∏ i, spectralWeights p.2 i) :=
    Finset.measurable_prod _ fun i _ => (((measurable_spectralWeights n).eval (a := i)).comp measurable_snd)
  have hCircular := (continuous_circularWeight (show 0 ≤ (2 : ℝ) by norm_num) (n + 1)).measurable.comp
    (measurable_fst : Measurable (Prod.fst : SpectralCoordinates n → Angles (n + 1)))
  have hFactor : Measurable (spectralDeterminantFactor (n := n)) := hWeights.mul hCircular
  unfold spectralCoordinateTilt
  fun_prop

/-- The determinant tilt converts the unnormalised beta=2 density to the
unnormalised beta density on spectral coordinates. The identity holds
even for negative tilt exponent, since the determinant is positive a.e. -/
theorem spectralCoordinateUnnormalized_withDensity_tilt (β : ℝ) (n : ℕ) :
    (spectralCoordinateUnnormalized 2 n).withDensity (spectralCoordinateTilt β) =
      spectralCoordinateUnnormalized β n := by
  unfold spectralCoordinateUnnormalized
  rw [← withDensity_mul _ (measurable_spectralCoordinateWeight (by norm_num) n).ennreal_ofReal
    (measurable_spectralCoordinateTilt β n)]
  apply withDensity_congr_ae
  filter_upwards [ae_spectralCoordinateSupport n] with p hp
  simp only [Pi.mul_apply, spectralCoordinateWeight, spectralCoordinateTilt, spectralDeterminantFactor,
    show (2 : ℝ) / 2 = 1 by norm_num, spectralWeightPower_one, mul_one]
  rw [← ENNReal.ofReal_mul (circularWeight_nonneg 2 p.1)]
  exact congrArg ENNReal.ofReal
    (circularWeight_mul_spectralDeterminant_rpow β p.1 (spectralWeights p.2) hp.2.2 hp.1 hp.2.1)

/-- Exact mass of the spectral determinant tilt of the beta=2 probability law. -/
theorem spectralCoordinateLaw_withDensity_tilt {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    (spectralCoordinateLaw 2 n).withDensity (spectralCoordinateTilt β) =
      ENNReal.ofReal (spectralCoordinateZ β n / spectralCoordinateZ 2 n) •
        spectralCoordinateLaw β n := by
  rw [spectralCoordinateLaw_eq_inv_smul (show 0 < (2 : ℝ) by norm_num) n,
    withDensity_smul_measure, spectralCoordinateUnnormalized_withDensity_tilt,
    spectralCoordinateUnnormalized_eq_smul hβ n, smul_smul, mul_comm, ← div_eq_mul_inv,
    ← ENNReal.ofReal_div_of_pos (spectralCoordinateZ_pos (by norm_num) n)]

theorem lintegral_spectralCoordinateTilt {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    (∫⁻ p, spectralCoordinateTilt β p ∂spectralCoordinateLaw 2 n) =
      ENNReal.ofReal (spectralCoordinateZ β n / spectralCoordinateZ 2 n) := by
  have := spectralCoordinateLaw_isProbabilityMeasure hβ n
  rw [← Measure.restrict_univ (μ := spectralCoordinateLaw 2 n), ← withDensity_apply _ MeasurableSet.univ,
    spectralCoordinateLaw_withDensity_tilt hβ n, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]

/-- Tilting the beta=2 probability law and normalizing yields the independent
labelled beta circular angles and Dirichlet(beta/2) weights. -/
theorem spectralCoordinateLaw_eq_normalized_tilt {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    (∫⁻ p, spectralCoordinateTilt β p ∂spectralCoordinateLaw 2 n)⁻¹ •
      (spectralCoordinateLaw 2 n).withDensity (spectralCoordinateTilt β) =
      spectralCoordinateLaw β n := by
  rw [lintegral_spectralCoordinateTilt hβ n, spectralCoordinateLaw_withDensity_tilt hβ n, smul_smul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (div_pos (spectralCoordinateZ_pos hβ n)
      (spectralCoordinateZ_pos (by norm_num) n))).ne' ENNReal.ofReal_ne_top, one_smul]

/-- A base law and an almost-sure determinant identity transport the
normalized tilt through any measurable spectral-coordinate map. -/
theorem measurePreserving_spectralCoordinateLaw_of_tilt {β : ℝ} (hβ : 0 < β) {n : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {F : SpectralCoordinates n → Ω}
    (hF : MeasurePreserving F (spectralCoordinateLaw 2 n) ν)
    {D : Ω → ℝ} (hD : Measurable D)
    (hDet : ∀ᵐ p ∂spectralCoordinateLaw 2 n, spectralDeterminantFactor p = D (F p)) :
    MeasurePreserving F (spectralCoordinateLaw β n)
      ((∫⁻ y, ENNReal.ofReal (D y ^ (β / 2 - 1)) ∂ν)⁻¹ •
        ν.withDensity (fun y => ENNReal.ofReal (D y ^ (β / 2 - 1)))) := by
  let g (y : Ω) := ENNReal.ofReal (D y ^ (β / 2 - 1))
  have hg : Measurable g := by dsimp [g]; fun_prop
  have hTilt : spectralCoordinateTilt β =ᵐ[spectralCoordinateLaw 2 n] g ∘ F := by
    filter_upwards [hDet] with p hp
    simp only [spectralCoordinateTilt, Function.comp_apply, hp, g]
  have hMass : (∫⁻ p, spectralCoordinateTilt β p ∂spectralCoordinateLaw 2 n) =
      ∫⁻ y, g y ∂ν := (lintegral_congr_ae hTilt).trans (hF.lintegral_comp hg)
  have hMap : ((spectralCoordinateLaw 2 n).withDensity (g ∘ F)).map F = ν.withDensity g := by
    apply Measure.ext
    intro A hA
    rw [Measure.map_apply hF.measurable hA, withDensity_apply _ (hF.measurable hA),
      withDensity_apply _ hA]
    exact hF.setLIntegral_comp_preimage hA hg
  refine ⟨hF.measurable, ?_⟩
  change _ = (∫⁻ y, g y ∂ν)⁻¹ • ν.withDensity g
  rw [← spectralCoordinateLaw_eq_normalized_tilt hβ n, hMass, withDensity_congr_ae hTilt,
    Measure.map_smul _ hF.measurable.aemeasurable, hMap]

end SineBetaMom

end
