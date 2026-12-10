module

public import SineBetaDLR.AffineMean
public import SineBetaDLR.ExteriorTilt
public import SineBetaDLR.ComparisonSector
public import SineBetaDLR.PeriodicErrorIntegrable

@[expose] public section

open InformationTheory MeasureTheory ProbabilityTheory Filter Set
open scoped Classical ENNReal

namespace SineBetaDLR

noncomputable section

theorem binomial_to_neutral {L : ℝ} (hL : 0 < L) (N : ℕ) (hN : 0 < N) :
    (binomial (intervalWindow L hL) N).map
      (Configuration.dilate ((N : ℝ) / L) (div_pos (Nat.cast_pos.mpr hN) hL)) =
      binomial (intervalWindow (N : ℝ) (Nat.cast_pos.mpr hN)) N := by
  have ha : 0 < (N : ℝ) / L := div_pos (Nat.cast_pos.mpr hN) hL
  have hp : (N : ℝ) / L * L = N := div_mul_cancel₀ _ hL.ne'
  have hMo := binomial_intervalWindow_map_dilate ha hL N
  rw [show binomial (intervalWindow ((N : ℝ) / L * L) (mul_pos ha hL)) N =
      binomial (intervalWindow (N : ℝ) (Nat.cast_pos.mpr hN)) N from by simp only [hp]] at hMo
  exact hMo

theorem circularReplacement_eq_tilted {β L : ℝ} (hβ : 0 < β) (hL : 0 < L) (N : ℕ) (hN : 0 < N) :
    circularReplacement β L hL N =
      (binomial (intervalWindow L hL) N).tilted (fun η => circularExponent β N
        (η.dilate ((N : ℝ) / L) (div_pos (Nat.cast_pos.mpr hN) hL))) := by
  let a := L / (N : ℝ)
  have ha : 0 < a := div_pos hL (Nat.cast_pos.mpr hN)
  let e := Configuration.dilationEquiv ha
  let μ := binomial (intervalWindow (N : ℝ) (Nat.cast_pos.mpr hN)) N
  have hMap : μ.map e = binomial (intervalWindow L hL) N := by
    have hp : a * (N : ℝ) = L := div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')
    have h := binomial_intervalWindow_map_dilate ha (Nat.cast_pos.mpr hN) N
    rw [show binomial (intervalWindow (a * (N : ℝ)) (mul_pos ha (Nat.cast_pos.mpr hN))) N =
      binomial (intervalWindow L hL) N from by simp only [hp]] at h
    exact h
  rw [circularReplacement, dite_eq_left hN, periodicGibbsConfigurationLaw_eq_tilted hβ N hN]
  change (μ.tilted (circularExponent β N)).map e = _
  rw [map_tilted_measurableEquiv μ e (measurable_circularExponent β N), hMap]
  have he (η : Configuration) :
      e.symm η = η.dilate ((N : ℝ) / L) (div_pos (Nat.cast_pos.mpr hN) hL) := by
    change η.dilate a⁻¹ (inv_pos.mpr ha) = _
    simp only [a, inv_div]
  simp only [Function.comp_def, he]

theorem ae_binomial_sector_good {L : ℝ} (hL : 0 < L) (N : ℕ) (hN : 0 < N) :
    ∀ᵐ η ∂binomial (intervalWindow L hL) N,
      η ∈ Configuration.fibre (box L) N ∧ η.Simple ∧
        η.measure {0} = 0 ∧ η.measure {L} = 0 := by
  let a := (N : ℝ) / L
  have ha : 0 < a := div_pos (Nat.cast_pos.mpr hN) hL
  have haL : a * L = N := div_mul_cancel₀ _ hL.ne'
  have hMap : ∀ᵐ ζ ∂(binomial (intervalWindow L hL) N).map (Configuration.dilate a ha),
      ζ.measure {0} = 0 ∧ ζ.measure {(N : ℝ)} = 0 := by
    rw [binomial_to_neutral hL N hN]
    exact (ae_binomial_periodicComparison_good N hN).mono (fun _ h => h.2.2)
  have hEnds := ae_of_ae_map (Configuration.measurable_dilate ha).aemeasurable hMap
  filter_upwards [ae_binomial_mem_fibre (intervalWindow L hL) N,
    ae_binomial_simple (intervalWindow L hL) N, hEnds] with η hF hS hC
  have h₀ := Configuration.dilate_measure_singleton ha η 0
  have h₁ := Configuration.dilate_measure_singleton ha η L
  rw [mul_zero, hC.1] at h₀
  rw [haL, hC.2] at h₁
  exact ⟨hF, hS, h₀.symm, h₁.symm⟩

private theorem integrable_compensated_of_fibre {μ : Measure Configuration} [IsFiniteMeasure μ]
    {L : ℝ} (hL : 0 < L) (r : ℕ → Configuration) {n : Configuration → ℕ}
    (hn : Measurable n) (ξ : Configuration) (hr : r (n ξ) ∈ Configuration.fibre (box L) (n ξ))
    (hξ : ξ ∈ exteriorUniformSet (intervalWindow L hL) r n)
    (hF : ∀ᵐ η ∂μ, η ∈ Configuration.fibre (box L) (n ξ)) :
    Integrable (compensatedExteriorPotential L hL r n ξ) μ := by
  obtain ⟨C, hC⟩ := compensatedExteriorPotential_bounded_of_mem hL r n ξ hr hξ
  have hM := (measurable_compensatedExteriorPotential L hL r hn).comp
    (measurable_prodMk_left (x := ξ))
  simp only [Function.comp_def, Function.uncurry] at hM
  apply (integrable_const (μ := μ) C).mono' hM.aestronglyMeasurable
  filter_upwards [hF] with η hη
  simpa only [Real.norm_eq_abs] using hC η hη

private theorem integrable_affine_to_neutral {μ : Measure Configuration} [IsFiniteMeasure μ]
    {L : ℝ} (hL : 0 < L) (N : ℕ) (hN : 0 < N)
    (hF : ∀ᵐ η ∂μ, η ∈ Configuration.fibre (box L) N) :
    Integrable (fun η => dilationStatistic (N : ℝ)
      (η.dilate ((N : ℝ) / L) (div_pos (Nat.cast_pos.mpr hN) hL))) μ := by
  let a := (N : ℝ) / L
  have hNat : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have ha : 0 < a := div_pos hNat hL
  have hProd : a * L = (N : ℝ) := div_mul_cancel₀ _ hL.ne'
  have hT : Measurable (Configuration.dilate a ha) := Configuration.measurable_dilate ha
  have hMap : ∀ᵐ ζ ∂μ.map (Configuration.dilate a ha), ζ ∈ Configuration.fibre (box (N : ℝ)) N := by
    apply (ae_map_iff (p := fun ζ => ζ ∈ Configuration.fibre (box (N : ℝ)) N)
      hT.aemeasurable (Configuration.measurableSet_fibre (measurableSet_box _) _)).mpr
    filter_upwards [hF] with η hη
    simpa only [hProd] using Configuration.dilate_fibre ha hL hη
  exact (integrable_dilationStatistic_of_ae_fibre hNat N hMap).comp_measurable hT

/-- The signed relative-entropy comparison (56) on a good positive-count
fibre. Both finite-volume periodic errors are integrable by the bounded
Gibbs densities and the binomial logarithmic integrability. -/
theorem klDiv_exteriorGibbs_le_circularReplacement {β L : ℝ} (hβ : 0 < β) (hL : 0 < L)
    (r : ℕ → Configuration) {n : Configuration → ℕ} (hn : Measurable n) (ξ : Configuration)
    (hr : r (n ξ) ∈ Configuration.fibre (box L) (n ξ))
    (hξ : ξ ∈ exteriorUniformSet (intervalWindow L hL) r n)
    (hN : 0 < n ξ) :
    let N := n ξ
    let T := Configuration.dilate ((N : ℝ) / L) (div_pos (Nat.cast_pos.mpr hN) hL)
    let K := exteriorGibbsMeasure β (intervalWindow L hL) r n ξ
    let R := circularReplacement β L hL N
    let E := periodicConfigurationError (N : ℝ) ∘ T
    let rhs := (β / 2) * (-(∫ η, E η ∂K) + (∫ η, E η ∂R) -
          (2 * ((N : ℝ) - L) / (N : ℝ)) * (∫ η, dilationStatistic (N : ℝ) (T η) ∂K)) +
        β * ∫ X, (∫ Y, boundaryPotential L hL r n (ξ, X, Y) ∂R) ∂K
    (klDiv K R).toReal ≤ rhs ∧ klDiv K R ≤ ENNReal.ofReal rhs := by
  let N := n ξ
  have hNat : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  let T := Configuration.dilate ((N : ℝ) / L) (div_pos hNat hL)
  have hT : Measurable T := Configuration.measurable_dilate _
  let Λ := intervalWindow L hL
  let μ := binomial Λ N
  let K := exteriorGibbsMeasure β Λ r n ξ
  let R := circularReplacement β L hL N
  let E := periodicConfigurationError (N : ℝ) ∘ T
  let A := dilationStatistic (N : ℝ) ∘ T
  let B := compensatedExteriorPotential L hL r n ξ
  let d := (N : ℝ) - L
  let k := 2 * d / (N : ℝ)
  let c₀ := d ^ 2 * Real.log L - (3 / 2 : ℝ) * d ^ 2 -
      (N : ℝ) * Real.log (L / (N : ℝ))
  let c := c₀ + backgroundEnergy L
  let f := conditionalExponent β Λ r n ξ
  let g := circularExponent β N ∘ T
  let Φ := sectorExponent β k c E A B
  let _ : IsProbabilityMeasure K := exteriorGibbsKernel_markov β Λ r hn |>.isProbabilityMeasure ξ
  let _ : IsProbabilityMeasure R := circularReplacement_probability hβ hL N
  dsimp only
  have hEK : Integrable E K := by
    have hBin := integrable_periodicConfigurationError_binomial N hN
    rw [← binomial_to_neutral hL N hN] at hBin
    exact integrable_exteriorGibbs_of_binomial hβ Λ (isCompact_box L) r hn ξ hr hξ
      (hBin.comp_measurable hT)
  have hER : Integrable E R := by
    have h := integrable_periodicConfigurationError_gibbs hβ N hN
    rw [← circularReplacement_map_dilate hL N hN] at h
    exact h.comp_measurable hT
  obtain ⟨hf, hK⟩ := exteriorGibbsMeasure_eq_tilted hβ Λ (isCompact_box L) r hn ξ hr hξ
  change K = μ.tilted f at hK
  have hR : R = μ.tilted g := circularReplacement_eq_tilted hβ hL N hN
  have hg : Integrable (fun η => Real.exp (g η)) μ := by
    have ht := integrable_exp_circularExponent hβ N hN
    rw [← binomial_to_neutral hL N hN] at ht
    exact ht.comp_measurable hT
  obtain ⟨hTiltRel, hExpRel⟩ := tilted_of_common_reference μ f g hf hg
  have hKAC : K ≪ μ := by
    rw [show K = μ.tilted f from hK]
    exact tilted_absolutelyContinuous μ f
  have hRAC : R ≪ μ := by
    rw [hR]
    exact tilted_absolutelyContinuous μ g
  have hGood := ae_binomial_sector_good hL N hN
  have hPhi : f - g =ᵐ[μ] Φ := by
    filter_upwards [hGood] with η hη
    have hSplit := interiorHamiltonian_add_exteriorPotential hL r n ξ η hη.1.1 hη.2.1
    have hEnergy := periodicEnergy_sub_intrinsicEnergy_of_dilate hL N hN η
      hη.1 hη.2.1 hη.2.2.1 hη.2.2.2
    change (periodicConfigurationEnergy (N : ℝ) (T η)).toReal -
      (intrinsicEnergy L η).toReal = -E η - k * A η + c₀ at hEnergy
    change -β * ((interiorHamiltonian Λ η).toReal + (exteriorPotential Λ r n ξ η).toReal) -
      (-(β / 2) * (periodicConfigurationEnergy (N : ℝ) (T η)).toReal) =
      (β / 2) * (-E η - k * A η + c) - β * B η
    change (interiorHamiltonian Λ η).toReal + (exteriorPotential Λ r n ξ η).toReal =
      (intrinsicEnergy L η).toReal / 2 + B η - backgroundEnergy L / 2 at hSplit
    rw [hSplit]
    dsimp only [c]
    linear_combination (β / 2) * hEnergy
  have hPhiR : f - g =ᵐ[R] Φ := hRAC.ae_le hPhi
  have hTilt : K = R.tilted Φ := by
    rw [hK, hR, ← hTiltRel]
    exact tilted_congr (hR ▸ hPhiR)
  have hExp : Integrable (fun η => Real.exp (Φ η)) R := by
    have hExpR : Integrable (fun x => Real.exp ((f - g) x)) R := by
      rw [hR]
      exact hExpRel
    apply hExpR.congr
    filter_upwards [hPhiR] with η hη
    exact congrArg Real.exp hη
  have hFK : ∀ᵐ η ∂K, η ∈ Configuration.fibre (box L) N :=
    hKAC.ae_le (hGood.mono (fun _ h => h.1))
  have hFR : ∀ᵐ η ∂R, η ∈ Configuration.fibre (box L) N :=
    hRAC.ae_le (hGood.mono (fun _ h => h.1))
  have hAK : Integrable A K := integrable_affine_to_neutral hL N hN hFK
  have hAR : Integrable A R := integrable_affine_to_neutral hL N hN hFR
  have hBK : Integrable B K := integrable_compensated_of_fibre hL r hn ξ hr hξ hFK
  have hBR : Integrable B R := integrable_compensated_of_fibre hL r hn ξ hr hξ hFR
  have hZero : (∫ η, A η ∂R) = 0 := by
    have ht := integral_dilationStatistic_periodicGibbs_zero hβ N hN
    rw [← circularReplacement_map_dilate hL N hN,
      integral_map_of_stronglyMeasurable hT (measurable_dilationStatistic hNat).stronglyMeasurable] at ht
    exact ht
  have hComp := klDiv_le_sector_comparison K R β k c E A B hEK hER hAK hAR hBK hBR hZero hExp hTilt
  have hBdiff : (∫ X, (∫ Y, B Y - B X ∂R) ∂K) =
      ∫ X, (∫ Y, boundaryPotential L hL r n (ξ, X, Y) ∂R) ∂K := by
    apply integral_congr_ae
    filter_upwards [hFK] with X hX
    apply integral_congr_ae
    filter_upwards [hFR] with Y hY
    have hMem : (ξ, X, Y) ∈ boundaryPotentialDomain L hL r n := ⟨hξ, hX, hY⟩
    rw [boundaryPotential, indicator_of_mem hMem]
  dsimp only at hComp
  rw [hBdiff] at hComp
  exact hComp

/-- The zero-count conditional Gibbs law and circular replacement coincide. -/
theorem exteriorGibbs_eq_empty_of_count_zero {β L : ℝ} (hβ : 0 < β) (hL : 0 < L)
    (r : ℕ → Configuration) {n : Configuration → ℕ} (hn : Measurable n) (ξ : Configuration)
    (hr : r (n ξ) ∈ Configuration.fibre (box L) (n ξ))
    (hξ : ξ ∈ exteriorUniformSet (intervalWindow L hL) r n)
    (hN : n ξ = 0) :
    exteriorGibbsMeasure β (intervalWindow L hL) r n ξ = Measure.dirac Configuration.empty := by
  let Λ := intervalWindow L hL
  let f := conditionalExponent β Λ r n ξ
  obtain ⟨_, hEq⟩ := exteriorGibbsMeasure_eq_tilted hβ Λ (isCompact_box L) r hn ξ hr hξ
  change exteriorGibbsMeasure β Λ r n ξ = (binomial Λ (n ξ)).tilted f at hEq
  rw [hEq, hN, binomial_zero]
  change (Measure.dirac Configuration.empty).tilted f = _
  have hF : Measurable f := measurable_conditionalExponent β Λ r hn ξ
  have hC : f =ᵐ[Measure.dirac Configuration.empty] (fun _ => f Configuration.empty) := by
    apply ae_iff.mpr
    change Measure.dirac Configuration.empty {η | f η = f Configuration.empty}ᶜ = 0
    rw [Measure.dirac_apply' _ (measurableSet_eq_fun hF measurable_const).compl]
    simp
  rw [tilted_congr hC, tilted_const]

theorem klDiv_exteriorGibbs_circularReplacement_zero {β L : ℝ} (hβ : 0 < β) (hL : 0 < L)
    (r : ℕ → Configuration) {n : Configuration → ℕ} (hn : Measurable n) (ξ : Configuration)
    (hr : r (n ξ) ∈ Configuration.fibre (box L) (n ξ))
    (hξ : ξ ∈ exteriorUniformSet (intervalWindow L hL) r n)
    (hN : n ξ = 0) :
    klDiv (exteriorGibbsMeasure β (intervalWindow L hL) r n ξ)
      (circularReplacement β L hL (n ξ)) = 0 := by
  rw [exteriorGibbs_eq_empty_of_count_zero hβ hL r hn ξ hr hξ hN, hN,
    circularReplacement_zero, klDiv_self]

end

end SineBetaDLR

end
