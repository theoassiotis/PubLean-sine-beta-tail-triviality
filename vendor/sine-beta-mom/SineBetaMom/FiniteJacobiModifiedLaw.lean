module

public import SineBetaMom.KillipNenciuFiniteLaw
public import SineBetaMom.ModifiedVerblunskyTilt

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Polynomial Set
open scoped BigOperators ENNReal

namespace SineBetaMom

/-- The ordinary Szegő coefficient sequence of a labelled circle tuple
with positive raw weights. Normalizing the weights cancels in each quotient. -/
noncomputable def spectralRawVerblunsky {n : ℕ} (p : SpectralGammaSource n) (j : ℕ) : ℂ :=
  finiteVerblunsky (fun i => unitPoint (p.1 i)) p.2 j

theorem measurable_spectralRawVerblunsky {n : ℕ} (j : ℕ) :
    Measurable (fun p : SpectralGammaSource n => spectralRawVerblunsky p j) := by
  apply measurable_finiteVerblunsky_of_measurable
  · intro i
    exact continuous_unitPoint.measurable.comp ((measurable_pi_apply i).comp measurable_fst)
  · intro i
    exact (measurable_pi_apply i).comp measurable_snd

private theorem spectralRawVerblunsky_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin (n+1)))
    (p : SpectralGammaSource n) (j : ℕ) :
    spectralRawVerblunsky (permuteSpectralGammaSource σ p) j = spectralRawVerblunsky p j :=
  finiteVerblunsky_comp_equiv σ (fun i => unitPoint (p.1 i)) p.2 j

private theorem ae_spectralGammaOrderedSourceDomain (β : ℝ) (n : ℕ) :
    ∀ᵐ p ∂spectralGammaOrderedSourceLaw β n, p ∈ spectralGammaOrderedSourceDomain n := by
  rw [spectralGammaOrderedSourceLaw, spectralGammaOrderedSourceVolume_eq_restrict]
  exact (withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_mem (isOpen_spectralGammaOrderedSourceDomain n).measurableSet)

private theorem spectralGammaChart_coefficients_eq {n : ℕ} {p : SpectralGammaSource n}
    (hp : p ∈ spectralGammaOrderedSourceDomain n) :
    (fun j : Fin (n+1) => spectralRawVerblunsky p j.val) =
      Fin.snoc
        (spectralGammaTargetCoefficients (knCoefficientCoordinateEquiv n
          (knSpectralToCoefficient ((knPhysicalCoordinateEquiv n).symm p)))).1
        (spectralGammaTargetCoefficients (knCoefficientCoordinateEquiv n
          (knSpectralToCoefficient ((knPhysicalCoordinateEquiv n).symm p)))).2 := by
  let u := (knPhysicalCoordinateEquiv n).symm p
  let v := knSpectralToCoefficient u
  have hp' : (knChartAngle u, knChartWeight u) = p := by
    rw [← knPhysicalCoordinateEquiv_apply]
    exact (knPhysicalCoordinateEquiv n).apply_symm_apply p
  have hθ : knChartAngle u = p.1 := congrArg Prod.fst hp'
  have hw : knChartWeight u = p.2 := congrArg Prod.snd hp'
  have hu : u ∈ knSortedSpectralChart n := by
    change (∀ j, 0 < knChartWeight u j) ∧
      (∀ j, knChartAngle u j ∈ Ioo (-Real.pi) Real.pi) ∧ StrictMono (knChartAngle u)
    rw [hθ, hw]
    exact ⟨fun j => hp.2 j (mem_univ j), hp.1.2, hp.1.1⟩
  let t := spectralGammaTargetCoefficients (knCoefficientCoordinateEquiv n v)
  have hChart (j : Fin (n+1)) :
      knChartCoefficient v j.val = spectralRawVerblunsky p j.val := by
    rw [knChartCoefficient_of_spectral_eq u hu.1 (knSortedSpectralChart_node_injective hu) (by omega)]
    change finiteVerblunsky (fun i => unitPoint (knChartAngle u i)) (knChartWeight u) j.val = _
    rw [hθ, hw]
    rfl
  funext j
  rw [← hChart]
  change knChartCoefficient v j.val = Fin.snoc (α := fun _ => ℂ) t.1 t.2 j
  induction j using Fin.lastCases with
  | cast j =>
      rw [Fin.snoc_castSucc]
      unfold t
      rw [knCoefficientCoordinateEquiv_apply]
      simp [spectralGammaTargetCoefficients, knChartCoefficient, j.isLt]
  | last =>
      rw [Fin.snoc_last]
      unfold t
      rw [knCoefficientCoordinateEquiv_apply]
      simp [spectralGammaTargetCoefficients, knChartCoefficient]

theorem measurePreserving_spectralRawVerblunsky {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    MeasurePreserving (fun (p : SpectralGammaSource n) (j : Fin (n+1)) => spectralRawVerblunsky p j.val)
      (spectralGammaRawSourceLaw β n) (Measure.pi fun j : Fin (n+1) => finiteVerblunskyLaw β j) := by
  let F (p : SpectralGammaSource n) := fun j : Fin (n+1) => spectralRawVerblunsky p j.val
  have hF : Measurable F := Measurable.of_eval fun j => measurable_spectralRawVerblunsky j.val
  have hInv (σ : Equiv.Perm (Fin (n+1))) (p : SpectralGammaSource n) :
      F (permuteSpectralGammaSource σ p) = F p := by
    funext j
    exact spectralRawVerblunsky_comp_perm σ p j.val
  have hC := ((measurePreserving_spectralGammaEvaluationCoefficients hβ n).comp
    (measurePreserving_spectralGammaTargetCoefficients hβ n)).comp
      (measurePreserving_spectralGammaChart hβ n)
  refine ⟨hF, ?_⟩
  rw [map_spectralGammaRawSourceLaw_eq_ordered hβ n hF hInv]
  have hEq : F =ᵐ[spectralGammaOrderedSourceLaw β n]
      (fun p => Fin.snoc
        (spectralGammaTargetCoefficients (knCoefficientCoordinateEquiv n
          (knSpectralToCoefficient ((knPhysicalCoordinateEquiv n).symm p)))).1
        (spectralGammaTargetCoefficients (knCoefficientCoordinateEquiv n
          (knSpectralToCoefficient ((knPhysicalCoordinateEquiv n).symm p)))).2) :=
    (ae_spectralGammaOrderedSourceDomain β n).mono fun _ hp => spectralGammaChart_coefficients_eq hp
  rw [Measure.map_congr hEq]
  exact hC.map_eq

/-- Deformed coefficients of the same finite atomic measure, in the
Li–Valkó equation (20) convention. -/
noncomputable def spectralRawModifiedVerblunsky {n : ℕ} (p : SpectralGammaSource n) (j : ℕ) : ℂ :=
  modifiedVerblunsky (spectralRawVerblunsky p) j

theorem measurable_spectralRawModifiedVerblunsky {n : ℕ} (j : ℕ) :
    Measurable (fun p : SpectralGammaSource n => spectralRawModifiedVerblunsky p j) :=
  (measurable_modifiedVerblunsky j).comp (Measurable.of_eval measurable_spectralRawVerblunsky)

private theorem measurePreserving_spectralRawModifiedVerblunsky_circular {β : ℝ}
    (hβ : 0 < β) (n : ℕ) :
    MeasurePreserving (fun (p : SpectralGammaSource n) (j : Fin (n+1)) =>
      spectralRawModifiedVerblunsky p j.val)
      (spectralGammaRawSourceLaw β n) (Measure.pi fun j : Fin (n+1) => finiteVerblunskyLaw β j) := by
  have h := (measurePreserving_modifiedVerblunsky hβ n).comp
    (measurePreserving_spectralRawVerblunsky hβ n)
  convert h using 1
  funext p j
  change spectralRawModifiedVerblunsky p j.val =
    modifiedVerblunsky (extendSzegoCoefficients (fun i : Fin (n+1) => spectralRawVerblunsky p i.val)) j.val
  unfold spectralRawModifiedVerblunsky modifiedVerblunsky modificationRotation
  have hν (k : ℕ) (hk : k < n+1) :
      extendSzegoCoefficients (fun i : Fin (n+1) => spectralRawVerblunsky p i.val) k =
        spectralRawVerblunsky p k := by simp [extendSzegoCoefficients, hk]
  have hEq := szegoPair_eq_of_prefix 1 (n := j.val) (fun k hk => hν k (hk.trans j.isLt))
  rw [hν _ j.isLt]
  have hF : szegoPhi (extendSzegoCoefficients (fun i : Fin (n+1) => spectralRawVerblunsky p i.val)) j.val 1 =
      szegoPhi (spectralRawVerblunsky p) j.val 1 := congrArg Prod.fst hEq
  have hR : szegoRev (extendSzegoCoefficients (fun i : Fin (n+1) => spectralRawVerblunsky p i.val)) j.val 1 =
      szegoRev (spectralRawVerblunsky p) j.val 1 := congrArg Prod.snd hEq
  rw [hF, hR]

/-- The finite Jacobi angles and the independent positive Gamma weights.
The same total normalization of the weights leaves the orthogonal polynomials unchanged. -/
noncomputable def jacobiGammaRawSourceLaw (β δ : ℝ) (n : ℕ) : Measure (SpectralGammaSource n) :=
  (jacobiLaw β δ (n+1)).prod (spectralGammaRawWeightLaw (β/2) (n+1))

theorem jacobiGammaRawSourceLaw_isProbabilityMeasure {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ) (n : ℕ) :
    IsProbabilityMeasure (jacobiGammaRawSourceLaw β δ n) := by
  let := jacobiLaw_isProbabilityMeasure hβ.le hδ (n+1)
  let := spectralGammaRawWeightLaw_isProbabilityMeasure (half_pos hβ) (n+1)
  unfold jacobiGammaRawSourceLaw
  infer_instance

private theorem jacobiLaw_eq_morris_withDensity_circularLaw {β δ : ℝ}
    (hβ : 0 < β) (hδ : 0 ≤ δ) (N : ℕ) :
    jacobiLaw β δ N = (circularLaw β N).withDensity (fun θ =>
      ENNReal.ofReal (‖characteristic θ 1‖^(2*δ) / morrisProduct β δ N)) := by
  let f (θ : Angles N) := ENNReal.ofReal (circularWeight β θ / circularZ β N)
  let g (θ : Angles N) := ENNReal.ofReal (‖characteristic θ 1‖^(2*δ) / morrisProduct β δ N)
  have hf : Measurable f := ((continuous_circularWeight hβ.le N).measurable.div_const _).ennreal_ofReal
  have hg : Measurable g := by
    unfold g
    have h := (continuous_characteristic N).measurable.comp (measurable_id.prodMk
      (measurable_const (a := (1 : ℂ))))
    exact (((h.norm).pow_const (2*δ)).div_const _).ennreal_ofReal
  have hM := circularMorrisIntegral_of_killipNenciu_mixedTransform
    (killipNenciuFiniteEvaluations_of_monic killipNenciuMonicFiniteEvaluations)
      verblunskyMixedTransform β δ hβ hδ N
  rw [onePointMoment_eq_normalizerRatio hβ.le] at hM
  have hC := circularZ_pos hβ.le N
  have hJ := jacobiZ_pos hβ.le hδ N
  change _ = ((anglesVolume N).withDensity f).withDensity g
  rw [← withDensity_mul _ hf hg, jacobiLaw]
  congr 1
  funext θ
  unfold f g
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (div_nonneg (circularWeight_nonneg β θ) hC.le)]
  congr 1
  rw [jacobiWeight, ← hM]
  field_simp

private theorem jacobiGammaRawSourceLaw_eq_withDensity {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    (n : ℕ) :
    jacobiGammaRawSourceLaw β δ n = (spectralGammaRawSourceLaw β n).withDensity (fun p =>
      ENNReal.ofReal (‖characteristic p.1 1‖^(2*δ) / morrisProduct β δ (n+1))) := by
  unfold jacobiGammaRawSourceLaw spectralGammaRawSourceLaw
  let := spectralGammaRawWeightLaw_isProbabilityMeasure (half_pos hβ) (n+1)
  rw [jacobiLaw_eq_morris_withDensity_circularLaw hβ hδ, prod_withDensity_left]
  have h := (continuous_characteristic (n+1)).measurable.comp
    (measurable_id.prodMk (measurable_const (a := (1 : ℂ))))
  exact (((h.norm).pow_const (2*δ)).div_const _).ennreal_ofReal

private theorem ae_spectralGammaRaw_regular {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    ∀ᵐ p ∂spectralGammaRawSourceLaw β n,
      (∀ i, p.1 i ∈ angleInterval) ∧ Function.Injective (fun i => unitPoint (p.1 i)) ∧
      (∀ i, 0 < p.2 i) ∧ characteristic p.1 1 ≠ 0 := by
  let := spectralGammaRawWeightLaw_isProbabilityMeasure (half_pos hβ) (n+1)
  let := circularLaw_isProbabilityMeasure hβ.le (n+1)
  have hF : MeasurePreserving Prod.fst (spectralGammaRawSourceLaw β n) (circularLaw β (n+1)) :=
    measurePreserving_fst
  have hS : MeasurePreserving Prod.snd (spectralGammaRawSourceLaw β n)
      (spectralGammaRawWeightLaw (β/2) (n+1)) := measurePreserving_snd
  have hAc := (circularLaw_ac β (n+1)).ae_le
  have hW : ∀ᵐ w ∂spectralGammaRawWeightLaw (β/2) (n+1), w ∈ spectralGammaPositiveWeightSet (n+1) := by
    rw [spectralGammaRawWeightLaw_eq_withDensity (half_pos hβ), spectralGammaRawWeightVolume_eq_restrict]
    exact (withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem (isOpen_spectralGammaPositiveWeightSet _).measurableSet)
  filter_upwards [hF.quasiMeasurePreserving.ae (hAc (ae_anglesVolume_open_chart (n+1))),
    hF.quasiMeasurePreserving.ae (hAc (ae_anglesVolume_distinct (n+1))),
    hS.quasiMeasurePreserving.ae hW,
    hF.quasiMeasurePreserving.ae (hAc (characteristic_one_ne_zero_ae (n+1)))] with p hp hD hWp hC
  have hθ : ∀ i, p.1 i ∈ angleInterval := fun i => ⟨(hp i).1.le, (hp i).2⟩
  exact ⟨hθ, fun i j hij => hD (unitPoint_injOn (hθ i) (hθ j) hij),
    fun i => hWp i (mem_univ i), hC⟩

private theorem spectralRawVerblunsky_monic_eval {n : ℕ} {p : SpectralGammaSource n}
    (hD : Function.Injective (fun i => unitPoint (p.1 i))) (hW : ∀ i, 0 < p.2 i) (z : ℂ) :
    szegoPhi (spectralRawVerblunsky p) (n+1) z = ∏ j, (z - unitPoint (p.1 j)) := by
  rw [show szegoPhi (spectralRawVerblunsky p) (n+1) z =
    (finiteOPUCPolynomial (fun i => unitPoint (p.1 i)) p.2 (n+1)).eval z from
      (finiteOPUCPolynomial_eval _ _ _ _).symm,
    finiteOPUCPolynomial_terminal (Nat.succ_pos _) (fun i => norm_unitPoint (p.1 i)) hD hW]
  simp only [eval_prod, eval_sub, eval_X, eval_C]

private theorem norm_spectralMonic_at_one {N : ℕ} (θ : Angles N) :
    ‖∏ j, ((1 : ℂ) - unitPoint (θ j))‖ = ‖characteristic θ 1‖ := by
  simp only [characteristic, norm_prod, one_mul]
  apply Finset.prod_congr rfl
  intro j _
  simpa only [unitPoint_zero, one_mul] using norm_sub_unitPoint 0 (θ j)

private theorem spectralRawModifiedVerblunsky_product {n : ℕ} {p : SpectralGammaSource n}
    (hD : Function.Injective (fun i => unitPoint (p.1 i))) (hW : ∀ i, 0 < p.2 i) (δ : ℝ) :
    ‖characteristic p.1 1‖^(2*δ) =
      ∏ j : Fin (n+1), ‖(1 : ℂ) - spectralRawModifiedVerblunsky p j.val‖^(2*δ) := by
  rw [← norm_spectralMonic_at_one, ← spectralRawVerblunsky_monic_eval hD hW,
    szegoPhi_one_eq_prod, norm_prod,
    prod_rpow_nonneg _ _ (fun _ _ => norm_nonneg _) _]
  change _ = ∏ j : Fin (n+1), ‖(1 : ℂ) - modifiedVerblunsky (spectralRawVerblunsky p) j.val‖^(2*δ)
  exact (Fin.prod_univ_eq_prod_range (fun j : ℕ =>
    ‖(1 : ℂ) - modifiedVerblunsky (spectralRawVerblunsky p) j‖^(2*δ)) (n+1)).symm

private theorem measurePreserving_withDensity_comp {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} {f : X → Y}
    (hF : MeasurePreserving f μ ν) {ρ : Y → ℝ≥0∞} (hρ : Measurable ρ) :
    MeasurePreserving f (μ.withDensity (ρ ∘ f)) (ν.withDensity ρ) := by
  refine ⟨hF.measurable, ?_⟩
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_map hg hF.measurable]
  change (∫⁻ x, (g ∘ f) x ∂μ.withDensity (ρ ∘ f)) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ (hρ.comp hF.measurable) (hg.comp hF.measurable),
    lintegral_withDensity_eq_lintegral_mul _ hρ hg]
  exact hF.lintegral_comp (hρ.mul hg)

/-- Li–Valkó Theorem 6 for real nonnegative tilt, in independent raw
Gamma coordinates for the atomic weights. The output laws have the
explicit real Θ densities, including the unit-circle terminal law. -/
theorem measurePreserving_spectralRawModifiedVerblunsky_jacobi {β δ : ℝ}
    (hβ : 0 < β) (hδ : 0 ≤ δ) (n : ℕ) :
    MeasurePreserving (fun (p : SpectralGammaSource n) (j : Fin (n+1)) =>
      spectralRawModifiedVerblunsky p j.val) (jacobiGammaRawSourceLaw β δ n)
      (Measure.pi fun j : Fin (n+1) => finiteJacobiCoefficientLaw β δ j) := by
  let F (p : SpectralGammaSource n) := fun j : Fin (n+1) => spectralRawModifiedVerblunsky p j.val
  let ρ (γ : Fin (n+1) → ℂ) :=
    ENNReal.ofReal ((∏ j, ‖(1 : ℂ) - γ j‖^(2*δ)) / morrisProduct β δ (n+1))
  have hρ : Measurable ρ := by
    unfold ρ
    apply Measurable.ennreal_ofReal
    apply Measurable.div_const
    exact Finset.measurable_prod _ fun j _ =>
      ((measurable_const.sub (measurable_pi_apply j :
        Measurable (fun a : Fin (n+1) → ℂ => a j))).norm.pow_const (2*δ))
  rw [pi_finiteJacobiCoefficientLaw_eq_withDensity hβ hδ, jacobiGammaRawSourceLaw_eq_withDensity hβ hδ]
  change MeasurePreserving F _ ((Measure.pi fun j : Fin (n+1) => finiteVerblunskyLaw β j).withDensity ρ)
  have hDens : (fun p : SpectralGammaSource n =>
      ENNReal.ofReal (‖characteristic p.1 1‖^(2*δ) / morrisProduct β δ (n+1))) =ᵐ[spectralGammaRawSourceLaw β n] (ρ ∘ F) := by
    filter_upwards [ae_spectralGammaRaw_regular hβ n] with p hp
    simp only [F, ρ, Function.comp_apply, spectralRawModifiedVerblunsky_product hp.2.1 hp.2.2.1]
  rw [withDensity_congr_ae hDens]
  exact measurePreserving_withDensity_comp (measurePreserving_spectralRawModifiedVerblunsky_circular hβ n) hρ

private theorem spectralRawVerblunsky_phi_at_one_ne_zero {n : ℕ} {p : SpectralGammaSource n}
    (hD : Function.Injective (fun i => unitPoint (p.1 i))) (hW : ∀ i, 0 < p.2 i)
    (hChar : characteristic p.1 1 ≠ 0) :
    ∀ j ≤ n+1, szegoPhi (spectralRawVerblunsky p) j 1 ≠ 0 := by
  have hPrefix (j : ℕ) (hj : j ≤ n) : szegoPhi (spectralRawVerblunsky p) j 1 ≠ 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
        have hlt : ‖modifiedVerblunsky (spectralRawVerblunsky p) j‖ < 1 := by
          rw [norm_modifiedVerblunsky]
          exact norm_finiteVerblunsky_lt_one (fun i => norm_unitPoint (p.1 i)) hD hW (by omega)
        rw [szegoPhi_succ_one_factor]
        refine mul_ne_zero (ih (by omega)) (sub_ne_zero.mpr ?_)
        intro h
        rw [← h, norm_one] at hlt
        exact (lt_irrefl 1) hlt
  intro j hj
  by_cases h : j ≤ n
  · exact hPrefix j h
  · obtain rfl : j = n+1 := by omega
    rw [spectralRawVerblunsky_monic_eval hD hW]
    exact norm_ne_zero_iff.mp (norm_spectralMonic_at_one p.1 ▸ norm_ne_zero_iff.mpr hChar)

theorem ae_jacobiGammaRaw_polynomial_eq_modifiedSzego {β δ : ℝ}
    (hβ : 0 < β) (hδ : 0 ≤ δ) (n : ℕ) :
    ∀ᵐ p ∂jacobiGammaRawSourceLaw β δ n, ∀ z : ℂ,
      q p.1 z = (modifiedSzegoPair (spectralRawModifiedVerblunsky p) z (n+1)).1 := by
  have hAc : jacobiGammaRawSourceLaw β δ n ≪ spectralGammaRawSourceLaw β n := by
    rw [jacobiGammaRawSourceLaw_eq_withDensity hβ hδ]
    exact withDensity_absolutelyContinuous _ _
  filter_upwards [hAc.ae_le (ae_spectralGammaRaw_regular hβ n)] with p hp z
  have hNorm := modifiedSzegoPair_eq_normalized (spectralRawVerblunsky p) z
    (spectralRawVerblunsky_phi_at_one_ne_zero hp.2.1 hp.2.2.1 hp.2.2.2)
  change q p.1 z = (modifiedSzegoPair (modifiedVerblunsky (spectralRawVerblunsky p)) z (n+1)).1
  rw [hNorm, q, Finset.prod_div_distrib,
    spectralRawVerblunsky_monic_eval hp.2.1 hp.2.2.1,
    spectralRawVerblunsky_monic_eval hp.2.1 hp.2.2.1]

theorem measurePreserving_jacobiGammaRaw_angles {β δ : ℝ} (hβ : 0 < β) (n : ℕ) :
    MeasurePreserving Prod.fst (jacobiGammaRawSourceLaw β δ n) (jacobiLaw β δ (n+1)) := by
  let := spectralGammaRawWeightLaw_isProbabilityMeasure (half_pos hβ) (n+1)
  exact measurePreserving_fst

end SineBetaMom

end
