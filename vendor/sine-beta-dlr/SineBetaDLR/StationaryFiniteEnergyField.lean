module

public import SineBetaDLR.FiniteEnergyAveragedDivergence
public import SineBetaDLR.FiniteEnergyMeanLimitBounds
public import SineBetaDLR.StationaryTruncatedFieldLift
public import SineBetaDLR.StripWeakAveragingLimit
public import SineBetaDLR.EnergyUnitIntensity

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaDLR

noncomputable section

variable (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)]

private structure DivergenceLimitTest where
  radius : ℕ
  testIndex : ℕ
  coefficient : Configuration → ℝ
  measurable_coefficient : Measurable coefficient
  bound : ℝ
  coefficient_le_bound : ∀ γ, ‖coefficient γ‖ ≤ bound

private theorem fieldCovariant_of_fieldPairShift (P : PointProcess)
    (F : Configuration × Plane → Plane)
    (h : ∀ t : ℝ, F ∘ fieldPairShift t =ᵐ[(P : Measure Configuration).prod volume] F) :
    ∀ t : ℝ, ∀ᵐ p ∂(P : Measure Configuration).prod (volume : Measure Plane),
      F (p.1.translate t,p.2) = F (p.1,p.2 + onAxis t) := by
  intro t
  let μ := (P : Measure Configuration).prod (volume : Measure Plane)
  let ψ := fun p : Configuration × Plane => (p.1, p.2 + onAxis t)
  have hψ : MeasurePreserving ψ μ μ :=
    (MeasurePreserving.id (P : Measure Configuration)).prod
      (measurePreserving_add_right (volume : Measure Plane) (onAxis t))
  have hh : ∀ᵐ z ∂μ.map ψ, F (fieldPairShift t z) = F z := by
    rw [hψ.map_eq]
    exact h t
  filter_upwards [ae_of_ae_map hψ.measurable.aemeasurable hh] with p hp
  change F (p.1.translate t, p.2 + onAxis t - onAxis t) = F (p.1, p.2 + onAxis t) at hp
  rwa [add_sub_cancel_right] at hp

/-- Finite energy and stationarity yield a stationary coupling with an actual
divergence-compatible field and finite expected fixed-cutoff energy. -/
theorem exists_stationary_finiteEnergy_fieldLaw (hq : 1 ≤ q) (hq₂ : q < 2)
    (P : PointProcess) (hS : IsStationary P) (hP : processEnergy q P < ⊤) :
    ∃ Q : Measure (ConfigFieldCode q),
      IsProbabilityMeasure Q ∧ Q.map Prod.fst = (P : Measure Configuration) ∧
      (∀ᵐ z ∂Q, DivergenceCompatible z.1 (fun X => borelLocalFieldRepresentative q (z.2,X))) ∧
      (∀ t : ℝ, Q.map ((configFieldHorizontalAction q).act t) = Q) ∧
      (∫⁻ z, selectedStripNorm q 1 z ∂Q) < ⊤ := by
  obtain ⟨g, hg, hgP⟩ := exists_measurable_field_near_pointEnergy q hq hq₂ P hP
    (by norm_num : (0 : ℝ) < 1)
  let μ := selectedFieldLaw q P g
  let μP := (P : Measure Configuration)
  let G := selectedCutoffGood q
  let R := fun n : ℕ => (n : ℝ) + 1
  let ε := selectedFieldCutoff
  have hε : 0 < ε := by norm_num [ε, selectedFieldCutoff]
  have hR (n : ℕ) : 0 < R n := by dsimp [R]; positivity
  let := selectedFieldLaw_probability q P hg
  have hm := selectedFieldLaw_fst q P hg
  have hD := ae_goodEnergy_selectedFieldLaw q P hg (hgP.mono fun _ h => h.1)
  have hw := aemeasurable_pointEnergy q hq hq₂ μP
  have ha := ae_almost_selectedFieldLaw q P hg hw (hgP.mono fun _ h => h.2.le)
  have hGlim := tendsto_measure_selectedCutoffGood_of_almost q hq hq₂ P μ hm hw hP hD ha
  have hBudget : selectedBudgetExpectation q P g < ⊤ :=
    lintegral_selectedCutoffBudget_lt_top q hq hq₂ P μ hm hw hP hD ha
  have hGood : Tendsto (fun n => μP.real {γ | selectedFieldPair q g γ ∈ G n}) atTop (𝓝 1) := by
    have hPair : Measurable (fun γ : Configuration => (γ,g γ)) := measurable_id.prodMk hg
    have he (n : ℕ) : μP {γ | selectedFieldPair q g γ ∈ G n} = μ (G n) := by
      unfold μ selectedFieldLaw
      rw [Measure.map_apply hPair (measurableSet_selectedCutoffGood q n)]
      rfl
    simpa only [Measure.real_def, he, ENNReal.toReal_one, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hGlim
  have hI := unitIntensity_of_stationary_processEnergy_lt_top hq hq₂ P hS hP
  let U := finiteEnergyMean q g
  let hU (n m : ℕ) := memLp_finiteEnergyMean q P hS hg hBudget n (r := (m : ℝ)+1) (by positivity)
  let B := fun m : ℕ =>
    Real.sqrt ((ENNReal.ofReal (4 * Real.pi * ((m : ℝ)+1) * ((m : ℝ)+2)) *
      selectedBudgetExpectation q P g).toReal)
  have hB (m : ℕ) : ∀ᶠ n : ℕ in atTop, ‖(hU n m).toLp (U n)‖ ≤ B m :=
    Eventually.of_forall (fun n =>
      norm_finiteEnergyMean_toLp_le q P hS hg hBudget n m (by positivity) le_rfl)
  have hShift (t : ℝ) (m k : ℕ) (hh : (m : ℝ) + 1 + |t| ≤ (k : ℝ)+1) :
      Tendsto (fun n => ‖fieldStripLpShift P hS t hh ((hU n k).toLp (U n)) -
        (hU n m).toLp (U n)‖) atTop (𝓝 0) :=
    tendsto_finiteEnergyMean_shift_defect q P hS hg hBudget t (by positivity) (by positivity) hh
  let φ := fun i : DivergenceLimitTest => determiningBallTest i.radius i.testIndex
  let ℓ := fun i : DivergenceLimitTest =>
    weakDivergenceFunctional μP ((i.radius : ℝ)+1) i.coefficient i.measurable_coefficient
      i.bound i.coefficient_le_bound (φ i) ((φ i).smooth.of_le (by norm_num)) (φ i).hasCompactSupport
  let a := fun i : DivergenceLimitTest =>
    ∫ γ, i.coefficient γ * smearedChargeRHS ε (φ i) γ ∂μP
  have hTest (i : DivergenceLimitTest) :
      Tendsto (fun n => ℓ i ((hU n i.radius).toLp (U n))) atTop (𝓝 (a i)) := by
    have ht := tendsto_integral_averagedGoodWeight_smearedChargeRHS q P hS hI hg G
      (measurableSet_selectedCutoffGood q) R hR hGood hε (φ i).smooth.continuous
      (φ i).hasCompactSupport i.measurable_coefficient i.coefficient_le_bound
    apply ht.congr
    intro n
    have hRaw := lintegral_averagedFieldIntegrand_good_le q P hS hg n i.radius
      (r := (i.radius : ℝ)+1) (s := 0) (by positivity) le_rfl (by simp)
    simp only [add_zero] at hRaw
    have hf := hRaw.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hBudget)
    have hs := (φ i).support_subset.trans (closedBall_subset_strip le_rfl)
    exact (weakDivergenceFunctional_averagedFieldMean q P hS hq₂ hg (hR n)
      i.coefficient i.measurable_coefficient i.bound i.coefficient_le_bound (φ i).smooth
      (φ i).hasCompactSupport hs hf (hU n i.radius)).symm
  obtain ⟨F, hF, hLF, _, hCov, hℓ⟩ := exists_measurable_stripField_of_approximation P hS U hU B hB hShift
    DivergenceLimitTest.radius ℓ a hTest
  have hDF := ae_smearedDivergenceCompatible_of_weak_constraints μP ε hε F hF hLF
    (fun n j b hb M hM => hℓ ⟨n, j, b, hb, M, hM⟩)
  exact exists_stationary_truncatedField_lift q hq hq₂ P hS F hF hε hLF hDF
    (fieldCovariant_of_fieldPairShift P F hCov)

end
end SineBetaDLR
end
