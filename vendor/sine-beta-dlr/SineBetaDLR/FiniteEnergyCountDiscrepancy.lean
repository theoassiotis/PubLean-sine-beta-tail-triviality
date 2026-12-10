module

public import SineBetaDLR.StationaryFiniteEnergyField
public import SineBetaDLR.StationaryRectangleVariance
public import SineBetaDLR.ShortIntervalCountMoment

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaDLR
noncomputable section

private theorem count_Icc_zero_mono (γ : Configuration) {L U : ℝ} (hLU : L ≤ U) :
    γ.count (Icc 0 L) ≤ γ.count (Icc 0 U) := by
  have hLU' : Icc (0 : ℝ) L ⊆ Icc 0 U := Icc_subset_Icc le_rfl hLU
  have h := measure_mono (μ := γ.measure) hLU'
  rw [γ.measure_eq_count measurableSet_Icc (Metric.isBounded_Icc 0 L),
    γ.measure_eq_count measurableSet_Icc (Metric.isBounded_Icc 0 U)] at h
  exact_mod_cast h

private theorem countDiscrepancySecondMoment_lt_two_le (P : PointProcess)
    (hFin : (∫⁻ γ, ENNReal.ofReal ((γ.count (Icc 0 2) : ℝ) ^ 2) ∂(P : Measure Configuration)) < ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L → L ≤ 2 →
      countDiscrepancySecondMoment P 0 L ≤ ENNReal.ofReal (C * L) := by
  let f := fun γ : Configuration => ENNReal.ofReal ((γ.count (Icc 0 2) : ℝ) ^ 2)
  let M := (∫⁻ γ, f γ ∂(P : Measure Configuration)).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hf : Measurable f :=
    (((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
      (Configuration.measurable_count measurableSet_Icc)).pow_const 2).ennreal_ofReal
  refine ⟨2*M+8, by positivity, ?_⟩
  intro L h₁ h₂
  calc
    _ ≤ ∫⁻ γ, (2 : ℝ≥0∞) * f γ + ENNReal.ofReal 8 ∂(P : Measure Configuration) := by
      unfold countDiscrepancySecondMoment
      apply lintegral_mono
      intro γ
      rw [sub_zero, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
      have hn : (γ.count (Icc 0 L) : ℝ) ≤ (γ.count (Icc 0 2) : ℝ) := by
        exact_mod_cast count_Icc_zero_mono γ h₂
      have ha := (sq_le_sq₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mpr hn
      have hb := (sq_le_sq₀ (by linarith : 0 ≤ L) (by norm_num : (0 : ℝ) ≤ 2)).mpr h₂
      dsimp only [f]
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_add (by positivity) (by norm_num : (0 : ℝ) ≤ 8)]
      apply ENNReal.ofReal_le_ofReal
      nlinarith [sq_nonneg ((γ.count (Icc 0 L) : ℝ) + L)]
    _ = ENNReal.ofReal (2*M+8) := by
      rw [lintegral_add_left (hf.const_mul 2), lintegral_const_mul _ hf, lintegral_const,
        measure_univ, mul_one]
      have hM' : ENNReal.ofReal M = ∫⁻ γ, f γ ∂(P : Measure Configuration) :=
        ENNReal.ofReal_toReal hFin.ne
      rw [← hM', show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_add (by positivity) (by norm_num : (0 : ℝ) ≤ 8)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right (by positivity) h₁)

/-- Proposition 2.7(b) and (c) from the exact divergence-compatible process
energy. The large-window flux estimate and the short-window packing cover
all bounded intervals, including the zero-length case. -/
theorem countDiscrepancies_of_stationary_finiteEnergy {q : ℝ} (hq : 1 ≤ q) (hq₂ : q < 2)
    (P : PointProcess) (hS : IsStationary P) (hP : processEnergy q P < ⊤) :
    UnitIntensity P ∧ LinearCountDiscrepancy P ∧ SublinearCountDiscrepancy P := by
  let : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr hq⟩
  obtain ⟨Q, hProb, hMarg, hD, hStat, hFin⟩ := exists_stationary_finiteEnergy_fieldLaw q hq hq₂ P hS hP
  let := hProb
  let ε := selectedFieldCutoff
  have hε : 0 < ε := by norm_num [ε, selectedFieldCutoff]
  have hε1 : ε ≤ 1 := by norm_num [ε, selectedFieldCutoff]
  have hFinite : StationaryRectangleVariance.expectedFieldMeasure q Q ε (strip 1) < ⊤ := by
    rw [StationaryRectangleVariance.expectedFieldMeasure_apply q Q ε (measurableSet_strip 1)]
    exact hFin
  have hI := unitIntensity_of_stationary_processEnergy_lt_top hq hq₂ P hS hP
  have hSub := StationaryRectangleVariance.sublinearCountDiscrepancy_of_stationary_fieldLaw
    q Q hStat hq hq₂ hε hε1 hFinite hD P hMarg
  have hCount a b := StationaryRectangleVariance.marginal_countSquareMoment_lt_top
    q Q hStat hq hq₂ hε hFinite hD P hMarg a b
  obtain ⟨Cs, hCs, hs⟩ := shortInterval_countDiscrepancySecondMoment_le_translates hS hI (hCount 0 1)
  obtain ⟨Cm, hCm, hm⟩ := countDiscrepancySecondMoment_lt_two_le P (hCount 0 2)
  obtain ⟨Ct, hCt, ht⟩ := StationaryRectangleVariance.exists_large_linear_countDiscrepancy
    q Q hStat hq hq₂ hε hε1 hFinite hD P hMarg
  refine ⟨hI, ⟨Cs + Cm + Ct, by positivity, ?_⟩, hSub⟩
  intro a b hab
  have hLen : 0 ≤ b-a := sub_nonneg.mpr hab
  by_cases hs₁ : b-a ≤ 1
  · exact (hs a b hab hs₁).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (by linarith) hLen))
  by_cases hl : 2 ≤ b-a
  · exact (ht a b hl).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (by linarith) hLen))
  have he := countDiscrepancySecondMoment_translate hS a (b-a)
  rw [add_sub_cancel] at he
  rw [he]
  exact (hm (b-a) (by linarith) (by linarith)).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (by linarith) hLen))

theorem IsSolution.countDiscrepancies {q β : ℝ} {P : PointProcess}
    (hP : IsSolution q β P) (hq : 1 ≤ q) (hq₂ : q < 2) :
    UnitIntensity P ∧ LinearCountDiscrepancy P ∧ SublinearCountDiscrepancy P :=
  countDiscrepancies_of_stationary_finiteEnergy hq hq₂ P hP.1 hP.2.1

/-- Proposition 2.7(d) is already included in canonical DLR. A single
cutoff threshold in `IsMoveLimit` controls the entire fixed-count fibre. -/
theorem CanonicalDLR.ae_exists_moveLimit {β : ℝ} {P : PointProcess}
    (hP : CanonicalDLR β P) (Λ : Window) :
    ∀ᵐ γ ∂(P : Measure Configuration), ∃ M : Configuration → ℝ,
      IsMoveLimit Λ γ M ∧ 0 < partition β Λ γ M ∧ partition β Λ γ M < ⊤ := by
  obtain ⟨A, K, _, hA, _, _, hEq, _⟩ := hP.2 Λ
  filter_upwards [hA] with γ hγ
  obtain ⟨M, hm, hpos, hfin, _⟩ := hEq γ hγ
  exact ⟨M, hm, hpos, hfin⟩

end
end SineBetaDLR
end
