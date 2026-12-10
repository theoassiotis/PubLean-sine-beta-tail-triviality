module

public import SineBetaMom.FiniteFactorial
public import SineBetaMom.CorrelationPrefactor
public import SineBetaMom.Statements
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace SineBetaMom

private theorem circularWeight_translate {N : ℕ} (β t : ℝ) (x : Angles N) :
    circularWeight β (fun i => x i+t) = circularWeight β x := by
  simp only [circularWeight, unitPoint_add, ← sub_mul, norm_mul, norm_unitPoint, mul_one]

/-- Simultaneous angle translation preserves the finite periodic density. -/
theorem finiteCorrelationPeriodic_translate {β : ℝ} (hβ : 0 ≤ β) (N m : ℕ) (t : ℝ) (x : Angles m) :
    finiteCorrelationPeriodic β N m (fun i => x i+t) = finiteCorrelationPeriodic β N m x := by
  unfold finiteCorrelationPeriodic
  congr 1
  have hF : Measurable (fun θ : Angles (N-m) => circularWeight β
      (Fin.addCases (fun i => x i+t) θ)) := by
    apply (continuous_circularWeight hβ _).measurable.comp
    refine Measurable.of_eval fun k => Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simpa only [Fin.addCases_left] using
        (measurable_const : Measurable (fun _ : Angles (N-m) => x i+t))
    · simpa only [Fin.addCases_right] using (measurable_pi_apply j : Measurable (fun θ : Angles (N-m) => θ j))
  rw [← integral_rotateAngles (N-m) t hF]
  apply integral_congr_ae
  filter_upwards with θ
  rw [circularWeight_addCases, circularWeight_addCases, circularWeight_translate, circularWeight_rotate]
  simp only [characteristic_rotate_unitPoint]

private theorem finiteAngularFactorialMeasure_one_mass {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) :
    finiteAngularFactorialMeasure β N 1 univ = N := by
  let := circularLaw_isProbabilityMeasure hβ N
  unfold finiteAngularFactorialMeasure
  rw [Measure.finsetSum_apply]
  have hu (i : Fin 1 ↪ Fin N) : (circularLaw β N).map (fun θ => θ ∘ i) univ = 1 := by
    have hm : Measurable (fun θ : Angles N => θ ∘ i) := Measurable.of_eval fun j => measurable_pi_apply (i j)
    rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ]
  simp only [hu, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_embedding_eq,
    Fintype.card_fin, Nat.descFactorial_one]

private theorem anglesVolume_one_univ : anglesVolume 1 univ = ENNReal.ofReal (2*Real.pi) := by
  unfold anglesVolume
  rw [Measure.pi_univ]
  simp only [Fin.prod_univ_one, angleVolume, Measure.restrict_apply_univ, angleInterval, Real.volume_Ico]
  ring_nf

private theorem finiteCorrelationPeriodic_nonneg {β : ℝ} (hβ : 0 ≤ β) (N m : ℕ) (x : Angles m) :
    0 ≤ finiteCorrelationPeriodic β N m x := by
  unfold finiteCorrelationPeriodic
  refine mul_nonneg (div_nonneg ?_ (circularZ_pos hβ _).le)
    (integral_nonneg fun _ => circularWeight_nonneg ..)
  unfold correlationCombinatorialFactor
  positivity

/-- A direct normalization check of the one-point density in radians. -/
theorem finiteCorrelationPeriodic_one_eq {β : ℝ} (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N)
    (x : Angles 1) : finiteCorrelationPeriodic β N 1 x = (N : ℝ)/(2*Real.pi) := by
  let d := finiteCorrelationPeriodic β N 1 (fun _ => 0)
  have hAll (x : Angles 1) : finiteCorrelationPeriodic β N 1 x = d := by
    have h := finiteCorrelationPeriodic_translate hβ N 1 (x 0) (fun _ => 0)
    have he : (fun _ : Fin 1 => (0 : ℝ)+x 0) = x := by
      funext j
      simp [Subsingleton.elim j (0 : Fin 1)]
    exact he ▸ h
  have hmass := finiteAngularFactorialMeasure_one_mass hβ N
  rw [finiteAngularFactorialMeasure_eq_withDensity hβ N 1 hN, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at hmass
  simp_rw [hAll] at hmass
  rw [lintegral_const, anglesVolume_one_univ] at hmass
  have hr := congrArg ENNReal.toReal hmass
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (finiteCorrelationPeriodic_nonneg hβ N 1 _),
    ENNReal.toReal_ofReal Real.two_pi_pos.le, ENNReal.toReal_natCast] at hr
  rw [hAll, eq_div_iff Real.two_pi_pos.ne']
  exact hr

/-- The intensity on the scaled principal chart is exactly per unit length. -/
theorem finiteScaledCorrelation_one_eq {β : ℝ} (hβ : 0 ≤ β) {N : ℕ} (hN : 0 < N)
    (x : Angles 1) (hx : x 0 ∈ spatialInterval N) :
    finiteScaledCorrelation β N 1 x = (2*Real.pi)⁻¹ := by
  have hx' : x ∈ Set.pi univ (fun _ : Fin 1 => spatialInterval N) :=
    Set.mem_pi.mpr fun i _ => by simpa [Subsingleton.elim i (0 : Fin 1)] using hx
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [finiteScaledCorrelation, indicator_of_mem hx', finiteCorrelationPeriodic_one_eq hβ hN,
    Nat.cast_one, Real.rpow_neg hNr.le, Real.rpow_one]
  field_simp [hNr.ne']

                                                                   
                                                                   
theorem correlationConstantDysonProposal_one_of_lemma2_6 {β : ℝ} (hβ : 0 < β)
    (hOnePoint : lemma2_6) : correlationConstantDysonProposal β 1 = (2*Real.pi)⁻¹ := by
  have hExp : 0 < (1 : ℝ) * β / 2 := by positivity
  have hAsymptotic := hOnePoint β ((1 : ℝ) * β / 2) hβ hExp.le
  have h := tendsto_correlationPrefactor_of_onePoint hβ 1 (by simpa only [Nat.cast_one] using hAsymptotic)
  have h' : Tendsto (fun _ : ℕ => (2*Real.pi)⁻¹) atTop
      (𝓝 (correlationConstantDysonProposal β 1)) := by
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℕ)] with N hN
    let x : Angles 1 := fun _ => 0
    let hm : 0 < (1 : ℕ) := Nat.zero_lt_succ 0
    have hPF := prove_proposition2_5 β N 1 hm hβ hN x
    have hC : circularWeight β x = 1 := by
      simp [circularWeight, pairProduct]
    have hE : Finset.univ.erase (⟨0, hm⟩ : Fin 1) = ∅ := by
      ext i
      have hi : i = ⟨0, hm⟩ := Subsingleton.elim ..
      simp [hi]
    let := jacobiLaw_isProbabilityMeasure hβ.le (δ := (1 : ℝ)*β/2) (by positivity) (N-1)
    rw [finiteCorrelationPeriodic_one_eq hβ.le (by omega), hC, mul_one, hE] at hPF
    simp only [Nat.cast_one, Finset.prod_empty, integral_const, probReal_univ, one_smul, mul_one] at hPF
    have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    simp only [Nat.cast_one]
    rw [show β*(1 : ℝ)/2*(1-1)+1 = 1 by ring, Real.rpow_one, ← hPF]
    field_simp [hNr.ne', Real.pi_ne_zero]
  exact tendsto_nhds_unique h' tendsto_const_nhds

/-- The limiting formula gives the same one-point intensity everywhere. -/
theorem correlationFormula_one_eq_inv_two_pi {β : ℝ} (hβ : 0 < β) (hOnePoint : lemma2_6)
    (hm : 0 < (1 : ℕ)) (P : PhaseModel) [IsProbabilityMeasure P.law]
    (ζ : P.Sample → ℂ → ℂ) (x : Angles 1) :
    correlationFormula hm P ζ β (correlationConstantDysonProposal β 1) x = (2*Real.pi)⁻¹ := by
  have hE : Finset.univ.erase (anchor hm) = ∅ := by
    ext i
    simp [Subsingleton.elim i (anchor hm)]
  rw [correlationFormula, correlationConstantDysonProposal_one_of_lemma2_6 hβ hOnePoint]
  simp only [correlationFactor, correlationWeight, hE, Finset.prod_empty, integral_const,
    probReal_univ, one_smul]
  simp [pairProduct]

end SineBetaMom

end
