module

public import SineBetaDLR.ExteriorNormalization
public import SineBetaDLR.DilationIntegrals

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Classical ENNReal BigOperators

namespace SineBetaDLR

noncomputable section

/-- The interval window of Sections 3–7, for positive length. -/
def intervalWindow (L : ℝ) (hL : 0 < L) : Window where
  carrier := box L
  measurable := by simp [box, hL]
  bounded := by simpa only [box, ite_eq_left hL] using Metric.isBounded_Icc (0 : ℝ) L
  volume_pos := by simp [box, hL, Real.volume_Icc]

theorem isCompact_box (L : ℝ) : IsCompact (box L) := by
  by_cases hL : 0 < L <;> simp [box, hL, isCompact_Icc]

theorem continuous_intervalPotential {L : ℝ} (hL : 0 < L) :
    Continuous (intervalPotential L) := by
  rw [show intervalPotential L = (fun x =>
      L - x * Real.log x - (L - x) * Real.log (L - x)) from funext (intervalPotential_eq hL)]
  exact (continuous_const.sub Real.continuous_mul_log).sub
    (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))

/-- The compensating potential in Section 4.2 before taking a difference. -/
def compensatedExteriorPotential (L : ℝ) (hL : 0 < L) (r : ℕ → Configuration)
    (n : Configuration → ℕ) (ξ η : Configuration) : ℝ :=
  (exteriorPotential (intervalWindow L hL) r n ξ η).toReal +
    ∫ x in box L, intervalPotential L x ∂η.measure

theorem measurable_compensatedExteriorPotential (L : ℝ) (hL : 0 < L)
    (r : ℕ → Configuration) {n : Configuration → ℕ} (hn : Measurable n) :
    Measurable (Function.uncurry (compensatedExteriorPotential L hL r n)) :=
  (measurable_exteriorPotential (intervalWindow L hL) r hn).ereal_toReal.add
    ((measurable_integral_restrict (intervalWindow L hL).measurable
      (continuous_intervalPotential hL).measurable).comp measurable_snd)

/-- The bulk and boundary decomposition of the conditional energy, (29). -/
theorem interiorHamiltonian_add_exteriorPotential {L : ℝ} (hL : 0 < L)
    (r : ℕ → Configuration) (n : Configuration → ℕ) (ξ η : Configuration)
    (hη : η ∈ Configuration.Inside (box L)) (hs : η.Simple) :
    (interiorHamiltonian (intervalWindow L hL) η).toReal +
        (exteriorPotential (intervalWindow L hL) r n ξ η).toReal =
      (intrinsicEnergy L η).toReal / 2 + compensatedExteriorPotential L hL r n ξ η -
        backgroundEnergy L / 2 := by
  have hRestr : η.measure.restrict (box L) = η.measure :=
    Measure.restrict_eq_self_of_ae_mem hη
  simp only [compensatedExteriorPotential, interiorHamiltonian, intrinsicEnergy, hs, hη,
    and_self, ite_true, EReal.toReal_coe, intervalWindow, hRestr]
  ring

theorem compensatedExteriorPotential_bounded_of_mem {L : ℝ} (hL : 0 < L)
    (r : ℕ → Configuration) (n : Configuration → ℕ) (ξ : Configuration)
    (hr : r (n ξ) ∈ Configuration.fibre (box L) (n ξ))
    (hξ : ξ ∈ exteriorUniformSet (intervalWindow L hL) r n) :
    ∃ C : ℝ, ∀ η ∈ Configuration.fibre (box L) (n ξ),
      |compensatedExteriorPotential L hL r n ξ η| ≤ C := by
  let Λ := intervalWindow L hL
  obtain ⟨B, hB⟩ := exteriorPotential_bounded_of_mem Λ (isCompact_box L) r n ξ hr hξ
  have hRange : IsCompact (intervalPotential L '' box L) :=
    (isCompact_box L).image (continuous_intervalPotential hL)
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hRange.isBounded
  refine ⟨B + (n ξ : ℝ) * C, fun η hη => ?_⟩
  have hInt : |∫ x in box L, intervalPotential L x ∂η.measure| ≤ (n ξ : ℝ) * C := by
    have hηm : η.measure.restrict (box L) = η.measure :=
      Measure.restrict_eq_self_of_ae_mem hη.1
    rw [hηm]
    obtain ⟨x, hx⟩ := Configuration.exists_tuple_of_mem_fibre Λ.measurable hη
    rw [← hx, Configuration.integral_ofTuple]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simpa only [Real.norm_eq_abs, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] using
      (Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin (n ξ)))) =>
        hC (intervalPotential L (x i)) (mem_image_of_mem _ (x i).property))
  exact (abs_add_le _ _).trans (add_le_add (hB η hη) hInt)

def boundaryPotentialDomain (L : ℝ) (hL : 0 < L) (r : ℕ → Configuration)
    (n : Configuration → ℕ) : Set (Configuration × Configuration × Configuration) :=
  {p | p.1 ∈ exteriorUniformSet (intervalWindow L hL) r n ∧
    p.2.1 ∈ Configuration.fibre (box L) (n p.1) ∧
    p.2.2 ∈ Configuration.fibre (box L) (n p.1)}

theorem measurableSet_boundaryPotentialDomain (L : ℝ) (hL : 0 < L)
    (r : ℕ → Configuration) {n : Configuration → ℕ} (hn : Measurable n) :
    MeasurableSet (boundaryPotentialDomain L hL r n) := by
  let Λ := intervalWindow L hL
  have hs : MeasurableSet (box L) := Λ.measurable
  have hOut : Measurable (Prod.fst :
      Configuration × Configuration × Configuration → Configuration) := measurable_fst
  have hN := hn.comp hOut
  exact ((measurableSet_exteriorUniformSet Λ r hn).preimage hOut).inter
    ((Configuration.measurableSet_fibre_variable hs measurable_snd.fst hN).inter
      (Configuration.measurableSet_fibre_variable hs measurable_snd.snd hN))

/-- The jointly measurable exterior energy change (30), extended by zero
outside the good exterior set and its matched pair of fibres. -/
def boundaryPotential (L : ℝ) (hL : 0 < L) (r : ℕ → Configuration)
    (n : Configuration → ℕ) : Configuration × Configuration × Configuration → ℝ :=
  (boundaryPotentialDomain L hL r n).indicator (fun p =>
    compensatedExteriorPotential L hL r n p.1 p.2.2 -
      compensatedExteriorPotential L hL r n p.1 p.2.1)

theorem measurable_boundaryPotential (L : ℝ) (hL : 0 < L) (r : ℕ → Configuration)
    {n : Configuration → ℕ} (hn : Measurable n) :
    Measurable (boundaryPotential L hL r n) := by
  have hF := measurable_compensatedExteriorPotential L hL r hn
  have hR : Measurable (fun p : Configuration × Configuration × Configuration =>
      (p.1, p.2.2)) := measurable_fst.prodMk measurable_snd.snd
  have hL' : Measurable (fun p : Configuration × Configuration × Configuration =>
      (p.1, p.2.1)) := measurable_fst.prodMk measurable_snd.fst
  have hRight := hF.comp hR
  have hLeft := hF.comp hL'
  simp only [Function.comp_def, Function.uncurry] at hRight hLeft
  unfold boundaryPotential
  exact (hRight.sub hLeft).indicator (measurableSet_boundaryPotentialDomain L hL r hn)

theorem boundaryPotential_eq_move_add_compensation {L : ℝ} (hL : 0 < L)
    (r : ℕ → Configuration) (n : Configuration → ℕ) (ξ X η : Configuration)
    (hξ : ξ ∈ exteriorUniformSet (intervalWindow L hL) r n)
    (hX : X ∈ Configuration.fibre (box L) (n ξ))
    (hη : η ∈ Configuration.fibre (box L) (n ξ)) :
    boundaryPotential L hL r n (ξ, X, η) =
      ((exteriorPotential (intervalWindow L hL) r n ξ η).toReal -
        (exteriorPotential (intervalWindow L hL) r n ξ X).toReal) +
      ((∫ x, intervalPotential L x ∂η.measure) - ∫ x, intervalPotential L x ∂X.measure) := by
  have hηm : η.measure.restrict (box L) = η.measure :=
    Measure.restrict_eq_self_of_ae_mem hη.1
  have hXm : X.measure.restrict (box L) = X.measure :=
    Measure.restrict_eq_self_of_ae_mem hX.1
  have hDomain : (ξ, X, η) ∈ boundaryPotentialDomain L hL r n := ⟨hξ, hX, hη⟩
  rw [boundaryPotential, indicator_of_mem hDomain, compensatedExteriorPotential,
    compensatedExteriorPotential, hηm, hXm]
  ring

theorem boundaryPotential_eq_of_reference {L : ℝ} (hL : 0 < L)
    {r r' : ℕ → Configuration} {n : Configuration → ℕ} {ξ X η : Configuration}
    (hr : r (n ξ) ∈ Configuration.fibre (box L) (n ξ))
    (hr' : r' (n ξ) ∈ Configuration.fibre (box L) (n ξ))
    (hξ : ξ ∈ exteriorUniformSet (intervalWindow L hL) r n)
    (hξ' : ξ ∈ exteriorUniformSet (intervalWindow L hL) r' n)
    (hX : X ∈ Configuration.fibre (box L) (n ξ))
    (hη : η ∈ Configuration.fibre (box L) (n ξ)) :
    boundaryPotential L hL r n (ξ, X, η) = boundaryPotential L hL r' n (ξ, X, η) := by
  rw [boundaryPotential_eq_move_add_compensation hL r n ξ X η hξ hX hη,
    boundaryPotential_eq_move_add_compensation hL r' n ξ X η hξ' hX hη,
    exteriorPotential_sub_eq_of_reference (Λ := intervalWindow L hL)
      (isCompact_box L) hr hr' hξ hξ' hX hη]

theorem integrable_intrinsicEnergy_exteriorGibbs {β L : ℝ} (hβ : 0 < β) (hL : 0 < L)
    (r : ℕ → Configuration) {n : Configuration → ℕ} (hn : Measurable n)
    (ξ : Configuration) (hr : r (n ξ) ∈ Configuration.fibre (box L) (n ξ))
    (hξ : ξ ∈ exteriorUniformSet (intervalWindow L hL) r n) :
    Integrable (fun η => (intrinsicEnergy L η).toReal)
      (exteriorGibbsMeasure β (intervalWindow L hL) r n ξ) := by
  let Λ := intervalWindow L hL
  let μ := exteriorGibbsMeasure β Λ r n ξ
  let _ : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure (exteriorGibbsKernel β Λ r hn ξ)
    infer_instance
  have hZ := exteriorPartition_pos_lt_top_of_mem hβ Λ (isCompact_box L) r hn ξ hr hξ
  have hAC : μ ≪ binomial Λ (n ξ) := by
    unfold μ exteriorGibbsMeasure
    dsimp only
    rw [ite_eq_left hZ]
    exact (withDensity_absolutelyContinuous _ _).smul_left _
  have hFibre := hAC.ae_le (ae_binomial_mem_fibre Λ (n ξ))
  have hSimple := hAC.ae_le (ae_binomial_simple Λ (n ξ))
  have hInt := integrable_conditionalHamiltonian hβ Λ (isCompact_box L) r hn ξ hr hξ
  obtain ⟨C, hC⟩ := compensatedExteriorPotential_bounded_of_mem hL r n ξ hr hξ
  have hComp : Integrable (compensatedExteriorPotential L hL r n ξ) μ := by
    apply (integrable_const (μ := μ) C).mono'
      ((measurable_compensatedExteriorPotential L hL r hn).comp
        measurable_prodMk_left).aestronglyMeasurable
    filter_upwards [hFibre] with η hη
    simpa only [Real.norm_eq_abs, Function.comp_def, Function.uncurry] using hC η hη
  apply ((hInt.sub hComp).add (integrable_const (backgroundEnergy L / 2))).const_mul 2 |>.congr
  filter_upwards [hFibre, hSimple] with η hη hs
  have h := interiorHamiltonian_add_exteriorPotential hL r n ξ η hη.1 hs
  change 2 * ((interiorHamiltonian Λ η).toReal + (exteriorPotential Λ r n ξ η).toReal -
    compensatedExteriorPotential L hL r n ξ η + backgroundEnergy L / 2) =
      (intrinsicEnergy L η).toReal
  linarith

end

end SineBetaDLR

end
