module

public import SineBetaDLR.CountingIntegrals
public import SineBetaDLR.ConfigurationVague
public import SineBetaDLR.PeriodicEnergy

/-! # The log-sine Gibbs density on the centered fundamental cell -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators

namespace SineBetaDLR
noncomputable section

/-- The actual finite circular law uses this centered half-open cell. -/
def finiteCircularWindow (N : ℕ) (hN : 0 < N) : Window where
  carrier := circularCell N
  measurable := measurableSet_Ico
  bounded := Metric.isBounded_Ico _ _
  volume_pos := by
    rw [circularCell, Real.volume_Ico, ENNReal.ofReal_pos]
    have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    linarith

/-- The log-sine interaction of two bounded counting restrictions. -/
def finiteCircularInteraction (N : ℕ) (S T : Set ℝ) (A B : Configuration) : ℝ :=
  ∫ x, ∫ y, periodicLogSineKernel (N : ℝ) (x - y) ∂(B.measure.restrict T)
    ∂(A.measure.restrict S)

theorem measurable_finiteCircularInteraction (N : ℕ) (S T : Set ℝ)
    (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hbS : Bornology.IsBounded S) (hbT : Bornology.IsBounded T) :
    Measurable (fun p : Configuration × Configuration => finiteCircularInteraction N S T p.1 p.2) := by
  exact measurable_restricted_interaction S T hS hT hbS hbT
    (f := fun p : ℝ × ℝ => periodicLogSineKernel (N : ℝ) (p.1 - p.2)) (by
      unfold periodicLogSineKernel
      fun_prop)

/-- The unordered-pair log-sine energy, expressed by the ordered counting
integral with coefficient one half. The kernel has diagonal value zero. -/
def finiteCircularHamiltonian (N : ℕ) (Λ : Window) (η : Configuration) : ℝ :=
  (1 / 2 : ℝ) * finiteCircularInteraction N Λ.carrier Λ.carrier η η

theorem measurable_finiteCircularHamiltonian (N : ℕ) (Λ : Window) :
    Measurable (finiteCircularHamiltonian N Λ) :=
  ((measurable_finiteCircularInteraction N Λ.carrier Λ.carrier Λ.measurable Λ.measurable
    Λ.bounded Λ.bounded).comp (measurable_id.prodMk measurable_id)).const_mul _

/-- Log-sine Boltzmann weight with the same collision guard as the canonical
real-line Gibbs law. -/
def finiteCircularWeight (β : ℝ) (N : ℕ) (Λ : Window) (M : Configuration → ℝ)
    (η : Configuration) : ℝ≥0∞ :=
  if η.Simple then ENNReal.ofReal (Real.exp (-β * (finiteCircularHamiltonian N Λ η + M η))) else 0

theorem measurable_finiteCircularWeight (β : ℝ) (N : ℕ) (Λ : Window)
    {M : Configuration → ℝ} (hM : Measurable M) : Measurable (finiteCircularWeight β N Λ M) :=
  ((((measurable_finiteCircularHamiltonian N Λ).add hM).const_mul (-β)).exp.ennreal_ofReal).ite
    Configuration.measurableSet_simple measurable_const

private theorem finiteCircular_logSine_zero (N : ℕ) : periodicLogSineKernel (N : ℝ) 0 = 0 := by
  simp [periodicLogSineKernel]

private theorem half_ordered_periodic_sum {n : ℕ} (N : ℕ) (u : Fin n → ℝ) :
    (1 / 2 : ℝ) * (∑ i, ∑ j, periodicLogSineKernel (N : ℝ) (u i - u j)) =
      periodicHamiltonianValue (N : ℝ) u := by
  have hpair (i j : Fin n) : periodicLogSineKernel (N : ℝ) (u i - u j) =
      (if i < j then periodicLogSineKernel (N : ℝ) (u i - u j) else 0) +
      (if j < i then periodicLogSineKernel (N : ℝ) (u i - u j) else 0) := by
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.not_gt]
    · subst j
      simp [finiteCircular_logSine_zero]
    · simp [h, h.not_gt]
  have hrev : (∑ i, ∑ j, if j < i then periodicLogSineKernel (N : ℝ) (u i - u j) else 0) =
      ∑ i, ∑ j, if i < j then periodicLogSineKernel (N : ℝ) (u i - u j) else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [← neg_sub (u i) (u j), periodicLogSineKernel_even]
  have hsum : (∑ i, ∑ j, periodicLogSineKernel (N : ℝ) (u i - u j)) =
      ∑ i, ∑ j, ((if i < j then periodicLogSineKernel (N : ℝ) (u i - u j) else 0) +
        (if j < i then periodicLogSineKernel (N : ℝ) (u i - u j) else 0)) :=
    Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hpair i j))
  rw [hsum]
  simp_rw [Finset.sum_add_distrib, hrev]
  change (1 / 2 : ℝ) * (periodicHamiltonianValue _ u + periodicHamiltonianValue _ u) = _
  ring

theorem finiteCircularHamiltonian_ofTuple {n : ℕ} (N : ℕ) (Λ : Window) (u : Fin n → ℝ)
    (hu : ∀ i, u i ∈ Λ.carrier) :
    finiteCircularHamiltonian N Λ (Configuration.ofTuple u) = periodicHamiltonianValue (N : ℝ) u := by
  have hRestr := Measure.restrict_eq_self_of_ae_mem (ofTuple_mem_fibre u hu).1
  unfold finiteCircularHamiltonian finiteCircularInteraction
  rw [hRestr]
  simp_rw [Configuration.integral_ofTuple]
  exact half_ordered_periodic_sum N u

/-- Translate labelled periodic coordinates by `−N/2` into the centered cell. -/
def finiteCircularCenterTuple (N : ℕ) (u : Fin N → ℝ) : Fin N → ℝ :=
  fun i => u i - (N : ℝ) / 2

theorem measurable_finiteCircularCenterTuple (N : ℕ) : Measurable (finiteCircularCenterTuple N) := by
  unfold finiteCircularCenterTuple
  apply measurable_pi_iff.mpr
  intro i
  exact (measurable_pi_apply i : Measurable (fun x : Fin N → ℝ => x i)).sub_const ((N : ℝ) / 2)

private theorem uniformOn_map_center (N : ℕ) :
    (uniformOn (Ico 0 (N : ℝ))).map (fun x : ℝ => x - (N : ℝ) / 2) =
      uniformOn (circularCell N) := by
  let c : ℝ := (N : ℝ) / 2
  let f := fun x : ℝ => x - c
  have hf : Measurable f := measurable_id.sub_const c
  have hPre : f ⁻¹' circularCell N = Ico 0 (N : ℝ) := by
    ext x
    change (-(N : ℝ) / 2 ≤ x - c ∧ x - c < c) ↔ (0 ≤ x ∧ x < (N : ℝ))
    dsimp only [c]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hV : (volume : Measure ℝ).map f = volume := by
    change (volume : Measure ℝ).map (fun x : ℝ => x + -c) = volume
    exact map_add_right_eq_self volume _
  change (uniformOn (Ico 0 (N : ℝ))).map f = _
  have hRest := Measure.restrict_map (μ := volume) hf
    (show MeasurableSet (circularCell N) from measurableSet_Ico)
  rw [hV, hPre] at hRest
  have hLen : volume (Ico 0 (N : ℝ)) = volume (circularCell N) := by
    rw [circularCell, Real.volume_Ico, Real.volume_Ico]
    congr 1
    ring
  simp only [uniformOn, Measure.map_smul _ hf.aemeasurable, ← hRest, hLen]

private theorem measurePreserving_finiteCircularCenterTuple (N : ℕ) (hN : 0 < N) :
    MeasurePreserving (finiteCircularCenterTuple N)
      (independentCoordinates N (uniformOn (Ico 0 (N : ℝ))))
      (independentCoordinates N (uniformOn (circularCell N))) := by
  have : IsProbabilityMeasure (uniformOn (circularCell N)) := uniformOn_probability (finiteCircularWindow N hN)
  exact measurePreserving_pi (fun _ => uniformOn (Ico 0 (N : ℝ))) (fun _ => uniformOn (circularCell N))
    (fun _ => ⟨measurable_id.sub_const _, uniformOn_map_center N⟩)

theorem map_periodicCoordinateGibbs_finiteCircularCenter (β : ℝ) (N : ℕ) (hN : 0 < N) :
    (periodicCoordinateGibbs β N).map (Configuration.ofTuple ∘ finiteCircularCenterTuple N) =
      circularConfigurationLaw β N := by
  rw [periodicCoordinateGibbs_eq_circular_map β N hN,
    Measure.map_map ((Configuration.measurable_ofTuple N).comp (measurable_finiteCircularCenterTuple N))
      (measurable_unfoldCircularTuple N), circularConfigurationLaw]
  congr 1
  funext θ
  simp only [Function.comp_apply]
  congr 1
  funext i
  unfold finiteCircularCenterTuple unfoldCircularTuple unfoldCircularAngle
  ring

private theorem periodicCoordinateWeight_eq_centered (β : ℝ) (N : ℕ) (hN : 0 < N)
    (u : Fin N → ℝ) (hu : ∀ i, u i ∈ Ico 0 (N : ℝ)) (hinj : Function.Injective u) :
    periodicCoordinateWeight β N u =
      finiteCircularWeight β N (finiteCircularWindow N hN) 0
        (Configuration.ofTuple (finiteCircularCenterTuple N u)) := by
  let : Fact (0 < (N : ℝ)) := ⟨Nat.cast_pos.mpr hN⟩
  have hq : Function.Injective (fun i => (u i : AddCircle (N : ℝ))) := by
    intro i j hij
    exact hinj ((AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ)) (p := (N : ℝ))
      (by simpa using hu i) (by simpa using hu j)).mp hij)
  have hins : Function.Injective (finiteCircularCenterTuple N u) := by
    intro i j hij
    apply hinj
    change u i - (N : ℝ) / 2 = u j - (N : ℝ) / 2 at hij
    linarith
  have hmem : ∀ i, finiteCircularCenterTuple N u i ∈ (finiteCircularWindow N hN).carrier := by
    intro i
    change -(N : ℝ) / 2 ≤ u i - (N : ℝ) / 2 ∧ u i - (N : ℝ) / 2 < (N : ℝ) / 2
    constructor <;> linarith [(hu i).1, (hu i).2]
  have hH : periodicHamiltonianValue (N : ℝ) (finiteCircularCenterTuple N u) =
      periodicHamiltonianValue (N : ℝ) u := by
    unfold periodicHamiltonianValue periodicChord
    simp only [finiteCircularCenterTuple, sub_sub_sub_cancel_right]
  rw [periodicCoordinateWeight, ite_eq_left hq, finiteCircularWeight,
    ite_eq_left (ofTuple_simple_of_injective _ hins), finiteCircularHamiltonian_ofTuple N _ _ hmem,
    hH, Pi.zero_apply, add_zero]

/-- Exact centered configuration density with the already checked periodic
coordinate partition. No angular endpoint correction enters this density. -/
theorem circularConfigurationLaw_eq_finiteCircularDensity (β : ℝ) (N : ℕ) (hN : 0 < N) :
    circularConfigurationLaw β N = (periodicCoordinatePartition β N)⁻¹ •
      (binomial (finiteCircularWindow N hN) N).withDensity
        (finiteCircularWeight β N (finiteCircularWindow N hN) 0) := by
  let U := finiteCircularWindow N hN
  let f := Configuration.ofTuple ∘ finiteCircularCenterTuple N
  let μ := independentCoordinates N (uniformOn (Ico 0 (N : ℝ)))
  have hf : MeasurePreserving f μ (binomial U N) :=
    (show MeasurePreserving (@Configuration.ofTuple N)
      (independentCoordinates N (uniformOn (circularCell N))) (binomial U N) from
      ⟨Configuration.measurable_ofTuple N, rfl⟩).comp (measurePreserving_finiteCircularCenterTuple N hN)
  let w := finiteCircularWeight β N U 0
  have hw : Measurable w := measurable_finiteCircularWeight β N U measurable_const
  have : IsProbabilityMeasure (uniformOn (Ico 0 (N : ℝ))) :=
    uniformOn_probability (uncenteredCircularWindow N hN)
  have hAE : periodicCoordinateWeight β N =ᵐ[μ] w ∘ f := by
    filter_upwards [ae_independentCoordinates_mem (uncenteredCircularWindow N hN) N,
      ae_independentCoordinates_injective N (uniformOn (Ico 0 (N : ℝ)))] with u hu hinj
    exact periodicCoordinateWeight_eq_centered β N hN u hu hinj
  have hRaw : (μ.withDensity (w ∘ f)).map f = (binomial U N).withDensity w := by
    ext s hs
    rw [Measure.map_apply hf.measurable hs, withDensity_apply _ (hf.measurable hs), withDensity_apply _ hs]
    exact hf.setLIntegral_comp_preimage hs hw
  rw [← map_periodicCoordinateGibbs_finiteCircularCenter β N hN, periodicCoordinateGibbs]
  change ((periodicCoordinatePartition β N)⁻¹ • (μ.withDensity (periodicCoordinateWeight β N))).map f = _
  rw [Measure.map_smul _ hf.measurable.aemeasurable, withDensity_congr_ae hAE, hRaw]

end
end SineBetaDLR
end
