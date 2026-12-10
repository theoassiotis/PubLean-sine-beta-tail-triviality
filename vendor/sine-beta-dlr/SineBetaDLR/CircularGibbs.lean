module

public import SineBetaDLR.CircularLaw
public import SineBetaDLR.CircularRotation
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal BigOperators Topology

namespace SineBetaDLR
noncomputable section

def uncenteredCircularWindow (N : ℕ) (hN : 0 < N) : Window where
  carrier := Ico 0 (N : ℝ)
  measurable := measurableSet_Ico
  bounded := Metric.isBounded_Ico _ _
  volume_pos := by
    rw [Real.volume_Ico, sub_zero, ENNReal.ofReal_pos]
    exact Nat.cast_pos.mpr hN

def unfoldCircularAngle (N : ℕ) (θ : ℝ) : ℝ :=
  (N : ℝ) / (2 * Real.pi) * θ + (N : ℝ) / 2

theorem measurable_unfoldCircularAngle (N : ℕ) : Measurable (unfoldCircularAngle N) := by
  unfold unfoldCircularAngle
  fun_prop

theorem uniform_angles_map_unfold (N : ℕ) (hN : 0 < N) :
    (uniformOn (Ico (-Real.pi) Real.pi)).map (unfoldCircularAngle N) =
      uniformOn (Ico 0 (N : ℝ)) := by
  let a : ℝ := (N : ℝ) / (2 * Real.pi)
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have ha : 0 < a := div_pos hn Real.two_pi_pos
  have hs : a * (2 * Real.pi) = N := div_mul_cancel₀ _ Real.two_pi_pos.ne'
  have hmono : StrictMono (unfoldCircularAngle N) := by
    intro x y hxy
    change a * x + (N : ℝ) / 2 < a * y + (N : ℝ) / 2
    linarith [mul_lt_mul_of_pos_left hxy ha]
  have hlo : unfoldCircularAngle N (-Real.pi) = 0 := by
    change a * (-Real.pi) + (N : ℝ) / 2 = 0
    nlinarith [hs]
  have hhi : unfoldCircularAngle N Real.pi = N := by
    change a * Real.pi + (N : ℝ) / 2 = N
    nlinarith [hs]
  have hpre : unfoldCircularAngle N ⁻¹' Ico 0 (N : ℝ) = Ico (-Real.pi) Real.pi := by
    ext x
    change 0 ≤ unfoldCircularAngle N x ∧ unfoldCircularAngle N x < N ↔ -Real.pi ≤ x ∧ x < Real.pi
    rw [← hlo, ← hhi, hmono.le_iff_le, hmono.lt_iff_lt]
  have hvol : (volume : Measure ℝ).map (unfoldCircularAngle N) =
      ENNReal.ofReal |a⁻¹| • (volume : Measure ℝ) := by
    have heq : unfoldCircularAngle N = (fun y : ℝ => y + (N : ℝ) / 2) ∘ (fun x : ℝ => a * x) := rfl
    rw [heq, ← Measure.map_map (f := fun x : ℝ => a * x)
      (g := fun y : ℝ => y + (N : ℝ) / 2) (measurable_id.add_const _) (measurable_const_mul _),
      Real.map_volume_mul_left ha.ne', Measure.map_smul (f := fun y : ℝ => y + (N : ℝ) / 2)
        _ (measurable_id.add_const _).aemeasurable,
      map_add_right_eq_self volume]
  have hc : (ENNReal.ofReal (2 * Real.pi))⁻¹ * ENNReal.ofReal |a⁻¹| =
      (ENNReal.ofReal (N : ℝ))⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos Real.two_pi_pos, abs_of_pos (inv_pos.mpr ha),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le),
      ← ENNReal.ofReal_inv_of_pos hn]
    congr 1
    dsimp [a]
    field_simp
  rw [uniformOn, Measure.map_smul _ (measurable_unfoldCircularAngle N).aemeasurable,
    ← hpre, ← Measure.restrict_map (measurable_unfoldCircularAngle N) measurableSet_Ico,
    hvol, Measure.restrict_smul, smul_smul, hpre, Real.volume_Ico,
    show Real.pi - -Real.pi = 2 * Real.pi by ring, hc]
  simp only [uniformOn, Real.volume_Ico, sub_zero]

def unfoldCircularTuple (N : ℕ) (θ : Fin N → ℝ) : Fin N → ℝ :=
  fun i => unfoldCircularAngle N (θ i)

theorem measurable_unfoldCircularTuple (N : ℕ) : Measurable (unfoldCircularTuple N) :=
  measurable_pi_iff.mpr (fun i => (measurable_unfoldCircularAngle N).comp (measurable_pi_apply i))

theorem measurePreserving_unfoldCircularTuple (N : ℕ) (hN : 0 < N) :
    MeasurePreserving (unfoldCircularTuple N)
      (independentCoordinates N (uniformOn (Ico (-Real.pi) Real.pi)))
      (independentCoordinates N (uniformOn (Ico 0 (N : ℝ)))) := by
  have : IsProbabilityMeasure (uniformOn (Ico 0 (N : ℝ))) :=
    uniformOn_probability (uncenteredCircularWindow N hN)
  exact measurePreserving_pi _ _ (fun _ =>
    ⟨measurable_unfoldCircularAngle N, uniform_angles_map_unfold N hN⟩)

def periodicChord (p x y : ℝ) : ℝ := |2 * Real.sin (Real.pi * (x - y) / p)|

/-- Definition 5.1's finite periodic energy on labelled positions. -/
def periodicHamiltonianValue {N : ℕ} (p : ℝ) (u : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, if i < j then -Real.log (periodicChord p (u i) (u j)) else 0

/-- Quotient collisions have infinite energy. For `N = 0` the energy is zero. -/
def periodicCoordinateHamiltonian (N : ℕ) (u : Fin N → ℝ) : EReal :=
  if Function.Injective (fun i => (u i : AddCircle (N : ℝ))) then
    (periodicHamiltonianValue (N : ℝ) u : EReal) else ⊤

def periodicCoordinateWeight (β : ℝ) (N : ℕ) (u : Fin N → ℝ) : ℝ≥0∞ :=
  if Function.Injective (fun i => (u i : AddCircle (N : ℝ))) then
    ENNReal.ofReal (Real.exp (-β * periodicHamiltonianValue (N : ℝ) u)) else 0

theorem periodicCoordinateWeight_eq_boltzmann (β : ℝ) (N : ℕ) (u : Fin N → ℝ) :
    periodicCoordinateWeight β N u =
      if periodicCoordinateHamiltonian N u = ⊤ then 0 else
        ENNReal.ofReal (Real.exp (-β * (periodicCoordinateHamiltonian N u).toReal)) := by
  unfold periodicCoordinateWeight periodicCoordinateHamiltonian
  split_ifs <;> simp_all

theorem measurable_periodicHamiltonianValue (N : ℕ) (p : ℝ) :
    Measurable (@periodicHamiltonianValue N p) := by
  apply Finset.measurable_fun_sum
  intro i _
  apply Finset.measurable_fun_sum
  intro j _
  by_cases hij : i < j
  · simp only [ite_eq_left hij]
    unfold periodicChord
    fun_prop
  · simp only [ite_eq_right hij]
    exact measurable_const

theorem measurableSet_periodic_quotient_injective (N : ℕ) :
    MeasurableSet {u : Fin N → ℝ | Function.Injective (fun i => (u i : AddCircle (N : ℝ)))} := by
  change MeasurableSet {u : Fin N → ℝ | ∀ i j, (u i : AddCircle (N : ℝ)) = (u j : AddCircle (N : ℝ)) → i = j}
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro j
  by_cases hij : i = j
  · simp [hij]
  · have heq : {u : Fin N → ℝ | (u i : AddCircle (N : ℝ)) = (u j : AddCircle (N : ℝ)) → i = j} =
        {u | (u i : AddCircle (N : ℝ)) ≠ (u j : AddCircle (N : ℝ))} := by ext u; simp [hij]
    rw [heq]
    exact (measurableSet_eq_fun (AddCircle.measurable_mk'.comp (measurable_pi_apply i))
      (AddCircle.measurable_mk'.comp (measurable_pi_apply j))).compl

theorem measurable_periodicCoordinateWeight (β : ℝ) (N : ℕ) :
    Measurable (periodicCoordinateWeight β N) := by
  exact (((measurable_periodicHamiltonianValue N (N : ℝ)).const_mul (-β)).exp.ennreal_ofReal).ite
    (measurableSet_periodic_quotient_injective N) measurable_const

theorem circular_chord_eq_sine (x y : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ))‖ =
      |2 * Real.sin ((x - y) / 2)| := by
  have heq : Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ)) =
      Complex.exp (Complex.I * (y : ℂ)) * (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 1
    push_cast
    ring_nf
  rw [heq, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]

theorem periodicChord_unfold (N : ℕ) (hN : 0 < N) (x y : ℝ) :
    periodicChord (N : ℝ) (unfoldCircularAngle N x) (unfoldCircularAngle N y) =
      ‖Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (Complex.I * (y : ℂ))‖ := by
  rw [circular_chord_eq_sine, periodicChord]
  congr 2
  unfold unfoldCircularAngle
  field_simp
  ring_nf

theorem unfoldCircularTuple_mem (N : ℕ) (_hN : 0 < N) (θ : Fin N → ℝ)
    (hθ : ∀ i, θ i ∈ Ico (-Real.pi) Real.pi) :
    ∀ i, unfoldCircularTuple N θ i ∈ Ico 0 (N : ℝ) := by
  intro i
  have h := circular_scaled_tuple_mem_cell θ hθ i
  change 0 ≤ (N : ℝ) / (2 * Real.pi) * θ i + (N : ℝ) / 2 ∧
    (N : ℝ) / (2 * Real.pi) * θ i + (N : ℝ) / 2 < N
  constructor <;> linarith [h.1, h.2]

theorem unfoldCircularTuple_quotient_injective (N : ℕ) (hN : 0 < N) (θ : Fin N → ℝ)
    (hmem : ∀ i, θ i ∈ Ico (-Real.pi) Real.pi) (hinj : Function.Injective θ) :
    Function.Injective (fun i => (unfoldCircularTuple N θ i : AddCircle (N : ℝ))) := by
  have : Fact (0 < (N : ℝ)) := ⟨Nat.cast_pos.mpr hN⟩
  intro i j hij
  have hpos := unfoldCircularTuple_mem N hN θ hmem
  have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico
    (a := (0 : ℝ)) (p := (N : ℝ)) (by simpa using hpos i) (by simpa using hpos j)).mp hij
  apply hinj
  have ha : (N : ℝ) / (2 * Real.pi) ≠ 0 := div_ne_zero (Nat.cast_pos.mpr hN).ne' Real.two_pi_pos.ne'
  apply mul_left_cancel₀ ha
  change (N : ℝ) / (2 * Real.pi) * θ i + (N : ℝ) / 2 =
    (N : ℝ) / (2 * Real.pi) * θ j + (N : ℝ) / 2 at heq
  linarith

theorem periodicCoordinateWeight_unfold (β : ℝ) (N : ℕ) (hN : 0 < N) (θ : Fin N → ℝ)
    (hmem : ∀ i, θ i ∈ Ico (-Real.pi) Real.pi) (hinj : Function.Injective θ) :
    periodicCoordinateWeight β N (unfoldCircularTuple N θ) = labelledCircularWeight β θ := by
  rw [periodicCoordinateWeight, ite_eq_left (unfoldCircularTuple_quotient_injective N hN θ hmem hinj)]
  unfold labelledCircularWeight
  congr 1
  unfold periodicHamiltonianValue
  rw [Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_congr rfl
  intro j _
  by_cases hij : i < j
  · simp only [ite_eq_left hij, unfoldCircularTuple]
    rw [periodicChord_unfold N hN]
    have hpos : 0 < ‖Complex.exp (Complex.I * (θ i : ℂ)) - Complex.exp (Complex.I * (θ j : ℂ))‖ := by
      apply norm_pos_iff.mpr
      apply sub_ne_zero.mpr
      intro h
      exact (ne_of_lt hij) (hinj (circular_exp_injOn (hmem i) (hmem j) h))
    rw [Real.rpow_def_of_pos hpos]
    congr 1
    ring
  · simp [hij]

theorem ae_periodicCoordinateWeight_unfold (β : ℝ) (N : ℕ) (hN : 0 < N) :
    (periodicCoordinateWeight β N ∘ unfoldCircularTuple N) =ᵐ[
      independentCoordinates N (uniformOn (Ico (-Real.pi) Real.pi))] labelledCircularWeight β := by
  filter_upwards [ae_independentCoordinates_mem circularAngleWindow N,
    ae_independentCoordinates_injective N (uniformOn circularAngleWindow.carrier)] with θ hmem hinj
  exact periodicCoordinateWeight_unfold β N hN θ hmem hinj

private theorem map_withDensity_comp_of_measurePreserving {α δ : Type*}
    [MeasurableSpace α] [MeasurableSpace δ] {μ : Measure α} {ν : Measure δ}
    {f : α → δ} (hf : MeasurePreserving f μ ν) {g : δ → ℝ≥0∞} (hg : Measurable g) :
    (μ.withDensity (g ∘ f)).map f = ν.withDensity g := by
  ext s hs
  rw [Measure.map_apply hf.measurable hs,
    withDensity_apply _ (hf.measurable hs), withDensity_apply _ hs]
  calc
    (∫⁻ x in f ⁻¹' s, (g ∘ f) x ∂μ) = ∫⁻ x, (s.indicator g) (f x) ∂μ := by
      rw [← lintegral_indicator (hf.measurable hs)]
      rfl
    _ = ∫⁻ y, s.indicator g y ∂ν := hf.lintegral_comp (hg.indicator hs)
    _ = _ := lintegral_indicator hs g

def periodicCoordinatePartition (β : ℝ) (N : ℕ) : ℝ≥0∞ :=
  ∫⁻ u, periodicCoordinateWeight β N u ∂independentCoordinates N (uniformOn (Ico 0 (N : ℝ)))

def periodicCoordinateGibbs (β : ℝ) (N : ℕ) : Measure (Fin N → ℝ) :=
  (periodicCoordinatePartition β N)⁻¹ •
    (independentCoordinates N (uniformOn (Ico 0 (N : ℝ)))).withDensity (periodicCoordinateWeight β N)

theorem periodicCoordinatePartition_eq_circular (β : ℝ) (N : ℕ) (hN : 0 < N) :
    periodicCoordinatePartition β N =
      ∫⁻ θ, labelledCircularWeight β θ
        ∂independentCoordinates N (uniformOn (Ico (-Real.pi) Real.pi)) := by
  unfold periodicCoordinatePartition
  rw [← (measurePreserving_unfoldCircularTuple N hN).lintegral_comp (measurable_periodicCoordinateWeight β N)]
  exact lintegral_congr_ae (ae_periodicCoordinateWeight_unfold β N hN)

                                                                              
                                                       
theorem periodicCoordinateGibbs_eq_circular_map (β : ℝ) (N : ℕ) (hN : 0 < N) :
    periodicCoordinateGibbs β N = (labelledCircularLaw β N).map (unfoldCircularTuple N) := by
  rw [periodicCoordinateGibbs, periodicCoordinatePartition_eq_circular β N hN,
    labelledCircularLaw, Measure.map_smul _ (measurable_unfoldCircularTuple N).aemeasurable]
  congr 1
  rw [← withDensity_congr_ae (ae_periodicCoordinateWeight_unfold β N hN)]
  exact (map_withDensity_comp_of_measurePreserving (measurePreserving_unfoldCircularTuple N hN)
    (measurable_periodicCoordinateWeight β N)).symm

theorem periodicCoordinateGibbs_probability {β : ℝ} (hβ : 0 < β) (N : ℕ) (hN : 0 < N) :
    IsProbabilityMeasure (periodicCoordinateGibbs β N) := by
  rw [periodicCoordinateGibbs_eq_circular_map β N hN]
  have := labelledCircularLaw_probability hβ N
  infer_instance

theorem ae_periodicCoordinateWeight_pos (β : ℝ) (N : ℕ) (hN : 0 < N) :
    ∀ᵐ u ∂independentCoordinates N (uniformOn (Ico 0 (N : ℝ))),
      0 < periodicCoordinateWeight β N u := by
  rw [← (measurePreserving_unfoldCircularTuple N hN).map_eq]
  apply (ae_map_iff (measurable_unfoldCircularTuple N).aemeasurable
    (measurableSet_lt measurable_const (measurable_periodicCoordinateWeight β N))).mpr
  filter_upwards [ae_periodicCoordinateWeight_unfold β N hN,
    ae_labelledCircularWeight_pos β N] with θ heq hpos
  change periodicCoordinateWeight β N (unfoldCircularTuple N θ) = labelledCircularWeight β θ at heq
  rw [heq]
  exact hpos

theorem periodicCoordinateGibbs_absolutelyContinuous (β : ℝ) (N : ℕ) :
    periodicCoordinateGibbs β N ≪ independentCoordinates N (uniformOn (Ico 0 (N : ℝ))) :=
  (withDensity_absolutelyContinuous _ _).smul_left _

theorem independentCoordinates_absolutelyContinuous_periodicGibbs {β : ℝ} (hβ : 0 < β)
    (N : ℕ) (hN : 0 < N) :
    independentCoordinates N (uniformOn (Ico 0 (N : ℝ))) ≪ periodicCoordinateGibbs β N := by
  apply (withDensity_absolutelyContinuous' (measurable_periodicCoordinateWeight β N).aemeasurable
    ((ae_periodicCoordinateWeight_pos β N hN).mono (fun _ h => h.ne'))).smul_right
  apply ENNReal.inv_ne_zero.mpr
  rw [periodicCoordinatePartition_eq_circular β N hN]
  exact (circularPartition_lt_top hβ.le N).ne

private theorem absolutelyContinuous_map_of_measurable {α δ : Type*}
    [MeasurableSpace α] [MeasurableSpace δ] {μ ν : Measure α} (h : μ ≪ ν)
    {f : α → δ} (hf : Measurable f) : μ.map f ≪ ν.map f := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hz
  rw [Measure.map_apply hf hs] at hz ⊢
  exact h hz

def periodicGibbsConfigurationLaw (β : ℝ) (N : ℕ) : Measure Configuration :=
  (periodicCoordinateGibbs β N).map Configuration.ofTuple

theorem translate_ofTuple {N : ℕ} (u : Fin N → ℝ) (t : ℝ) :
    (Configuration.ofTuple u).translate t = Configuration.ofTuple (fun i => u i - t) := by
  apply Configuration.ext_measure
  change (∑ i, Measure.dirac (u i)).map (fun x : ℝ => x - t) = ∑ i, Measure.dirac (u i - t)
  rw [Measure.map_finset_sum (f := fun x : ℝ => x - t) (measurable_id.sub_const t).aemeasurable]
  apply Finset.sum_congr rfl
  intro i _
  exact Measure.map_dirac' (measurable_id.sub_const t) (u i)

                                                                         
                                                     
theorem periodicGibbsConfigurationLaw_eq_translated_circular (β : ℝ) (N : ℕ) (hN : 0 < N) :
    periodicGibbsConfigurationLaw β N =
      (circularConfigurationLaw β N).map (Configuration.translate (-(N : ℝ) / 2)) := by
  rw [periodicGibbsConfigurationLaw, periodicCoordinateGibbs_eq_circular_map β N hN,
    Measure.map_map (Configuration.measurable_ofTuple N) (measurable_unfoldCircularTuple N),
    circularConfigurationLaw,
    Measure.map_map (Configuration.measurable_translate _)
      (measurable_circularConfigurationTuple N)]
  congr 1
  funext θ
  simp only [Function.comp_apply, translate_ofTuple]
  congr 1
  funext i
  dsimp [unfoldCircularTuple, unfoldCircularAngle]
  ring

theorem periodicGibbsConfigurationLaw_absolutelyContinuous_binomial (β : ℝ) (N : ℕ) (hN : 0 < N) :
    periodicGibbsConfigurationLaw β N ≪ binomial (uncenteredCircularWindow N hN) N :=
  absolutelyContinuous_map_of_measurable (periodicCoordinateGibbs_absolutelyContinuous β N)
    (Configuration.measurable_ofTuple N)

theorem binomial_absolutelyContinuous_periodicGibbsConfigurationLaw {β : ℝ} (hβ : 0 < β)
    (N : ℕ) (hN : 0 < N) :
    binomial (uncenteredCircularWindow N hN) N ≪ periodicGibbsConfigurationLaw β N :=
  absolutelyContinuous_map_of_measurable
    (independentCoordinates_absolutelyContinuous_periodicGibbs hβ N hN) (Configuration.measurable_ofTuple N)

theorem periodicCoordinateWeight_lt_top (β : ℝ) (N : ℕ) (u : Fin N → ℝ) :
    periodicCoordinateWeight β N u < ⊤ := by
  unfold periodicCoordinateWeight
  split_ifs <;> finiteness

theorem ae_periodicCoordinateWeight_le {β : ℝ} (hβ : 0 < β) (N : ℕ) (hN : 0 < N) :
    ∀ᵐ u ∂independentCoordinates N (uniformOn (Ico 0 (N : ℝ))),
      periodicCoordinateWeight β N u ≤ ENNReal.ofReal (((max 1 ((2 : ℝ) ^ β)) ^ N) ^ N) := by
  rw [← (measurePreserving_unfoldCircularTuple N hN).map_eq]
  apply (ae_map_iff (measurable_unfoldCircularTuple N).aemeasurable
    (measurableSet_le (measurable_periodicCoordinateWeight β N) measurable_const)).mpr
  filter_upwards [ae_periodicCoordinateWeight_unfold β N hN] with θ heq
  change periodicCoordinateWeight β N (unfoldCircularTuple N θ) = labelledCircularWeight β θ at heq
  rw [heq]
  exact labelledCircularWeight_le hβ.le θ

private theorem hamiltonian_mul_weight_entropy {β : ℝ} (hβ : β ≠ 0) (N : ℕ) (u : Fin N → ℝ) :
    periodicHamiltonianValue (N : ℝ) u * (periodicCoordinateWeight β N u).toReal =
      -(β⁻¹) * ((periodicCoordinateWeight β N u).toReal *
        Real.log (periodicCoordinateWeight β N u).toReal) := by
  unfold periodicCoordinateWeight
  split_ifs
  · rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
    field_simp
  · simp

/-- The energy is integrable under the Gibbs law. This follows from the bounded
density and continuity of `x log x`, so no log-sine averaging identity is used. -/
theorem integrable_periodicHamiltonianValue_gibbs {β : ℝ} (hβ : 0 < β)
    (N : ℕ) (hN : 0 < N) :
    Integrable (periodicHamiltonianValue (N : ℝ)) (periodicCoordinateGibbs β N) := by
  let μ := independentCoordinates N (uniformOn (Ico 0 (N : ℝ)))
  have : IsProbabilityMeasure μ := independentCoordinates_probability N
    (uniformOn (uncenteredCircularWindow N hN).carrier)
  let B : ℝ := ((max 1 ((2 : ℝ) ^ β)) ^ N) ^ N
  have hB : 0 ≤ B := by positivity
  have hbound : ∀ᵐ u ∂μ, (periodicCoordinateWeight β N u).toReal ∈ Icc 0 B := by
    filter_upwards [ae_periodicCoordinateWeight_le hβ N hN] with u hu
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    have h := ENNReal.toReal_mono (by finiteness) hu
    change (periodicCoordinateWeight β N u).toReal ≤ (ENNReal.ofReal B).toReal at h
    rwa [ENNReal.toReal_ofReal hB] at h
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp
    ((isCompact_Icc : IsCompact (Icc (0 : ℝ) B)).image Real.continuous_mul_log).isBounded
  have hmeas : Measurable (fun u : Fin N → ℝ => (periodicCoordinateWeight β N u).toReal *
      Real.log (periodicCoordinateWeight β N u).toReal) :=
    Real.continuous_mul_log.measurable.comp (measurable_periodicCoordinateWeight β N).ennreal_toReal
  have hent : Integrable (fun u : Fin N → ℝ => (periodicCoordinateWeight β N u).toReal *
      Real.log (periodicCoordinateWeight β N u).toReal) μ :=
    (integrable_const C).mono' hmeas.aestronglyMeasurable
      (hbound.mono (fun u hu => hC _ ⟨_, hu, rfl⟩))
  have hwith : Integrable (periodicHamiltonianValue (N : ℝ)) (μ.withDensity (periodicCoordinateWeight β N)) := by
    apply (integrable_withDensity_iff (measurable_periodicCoordinateWeight β N)
      (ae_of_all μ (periodicCoordinateWeight_lt_top β N))).mpr
    exact (hent.const_mul (-(β⁻¹))).congr
      (ae_of_all μ (fun u => (hamiltonian_mul_weight_entropy hβ.ne' N u).symm))
  apply hwith.smul_measure
  apply ENNReal.inv_ne_top.mpr
  rw [periodicCoordinatePartition_eq_circular β N hN]
  exact (circularPartition_pos β N).ne'

theorem ae_periodicCoordinateHamiltonian_finite (β : ℝ) (N : ℕ) (hN : 0 < N) :
    ∀ᵐ u ∂periodicCoordinateGibbs β N, periodicCoordinateHamiltonian N u ≠ ⊤ := by
  apply (periodicCoordinateGibbs_absolutelyContinuous β N).ae_le
  filter_upwards [ae_periodicCoordinateWeight_pos β N hN] with u hu
  have hinj : Function.Injective (fun i => (u i : AddCircle (N : ℝ))) := by
    by_contra h
    simp [periodicCoordinateWeight, h] at hu
  simp [periodicCoordinateHamiltonian, hinj]

theorem integrable_periodicCoordinateHamiltonian_toReal {β : ℝ} (hβ : 0 < β)
    (N : ℕ) (hN : 0 < N) :
    Integrable (fun u => (periodicCoordinateHamiltonian N u).toReal) (periodicCoordinateGibbs β N) := by
  apply (integrable_periodicHamiltonianValue_gibbs hβ N hN).congr
  filter_upwards [ae_periodicCoordinateHamiltonian_finite β N hN] with u hu
  have hinj : Function.Injective (fun i => (u i : AddCircle (N : ℝ))) := by
    by_contra h
    simp [periodicCoordinateHamiltonian, h] at hu
  simp [periodicCoordinateHamiltonian, hinj]

private theorem independentCoordinates_zero_eq_dirac (μ : Measure ℝ) :
    independentCoordinates 0 μ = Measure.dirac (Fin.elim0 : Fin 0 → ℝ) := by
  have hprob : IsProbabilityMeasure (independentCoordinates 0 μ) := by
    have : ∀ i : Fin 0, IsProbabilityMeasure μ := fun i => Fin.elim0 i
    unfold independentCoordinates
    infer_instance
  calc
    _ = (independentCoordinates 0 μ).map id := Measure.map_id.symm
    _ = (independentCoordinates 0 μ).map (fun _ => (Fin.elim0 : Fin 0 → ℝ)) := by
      congr 1
      funext u
      exact Subsingleton.elim _ _
    _ = _ := by rw [Measure.map_const]; simp

@[simp] theorem periodicCoordinateHamiltonian_zero (u : Fin 0 → ℝ) :
    periodicCoordinateHamiltonian 0 u = 0 := by
  have hinj : Function.Injective (fun i => (u i : AddCircle ((0 : ℕ) : ℝ))) :=
    Function.injective_of_subsingleton _
  rw [periodicCoordinateHamiltonian, ite_eq_left hinj]
  simp [periodicHamiltonianValue]

@[simp] theorem periodicCoordinateWeight_zero (β : ℝ) (u : Fin 0 → ℝ) :
    periodicCoordinateWeight β 0 u = 1 := by
  have hinj : Function.Injective (fun i => (u i : AddCircle ((0 : ℕ) : ℝ))) :=
    Function.injective_of_subsingleton _
  rw [periodicCoordinateWeight, ite_eq_left hinj]
  simp [periodicHamiltonianValue]

theorem periodicCoordinateGibbs_zero (β : ℝ) :
    periodicCoordinateGibbs β 0 = Measure.dirac (Fin.elim0 : Fin 0 → ℝ) := by
  have hw : periodicCoordinateWeight β 0 = fun _ => 1 :=
    funext (periodicCoordinateWeight_zero β)
  rw [periodicCoordinateGibbs, periodicCoordinatePartition, hw, independentCoordinates_zero_eq_dirac]
  simp

/-- The empty sector of Definition 5.1 is the point mass at the empty configuration. -/
theorem periodicGibbsConfigurationLaw_zero (β : ℝ) :
    periodicGibbsConfigurationLaw β 0 = Measure.dirac (Configuration.ofTuple (n := 0) Fin.elim0) := by
  rw [periodicGibbsConfigurationLaw, periodicCoordinateGibbs_zero,
    Measure.map_dirac' (Configuration.measurable_ofTuple 0)]

theorem periodicGibbsConfigurationLaw_probability {β : ℝ} (hβ : 0 < β) (N : ℕ) :
    IsProbabilityMeasure (periodicGibbsConfigurationLaw β N) := by
  by_cases hN : N = 0
  · subst N
    rw [periodicGibbsConfigurationLaw_zero]
    infer_instance
  · have := periodicCoordinateGibbs_probability hβ N (Nat.pos_of_ne_zero hN)
    unfold periodicGibbsConfigurationLaw
    infer_instance

end
end SineBetaDLR

end
