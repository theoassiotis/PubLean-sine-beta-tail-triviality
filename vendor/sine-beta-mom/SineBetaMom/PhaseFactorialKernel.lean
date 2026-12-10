module

public import SineBetaMom.SineLocalLimitBridge
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Tactic.Linarith

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace SineBetaMom

private def phaseBall (n : ℕ) : Set ℝ := Icc (- (n : ℝ)) (n : ℝ)

private def phaseShell (n : ℕ) : Set ℝ := disjointed phaseBall n

private theorem measurableSet_phaseShell (n : ℕ) : MeasurableSet (phaseShell n) :=
  MeasurableSet.disjointed (fun _ => measurableSet_Icc) n

private theorem iUnion_phaseBall : ⋃ n : ℕ, phaseBall n = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨n, hn⟩ := exists_nat_ge |x|
  exact Set.mem_iUnion.mpr ⟨n, abs_le.mp hn⟩

private theorem iUnion_phaseShell : ⋃ n : ℕ, phaseShell n = Set.univ := by
  change ⋃ n : ℕ, disjointed phaseBall n = Set.univ
  rw [iUnion_disjointed, iUnion_phaseBall]

/-- A phase realization as a random counting measure on the real line. -/
noncomputable def phasePointObservation (S : PhaseModel) (ω : S.Sample) : Measure ℝ :=
  Measure.count.restrict (phasePoints S ω)

theorem phasePointObservation_apply (S : PhaseModel) (ω : S.Sample)
    {A : Set ℝ} (hA : MeasurableSet A) : phasePointObservation S ω A = pointCount S A ω := by
  rw [phasePointObservation, Measure.restrict_apply hA, measure_count_eq_encard, Set.inter_comm]
  rfl

theorem measurable_phasePointObservation {β δ : ℝ} {S : PhaseModel}
    (hS : IsPhaseModel S β δ) : Measurable (phasePointObservation S) := by
  obtain ⟨_, _, _, _, _, _, hCount, _⟩ := hS
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp_rw [phasePointObservation_apply S _ hA]
  exact hCount A hA

private noncomputable def observationShellKernel (n : ℕ) : Kernel (Measure ℝ) ℝ :=
  ⟨fun μ => μ.restrict (phaseShell n),
    Measure.measurable_of_measurable_coe _ (fun A hA => by
      simp_rw [Measure.restrict_apply hA]
      exact Measure.measurable_coe (hA.inter (measurableSet_phaseShell n)))⟩

private noncomputable def observationShellLevel (n k : ℕ) : Kernel (Measure ℝ) ℝ :=
  Kernel.piecewise (measurableSet_eq_fun
    ((observationShellKernel n).measurable_coe MeasurableSet.univ)
    (measurable_const (a := (k : ℝ≥0∞)))) (observationShellKernel n) 0

private theorem observationShellLevel_apply (n k : ℕ) (μ : Measure ℝ) :
    observationShellLevel n k μ =
      if observationShellKernel n μ Set.univ = (k : ℝ≥0∞) then observationShellKernel n μ else 0 := by
  unfold observationShellLevel
  rw [Kernel.piecewise_apply]
  rfl

private theorem observationShellLevel_isFinite (n k : ℕ) :
    IsFiniteKernel (observationShellLevel n k) := by
  refine ⟨⟨(k : ℝ≥0∞), ENNReal.natCast_lt_top _, fun μ => ?_⟩⟩
  rw [observationShellLevel_apply]
  split
  · exact le_of_eq ‹_ = _›
  · simp

private noncomputable def observationPointKernel : Kernel (Measure ℝ) ℝ :=
  Kernel.sum fun n : ℕ => Kernel.sum (observationShellLevel n)

private theorem observationPointKernel_isSFinite : IsSFiniteKernel observationPointKernel := by
  apply Kernel.isSFiniteKernel_sum_of_denumerable
  intro n
  apply Kernel.isSFiniteKernel_sum_of_denumerable
  intro k
  have := observationShellLevel_isFinite n k
  infer_instance

private theorem observationPointKernel_apply (μ : Measure ℝ)
    (hFiniteMass : ∀ n, ∃ k : ℕ, μ (phaseShell n) = (k : ℝ≥0∞)) :
    observationPointKernel μ = μ := by
  have hLocalLevel (n : ℕ) :
      (Kernel.sum (observationShellLevel n)) μ = observationShellKernel n μ := by
    obtain ⟨k, hk⟩ := hFiniteMass n
    have hMass : observationShellKernel n μ Set.univ = (k : ℝ≥0∞) := by
      change (μ.restrict (phaseShell n)) Set.univ = _
      rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, hk]
    ext A hA
    rw [Kernel.sum_apply' _ _ hA]
    have hTerm (j : ℕ) : observationShellLevel n j μ A =
        if j = k then observationShellKernel n μ A else 0 := by
      rw [observationShellLevel_apply, hMass]
      by_cases h : j = k
      · simp [h]
      · simp [h, Ne.symm h]
    simp_rw [hTerm]
    rw [tsum_ite_eq]
  ext A hA
  unfold observationPointKernel
  rw [Kernel.sum_apply' _ _ hA]
  simp_rw [hLocalLevel]
  have h := Measure.restrict_iUnion_apply (μ := μ) (s := phaseShell)
    (disjoint_disjointed phaseBall) measurableSet_phaseShell hA
  rw [iUnion_phaseShell, Measure.restrict_univ] at h
  exact h.symm

private theorem phasePointMeasure_sigmaFinite (S : PhaseModel) (ω : S.Sample)
    (hLocal : ∀ R : ℝ, (phasePoints S ω ∩ Icc (-R) R).Finite) :
    SigmaFinite ((Measure.count : Measure ℝ).restrict (phasePoints S ω)) := by
  have : IsFiniteMeasureOnCompacts ((Measure.count : Measure ℝ).restrict (phasePoints S ω)) := by
    constructor
    intro K hK
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hK.isBounded
    have hSub : K ∩ phasePoints S ω ⊆ phasePoints S ω ∩ Icc (-R) R := by
      intro x hx
      refine ⟨hx.2, ?_⟩
      exact abs_le.mp (by simpa only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hR hx.1)
    rw [Measure.restrict_apply hK.measurableSet, Measure.count_apply_finite _ ((hLocal R).subset hSub)]
    exact ENNReal.natCast_lt_top _
  infer_instance

private noncomputable def phasePiKernel {Ω : Type*} [MeasurableSpace Ω]
    (κ : Kernel Ω ℝ) [IsSFiniteKernel κ] : (m : ℕ) →
      { K : Kernel Ω (Angles m) // IsSFiniteKernel K }
  | 0 => ⟨Kernel.const Ω (Measure.dirac (0 : Angles 0)), inferInstance⟩
  | m + 1 =>
    let K := phasePiKernel κ m
    letI := K.property
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (0 : Fin (m + 1))
    ⟨(κ.prod K.val).map e.symm, inferInstance⟩

private theorem phasePiKernel_apply {Ω : Type*} [MeasurableSpace Ω]
    (κ : Kernel Ω ℝ) [IsSFiniteKernel κ] (m : ℕ) (ω : Ω) [SigmaFinite (κ ω)] :
    (phasePiKernel κ m).val ω = Measure.pi (fun _ : Fin m => κ ω) := by
  induction m with
  | zero =>
    simp only [phasePiKernel, Kernel.const_apply]
    exact (Measure.pi_of_empty _ (0 : Angles 0)).symm
  | succ m ih =>
    let K := phasePiKernel κ m
    have := K.property
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (0 : Fin (m + 1))
    change ((κ.prod K.val).map e.symm) ω = _
    rw [Kernel.map_apply _ e.symm.measurable, Kernel.prod_apply, show K.val ω = _ from ih]
    exact (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => κ ω) 0).symm.map_eq

private theorem pi_restrict_count_eq {m : ℕ} (B : Set ℝ)
    [SigmaFinite ((Measure.count : Measure ℝ).restrict B)] :
    Measure.pi (fun _ : Fin m => (Measure.count : Measure ℝ).restrict B) =
      (Measure.count : Measure (Angles m)).restrict (Set.pi Set.univ (fun _ : Fin m => B)) := by
  apply Measure.pi_eq
  intro A hA
  have hSet :
      Set.pi Set.univ A ∩ Set.pi Set.univ (fun _ : Fin m => B) =
        Set.pi Set.univ (fun i => A i ∩ B) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_univ_pi]
    exact ⟨fun hx i => ⟨hx.1 i, hx.2 i⟩, fun hx => ⟨fun i => (hx i).1, fun i => (hx i).2⟩⟩
  rw [Measure.restrict_apply (MeasurableSet.univ_pi hA), hSet, measure_count_eq_encard,
    Set.encard_pi_eq_prod_encard]
  have hTerm (i : Fin m) :
      ((Measure.count : Measure ℝ).restrict B) (A i) = ENat.toENNRealRingHom (A i ∩ B).encard := by
    rw [Measure.restrict_apply (hA i), measure_count_eq_encard]
    rfl
  simp only [hTerm, ← map_prod]
  rfl

private theorem measurableSet_injectiveAngles (m : ℕ) :
    MeasurableSet {x : Angles m | Function.Injective x} := by
  have hSet : {x : Angles m | Function.Injective x} =
      ⋂ i : Fin m, ⋂ j : Fin m, ⋂ _ : i ≠ j, {x : Angles m | x i ≠ x j} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h i j hij heq => hij (h heq), fun h i j heq => by
      by_contra hij
      exact h i j hij heq⟩
  rw [hSet]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl

/-- The ordered factorial counting kernel on raw real point-measure observations.
It is exact on locally finite counting measures. -/
noncomputable def observationFactorialKernel (m : ℕ) : Kernel (Measure ℝ) (Angles m) :=
  letI := observationPointKernel_isSFinite
  (phasePiKernel observationPointKernel m).val.restrict (measurableSet_injectiveAngles m)

theorem observationFactorialKernel_apply_of_phaseLocalFinite (S : PhaseModel) (ω : S.Sample)
    (hLocal : ∀ R : ℝ, (phasePoints S ω ∩ Icc (-R) R).Finite) (m : ℕ) :
    observationFactorialKernel m (phasePointObservation S ω) =
      (Measure.count : Measure (Angles m)).restrict (phaseOrderedDistinctTuples S ω) := by
  let μ := phasePointObservation S ω
  have hFiniteMass (n : ℕ) : ∃ k : ℕ, μ (phaseShell n) = (k : ℝ≥0∞) := by
    have hf : (phasePoints S ω ∩ phaseShell n).Finite :=
      (hLocal n).subset (inter_subset_inter_right _ (disjointed_subset phaseBall _))
    refine ⟨hf.toFinset.card, ?_⟩
    dsimp [μ, phasePointObservation]
    rw [Measure.restrict_apply (measurableSet_phaseShell n), Set.inter_comm,
      Measure.count_apply_finite _ hf]
  have hκ : observationPointKernel μ = μ := observationPointKernel_apply μ hFiniteMass
  have hFinite := phasePointMeasure_sigmaFinite S ω hLocal
  have hSigma : SigmaFinite μ := hFinite
  have : SigmaFinite (observationPointKernel μ) := hκ.symm ▸ hSigma
  have hPi : Measure.pi (fun _ : Fin m => μ) =
      (Measure.count : Measure (Angles m)).restrict
        (Set.pi Set.univ (fun _ : Fin m => phasePoints S ω)) :=
    pi_restrict_count_eq (phasePoints S ω)
  have := observationPointKernel_isSFinite
  unfold observationFactorialKernel
  change (((phasePiKernel observationPointKernel m).val.restrict (measurableSet_injectiveAngles m)) μ) = _
  rw [Kernel.restrict_apply, phasePiKernel_apply, hκ, hPi,
    Measure.restrict_restrict (measurableSet_injectiveAngles m)]
  congr 1
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_univ_pi, phaseOrderedDistinctTuples]

/-- Measurability of the point counts and local finiteness of the phase model
suffice to realize its ordered distinct-tuple counting measure as a kernel. -/
theorem hasPhaseFactorialKernel_of_phaseModel {β δ : ℝ} {S : PhaseModel}
    (hS : IsPhaseModel S β δ) (m : ℕ) : HasPhaseFactorialKernel S m := by
  let K := observationFactorialKernel m
  refine ⟨K.comap (phasePointObservation S) (measurable_phasePointObservation hS), ?_⟩
  have hLoc := hS.2.2.2.2.2.2.2
  filter_upwards [hLoc] with ω hω
  rw [Kernel.comap_apply]
  exact observationFactorialKernel_apply_of_phaseLocalFinite S ω hω.2 m

/-- The spectral coupling supplies the factorial local limit directly. -/
theorem sineBetaFactorialLocalLimit_of_phaseModel_spectralCoupling {β : ℝ} {S : PhaseModel}
    (C : SineSpectralCoupling β S) (hS : IsPhaseModel S β 0) (m : ℕ) :
    Nonempty (SineBetaFactorialLocalLimit β m S) :=
  sineBetaFactorialLocalLimit_of_spectralCoupling C hS (hasPhaseFactorialKernel_of_phaseModel hS m)

end SineBetaMom

end
