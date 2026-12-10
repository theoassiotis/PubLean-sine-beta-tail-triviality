module

public import SineBetaDLR.PeriodicElectricCompatibilityVerticalIntegrability
public import SineBetaDLR.EnergyStrip

@[expose] public section

open Filter MeasureTheory Set InnerProductSpace
open scoped ENNReal Topology BigOperators Gradient

namespace SineBetaDLR

noncomputable section

private theorem norm_planarLogPole_sub_truncation_le {ε : ℝ} (hε : 0 < ε) (A X : Plane) :
    ‖planarLogPoleField A X - truncationGradient ε (X - A)‖ ≤ ε⁻¹ := by
  by_cases h : ‖X - A‖ < ε
  · simp [planarLogPoleField, truncationGradient, h, inv_nonneg.mpr hε.le]
  have hlarge : ‖X - A‖ < ‖X - A‖ + 1 := by linarith
  have hEq : planarLogPoleField A X = truncationGradient (‖X - A‖ + 1) (X - A) := by
    simp [planarLogPoleField, truncationGradient, hlarge]
  rw [hEq, show truncationGradient ε (X - A) = 0 by simp [truncationGradient, h], sub_zero,
    norm_truncationGradient, ite_eq_left hlarge]
  exact inv_anti₀ hε (le_of_not_gt h)

private theorem memLp_two_planarLogPole_sub_truncation_closedBall {ε : ℝ} (hε : 0 < ε)
    (A : Plane) (R : ℝ) : MemLp (fun X => planarLogPoleField A X -
      truncationGradient ε (X - A)) 2 (volume.restrict (Metric.closedBall (0 : Plane) R)) := by
  let _ : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : Plane) R)) :=
    isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  have hSub : Measurable (fun X : Plane => X - A) := measurable_id.sub_const A
  have hPole : Measurable (planarLogPoleField A) := ((hSub.norm.pow_const 2).inv.neg).smul hSub
  exact MemLp.of_bound (hPole.sub ((measurable_truncationGradient ε).comp hSub)).aestronglyMeasurable ε⁻¹
    (ae_of_all _ (norm_planarLogPole_sub_truncation_le hε A))

private theorem cutoffCorrection_lattice_eq_finset_sum {p : ℝ} (hp : 0 < p) (u : ℝ)
    {ε R : ℝ} {X : Plane} (hX : ‖X‖ + ε ≤ R) (K : ℕ)
    (hK : ∀ k : ℤ, |u + (k : ℝ) * p| ≤ R → k ∈ Finset.Icc (-(K : ℤ)) K) :
    cutoffCorrection (latticeConfiguration p hp u) ε X =
      ∑ k ∈ Finset.Icc (-(K : ℤ)) K, truncationGradient ε (X - onAxis (u + (k : ℝ) * p)) := by
  let L (k : ℤ) := u + (k : ℝ) * p
  let F (y : ℝ) := truncationGradient ε (X - onAxis y)
  have hL : Measurable L := measurable_of_countable _
  have hF : StronglyMeasurable F := ((measurable_truncationGradient ε).comp
    (measurable_const.sub continuous_onAxis.measurable)).stronglyMeasurable
  have hi : Integrable F ((Measure.count : Measure ℤ).map L) :=
    integrable_cutoffCorrection_term (latticeConfiguration p hp u) ε X
  have hiL : Integrable (F ∘ L) (Measure.count : Measure ℤ) :=
    (integrable_map_measure hF.aestronglyMeasurable hL.aemeasurable).mp hi
  change (∫ x, F x ∂(Measure.count : Measure ℤ).map L) = _
  rw [integral_map_of_stronglyMeasurable hL hF]
  change (∫ k, (F ∘ L) k ∂(Measure.count : Measure ℤ)) = _
  rw [integral_countable hiL]
  simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul, Function.comp_def]
  apply tsum_eq_sum
  intro k hk
  exact cutoffCorrection_term_eq_zero_of_outside hX (fun h => hk (hK k (abs_le.mpr h)))

private theorem memLp_two_periodicParticleTruncatedGradient_closedBall {p ε : ℝ}
    (hp : 0 < p) (hε : 0 < ε) (u R : ℝ) :
    MemLp (fun X => ∇ (periodicPlanarParticlePotential p u) X -
      cutoffCorrection (latticeConfiguration p hp u) ε X) 2
      (volume.restrict (Metric.closedBall (0 : Plane) R)) := by
  obtain ⟨K, ψ, hK, hH, hEq⟩ := exists_periodicParticleGradient_decomposition hp u (R + ε)
  let B := Metric.closedBall (0 : Plane) R
  let I := Finset.Icc (-(K : ℤ)) (K : ℤ)
  let A (k : ℤ) := onAxis (u + (k : ℝ) * p)
  let E (k : ℤ) (X : Plane) := planarLogPoleField (A k) X - truncationGradient ε (X - A k)
  have hPoles : MemLp (fun X => ∑ k ∈ I, E k X) 2 (volume.restrict B) :=
    memLp_finsetSum I (fun k _ => memLp_two_planarLogPole_sub_truncation_closedBall hε (A k) R)
  have hψ : MemLp (∇ ψ) 2 (volume.restrict B) :=
    memLp_gradient_closedBall_of_harmonic (hH.mono (Metric.closedBall_subset_closedBall (by linarith))) 2
  refine (hPoles.add hψ).ae_eq ?_
  filter_upwards [ae_restrict_mem (measurableSet_closedBall (x := (0 : Plane)) (ε := R)),
    ae_restrict_of_ae hEq] with X hX hx
  have hX' : ‖X‖ + ε ≤ R + ε := by
    have hNorm : ‖X‖ ≤ R := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using
        (show X ∈ Metric.closedBall (0 : Plane) R from hX)
    linarith
  change ((∑ k ∈ I, E k X) + ∇ ψ X) = _
  rw [hx, cutoffCorrection_lattice_eq_finset_sum hp u hX' K hK]
  simp only [E, Finset.sum_sub_distrib, I, A]
  abel

                                                                           
                                                  
theorem memLp_two_periodicPlanarTruncatedField_closedBall {N : ℕ} (hN : 0 < N)
    (u : Fin N → ℝ) {ε : ℝ} (hε : 0 < ε) (R : ℝ) :
    MemLp (truncatedField (periodicOfTuple (N : ℝ) (Nat.cast_pos.mpr hN) u) (periodicPlanarField u) ε)
      2 (volume.restrict (Metric.closedBall (0 : Plane) R)) := by
  have hp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let F (i : Fin N) (X : Plane) := ∇ (periodicPlanarParticlePotential (N : ℝ) (u i)) X -
    cutoffCorrection (latticeConfiguration (N : ℝ) hp (u i)) ε X
  have hSum : MemLp (fun X => ∑ i, F i X) 2 (volume.restrict (Metric.closedBall (0 : Plane) R)) :=
    memLp_finsetSum Finset.univ (fun i _ => memLp_two_periodicParticleTruncatedGradient_closedBall hp hε (u i) R)
  have hBG := memLp_planarAxisBackgroundField_closedBall 2 R
  refine (hSum.add hBG).ae_eq (ae_of_all _ fun X => ?_)
  have hi (i : Fin N) := integrable_cutoffCorrection_term (latticeConfiguration (N : ℝ) hp (u i)) ε X
  change ((∑ i, F i X) + planarAxisBackgroundField X) = _
  rw [truncatedField, periodicPlanarField]
  change _ = _ - ∫ x, truncationGradient ε (X - onAxis x)
    ∂(∑ i, (latticeConfiguration (N : ℝ) hp (u i)).measure)
  rw [integral_finsetSum_measure (fun i _ => hi i)]
  simp only [F, cutoffCorrection, Finset.sum_sub_distrib]
  abel

/-- The finite periodic cutoff field is jointly Borel in the row and point. -/
theorem measurable_periodicPlanarTruncatedField (N : ℕ) (hN : 0 < N) (ε : ℝ) :
    Measurable (fun p : (Fin N → ℝ) × Plane => truncatedField
      (periodicOfTuple (N : ℝ) (Nat.cast_pos.mpr hN) p.1) (periodicPlanarField p.1) ε p.2) := by
  have hΓ : Measurable (fun p : (Fin N → ℝ) × Plane =>
      periodicOfTuple (N : ℝ) (Nat.cast_pos.mpr hN) p.1) :=
    (measurable_periodicOfTuple N (N : ℝ) (Nat.cast_pos.mpr hN)).comp measurable_fst
  exact (measurable_periodicPlanarField N).sub
    ((measurable_cutoffCorrection ε).comp (hΓ.prodMk measurable_snd))

/-- Beyond the cutoff's vertical reach the truncation correction vanishes. -/
theorem truncatedField_eq_of_cutoff_le_abs_height (γ : Configuration) (E : Plane → Plane)
    {ε : ℝ} {X : Plane} (hX : ε ≤ |X 1|) : truncatedField γ E ε X = E X := by
  have hz (x : ℝ) : truncationGradient ε (X - onAxis x) = 0 := by
    have he : (X - onAxis x) 1 = X 1 := by simp [onAxis]
    have hnorm : |X 1| ≤ ‖X - onAxis x‖ := by
      simpa only [Real.norm_eq_abs, he] using PiLp.norm_apply_le (X - onAxis x) (1 : Fin 2)
    simp [truncationGradient, not_lt_of_ge (hX.trans hnorm)]
  simp [truncatedField, hz]

private theorem norm_le_abs_coords (X : Plane) : ‖X‖ ≤ |X 0| + |X 1| := by
  have hdecomp : X = onAxis (X 0) + (X 1) • planeVerticalVector := by
    have he : planeCartesian (X 0, X 1) = X := by
      ext i
      fin_cases i <;> rfl
    exact he.symm.trans (planeCartesian_eq (X 0) (X 1))
  have hva : ‖planeVerticalVector‖ = 1 := by
    simp [planeVerticalVector, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  calc
    ‖X‖ = ‖onAxis (X 0) + (X 1) • planeVerticalVector‖ := congrArg norm hdecomp
    _ ≤ _ := by
      simpa only [norm_onAxis, norm_smul, hva, Real.norm_eq_abs, mul_one] using
        norm_add_le (onAxis (X 0)) ((X 1) • planeVerticalVector)

/-- Every positive cutoff of the compatible finite periodic field is L² on
an arbitrary finite-width horizontal strip. -/
theorem memLp_two_periodicPlanarTruncatedField_strip {N : ℕ} (hN : 0 < N)
    (u : Fin N → ℝ) {ε : ℝ} (hε : 0 < ε) (R : ℝ) :
    MemLp (truncatedField (periodicOfTuple (N : ℝ) (Nat.cast_pos.mpr hN) u)
      (periodicPlanarField u) ε) 2 (volume.restrict (strip R)) := by
  let γ := periodicOfTuple (N : ℝ) (Nat.cast_pos.mpr hN) u
  let E := periodicPlanarField u
  let F := truncatedField γ E ε
  let H := max ε (Real.log 2 / (2 * Real.pi / (N : ℝ)))
  let L := |R| + |H| + 1
  let B := Metric.closedBall (0 : Plane) L
  let T : Set Plane := {X | H ≤ |X 1|}
  have hMeas : Measurable F :=
    (measurable_periodicPlanarField_fixed u).sub (measurable_cutoffCorrection_field γ ε)
  change MemLp F 2 (volume.restrict (strip R))
  apply (memLp_two_iff_integrable_sq_norm hMeas.aestronglyMeasurable).mpr
  have hBallLp : MemLp F 2 (volume.restrict B) :=
    memLp_two_periodicPlanarTruncatedField_closedBall hN u hε L
  have hBall : IntegrableOn (fun X => ‖F X‖ ^ 2) B :=
    (memLp_two_iff_integrable_sq_norm hMeas.aestronglyMeasurable).mp hBallLp
  have hTail : IntegrableOn (fun X => ‖F X‖ ^ 2) (strip R ∩ T) := by
    have hSub : strip R ∩ T ⊆ strip R ∩ periodicVerticalTail N := by
      intro X hX
      refine ⟨hX.1, ?_⟩
      change Real.log 2 / (2 * Real.pi / (N : ℝ)) ≤ |X 1|
      exact (le_max_right _ _).trans (show H ≤ |X 1| from hX.2)
    have hT : MeasurableSet T := by
      have hCoord : Measurable (fun X : Plane => X 1) := (PiLp.continuous_apply 2 _ _).measurable
      exact measurableSet_le measurable_const (by simpa only [Real.norm_eq_abs] using hCoord.norm)
    refine ((integrableOn_norm_sq_periodicPlanarField_verticalTail hN u R).mono_set hSub).congr_fun
      ?_ ((measurableSet_strip R).inter hT)
    intro X hX
    have hHeight : ε ≤ |X 1| := (le_max_left _ _).trans hX.2
    change ‖E X‖ ^ 2 = ‖truncatedField γ E ε X‖ ^ 2
    rw [truncatedField_eq_of_cutoff_le_abs_height γ E hHeight]
  have hCover : strip R ⊆ B ∪ (strip R ∩ T) := by
    intro X hX
    by_cases hV : X ∈ T
    · exact Or.inr ⟨hX, hV⟩
    left
    have hCoord0 : |X 0| ≤ R := abs_le.mpr hX
    have hCoord1 : |X 1| < H := lt_of_not_ge hV
    have hn := norm_le_abs_coords X
    change dist X (0 : Plane) ≤ L
    rw [dist_zero_right]
    dsimp [L]
    linarith [le_abs_self R, le_abs_self H]
  exact (hBall.union hTail).mono_set hCover

end

end SineBetaDLR

end
