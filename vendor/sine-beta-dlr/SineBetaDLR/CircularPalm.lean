module

public import SineBetaDLR.CircularLift
public import SineBetaDLR.ReducedPalm

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal NNReal BigOperators Topology

namespace SineBetaDLR
noncomputable section

/-- The representative in the fundamental cell of one labelled circular particle. -/
def circularPalmLocation (N : ℕ) (hN : 0 < N) (θ : Fin N → CircularAngle) (i : Fin N) : ℝ :=
  centeredCircleRepresentative (N : ℝ) (Nat.cast_pos.mpr hN) (rescaleCircularAngle N hN (θ i))

theorem measurable_circularPalmLocation (N : ℕ) (hN : 0 < N) (i : Fin N) :
    Measurable (fun θ => circularPalmLocation N hN θ i) :=
  (measurable_centeredCircleRepresentative _ _).comp
    ((measurable_rescaleCircularAngle N hN).comp (measurable_pi_apply i))

/-- Delete one labelled occurrence from the periodic lift and recenter at it. -/
def circularPalmRoot (N : ℕ) (hN : 0 < N) (i : Fin N) (θ : Fin N → CircularAngle) : Configuration :=
  Configuration.reducedRoot (periodicCircularLift N hN θ, circularPalmLocation N hN θ i)

theorem measurable_circularPalmRoot (N : ℕ) (hN : 0 < N) (i : Fin N) :
    Measurable (circularPalmRoot N hN i) :=
  Configuration.measurable_reducedRoot.comp
    ((measurable_periodicCircularLift N hN).prodMk (measurable_circularPalmLocation N hN i))

theorem periodicCircularLift_restrict_cell_tuple (N : ℕ) (hN : 0 < N)
    (θ : Fin N → CircularAngle) :
    (periodicCircularLift N hN θ).measure.restrict (circularCell N) =
      (Configuration.ofTuple (circularPalmLocation N hN θ)).measure := by
  exact congrArg Configuration.measure (periodicTorusLift_restrict_cell N (N : ℝ)
    (Nat.cast_pos.mpr hN) (fun i => rescaleCircularAngle N hN (θ i)))

/-- Rooting the periodic configuration in one cell counts each label once. -/
theorem lintegral_periodicCircularLift_cell_root (N : ℕ) (hN : 0 < N)
    (θ : Fin N → CircularAngle) (F : Configuration → ℝ≥0∞) :
    (∫⁻ x in circularCell N, F (Configuration.reducedRoot (periodicCircularLift N hN θ, x))
      ∂(periodicCircularLift N hN θ).measure) =
      ∑ i : Fin N, F (circularPalmRoot N hN i θ) := by
  rw [periodicCircularLift_restrict_cell_tuple]
  change (∫⁻ x, F (Configuration.reducedRoot (periodicCircularLift N hN θ, x))
    ∂(∑ i : Fin N, Measure.dirac (circularPalmLocation N hN θ i))) = _
  rw [lintegral_finsetSum_measure]
  simp [circularPalmRoot]

/-- The finite reduced Palm law obtained by a uniform counted label. -/
def circularCountedPalmLaw (β : ℝ) (N : ℕ) (hN : 0 < N) : Measure Configuration :=
  (N : ℝ≥0∞)⁻¹ • ∑ i : Fin N, (circularAngleLaw β N).map (circularPalmRoot N hN i)

theorem circularCountedPalmLaw_probability {β : ℝ} (hβ : 0 < β) (N : ℕ) (hN : 0 < N) :
    IsProbabilityMeasure (circularCountedPalmLaw β N hN) := by
  have := circularAngleLaw_probability hβ N
  constructor
  rw [circularCountedPalmLaw, Measure.smul_apply, Measure.finsetSum_apply]
  simp only [measure_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hN.ne') (by simp)

private def circularRootDensity (N : ℕ) : ℝ → ℝ≥0∞ :=
  (circularCell N).indicator (fun _ => (N : ℝ≥0∞)⁻¹)

private theorem measurable_circularRootDensity (N : ℕ) : Measurable (circularRootDensity N) :=
  measurable_const.indicator measurableSet_Ico

private theorem lintegral_circularRootDensity (N : ℕ) (hN : 0 < N) :
    (∫⁻ x, circularRootDensity N x ∂(volume : Measure ℝ)) = 1 := by
  have hCell : MeasurableSet (circularCell N) := measurableSet_Ico
  rw [circularRootDensity, lintegral_indicator_const hCell, circularCell, Real.volume_Ico,
    show (N : ℝ) / 2 - (-(N : ℝ) / 2) = N by ring, ENNReal.ofReal_natCast]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hN.ne') (by simp)

private theorem lintegral_circularRootDensity_mul (N : ℕ) (γ : Configuration)
    {F : Configuration → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, circularRootDensity N x * F (Configuration.reducedRoot (γ, x)) ∂γ.measure) =
      (N : ℝ≥0∞)⁻¹ * ∫⁻ x in circularCell N, F (Configuration.reducedRoot (γ, x)) ∂γ.measure := by
  have hm : Measurable (fun x : ℝ => F (Configuration.reducedRoot (γ, x))) :=
    hF.comp (Configuration.measurable_reducedRoot.comp (measurable_const.prodMk measurable_id))
  have hCell : MeasurableSet (circularCell N) := measurableSet_Ico
  rw [← lintegral_indicator hCell,
    ← lintegral_const_mul _ (hm.indicator (s := circularCell N) hCell)]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ circularCell N <;> simp [circularRootDensity, hx]

/-- Exact counted-root formula for the periodic circular process. -/
theorem lintegral_periodicCircular_reducedPalm {β : ℝ} (hβ : 0 < β) (N : ℕ) (hN : 0 < N)
    {F : Configuration → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ η, F η ∂reducedPalmMeasure (periodicCircularProcess β hβ N hN)) =
      (N : ℝ≥0∞)⁻¹ * ∫⁻ θ, ∑ i : Fin N, F (circularPalmRoot N hN i θ)
        ∂circularAngleLaw β N := by
  let P := periodicCircularProcess β hβ N hN
  have hS : IsStationary P := periodicCircularProcess_stationary β hβ N hN
  have hP : UnitIntensity P := periodicCircularProcess_unitIntensity β hβ N hN
  let H : Configuration → ℝ≥0∞ := fun γ =>
    ∫⁻ x in circularCell N, F (Configuration.reducedRoot (γ, x)) ∂γ.measure
  let : IsSFiniteKernel (restrictedCountKernel (circularCell N) measurableSet_Ico) :=
    restrictedCountKernel_sFinite measurableSet_Ico (Metric.isBounded_Ico _ _)
  have hm : Measurable H :=
    (hF.comp Configuration.measurable_reducedRoot).lintegral_kernel_prod_right'
      (κ := restrictedCountKernel (circularCell N) measurableSet_Ico)
  calc
    _ = ∫⁻ γ, ∫⁻ x, circularRootDensity N x * F (Configuration.reducedRoot (γ, x))
        ∂γ.measure ∂(P : Measure Configuration) :=
      (lintegral_campbell_rootDensity hS hP (measurable_circularRootDensity N)
        (lintegral_circularRootDensity N hN) hF).symm
    _ = (N : ℝ≥0∞)⁻¹ * ∫⁻ γ, H γ ∂(P : Measure Configuration) := by
      simp_rw [lintegral_circularRootDensity_mul N _ hF]
      exact lintegral_const_mul _ hm
    _ = (N : ℝ≥0∞)⁻¹ * ∫⁻ θ, H (periodicCircularLift N hN θ) ∂circularAngleLaw β N := by
      rw [show (P : Measure Configuration) = periodicCircularLaw β N hN from rfl,
        periodicCircularLaw, lintegral_map' hm.aemeasurable
          (measurable_periodicCircularLift N hN).aemeasurable]
    _ = _ := by
      congr 1
      apply lintegral_congr
      intro θ
      exact lintegral_periodicCircularLift_cell_root N hN θ F

/-- The reduced Palm law is exactly the normalized sum over the `N` counted labels. -/
theorem periodicCircular_reducedPalm_eq_counted {β : ℝ} (hβ : 0 < β) (N : ℕ) (hN : 0 < N) :
    reducedPalmMeasure (periodicCircularProcess β hβ N hN) = circularCountedPalmLaw β N hN := by
  apply Measure.ext
  intro A hA
  let F : Configuration → ℝ≥0∞ := A.indicator (fun _ => 1)
  have hF : Measurable F := measurable_const.indicator hA
  have h := lintegral_periodicCircular_reducedPalm hβ N hN hF
  have hsum : (∫⁻ θ, ∑ i : Fin N, F (circularPalmRoot N hN i θ) ∂circularAngleLaw β N) =
      ∑ i : Fin N, (circularAngleLaw β N).map (circularPalmRoot N hN i) A := by
    rw [lintegral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i _
      rw [← lintegral_map' hF.aemeasurable (measurable_circularPalmRoot N hN i).aemeasurable]
      simp [F, lintegral_indicator_const hA]
    · intro i _
      exact hF.comp (measurable_circularPalmRoot N hN i)
  rw [hsum] at h
  simpa [F, lintegral_indicator_const hA, circularCountedPalmLaw, Measure.smul_apply,
    Measure.finsetSum_apply, smul_eq_mul] using h

/-- Bounded real tests have the exact uniform-label Palm average. -/
theorem integral_periodicCircular_reducedPalm {β : ℝ} (hβ : 0 < β) (N : ℕ) (hN : 0 < N)
    {F : Configuration → ℝ} (hF : Measurable F) (hB : Bornology.IsBounded (range F)) :
    (∫ η, F η ∂reducedPalmMeasure (periodicCircularProcess β hβ N hN)) =
      (N : ℝ)⁻¹ * ∫ θ, ∑ i : Fin N, F (circularPalmRoot N hN i θ) ∂circularAngleLaw β N := by
  have := circularAngleLaw_probability hβ N
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hB
  have hi (i : Fin N) : Integrable F ((circularAngleLaw β N).map (circularPalmRoot N hN i)) :=
    Integrable.of_bound hF.aestronglyMeasurable C (ae_of_all _ fun η => hC _ (mem_range_self _))
  have hj (i : Fin N) : Integrable (fun θ => F (circularPalmRoot N hN i θ))
      (circularAngleLaw β N) :=
    Integrable.of_bound (hF.comp (measurable_circularPalmRoot N hN i)).aestronglyMeasurable C
      (ae_of_all _ fun θ => hC _ (mem_range_self _))
  rw [periodicCircular_reducedPalm_eq_counted hβ N hN, circularCountedPalmLaw,
    integral_smul_measure, integral_finsetSum_measure (fun i _ => hi i)]
  have hmap (i : Fin N) : (∫ η, F η ∂(circularAngleLaw β N).map (circularPalmRoot N hN i)) =
      ∫ θ, F (circularPalmRoot N hN i θ) ∂circularAngleLaw β N :=
    integral_map (measurable_circularPalmRoot N hN i).aemeasurable hF.aestronglyMeasurable
  simp_rw [hmap]
  rw [← integral_finsetSum Finset.univ (fun i _ => hj i)]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]

                                                                              
def VagueLawConverges (P : ℕ → PointProcess) (Q : PointProcess) : Prop :=
  ∀ F : Configuration → ℝ,
    @Continuous Configuration ℝ Configuration.vagueTopology inferInstance F →
    Measurable F → Bornology.IsBounded (range F) →
    Tendsto (fun n => ∫ γ, F γ ∂(P n : Measure Configuration)) atTop
      (𝓝 (∫ γ, F γ ∂(Q : Measure Configuration)))

/-- The local uniform second-count bound used to control Campbell rooting.
Centered compact intervals suffice to cover every compact root window. -/
def UniformLocalCountSecondMoment (P : ℕ → PointProcess) : Prop :=
  ∀ L : ℝ, 0 < L → ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ n : ℕ,
    (∫⁻ γ, (γ.measure (Icc (-L) L)) ^ 2 ∂(P n : Measure Configuration)) ≤ C

/-- A checked adapter from convergence of the unit-window Campbell observables
to weak convergence of reduced Palm probabilities. The expectation convergence
is an explicit premise; it is not supplied by the finite-law identity above. -/
theorem vagueLawConverges_reducedPalm_of_unitCampbell
    {P : ℕ → PointProcess} {Q : PointProcess}
    (hP : ∀ n, UnitIntensity (P n)) (hQ : UnitIntensity Q)
    (hRoot : ∀ F : Configuration → ℝ,
      @Continuous Configuration ℝ Configuration.vagueTopology inferInstance F →
      Measurable F → Bornology.IsBounded (range F) →
      Tendsto (fun n => ∫ γ, ∫ x in Ico (0 : ℝ) 1,
        F (Configuration.reducedRoot (γ, x)) ∂γ.measure ∂(P n : Measure Configuration)) atTop
        (𝓝 (∫ γ, ∫ x in Ico (0 : ℝ) 1,
          F (Configuration.reducedRoot (γ, x)) ∂γ.measure ∂(Q : Measure Configuration)))) :
    VagueLawConverges (fun n => reducedPalm (P n) (hP n)) (reducedPalm Q hQ) := by
  intro F hFc hFm hFb
  have hn (n : ℕ) := integral_reducedPalm (P n) (hP n) hFm hFb
  have hq := integral_reducedPalm Q hQ hFm hFb
  simpa only [hn, hq] using hRoot F hFc hFm hFb

/-- Remaining local-limit obligation in Lemma 5.2, stated for the exact laws
and normalization used here. This is a proposition specifying the analytic
step, not a proof of that step or an imported axiom. -/
def palmLocalLimitOfWeakAndSecondMoment : Prop :=
  ∀ (P : ℕ → PointProcess) (Q : PointProcess)
    (hP : ∀ n, UnitIntensity (P n)) (hQ : UnitIntensity Q),
    (∀ n, IsStationary (P n)) → IsStationary Q →
    (∀ n, ∀ᵐ γ ∂(P n : Measure Configuration), γ.Simple) →
    (∀ᵐ γ ∂(Q : Measure Configuration), γ.Simple) →
    VagueLawConverges P Q → UniformLocalCountSecondMoment P →
    VagueLawConverges (fun n => reducedPalm (P n) (hP n)) (reducedPalm Q hQ)

end
end SineBetaDLR

end
