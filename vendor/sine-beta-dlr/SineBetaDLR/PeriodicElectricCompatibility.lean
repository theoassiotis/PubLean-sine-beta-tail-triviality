module

public import SineBetaDLR.CircularLift
public import SineBetaDLR.PeriodicElectricCompatibilityPole
public import SineBetaDLR.PeriodicElectricCompatibilityBackground
public import SineBetaDLR.PeriodicElectricCompatibilityHarmonic
public import SineBetaDLR.PeriodicElectricCompatibilityFactor
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section

open Filter MeasureTheory Set InnerProductSpace
open scoped Classical ENNReal Topology BigOperators Gradient Laplacian

namespace SineBetaDLR

noncomputable section

/-- A single periodic particle's logarithmic potential on the energy plane. -/
def periodicPlanarParticlePotential (p u : ℝ) (X : Plane) : ℝ :=
  periodicComplexKernel p (planeToComplex X - (u : ℂ))

/-- The horizontal-periodic field for a cell with `N` labelled particles.
The particle contributions use the ordinary gradient, with a choice of
representative on each null exceptional set. -/
def periodicPlanarField {N : ℕ} (u : Fin N → ℝ) (X : Plane) : Plane :=
  (∑ i, ∇ (periodicPlanarParticlePotential (N : ℝ) (u i)) X) + planarAxisBackgroundField X

private theorem periodicPlaneParticle_factor_neg_log (p u : ℝ) (X : Plane) :
    periodicPlanarParticlePotential p u X =
      -Real.log ‖periodicParticleSineFactor p u (planeToComplex X)‖ := rfl

private theorem injective_latticeLocation {p : ℝ} (hp : 0 < p) (u : ℝ) :
    Function.Injective (fun k : ℤ => ((u + (k : ℝ) * p : ℝ) : ℂ)) := by
  intro i j h
  have h' : u + (i : ℝ) * p = u + (j : ℝ) * p := Complex.ofReal_injective h
  exact_mod_cast mul_right_cancel₀ hp.ne' (add_left_cancel h')

private theorem exists_periodicPoleCutoff {p : ℝ} (hp : 0 < p) (u R : ℝ) :
    ∃ K : ℕ, ∀ k : ℤ, |u + (k : ℝ) * p| ≤ R → k ∈ Finset.Icc (-(K : ℤ)) K := by
  obtain ⟨K, hK⟩ := exists_nat_gt ((R + |u|) / p)
  refine ⟨K, fun k hk => ?_⟩
  have hprod : |(k : ℝ) * p| ≤ R + |u| := calc
    _ = |(u + (k : ℝ) * p) - u| := by congr 1; ring
    _ ≤ |u + (k : ℝ) * p| + |u| := abs_sub _ _
    _ ≤ R + |u| := add_le_add hk le_rfl
  rw [abs_mul, abs_of_pos hp] at hprod
  have hkR : |(k : ℝ)| ≤ (K : ℝ) := ((le_div_iff₀ hp).mpr hprod).trans hK.le
  have hbound := abs_le.mp hkR
  apply Finset.mem_Icc.mpr
  exact_mod_cast hbound

private theorem ae_periodicParticleSineFactor_ne_zero {p : ℝ} (hp : 0 < p) (u : ℝ) :
    ∀ᵐ X : Plane ∂volume, periodicParticleSineFactor p u (planeToComplex X) ≠ 0 := by
  have hn : ∀ᵐ X : Plane ∂volume, ∀ k : ℤ, X ≠ onAxis (u + (k : ℝ) * p) :=
    ae_all_iff.mpr (fun k => Measure.ae_ne volume (onAxis (u + (k : ℝ) * p)))
  filter_upwards [hn] with X hX
  intro hz
  obtain ⟨k, hk⟩ := (periodicParticleSineFactor_eq_zero_iff hp u _).mp hz
  apply hX k (planeToComplex.injective _)
  simpa only [planeToComplex_onAxis] using hk

theorem exists_periodicParticleGradient_decomposition {p : ℝ} (hp : 0 < p)
    (u R : ℝ) : ∃ (K : ℕ) (ψ : Plane → ℝ),
      (∀ k : ℤ, |u + (k : ℝ) * p| ≤ R → k ∈ Finset.Icc (-(K : ℤ)) K) ∧
      HarmonicOnNhd ψ (Metric.closedBall (0 : Plane) R) ∧
      (∀ᵐ X : Plane ∂volume, ∇ (periodicPlanarParticlePotential p u) X =
        (∑ k ∈ Finset.Icc (-(K : ℤ)) K, planarLogPoleField (onAxis (u + (k : ℝ) * p)) X) + ∇ ψ X) := by
  obtain ⟨K, hK⟩ := exists_periodicPoleCutoff hp u R
  let I := Finset.Icc (-(K : ℤ)) (K : ℤ)
  let c : ℤ → ℂ := fun k => ((u + (k : ℝ) * p : ℝ) : ℂ)
  have hc : Function.Injective c := injective_latticeLocation hp u
  let s : Finset ℂ := I.image c
  have hs : ∀ a ∈ s, periodicParticleSineFactor p u a = 0 := by
    intro a ha
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha
    exact (periodicParticleSineFactor_eq_zero_iff hp u _).mpr ⟨k, rfl⟩
  obtain ⟨g, hg, heq, hne⟩ := exists_periodicParticleSineFactor_quotient hp u s hs
  let ψ : Plane → ℝ := fun X => -Real.log ‖g (planeToComplex X)‖
  have hHarm (X : Plane) (hx : g (planeToComplex X) ≠ 0) : HarmonicAt ψ X :=
    harmonicAt_comp_planeToComplex (((hg _).harmonicAt_log_norm hx).neg)
  refine ⟨K, ψ, hK, ?_, ?_⟩
  · intro X hX
    apply hHarm X
    apply hne
    by_cases hz : periodicParticleSineFactor p u (planeToComplex X) = 0
    · right
      obtain ⟨k, hk⟩ := (periodicParticleSineFactor_eq_zero_iff hp u _).mp hz
      refine Finset.mem_image.mpr ⟨k, hK k ?_, hk.symm⟩
      have hX' : ‖X‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hX
      have hnorm := congrArg norm hk
      rw [LinearIsometryEquiv.norm_map, Complex.norm_real, Real.norm_eq_abs] at hnorm
      exact hnorm.symm.trans_le hX'
    · exact Or.inl hz
  · filter_upwards [ae_periodicParticleSineFactor_ne_zero hp u] with X hX
    have hF : Continuous (fun Y : Plane => periodicParticleSineFactor p u (planeToComplex Y)) :=
      (continuous_iff_continuousAt.mpr (fun z => (analyticAt_periodicParticleSineFactor p u z).continuousAt)).comp
        planeToComplex.continuous
    have hnear : ∀ᶠ Y in 𝓝 X, periodicParticleSineFactor p u (planeToComplex Y) ≠ 0 :=
      (isOpen_ne.preimage hF).mem_nhds hX
    have hsum : periodicPlanarParticlePotential p u =ᶠ[𝓝 X]
        (fun Y => (∑ k ∈ I, -Real.log ‖Y - onAxis (u + (k : ℝ) * p)‖) + ψ Y) := by
      filter_upwards [hnear] with Y hY
      have hG := hne (planeToComplex Y) (Or.inl hY)
      have nonzero (k : ℤ) : planeToComplex Y - c k ≠ 0 := by
        intro h
        exact hY ((periodicParticleSineFactor_eq_zero_iff hp u _).mpr ⟨k, sub_eq_zero.mp h⟩)
      have hProd : (∏ k ∈ I, (planeToComplex Y - c k)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun k _ => nonzero k)
      rw [periodicPlaneParticle_factor_neg_log, heq (planeToComplex Y),
        show (∏ a ∈ s, (planeToComplex Y - a)) = ∏ k ∈ I, (planeToComplex Y - c k) from
          Finset.prod_image (fun _ _ _ _ h => hc h),
        norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hProd) (norm_ne_zero_iff.mpr hG),
        norm_prod, Real.log_prod (fun k _ => norm_ne_zero_iff.mpr (nonzero k)), neg_add,
        ← Finset.sum_neg_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      rw [show ‖planeToComplex Y - c k‖ = ‖Y - onAxis (u + (k : ℝ) * p)‖ from by
        rw [show c k = planeToComplex (onAxis (u + (k : ℝ) * p)) by simp [c],
          ← map_sub, LinearIsometryEquiv.norm_map]]
    have hEach (k : ℤ) : HasFDerivAt
        (fun Y : Plane => -Real.log ‖Y - onAxis (u + (k : ℝ) * p)‖)
        (innerSL ℝ (planarLogPoleField (onAxis (u + (k : ℝ) * p)) X)) X := by
      apply hasFDerivAt_neg_log_norm_sub
      intro h
      apply hX
      rw [h, planeToComplex_onAxis]
      exact (periodicParticleSineFactor_eq_zero_iff hp u _).mpr ⟨k, rfl⟩
    have hψD := (hHarm X (hne (planeToComplex X) (Or.inl hX))).1.differentiableAt two_ne_zero
    have hsum' : periodicPlanarParticlePotential p u =ᶠ[𝓝 X]
        ((∑ k ∈ I, fun Y : Plane => -Real.log ‖Y - onAxis (u + (k : ℝ) * p)‖) + ψ) := by
      filter_upwards [hsum] with Y hY
      rw [Pi.add_apply, Finset.sum_apply]
      exact hY
    have hd := ((HasFDerivAt.sum (fun k (_ : k ∈ I) => hEach k)).add hψD.hasFDerivAt).congr_of_eventuallyEq hsum'
    apply (toDual ℝ Plane).injective
    rw [toDual_gradient, hd.fderiv, map_add, map_sum, toDual_gradient]
    rfl

private theorem continuousAt_gradient_of_harmonic {ψ : Plane → ℝ} {X : Plane}
    (h : HarmonicAt ψ X) : ContinuousAt (∇ ψ) X :=
  (toDual ℝ Plane).symm.continuous.continuousAt.comp (h.1.continuousAt_fderiv two_ne_zero)

theorem memLp_gradient_closedBall_of_harmonic {ψ : Plane → ℝ} {R : ℝ}
    (hψ : HarmonicOnNhd ψ (Metric.closedBall (0 : Plane) R)) (p : ℝ≥0∞) :
    MemLp (∇ ψ) p (volume.restrict (Metric.closedBall (0 : Plane) R)) := by
  let B := Metric.closedBall (0 : Plane) R
  let _ : IsFiniteMeasure (volume.restrict B) :=
    isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  have hCont : ContinuousOn (∇ ψ) B :=
    fun X hX => (continuousAt_gradient_of_harmonic (hψ X hX)).continuousWithinAt
  have hK : IsCompact B := isCompact_closedBall _ _
  obtain ⟨C, hC⟩ := hK.bddAbove_image hCont.norm
  exact MemLp.of_bound (hCont.aestronglyMeasurable measurableSet_closedBall) C
    ((ae_restrict_mem measurableSet_closedBall).mono fun X hX => hC (mem_image_of_mem _ hX))

theorem locallyLq_periodicPlanarParticleGradient {p q : ℝ} (hp : 0 < p)
    (hq : 0 < q) (hq₂ : q < 2) (u : ℝ) : LocallyLq q (∇ (periodicPlanarParticlePotential p u)) := by
  intro R hR
  obtain ⟨K, ψ, _, hψ, hEq⟩ := exists_periodicParticleGradient_decomposition hp u R
  let B := Metric.closedBall (0 : Plane) R
  let I := Finset.Icc (-(K : ℤ)) (K : ℤ)
  let E (k : ℤ) := planarLogPoleField (onAxis (u + (k : ℝ) * p))
  have hRemainder : MemLp (∇ ψ) (ENNReal.ofReal q) (volume.restrict B) :=
    memLp_gradient_closedBall_of_harmonic hψ _
  have hPoles : MemLp (fun X => ∑ k ∈ I, E k X) (ENNReal.ofReal q) (volume.restrict B) :=
    memLp_finsetSum I (fun k _ => locallyLq_planarLogPoleField hq hq₂ (onAxis (u + (k : ℝ) * p)) R hR)
  exact (hPoles.add hRemainder).ae_eq (ae_restrict_of_ae (hEq.mono fun _ hX => hX.symm))

                                                                              
                                                                    
theorem locallyLq_periodicPlanarField {N : ℕ} (hN : 0 < N) {q : ℝ} (hq : 0 < q)
    (hq₂ : q < 2) (u : Fin N → ℝ) : LocallyLq q (periodicPlanarField u) := by
  intro R hR
  have hP : MemLp (fun X => ∑ i, ∇ (periodicPlanarParticlePotential (N : ℝ) (u i)) X)
      (ENNReal.ofReal q) (volume.restrict (Metric.closedBall 0 R)) :=
    memLp_finsetSum Finset.univ (fun i _ =>
      locallyLq_periodicPlanarParticleGradient (Nat.cast_pos.mpr hN) hq hq₂ (u i) R hR)
  exact hP.add (locallyLq_planarAxisBackgroundField q R hR)

theorem periodicPlanarParticlePotential_periodic {p : ℝ} (hp : 0 < p) (u : ℝ) :
    Function.Periodic (periodicPlanarParticlePotential p u) (onAxis p) := by
  intro X
  unfold periodicPlanarParticlePotential
  rw [map_add, planeToComplex_onAxis, add_sub_right_comm]
  exact periodicComplexKernel_periodic hp _

private theorem gradient_periodic_of_periodic {f : Plane → ℝ} {A : Plane}
    (h : Function.Periodic f A) : Function.Periodic (∇ f) A := by
  intro X
  unfold gradient
  rw [← fderiv_comp_add_right A]
  have hf : (fun Y => f (Y + A)) = f := funext h
  rw [hf]

theorem periodicPlanarParticleGradient_periodic {p : ℝ} (hp : 0 < p) (u : ℝ) :
    Function.Periodic (∇ (periodicPlanarParticlePotential p u)) (onAxis p) :=
  gradient_periodic_of_periodic (periodicPlanarParticlePotential_periodic hp u)

theorem periodicPlanarField_periodic {N : ℕ} (hN : 0 < N) (u : Fin N → ℝ) :
    Function.Periodic (periodicPlanarField u) (onAxis (N : ℝ)) := by
  intro X
  unfold periodicPlanarField
  have hcoord : (X + onAxis (N : ℝ)) 1 = X 1 := by simp [onAxis]
  have hG (i : Fin N) := periodicPlanarParticleGradient_periodic (Nat.cast_pos.mpr hN) (u i) X
  simp only [planarAxisBackgroundField, hcoord, hG]

private theorem integrable_fderiv_of_continuousAt_tsupport {φ : Plane → ℝ} {E : Plane → Plane}
    (hφ : ContDiff ℝ 1 φ) (hS : HasCompactSupport φ)
    (hE : ∀ X ∈ tsupport φ, ContinuousAt E X) :
    Integrable (fun X => fderiv ℝ φ X (E X)) := by
  let I := fun X => fderiv ℝ φ X (E X)
  have hzero (X : Plane) (hX : X ∉ tsupport φ) : I X = 0 := by
    simp [I, fderiv_of_notMem_tsupport (𝕜 := ℝ) hX]
  have hI : Continuous I := by
    apply continuous_iff_continuousAt.mpr
    intro X
    by_cases hX : X ∈ tsupport φ
    · exact (hφ.continuous_fderiv one_ne_zero).continuousAt.clm_apply (hE X hX)
    apply (continuousAt_const (y := (0 : ℝ))).congr
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds
      (show X ∈ (tsupport φ)ᶜ from hX)] with Y hY
    exact (hzero Y hY).symm
  exact hI.integrable_of_hasCompactSupport (HasCompactSupport.intro hS hzero)

private theorem integral_axis_lattice_eq_sum {p : ℝ} (hp : 0 < p) (u : ℝ)
    {φ : Plane → ℝ} (hφ : Continuous φ) (hS : HasCompactSupport φ) {R : ℝ}
    (hR : tsupport φ ⊆ Metric.closedBall (0 : Plane) R) (K : ℕ)
    (hK : ∀ k : ℤ, |u + (k : ℝ) * p| ≤ R → k ∈ Finset.Icc (-(K : ℤ)) K) :
    (∫ x, φ (onAxis x) ∂(latticeConfiguration p hp u).measure) =
      ∑ k ∈ Finset.Icc (-(K : ℤ)) K, φ (onAxis (u + (k : ℝ) * p)) := by
  let L (k : ℤ) := u + (k : ℝ) * p
  let F := φ ∘ onAxis
  have hL : Measurable L := measurable_of_countable _
  have hF : StronglyMeasurable F := (hφ.comp continuous_onAxis).measurable.stronglyMeasurable
  have hi : Integrable F ((Measure.count : Measure ℤ).map L) :=
    integrable_chargeTest (latticeConfiguration p hp u) hS
  have hiL : Integrable (F ∘ L) (Measure.count : Measure ℤ) :=
    (integrable_map_measure hF.aestronglyMeasurable hL.aemeasurable).mp hi
  change (∫ x, F x ∂(Measure.count : Measure ℤ).map L) = _
  rw [integral_map_of_stronglyMeasurable hL hF]
  change (∫ k, (F ∘ L) k ∂(Measure.count : Measure ℤ)) = _
  rw [integral_countable hiL]
  simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul, Function.comp_def]
  apply tsum_eq_sum
  intro k hk
  change φ (onAxis (L k)) = 0
  apply image_eq_zero_of_notMem_tsupport
  intro hmem
  have hNorm : ‖onAxis (L k)‖ ≤ R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hR hmem
  rw [norm_onAxis] at hNorm
  exact hk (hK k hNorm)

/-- A single periodic particle's field pairs with exactly its translated copies. -/
theorem integral_fderiv_periodicPlanarParticleGradient {p : ℝ} (hp : 0 < p) (u : ℝ)
    {φ : Plane → ℝ} (hφ : ContDiff ℝ 1 φ) (hS : HasCompactSupport φ) :
    (∫ X, fderiv ℝ φ X (∇ (periodicPlanarParticlePotential p u) X)) =
      2 * Real.pi * ∫ x, φ (onAxis x) ∂(latticeConfiguration p hp u).measure := by
  obtain ⟨R, _, hR⟩ := hS.isBounded.subset_closedBall_lt (0 : ℝ) (0 : Plane)
  obtain ⟨K, ψ, hK, hψ, hEq⟩ := exists_periodicParticleGradient_decomposition hp u R
  let I := Finset.Icc (-(K : ℤ)) (K : ℤ)
  let A (k : ℤ) := onAxis (u + (k : ℝ) * p)
  have hLoc (k : ℤ) : LocallyLq 1 (planarLogPoleField (A k)) :=
    locallyLq_planarLogPoleField (by norm_num) (by norm_num) (A k)
  have hInt (k : ℤ) : Integrable (fun X => fderiv ℝ φ X (planarLogPoleField (A k) X)) :=
    integrable_divergencePairing le_rfl (hLoc k) hφ hS
  have hIntψ : Integrable (fun X => fderiv ℝ φ X (∇ ψ X)) :=
    integrable_fderiv_of_continuousAt_tsupport hφ hS
      (fun X hX => continuousAt_gradient_of_harmonic (hψ X (hR hX)))
  have hH : HarmonicOnNhd ψ (tsupport φ) := hψ.mono hR
  rw [integral_congr_ae (hEq.mono (fun X hX => congrArg (fderiv ℝ φ X) hX))]
  simp_rw [map_add, map_sum]
  rw [integral_add (integrable_finsetSum _ (fun k _ => hInt k)) hIntψ,
    integral_fderiv_harmonicGradient_eq_zero hφ hS hH, add_zero]
  rw [integral_finsetSum _ (fun k _ => hInt k)]
  simp_rw [integral_fderiv_planarLogPoleField hφ hS]
  rw [← Finset.mul_sum, integral_axis_lattice_eq_sum hp u hφ.continuous hS hR K hK]

                                                                           
                                                                 
theorem divergenceCompatible_periodicPlanarField {N : ℕ} (hN : 0 < N) (u : Fin N → ℝ) :
    DivergenceCompatible (periodicOfTuple (N : ℝ) (Nat.cast_pos.mpr hN) u) (periodicPlanarField u) := by
  intro φ hD hS
  have hφ : ContDiff ℝ 1 φ := hD.of_le (by simp)
  have hp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hInt (i : Fin N) : Integrable
      (fun X => fderiv ℝ φ X (∇ (periodicPlanarParticlePotential (N : ℝ) (u i)) X)) :=
    integrable_divergencePairing le_rfl
      (locallyLq_periodicPlanarParticleGradient hp (by norm_num) (by norm_num) (u i)) hφ hS
  have hIntBG : Integrable (fun X => fderiv ℝ φ X (planarAxisBackgroundField X)) :=
    integrable_divergencePairing le_rfl (locallyLq_planarAxisBackgroundField 1) hφ hS
  unfold periodicPlanarField
  simp_rw [map_add, map_sum]
  rw [integral_add (integrable_finsetSum _ (fun i _ => hInt i)) hIntBG,
    integral_finsetSum _ (fun i _ => hInt i), integral_fderiv_planarAxisBackgroundField hφ hS]
  simp_rw [integral_fderiv_periodicPlanarParticleGradient hp _ hφ hS]
  rw [← Finset.mul_sum]
  have hCharge (i : Fin N) : Integrable (φ ∘ onAxis) (latticeConfiguration (N : ℝ) hp (u i)).measure :=
    integrable_chargeTest (latticeConfiguration (N : ℝ) hp (u i)) hS
  change _ = 2 * Real.pi * ((∫ x, (φ ∘ onAxis) x ∂(∑ i, (latticeConfiguration (N : ℝ) hp (u i)).measure)) - _)
  rw [integral_finsetSum_measure (fun i _ => hCharge i)]
  simp only [Function.comp_def]
  ring

end

end SineBetaDLR

end
