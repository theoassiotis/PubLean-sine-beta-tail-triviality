module

public import SineBetaDLR.PeriodicElectricEnergyIdentityCell

/-! # Cell weak pairing for weighted compactly supported approximants -/

@[expose] public section

open Filter MeasureTheory Set InnerProductSpace
open scoped Classical BigOperators Topology Interval

namespace SineBetaDLR
noncomputable section

/-- A periodic test made compact horizontally by the two-cell weight. -/
def periodicElectricWeightedTest (p : ℝ) (φ : Plane → ℝ) (X : Plane) : ℝ :=
  periodicElectricHorizontalWeight p (X 0) * φ X

/-- The differential of the horizontal weighting, with an explicitly chosen
limiting differential for the unweighted test. -/
def periodicElectricWeightedDifferential (p : ℝ) (φ : Plane → ℝ)
    (D : Plane → Plane →L[ℝ] ℝ) (X : Plane) : Plane →L[ℝ] ℝ :=
  periodicElectricHorizontalWeight p (X 0) • D X +
    (deriv (periodicElectricHorizontalWeight p) (X 0) * φ X) • EuclideanSpace.proj (0 : Fin 2)

private theorem continuous_periodicElectricWeightedTest (p : ℝ) {φ : Plane → ℝ}
    (hφ : Continuous φ) : Continuous (periodicElectricWeightedTest p φ) :=
  ((contDiff_periodicElectricHorizontalWeight p).continuous.comp
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous).mul hφ

private theorem weightedTest_zero_horizontal {p : ℝ} (hp : 0 < p) (φ : Plane → ℝ)
    (X : Plane) (hX : X 0 ∉ Ico (-p) p) : periodicElectricWeightedTest p φ X = 0 := by
  simp [periodicElectricWeightedTest, periodicElectricHorizontalWeight_eq_zero hp hX]

private theorem weightedDifferential_zero_horizontal {p : ℝ} (hp : 0 < p) (φ : Plane → ℝ)
    (D : Plane → Plane →L[ℝ] ℝ) (X : Plane) (hX : X 0 ∉ Ico (-p) p) :
    periodicElectricWeightedDifferential p φ D X = 0 := by
  simp [periodicElectricWeightedDifferential,
    periodicElectricHorizontalWeight_eq_zero hp hX, deriv_periodicElectricHorizontalWeight_eq_zero hp hX]

private theorem cellSource_periodic_sub {Y : Type*} {f : Plane → Y} {p : ℝ}
    (hf : Function.Periodic f (onAxis p)) (X : Plane) : f (X - onAxis p) = f X := by
  simpa only [sub_add_cancel] using (hf (X - onAxis p)).symm

private theorem cellSource_onAxis_sub (x p : ℝ) : onAxis x - onAxis p = onAxis (x-p) := by
  ext i
  fin_cases i <;> simp [onAxis]

private theorem cellSource_weighted_pair_fold {p : ℝ} (hp : 0 < p) {φ : Plane → ℝ}
    {D : Plane → Plane →L[ℝ] ℝ} {F : Plane → Plane}
    (hφ : ∀ X : Plane, X 0 ∈ Ico 0 p → φ (X-onAxis p) = φ X)
    (hD : ∀ X : Plane, X 0 ∈ Ico 0 p → D (X-onAxis p) = D X)
    (hF : Function.Periodic F (onAxis p))
    (hInt : Integrable (fun X => periodicElectricWeightedDifferential p φ D X (F X))) :
    (∫ X, periodicElectricWeightedDifferential p φ D X (F X)) =
      ∫ X in {X : Plane | X 0 ∈ Ico 0 p}, D X (F X) := by
  apply periodicElectricIntegral_fold_cells hp hInt
  · intro X hX
    rw [weightedDifferential_zero_horizontal hp φ D X hX, zero_apply]
  · intro X hX
    have hx : X 0 ∈ Icc 0 p := Ico_subset_Icc_self hX
    have hc : (X - onAxis p) 0 = X 0 - p := by simp [onAxis]
    simp only [periodicElectricWeightedDifferential, add_apply,
      smul_apply, smul_eq_mul, hc, hD X hX, hφ X hX, cellSource_periodic_sub hF]
    linear_combination (D X (F X)) * periodicElectricHorizontalWeight_add_shift hp hx +
      (φ X * (EuclideanSpace.proj (0 : Fin 2)) (F X)) *
        deriv_periodicElectricHorizontalWeight_add_shift hp hx

private theorem cellSource_circle_weighted_pair {N : ℕ} (hN : 0 < N) {u : Fin N → ℝ} {ε : ℝ}
    (hε : PeriodicElectricSmallCutoff u ε) (i : Fin N) {φ : Plane → ℝ}
    (hG : Continuous (periodicElectricWeightedTest (N : ℝ) φ))
    (hφ : ∀ X : Plane, X 0 ∈ Ico 0 (N : ℝ) → φ (X-onAxis (N : ℝ)) = φ X) :
    smearedChargeTest ε (periodicElectricWeightedTest (N : ℝ) φ) (u i) +
      smearedChargeTest ε (periodicElectricWeightedTest (N : ℝ) φ) (u i - (N : ℝ)) =
        smearedChargeTest ε φ (u i) := by
  let p : ℝ := N
  have hp : 0 < p := Nat.cast_pos.mpr hN
  let G := periodicElectricWeightedTest p φ
  have hPolar : Continuous (fun θ => planePolar ε θ) :=
    continuous_planePolar.comp (continuous_const.prodMk continuous_id)
  have hI (x : ℝ) : IntervalIntegrable (fun θ => G (planePolar ε θ + onAxis x)) volume
      (-Real.pi) Real.pi := (hG.comp (hPolar.add continuous_const)).intervalIntegrable _ _
  unfold smearedChargeTest planeCircleAverage
  rw [← mul_add, ← intervalIntegral.integral_add (hI (u i)) (hI (u i-p))]
  congr 1
  apply intervalIntegral.integral_congr
  intro θ _
  let X := planePolar ε θ + onAxis (u i)
  have hShift : planePolar ε θ + onAxis (u i-p) = X - onAxis p := by
    dsimp [X]
    rw [← cellSource_onAxis_sub, add_sub_assoc]
  have hCoord : (X - onAxis p) 0 = X 0 - p := by simp [onAxis]
  have hBound : |(planePolar ε θ) 0| ≤ ε := by
    simpa [Real.norm_eq_abs, norm_planePolar, abs_of_pos hε.positive] using
      (PiLp.norm_apply_le (planePolar ε θ) (0 : Fin 2))
  have hXc : X 0 = (planePolar ε θ) 0 + u i := by simp [X, onAxis]
  have hX : X 0 ∈ Ico 0 p := by
    have hb := abs_le.mp hBound
    exact ⟨by linarith [hε.left i], by linarith [hε.right i]⟩
  have hEq : periodicElectricWeightedTest p φ X +
      periodicElectricWeightedTest p φ (X - onAxis p) = φ X := by
    unfold periodicElectricWeightedTest
    rw [hCoord, hφ X hX, ← add_mul,
      periodicElectricHorizontalWeight_add_shift hp (Ico_subset_Icc_self hX),
      one_mul]
  change G X + G (planePolar ε θ + onAxis (u i-p)) = φ X
  rw [hShift]
  exact hEq

private theorem cellSource_smeared_weighted_vanish {N : ℕ} (hN : 0 < N) {u : Fin N → ℝ} {ε : ℝ}
    (hε : PeriodicElectricSmallCutoff u ε) (i : Fin N) {φ : Plane → ℝ} (k : ℤ)
    (hk : k ≠ 0 ∧ k ≠ -1) :
    smearedChargeTest ε (periodicElectricWeightedTest (N : ℝ) φ) (u i + (k : ℝ) * (N : ℝ)) = 0 := by
  let p : ℝ := N
  have hp : 0 < p := Nat.cast_pos.mpr hN
  have hZero (θ : ℝ) : periodicElectricWeightedTest p φ
      (planePolar ε θ + onAxis (u i + (k : ℝ) * p)) = 0 := by
    apply weightedTest_zero_horizontal hp
    have hB : |(planePolar ε θ) 0| ≤ ε := by
      simpa [Real.norm_eq_abs, norm_planePolar, abs_of_pos hε.positive] using
        (PiLp.norm_apply_le (planePolar ε θ) (0 : Fin 2))
    obtain ⟨hl, hr⟩ := abs_le.mp hB
    have hCoord : (planePolar ε θ + onAxis (u i + (k : ℝ) * p)) 0 =
        (planePolar ε θ) 0 + (u i + (k : ℝ) * p) := by simp [onAxis]
    rw [hCoord]
    intro hX
    by_cases h₀ : 0 < k
    · have hc : (1 : ℝ) ≤ k := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
      have hk' := mul_le_mul_of_nonneg_right hc hp.le
      exact (not_lt_of_ge (by linarith [hε.left i])) hX.2
    · have hc : (k : ℝ) ≤ -2 := by exact_mod_cast (show k ≤ -2 by omega)
      have hk' := mul_le_mul_of_nonneg_right hc hp.le
      exact (not_le_of_gt (by linarith [hε.right i])) hX.1
  unfold smearedChargeTest planeCircleAverage
  change (2 * Real.pi)⁻¹ * (∫ θ in -Real.pi..Real.pi,
    periodicElectricWeightedTest p φ (planePolar ε θ + onAxis (u i + (k : ℝ) * p))) = 0
  simp [hZero]

private theorem cellSource_one_particle_weighted {N : ℕ} (hN : 0 < N) {u : Fin N → ℝ} {ε : ℝ}
    (hε : PeriodicElectricSmallCutoff u ε) (i : Fin N) {φ : Plane → ℝ}
    (hψc : Continuous (periodicElectricWeightedTest (N : ℝ) φ))
    (hφ : ∀ X : Plane, X 0 ∈ Ico 0 (N : ℝ) → φ (X-onAxis (N : ℝ)) = φ X)
    (hSupp : HasCompactSupport (periodicElectricWeightedTest (N : ℝ) φ)) :
    (∫ x, smearedChargeTest ε (periodicElectricWeightedTest (N : ℝ) φ) x
      ∂(latticeConfiguration (N : ℝ) (Nat.cast_pos.mpr hN) (u i)).measure) =
      smearedChargeTest ε φ (u i) := by
  let p : ℝ := N
  have hp : 0 < p := Nat.cast_pos.mpr hN
  let ψ := periodicElectricWeightedTest p φ
  let g := smearedChargeTest ε ψ
  let f := fun k : ℤ => u i + (k : ℝ) * p
  have hf : Measurable f := measurable_of_countable _
  have hg : StronglyMeasurable g :=
    (measurable_smearedChargeTest ε hψc.measurable).stronglyMeasurable
  have hi : Integrable g ((Measure.count : Measure ℤ).map f) :=
    integrable_smearedChargeTest (latticeConfiguration p hp (u i)) hε.positive hSupp
  have hi' := (integrable_map_measure hg.aestronglyMeasurable hf.aemeasurable).mp hi
  change (∫ x, g x ∂(Measure.count : Measure ℤ).map f) = _
  rw [integral_map_of_stronglyMeasurable hf hg]
  change (∫ k, (g ∘ f) k ∂(Measure.count : Measure ℤ)) = _
  rw [integral_countable hi']
  rw [tsum_eq_sum (s := ({0, -1} : Finset ℤ))]
  · rw [Finset.sum_insert (by decide), Finset.sum_singleton]
    simpa [g, f, ψ, p, sub_eq_add_neg] using cellSource_circle_weighted_pair hN hε i hψc hφ
  · intro k hk
    have hk' : k ≠ 0 ∧ k ≠ -1 := by simpa [Finset.mem_insert, Finset.mem_singleton] using hk
    have h : (g ∘ f) k = 0 := cellSource_smeared_weighted_vanish (φ := φ) hN hε i k hk'
    rw [h, smul_zero]

private theorem cellSource_axis_weighted {p : ℝ} (hp : 0 < p) {φ : Plane → ℝ}
    (hψc : Continuous (periodicElectricWeightedTest p φ))
    (hφ : ∀ X : Plane, X 0 ∈ Ico 0 p → φ (X-onAxis p) = φ X)
    (hSupp : HasCompactSupport (periodicElectricWeightedTest p φ)) :
    (∫ x, periodicElectricWeightedTest p φ (onAxis x)) = ∫ x in Ico 0 p, φ (onAxis x) := by
  let ψ := periodicElectricWeightedTest p φ
  let g : ℝ → ℝ := fun x => ψ (onAxis x)
  let shift := fun x : ℝ => x - p
  have hg : Integrable g := integrable_backgroundTest hψc hSupp
  have hZero : ∀ x ∉ Ico (-p) p, g x = 0 := by
    intro x hx
    exact weightedTest_zero_horizontal hp φ (onAxis x) (by simpa [onAxis] using hx)
  have hDis : Disjoint (Ico 0 p) (Ico (-p) 0) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hy.2.not_ge hx.1
  have hUnion : Ico (-p) p = Ico 0 p ∪ Ico (-p) 0 := by
    ext x
    change (-p ≤ x ∧ x < p) ↔ (0 ≤ x ∧ x < p) ∨ (-p ≤ x ∧ x < 0)
    constructor
    · intro h
      by_cases h0 : 0 ≤ x
      · exact Or.inl ⟨h0, h.2⟩
      · exact Or.inr ⟨h.1, lt_of_not_ge h0⟩
    · rintro (h | h)
      · exact ⟨by linarith [h.1], h.2⟩
      · exact ⟨h.1, h.2.trans hp⟩
  have hMp : MeasurePreserving shift volume volume := measurePreserving_sub_right (volume : Measure ℝ) p
  have hEmb : MeasurableEmbedding shift := by
    simpa only [shift, sub_eq_add_neg, Homeomorph.coe_addRight] using
      (Homeomorph.addRight (-p)).measurableEmbedding
  have hPre : shift ⁻¹' Ico (-p) 0 = Ico 0 p := by
    ext x
    change (-p ≤ x-p ∧ x-p < 0) ↔ (0 ≤ x ∧ x < p)
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hShift := hMp.setIntegral_preimage_emb hEmb g (Ico (-p) 0)
  rw [hPre] at hShift
  have hIg : IntegrableOn (fun x => g (shift x)) (Ico 0 p) := by
    have hm := hMp.restrict_preimage_emb hEmb (Ico (-p) 0)
    rw [hPre] at hm
    exact (hm.integrable_comp_emb hEmb).mpr hg.integrableOn
  change (∫ x, g x) = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hZero, hUnion,
    setIntegral_union hDis measurableSet_Ico hg.integrableOn hg.integrableOn, ← hShift,
    ← integral_add hg.integrableOn hIg]
  apply setIntegral_congr_fun measurableSet_Ico
  intro x hx
  have hval : φ (onAxis (x-p)) = φ (onAxis x) := by
    rw [← cellSource_onAxis_sub]
    exact hφ (onAxis x) (by simpa [onAxis] using hx)
  change ψ (onAxis x) + ψ (onAxis (x-p)) = _
  change periodicElectricHorizontalWeight p x * φ (onAxis x) +
    periodicElectricHorizontalWeight p (x-p) * φ (onAxis (x-p)) = _
  rw [hval, ← add_mul, periodicElectricHorizontalWeight_add_shift hp (Ico_subset_Icc_self hx), one_mul]

private theorem cellSource_integrable_differential {φ : Plane → ℝ} {D : Plane → Plane →L[ℝ] ℝ}
    {F : Plane → Plane} (hApprox : SmoothTestApproximation φ D) (hF : LocallyIntegrable F volume) :
    Integrable (fun X => D X (F X)) := by
  let S := Metric.closedBall (0 : Plane) hApprox.radius
  let μ := (volume : Measure Plane).restrict S
  have hI : Integrable F μ := hF.integrableOn_isCompact (isCompact_closedBall _ _)
  have hDA : AEStronglyMeasurable D μ := aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => ((hApprox.smooth n).continuous_fderiv (by norm_num)).aestronglyMeasurable)
    (ae_restrict_of_ae hApprox.tendsto_derivative)
  have hSupp : Function.support (fun X => D X (F X)) ⊆ S := by
    intro X hX
    by_contra hn
    exact hX (by simp [hApprox.derivative_zero X hn])
  refine (integrableOn_iff_integrable_of_support_subset hSupp).mp ?_
  refine (hI.norm.const_mul hApprox.derivativeBound).mono'
    ((ContinuousLinearMap.apply ℝ ℝ).aestronglyMeasurable_comp₂ hI.aestronglyMeasurable hDA) ?_
  filter_upwards [ae_restrict_of_ae hApprox.tendsto_derivative] with X hX
  have hb : ‖D X‖ ≤ hApprox.derivativeBound :=
    le_of_tendsto hX.norm (Eventually.of_forall (fun n => hApprox.derivative_le n X))
  exact ((D X).le_opNorm (F X)).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

/-- The whole-plane weak equation, tested by a compact horizontal
partition, becomes the exact one-cell equation. The hypothesis concerns
only the smooth approximation of the weighted, vertically compact test. -/
theorem periodicElectricCell_weak_pairing_of_localSmoothApproximation {N : ℕ} (hN : 0 < N)
    {u : Fin N → ℝ} {ε : ℝ} (hε : PeriodicElectricSmallCutoff u ε)
    {φ : Plane → ℝ} {D : Plane → Plane →L[ℝ] ℝ}
    (hψc : Continuous (periodicElectricWeightedTest (N : ℝ) φ))
    (hφ : ∀ X : Plane, X 0 ∈ Ico 0 (N : ℝ) → φ (X-onAxis (N : ℝ)) = φ X)
    (hD : ∀ X : Plane, X 0 ∈ Ico 0 (N : ℝ) → D (X-onAxis (N : ℝ)) = D X)
    (hApprox : SmoothTestApproximation (periodicElectricWeightedTest (N : ℝ) φ)
      (periodicElectricWeightedDifferential (N : ℝ) φ D)) :
    (∫ X in periodicElectricCell N, D X (periodicElectricTruncatedField hN u ε X)) =
      2 * Real.pi * ((∑ i, smearedChargeTest ε φ (u i)) - ∫ x in Ico 0 (N : ℝ), φ (onAxis x)) := by
  let p : ℝ := N
  have hp : 0 < p := Nat.cast_pos.mpr hN
  let γ := periodicOfTuple p hp u
  let F := periodicElectricTruncatedField hN u ε
  let ψ := periodicElectricWeightedTest p φ
  let Dψ := periodicElectricWeightedDifferential p φ D
  have hLp : LocallyLq 1 (periodicPlanarField u) :=
    locallyLq_periodicPlanarField hN (by norm_num) (by norm_num) u
  have hIntF : LocallyIntegrable F volume :=
    (hLp.truncatedField (γ := γ) zero_lt_one (by norm_num)).locallyIntegrable le_rfl
  have hWeak : SmearedDivergenceCompatible ε γ F :=
    (divergenceCompatible_periodicPlanarField hN u).truncated hLp le_rfl (by norm_num) hε.positive
  have hSupp : HasCompactSupport ψ :=
    HasCompactSupport.intro (isCompact_closedBall _ _) hApprox.limit_zero
  have hPair := hWeak.pairing_of_smoothApproximation hIntF hε.positive hApprox
  have hFold := cellSource_weighted_pair_fold hp hφ hD (periodicElectricTruncatedField_periodic hN u ε)
    (cellSource_integrable_differential hApprox hIntF)
  have hCharge : (∫ x, smearedChargeTest ε ψ x ∂γ.measure) = ∑ i, smearedChargeTest ε φ (u i) := by
    change (∫ x, smearedChargeTest ε ψ x ∂(∑ i, (latticeConfiguration p hp (u i)).measure)) = _
    rw [integral_finsetSum_measure (fun i _ =>
      integrable_smearedChargeTest (latticeConfiguration p hp (u i)) hε.positive hSupp)]
    apply Finset.sum_congr rfl
    intro i _
    exact cellSource_one_particle_weighted hN hε i hψc hφ hSupp
  have hBg := cellSource_axis_weighted hp hψc hφ hSupp
  change (∫ X, Dψ X (F X)) = 2 * Real.pi *
    ((∫ x, smearedChargeTest ε ψ x ∂γ.measure) - ∫ x, ψ (onAxis x)) at hPair
  rw [hFold, hCharge, hBg] at hPair
  exact hPair

theorem periodicElectricCell_weak_pairing_of_smoothApproximation {N : ℕ} (hN : 0 < N)
    {u : Fin N → ℝ} {ε : ℝ} (hε : PeriodicElectricSmallCutoff u ε)
    {φ : Plane → ℝ} {D : Plane → Plane →L[ℝ] ℝ}
    (hφc : Continuous φ) (hφ : Function.Periodic φ (onAxis (N : ℝ)))
    (hD : Function.Periodic D (onAxis (N : ℝ)))
    (hApprox : SmoothTestApproximation (periodicElectricWeightedTest (N : ℝ) φ)
      (periodicElectricWeightedDifferential (N : ℝ) φ D)) :
    (∫ X in periodicElectricCell N, D X (periodicElectricTruncatedField hN u ε X)) =
      2 * Real.pi * ((∑ i, smearedChargeTest ε φ (u i)) - ∫ x in Ico 0 (N : ℝ), φ (onAxis x)) :=
  periodicElectricCell_weak_pairing_of_localSmoothApproximation hN hε
    (continuous_periodicElectricWeightedTest _ hφc) (fun X _ => cellSource_periodic_sub hφ X)
    (fun X _ => cellSource_periodic_sub hD X) hApprox

end
end SineBetaDLR
end
