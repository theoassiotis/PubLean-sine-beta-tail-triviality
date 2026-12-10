module

public import SineBetaDLR.PeriodicElectricEnergyIdentityCellSource
public import SineBetaDLR.PeriodicElectricEnergyIdentitySmoothing
public import SineBetaDLR.PeriodicElectricEnergyIdentityCompactApprox
public import SineBetaDLR.PeriodicElectricEnergyIdentityVertical
public import SineBetaDLR.PeriodicElectricCompatibilityTruncated

/-! # Removing the two adjacent poles on the horizontal testing strip -/

@[expose] public section

open Filter MeasureTheory Set InnerProductSpace
open scoped BigOperators Classical Topology Gradient

namespace SineBetaDLR
noncomputable section

private theorem strip_head_sub_axis (X : Plane) (a : ℝ) : (X-onAxis a) 0 = X 0-a := by
  simp [onAxis]

private theorem strip_vert_sub_axis (X : Plane) (a : ℝ) : (X-onAxis a) 1 = X 1 := by
  simp [onAxis]

private theorem strip_abs_head_sub_le_norm (X : Plane) (a : ℝ) : |X 0-a| ≤ ‖X-onAxis a‖ := by
  simpa only [Real.norm_eq_abs, strip_head_sub_axis] using PiLp.norm_apply_le (X-onAxis a) 0

theorem periodicElectricStrip_far_lattice {N : ℕ} (hN : 0 < N) {u : Fin N → ℝ} {ε : ℝ}
    (hε : PeriodicElectricSmallCutoff u ε) {X : Plane} (hX : X 0 ∈ Icc (-(N : ℝ)) (N : ℝ))
    (i : Fin N) {k : ℤ} (hk : k ≠ 0 ∧ k ≠ -1) :
    ε < |X 0 - (u i + (k : ℝ) * (N : ℝ))| := by
  have hp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hl : -(N : ℝ) ≤ X 0 := hX.1
  have hr : X 0 ≤ (N : ℝ) := hX.2
  by_cases h₀ : 0 < k
  · have hc : (1 : ℝ) ≤ k := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
    have hk' := mul_le_mul_of_nonneg_right hc hp.le
    have hlt : X 0 - (u i + (k : ℝ) * (N : ℝ)) < -ε := by linarith [hε.left i]
    rw [abs_of_neg (hlt.trans (neg_lt_zero.mpr hε.positive))]
    linarith
  · have hc : (k : ℝ) ≤ -2 := by exact_mod_cast (show k ≤ -2 by omega)
    have hk' := mul_le_mul_of_nonneg_right hc hp.le
    have hlt : ε < X 0 - (u i + (k : ℝ) * (N : ℝ)) := by linarith [hε.right i]
    rw [abs_of_pos (hε.positive.trans hlt)]
    exact hlt

/-- The analytic sine quotient after removing the two poles visible in the
support of the horizontal weighting. -/
structure PeriodicElectricStripFactors {N : ℕ} (u : Fin N → ℝ) where
  quotient : Fin N → ℂ → ℂ
  analytic : ∀ i z, AnalyticAt ℂ (quotient i) z
  factorization : ∀ i z, periodicParticleSineFactor (N : ℝ) (u i) z =
    ((z - (u i : ℂ)) * (z - ((u i - (N : ℝ) : ℝ) : ℂ))) * quotient i z
  nonzero : ∀ i (X : Plane), X 0 ∈ Icc (-(N : ℝ)) (N : ℝ) → quotient i (planeToComplex X) ≠ 0

noncomputable def periodicElectricStripFactors {N : ℕ} (hN : 0 < N) {u : Fin N → ℝ} {ε : ℝ}
    (hε : PeriodicElectricSmallCutoff u ε) : PeriodicElectricStripFactors u := by
  have hp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have e (i : Fin N) : ∃ g : ℂ → ℂ, (∀ z, AnalyticAt ℂ g z) ∧
      (∀ z, periodicParticleSineFactor (N : ℝ) (u i) z =
        ((z - (u i : ℂ)) * (z - ((u i - (N : ℝ) : ℝ) : ℂ))) * g z) ∧
      (∀ X : Plane, X 0 ∈ Icc (-(N : ℝ)) (N : ℝ) → g (planeToComplex X) ≠ 0) := by
    let a : ℂ := u i
    let b : ℂ := (u i - (N : ℝ) : ℝ)
    have hab : a ≠ b := by
      intro h
      have he := congrArg Complex.re h
      change u i = u i - (N : ℝ) at he
      linarith
    let s : Finset ℂ := {a, b}
    have hs : ∀ z ∈ s, periodicParticleSineFactor (N : ℝ) (u i) z = 0 := by
      intro z hz
      apply (periodicParticleSineFactor_eq_zero_iff hp _ _).mpr
      rcases (show z = a ∨ z = b from by simpa [s] using hz) with rfl | rfl
      · exact ⟨0, by simp [a]⟩
      · exact ⟨-1, by simp [b, sub_eq_add_neg]⟩
    obtain ⟨g, hg, he, hn⟩ := exists_periodicParticleSineFactor_quotient hp (u i) s hs
    refine ⟨g, hg, fun z => ?_, fun X hX => ?_⟩
    · have ha : a ∉ ({b} : Finset ℂ) := by simpa using hab
      simpa only [s, Finset.prod_insert ha, Finset.prod_singleton] using he z
    · apply hn
      by_cases hz : periodicParticleSineFactor (N : ℝ) (u i) (planeToComplex X) = 0
      · obtain ⟨k, hk⟩ := (periodicParticleSineFactor_eq_zero_iff hp _ _).mp hz
        right
        have hXk : X = onAxis (u i + (k : ℝ) * (N : ℝ)) := by
          apply planeToComplex.injective
          simpa only [planeToComplex_onAxis] using hk
        by_cases h0 : k = 0
        · simp [s, hk, h0, a]
        by_cases h1 : k = -1
        · simp [s, hk, h1, b, sub_eq_add_neg]
        have hb := periodicElectricStrip_far_lattice hN hε hX i ⟨h0,h1⟩
        rw [hXk] at hb
        simp [onAxis, hε.positive.not_gt] at hb
      · exact Or.inl hz
  choose g hg he hn using e
  exact ⟨g, hg, he, hn⟩

def periodicElectricStripRegularPart {N : ℕ} {u : Fin N → ℝ}
    (g : PeriodicElectricStripFactors u) (i : Fin N) (X : Plane) : ℝ :=
  -Real.log ‖g.quotient i (planeToComplex X)‖

theorem contDiffAt_periodicElectricStripRegularPart {N : ℕ} {u : Fin N → ℝ}
    (g : PeriodicElectricStripFactors u) (i : Fin N) {X : Plane}
    (hX : X 0 ∈ Icc (-(N : ℝ)) (N : ℝ)) :
    ContDiffAt ℝ (↑(⊤ : ℕ∞)) (periodicElectricStripRegularPart g i) X := by
  have hq : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun Y => g.quotient i (planeToComplex Y)) X :=
    ((g.analytic i (planeToComplex X)).contDiffAt.restrict_scalars ℝ).comp X
      planeToComplex.toContinuousLinearEquiv.contDiff.contDiffAt
  have hn := g.nonzero i X hX
  exact ((hq.norm ℂ hn).log (norm_ne_zero_iff.mpr hn)).neg

def periodicElectricStripClippedPotential {N : ℕ} {u : Fin N → ℝ}
    (g : PeriodicElectricStripFactors u) (ε : ℝ) (X : Plane) : ℝ :=
  (∑ i, (periodicElectricStripRegularPart g i X +
    periodicElectricClippedPole ε (onAxis (u i)) X +
    periodicElectricClippedPole ε (onAxis (u i - (N : ℝ))) X)) + Real.pi * |X 1|

theorem continuousAt_periodicElectricStripClippedPotential {N : ℕ} {u : Fin N → ℝ}
    (g : PeriodicElectricStripFactors u) {ε : ℝ} (hε : 0 < ε) {X : Plane}
    (hX : X 0 ∈ Icc (-(N : ℝ)) (N : ℝ)) :
    ContinuousAt (periodicElectricStripClippedPotential g ε) X := by
  apply ContinuousAt.add
  · apply tendsto_finsetSum Finset.univ
    intro i _
    exact (((contDiffAt_periodicElectricStripRegularPart g i hX).continuousAt).add
      (continuous_periodicElectricClippedPole hε _).continuousAt).add
      (continuous_periodicElectricClippedPole hε _).continuousAt
  · exact continuousAt_const.mul ((EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).continuous.continuousAt.abs)

private theorem strip_factor_potential_eq {N : ℕ} {u : Fin N → ℝ}
    (g : PeriodicElectricStripFactors u) (i : Fin N) (X : Plane)
    (hZ : periodicParticleSineFactor (N : ℝ) (u i) (planeToComplex X) ≠ 0) :
    periodicPlanarParticlePotential (N : ℝ) (u i) X =
      periodicElectricStripRegularPart g i X - Real.log ‖X-onAxis (u i)‖ -
        Real.log ‖X-onAxis (u i - (N : ℝ))‖ := by
  rw [g.factorization] at hZ
  rcases mul_ne_zero_iff.mp hZ with ⟨hP,hG⟩
  rcases mul_ne_zero_iff.mp hP with ⟨hL,hR⟩
  unfold periodicPlanarParticlePotential periodicComplexKernel periodicElectricStripRegularPart
  change -Real.log ‖periodicParticleSineFactor (N : ℝ) (u i) (planeToComplex X)‖ = _
  rw [g.factorization, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hP) (norm_ne_zero_iff.mpr hG),
    norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hL) (norm_ne_zero_iff.mpr hR)]
  rw [← planeToComplex_onAxis (u i), ← planeToComplex_onAxis (u i - (N : ℝ)), ← map_sub, ← map_sub,
    LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  ring

private theorem strip_point_ne_of_sine_nonzero {N : ℕ} (hN : 0 < N) {u : Fin N → ℝ}
    {i : Fin N} {X : Plane} (hZ : periodicParticleSineFactor (N : ℝ) (u i) (planeToComplex X) ≠ 0)
    (k : ℤ) : X ≠ onAxis (u i + (k : ℝ) * (N : ℝ)) := by
  intro h
  apply hZ
  rw [h, planeToComplex_onAxis]
  exact (periodicParticleSineFactor_eq_zero_iff (Nat.cast_pos.mpr hN) _ _).mpr ⟨k,rfl⟩

private theorem strip_sine_nonzero_of_off_axis {N : ℕ} (hN : 0 < N) {u : Fin N → ℝ}
    (i : Fin N) {X : Plane} (hX : X 1 ≠ 0) :
    periodicParticleSineFactor (N : ℝ) (u i) (planeToComplex X) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := (periodicParticleSineFactor_eq_zero_iff (Nat.cast_pos.mpr hN) _ _).mp h
  apply hX
  simpa only [planeToComplex_im, Complex.ofReal_im] using congrArg Complex.im hk

theorem periodicElectricStripClippedPotential_eq {N : ℕ} (hN : 0 < N) {u : Fin N → ℝ}
    (g : PeriodicElectricStripFactors u) {ε : ℝ} (hε : 0 < ε) {X : Plane}
    (hZ : ∀ i, periodicParticleSineFactor (N : ℝ) (u i) (planeToComplex X) ≠ 0) :
    periodicElectricStripClippedPotential g ε X = periodicElectricPotential u (planeToComplex X) -
      ∑ i, (truncationPotential ε (X-onAxis (u i)) +
        truncationPotential ε (X-onAxis (u i-(N : ℝ)))) := by
  have hL (i : Fin N) : X ≠ onAxis (u i) := by
    simpa using strip_point_ne_of_sine_nonzero hN (hZ i) 0
  have hR (i : Fin N) : X ≠ onAxis (u i-(N : ℝ)) := by
    simpa [sub_eq_add_neg] using strip_point_ne_of_sine_nonzero hN (hZ i) (-1)
  have h (i : Fin N) : periodicElectricStripRegularPart g i X +
      periodicElectricClippedPole ε (onAxis (u i)) X +
      periodicElectricClippedPole ε (onAxis (u i - (N : ℝ))) X =
      periodicPlanarParticlePotential (N : ℝ) (u i) X -
        (truncationPotential ε (X-onAxis (u i)) + truncationPotential ε (X-onAxis (u i-(N : ℝ)))) := by
    rw [periodicElectricClippedPole_eq hε (hL i), periodicElectricClippedPole_eq hε (hR i),
      strip_factor_potential_eq g i X (hZ i)]
    ring
  unfold periodicElectricStripClippedPotential periodicElectricPotential
  simp_rw [h, Finset.sum_sub_distrib, periodicPlanarParticlePotential, planeToComplex_im]
  ring

theorem periodicElectricStripClippedPotential_eq_of_cell {N : ℕ} (hN : 0 < N) {u : Fin N → ℝ}
    (g : PeriodicElectricStripFactors u) {ε : ℝ} (hε : PeriodicElectricSmallCutoff u ε) {X : Plane}
    (hX : X 0 ∈ Ico 0 (N : ℝ))
    (hZ : ∀ i, periodicParticleSineFactor (N : ℝ) (u i) (planeToComplex X) ≠ 0) :
    periodicElectricStripClippedPotential g ε X = periodicElectricCellTruncatedPotential u ε X := by
  rw [periodicElectricStripClippedPotential_eq hN g hε.positive hZ, periodicElectricCellTruncatedPotential]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hy : ε ≤ X 0 - (u i - (N : ℝ)) := by linarith [hX.1, hε.right i]
  have hz := truncationPotential_eq_zero_of_le hε.positive
    ((hy.trans (le_abs_self _)).trans (strip_abs_head_sub_le_norm X (u i - (N : ℝ))))
  rw [hz, add_zero]

private theorem strip_onAxis_add (a b : ℝ) : onAxis (a+b) = onAxis a + onAxis b := by
  ext j
  fin_cases j <;> simp [onAxis]

private theorem strip_rawPotential_periodic {N : ℕ} (hN : 0 < N) (u : Fin N → ℝ) (X : Plane) :
    periodicElectricPotential u (planeToComplex (X-onAxis (N : ℝ))) =
      periodicElectricPotential u (planeToComplex X) := by
  rw [map_sub, planeToComplex_onAxis]
  simpa only [Complex.ofReal_natCast, sub_add_cancel] using
    (periodicElectricPotential_periodic hN u (planeToComplex X-(N : ℂ))).symm

theorem periodicElectricStripClippedPotential_shift {N : ℕ} (hN : 0 < N) {u : Fin N → ℝ}
    (g : PeriodicElectricStripFactors u) {ε : ℝ} (hε : PeriodicElectricSmallCutoff u ε) {X : Plane}
    (hX : X 0 ∈ Ico 0 (N : ℝ)) :
    periodicElectricStripClippedPotential g ε (X-onAxis (N : ℝ)) =
      periodicElectricStripClippedPotential g ε X := by
  let p : ℝ := N
  have hp : 0 < p := Nat.cast_pos.mpr hN
  let H := periodicElectricStripClippedPotential g ε
  have hJump (Y : Plane) (hY : Y 0 = X 0) (hY' : Y 1 ≠ 0) : H (Y-onAxis p) = H Y := by
    change periodicElectricStripClippedPotential g ε (Y-onAxis p) =
      periodicElectricStripClippedPotential g ε Y
    have hZ i := strip_sine_nonzero_of_off_axis hN (u := u) i hY'
    have hZ' i := strip_sine_nonzero_of_off_axis hN (u := u) i
      (show (Y-onAxis p) 1 ≠ 0 by rw [strip_vert_sub_axis]; exact hY')
    rw [periodicElectricStripClippedPotential_eq hN g hε.positive hZ',
      periodicElectricStripClippedPotential_eq_of_cell hN g hε (hY ▸ hX) hZ,
      periodicElectricCellTruncatedPotential, strip_rawPotential_periodic hN u]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have hz₁ : ε ≤ u i - (Y-onAxis p) 0 := by
      rw [strip_head_sub_axis, hY]
      linarith [hX.2, hε.left i]
    have hzabs : u i - (Y-onAxis p) 0 ≤ |(Y-onAxis p) 0 - u i| := by
      simpa only [neg_sub] using neg_le_abs ((Y-onAxis p) 0 - u i)
    have hz₂ := truncationPotential_eq_zero_of_le hε.positive
      ((hz₁.trans hzabs).trans (strip_abs_head_sub_le_norm (Y-onAxis p) (u i)))
    have hEq : (Y-onAxis p) - onAxis (u i-p) = Y-onAxis (u i) := by
      rw [sub_sub, ← strip_onAxis_add]
      congr 2
      ring
    rw [hz₂, zero_add, hEq]
  by_cases hx : X 1 = 0
  · let Y (n : ℕ) := X + periodicElectricSmoothingScale n • planeVerticalVector
    have hY0 (n : ℕ) : (Y n) 0 = X 0 := by simp [Y, planeVerticalVector]
    have hY1 (n : ℕ) : (Y n) 1 ≠ 0 := by
      simpa [Y, planeVerticalVector, hx] using (periodicElectricSmoothingScale_pos n).ne'
    have hF := tendsto_const_nhds (x := X) |>.add
      (tendsto_periodicElectricSmoothingScale.smul (tendsto_const_nhds (x := planeVerticalVector)))
    have hLim : Tendsto Y atTop (𝓝 X) := by simpa only [Y, zero_smul, add_zero] using hF
    have hX' : X 0 ∈ Icc (-p) p := ⟨by linarith [hX.1], hX.2.le⟩
    have hShift : (X-onAxis p) 0 ∈ Icc (-p) p := by
      rw [strip_head_sub_axis]
      exact ⟨by linarith [hX.1], by linarith [hX.2]⟩
    have hleft := (continuousAt_periodicElectricStripClippedPotential g hε.positive hShift).tendsto.comp
      (hLim.sub (tendsto_const_nhds (x := onAxis p)))
    have hright := (continuousAt_periodicElectricStripClippedPotential g hε.positive hX').tendsto.comp hLim
    have heq : (fun n => H (Y n-onAxis p)) = (fun n => H (Y n)) := funext (fun n => hJump _ (hY0 n) (hY1 n))
    change Tendsto (fun n => H (Y n-onAxis p)) atTop (𝓝 (H (X-onAxis p))) at hleft
    rw [heq] at hleft
    exact tendsto_nhds_unique hleft hright
  · exact hJump X rfl hx

private theorem strip_cutoffCorrection_lattice {N : ℕ} (hN : 0 < N) {u : Fin N → ℝ} {ε : ℝ}
    (hε : PeriodicElectricSmallCutoff u ε) {X : Plane} (hX : X 0 ∈ Icc (-(N : ℝ)) (N : ℝ))
    (i : Fin N) : cutoffCorrection (latticeConfiguration (N : ℝ) (Nat.cast_pos.mpr hN) (u i)) ε X =
      truncationGradient ε (X-onAxis (u i)) + truncationGradient ε (X-onAxis (u i-(N : ℝ))) := by
  let p : ℝ := N
  have hp : 0 < p := Nat.cast_pos.mpr hN
  let L (k : ℤ) := u i + (k : ℝ) * p
  let K (y : ℝ) := truncationGradient ε (X-onAxis y)
  have hL : Measurable L := measurable_of_countable _
  have hK : StronglyMeasurable K := ((measurable_truncationGradient ε).comp
    (measurable_const.sub continuous_onAxis.measurable)).stronglyMeasurable
  have hI : Integrable K ((Measure.count : Measure ℤ).map L) :=
    integrable_cutoffCorrection_term (latticeConfiguration p hp (u i)) ε X
  have hi := (integrable_map_measure hK.aestronglyMeasurable hL.aemeasurable).mp hI
  change (∫ y, K y ∂(Measure.count : Measure ℤ).map L) = _
  rw [integral_map_of_stronglyMeasurable hL hK]
  change (∫ k, (K ∘ L) k ∂(Measure.count : Measure ℤ)) = _
  rw [integral_countable hi]
  simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul, Function.comp_def]
  rw [tsum_eq_sum (s := ({0,-1} : Finset ℤ))]
  · rw [Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [L, K, p, sub_eq_add_neg]
  · intro k hk
    have hk' : k ≠ 0 ∧ k ≠ -1 := by simpa using hk
    have hz := (periodicElectricStrip_far_lattice hN hε hX i hk').trans_le
      (strip_abs_head_sub_le_norm X (L k))
    exact ite_eq_right (not_lt_of_ge hz.le)

theorem periodicElectricTruncatedField_strip_eq {N : ℕ} (hN : 0 < N) {u : Fin N → ℝ} {ε : ℝ}
    (hε : PeriodicElectricSmallCutoff u ε) {X : Plane} (hX : X 0 ∈ Icc (-(N : ℝ)) (N : ℝ)) :
    periodicElectricTruncatedField hN u ε X = periodicPlanarField u X -
      ∑ i, (truncationGradient ε (X-onAxis (u i)) + truncationGradient ε (X-onAxis (u i-(N : ℝ)))) := by
  let p : ℝ := N
  have hp : 0 < p := Nat.cast_pos.mpr hN
  change periodicPlanarField u X -
    (∫ x, truncationGradient ε (X-onAxis x) ∂(∑ i, (latticeConfiguration p hp (u i)).measure)) = _
  rw [integral_finsetSum_measure (fun i _ => integrable_cutoffCorrection_term
    (latticeConfiguration p hp (u i)) ε X)]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => strip_cutoffCorrection_lattice hN hε hX i)

theorem innerSL_periodicPlanarParticleGradient_strip {N : ℕ} (hN : 0 < N) {u : Fin N → ℝ}
    (g : PeriodicElectricStripFactors u) (i : Fin N) {X : Plane}
    (hX : X 0 ∈ Icc (-(N : ℝ)) (N : ℝ)) (hV : X 1 ≠ 0) :
    innerSL ℝ (∇ (periodicPlanarParticlePotential (N : ℝ) (u i)) X) =
      fderiv ℝ (periodicElectricStripRegularPart g i) X +
        innerSL ℝ (planarLogPoleField (onAxis (u i)) X) +
        innerSL ℝ (planarLogPoleField (onAxis (u i-(N : ℝ))) X) := by
  have hC : Continuous (fun Y : Plane => Y 1) := PiLp.continuous_apply 2 _ _
  have hNear : ∀ᶠ Y in 𝓝 X, Y 1 ≠ 0 :=
    (isOpen_ne.preimage hC).mem_nhds hV
  have hEq : periodicPlanarParticlePotential (N : ℝ) (u i) =ᶠ[𝓝 X]
      (fun Y => periodicElectricStripRegularPart g i Y + (-Real.log ‖Y-onAxis (u i)‖) +
        (-Real.log ‖Y-onAxis (u i-(N : ℝ))‖)) := by
    filter_upwards [hNear] with Y hY
    simpa only [sub_eq_add_neg] using strip_factor_potential_eq g i Y (strip_sine_nonzero_of_off_axis hN i hY)
  have hZ := strip_sine_nonzero_of_off_axis hN (u := u) i hV
  have hL : X ≠ onAxis (u i) := by simpa using strip_point_ne_of_sine_nonzero hN hZ 0
  have hR : X ≠ onAxis (u i-(N : ℝ)) := by
    simpa [sub_eq_add_neg] using strip_point_ne_of_sine_nonzero hN hZ (-1)
  have hReg := ((contDiffAt_periodicElectricStripRegularPart g i hX).differentiableAt (by norm_num)).hasFDerivAt
  have hd := ((hReg.add (hasFDerivAt_neg_log_norm_sub hL)).add
    (hasFDerivAt_neg_log_norm_sub hR)).congr_of_eventuallyEq hEq
  change (toDual ℝ Plane) _ = _
  rw [toDual_gradient, hd.fderiv]


/-- Smooth each capped pole and the axial cusp after the two visible logarithmic
singularities have been removed. The remaining analytic factors stay fixed. -/
def periodicElectricStripSmoothPotential {N : ℕ} {u : Fin N → ℝ}
    (g : PeriodicElectricStripFactors u) (ε δ : ℝ) (X : Plane) : ℝ :=
  (∑ i, (periodicElectricStripRegularPart g i X +
    periodicElectricSmoothPole ε δ (onAxis (u i)) X +
    periodicElectricSmoothPole ε δ (onAxis (u i - (N : ℝ))) X)) + periodicElectricSmoothCusp δ X

theorem contDiffAt_periodicElectricStripSmoothPotential {N : ℕ} {u : Fin N → ℝ}
    (g : PeriodicElectricStripFactors u) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    {X : Plane} (hX : X 0 ∈ Icc (-(N : ℝ)) (N : ℝ)) :
    ContDiffAt ℝ (↑(⊤ : ℕ∞)) (periodicElectricStripSmoothPotential g ε δ) X := by
  have hs := ContDiffAt.sum (s := Finset.univ) (fun (i : Fin N) _ =>
    ((contDiffAt_periodicElectricStripRegularPart g i hX).add
      (contDiff_periodicElectricSmoothPole hε hδ (onAxis (u i))).contDiffAt).add
      (contDiff_periodicElectricSmoothPole hε hδ (onAxis (u i - (N : ℝ)))).contDiffAt)
  change ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun Y =>
    (∑ i, (periodicElectricStripRegularPart g i Y +
      periodicElectricSmoothPole ε δ (onAxis (u i)) Y +
      periodicElectricSmoothPole ε δ (onAxis (u i - (N : ℝ))) Y)) +
    periodicElectricSmoothCusp δ Y) X
  exact hs.add (contDiff_periodicElectricSmoothCusp hδ).contDiffAt

theorem fderiv_periodicElectricStripSmoothPotential {N : ℕ} {u : Fin N → ℝ}
    (g : PeriodicElectricStripFactors u) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    {X : Plane} (hX : X 0 ∈ Icc (-(N : ℝ)) (N : ℝ)) :
    fderiv ℝ (periodicElectricStripSmoothPotential g ε δ) X =
      (∑ i, (fderiv ℝ (periodicElectricStripRegularPart g i) X +
        fderiv ℝ (periodicElectricSmoothPole ε δ (onAxis (u i))) X +
        fderiv ℝ (periodicElectricSmoothPole ε δ (onAxis (u i - (N : ℝ)))) X)) +
        fderiv ℝ (periodicElectricSmoothCusp δ) X := by
  have hreg (i : Fin N) :=
    ((contDiffAt_periodicElectricStripRegularPart g i hX).differentiableAt (by norm_num)).hasFDerivAt
  have hpole (A : Plane) :=
    ((contDiff_periodicElectricSmoothPole hε hδ A).differentiable (by norm_num) X).hasFDerivAt
  have hcusp :=
    ((contDiff_periodicElectricSmoothCusp hδ).differentiable (by norm_num) X).hasFDerivAt
  have hsum := HasFDerivAt.sum (u := Finset.univ) (fun i _ =>
    ((hreg i).add (hpole (onAxis (u i)))).add (hpole (onAxis (u i - (N : ℝ)))))
  have he : periodicElectricStripSmoothPotential g ε δ =
      (∑ i, (periodicElectricStripRegularPart g i +
        periodicElectricSmoothPole ε δ (onAxis (u i)) +
        periodicElectricSmoothPole ε δ (onAxis (u i - (N : ℝ))))) +
      periodicElectricSmoothCusp δ := by
    funext Y
    simp only [periodicElectricStripSmoothPotential, Pi.add_apply, Finset.sum_apply]
  rw [he]
  exact (hsum.add hcusp).fderiv

theorem tendsto_periodicElectricStripSmoothPotential {N : ℕ} {u : Fin N → ℝ}
    (g : PeriodicElectricStripFactors u) {ε : ℝ} (hε : 0 < ε) (X : Plane) :
    Tendsto (fun n => periodicElectricStripSmoothPotential g ε (periodicElectricSmoothingScale n) X)
      atTop (𝓝 (periodicElectricStripClippedPotential g ε X)) := by
  apply Tendsto.add _ (tendsto_periodicElectricSmoothCusp tendsto_periodicElectricSmoothingScale X)
  apply tendsto_finsetSum Finset.univ
  intro i _
  exact ((tendsto_const_nhds.add
    (tendsto_periodicElectricSmoothPole tendsto_periodicElectricSmoothingScale hε _ X)).add
    (tendsto_periodicElectricSmoothPole tendsto_periodicElectricSmoothingScale hε _ X))

private theorem ae_periodicElectricDiff_pole {ε : ℝ} (A : Plane) :
    ∀ᵐ X : Plane ∂volume, ‖X - A‖ ≠ ε := by
  change volume {X : Plane | ¬ ‖X - A‖ ≠ ε} = 0
  have hset : {X : Plane | ¬ ‖X - A‖ ≠ ε} = Metric.sphere A ε := by
    ext X
    simp only [mem_ofPred_eq, not_not, Metric.mem_sphere, dist_eq_norm]
  rw [hset]
  exact Measure.addHaar_sphere volume A ε

theorem ae_tendsto_fderiv_periodicElectricStripSmoothPotential {N : ℕ} (hN : 0 < N) {u : Fin N → ℝ}
    (g : PeriodicElectricStripFactors u) {ε : ℝ} (hε : PeriodicElectricSmallCutoff u ε) :
    ∀ᵐ X : Plane ∂volume, X 0 ∈ Icc (-(N : ℝ)) (N : ℝ) →
      Tendsto (fun n => fderiv ℝ (periodicElectricStripSmoothPotential g ε (periodicElectricSmoothingScale n)) X)
        atTop (𝓝 (innerSL ℝ (periodicElectricTruncatedField hN u ε X))) := by
  have hl : ∀ᵐ X : Plane ∂volume, ∀ i : Fin N, ‖X - onAxis (u i)‖ ≠ ε :=
    ae_all_iff.2 (fun i => ae_periodicElectricDiff_pole _)
  have hr : ∀ᵐ X : Plane ∂volume, ∀ i : Fin N, ‖X - onAxis (u i - (N : ℝ))‖ ≠ ε :=
    ae_all_iff.2 (fun i => ae_periodicElectricDiff_pole _)
  filter_upwards [hl, hr, ae_plane_coordinate_one_ne_zero] with X hlX hrX hV
  intro hX
  simp_rw [fderiv_periodicElectricStripSmoothPotential g hε.positive (periodicElectricSmoothingScale_pos _) hX]
  have hSum := tendsto_finsetSum Finset.univ (fun (i : Fin N) _ =>
    ((tendsto_const_nhds (x := fderiv ℝ (periodicElectricStripRegularPart g i) X)).add
      (tendsto_fderiv_periodicElectricSmoothPole tendsto_periodicElectricSmoothingScale
        periodicElectricSmoothingScale_pos hε.positive _ X (hlX i))).add
      (tendsto_fderiv_periodicElectricSmoothPole tendsto_periodicElectricSmoothingScale
        periodicElectricSmoothingScale_pos hε.positive _ X (hrX i)))
  have hFinal := hSum.add (tendsto_fderiv_periodicElectricSmoothCusp
    tendsto_periodicElectricSmoothingScale periodicElectricSmoothingScale_pos X hV)
  convert hFinal using 2
  rw [periodicElectricTruncatedField_strip_eq hN hε hX, periodicPlanarField]
  simp only [map_sub, map_add, map_sum, innerSL_periodicPlanarParticleGradient_strip hN g _ hX hV]
  rw [add_sub_right_comm]
  rw [← Finset.sum_sub_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    abel

private theorem continuous_periodicElectricSmoothPole_joint {ε : ℝ} (hε : 0 < ε) (A : Plane) :
    Continuous (fun p : ℝ × Plane => periodicElectricSmoothPole ε p.1 A p.2) := by
  let z : ℝ × Plane → ℝ := fun p => ‖p.2-A‖^2
  have hz : Continuous z := ((continuous_snd.sub continuous_const).norm).pow 2
  have ha : Continuous (fun p : ℝ × Plane => periodicElectricSmoothMax (ε^2) p.1 (z p)) := by
    unfold periodicElectricSmoothMax periodicElectricSmoothAbs
    fun_prop
  exact continuous_const.mul (ha.log fun p =>
    ((sq_pos_of_pos hε).trans_le ((le_max_right _ _).trans (le_periodicElectricSmoothMax _ _ _))).ne')

private theorem exists_stripSmoothPole_bounds {ε : ℝ} (hε : 0 < ε) (A : Plane) {K : Set Plane}
    (hK : IsCompact K) :
    ∃ M B : ℝ, 0 ≤ M ∧ 0 ≤ B ∧ ∀ n X, X ∈ K →
      ‖periodicElectricSmoothPole ε (periodicElectricSmoothingScale n) A X‖ ≤ M ∧
      ‖fderiv ℝ (periodicElectricSmoothPole ε (periodicElectricSmoothingScale n) A) X‖ ≤ B := by
  have hK' : IsCompact (Icc (0 : ℝ) 1 ×ˢ K) := isCompact_Icc.prod hK
  obtain ⟨M, hM⟩ := hK'.exists_bound_of_continuousOn
    (continuous_periodicElectricSmoothPole_joint hε A).continuousOn
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn
    ((continuous_id.sub (continuous_const (y := A))).norm.continuousOn)
  refine ⟨max M 0, (ε^2)⁻¹ * max D 0, le_max_right .., by positivity, fun n X hX => ⟨?_,?_⟩⟩
  · exact (hM (periodicElectricSmoothingScale n, X) ⟨⟨(periodicElectricSmoothingScale_pos n).le,
      periodicElectricSmoothingScale_le_one n⟩, hX⟩).trans (le_max_left ..)
  · exact (norm_fderiv_periodicElectricSmoothPole_le hε (periodicElectricSmoothingScale_pos n) A X).trans
      (mul_le_mul_of_nonneg_left ((by simpa only [Pi.sub_apply, id_eq, Real.norm_of_nonneg (norm_nonneg _)] using hD X hX :
        ‖X-A‖ ≤ D).trans (le_max_left ..)) (by positivity))

theorem exists_periodicElectricStripSmoothPotential_bounds {N : ℕ} {u : Fin N → ℝ}
    (g : PeriodicElectricStripFactors u) {ε : ℝ} (hε : 0 < ε) {K : Set Plane}
    (hK : IsCompact K) (hcoord : ∀ X ∈ K, X 0 ∈ Icc (-(N : ℝ)) (N : ℝ)) :
    ∃ M B : ℝ, 0 ≤ M ∧ 0 ≤ B ∧ ∀ n X, X ∈ K →
      ‖periodicElectricStripSmoothPotential g ε (periodicElectricSmoothingScale n) X‖ ≤ M ∧
      ‖fderiv ℝ (periodicElectricStripSmoothPotential g ε (periodicElectricSmoothingScale n)) X‖ ≤ B := by
  have hReg (i : Fin N) : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ X ∈ K,
      ‖periodicElectricStripRegularPart g i X‖ ≤ A ∧
      ‖fderiv ℝ (periodicElectricStripRegularPart g i) X‖ ≤ B := by
    have hC (X : Plane) (hX : X ∈ K) := contDiffAt_periodicElectricStripRegularPart g i (hcoord X hX)
    obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn
      (fun X hX => (hC X hX).continuousAt.continuousWithinAt)
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
      (fun X hX => ((hC X hX).continuousAt_fderiv (by norm_num)).continuousWithinAt)
    exact ⟨max A 0, max B 0, le_max_right .., le_max_right .., fun X hX =>
      ⟨(hA X hX).trans (le_max_left ..), (hB X hX).trans (le_max_left ..)⟩⟩
  choose A B hA hB hReg using hReg
  choose Al Bl hAl hBl hL using (fun i : Fin N => exists_stripSmoothPole_bounds hε (onAxis (u i)) hK)
  choose Ar Br hAr hBr hR using
    (fun i : Fin N => exists_stripSmoothPole_bounds hε (onAxis (u i - (N : ℝ))) hK)
  let P : Plane →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn P.continuous.continuousOn
  let M := (∑ i, (A i + Al i + Ar i)) + Real.pi * (max C 0 + 1)
  let D := (∑ i, (B i + Bl i + Br i)) + Real.pi * ‖P‖
  have hM : 0 ≤ M := by
    apply add_nonneg (Finset.sum_nonneg (fun i _ => add_nonneg (add_nonneg (hA i) (hAl i)) (hAr i)))
    positivity
  have hD : 0 ≤ D :=
    add_nonneg (Finset.sum_nonneg (fun i _ => add_nonneg (add_nonneg (hB i) (hBl i)) (hBr i))) (by positivity)
  refine ⟨M, D, hM, hD, fun n X hX => ⟨?_,?_⟩⟩
  · have hc : ‖periodicElectricSmoothCusp (periodicElectricSmoothingScale n) X‖ ≤
        Real.pi * (max C 0 + 1) := by
      unfold periodicElectricSmoothCusp
      rw [norm_mul, Real.norm_of_nonneg Real.pi_pos.le,
        Real.norm_of_nonneg (periodicElectricSmoothAbs_pos (periodicElectricSmoothingScale_pos n) _).le]
      refine mul_le_mul_of_nonneg_left
        ((periodicElectricSmoothAbs_le (periodicElectricSmoothingScale_pos n).le _).trans ?_) Real.pi_pos.le
      exact add_le_add ((hC X hX).trans (le_max_left ..)) (periodicElectricSmoothingScale_le_one n)
    unfold periodicElectricStripSmoothPotential
    refine (norm_add_le ..).trans (add_le_add ?_ hc)
    refine (norm_sum_le ..).trans (Finset.sum_le_sum (fun i _ => ?_))
    exact (norm_add_le ..).trans (add_le_add
      ((norm_add_le ..).trans (add_le_add (hReg i X hX).1 (hL i n X hX).1)) (hR i n X hX).1)
  · rw [fderiv_periodicElectricStripSmoothPotential g hε (periodicElectricSmoothingScale_pos n) (hcoord X hX)]
    refine (norm_add_le ..).trans (add_le_add ?_
      (norm_fderiv_periodicElectricSmoothCusp_le (periodicElectricSmoothingScale_pos n) X))
    refine (norm_sum_le ..).trans (Finset.sum_le_sum (fun i _ => ?_))
    exact (norm_add_le ..).trans (add_le_add
      ((norm_add_le ..).trans (add_le_add (hReg i X hX).2 (hL i n X hX).2)) (hR i n X hX).2)


private def periodicElectricTestWeight (p R : ℝ) (X : Plane) : ℝ :=
  periodicElectricHorizontalWeight p (X 0) * periodicElectricVerticalCutoff R (X 1)

private def periodicElectricVerticalTest (R : ℝ) (H : Plane → ℝ) (X : Plane) : ℝ :=
  periodicElectricVerticalCutoff R (X 1) * H X

private def periodicElectricVerticalTestDifferential (R : ℝ) (H : Plane → ℝ) (F : Plane → Plane)
    (X : Plane) : Plane →L[ℝ] ℝ :=
  periodicElectricVerticalCutoff R (X 1) • innerSL ℝ (F X) +
    (deriv (periodicElectricVerticalCutoff R) (X 1) * H X) •
      (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ)

private theorem periodicElectricTestWeight_contDiff (p R : ℝ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (periodicElectricTestWeight p R) :=
  ((contDiff_periodicElectricHorizontalWeight p).comp
    (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).contDiff).mul
    ((contDiff_periodicElectricVerticalCutoff R).comp
      (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).contDiff)

private theorem periodicElectricTestWeight_tsupport {p R : ℝ} (hp : 0 < p) :
    tsupport (periodicElectricTestWeight p R) ⊆ {X : Plane | X 0 ∈ Icc (-p) p} := by
  apply closure_minimal _ (isClosed_Icc.preimage
    (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).continuous)
  intro X hX
  by_contra hc
  change X 0 ∉ Icc (-p) p at hc
  have h0 := periodicElectricHorizontalWeight_eq_zero hp (fun hi => hc (Ico_subset_Icc_self hi))
  exact hX (by rw [periodicElectricTestWeight, h0, zero_mul])

private theorem periodicElectricTestWeight_compactSupport {p R : ℝ} (hp : 0 < p) (hR : 0 ≤ R) :
    HasCompactSupport (periodicElectricTestWeight p R) := by
  let K : Set (ℝ × ℝ) := Icc (-p) p ×ˢ Icc (-(R+1)) (R+1)
  have hC : Continuous (planeCartesian : ℝ × ℝ → Plane) := by
    have he : (planeCartesian : ℝ × ℝ → Plane) =
        fun xy => onAxis xy.1 + xy.2 • planeVerticalVector := by
      funext xy
      exact planeCartesian_eq xy.1 xy.2
    rw [he]
    exact (continuous_onAxis.comp continuous_fst).add (continuous_snd.smul continuous_const)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  apply HasCompactSupport.of_support_subset_isCompact (hK.image hC)
  intro X hX
  have hx : X 0 ∈ Icc (-p) p :=
    periodicElectricTestWeight_tsupport (R := R) hp (subset_closure hX)
  have hy : |X 1| ≤ R+1 := by
    by_contra! hY
    exact hX (by
      simp [periodicElectricTestWeight, periodicElectricVerticalCutoff_eq_zero hR hY.le])
  refine ⟨(X 0, X 1), ⟨hx, abs_le.mp hy⟩, ?_⟩
  ext i
  fin_cases i <;> rfl

private theorem fderiv_periodicElectricTestWeight (p R : ℝ) (X : Plane) :
    fderiv ℝ (periodicElectricTestWeight p R) X =
      (periodicElectricHorizontalWeight p (X 0) * deriv (periodicElectricVerticalCutoff R) (X 1)) •
        (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ) +
      (periodicElectricVerticalCutoff R (X 1) * deriv (periodicElectricHorizontalWeight p) (X 0)) •
        (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ) := by
  let P0 : Plane →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let P1 : Plane →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have h0 := ((contDiff_periodicElectricHorizontalWeight p).differentiable (by norm_num) (X 0)).hasDerivAt
  have h1 := ((contDiff_periodicElectricVerticalCutoff R).differentiable (by norm_num) (X 1)).hasDerivAt
  have h0' := h0.comp_hasFDerivAt X P0.hasFDerivAt
  have h1' := h1.comp_hasFDerivAt X P1.hasFDerivAt
  have hD := (h0'.mul h1').fderiv
  change fderiv ℝ (periodicElectricTestWeight p R) X = _ at hD
  rw [hD]
  simp only [smul_smul, P0, P1, Function.comp_apply]
  rfl

private theorem periodicElectricTestWeight_differential_eq (p R : ℝ) (H : Plane → ℝ)
    (F : Plane → Plane) (X : Plane) :
    periodicElectricTestWeight p R X • innerSL ℝ (F X) + H X • fderiv ℝ (periodicElectricTestWeight p R) X =
      periodicElectricWeightedDifferential p (periodicElectricVerticalTest R H)
        (periodicElectricVerticalTestDifferential R H F) X := by
  rw [fderiv_periodicElectricTestWeight]
  ext U
  simp only [periodicElectricTestWeight, periodicElectricWeightedDifferential,
    periodicElectricVerticalTest, periodicElectricVerticalTestDifferential, smul_add,
    add_apply, smul_apply, smul_eq_mul]
  ring

private theorem periodicElectricStrip_weighted_smoothApproximation {N : ℕ} (hN : 0 < N)
    {u : Fin N → ℝ} {ε R : ℝ} (hε : PeriodicElectricSmallCutoff u ε)
    (g : PeriodicElectricStripFactors u) (hR : 0 ≤ R) :
    Nonempty (SmoothTestApproximation (periodicElectricWeightedTest (N : ℝ)
      (periodicElectricVerticalTest R (periodicElectricStripClippedPotential g ε)))
      (periodicElectricWeightedDifferential (N : ℝ)
        (periodicElectricVerticalTest R (periodicElectricStripClippedPotential g ε))
        (periodicElectricVerticalTestDifferential R (periodicElectricStripClippedPotential g ε)
          (periodicElectricTruncatedField hN u ε)))) := by
  let w := periodicElectricTestWeight (N : ℝ) R
  let H := periodicElectricStripClippedPotential g ε
  let F := periodicElectricTruncatedField hN u ε
  let f (n : ℕ) := periodicElectricStripSmoothPotential g ε (periodicElectricSmoothingScale n)
  have hp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hw := periodicElectricTestWeight_compactSupport hp hR
  have hcoord : ∀ X ∈ tsupport w, X 0 ∈ Icc (-(N : ℝ)) (N : ℝ) :=
    fun _ hX => periodicElectricTestWeight_tsupport hp hX
  obtain ⟨M, B, hM, hB, hb⟩ := exists_periodicElectricStripSmoothPotential_bounds g hε.positive hw hcoord
  have hSmooth (n : ℕ) (X : Plane) (hX : X ∈ tsupport w) : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (f n) X :=
    contDiffAt_periodicElectricStripSmoothPotential g hε.positive (periodicElectricSmoothingScale_pos n) (hcoord X hX)
  have hDeriv : ∀ᵐ X : Plane ∂volume, X ∈ tsupport w →
      Tendsto (fun n => fderiv ℝ (f n) X) atTop (𝓝 (innerSL ℝ (F X))) :=
    (ae_tendsto_fderiv_periodicElectricStripSmoothPotential hN g hε).mono (fun X hX h => hX (hcoord X h))
  have h := smoothTestApproximation_mul_of_localBounds
    (periodicElectricTestWeight_contDiff (N : ℝ) R) hw hSmooth hM hB
    (fun n X hx => (hb n X hx).1) (fun n X hx => (hb n X hx).2)
    (fun X _ => tendsto_periodicElectricStripSmoothPotential g hε.positive X) hDeriv
  have hV : (fun X => w X * H X) =
      periodicElectricWeightedTest (N : ℝ) (periodicElectricVerticalTest R H) := by
    funext X
    simp only [w, periodicElectricTestWeight, periodicElectricWeightedTest, periodicElectricVerticalTest, mul_assoc]
  rw [hV, funext (periodicElectricTestWeight_differential_eq (N : ℝ) R H F)] at h
  exact h

private theorem continuous_periodicElectricStrip_weighted {N : ℕ} (hN : 0 < N) {u : Fin N → ℝ}
    {ε R : ℝ} (hε : 0 < ε) (g : PeriodicElectricStripFactors u) :
    Continuous (periodicElectricWeightedTest (N : ℝ)
      (periodicElectricVerticalTest R (periodicElectricStripClippedPotential g ε))) := by
  let w := periodicElectricTestWeight (N : ℝ) R
  let H := periodicElectricStripClippedPotential g ε
  have he : periodicElectricWeightedTest (N : ℝ) (periodicElectricVerticalTest R H) =
      fun X => w X * H X := by
    funext X
    simp only [w, periodicElectricTestWeight, periodicElectricWeightedTest, periodicElectricVerticalTest, mul_assoc]
  rw [he]
  apply continuous_iff_continuousAt.mpr
  intro X
  by_cases hX : X ∈ tsupport w
  · exact (periodicElectricTestWeight_contDiff (N : ℝ) R).continuous.continuousAt.mul
      (continuousAt_periodicElectricStripClippedPotential g hε
        (periodicElectricTestWeight_tsupport (Nat.cast_pos.mpr hN) hX))
  · apply continuousAt_const.congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hX] with Y hY
    rw [show w Y = 0 from hY, zero_mul]

private theorem periodicElectricStrip_planeToComplex_re (X : Plane) : (planeToComplex X).re = X 0 := by
  rw [planeToComplex, Complex.orthonormalBasisOneI_repr_symm_apply]
  simp

private theorem periodicElectricStrip_verticalTest_smeared {N : ℕ} (hN : 0 < N)
    {u : Fin N → ℝ} {ε R : ℝ} (hε : PeriodicElectricSmallCutoff u ε)
    (g : PeriodicElectricStripFactors u) (hR : ε ≤ R) (i : Fin N) :
    smearedChargeTest ε (periodicElectricVerticalTest R (periodicElectricStripClippedPotential g ε)) (u i) =
      smearedChargeTest ε (periodicElectricCellTruncatedPotential u ε) (u i) := by
  rw [smearedChargeTest_eq_complexCircleAverage, smearedChargeTest_eq_complexCircleAverage]
  apply Real.circleAverage_congr_sphere
  intro z hz
  let X := planeToComplex.symm z
  have hzre := re_mem_cell_of_mem_particle_disk hε i (Metric.sphere_subset_closedBall hz)
  have hX : X 0 ∈ Ico 0 (N : ℝ) := by
    apply Ioo_subset_Ico_self
    simpa only [X, ← periodicElectricStrip_planeToComplex_re, LinearIsometryEquiv.apply_symm_apply] using hzre
  have hZ (j : Fin N) : periodicParticleSineFactor (N : ℝ) (u j) (planeToComplex X) ≠ 0 := by
    rw [show planeToComplex X = z from LinearIsometryEquiv.apply_symm_apply _ _]
    apply periodicParticleSineFactor_ne_zero_in_cell (Nat.cast_pos.mpr hN)
      ⟨hε.positive.trans (hε.left j), by linarith [hε.right j, hε.positive]⟩ hzre
    exact sub_ne_zero.mp (norm_pos_iff.mp (hε.positive.trans_le (norm_sub_particle_of_circle hε i j hz)))
  have hv : |X 1| ≤ ε := by
    have hh := Complex.abs_im_le_norm (z - (u i : ℂ))
    have hnorm : ‖z - (u i : ℂ)‖ = ε := by
      simpa [Metric.mem_sphere, dist_eq_norm, abs_of_pos hε.positive] using hz
    rwa [Complex.sub_im, Complex.ofReal_im, sub_zero, hnorm, ← show X 1 = z.im by
      simp only [← planeToComplex_im, X, LinearIsometryEquiv.apply_symm_apply]] at hh
  change periodicElectricVerticalTest R (periodicElectricStripClippedPotential g ε) X = _
  rw [periodicElectricVerticalTest, periodicElectricVerticalCutoff_eq_one (hv.trans hR), one_mul]
  exact periodicElectricStripClippedPotential_eq_of_cell hN g hε hX hZ

private theorem periodicElectricStrip_verticalTest_axis {N : ℕ} (hN : 0 < N)
    {u : Fin N → ℝ} {ε R : ℝ} (hε : PeriodicElectricSmallCutoff u ε)
    (g : PeriodicElectricStripFactors u) (hR : 0 ≤ R) :
    (∫ x in Ico 0 (N : ℝ),
        periodicElectricVerticalTest R (periodicElectricStripClippedPotential g ε) (onAxis x)) =
      ∫ x in Ico 0 (N : ℝ), periodicElectricCellTruncatedPotential u ε (onAxis x) := by
  have hu : ∀ᵐ x : ℝ ∂volume, ∀ i : Fin N, x ≠ u i :=
    ae_all_iff.2 (fun i => by simp [ae_iff, measure_singleton])
  have h0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff, measure_singleton]
  apply setIntegral_congr_ae measurableSet_Ico
  filter_upwards [hu, h0] with x hux hx0 hx
  have hZ (i : Fin N) :
      periodicParticleSineFactor (N : ℝ) (u i) (planeToComplex (onAxis x)) ≠ 0 := by
    rw [planeToComplex_onAxis]
    exact periodicParticleSineFactor_ne_zero_in_cell (Nat.cast_pos.mpr hN)
      ⟨hε.positive.trans (hε.left i), by linarith [hε.right i, hε.positive]⟩
      (by simpa only [Complex.ofReal_re] using (show x ∈ Ioo 0 (N : ℝ) from ⟨lt_of_le_of_ne hx.1 hx0.symm, hx.2⟩))
      (Complex.ofReal_injective.ne (hux i))
  have hX : (onAxis x) 0 ∈ Ico 0 (N : ℝ) := by simpa [onAxis] using hx
  rw [periodicElectricVerticalTest, periodicElectricVerticalCutoff_eq_one
    (show |(onAxis x) 1| ≤ R by simpa [onAxis] using hR), one_mul]
  exact periodicElectricStripClippedPotential_eq_of_cell hN g hε hX hZ

private theorem periodicElectricStrip_vertical_pairing {N : ℕ} (hN : 0 < N)
    {u : Fin N → ℝ} {ε R : ℝ} (hε : PeriodicElectricSmallCutoff u ε)
    (g : PeriodicElectricStripFactors u) (hR : ε ≤ R) :
    (∫ X in periodicElectricCell N,
      periodicElectricVerticalCutoff R (X 1) * ‖periodicElectricTruncatedField hN u ε X‖^2 +
        deriv (periodicElectricVerticalCutoff R) (X 1) * periodicElectricStripClippedPotential g ε X *
          periodicElectricTruncatedField hN u ε X 1) =
      2 * Real.pi * periodicElectricCellSourcePairing u ε := by
  let p : ℝ := N
  let H := periodicElectricStripClippedPotential g ε
  let F := periodicElectricTruncatedField hN u ε
  let φ := periodicElectricVerticalTest R H
  let D := periodicElectricVerticalTestDifferential R H F
  have hR₀ : 0 ≤ R := hε.positive.le.trans hR
  have hφ (X : Plane) (hX : X 0 ∈ Ico 0 (N : ℝ)) : φ (X-onAxis (N : ℝ)) = φ X := by
    simp only [φ, periodicElectricVerticalTest, strip_vert_sub_axis, H,
      periodicElectricStripClippedPotential_shift hN g hε hX]
  have hF (X : Plane) : F (X-onAxis (N : ℝ)) = F X := by
    simpa only [F, sub_add_cancel] using
      (periodicElectricTruncatedField_periodic hN u ε (X-onAxis (N : ℝ))).symm
  have hD (X : Plane) (hX : X 0 ∈ Ico 0 (N : ℝ)) : D (X-onAxis (N : ℝ)) = D X := by
    simp only [D, periodicElectricVerticalTestDifferential, strip_vert_sub_axis, hF, H,
      periodicElectricStripClippedPotential_shift hN g hε hX]
  obtain ⟨hApprox⟩ := periodicElectricStrip_weighted_smoothApproximation hN hε g hR₀
  have h := periodicElectricCell_weak_pairing_of_localSmoothApproximation hN hε
    (continuous_periodicElectricStrip_weighted hN hε.positive g) hφ hD hApprox
  change (∫ X in periodicElectricCell N, D X (F X)) =
    2 * Real.pi * ((∑ i, smearedChargeTest ε φ (u i)) - ∫ x in Ico 0 p, φ (onAxis x)) at h
  have hd (X : Plane) : D X (F X) = periodicElectricVerticalCutoff R (X 1) * ‖F X‖^2 +
      deriv (periodicElectricVerticalCutoff R) (X 1) * H X * F X 1 := by
    simp [D, periodicElectricVerticalTestDifferential, innerSL_apply_apply]
  simp_rw [hd] at h
  have hCircle (i : Fin N) : smearedChargeTest ε φ (u i) =
      smearedChargeTest ε (periodicElectricCellTruncatedPotential u ε) (u i) :=
    periodicElectricStrip_verticalTest_smeared hN hε g hR i
  have hAxis : (∫ x in Ico 0 p, φ (onAxis x)) =
      ∫ x in Ico 0 p, periodicElectricCellTruncatedPotential u ε (onAxis x) :=
    periodicElectricStrip_verticalTest_axis hN hε g hR₀
  simp_rw [hCircle, hAxis] at h
  exact h

private theorem periodicElectricStrip_tailIntegrable {N : ℕ} (hN : 0 < N)
    {u : Fin N → ℝ} {ε r : ℝ} (hε : PeriodicElectricSmallCutoff u ε) (g : PeriodicElectricStripFactors u)
    (hHeight : max ε (Real.log 2 / (2 * Real.pi / (N : ℝ))) ≤ r)
    (hH : AEStronglyMeasurable (periodicElectricStripClippedPotential g ε)
      (volume.restrict (periodicElectricCell N)))
    (hF : Measurable (periodicElectricTruncatedField hN u ε)) :
    IntegrableOn (fun X => |periodicElectricStripClippedPotential g ε X| *
      ‖periodicElectricTruncatedField hN u ε X‖) {X : Plane | r < |X 1|}
      (volume.restrict (periodicElectricCell N)) := by
  let T : Set Plane := {X : Plane | r < |X 1|}
  let C := periodicElectricCell N
  let H := periodicElectricStripClippedPotential g ε
  let F := periodicElectricTruncatedField hN u ε
  have hp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hT : MeasurableSet T := measurableSet_lt measurable_const
    ((EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).continuous.abs.measurable)
  have hC : MeasurableSet C :=
    measurableSet_Ico.preimage (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).continuous.measurable
  have hSub : T ∩ C ⊆ strip (N : ℝ) ∩ periodicVerticalTail N := by
    intro X hX
    have hx : X 0 ∈ Ico 0 (N : ℝ) := hX.2
    exact ⟨⟨by linarith [hx.1], hx.2.le⟩, (le_max_right _ _).trans (hHeight.trans hX.1.le)⟩
  have hd' : Integrable (fun X => (2 * (N : ℝ)) * ‖periodicPlanarField u X‖)
      ((volume.restrict C).restrict T) := by
    rw [Measure.restrict_restrict hT]
    exact ((integrableOn_norm_periodicPlanarField_verticalTail hN u (N : ℝ)).mono_set hSub).const_mul (2 * (N : ℝ))
  change Integrable (fun X => |H X| * ‖F X‖) ((volume.restrict C).restrict T)
  apply hd'.mono' (by
    change AEStronglyMeasurable ((fun X => |H X|) * fun X => ‖F X‖) ((volume.restrict C).restrict T)
    simpa only [Real.norm_eq_abs] using
      ((hH.mono_measure (Measure.restrict_le_self (s := T))).norm.mul hF.aestronglyMeasurable.norm))
  rw [Measure.restrict_restrict hT]
  filter_upwards [ae_restrict_mem (hT.inter hC)] with X hX
  have hx : X 0 ∈ Ico 0 (N : ℝ) := hX.2
  have hR : ε ≤ |X 1| := (le_max_left _ _).trans (hHeight.trans hX.1.le)
  have hv : X 1 ≠ 0 := by intro hz; simp [hz, hε.positive.not_ge] at hR
  have hF' : F X = periodicPlanarField u X := truncatedField_eq_of_cutoff_le_abs_height _ _ hR
  have hH' : H X = periodicElectricPotential u (planeToComplex X) := by
    dsimp only [H]
    rw [periodicElectricStripClippedPotential_eq_of_cell hN g hε hx
      (fun i => strip_sine_nonzero_of_off_axis hN i hv), periodicElectricCellTruncatedPotential]
    have hpole (i : Fin N) : truncationPotential ε (X - onAxis (u i)) = 0 := by
      apply truncationPotential_eq_zero_of_le hε.positive
      have hn := PiLp.norm_apply_le (X - onAxis (u i)) (1 : Fin 2)
      exact hR.trans (by simpa only [Real.norm_eq_abs, strip_vert_sub_axis] using hn)
    simp [hpole]
  have hsmall := exp_small_of_mem_periodicVerticalTail hN (hSub hX).2
  rw [hF', hH', Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (abs_periodicElectricPotential_le_exp hN u X hsmall).trans
    ((mul_le_mul_of_nonneg_left (hsmall.trans (by norm_num)) (by positivity)).trans_eq (mul_one _))

set_option maxHeartbeats 1200000 in
/-- The electrostatic energy on a single periodic cell, for each positive
cutoff small enough that its circles stay separate and inside that cell. -/
theorem periodicElectricCellEnergy_eq {N : ℕ} (hN : 0 < N) {u : Fin N → ℝ} {ε : ℝ}
    (hε : PeriodicElectricSmallCutoff u ε) :
    (2 * Real.pi)⁻¹ * (∫ X in periodicElectricCell N, ‖periodicElectricTruncatedField hN u ε X‖^2) +
      (N : ℝ) * Real.log ε = periodicEnergyValue N u + 4 * (N : ℝ) * ε := by
  let g := periodicElectricStripFactors hN hε
  let H := periodicElectricStripClippedPotential g ε
  let F := periodicElectricTruncatedField hN u ε
  let r := max ε (Real.log 2 / (2 * Real.pi / (N : ℝ)))
  have hp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hr₁ : ε ≤ r := le_max_left _ _
  have hr : 0 ≤ r := hε.positive.le.trans hr₁
  have hC : MeasurableSet (periodicElectricCell N) :=
    measurableSet_Ico.preimage (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).continuous.measurable
  have hSubset : periodicElectricCell N ⊆ strip (N : ℝ) := by
    intro X hX
    change X 0 ∈ Ico 0 (N : ℝ) at hX
    exact ⟨by linarith [hX.1], hX.2.le⟩
  have hConst : Measurable (fun _ : Plane => u) := measurable_const
  have hMeas := (measurable_periodicPlanarTruncatedField N hN ε).comp (hConst.prodMk measurable_id)
  have hF : Measurable F := hMeas
  have hHc : ContinuousOn H (periodicElectricCell N) := fun X hX =>
    (continuousAt_periodicElectricStripClippedPotential g hε.positive (hSubset hX)).continuousWithinAt
  have hH := hHc.aestronglyMeasurable hC (μ := (volume : Measure Plane))
  have hL := memLp_two_periodicPlanarTruncatedField_strip hN u hε.positive (N : ℝ)
  have hIntStrip : IntegrableOn (fun X => ‖F X‖^2) (strip (N : ℝ)) :=
    (memLp_two_iff_integrable_sq_norm hL.aestronglyMeasurable).mp hL
  have hInt : IntegrableOn (fun X => ‖F X‖^2) (periodicElectricCell N) :=
    hIntStrip.mono_set hSubset
  have hTail := periodicElectricStrip_tailIntegrable hN hε g (r := r) le_rfl hH hF
  have hPair := periodicElectricCell_pairing_of_verticalCutoffs (N := N) (F := F) (H := H)
    (source := 2 * Real.pi * periodicElectricCellSourcePairing u ε)
    hr hF.aestronglyMeasurable hH hInt hTail
    (fun n => periodicElectricStrip_vertical_pairing hN hε g
      (hr₁.trans (le_add_of_nonneg_right (Nat.cast_nonneg n))))
  apply periodicElectricCellEnergy_eq_of_pairing hN hε
  change (2 * Real.pi)⁻¹ * (∫ X in periodicElectricCell N, ‖F X‖^2) = _
  rw [hPair]
  field_simp [Real.pi_ne_zero]

end
end SineBetaDLR
end
