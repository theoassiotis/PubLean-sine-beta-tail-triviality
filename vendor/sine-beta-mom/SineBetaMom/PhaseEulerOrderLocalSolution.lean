module

public import SineBetaMom.PhaseEulerLocalEquation
import SineBetaMom.PhasePathObservation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

/-- The phase equation on a compact interval, with the same driver,
raw past and left-point sums as the global phase contract. -/
def SolvesLocalPhaseSDE (P : PhaseModel) (β δ spectral : ℝ)
    (X : ℝ → P.Sample → ℝ) (a b : ℝ) : Prop :=
  (∀ t ∈ Icc a b, @Measurable P.Sample ℝ (noisePast P t) _ (X t)) ∧
    (∀ᵐ ω ∂P.law, ContinuousOn (fun t => X t ω) (Icc a b)) ∧
    ∀ c d : ℝ, a ≤ c → d ≤ b → c ≤ d →
      Tendsto (fun n : ℕ => ∫⁻ ω, ENNReal.ofReal
        ((X d ω - X c ω - (∫ t in Icc c d, phaseDrift β δ spectral t (X t ω)) -
          phaseNoiseSum (phaseWithSameNoise P (fun _ t => X t)) spectral c d n ω)^2) ∂P.law)
        atTop (𝓝 0)

theorem SolvesLocalPhaseSDE.restrict {P : PhaseModel} {β δ spectral a b c d : ℝ}
    {X : ℝ → P.Sample → ℝ} (h : SolvesLocalPhaseSDE P β δ spectral X a b)
    (hc : a ≤ c) (hd : d ≤ b) : SolvesLocalPhaseSDE P β δ spectral X c d :=
  ⟨fun t ht => h.1 t (Icc_subset_Icc hc hd ht),
    h.2.1.mono fun _ hω => hω.mono (Icc_subset_Icc hc hd),
    fun s t hs ht hst => h.2.2 s t (hc.trans hs) (ht.trans hd) hst⟩

theorem solvesLocalPhaseSDE_of_solvesPhaseSDE {P : PhaseModel} {β δ : ℝ}
    (h : SolvesPhaseSDE P β δ) (spectral a b : ℝ) :
    SolvesLocalPhaseSDE P β δ spectral (P.phase spectral) a b :=
  ⟨fun t _ => (h spectral).1 t,
    (h spectral).2.1.mono fun _ hω => hω.1.continuousOn,
    fun c d _ _ hcd => (h spectral).2.2 c d hcd⟩

theorem exists_finiteStart_solvesLocalPhaseSDE {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) (β δ spectral : ℝ) {a b : ℝ} (hab : a ≤ b)
    (x₀ : P.Sample → ℝ) (hx₀ : @Measurable P.Sample ℝ (noisePast P a) _ x₀) :
    ∃ X : ℝ → P.Sample → ℝ, X a = x₀ ∧ SolvesLocalPhaseSDE P β δ spectral X a b := by
  obtain ⟨X, hX, hm, hc, hEq⟩ := exists_finiteStartPhaseSolution hNoise β δ spectral hab x₀ hx₀
  exact ⟨X, hX, hm, hc, hEq⟩

private theorem exists_localPhase_jointVersion {P : PhaseModel} (hNoise : IsBrownianNoise P)
    {β δ spectral a b : ℝ} (hab : a ≤ b) {X : ℝ → P.Sample → ℝ}
    (hX : SolvesLocalPhaseSDE P β δ spectral X a b) :
    ∃ Y : ℝ → P.Sample → ℝ, Measurable (Function.uncurry Y) ∧
      ∀ᵐ ω ∂P.law, ∀ t ∈ Icc a b, Y t ω = X t ω := by
  let c (t : ℝ) := max a (min t b)
  have hc (t : ℝ) : c t ∈ Icc a b := ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  have hccont : Continuous c := continuous_const.max (continuous_id.min continuous_const)
  let Z (t : ℝ) := X (c t)
  have hM (t : ℝ) : Measurable (Z t) := (hX.1 _ (hc t)).mono (noisePast_le_space hNoise _) le_rfl
  have hC : ∀ᵐ ω ∂P.law, Continuous (fun t => Z t ω) := by
    filter_upwards [hX.2.1] with ω hω
    change Continuous ((fun t => X t ω) ∘ c)
    exact continuousOn_univ.mp (hω.comp (hccont.continuousOn (s := univ)) (fun t _ => hc t))
  obtain ⟨Y, hY, hEq⟩ := exists_measurable_continuousPath_version hM hC
  refine ⟨fun t ω => Y ω t, ?_, ?_⟩
  · exact measurable_uncurry_of_continuous_of_measurable (fun ω => (Y ω).continuous) fun t =>
      (ContinuousMap.measurable_eval t).comp hY
  · filter_upwards [hEq] with ω hω t ht
    have h : c t = t := by unfold c; rw [min_eq_left ht.2, max_eq_right ht.1]
    rw [hω t]
    simp only [Z,h]

private theorem localPhase_riemann_L2 {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {β δ spectral a b : ℝ} (hab : a ≤ b)
    {X : ℝ → P.Sample → ℝ} (hX : SolvesLocalPhaseSDE P β δ spectral X a b) :
    let R (n : ℕ) (ω : P.Sample) := phaseEulerRiemannSum a b n (fun t => Real.sin (X t ω))
    let I (ω : P.Sample) := ∫ t in Icc a b, Real.sin (X t ω)
    (∀ n, MemLp (fun ω => I ω - R n ω) 2 P.law) ∧
      Tendsto (fun n => ∫ ω, (I ω - R n ω)^2 ∂P.law) atTop (𝓝 0) := by
  let R (n : ℕ) (ω : P.Sample) := phaseEulerRiemannSum a b n (fun t => Real.sin (X t ω))
  let I (ω : P.Sample) := ∫ t in Icc a b, Real.sin (X t ω)
  let L := b-a
  have hR (n : ℕ) : Measurable (R n) := by
    unfold R phaseEulerRiemannSum
    apply Finset.measurable_sum
    intro i hi
    let τ := phaseEulerUniformGrid a b n
    have hτ : Monotone τ := monotone_phaseEulerUniformGrid hab n
    have hτ0 : τ 0 = a := phaseEulerUniformGrid_zero a b n
    have hτn : τ n = b := phaseEulerUniformGrid_last a b
      (Nat.zero_lt_of_lt (Finset.mem_range.mp hi))
    have hM : τ i ∈ Icc a b :=
      ⟨hτ0.ge.trans (hτ (Nat.zero_le _)), (hτ (Finset.mem_range.mp hi).le).trans hτn.le⟩
    have hXm : Measurable (X (τ i)) := (hX.1 _ hM).mono (noisePast_le_space hNoise _) le_rfl
    exact (Real.continuous_sin.measurable.comp hXm).const_mul (τ (i+1)-τ i)
  have hI : AEMeasurable I P.law := by
    obtain ⟨Y,hY,hEq⟩ := exists_localPhase_jointVersion hNoise hab hX
    have hMeas : Measurable (fun p : P.Sample × ℝ => Real.sin (Y p.2 p.1)) :=
      Real.continuous_sin.measurable.comp (hY.comp measurable_swap)
    have hInt : Measurable (fun ω => ∫ t in Icc a b, Real.sin (Y t ω)) :=
      hMeas.stronglyMeasurable.integral_prod_right'.measurable
    refine hInt.aemeasurable.congr ?_
    filter_upwards [hEq] with ω hω
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
    rw [hω t ht]
  have hIR (n : ℕ) (ω : P.Sample) : |I ω - R n ω| ≤ 2*L := by
    have hRb : |R n ω| ≤ L := by
      simpa only [one_mul] using abs_phaseEulerRiemannSum_le hab (by norm_num : 0 ≤ (1 : ℝ))
        n (fun _ _ => Real.abs_sin_le_one _)
    have hIb : |I ω| ≤ L := by
      change ‖∫ t in Icc a b, Real.sin (X t ω)‖ ≤ _
      refine (norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top
        (fun t _ => Real.abs_sin_le_one (X t ω))).trans_eq ?_
      rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab), one_mul]
    exact (abs_sub _ _).trans (by linarith)
  have hLp (n : ℕ) : MemLp (fun ω => I ω - R n ω) 2 P.law :=
    MemLp.of_bound (hI.sub (hR n).aemeasurable).aestronglyMeasurable (2*L)
      (Eventually.of_forall (hIR n))
  refine ⟨hLp, ?_⟩
  have hAE : ∀ᵐ ω ∂P.law, Tendsto (fun n => (I ω - R n ω)^2) atTop (𝓝 0) := by
    filter_upwards [hX.2.1] with ω hω
    have h := tendsto_phaseEulerRiemannSum hab (Real.continuous_sin.comp_continuousOn hω)
    change Tendsto (fun n => R n ω) atTop (𝓝 (I ω)) at h
    simpa only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      ((tendsto_const_nhds (x := I ω)).sub h).pow 2
  have hResult := tendsto_integral_of_dominated_convergence (fun _ : P.Sample => (2*L)^2)
    (fun n => (hLp n).integrable_sq.aestronglyMeasurable) (integrable_const _) ?_ hAE
  · simpa only [integral_zero] using hResult
  · intro n
    exact Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact sq_le_sq.mpr ((hIR n ω).trans (le_abs_self _))

theorem localPhase_frozenStepSum_memLp {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {β δ spectral a b : ℝ} (hab : a ≤ b)
    {X : ℝ → P.Sample → ℝ} (hX : SolvesLocalPhaseSDE P β δ spectral X a b) (n : ℕ) :
    let τ := phaseEulerUniformGrid a b n
    MemLp (fun ω => ∑ i ∈ Finset.range n,
      phaseEulerStep P β δ spectral (τ i) (τ (i+1)) (X (τ i) ω) ω) 2 P.law := by
  let τ := phaseEulerUniformGrid a b n
  have hτ : Monotone τ := monotone_phaseEulerUniformGrid hab n
  apply memLp_finsetSum
  intro i hi
  have hn := Nat.zero_lt_of_lt (Finset.mem_range.mp hi)
  have hi : τ i ∈ Icc a b :=
    ⟨(phaseEulerUniformGrid_zero a b n).ge.trans (hτ (Nat.zero_le _)),
      (hτ (Finset.mem_range.mp hi).le).trans (phaseEulerUniformGrid_last a b hn).le⟩
  exact phaseEulerStep_memLp hNoise (hτ (Nat.le_succ i)) (hX.1 _ hi)

/-- A local solution is approximated in L² by the frozen step sum
sampled along its own path. -/
theorem localPhase_frozenResidual_vanishes {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {β δ spectral a b : ℝ} (hab : a ≤ b)
    {X : ℝ → P.Sample → ℝ} (hX : SolvesLocalPhaseSDE P β δ spectral X a b) :
    let τ (n : ℕ) := phaseEulerUniformGrid a b n
    let E (n : ℕ) (ω : P.Sample) := X b ω - X a ω -
      ∑ i ∈ Finset.range n, phaseEulerStep P β δ spectral (τ n i) (τ n (i+1)) (X (τ n i) ω) ω
    (∀ᶠ n in atTop, MemLp (E n) 2 P.law) ∧ Tendsto (fun n => ∫ ω, E n ω^2 ∂P.law) atTop (𝓝 0) := by
  let τ (n : ℕ) := phaseEulerUniformGrid a b n
  let Q := phaseWithSameNoise P (fun _ t => X t)
  let R (n : ℕ) (ω : P.Sample) := phaseEulerRiemannSum a b n (fun t => Real.sin (X t ω))
  let I (ω : P.Sample) := ∫ t in Icc a b, Real.sin (X t ω)
  let E (n : ℕ) (ω : P.Sample) := X b ω - X a ω -
    ∑ i ∈ Finset.range n, phaseEulerStep P β δ spectral (τ n i) (τ n (i+1)) (X (τ n i) ω) ω
  let F (n : ℕ) (ω : P.Sample) := X b ω - X a ω -
    (∫ t in Icc a b, phaseDrift β δ spectral t (X t ω)) - phaseNoiseSum Q spectral a b n ω
  let D (n : ℕ) (ω : P.Sample) := δ * (I ω - R n ω)
  obtain ⟨hR,mR⟩ := localPhase_riemann_L2 hNoise hab hX
  have hD (n : ℕ) : MemLp (D n) 2 P.law := (hR n).const_mul δ
  have hDT : Tendsto (fun n => ∫ ω, D n ω^2 ∂P.law) atTop (𝓝 0) := by
    have he (n : ℕ) : (∫ ω, D n ω^2 ∂P.law) = δ^2 * ∫ ω, (I ω - R n ω)^2 ∂P.law := by
      simp only [D, mul_pow, integral_const_mul]
    simp_rw [he]
    simpa only [mul_zero] using mR.const_mul (δ^2)
  have hRep (n : ℕ) (hn : 0 < n) : E n =ᵐ[P.law] F n - D n := by
    filter_upwards [hX.2.1] with ω hω
    have hSpec : Continuous (fun t : ℝ => spectral * (β / 4) * Real.exp (β*t/4)) := by fun_prop
    have hIntSpec := hSpec.continuousOn.integrableOn_compact (μ := volume) (K := Icc a b) isCompact_Icc
    have hIntSin : IntegrableOn (fun t => Real.sin (X t ω)) (Icc a b) volume :=
      (Real.continuous_sin.comp_continuousOn hω).integrableOn_compact isCompact_Icc
    have hI : (∫ t in Icc a b, phaseDrift β δ spectral t (X t ω)) =
        phaseEulerSpectral β spectral b - phaseEulerSpectral β spectral a - δ * I ω := by
      unfold phaseDrift I
      rw [integral_sub hIntSpec (hIntSin.const_mul δ),
        show (∫ t in Icc a b, δ * Real.sin (X t ω)) = δ * ∫ t in Icc a b, Real.sin (X t ω)
          from integral_const_mul _ _,
        integral_phaseEulerSpectral_drift β spectral a b hab]
    change E n ω = F n ω - D n ω
    have he := sum_phaseEulerStep_for_uniform_path hn X ω (β := β) (δ := δ) (spectral := spectral)
      (a := a) (b := b)
    unfold E F D
    rw [hI, show (∑ i ∈ Finset.range n,
      phaseEulerStep P β δ spectral (τ n i) (τ n (i+1)) (X (τ n i) ω) ω) = _ from he]
    dsimp only [R, Q]
    ring
  have hFa (n : ℕ) (hn : 0 < n) : AEMeasurable (F n) P.law := by
    have hMeas (t : ℝ) (ht : t ∈ Icc a b) : Measurable (X t) :=
      (hX.1 t ht).mono (noisePast_le_space hNoise _) le_rfl
    have hE : AEMeasurable (E n) P.law :=
      ((hMeas b ⟨hab,le_rfl⟩).sub (hMeas a ⟨le_rfl,hab⟩)).aemeasurable.sub
        (localPhase_frozenStepSum_memLp hNoise hab hX n).aemeasurable
    refine (hE.add (hD n).aemeasurable).congr ?_
    filter_upwards [hRep n hn] with ω hω
    change E n ω + D n ω = F n ω
    rw [hω]
    exact sub_add_cancel _ _
  have hLin : Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (F n ω^2) ∂P.law) atTop (𝓝 0) :=
    hX.2.2 a b le_rfl le_rfl hab
  have hFLp : ∀ᶠ n in atTop, MemLp (F n) 2 P.law := by
    filter_upwards [eventually_gt_atTop (0 : ℕ), hLin.eventually_lt_const ENNReal.zero_lt_top]
      with n hn hh
    apply (memLp_two_iff_integrable_sq (hFa n hn).aestronglyMeasurable).mpr
    refine ⟨((hFa n hn).pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω => sq_nonneg (F n ω))]
    exact hh
  have hFT : Tendsto (fun n => ∫ ω, F n ω^2 ∂P.law) atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hLin
    change Tendsto (fun n => (∫⁻ ω, ENNReal.ofReal (F n ω^2) ∂P.law).toReal) atTop
      (𝓝 (0 : ℝ≥0∞).toReal) at h
    rw [ENNReal.toReal_zero] at h
    refine h.congr' ?_
    filter_upwards [hFLp] with n hn
    rw [← ofReal_integral_eq_lintegral_ofReal hn.integrable_sq
      (Eventually.of_forall fun ω => sq_nonneg (F n ω)),
      ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
  have hE : ∀ᶠ n in atTop, MemLp (E n) 2 P.law := by
    filter_upwards [hFLp, eventually_gt_atTop (0 : ℕ)] with n hf hn
    exact MemLp.ae_eq (hRep n hn).symm (hf.sub (hD n))
  refine ⟨hE, ?_⟩
  have hB : ∀ᶠ n in atTop, (∫ ω, E n ω^2 ∂P.law) ≤
      2 * ((∫ ω, F n ω^2 ∂P.law) + (∫ ω, D n ω^2 ∂P.law)) := by
    filter_upwards [hFLp, eventually_gt_atTop (0 : ℕ)] with n hf hn
    have heq : (∫ ω, E n ω^2 ∂P.law) = ∫ ω, (F n ω + -D n ω)^2 ∂P.law := by
      apply integral_congr_ae
      filter_upwards [hRep n hn] with ω hω
      rw [hω]
      rfl
    rw [heq]
    have hs := integral_sq_add_le_of_memLp hf (hD n).neg
    simpa only [Pi.neg_apply, neg_sq] using hs
  have hT := ((hFT.add hDT).const_mul 2)
  simp only [add_zero, mul_zero] at hT
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT
    (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) hB

end SineBetaMom

end
