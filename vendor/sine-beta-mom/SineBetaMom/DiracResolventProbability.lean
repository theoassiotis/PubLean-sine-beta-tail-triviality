module

public import SineBetaMom.DiracResolventProbabilityDeterministic
public import SineBetaMom.DiracResolventProbabilityTight
import SineBetaMom.DiracSpectralMeasurable
import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Matrix Matrix.Norms.Frobenius Topology

namespace SineBetaMom

private theorem measurable_diracResolventKernel_joint
    {Ω : Type*} [MeasurableSpace Ω] {P : Ω → DiracPath}
    (hX : Measurable (fun w : Ω × ℝ => (P w.1).x w.2))
    (hY : Measurable (fun w : Ω × ℝ => (P w.1).y w.2))
    (hE : Measurable (fun ω => (P ω).endpoint)) :
    Measurable (fun w : Ω × (ℝ × ℝ) => diracResolventKernel (P w.1) w.2) := by
  let branch (w : Ω × (ℝ × ℝ)) := diracKernelBefore (P w.1) w.2.1 w.2.2
  have hs : Measurable (fun w : Ω × (ℝ × ℝ) => (w.1, w.2.1)) :=
    measurable_fst.prodMk measurable_snd.fst
  have ht : Measurable (fun w : Ω × (ℝ × ℝ) => (w.1, w.2.2)) :=
    measurable_fst.prodMk measurable_snd.snd
  have hd : Measurable (fun w : Ω × (ℝ × ℝ) =>
      2 * √((P w.1).y w.2.1 * (P w.1).y w.2.2)) :=
    (Real.continuous_sqrt.measurable.comp ((hY.comp hs).mul (hY.comp ht))).const_mul 2
  have hBranch : Measurable branch := by
    apply Measurable.of_eval_matrix
    intro i j
    fin_cases i <;> fin_cases j
    · exact ((hX.comp ht).sub (hE.comp measurable_fst)).div hd
    · exact (hY.comp ht).neg.div hd
    · exact measurable_const
    · exact measurable_const
  unfold diracResolventKernel
  apply Measurable.ite (measurableSet_lt measurable_snd.fst measurable_snd.snd) hBranch
  apply Measurable.of_eval_matrix
  intro i j
  exact (hBranch.eval_matrix (i := j) (j := i)).comp
    (measurable_fst.prodMk (measurable_swap.comp measurable_snd))

/-- The squared distance of jointly measurable Dirac kernels is measurable. -/
theorem measurable_diracResolventSquaredDistance
    {Ω : Type*} [MeasurableSpace Ω] {P Q : Ω → DiracPath}
    (hXP : Measurable (fun w : Ω × ℝ => (P w.1).x w.2))
    (hYP : Measurable (fun w : Ω × ℝ => (P w.1).y w.2))
    (hEP : Measurable (fun ω => (P ω).endpoint))
    (hXQ : Measurable (fun w : Ω × ℝ => (Q w.1).x w.2))
    (hYQ : Measurable (fun w : Ω × ℝ => (Q w.1).y w.2))
    (hEQ : Measurable (fun ω => (Q ω).endpoint)) :
    Measurable (fun ω => ∫ p, ‖diracResolventKernel (P ω) p -
      diracResolventKernel (Q ω) p‖^2 ∂diracTimeVolume.prod diracTimeVolume) := by
  have hP := measurable_diracResolventKernel_joint hXP hYP hEP
  have hQ := measurable_diracResolventKernel_joint hXQ hYQ hEQ
  have h : Measurable (fun w : Ω × (ℝ × ℝ) =>
      ‖diracResolventKernel (P w.1) w.2 - diracResolventKernel (Q w.1) w.2‖^2) := by
    simp_rw [diracMatrix_frobenius_norm_sq, Matrix.sub_apply]
    exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      (hP.eval_matrix.sub hQ.eval_matrix).pow_const (2 : ℕ)
  exact (h.stronglyMeasurable.integral_prod_right'
    (ν := diracTimeVolume.prod diracTimeVolume)).measurable

private theorem dirac_initial_intervals_cover {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    ∃ j : ℕ, t ∈ Icc (0 : ℝ) (1 - 1/(j + 1 : ℝ)) := by
  have hPos : 0 < 1-t := sub_pos.mpr ht.2
  obtain ⟨j, hj⟩ := exists_nat_ge (1/(1-t))
  refine ⟨j, ht.1, ?_⟩
  rw [le_sub_comm]
  have hJ : (0 : ℝ) < j + 1 := by positivity
  have hProd := (div_le_iff₀ hPos).mp hj
  exact (div_le_iff₀ hJ).mpr (by nlinarith)

/-- Local uniform convergence in measure and tight path-envelope marks give
convergence in measure of the squared Hilbert–Schmidt difference and the
integral trace. The local control is indexed by initial intervals increasing
to `[0,1)`. The path bounds have the exponents of Li–Valkó Proposition 25. -/
theorem diracResolventKernel_integralTrace_tendstoInMeasure
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {P : ℕ → Ω → DiracPath} {Q : Ω → DiracPath}
    {rank : ℕ → ℕ} (hRank : Tendsto rank atTop atTop)
    {c₁ c₂ c₃ : ℝ} (hc₁ : -1 < c₁) (hc₃ : 0 < c₃)
    (h13 : c₁ > c₂ - 2) (h23 : c₃ > c₂ - 1)
    {mark : ℕ → Ω → ℝ} {limitMark : Ω → ℝ}
    (hMark : ∀ n, AEMeasurable (mark n) μ) (hLimitMark : AEMeasurable limitMark μ)
    (hBounds : ∀ᵐ ω ∂μ,
      (∀ n, 0 < mark n ω ∧ DiracPathBounds (P n ω) (rank n) c₁ c₂ c₃ (mark n ω)) ∧
        0 < limitMark ω ∧ DiracPathBounds (Q ω) 0 c₁ c₂ c₃ (limitMark ω))
    (hTight : ∀ η : ℝ≥0∞, 0 < η → ∃ R : ℝ, 0 < R ∧
      ∀ n, μ {ω | R < mark n ω} ≤ η)
    (hXP : ∀ n, Measurable (fun w : Ω × ℝ => (P n w.1).x w.2))
    (hYP : ∀ n, Measurable (fun w : Ω × ℝ => (P n w.1).y w.2))
    (hEP : ∀ n, Measurable (fun ω => (P n ω).endpoint))
    (hXQ : Measurable (fun w : Ω × ℝ => (Q w.1).x w.2))
    (hYQ : Measurable (fun w : Ω × ℝ => (Q w.1).y w.2))
    (hEQ : Measurable (fun ω => (Q ω).endpoint))
    {error : ℕ → ℕ → Ω → ℝ}
    (hError : ∀ j, TendstoInMeasure μ (error j) atTop (fun _ => 0))
    (hControl : ∀ᵐ ω ∂μ, ∀ (j n : ℕ) (t : ℝ), t ∈ Icc (0 : ℝ) (1 - 1/(j + 1 : ℝ)) →
      |(P n ω).x t - (Q ω).x t| ≤ |error j n ω| ∧
      |(P n ω).y t - (Q ω).y t| ≤ |error j n ω|) :
    TendstoInMeasure μ (fun n ω => ∫ p, ‖diracResolventKernel (P n ω) p -
      diracResolventKernel (Q ω) p‖^2 ∂diracTimeVolume.prod diracTimeVolume) atTop (fun _ => 0) ∧
    TendstoInMeasure μ (fun n ω => ∫ t, diracTraceIntegrand (P n ω) t ∂diracTimeVolume) atTop
      (fun ω => ∫ t, diracTraceIntegrand (Q ω) t ∂diracTimeVolume) := by
  have hLocal (r : ℕ → ℕ) (hr : Tendsto r atTop atTop)
      (hErrors : ∀ᵐ ω ∂μ, ∀ j, Tendsto (fun n => error j (r n) ω) atTop (𝓝 0))
      (R : ℝ) (hR : 0 < R) :
      ∀ᵐ ω ∂μ, limitMark ω ≤ R →
        Tendsto (fun n => ∫ p, ‖diracResolventKernel (P (r n) ω) p -
          diracResolventKernel (Q ω) p‖^2 ∂diracTimeVolume.prod diracTimeVolume)
          (atTop ⊓ 𝓟 {n | mark (r n) ω ≤ R}) (𝓝 0) ∧
        Tendsto (fun n => ∫ t, diracTraceIntegrand (P (r n) ω) t ∂diracTimeVolume)
          (atTop ⊓ 𝓟 {n | mark (r n) ω ≤ R})
          (𝓝 (∫ t, diracTraceIntegrand (Q ω) t ∂diracTimeVolume)) := by
    filter_upwards [hBounds, hControl, hErrors] with ω hB hC hE
    intro hLim
    let f : Filter ℕ := atTop ⊓ 𝓟 {n | mark (r n) ω ≤ R}
    have hB₁ : ∀ᶠ n in f, DiracPathBounds (P (r n) ω) (rank (r n)) c₁ c₂ c₃ R :=
      eventually_inf_principal.mpr (Eventually.of_forall fun n hn =>
        (hB.1 (r n)).2.mono_mark (hB.1 (r n)).1 hn)
    have hB₂ : DiracPathBounds (Q ω) 0 c₁ c₂ c₃ R := hB.2.2.mono_mark hB.2.1 hLim
    have hPoint (coord : DiracPath → ℝ → ℝ) (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1)
        (hCoord : ∀ (j n : ℕ), t ∈ Icc (0 : ℝ) (1 - 1/(j+1 : ℝ)) →
          |coord (P n ω) t - coord (Q ω) t| ≤ |error j n ω|) :
        Tendsto (fun n => coord (P (r n) ω) t) f (𝓝 (coord (Q ω) t)) := by
      obtain ⟨j, hj⟩ := dirac_initial_intervals_cover ht
      apply Tendsto.mono_left _ inf_le_left
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [Metric.tendsto_nhds.mp (hE j) ε hε] with n hn
      simpa only [Real.dist_eq, sub_zero] using
        (hCoord j (r n) hj).trans_lt (by simpa only [Real.dist_eq, sub_zero] using hn)
    have hTime : Measurable (fun t : ℝ => (ω, t)) := measurable_const.prodMk measurable_id
    exact diracResolventKernel_integralTrace_convergence_filter
      ((hRank.comp hr).mono_left inf_le_left) hR hc₁ hc₃ h13 h23 hB₁ hB₂
      (fun n => (hXP (r n)).comp hTime) (fun n => (hYP (r n)).comp hTime)
      (hXQ.comp hTime) (hYQ.comp hTime)
      (fun t ht => hPoint DiracPath.x t ht fun j n hj => (hC j n t hj).1)
      (fun t ht => hPoint DiracPath.y t ht fun j n hj => (hC j n t hj).2)
  constructor
  · exact tendstoInMeasure_of_countable_controls_tight_envelope hError hMark hLimitMark
      (fun n => (measurable_diracResolventSquaredDistance (hXP n) (hYP n) (hEP n)
        hXQ hYQ hEQ).aestronglyMeasurable) aestronglyMeasurable_const hTight
      (fun r hr he R hR => (hLocal r hr he R hR).mono fun _ h hle => (h hle).1)
  · exact tendstoInMeasure_of_countable_controls_tight_envelope hError hMark hLimitMark
      (fun n => (measurable_diracIntegralTrace (hXP n) (hYP n) (hEP n)).aestronglyMeasurable)
      (measurable_diracIntegralTrace hXQ hYQ hEQ).aestronglyMeasurable hTight
      (fun r hr he R hR => (hLocal r hr he R hR).mono fun _ h hle => (h hle).2)

end SineBetaMom

end
