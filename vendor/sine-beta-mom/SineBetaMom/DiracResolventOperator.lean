module

public import SineBetaMom.DiracKernelL2

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Matrix.Norms.Frobenius Topology

namespace SineBetaMom

theorem measurable_diracMatrixKernel_sub {K L : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hK : Measurable K) (hL : Measurable L) : Measurable (fun p => K p - L p) := by
  apply Measurable.of_eval_matrix
  intro i j
  exact (hK.eval_matrix (i := i) (j := j)).sub (hL.eval_matrix (i := i) (j := j))

theorem norm_diracKernelAsL2_sub_sq
    {K L : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ} (hK : Measurable K) (hL : Measurable L)
    (hKI : Integrable (fun p => ‖K p‖^2) (diracTimeVolume.prod diracTimeVolume))
    (hLI : Integrable (fun p => ‖L p‖^2) (diracTimeVolume.prod diracTimeVolume)) :
    ‖diracKernelAsL2 K hK hKI - diracKernelAsL2 L hL hLI‖^2 =
      ∫ p, ‖K p - L p‖^2 ∂diracTimeVolume.prod diracTimeVolume := by
  rw [realL2_norm_sq, ← integral_diracFlattenKernel_sq_eq (measurable_diracMatrixKernel_sub hK hL)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (diracKernelAsL2 K hK hKI) (diracKernelAsL2 L hL hLI),
    diracKernelAsL2_ae_eq hK hKI, diracKernelAsL2_ae_eq hL hLI] with p hS hKP hLP
  rw [hS, Pi.sub_apply, hKP, hLP]
  rfl

theorem integrable_diracResolventKernel_sq {P : DiracPath} {N : ℕ} {c₁ c₂ c₃ κ : ℝ}
    (hκ : 0 < κ) (hc₁ : -1 < c₁) (hc₃ : 0 < c₃)
    (h13 : c₁ > c₂ - 2) (h23 : c₃ > c₂ - 1) (hP : DiracPathBounds P N c₁ c₂ c₃ κ)
    (hx : Measurable P.x) (hy : Measurable P.y) :
    Integrable (fun p => ‖diracResolventKernel P p‖^2) (diracTimeVolume.prod diracTimeVolume) := by
  have hK := measurable_diracResolventKernel P hx hy
  have hM : Measurable (fun p => ‖diracResolventKernel P p‖^2) := by
    simp_rw [diracMatrix_frobenius_norm_sq]
    exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      (hK.eval_matrix (i := i) (j := j)).pow_const (2 : ℕ)
  refine (integrable_diracResolventKernelSquareBound (κ := κ) hc₁ hc₃ h13 h23).mono'
    hM.aestronglyMeasurable (ae_diracTimeSquare_mem.mono fun p hp => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact norm_diracResolventKernel_sq_le hP hκ hp.1 hp.2

/-- The inverse-kernel operator acts on the unweighted two-coordinate real L² space. -/
noncomputable def diracResolventOperator (P : DiracPath) (hx : Measurable P.x) (hy : Measurable P.y)
    (hI : Integrable (fun p => ‖diracResolventKernel P p‖^2) (diracTimeVolume.prod diracTimeVolume)) :
    DiracHilbertSpace →L[ℝ] DiracHilbertSpace :=
  realL2KernelOperator (diracKernelAsL2 (diracResolventKernel P) (measurable_diracResolventKernel P hx hy) hI)

theorem isCompactOperator_diracResolventOperator (P : DiracPath) (hx : Measurable P.x) (hy : Measurable P.y)
    (hI : Integrable (fun p => ‖diracResolventKernel P p‖^2) (diracTimeVolume.prod diracTimeVolume)) :
    IsCompactOperator (diracResolventOperator P hx hy hI) := by
  let : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  let : SecondCountableTopology DiracHilbertSpace := MeasureTheory.Lp.SecondCountableTopology
  exact isCompactOperator_realL2KernelOperator _

private theorem ae_diracHilbertTime_ne (s : ℝ) :
    ∀ᵐ p ∂diracHilbertVolume, p.1 ≠ s := by
  have hQ : QuasiMeasurePreserving (Prod.fst : ℝ × Fin 2 → ℝ) diracHilbertVolume diracTimeVolume :=
    Measure.quasiMeasurePreserving_fst
  have hA : ∀ᵐ t ∂diracTimeVolume, t ≠ s := by
    rw [ae_iff]
    simp [diracTimeVolume]
  exact hQ.ae hA

theorem diracResolventOperator_isSymmetric (P : DiracPath) (hx : Measurable P.x) (hy : Measurable P.y)
    (hI : Integrable (fun p => ‖diracResolventKernel P p‖^2) (diracTimeVolume.prod diracTimeVolume)) :
    (diracResolventOperator P hx hy hI).IsSymmetric := by
  let K := diracResolventKernel P
  have hK := measurable_diracResolventKernel P hx hy
  apply realL2KernelOperator_isSymmetric
  have hD : ∀ᵐ p ∂diracHilbertVolume.prod diracHilbertVolume, p.1.1 ≠ p.2.1 := by
    have hM : MeasurableSet {p : (ℝ × Fin 2) × (ℝ × Fin 2) | p.1.1 ≠ p.2.1} :=
      (measurableSet_eq_fun measurable_fst.fst measurable_snd.fst).compl
    apply (Measure.ae_prod_iff_ae_ae hM).mpr
    exact Filter.Eventually.of_forall fun p => (ae_diracHilbertTime_ne p.1).mono fun _ h => h.symm
  have hSwap := (Measure.measurePreserving_swap
    (μ := diracHilbertVolume) (ν := diracHilbertVolume)).quasiMeasurePreserving
  filter_upwards [diracKernelAsL2_ae_eq hK hI, hSwap.ae (diracKernelAsL2_ae_eq hK hI), hD]
    with p hp hs hneq
  rw [hp, hs]
  rcases lt_or_gt_of_ne hneq with h | h
  · simp [diracFlattenKernel, diracResolventKernel, h, h.not_gt]
  · simp [diracFlattenKernel, diracResolventKernel, h, h.not_gt]

theorem norm_diracResolventOperator_sub_sq_le
    {P Q : DiracPath} (hPX : Measurable P.x) (hPY : Measurable P.y)
    (hQX : Measurable Q.x) (hQY : Measurable Q.y)
    (hPI : Integrable (fun p => ‖diracResolventKernel P p‖^2) (diracTimeVolume.prod diracTimeVolume))
    (hQI : Integrable (fun p => ‖diracResolventKernel Q p‖^2) (diracTimeVolume.prod diracTimeVolume)) :
    ‖diracResolventOperator P hPX hPY hPI - diracResolventOperator Q hQX hQY hQI‖^2 ≤
      ∫ p, ‖diracResolventKernel P p - diracResolventKernel Q p‖^2 ∂diracTimeVolume.prod diracTimeVolume := by
  unfold diracResolventOperator
  rw [← norm_diracKernelAsL2_sub_sq (measurable_diracResolventKernel P hPX hPY)
    (measurable_diracResolventKernel Q hQX hQY) hPI hQI]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_realL2KernelOperator_sub_le _ _) _

/-- Kernel convergence implies convergence of the compact resolvent operators
in operator norm on the single unweighted Hilbert space. -/
theorem tendsto_diracResolventOperator_of_kernel_sq
    {P : ℕ → DiracPath} {Q : DiracPath}
    (hPX : ∀ N, Measurable (P N).x) (hPY : ∀ N, Measurable (P N).y)
    (hQX : Measurable Q.x) (hQY : Measurable Q.y)
    (hPI : ∀ N, Integrable (fun p => ‖diracResolventKernel (P N) p‖^2)
      (diracTimeVolume.prod diracTimeVolume))
    (hQI : Integrable (fun p => ‖diracResolventKernel Q p‖^2) (diracTimeVolume.prod diracTimeVolume))
    (h : Tendsto (fun N => ∫ p, ‖diracResolventKernel (P N) p - diracResolventKernel Q p‖^2
      ∂diracTimeVolume.prod diracTimeVolume) atTop (𝓝 0)) :
    Tendsto (fun N => diracResolventOperator (P N) (hPX N) (hPY N) (hPI N)) atTop
      (𝓝 (diracResolventOperator Q hQX hQY hQI)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h (gt_mem_nhds (show (0 : ℝ) < ε^2 by positivity))] with N hN
  change (∫ p, ‖diracResolventKernel (P N) p - diracResolventKernel Q p‖^2
    ∂diracTimeVolume.prod diracTimeVolume) < ε^2 at hN
  have hSq := norm_diracResolventOperator_sub_sq_le (hPX N) (hPY N) hQX hQY (hPI N) hQI
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (diracResolventOperator (P N) (hPX N) (hPY N) (hPI N) -
    diracResolventOperator Q hQX hQY hQI)]

end SineBetaMom

end
