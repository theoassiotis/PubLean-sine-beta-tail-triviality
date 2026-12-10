module

public import SineBetaMom.ReversedCanonicalLogFrameDataCore
public import SineBetaMom.ReversedCanonicalStochasticFiniteVariation
import SineBetaMom.PhaseEulerRiemann
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter MeasureTheory Set
open scoped Interval Matrix Topology

namespace SineBetaMom

/-- The finite-variation contribution with the moving frame frozen at the
right endpoint, in the exact decomposition of a canonical step. -/
noncomputable def reversedCanonicalLogFrameRightIncrement (x y : ℝ → ℝ)
    (H : ℝ → Fin 2 → ℝ) (s t : ℝ) : ℝ × ℝ :=
  (H t 0 - H s 0 - x t*(H t 1-H s 1), y t*(H t 1-H s 1))

theorem reversedCanonicalLogFrameRightIncrement_eq_integral
    {s t : ℝ} {x y : ℝ → ℝ} {H : ℝ → Fin 2 → ℝ} {g : ℝ → ℝ × ℝ}
    (hg : ContinuousOn g (uIcc s t))
    (h₀ : H t 0 - H s 0 = ∫ u in s..t, (g u).1)
    (h₁ : H t 1 - H s 1 = ∫ u in s..t, (g u).2) :
    reversedCanonicalLogFrameRightIncrement x y H s t =
      ∫ u in s..t, ((g u).1-x t*(g u).2, y t*(g u).2) := by
  have hF : IntervalIntegrable (fun u => ((g u).1-x t*(g u).2, y t*(g u).2)) volume s t :=
    ((hg.fst.sub (hg.snd.const_mul (x t))).prodMk (hg.snd.const_mul (y t))).intervalIntegrable
  have hf := (ContinuousLinearMap.fst ℝ ℝ ℝ).intervalIntegral_comp_comm hF
  have hs := (ContinuousLinearMap.snd ℝ ℝ ℝ).intervalIntegral_comp_comm hF
  apply Prod.ext
  · rw [← show (∫ u in s..t, (g u).1-x t*(g u).2) =
          (∫ u in s..t, ((g u).1-x t*(g u).2, y t*(g u).2)).1 from hf,
      intervalIntegral.integral_sub hg.fst.intervalIntegrable (hg.snd.intervalIntegrable.const_mul _),
      intervalIntegral.integral_const_mul]
    exact congrArg₂ (fun v w => v-x t*w) h₀ h₁
  · rw [← show (∫ u in s..t, y t*(g u).2) =
          (∫ u in s..t, ((g u).1-x t*(g u).2, y t*(g u).2)).2 from hs,
      intervalIntegral.integral_const_mul]
    exact congrArg (fun w => y t*w) h₁

/-- A compact bound on the actual frozen-right increment divided by the
cell length. The constant may depend on the continuous input paths. -/
theorem exists_reversedCanonicalLogFrameRightIncrement_bound
    {a b : ℝ} {x y : ℝ → ℝ} {H : ℝ → Fin 2 → ℝ} {g : ℝ → ℝ × ℝ}
    (hg : ContinuousOn g (Icc a b)) (hx : ContinuousOn x (Icc a b)) (hy : ContinuousOn y (Icc a b))
    (hInc : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      H t 0-H s 0 = (∫ u in s..t, (g u).1) ∧ H t 1-H s 1 = (∫ u in s..t, (g u).2)) :
    ∃ C ≥ (0 : ℝ), ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      ‖reversedCanonicalLogFrameRightIncrement x y H s t‖ ≤ C*(t-s) := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg.prodMk (hx.prodMk hy))
  let M := max 0 M₀
  have hM : 0 ≤ M := le_max_left _ _
  have hBounds (u : ℝ) (hu : u ∈ Icc a b) : ‖g u‖ ≤ M ∧ ‖x u‖ ≤ M ∧ ‖y u‖ ≤ M := by
    have h : ‖(g u, (x u, y u))‖ ≤ M := (hM₀ u hu).trans (le_max_right _ _)
    exact ⟨(norm_prod_le_iff.mp h).1, norm_prod_le_iff.mp (norm_prod_le_iff.mp h).2⟩
  refine ⟨M+M*M, add_nonneg hM (mul_nonneg hM hM), ?_⟩
  intro s hs t ht hst
  have hSub : uIcc s t ⊆ Icc a b := by
    rw [uIcc_of_le hst]
    exact Icc_subset_Icc hs.1 ht.2
  rw [reversedCanonicalLogFrameRightIncrement_eq_integral (hg.mono hSub)
    (hInc s hs t ht hst).1 (hInc s hs t ht hst).2]
  rw [← abs_of_nonneg (sub_nonneg.mpr hst)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro u hu
  have hG := (hBounds u (hSub (uIoc_subset_uIcc hu))).1
  have hG0 : ‖(g u).1‖ ≤ M := (norm_fst_le _).trans hG
  have hG1 : ‖(g u).2‖ ≤ M := (norm_snd_le _).trans hG
  have hXt := (hBounds t ht).2.1
  have hYt := (hBounds t ht).2.2
  apply norm_prod_le_iff.mpr
  constructor
  · refine (norm_sub_le _ _).trans (add_le_add hG0 ?_)
    rw [norm_mul]
    exact mul_le_mul hXt hG1 (norm_nonneg _) hM
  · rw [norm_mul]
    exact (mul_le_mul hYt hG1 (norm_nonneg _) hM).trans (le_add_of_nonneg_left hM)

/-- Applying the left phase differential to the frozen-right exact
canonical increment and subtracting the left spectral drift has zero
total residual in the fine-mesh limit. -/
theorem tendsto_reversedCanonicalLogFrameRightIncrement_residual
    {a b : ℝ} (hab : a ≤ b) {p g : ℝ → ℝ × ℝ} {x y : ℝ → ℝ} {H : ℝ → Fin 2 → ℝ}
    (hp : ContinuousOn p (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hx : ContinuousOn x (Icc a b)) (hy : ContinuousOn y (Icc a b))
    (hne : ∀ t ∈ Icc a b, p t ≠ 0)
    (hInc : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      H t 0-H s 0 = (∫ u in s..t, (g u).1) ∧ H t 1-H s 1 = (∫ u in s..t, (g u).2))
    (β z : ℝ)
    (hFrame : ∀ t ∈ Icc a b, ((g t).1-x t*(g t).2, y t*(g t).2) =
      canonicalPhaseReversedDrift β 0 z t (p t)) :
    let τ := phaseEulerUniformGrid a b
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n,
      canonicalPhaseAngleDifferential (p (τ n j))
        (reversedCanonicalLogFrameRightIncrement x y H (τ n j) (τ n (j+1)) -
          (τ n (j+1)-τ n j) • canonicalPhaseReversedDrift β 0 z (τ n j) (p (τ n j))))
      atTop (𝓝 0) := by
  intro τ
  let gFrame (t : ℝ) := ((g t).1-x t*(g t).2, y t*(g t).2)
  let D (t : ℝ) := canonicalPhaseAngleDifferential (p t)
    (canonicalPhaseReversedDrift β 0 z t (p t))
  have hDrift : ContinuousOn D (Icc a b) :=
    (continuousOn_reversedCanonicalStochastic_differential hp
      ((hg.fst.sub (hx.mul hg.snd)).prodMk (hy.mul hg.snd)) hne).congr
      (fun t ht => congrArg (canonicalPhaseAngleDifferential (p t)) (hFrame t ht).symm)
  have hL := tendsto_phaseEulerRiemannSum hab hDrift
  have hInt :
      (∫ u in Icc a b, canonicalPhaseAngleDifferential (p u) (gFrame u)) =
        ∫ u in Icc a b, D u := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro u hu
    exact congrArg (canonicalPhaseAngleDifferential (p u)) (hFrame u hu)
  have hF₀ := tendsto_reversedCanonicalStochastic_finiteVariation hab hp hg hx hy hne
  rw [show (∫ u in Icc a b,
        canonicalPhaseAngleDifferential (p u) ((g u).1-x u*(g u).2,y u*(g u).2)) =
      (∫ u in Icc a b, D u) from hInt] at hF₀
  have hF :
      Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n,
        canonicalPhaseAngleDifferential (p (τ n j))
          (reversedCanonicalLogFrameRightIncrement x y H (τ n j) (τ n (j+1))))
        atTop (𝓝 (∫ u in Icc a b, D u)) := by
    apply hF₀.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    apply Finset.sum_congr rfl
    intro j hj
    have hs : τ n j ∈ Icc a b :=
      phaseEulerUniformGrid_mem_Icc hab hn (Finset.mem_range.mp hj).le
    have ht : τ n (j+1) ∈ Icc a b :=
      phaseEulerUniformGrid_mem_Icc hab hn (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
    have hst : τ n j ≤ τ n (j+1) := monotone_phaseEulerUniformGrid hab n (Nat.le_succ _)
    have hSub : uIcc (τ n j) (τ n (j+1)) ⊆ Icc a b := by
      rw [uIcc_of_le hst]
      exact Icc_subset_Icc hs.1 ht.2
    exact congrArg (canonicalPhaseAngleDifferential (p (τ n j)))
      (reversedCanonicalLogFrameRightIncrement_eq_integral (hg.mono hSub)
        (hInc _ hs _ ht hst).1 (hInc _ hs _ ht hst).2).symm
  simpa only [map_sub, map_smul, smul_eq_mul, Finset.sum_sub_distrib, phaseEulerRiemannSum, D, τ, sub_self]
    using hF.sub hL

end SineBetaMom

end
