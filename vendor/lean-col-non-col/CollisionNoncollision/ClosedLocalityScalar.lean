module

public import CollisionNoncollision.LocalizedGradientChain
public import CollisionNoncollision.CriticalDerivativeBound

/-! Shrinking scalar functions for the zero-level-set gradient argument. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory Set Function
open scoped Classical ENNReal NNReal Topology ContDiff

noncomputable section

private def localityBump : ℝ → ℝ := spatialWindowCutoff 1 2

private theorem localityBump_smooth : ContDiff ℝ ∞ localityBump :=
  contDiff_spatialWindowCutoff _ _

private theorem localityBump_support : tsupport localityBump ⊆ Icc (-2 : ℝ) 2 := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  have hm : x ∈ window 2 := by
    by_contra hh
    exact hx (spatialWindowCutoff_zero (by norm_num : (1 : ℝ) < 2) hh)
  exact Ioo_subset_Icc_self hm

private theorem localityBump_zero_of_abs_gt {x : ℝ} (hx : 2 < |x|) :
    localityBump x = 0 ∧ deriv localityBump x = 0 := by
  have hn : x ∉ tsupport localityBump := fun h => (not_le_of_gt hx)
    (abs_le.mpr (localityBump_support h))
  exact ⟨notMem_support.mp (fun h => hn (subset_tsupport _ h)),
    notMem_support.mp (fun h => hn (support_deriv_subset h))⟩

/-- Values shrink to zero while their derivatives converge to the indicator
of the zero level. All derivatives obey one uniform finite bound. -/
theorem exists_closedLocality_scalar_sequence :
    ∃ (ψ : ℕ → ℝ → ℝ) (D : ℝ), 1 ≤ D ∧
      (∀ n, ContDiff ℝ ∞ (ψ n)) ∧ (∀ n, ψ n 0 = 0) ∧
      (∀ n x, |ψ n x| ≤ |x|) ∧ (∀ n x, |deriv (ψ n) x| ≤ D) ∧
      (∀ x, Tendsto (fun n => ψ n x) atTop (𝓝 0)) ∧
      ∀ x, Tendsto (fun n => deriv (ψ n) x) atTop (𝓝 (if x = 0 then 1 else 0)) := by
  obtain ⟨M, hM, hMb⟩ := exists_spatialWindowCutoff_deriv_bound
    (m := (1 : ℝ)) (r := 2) (by norm_num)
  let ψ (n : ℕ) (x : ℝ) := x * localityBump (((n : ℝ) + 1) * x)
  have hs (n : ℕ) : ContDiff ℝ ∞ (ψ n) :=
    contDiff_id.mul (localityBump_smooth.comp (contDiff_const.mul contDiff_id))
  have hd (n : ℕ) (x : ℝ) : deriv (ψ n) x =
      localityBump (((n : ℝ) + 1) * x) +
        (((n : ℝ) + 1) * x) * deriv localityBump (((n : ℝ) + 1) * x) := by
    have hb := (localityBump_smooth.differentiable (by simp) _).hasDerivAt.comp x
      ((hasDerivAt_id x).const_mul ((n : ℝ) + 1))
    have hh := ((hasDerivAt_id x).mul hb).deriv
    have heq : id * (localityBump ∘ fun y => ((n : ℝ) + 1) * id y) = ψ n := rfl
    rw [heq] at hh
    simp only [Function.comp_apply, id_eq, one_mul, mul_one] at hh
    rw [hh]
    ring
  have hfar {x : ℝ} (hx : x ≠ 0) :
      ∀ᶠ n : ℕ in atTop, 2 < |((n : ℝ) + 1) * x| := by
    have hxpos : 0 < |x| := abs_pos.mpr hx
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / |x|)
    apply eventually_atTop.mpr
    refine ⟨N, fun n hn => ?_⟩
    rw [abs_mul, abs_of_pos (by positivity : 0 < (n : ℝ) + 1)]
    have hN' := (div_lt_iff₀ hxpos).mp hN
    have hle : (N : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hn.trans (Nat.le_succ n)
    exact hN'.trans_le (mul_le_mul_of_nonneg_right hle hxpos.le)
  refine ⟨ψ, 1 + 2 * M, by linarith, hs, fun n => by simp [ψ], ?_, ?_, ?_, ?_⟩
  · intro n x
    dsimp only [ψ]
    rw [abs_mul]
    have hb := spatialWindowCutoff_mem_Icc 1 2 (((n : ℝ) + 1) * x)
    exact (mul_le_mul_of_nonneg_left (by simpa only [localityBump, abs_of_nonneg hb.1] using hb.2)
      (abs_nonneg x)).trans_eq (mul_one _)
  · intro n x
    rw [hd]
    let t := ((n : ℝ) + 1) * x
    by_cases ht : |t| ≤ 2
    · have hb := spatialWindowCutoff_mem_Icc 1 2 t
      have hm : |deriv localityBump t| ≤ M := hMb t
      calc
        _ ≤ |localityBump t| + |t * deriv localityBump t| := abs_add_le _ _
        _ ≤ 1 + 2 * M := add_le_add (by simpa only [localityBump, abs_of_nonneg hb.1] using hb.2)
          (by rw [abs_mul]; exact mul_le_mul ht hm (abs_nonneg _) (by norm_num))
    · obtain ⟨hb, hd⟩ := localityBump_zero_of_abs_gt (lt_of_not_ge ht)
      simp only [show ((n : ℝ) + 1) * x = t from rfl, hb, hd, mul_zero, add_zero, abs_zero]
      positivity
  · intro x
    by_cases hx : x = 0
    · subst x
      simpa only [ψ, zero_mul] using (tendsto_const_nhds (x := (0 : ℝ)))
    · apply tendsto_const_nhds.congr'
      exact (hfar hx).mono fun n hn => by
        dsimp only [ψ]
        rw [(localityBump_zero_of_abs_gt hn).1, mul_zero]
  · intro x
    by_cases hx : x = 0
    · subst x
      have hb0 : localityBump 0 = 1 := spatialWindowCutoff_one (by norm_num) (by norm_num)
      simpa only [hd, mul_zero, hb0, zero_mul, add_zero, ite_true] using
        (tendsto_const_nhds (x := (1 : ℝ)))
    · rw [ite_eq_right hx]
      apply tendsto_const_nhds.congr'
      exact (hfar hx).mono fun n hn => by
        change 0 = deriv (ψ n) x
        rw [hd, (localityBump_zero_of_abs_gt hn).1, (localityBump_zero_of_abs_gt hn).2, mul_zero, add_zero]

end
end CollisionNoncollision
