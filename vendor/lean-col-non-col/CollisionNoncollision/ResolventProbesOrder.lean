module

public import CollisionNoncollision.SemigroupFormDerivativeRange

/-! Positive L² tests detect almost-everywhere order of resolvent probes. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

noncomputable section

theorem inner_configurationL2_nonneg {μ : Law} {f g : ConfigurationL2 μ}
    (hf : ∀ᵐ θ ∂(μ : Measure Configuration), 0 ≤ f θ)
    (hg : ∀ᵐ θ ∂(μ : Measure Configuration), 0 ≤ g θ) : 0 ≤ ⟪f, g⟫ := by
  rw [L2.inner_def]
  apply integral_nonneg_of_ae
  filter_upwards [hf, hg] with θ hθ kθ
  change (0 : ℝ) ≤ g θ * f θ
  exact mul_nonneg kθ hθ

/-- Testing against all nonnegative L² functions detects order. -/
theorem ae_nonpos_of_inner_nonpos_nonneg {μ : Law} (f : ConfigurationL2 μ)
    (h : ∀ g : ConfigurationL2 μ,
      (∀ᵐ θ ∂(μ : Measure Configuration), 0 ≤ g θ) → ⟪g, f⟫ ≤ 0) :
    ∀ᵐ θ ∂(μ : Measure Configuration), f θ ≤ 0 := by
  let p : Configuration → ℝ := fun θ => (‖f θ‖ + f θ) / 2
  have hp : MemLp p 2 (μ : Measure Configuration) := by
    simpa only [p, Pi.add_apply, div_eq_mul_inv, mul_comm] using
      (((Lp.memLp f).norm.add (Lp.memLp f)).const_mul (2 : ℝ)⁻¹)
  have hp0 (θ : Configuration) : 0 ≤ p θ := by
    dsimp [p]
    have hn : -f θ ≤ ‖f θ‖ := neg_le_abs _
    simp only [Real.norm_eq_abs] at hn ⊢
    linarith
  have hTest := h (hp.toLp p) (by
    filter_upwards [hp.coeFn_toLp] with θ hθ
    rw [hθ]
    exact hp0 θ)
  have hEq : ⟪hp.toLp p, f⟫ = ∫ θ, p θ * f θ ∂(μ : Measure Configuration) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hp.coeFn_toLp] with θ hθ
    simp only [hθ, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hEq] at hTest
  have hProduct (θ : Configuration) : 0 ≤ p θ * f θ := by
    by_cases hθ : 0 ≤ f θ
    · exact mul_nonneg (hp0 θ) hθ
    · have hpθ : p θ = 0 := by simp [p, Real.norm_eq_abs, abs_of_neg (lt_of_not_ge hθ)]
      rw [hpθ, zero_mul]
  have hInt : Integrable (fun θ => p θ * f θ) (μ : Measure Configuration) := hp.integrable_mul (Lp.memLp f)
  have hz : (∫ θ, p θ * f θ ∂(μ : Measure Configuration)) = 0 :=
    le_antisymm hTest (integral_nonneg hProduct)
  have hAE := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hProduct) hInt).mp hz
  filter_upwards [hAE] with θ hθ
  by_contra hn
  have hfθ : 0 < f θ := lt_of_not_ge hn
  have hpθ : p θ = f θ := by simp [p, Real.norm_eq_abs, abs_of_pos hfθ]
  rw [hpθ] at hθ
  change f θ * f θ = 0 at hθ
  nlinarith only [hθ, hfθ]

end

end CollisionNoncollision

end
