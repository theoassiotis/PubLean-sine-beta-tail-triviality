module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators

namespace SineBetaMom

/-- Iterating upper bounds for one conditional step. The filtration can be
sampled at any increasing sequence of block endpoints. -/
theorem conditionalGrowth_product {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (m : ℕ → MeasurableSpace Ω)
    (hm : Monotone m) (hle : ∀ n, m n ≤ mΩ) (F : ℕ → Ω → ℝ)
    (hF : ∀ n, Integrable (F n) P) (C : ℕ → ℝ) (hC : ∀ n, 0 ≤ C n)
    (hstep : ∀ n, P[F (n+1) | m n] ≤ᵐ[P] C n • F n) (j ℓ : ℕ) :
    P[F (j+ℓ) | m j] ≤ᵐ[P] (∏ k ∈ Finset.range ℓ, C (j+k)) • P[F j | m j] := by
  induction ℓ with
  | zero => simpa using (EventuallyLE.refl (ae P) P[F j | m j])
  | succ ℓ ih =>
      rw [Finset.prod_range_succ, Nat.add_succ]
      have htower := condExp_condExp_of_le (μ := P) (f := F (j+ℓ+1))
        (hm (Nat.le_add_right j ℓ)) (hle (j+ℓ))
      have hmono := condExp_mono (m := m j) integrable_condExp
        ((hF (j+ℓ)).smul (C (j+ℓ))) (hstep (j+ℓ))
      have hsmul := condExp_smul (μ := P) (C (j+ℓ)) (F (j+ℓ)) (m j)
      filter_upwards [htower, hmono, hsmul, ih] with ω h1 h2 h3 h4
      change P[F (j+ℓ+1) | m j] ω ≤ _
      rw [← h1]
      refine h2.trans ?_
      rw [h3]
      change C (j+ℓ) * P[F (j+ℓ) | m j] ω ≤
        ((∏ k ∈ Finset.range ℓ, C (j+k)) * C (j+ℓ)) * P[F j | m j] ω
      rw [mul_comm (∏ k ∈ Finset.range ℓ, C (j+k)), mul_assoc]
      exact mul_le_mul_of_nonneg_left h4 (hC _)

/-- A one-step multiplicative conditional estimate follows by pulling out an
adapted nonnegative factor. -/
theorem condExp_mul_le_of_bound {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {m : MeasurableSpace Ω}
    {f g : Ω → ℝ} (hf : StronglyMeasurable[m] f) (hfn : 0 ≤ᵐ[P] f)
    (hg : Integrable g P) (hfg : Integrable (f*g) P) {c : ℝ}
    (hc : P[g | m] ≤ᵐ[P] fun _ => c) : P[f*g | m] ≤ᵐ[P] c • f := by
  have hp := condExp_mul_of_stronglyMeasurable_left hf hfg hg
  filter_upwards [hp, hc, hfn] with ω hω hb hn
  rw [hω]
  change f ω * P[g | m] ω ≤ c * f ω
  rw [mul_comm c]
  exact mul_le_mul_of_nonneg_left hb hn

end SineBetaMom

end
