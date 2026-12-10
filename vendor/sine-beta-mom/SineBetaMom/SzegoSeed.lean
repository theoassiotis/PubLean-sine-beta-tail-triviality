module

public import SineBetaMom.SzegoTransfer
public import SineBetaMom.ConditionalGrowth
public import SineBetaMom.PrueferChernoff
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators

namespace SineBetaMom

/-- The nonnegative real specialization of CMN, Proposition 2.5. -/
def VerblunskyRealMoment : Prop :=
  ∀ (β : ℝ), 0 < β → ∀ (j : ℕ) (r : ℝ), 0 ≤ r →
    (∫ z, ‖1-z‖ ^ r ∂verblunskyLaw β j) ≤
      Real.exp (r^2 / (2 * (1 + β * ((j : ℝ) + 1))))

/-- Exact multiplication of one-point coefficient moments by conditional
rotational invariance along the Szegő recursion. -/
theorem integral_szegoRev_rpow_eq_prod (β : ℝ) (hβ : 0 < β) (N : ℕ)
    (θ r : ℝ) (hr : 0 ≤ r) :
    (∫ α, ‖szegoRev α N (unitPoint θ)‖ ^ r ∂verblunskySequence β hβ) =
      ∏ j ∈ Finset.range N, ∫ z, ‖1-z‖ ^ r ∂verblunskyLaw β j := by
  let P := verblunskySequence β hβ
  let F (n : ℕ) (α : ℕ → ℂ) := ‖szegoRev α n (unitPoint θ)‖ ^ r
  let f (z : ℂ) := ‖1-z‖ ^ r
  have hFi (n : ℕ) : Integrable (F n) P := by
    simpa [F, szegoJointPower] using (integrable_szegoJointPower β hβ n
      (r := fun _ : Fin 1 => r) (fun _ => hr) (fun _ => θ))
  have hf : Measurable f := (measurable_id.const_sub (1 : ℂ)).norm.pow measurable_const
  have hstep (n : ℕ) : (∫ α, F (n+1) α ∂P) =
      (∫ α, F n α ∂P) * (∫ z, f z ∂verblunskyLaw β n) := by
    let g (α : ℕ → ℂ) := f (α n * unitPoint (szegoPhase α θ n))
    have hG : Measurable g := hf.comp ((measurable_pi_apply n).mul
      (continuous_unitPoint.measurable.comp
        ((measurable_szegoPhase_past n θ).mono (verblunskyPast_le n) le_rfl)))
    have hGi : Integrable g P := by
      refine Integrable.of_bound hG.aestronglyMeasurable ((2 : ℝ)^r) ?_
      filter_upwards [ae_verblunskySequence_norm_lt_one β hβ] with α hα
      have hle : ‖(1 : ℂ) - α n * unitPoint (szegoPhase α θ n)‖ ≤ 2 := by
        have h := norm_sub_le (1 : ℂ) (α n * unitPoint (szegoPhase α θ n))
        rw [norm_mul, norm_unitPoint, norm_one, mul_one] at h
        exact h.trans (by linarith [hα n])
      change |‖(1 : ℂ) - α n * unitPoint (szegoPhase α θ n)‖ ^ r| ≤ _
      rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact Real.rpow_le_rpow (norm_nonneg _) hle hr
    have hFG : F (n+1) =ᵐ[P] F n * g := by
      filter_upwards [ae_verblunskySequence_norm_lt_one β hβ] with α hα
      change ‖szegoRev α (n+1) (unitPoint θ)‖ ^ r = F n α * g α
      rw [szegoRev_succ_factor α (szegoRev_ne_zero_on_circle α hα (norm_unitPoint θ) n),
        ← szegoPhase_matches_phasor α hα, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    have hGcond := condExp_rotate_verblunsky β hβ n (fun α => szegoPhase α θ n)
      (measurable_szegoPhase_past n θ) f hf hGi
    have hFm : @Measurable (ℕ → ℂ) ℝ (verblunskyPast n) _ (F n) := by
      let : MeasurableSpace (ℕ → ℂ) := verblunskyPast n
      exact (measurable_szegoPair_past n (unitPoint θ)).snd.norm.pow measurable_const
    have hcond := (condExp_congr_ae (m := verblunskyPast n) hFG).trans
      (condExp_mul_of_stronglyMeasurable_left hFm.stronglyMeasurable ((hFi (n+1)).congr hFG) hGi)
    have hEq : P[F (n+1) | verblunskyPast n] =ᵐ[P]
        fun α => F n α * ∫ z, f z ∂verblunskyLaw β n := by
      filter_upwards [hcond, hGcond] with α h₁ h₂
      exact h₁.trans (congrArg (F n α * ·) h₂)
    rw [← integral_condExp (verblunskyPast_le n), integral_congr_ae hEq, integral_mul_const]
  change (∫ α, F N α ∂P) = ∏ j ∈ Finset.range N, ∫ z, f z ∂verblunskyLaw β j
  induction N with
  | zero => simp [F]
  | succ n ih => rw [hstep, ih, Finset.prod_range_succ]

/-- The one-point case of Proposition 3.5. It uses conditional rotational
invariance to multiply the coefficient estimates along the Szegő recursion. -/
theorem szegoMomentSeed_of_coefficientMoment (hCMN : VerblunskyRealMoment)
    (β : ℝ) (hβ : 0 < β) : SzegoMomentSeed (verblunskySequence β hβ) id β := by
  intro r hr
  let a := r^2 / (2*β)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  refine ⟨(1+β)^a, Real.rpow_pos_of_pos (by positivity) _, fun N hN θ => ?_⟩
  let P := verblunskySequence β hβ
  let F (n : ℕ) (α : ℕ → ℂ) := ‖szegoRev α n (unitPoint θ)‖ ^ r
  let E (n : ℕ) := r^2 / (2 * (1 + β * ((n : ℝ) + 1)))
  let C (n : ℕ) := Real.exp (E n)
  have hbound : (∫ α, F N α ∂P) ≤ ∏ k ∈ Finset.range N, C k := by
    rw [integral_szegoRev_rpow_eq_prod β hβ N θ r hr]
    exact Finset.prod_le_prod₀ (fun _ _ => integral_nonneg fun _ =>
      Real.rpow_nonneg (norm_nonneg _) _) (fun j _ => hCMN β hβ j r hr)
  have hprod : (∏ k ∈ Finset.range N, C k) =
      Real.exp (r^2/2 * ∑ k ∈ Finset.range N, (1+β*((0 : ℝ)+k+1))⁻¹) := by
    rw [← Real.exp_sum, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    dsimp [E]
    simp only [zero_add, div_eq_mul_inv, mul_inv_rev]
    ring
  have hlog := pruefer_harmonic_sum_le β hβ 0 N
  simp only [Nat.cast_zero, zero_add, mul_zero, add_zero, div_one] at hlog
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1 : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hp : 0 < 1 + β*(N : ℝ) := by positivity
  change (∫ α, F N α ∂P) ≤ _
  calc
    _ ≤ ∏ k ∈ Finset.range N, C k := hbound
    _ ≤ Real.exp (r^2/2 * (Real.log (1+β*(N : ℝ))/β)) := by
      rw [hprod, Real.exp_le_exp]
      simp only [zero_add]
      exact mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = (1+β*(N : ℝ))^a := by
      rw [Real.rpow_def_of_pos hp]
      congr 1
      dsimp [a]
      ring
    _ ≤ ((1+β)*(N : ℝ))^a := Real.rpow_le_rpow hp.le (by linarith) ha
    _ = _ := Real.mul_rpow (by positivity) hN'.le

end SineBetaMom

end
