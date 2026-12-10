module

public import SineBetaMom.SzegoFiltration
public import SineBetaMom.PrueferChernoff
public import SineBetaMom.ConditionalGrowth
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators

namespace SineBetaMom

/-- The coefficient moment inequality used for Proposition 3.1. This is the
purely imaginary specialization of CMN, Proposition 2.5. -/
def VerblunskyImaginaryMGF : Prop :=
  ∀ (β : ℝ), 0 < β → ∀ (j : ℕ) (lam : ℝ),
    (∫ z, Real.exp (lam * (-2 * (Complex.log (1 - z)).im)) ∂verblunskyLaw β j) ≤
      Real.exp (2 * lam^2 / (1 + β * ((j : ℝ) + 1)))

/-- A single Prüfer increment after subtracting its deterministic drift. -/
noncomputable def prueferNoiseStep (α : ℕ → ℂ) (θ : ℝ) (j : ℕ) : ℝ :=
  -2 * (Complex.log (1 - α j * unitPoint (szegoPhase α θ j))).im

/-- The fluctuation in Proposition 3.1 over the block starting at `j`. -/
noncomputable def prueferFluctuation (α : ℕ → ℂ) (θ : ℝ) (j ℓ : ℕ) : ℝ :=
  szegoPhase α θ (j+ℓ) - szegoPhase α θ j - (ℓ : ℝ) * θ

private theorem abs_log_im_le_pi (z : ℂ) : |(Complex.log z).im| ≤ Real.pi :=
  abs_le.mpr ⟨(Complex.neg_pi_lt_log_im z).le, Complex.log_im_le_pi z⟩

theorem abs_prueferNoiseStep_le (α : ℕ → ℂ) (θ : ℝ) (j : ℕ) :
    |prueferNoiseStep α θ j| ≤ 2 * Real.pi := by
  unfold prueferNoiseStep
  rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left (abs_log_im_le_pi _) two_pos.le

@[simp]
theorem prueferFluctuation_zero (α : ℕ → ℂ) (θ : ℝ) (j : ℕ) :
    prueferFluctuation α θ j 0 = 0 := by simp [prueferFluctuation]

theorem prueferFluctuation_succ (α : ℕ → ℂ) (θ : ℝ) (j ℓ : ℕ) :
    prueferFluctuation α θ j (ℓ+1) =
      prueferFluctuation α θ j ℓ + prueferNoiseStep α θ (j+ℓ) := by
  unfold prueferFluctuation prueferNoiseStep
  rw [Nat.add_succ, szegoPhase_succ, Nat.cast_succ]
  ring

theorem abs_prueferFluctuation_le (α : ℕ → ℂ) (θ : ℝ) (j ℓ : ℕ) :
    |prueferFluctuation α θ j ℓ| ≤ (ℓ : ℝ) * (2 * Real.pi) := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
      rw [prueferFluctuation_succ, Nat.cast_succ, add_mul, one_mul]
      exact (abs_add_le ..).trans (add_le_add ih (abs_prueferNoiseStep_le _ _ _))

theorem measurable_prueferFluctuation_past (θ : ℝ) (j ℓ : ℕ) :
    @Measurable (ℕ → ℂ) ℝ (verblunskyPast (j+ℓ)) _ (fun α => prueferFluctuation α θ j ℓ) :=
  ((measurable_szegoPhase_past (j+ℓ) θ).sub
    ((measurable_szegoPhase_past j θ).mono (verblunskyPast_mono (Nat.le_add_right _ _)) le_rfl)).sub_const _

private theorem measurable_prueferNoiseStep (θ : ℝ) (j : ℕ) :
    Measurable (fun α => prueferNoiseStep α θ j) := by
  have hsz := (measurable_szegoPhase_past j θ).mono (verblunskyPast_le j) le_rfl
  have hC := Complex.measurable_log.comp (((measurable_pi_apply j).mul
    (continuous_unitPoint.measurable.comp hsz)).const_sub (1 : ℂ))
  exact (Complex.continuous_im.measurable.comp hC).const_mul (-2)

private theorem integrable_exp_of_abs_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {f : Ω → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ ω, |f ω| ≤ B) (lam : ℝ) : Integrable (fun ω => Real.exp (lam * f ω)) P := by
  refine (integrable_const (Real.exp (|lam| * B))).mono'
    (Real.continuous_exp.measurable.comp (hf.const_mul lam)).aestronglyMeasurable ?_
  exact ae_of_all _ (fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    exact (le_abs_self _).trans (by rw [abs_mul]; gcongr; exact hB ω))

/-- The one-step MGF bound after conditioning on the past, using the
rotational invariance of the coefficient law. -/
theorem condExp_exp_prueferNoiseStep (hCMN : VerblunskyImaginaryMGF) (β : ℝ) (hβ : 0 < β)
    (j : ℕ) (θ lam : ℝ) :
    (verblunskySequence β hβ)[fun α => Real.exp (lam * prueferNoiseStep α θ j) | verblunskyPast j]
      ≤ᵐ[verblunskySequence β hβ] fun _ => Real.exp (2 * lam^2 / (1 + β * ((j : ℝ) + 1))) := by
  let P := verblunskySequence β hβ
  let f (z : ℂ) := -2 * (Complex.log (1 - z)).im
  have hf : Measurable f :=
    (Complex.continuous_im.measurable.comp (Complex.measurable_log.comp
      (measurable_id.const_sub (1 : ℂ)))).const_mul _
  have hg : Measurable (fun z => Real.exp (lam * f z)) :=
    Real.continuous_exp.measurable.comp (hf.const_mul lam)
  have hgi : Integrable (fun α => Real.exp (lam * prueferNoiseStep α θ j)) P :=
    integrable_exp_of_abs_le P (measurable_prueferNoiseStep θ j)
      (fun α => abs_prueferNoiseStep_le α θ j) lam
  have hrot := condExp_rotate_verblunsky β hβ j (fun α => szegoPhase α θ j)
    (measurable_szegoPhase_past j θ) _ hg hgi
  exact hrot.trans_le (ae_of_all _ (fun _ => hCMN β hβ j lam))

/-- Exact conditional block MGF in the proof of Proposition 3.1, with the
coefficient-level MGF explicitly supplied. -/
theorem condExp_exp_prueferFluctuation (hCMN : VerblunskyImaginaryMGF) (β : ℝ) (hβ : 0 < β)
    (j ℓ : ℕ) (θ lam : ℝ) :
    (verblunskySequence β hβ)[fun α => Real.exp (lam * prueferFluctuation α θ j ℓ) | verblunskyPast j]
      ≤ᵐ[verblunskySequence β hβ] fun _ => Real.exp
        (2 * lam^2 * ∑ k ∈ Finset.range ℓ, (1 + β * ((j : ℝ) + k + 1))⁻¹) := by
  let P := verblunskySequence β hβ
  let m (n : ℕ) := verblunskyPast (j+n)
  let W (n : ℕ) (α : ℕ → ℂ) := prueferFluctuation α θ j n
  let F (n : ℕ) (α : ℕ → ℂ) := Real.exp (lam * W n α)
  let E (n : ℕ) := 2 * lam^2 / (1 + β * (((j+n : ℕ) : ℝ) + 1))
  let C (n : ℕ) := Real.exp (E n)
  have hFm (n : ℕ) : @Measurable _ _ (m n) _ (F n) :=
    Real.continuous_exp.measurable.comp ((measurable_prueferFluctuation_past θ j n).const_mul lam)
  have hFi (n : ℕ) : Integrable (F n) P := integrable_exp_of_abs_le P
    ((measurable_prueferFluctuation_past θ j n).mono (verblunskyPast_le _) le_rfl)
    (fun α => abs_prueferFluctuation_le α θ j n) lam
  have hstep (n : ℕ) : P[F (n+1) | m n] ≤ᵐ[P] C n • F n := by
    let G (α : ℕ → ℂ) := Real.exp (lam * prueferNoiseStep α θ (j+n))
    have hFG : F (n+1) = F n * G := by
      funext α
      dsimp [F, W, G]
      rw [prueferFluctuation_succ, mul_add, Real.exp_add]
    have hGi : Integrable G P := integrable_exp_of_abs_le P (measurable_prueferNoiseStep θ (j+n))
      (fun α => abs_prueferNoiseStep_le α θ (j+n)) lam
    rw [hFG]
    exact condExp_mul_le_of_bound P (hFm n).stronglyMeasurable
      (ae_of_all _ fun _ => (Real.exp_pos _).le) hGi (hFG ▸ hFi (n+1))
      (condExp_exp_prueferNoiseStep hCMN β hβ (j+n) θ lam)
  have h := conditionalGrowth_product P m (fun _ _ h => verblunskyPast_mono (Nat.add_le_add_left h _))
    (fun _ => verblunskyPast_le _) F hFi C (fun _ => (Real.exp_pos _).le) hstep 0 ℓ
  have h0 : F 0 = fun _ => 1 := by funext α; simp [F, W]
  have hconst : P[F 0 | m 0] = fun _ => 1 := by
    rw [h0, condExp_const (verblunskyPast_le _) 1]
  have hprod : (∏ k ∈ Finset.range ℓ, C k) = Real.exp
        (2 * lam^2 * ∑ k ∈ Finset.range ℓ, (1 + β * ((j : ℝ) + k + 1))⁻¹) := by
    rw [← Real.exp_sum, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    simp [E, Nat.cast_add, div_eq_mul_inv]
  simp only [Nat.zero_add] at h
  rw [hconst, hprod] at h
  filter_upwards [h] with α ha
  change P[F ℓ | m 0] α ≤ _
  simpa only [Pi.smul_apply, smul_eq_mul, mul_one] using ha

/-- Proposition 3.1, including the deterministic zero-length block. -/
theorem proposition3_1_of_coefficientMGF (hCMN : VerblunskyImaginaryMGF) (β : ℝ) (hβ : 0 < β)
    (j ℓ : ℕ) (θ t : ℝ) (ht : 0 < t) :
    conditionalTail (verblunskySequence β hβ) (verblunskyPast j)
      (fun α => prueferFluctuation α θ j ℓ) t ≤ᵐ[verblunskySequence β hβ] fun _ =>
        2 * Real.exp (-(t^2)*β / (8 * Real.log (1 + β * (ℓ : ℝ) / (1 + β * (j : ℝ))))) := by
  let P := verblunskySequence β hβ
  by_cases hℓ : ℓ = 0
  · subst ℓ
    have hE : (fun α => if t ≤ |prueferFluctuation α θ j 0| then (1 : ℝ) else 0) =
        (0 : (ℕ → ℂ) → ℝ) := by
      funext α
      simp [ht.not_ge]
    unfold conditionalTail
    rw [hE, condExp_zero]
    exact ae_of_all _ (fun _ => by positivity)
  have hD := (measurable_prueferFluctuation_past θ j ℓ).mono (verblunskyPast_le _) le_rfl
  exact pruefer_conditionalTail_of_mgf P (verblunskyPast_le _) hD hβ j ℓ (Nat.pos_of_ne_zero hℓ)
    (fun lam => integrable_exp_of_abs_le P hD (fun α => abs_prueferFluctuation_le α θ j ℓ) lam)
    (fun lam => condExp_exp_prueferFluctuation hCMN β hβ j ℓ θ lam) t ht

end SineBetaMom

end
