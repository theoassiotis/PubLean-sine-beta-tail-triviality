module

public import SineBetaMom.SzegoOneStep
public import SineBetaMom.ConditionalGrowth
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators

namespace SineBetaMom

noncomputable def szegoDirections {p : ℕ} (α : ℕ → ℂ) (n : ℕ) (x : Fin p → ℝ) : Fin p → ℂ :=
  fun i => unitPoint (szegoPhase α (x i) n)

theorem szegoJointPower_nonneg {p : ℕ} (α : ℕ → ℂ) (n : ℕ) (r x : Fin p → ℝ) :
    0 ≤ szegoJointPower α n r x := Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _

theorem szegoJointPower_double {p : ℕ} (α : ℕ → ℂ) (n : ℕ) (r x : Fin p → ℝ) :
    (szegoJointPower α n r x)^2 = szegoJointPower α n (fun i => 2*r i) x := by
  simp only [szegoJointPower, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  norm_num [mul_comm]

private theorem szegoJointPower_succ {p : ℕ} {α : ℕ → ℂ} (hα : ∀ j, ‖α j‖ < 1)
    (n : ℕ) (r x : Fin p → ℝ) :
    szegoJointPower α (n+1) r x = szegoJointPower α n r x *
      szegoCoefficientPower r (szegoDirections α n x) (α n) := by
  rw [szegoJointPower, szegoJointPower, szegoCoefficientPower, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [szegoRev_succ_factor α (szegoRev_ne_zero_on_circle α hα (norm_unitPoint _) n),
    ← szegoPhase_matches_phasor α hα, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  rfl

/-- Exact sharp one-step bound, with the full Prüfer phases. -/
def SzegoConditionalStep {p : ℕ} (β : ℝ) (hβ : 0 < β) (r : Fin p → ℝ) (K : ℝ) : Prop :=
  ∀ (n : ℕ) (x : Fin p → ℝ),
    let P := verblunskySequence β hβ
    P[(fun α => szegoJointPower α (n+1) r x) | verblunskyPast n] ≤ᵐ[P] fun α =>
      (1 + ‖phaseAmplitude r (szegoDirections α n x)‖^2 / (2*β*((n : ℝ)+1)) +
        K / ((n : ℝ)+1)^2) * szegoJointPower α n r x

/-- Conditioning the coefficient estimate on the first `n` coefficients
gives the first inequality in the proof of Proposition 3.2. -/
theorem exists_szegoConditionalStep {p : ℕ} (β : ℝ) (hβ : 0 < β) (r : Fin p → ℝ)
    (hr : ∀ i, 0 ≤ r i) : ∃ K : ℝ, 0 < K ∧ SzegoConditionalStep β hβ r K := by
  obtain ⟨K, hK, hBound⟩ := verblunsky_coefficientPower_le β hβ r hr
  refine ⟨K, hK, fun n x => ?_⟩
  let P := verblunskySequence β hβ
  let F (α : ℕ → ℂ) := szegoJointPower α n r x
  let W (α : ℕ → ℂ) := szegoCoefficientPower r (szegoDirections α n x) (α n)
  have hMw : @Measurable (ℕ → ℂ) (Fin p → ℂ) (verblunskyPast n) _
      (fun α => szegoDirections α n x) := by
    let : MeasurableSpace (ℕ → ℂ) := verblunskyPast n
    exact Measurable.of_eval fun i => continuous_unitPoint.measurable.comp
      (measurable_szegoPhase_past n (x i))
  obtain ⟨u, hu, hU⟩ := hMw.exists_eq_measurable_comp
  let f (s : (Finset.range n → ℂ) × ℂ) := szegoCoefficientPower r (u s.1) s.2
  have hfm : Measurable f := by
    apply Finset.measurable_prod
    intro i _
    have h : Measurable (fun s : (Finset.range n → ℂ) × ℂ => u s.1 i) :=
      (measurable_pi_apply i).comp (hu.comp measurable_fst)
    exact (measurable_snd.mul h).const_sub (1 : ℂ) |>.norm.pow measurable_const
  have hEq : W = fun α => f (verblunskyPrefix n α, α n) := by
    funext α
    change szegoCoefficientPower r (szegoDirections α n x) (α n) = _
    rw [congrFun hU α]
    rfl
  have hWi : Integrable W P := by
    have hWm : Measurable W := by
      rw [hEq]
      exact hfm.comp ((measurable_verblunskyPrefix n).prodMk (measurable_pi_apply n))
    refine Integrable.of_bound hWm.aestronglyMeasurable (∏ i, (2 : ℝ)^r i) ?_
    filter_upwards [ae_verblunskySequence_norm_lt_one β hβ] with α hα
    have hWn : 0 ≤ W α := Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
    rw [Real.norm_of_nonneg hWn]
    exact szegoCoefficientPower_le hr (fun i => (norm_unitPoint _).le) (hα n).le
  have hW : P[W | verblunskyPast n] =ᵐ[P] fun α =>
      ∫ z, szegoCoefficientPower r (szegoDirections α n x) z ∂verblunskyLaw β n := by
    rw [hEq]
    apply (condExp_verblunskyPast β hβ n f hfm (hEq ▸ hWi)).trans
    exact ae_of_all _ fun α => by
      change (∫ z, f (verblunskyPrefix n α, z) ∂verblunskyLaw β n) =
        (∫ z, szegoCoefficientPower r (szegoDirections α n x) z ∂verblunskyLaw β n)
      rw [congrFun hU α]
      rfl
  have hFG : (fun α => szegoJointPower α (n+1) r x) =ᵐ[P] F*W := by
    filter_upwards [ae_verblunskySequence_norm_lt_one β hβ] with α hα
    exact szegoJointPower_succ hα n r x
  have hF : StronglyMeasurable[verblunskyPast n] F :=
    (measurable_szegoJointPower_past n r x).stronglyMeasurable
  have hPull := condExp_mul_of_stronglyMeasurable_left hF
    ((integrable_szegoJointPower β hβ (n+1) hr x).congr hFG) hWi
  have hE := (condExp_congr_ae (m := verblunskyPast n) hFG).trans hPull
  filter_upwards [hE, hW] with α he hw
  rw [he]
  change F α * P[W | verblunskyPast n] α ≤ _
  rw [hw, mul_comm (F α)]
  exact mul_le_mul_of_nonneg_right (hBound n (szegoDirections α n x)
    (fun i => (norm_unitPoint _).le)) (szegoJointPower_nonneg ..)

theorem norm_phaseAmplitude_le {p : ℕ} {r : Fin p → ℝ} (hr : ∀ i, 0 ≤ r i)
    {u : Fin p → ℂ} (hu : ∀ i, ‖u i‖ ≤ 1) :
    ‖phaseAmplitude r u‖ ≤ ∑ i, r i := by
  unfold phaseAmplitude
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr i)]
  exact mul_le_of_le_one_right (hr i) (hu i)

/-- Uniform coarse growth over a block of length at most its starting rank.
This is the coarse bound used before the conditional Cauchy–Schwarz step. -/
theorem exists_condExp_szego_coarse {p : ℕ} (β : ℝ) (hβ : 0 < β) (r : Fin p → ℝ)
    (hr : ∀ i, 0 ≤ r i) : ∃ D : ℝ, 0 < D ∧ ∀ (j l : ℕ), l ≤ j → ∀ (x : Fin p → ℝ),
    let P := verblunskySequence β hβ
    P[(fun α => szegoJointPower α (j+l) r x) | verblunskyPast j] ≤ᵐ[P]
      D • (fun α => szegoJointPower α j r x) := by
  obtain ⟨K, hK, hstep⟩ := exists_szegoConditionalStep β hβ r hr
  let T := (∑ i, r i)^2 / (2*β) + K
  have hT : 0 < T := by dsimp [T]; positivity
  refine ⟨Real.exp T, Real.exp_pos _, fun j l hl x => ?_⟩
  let P := verblunskySequence β hβ
  let F (n : ℕ) (α : ℕ → ℂ) := szegoJointPower α n r x
  let C (n : ℕ) := Real.exp (T / ((n : ℝ)+1))
  have hC (n : ℕ) : P[F (n+1) | verblunskyPast n] ≤ᵐ[P] C n • F n := by
    filter_upwards [hstep n x] with α hα
    refine hα.trans (mul_le_mul_of_nonneg_right ?_ (szegoJointPower_nonneg ..))
    have hn : 0 < (n : ℝ)+1 := by positivity
    have hn1 : 1 ≤ (n : ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
    have hn2 : (n : ℝ)+1 ≤ ((n : ℝ)+1)^2 := by nlinarith only [hn1, mul_nonneg (sub_nonneg.mpr hn1) hn.le]
    have hnorm : ‖phaseAmplitude r (szegoDirections α n x)‖^2 ≤ (∑ i, r i)^2 :=
      pow_le_pow_left₀ (norm_nonneg _)
        (norm_phaseAmplitude_le hr (u := szegoDirections α n x) (fun i => (norm_unitPoint _).le)) 2
    have hlim : ‖phaseAmplitude r (szegoDirections α n x)‖^2 / (2*β*((n : ℝ)+1)) +
        K / ((n : ℝ)+1)^2 ≤ T / ((n : ℝ)+1) := by
      dsimp [T]
      rw [add_div, div_div]
      exact add_le_add (div_le_div_of_nonneg_right hnorm (by positivity))
        (div_le_div_of_nonneg_left hK.le hn hn2)
    have hexp : 1 + T / ((n : ℝ)+1) ≤ C n := by
      unfold C
      rw [add_comm 1 (T / ((n : ℝ)+1))]
      exact Real.add_one_le_exp _
    calc
      _ ≤ 1 + T / ((n : ℝ)+1) := by linarith only [hlim]
      _ ≤ _ := hexp
  have h := conditionalGrowth_product P verblunskyPast verblunskyPast_mono verblunskyPast_le F
    (fun n => integrable_szegoJointPower β hβ n hr x) C (fun _ => (Real.exp_pos _).le) hC j l
  have hFj : StronglyMeasurable[verblunskyPast j] (F j) :=
    (measurable_szegoJointPower_past j r x).stronglyMeasurable
  rw [condExp_of_stronglyMeasurable (verblunskyPast_le j) hFj
    (integrable_szegoJointPower β hβ j hr x)] at h
  have hprod : (∏ k ∈ Finset.range l, C (j+k)) ≤ Real.exp T := by
    have hsum : (∑ k ∈ Finset.range l, T / (((j+k : ℕ) : ℝ)+1)) ≤ T := by
      calc
        _ ≤ ∑ _ ∈ Finset.range l, T / ((j : ℝ)+1) := Finset.sum_le_sum fun k _ =>
          div_le_div_of_nonneg_left hT.le (by positivity)
            (add_le_add (Nat.cast_le.mpr (Nat.le_add_right j k)) le_rfl)
        _ = (l : ℝ) * (T / ((j : ℝ)+1)) := by simp
        _ ≤ T := by
          rw [mul_div_left_comm]
          have hj : (l : ℝ) ≤ (j : ℝ)+1 := (Nat.cast_le.mpr hl).trans (le_add_of_nonneg_right zero_le_one)
          exact mul_le_of_le_one_right hT.le (div_le_one_of_le₀ hj (by positivity))
    change (∏ k ∈ Finset.range l, Real.exp (T / (((j+k : ℕ) : ℝ)+1))) ≤ _
    rw [← Real.exp_sum, Real.exp_le_exp]
    exact hsum
  filter_upwards [h] with α hα
  exact hα.trans (mul_le_mul_of_nonneg_right hprod (szegoJointPower_nonneg ..))

end SineBetaMom

end
