module

public import SineBetaMom.Szego
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators

namespace SineBetaMom

private theorem inv_succ_le_log_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    b / (a + b) ≤ Real.log (a + b) - Real.log a := by
  have hab : 0 < a + b := add_pos ha hb
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hab ha)
  rw [Real.log_div hab.ne' ha.ne', inv_div] at h
  convert h using 1
  field_simp [hab.ne']
  ring

/-- The harmonic sum in Proposition 3.1, compared term by term to the
integral of the decreasing function used in the paper. -/
theorem pruefer_harmonic_sum_le (β : ℝ) (hβ : 0 < β) (j ℓ : ℕ) :
    (∑ k ∈ Finset.range ℓ, (1 + β * ((j : ℝ) + k + 1))⁻¹) ≤
      (Real.log (1 + β * (ℓ : ℝ) / (1 + β * (j : ℝ)))) / β := by
  have hj : 0 < 1 + β * (j : ℝ) := by positivity
  have hℓ : 0 < 1 + β * ((j : ℝ) + ℓ) := by positivity
  rw [show 1 + β * (ℓ : ℝ) / (1 + β * (j : ℝ)) =
      (1 + β * ((j : ℝ) + ℓ)) / (1 + β * (j : ℝ)) by field_simp [hj.ne']; ring,
    Real.log_div hℓ.ne' hj.ne', le_div_iff₀ hβ]
  induction ℓ with
  | zero => simp
  | succ n ih =>
      have ha : 0 < 1 + β * ((j : ℝ) + n) := by positivity
      have hterm := inv_succ_le_log_sub ha hβ
      rw [Finset.sum_range_succ, Nat.cast_succ, add_mul]
      rw [show 1 + β * ((j : ℝ) + ((n : ℝ) + 1)) =
        (1 + β * ((j : ℝ) + n)) + β by ring]
      rw [show 1 + β * ((j : ℝ) + (n : ℝ) + 1) =
        (1 + β * ((j : ℝ) + n)) + β by ring, ← div_eq_inv_mul]
      linarith only [ih ha, hterm]

/-- Magnitude of a real fluctuation conditional on the preceding coefficients.
This uses the conditional expectation of its event indicator. -/
noncomputable def conditionalTail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (m : MeasurableSpace Ω) (D : Ω → ℝ) (t : ℝ) : Ω → ℝ :=
  P[(fun ω => if t ≤ |D ω| then (1 : ℝ) else 0) | m]

private theorem integrable_tail_indicator {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {D : Ω → ℝ} (hD : Measurable D) (t : ℝ) :
    Integrable (fun ω => if t ≤ |D ω| then (1 : ℝ) else 0) P := by
  have hset : MeasurableSet {ω | t ≤ |D ω|} := measurableSet_le measurable_const (by fun_prop)
  have h := (integrable_const (1 : ℝ) : Integrable (fun _ : Ω => (1 : ℝ)) P).indicator hset
  convert h using 1
  funext ω
  rw [Set.indicator_apply]
  split <;> simp_all

/-- Conditional two-sided Chernoff inequality with an optimized sub-Gaussian
parameter. The moment-generating function bound is the sole probabilistic input. -/
theorem conditionalTail_le_of_subGaussian {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {m : MeasurableSpace Ω} (_hm : m ≤ mΩ)
    {D : Ω → ℝ} (hD : @Measurable Ω ℝ mΩ _ D) {v : ℝ} (hv : 0 < v)
    (hi : ∀ lam : ℝ, Integrable (fun ω => Real.exp (lam * D ω)) P)
    (hmgf : ∀ lam : ℝ,
      P[(fun ω => Real.exp (lam * D ω)) | m] ≤ᵐ[P] fun _ => Real.exp (v * lam^2))
    (t : ℝ) (ht : 0 < t) :
    @conditionalTail Ω mΩ P m D t ≤ᵐ[P] fun _ => 2 * Real.exp (-(t^2)/(4*v)) := by
  let lam := t / (2*v)
  have hlam : 0 ≤ lam := by dsimp [lam]; positivity
  let f (ω : Ω) := Real.exp (lam * D ω)
  let g (ω : Ω) := Real.exp ((-lam) * D ω)
  let c := Real.exp (-(lam * t))
  have hc : 0 < c := Real.exp_pos _
  have hpoint : ∀ ω, (if t ≤ |D ω| then (1 : ℝ) else 0) ≤ (c • (f + g)) ω := by
    intro ω
    change (if t ≤ |D ω| then (1 : ℝ) else 0) ≤ c * (f ω + g ω)
    have hf : 0 ≤ f ω := (Real.exp_pos _).le
    have hg : 0 ≤ g ω := (Real.exp_pos _).le
    split_ifs with he
    · rw [le_abs] at he
      rcases he with he | he
      · calc
          1 = c * Real.exp (lam * t) := by dsimp [c]; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
          _ ≤ c * f ω := mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left he hlam)) hc.le
          _ ≤ _ := by gcongr; exact le_add_of_nonneg_right hg
      · calc
          1 = c * Real.exp (lam * t) := by dsimp [c]; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
          _ ≤ c * g ω := mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by rw [neg_mul, ← mul_neg]; exact mul_le_mul_of_nonneg_left he hlam)) hc.le
          _ ≤ _ := by gcongr; exact le_add_of_nonneg_left hf
    · exact mul_nonneg hc.le (add_nonneg hf hg)
  have hfint : Integrable f P := hi lam
  have hgint : Integrable g P := hi (-lam)
  have hcf := condExp_mono (m := m) (@integrable_tail_indicator Ω mΩ P _ D hD t)
    ((hfint.add hgint).smul c) (ae_of_all _ hpoint)
  have hadd := condExp_add hfint hgint m
  have hsmul := condExp_smul (μ := P) c (f+g) m
  have hopt : -(lam*t) + v*lam^2 = -(t^2)/(4*v) := by
    dsimp [lam]
    field_simp [hv.ne']
    ring
  filter_upwards [hcf, hadd, hsmul, hmgf lam, hmgf (-lam)] with ω h1 h2 h3 h4 h5
  change @conditionalTail Ω mΩ P m D t ω ≤ _ at h1
  rw [h3] at h1
  change @conditionalTail Ω mΩ P m D t ω ≤ c * P[f+g | m] ω at h1
  rw [h2] at h1
  change P[f|m] ω ≤ Real.exp (v * lam^2) at h4
  change P[g|m] ω ≤ Real.exp (v * (-lam)^2) at h5
  rw [neg_sq] at h5
  calc
    _ ≤ c * (P[f|m] ω + P[g|m] ω) := h1
    _ ≤ c * (Real.exp (v*lam^2) + Real.exp (v*lam^2)) := by gcongr
    _ = _ := by dsimp [c]; rw [← two_mul, mul_left_comm, ← Real.exp_add, hopt]

/-- Proposition 3.1 reduced to the conditional coefficient MGF bound. -/
theorem pruefer_conditionalTail_of_mgf {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {D : Ω → ℝ} (hD : @Measurable Ω ℝ mΩ _ D) {β : ℝ} (hβ : 0 < β) (j ℓ : ℕ) (hℓ : 0 < ℓ)
    (hi : ∀ lam : ℝ, Integrable (fun ω => Real.exp (lam * D ω)) P)
    (hmgf : ∀ lam : ℝ, P[(fun ω => Real.exp (lam * D ω)) | m] ≤ᵐ[P] fun _ =>
      Real.exp (2 * lam^2 * (∑ k ∈ Finset.range ℓ, (1 + β * ((j : ℝ) + k + 1))⁻¹)))
    (t : ℝ) (ht : 0 < t) : @conditionalTail Ω mΩ P m D t ≤ᵐ[P] fun _ =>
      2 * Real.exp (-(t^2)*β / (8 * Real.log (1 + β * (ℓ : ℝ) / (1 + β * (j : ℝ))))) := by
  let L := Real.log (1 + β * (ℓ : ℝ) / (1 + β * (j : ℝ)))
  have hL : 0 < L := Real.log_pos (lt_add_of_pos_right 1 (by positivity))
  let v := 2 * (L/β)
  have hv : 0 < v := mul_pos two_pos (div_pos hL hβ)
  have hmgf' (lam : ℝ) : P[(fun ω => Real.exp (lam*D ω))|m] ≤ᵐ[P]
      fun _ => Real.exp (v * lam^2) := by
    filter_upwards [hmgf lam] with ω hω
    refine hω.trans (Real.exp_le_exp.mpr ?_)
    calc
      _ ≤ 2 * lam^2 * (L/β) := mul_le_mul_of_nonneg_left
        (pruefer_harmonic_sum_le β hβ j ℓ) (by positivity)
      _ = _ := by dsimp [v]; ring
  have hh := @conditionalTail_le_of_subGaussian Ω mΩ P _ m hm D hD v hv hi hmgf' t ht
  have heq : -(t^2)/(4*v) = -(t^2)*β/(8*L) := by
    dsimp [v]
    field_simp [hL.ne', hβ.ne']
    ring
  simpa only [heq] using hh

end SineBetaMom

end
