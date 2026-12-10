module

public import SineBetaMom.PhaseEulerUniform
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Basic

@[expose] public section

open Filter
open scoped Topology

namespace SineBetaTailTriviality

open SineBetaMom

/-- Discrete variance accumulation for the centered Euler error. The recurrence
has no spectral parameter, so any uniform constants give a uniform bound. -/
theorem eulerVariance_recurrence_bound {C h : ℝ} (hC : 0 ≤ C) (hh : 0 ≤ h)
    {E : ℕ → ℝ} (hZero : E 0 ≤ 0) (n : ℕ)
    (hRec : ∀ i, i < n → E (i+1) ≤ (1+4*h)*E i+4*C*h^2) :
    E n ≤ (n : ℝ)*(1+4*h)^n*4*C*h^2 := by
  let A := 1+4*h
  let B := 4*C*h^2
  have hA : 1 ≤ A := by dsimp [A]; linarith
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hAll : ∀ i, i ≤ n → E i ≤ (i : ℝ)*A^i*B := by
    intro i
    induction i with
    | zero => intro _; simpa using hZero
    | succ i ih =>
      intro hi
      have hPrev := ih (Nat.le_trans (Nat.le_succ i) hi)
      have hPow : 1 ≤ A^(i+1) := one_le_pow₀ hA
      calc
        E (i+1) ≤ A*E i+B := hRec i (Nat.lt_of_succ_le hi)
        _ ≤ A*((i : ℝ)*A^i*B)+B := add_le_add (mul_le_mul_of_nonneg_left hPrev hA0) le_rfl
        _ ≤ A*((i : ℝ)*A^i*B)+A^(i+1)*B := add_le_add le_rfl
          (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hPow hB)
        _ = ((i+1 : ℕ) : ℝ)*A^(i+1)*B := by rw [Nat.cast_add, Nat.cast_one, pow_succ]; ring
  simpa [A, B, mul_assoc] using hAll n le_rfl

/-- A deterministic upper envelope for n centered Euler-error steps on an
interval of length T. The zero-cell envelope is defined and equals zero. -/
noncomputable def eulerVarianceEnvelope (C T : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ)*(1+4*(T/(n : ℝ)))^n*4*C*(T/(n : ℝ))^2

theorem eulerVarianceEnvelope_nonneg {C T : ℝ} (hC : 0 ≤ C) (hT : 0 ≤ T) (n : ℕ) :
    0 ≤ eulerVarianceEnvelope C T n := by
  unfold eulerVarianceEnvelope
  positivity

/-- The discrete amplification is bounded by the exact exponential envelope. -/
theorem eulerVariance_amplification_le_exp {T : ℝ} (hT : 0 ≤ T) (n : ℕ) :
    (1+4*(T/(n : ℝ)))^n ≤ Real.exp (4*T) := by
  have h := Real.one_sub_div_pow_le_exp_neg (n := n) (t := -4*T)
    (by have := Nat.cast_nonneg (α := ℝ) n; nlinarith)
  convert h using 1 <;> congr 1 <;> ring

/-- The variance envelope is O(1/n), with an explicit constant. -/
theorem eulerVarianceEnvelope_le_inv {C T : ℝ} (hC : 0 ≤ C) (hT : 0 ≤ T) (n : ℕ) :
    eulerVarianceEnvelope C T n ≤ (4*C*T^2*Real.exp (4*T))/(n : ℝ) := by
  by_cases hn : n=0
  · subst n; simp [eulerVarianceEnvelope]
  · have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hPow := eulerVariance_amplification_le_exp hT n
    unfold eulerVarianceEnvelope
    calc
      _ ≤ (n : ℝ)*Real.exp (4*T)*4*C*(T/(n : ℝ))^2 := by
        gcongr
      _ = _ := by field_simp

theorem tendsto_eulerVarianceEnvelope {C T : ℝ} (hC : 0 ≤ C) (hT : 0 ≤ T) :
    Tendsto (eulerVarianceEnvelope C T) atTop (𝓝 0) :=
  squeeze_zero (eulerVarianceEnvelope_nonneg hC hT) (eulerVarianceEnvelope_le_inv hC hT)
    (tendsto_const_div_atTop_nhds_zero_nat _)

                                                                 
theorem eulerVariance_terminal_le_envelope {C a b : ℝ} (hC : 0 ≤ C) (hab : a ≤ b)
    {E : ℕ → ℝ} (hZero : E 0 ≤ 0) (n : ℕ)
    (hRec : ∀ i, i < n → E (i+1) ≤
      (1+4*((b-a)/(n : ℝ)))*E i+4*C*((b-a)/(n : ℝ))^2) :
    E n ≤ eulerVarianceEnvelope C (b-a) n :=
  eulerVariance_recurrence_bound hC (div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg n)) hZero n hRec

/-- Uniform in every external parameter, the terminal errors converge to zero
once the same centered recurrence and local-error constant hold. -/
theorem tendstoUniformly_eulerVariance_terminal
    {ι : Type*} {C a b : ℝ} (hC : 0 ≤ C) (hab : a ≤ b)
    (E : ι → ℕ → ℕ → ℝ)
    (hNonneg : ∀ r n, 0 ≤ E r n n) (hZero : ∀ r n, E r n 0 ≤ 0)
    (hRec : ∀ r n i, i < n → E r n (i+1) ≤
      (1+4*((b-a)/(n : ℝ)))*E r n i+4*C*((b-a)/(n : ℝ))^2) :
    TendstoUniformly (fun n r => E r n n) (fun _ => 0) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hSmall := (tendsto_eulerVarianceEnvelope hC (sub_nonneg.mpr hab)).eventually
    (gt_mem_nhds hε)
  filter_upwards [hSmall] with n hn
  intro r
  have hBound := eulerVariance_terminal_le_envelope hC hab (hZero r n) n (hRec r n)
  simpa only [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (hNonneg r n)] using hBound.trans_lt hn

/-- The same envelope controls every prefix of an n-cell mesh. -/
theorem eulerVariance_prefix_le_envelope {C a b : ℝ} (hC : 0 ≤ C) (hab : a ≤ b)
    {E : ℕ → ℝ} (hZero : E 0 ≤ 0) {n i : ℕ} (hi : i ≤ n)
    (hRec : ∀ j, j < n → E (j+1) ≤
      (1+4*((b-a)/(n : ℝ)))*E j+4*C*((b-a)/(n : ℝ))^2) :
    E i ≤ eulerVarianceEnvelope C (b-a) n := by
  let h := (b-a)/(n : ℝ)
  have hh : 0 ≤ h := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg n)
  have hA : 1 ≤ 1+4*h := by linarith
  have hA0 : 0 ≤ 1+4*h := zero_le_one.trans hA
  have hFirst := eulerVariance_recurrence_bound hC hh hZero i
    (fun j hj => hRec j (hj.trans_le hi))
  have hPow : (1+4*h)^i ≤ (1+4*h)^n := pow_le_pow_right₀ hA hi
  have hProd : (i : ℝ)*(1+4*h)^i ≤ (n : ℝ)*(1+4*h)^n :=
    mul_le_mul (Nat.cast_le.mpr hi) hPow (pow_nonneg hA0 _) (Nat.cast_nonneg _)
  have hB : 0 ≤ 4*C*h^2 := by positivity
  have hLast := mul_le_mul_of_nonneg_right hProd hB
  exact hFirst.trans (by simpa only [eulerVarianceEnvelope, h, mul_assoc] using hLast)

/-- A recurrence expressed with the actual native grid increments reduces
exactly to the constant-step numerical bound. -/
theorem eulerVariance_terminal_le_envelope_of_grid_steps
    {C a b : ℝ} (hC : 0 ≤ C) (hab : a ≤ b)
    {E : ℕ → ℝ} (hZero : E 0 ≤ 0) (n : ℕ)
    (hRec : ∀ i, i < n → E (i+1) ≤
      (1+4*(phaseEulerUniformGrid a b n (i+1)-phaseEulerUniformGrid a b n i))*E i+
        4*C*(phaseEulerUniformGrid a b n (i+1)-phaseEulerUniformGrid a b n i)^2) :
    E n ≤ eulerVarianceEnvelope C (b-a) n := by
  apply eulerVariance_terminal_le_envelope hC hab hZero n
  intro i hi
  simpa only [phaseEulerUniformGrid_step] using hRec i hi

/-- Uniform terminal convergence for recurrences written on the exact native
Euler grid, without a time-step identification hypothesis. -/
theorem tendstoUniformly_eulerVariance_terminal_of_grid_steps
    {ι : Type*} {C a b : ℝ} (hC : 0 ≤ C) (hab : a ≤ b)
    (E : ι → ℕ → ℕ → ℝ)
    (hNonneg : ∀ r n, 0 ≤ E r n n) (hZero : ∀ r n, E r n 0 ≤ 0)
    (hRec : ∀ r n i, i < n → E r n (i+1) ≤
      (1+4*(phaseEulerUniformGrid a b n (i+1)-phaseEulerUniformGrid a b n i))*E r n i+
        4*C*(phaseEulerUniformGrid a b n (i+1)-phaseEulerUniformGrid a b n i)^2) :
    TendstoUniformly (fun n r => E r n n) (fun _ => 0) atTop := by
  apply tendstoUniformly_eulerVariance_terminal hC hab E hNonneg hZero
  intro r n i hi
  simpa only [phaseEulerUniformGrid_step] using hRec r n i hi

end SineBetaTailTriviality

end
