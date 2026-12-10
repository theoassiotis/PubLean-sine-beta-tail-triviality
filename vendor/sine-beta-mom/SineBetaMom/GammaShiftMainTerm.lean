module

public import SineBetaMom.OnePointAsymptotic
public import SineBetaMom.SpecialYAnalytic
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter
open scoped BigOperators Topology

namespace SineBetaMom

private theorem cast_harmonic (n : ℕ) :
    (harmonic n : ℝ) = ∑ j ∈ Finset.range n, 1 / ((j : ℝ)+1) := by
  simp [harmonic, Rat.cast_sum, one_div]

private theorem log_add_shift {u : ℝ} (hu : -1 < u) (j : ℕ) :
    Real.log (1+u+(j:ℝ)) =
      Real.log ((j:ℝ)+1) + Real.log (1+u/((j:ℝ)+1)) := by
  have hj : 0 < (j:ℝ)+1 := by positivity
  have hp : 0 < (j:ℝ)+1+u := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hq : 0 < 1+u/((j:ℝ)+1) := by
    rw [show 1+u/((j:ℝ)+1) = (((j:ℝ)+1)+u)/((j:ℝ)+1) by field_simp]
    exact div_pos hp hj
  rw [← Real.log_mul hj.ne' hq.ne']
  congr 1
  field_simp
  ring

theorem tendsto_logGamma_shift_sum {u : ℝ} (hu : -1 < u) :
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n,
      (u/((j:ℝ)+1)-Real.log (1+u/((j:ℝ)+1)))) atTop
      (𝓝 (Real.log (Real.Gamma (1+u)) + u*Real.eulerMascheroniConstant)) := by
  have hu' : 0 < 1+u := by linarith
  have hG := Real.BohrMollerup.tendsto_log_gamma hu'
  have hH := Real.tendsto_harmonic_sub_log.const_mul u
  have hR : Tendsto (fun n : ℕ => Real.log (1+(1+u)/(n:ℝ))) atTop (𝓝 0) := by
    have hi := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have hF := (hi.const_mul (1+u)).const_add (1 : ℝ)
    simp only [mul_zero, add_zero] at hF
    simpa only [div_eq_mul_inv, Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hF
  have hT := (hG.add hH).add hR
  rw [add_zero] at hT
  apply hT.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hnr : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < 1+u+(n:ℝ) := by linarith
  have hl : Real.log (1+u+(n:ℝ)) =
      Real.log (n:ℝ) + Real.log (1+(1+u)/(n:ℝ)) := by
    have hq : 0 < 1+(1+u)/(n:ℝ) := by positivity
    rw [← Real.log_mul hnr.ne' hq.ne']
    congr 1
    field_simp
    ring
  simp_rw [Real.BohrMollerup.logGammaSeq, Finset.sum_range_succ (n := n), hl,
    Finset.sum_sub_distrib, add_div, cast_harmonic]
  rw [show (∑ j ∈ Finset.range n, Real.log (1+u+(j:ℝ))) =
      Real.log (Nat.factorial n) + ∑ j ∈ Finset.range n, Real.log (1+u/((j:ℝ)+1)) by
    simp_rw [log_add_shift hu, Finset.sum_add_distrib, Real.sum_log_add_one_eq_log_factorial]]
  simp_rw [div_eq_mul_inv, ← Finset.mul_sum]
  ring

private theorem tendsto_log_factorial_centered :
    Tendsto (fun n : ℕ =>
      Real.log (Nat.factorial n) - ((n:ℝ)+1/2)*Real.log (n:ℝ) + n) atTop
      (𝓝 (Real.log (2*Real.pi)/2)) := by
  have h := (Real.continuousAt_log (Real.sqrt_pos_of_pos Real.pi_pos).ne').tendsto.comp
    Stirling.tendsto_stirlingSeq_sqrt_pi
  rw [Real.log_sqrt Real.pi_pos.le] at h
  rw [Real.log_mul two_ne_zero Real.pi_ne_zero]
  have h' := h.const_add (Real.log 2 / 2)
  convert h'.congr' ?_ using 1
  · congr 1
    ring
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hnr : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
    change Real.log 2 / 2 + Real.log (Stirling.stirlingSeq n) = _
    rw [Stirling.log_stirlingSeq_formula, Real.log_mul two_ne_zero hnr.ne',
      Real.log_div hnr.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring

noncomputable def stirlingMain (x : ℝ) : ℝ :=
  (x-1/2)*Real.log x-x

noncomputable def gammaShiftStirling (β z : ℝ) (n : ℕ) : ℝ :=
  (∑ j ∈ Finset.range n, (stirlingMain (β/2*((j:ℝ)+1)+z) -
    stirlingMain (β/2*((j:ℝ)+1)))) - z*gammaShiftLinearTerm β n - z^2/β*Real.log (n:ℝ)

/-- The fixed-real-shift main term in DHR Theorem 5.1. The Barnes and Gamma
terms follow by subtracting the leading summands and using their convergent
real series. -/
theorem tendsto_gammaShiftStirling {β z : ℝ} (hβ : 0 < β) (hz : -β/2 < z) :
    Tendsto (gammaShiftStirling β z) atTop
      (𝓝 (β/2*logBarnesGOneAdd (2*z/β) -
        (z-1/2)*Real.log (Real.Gamma (1+2*z/β)) + z^2/β+z/2)) := by
  let a := β/2
  let u := z/a
  let b := z-1/2
  let c := b*u-a*u^2/2
  let L (j : ℕ) := Real.log (1+u/((j:ℝ)+1))
  let B (j : ℕ) := ((j:ℝ)+1)*L j-u+u^2/(2*((j:ℝ)+1))
  let T (j : ℕ) := u/((j:ℝ)+1)-L j
  have ha : 0 < a := by dsimp [a]; positivity
  have hz' : -a < z := by dsimp [a]; linarith
  have hu : -1 < u := by dsimp [u]; rw [lt_div_iff₀ ha]; linarith
  have hzu : a*u=z := by dsimp [u]; field_simp
  have hC : c = z^2/β-z/β := by dsimp [a,b,c,u]; field_simp; ring
  have hB := (summable_logBarnesGOneAdd_terms u).hasSum.tendsto_sum_nat
  have hT := tendsto_logGamma_shift_sum hu
  have hF := tendsto_log_factorial_centered
  have hH := Real.tendsto_harmonic_sub_log
  have h := ((hF.const_mul z).add (hB.const_mul a)).sub (hT.const_mul b) |>.add (hH.const_mul c)
  convert h.congr' ?_ using 1
  · congr 1
    unfold logBarnesGOneAdd
    have huβ : u=2*z/β := by dsimp [u,a]; ring
    rw [← huβ]
    change a*(u/2*Real.log (2*Real.pi) -
      ((1+Real.eulerMascheroniConstant)*u^2+u)/2 + (∑' j, B j)) -
      b*Real.log (Real.Gamma (1+u)) + z^2/β+z/2 = _
    have hSquare : z^2/β=a*u^2/2 := by
      rw [← hzu, show β = 2*a by dsimp [a]; ring]
      field_simp
    rw [hSquare, ← hzu]
    dsimp [c]
    ring
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
    have hterm (j : ℕ) :
        stirlingMain (a*((j:ℝ)+1)+z) - stirlingMain (a*((j:ℝ)+1)) =
          z*(Real.log a+Real.log ((j:ℝ)+1)) + a*B j - b*T j + c/((j:ℝ)+1) := by
      let k := (j:ℝ)+1
      have hk : 0 < k := by dsimp [k]; positivity
      have hq : 0 < 1+u/k := by
        rw [show 1+u/k = (k+u)/k by field_simp]
        apply div_pos _ hk
        dsimp [k]
        linarith [Nat.cast_nonneg (α := ℝ) j]
      have hp : a*k+z = a*k*(1+u/k) := by rw [← hzu]; field_simp
      have hl : Real.log (a*k+z) = Real.log (a*k) + L j := by
        rw [hp, Real.log_mul (mul_pos ha hk).ne' hq.ne']
      change stirlingMain (a*k+z) - stirlingMain (a*k) = _
      unfold stirlingMain
      rw [hl, Real.log_mul ha.ne' hk.ne']
      dsimp [B,T,c,b,L]
      rw [← hzu]
      dsimp [k]
      field_simp
      ring
    unfold gammaShiftStirling gammaShiftLinearTerm
    change z*(Real.log (Nat.factorial n)-((n:ℝ)+1/2)*Real.log (n:ℝ)+n) +
      a*(∑ j ∈ Finset.range n, B j) - b*(∑ j ∈ Finset.range n, T j) +
      c*((harmonic n:ℝ)-Real.log (n:ℝ)) =
      (∑ j ∈ Finset.range n, (stirlingMain (a*((j:ℝ)+1)+z) -
      stirlingMain (a*((j:ℝ)+1)))) - z*((1/2-1/β)*Real.log (n:ℝ) +
      (n:ℝ)*Real.log (a*(n:ℝ)) - n) - z^2/β*Real.log (n:ℝ)
    simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, Real.sum_log_add_one_eq_log_factorial]
    rw [Real.log_mul ha.ne' hn'.ne', cast_harmonic]
    simp only [div_eq_mul_inv, ← Finset.mul_sum, one_mul]
    rw [hC]
    ring

end SineBetaMom

end
