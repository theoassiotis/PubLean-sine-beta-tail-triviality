module

public import SineBetaMom.PrueferFluctuation
public import SineBetaMom.SzegoSeed
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace SineBetaMom

/-- Gamma expression in CMN Proposition 2.5. Here a is 1 plus the
second beta parameter of the squared Verblunsky radius. -/
noncomputable def coefficientGammaTransform (a s t : ℝ) : ℂ :=
  Complex.Gamma a * Complex.Gamma ((a : ℂ) + s) /
    (Complex.Gamma ((a : ℂ) + ((s : ℂ) + Complex.I * t) / 2) *
      Complex.Gamma ((a : ℂ) + ((s : ℂ) - Complex.I * t) / 2))

/-- The mixed moment evaluation used in the proof of CMN Proposition 2.5,
restricted to the real arguments needed for the bounds. -/
def VerblunskyMixedTransform : Prop :=
  ∀ (β : ℝ), 0 < β → ∀ (j : ℕ) (s t : ℝ), 0 ≤ s →
    (∫ z, Real.exp (s * (Complex.log (1 - z)).re + t * (Complex.log (1 - z)).im)
      ∂verblunskyLaw β j) =
        (coefficientGammaTransform (1 + β * ((j : ℝ) + 1) / 2) s t).re

private theorem product_quadraticRatio_le {a s t : ℝ} (ha : 1/2 < a) (hs : 0 ≤ s)
    (n : ℕ) :
    (∏ j ∈ Finset.range n, (1 + (s^2+t^2)/4/((a+j)*(a+j+s)))) ≤
      Real.exp ((s^2+t^2)/(4*a-2)) := by
  let c := (s^2+t^2)/4
  let h (j : ℕ) := (a+(j:ℝ)-1/2)⁻¹
  have ha0 : 0 < a := by linarith
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hh (j : ℕ) : 0 < a + (j:ℝ) - 1/2 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hdiff (j : ℕ) :
      c/((a+j)*(a+j+s)) ≤ c*(h j-h (j+1)) := by
    have hx : 0 < a + (j:ℝ) := by positivity
    have hx' : 0 < a + (j:ℝ) + s := by positivity
    have hy : 0 < a + (j:ℝ) + 1/2 := by positivity
    have hEq : h j - h (j+1) = 1/((a+(j:ℝ)-1/2)*(a+j+1/2)) := by
      dsimp [h]
      push_cast
      rw [show a + ((j:ℝ)+1)-1/2 = a+(j:ℝ)+1/2 by ring]
      rw [inv_sub_inv (hh j).ne' hy.ne',
        show a+(j:ℝ)+1/2 - (a+(j:ℝ)-1/2) = 1 by ring]
    rw [hEq, mul_one_div]
    refine div_le_div_of_nonneg_left hc (mul_pos (hh j) hy) ?_
    have hsq : (a+(j:ℝ)-1/2)*(a+j+1/2) ≤ (a+j)*(a+j) := by ring_nf; linarith
    exact hsq.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hs) hx.le)
  calc
    _ ≤ ∏ j ∈ Finset.range n, Real.exp (c*(h j - h (j+1))) := by
      apply Finset.prod_le_prod₀
      · intro j _
        positivity
      · intro j _
        rw [add_comm 1]
        exact (Real.add_one_le_exp _).trans (Real.exp_le_exp.mpr (hdiff j))
    _ = Real.exp (c*(h 0-h n)) := by
      rw [← Real.exp_sum, ← Finset.mul_sum, Finset.sum_range_sub']
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hnh : 0 ≤ h n := inv_nonneg.mpr (hh n).le
      have h0 : c*h 0 = (s^2+t^2)/(4*a-2) := by
        simp only [h, c, Nat.cast_zero, add_zero]
        have ha' : a-1/2 ≠ 0 := sub_ne_zero.mpr ha.ne'
        rw [show 4*a-2 = 4*(a-1/2) by ring, div_mul_eq_div_div, div_eq_mul_inv (_/4)]
      rw [← h0]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ hnh) hc

private theorem gammaSeq_ratio_eq_product {a s t : ℝ} (ha : 1/2 < a) (hs : 0 ≤ s)
    {n : ℕ} (hn : 0 < n) :
    Complex.GammaSeq a n * Complex.GammaSeq ((a : ℂ)+s) n /
      (Complex.GammaSeq ((a : ℂ)+((s : ℂ)+Complex.I*t)/2) n *
        Complex.GammaSeq ((a : ℂ)+((s : ℂ)-Complex.I*t)/2) n) =
      ((∏ j ∈ Finset.range (n+1), (1+(s^2+t^2)/4/((a+j)*(a+j+s))) : ℝ) : ℂ) := by
  let A : ℂ := a
  let B : ℂ := A+s
  let U : ℂ := A+((s:ℂ)+Complex.I*t)/2
  let V : ℂ := A+((s:ℂ)-Complex.I*t)/2
  let P (z : ℂ) := ∏ j ∈ Finset.range (n+1), (z+j)
  let R := ∏ j ∈ Finset.range (n+1), (1+(s^2+t^2)/4/((a+j)*(a+j+s)))
  have ha0 : 0 < a := by linarith
  have hP {z : ℂ} (hz : 0 < z.re) : P z ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j _ hj => ?_
    have hj' := congrArg Complex.re hj
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hj'
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hA : 0 < A.re := ha0
  have hB : 0 < B.re := by change 0 < ((a : ℂ) + s).re; simp only [Complex.add_re, Complex.ofReal_re]; positivity
  have hU : 0 < U.re := by dsimp [U,A]; simp; positivity
  have hV : 0 < V.re := by dsimp [V,A]; simp; positivity
  have hN : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hfac : (↑(Nat.factorial n) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hPow : (n : ℂ)^A * (n : ℂ)^B = (n : ℂ)^U * (n : ℂ)^V := by
    rw [← Complex.cpow_add _ _ hN, ← Complex.cpow_add _ _ hN]
    congr 1
    dsimp [A,B,U,V]
    ring
  have hR : P U * P V = P A * P B * (R : ℂ) := by
    simp only [P, R, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hx : (a+(j:ℝ)) ≠ 0 := (by positivity : 0 < a+(j:ℝ)).ne'
    have hy : (a+(j:ℝ)+s) ≠ 0 := (by positivity : 0 < a+(j:ℝ)+s).ne'
    push_cast
    have hx' : (a:ℂ)+(j:ℂ) ≠ 0 := by exact_mod_cast hx
    have hy' : (a:ℂ)+(j:ℂ)+(s:ℂ) ≠ 0 := by exact_mod_cast hy
    dsimp [A,B,U,V]
    field_simp [hx',hy']
    ring_nf
    rw [Complex.I_sq]
    ring
  change Complex.GammaSeq A n * Complex.GammaSeq B n /
    (Complex.GammaSeq U n * Complex.GammaSeq V n) = (R : ℂ)
  change ((n:ℂ)^A * ↑(Nat.factorial n) / P A) * ((n:ℂ)^B * ↑(Nat.factorial n) / P B) /
    (((n:ℂ)^U * ↑(Nat.factorial n) / P U) * ((n:ℂ)^V * ↑(Nat.factorial n) / P V)) = _
  rw [div_mul_div_comm, div_mul_div_comm, div_div_div_comm, mul_mul_mul_comm, hPow]
  have hp : (n:ℂ)^U * (n:ℂ)^V * ↑(Nat.factorial n) * ↑(Nat.factorial n) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hN))
      (Complex.cpow_ne_zero_iff.mpr (Or.inl hN))) hfac) hfac
  rw [hR]
  field_simp [hP hA,hP hB,hp,Complex.cpow_ne_zero_iff.mpr (Or.inl hN),hfac]

/-- The positive real Euler products for the mixed Gamma transform. -/
theorem tendsto_coefficientGammaProduct {a s t : ℝ} (ha : 1/2 < a) (hs : 0 ≤ s) :
    Tendsto (fun n : ℕ => ∏ j ∈ Finset.range n, (1+(s^2+t^2)/4/((a+j)*(a+j+s))))
      atTop (𝓝 (coefficientGammaTransform a s t).re) := by
  let U : ℂ := (a : ℂ)+((s:ℂ)+Complex.I*t)/2
  let V : ℂ := (a : ℂ)+((s:ℂ)-Complex.I*t)/2
  have ha0 : 0 < a := by linarith
  have hU : 0 < U.re := by dsimp [U]; simp; positivity
  have hV : 0 < V.re := by dsimp [V]; simp; positivity
  have h := ((Complex.GammaSeq_tendsto_Gamma a).mul
    (Complex.GammaSeq_tendsto_Gamma ((a:ℂ)+s))).div
    ((Complex.GammaSeq_tendsto_Gamma U).mul (Complex.GammaSeq_tendsto_Gamma V))
    (mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos hU) (Complex.Gamma_ne_zero_of_re_pos hV))
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply ((Complex.continuous_re.tendsto _).comp h).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  change (Complex.GammaSeq a n * Complex.GammaSeq ((a:ℂ)+s) n /
    (Complex.GammaSeq U n * Complex.GammaSeq V n)).re = _
  rw [gammaSeq_ratio_eq_product ha hs hn, Complex.ofReal_re]

/-- The product comparison in CMN Proposition 2.5, using a telescoping finite bound. -/
theorem coefficientGammaTransform_re_le {a s t : ℝ} (ha : 1/2 < a) (hs : 0 ≤ s) :
    (coefficientGammaTransform a s t).re ≤ Real.exp ((s^2+t^2)/(4*a-2)) :=
  le_of_tendsto (tendsto_coefficientGammaProduct ha hs)
    (Eventually.of_forall (product_quadraticRatio_le ha hs))

theorem verblunskyImaginaryMGF_of_mixedTransform (hT : VerblunskyMixedTransform) :
    VerblunskyImaginaryMGF := by
  intro β hβ j lam
  let a := 1+β*((j:ℝ)+1)/2
  have ha : 1/2 < a := by dsimp [a]; nlinarith [mul_pos hβ (by positivity : 0 < (j:ℝ)+1)]
  convert (coefficientGammaTransform_re_le (t := -2*lam) ha (s := 0) le_rfl) using 1
  · rw [← hT β hβ j 0 (-2*lam) le_rfl]
    congr 1
    funext z
    congr 1
    ring
  · congr 1
    have hden : 1+β*((j:ℝ)+1) ≠ 0 := (by positivity : (0:ℝ) < 1+β*((j:ℝ)+1)).ne'
    rw [show 4*a-2 = 2*(1+β*((j:ℝ)+1)) by dsimp [a]; ring]
    field_simp [hden]; ring

theorem integral_verblunsky_norm_rpow_eq_of_mixedTransform (hT : VerblunskyMixedTransform)
    {β : ℝ} (hβ : 0 < β) (j : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (∫ z, ‖1-z‖ ^ r ∂verblunskyLaw β j) =
      (coefficientGammaTransform (1+β*((j:ℝ)+1)/2) r 0).re := by
  calc
    _ = ∫ z, Real.exp (r*(Complex.log (1-z)).re + 0*(Complex.log (1-z)).im)
        ∂verblunskyLaw β j := by
      apply integral_congr_ae
      filter_upwards [ae_verblunskyLaw_norm_lt_one β j] with z hz
      have hz' : ‖1-z‖ ≠ 0 := norm_ne_zero_iff.mpr fun he => by
        rw [sub_eq_zero.mp he |> Eq.symm, norm_one] at hz
        exact lt_irrefl _ hz
      rw [zero_mul, add_zero, Complex.log_re,
        Real.rpow_def_of_pos (lt_of_le_of_ne (norm_nonneg _) hz'.symm), mul_comm]
    _ = _ := hT β hβ j r 0 hr

theorem verblunskyRealMoment_of_mixedTransform (hT : VerblunskyMixedTransform) :
    VerblunskyRealMoment := by
  intro β hβ j r hr
  let a := 1+β*((j:ℝ)+1)/2
  have ha : 1/2 < a := by dsimp [a]; nlinarith [mul_pos hβ (by positivity : 0 < (j:ℝ)+1)]
  rw [integral_verblunsky_norm_rpow_eq_of_mixedTransform hT hβ j hr]
  convert coefficientGammaTransform_re_le (t := 0) ha hr using 1
  congr 1
  have hden : 1+β*((j:ℝ)+1) ≠ 0 := (by positivity : (0:ℝ) < 1+β*((j:ℝ)+1)).ne'
  rw [show 4*a-2 = 2*(1+β*((j:ℝ)+1)) by dsimp [a]; ring]
  field_simp [hden]; ring

end SineBetaMom

end
