module

public import SineBetaTailTriviality.TupleTransport
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SineBetaTailTriviality

/-- The finite labelled Gibbs weight is positive at every collision-free tuple with positive
one-body weights, including the empty tuple. -/
theorem labelledGibbsWeight_pos_of_injective {n : ℕ} (β : ℝ) {ω : ℝ → ℝ}
    {x : Fin n → ℝ} (hx : Function.Injective x) (hω : ∀ i, 0 < ω (x i)) :
    0 < labelledGibbsWeight β ω x := by
  unfold labelledGibbsWeight
  rw [ENNReal.ofReal_pos]
  apply mul_pos
  · apply Finset.prod_pos
    intro i _
    apply Finset.prod_pos
    intro j _
    split_ifs with hij
    · exact Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr (hx.ne hij.ne))) β
    · exact zero_lt_one
  · exact Finset.prod_pos fun i _ => hω i

theorem labelledGibbsWeight_lt_top {n : ℕ} (β : ℝ) (ω : ℝ → ℝ) (x : Fin n → ℝ) :
    labelledGibbsWeight β ω x < ∞ := ENNReal.ofReal_lt_top

/-- Logarithm of the finite labelled Gibbs density before normalization. -/
theorem log_labelledGibbsWeight {n : ℕ} (β : ℝ) {ω : ℝ → ℝ}
    {x : Fin n → ℝ} (hx : Function.Injective x) (hω : ∀ i, 0 < ω (x i)) :
    Real.log (labelledGibbsWeight β ω x).toReal =
      β * (∑ i, ∑ j, if i < j then Real.log |x i - x j| else 0) +
        ∑ i, Real.log (ω (x i)) := by
  have hp (i j : Fin n) : 0 < (if i < j then |x i - x j| ^ β else 1) := by
    split_ifs with hij
    · exact Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr (hx.ne hij.ne))) β
    · exact zero_lt_one
  have hprod : 0 < ∏ i : Fin n, ∏ j : Fin n, if i < j then |x i - x j| ^ β else 1 :=
    Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => hp i j
  have hwprod : 0 < ∏ i : Fin n, ω (x i) := Finset.prod_pos fun i _ => hω i
  unfold labelledGibbsWeight
  rw [ENNReal.toReal_ofReal (mul_pos hprod hwprod).le, Real.log_mul hprod.ne' hwprod.ne',
    Real.log_prod (fun i _ => (hω i).ne')]
  congr 1
  rw [Real.log_prod (fun i _ => (Finset.prod_pos fun j _ => hp i j).ne'), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.log_prod (fun j _ => (hp i j).ne'), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs with hij
  · exact Real.log_rpow (abs_pos.mpr (sub_ne_zero.mpr (hx.ne hij.ne))) β
  · simp

/-- Logarithm of the positive coordinate Jacobian. -/
theorem log_tupleJacobian {n : ℕ} {d : ℝ → ℝ} (x : Fin n → ℝ)
    (hd : ∀ i, 0 < d (x i)) :
    Real.log (tupleJacobian d x).toReal = ∑ i, Real.log (d (x i)) := by
  simp only [tupleJacobian, ENNReal.toReal_prod,
    abs_of_pos (hd _), ENNReal.toReal_ofReal (hd _).le]
  exact Real.log_prod (fun i _ => (hd i).ne')

/-- Pointwise positivity and finiteness of a normalized finite labelled density. -/
theorem scaled_labelledGibbsWeight_pos_lt_top {n : ℕ} (β : ℝ) {ω : ℝ → ℝ}
    {x : Fin n → ℝ} (hx : Function.Injective x) (hω : ∀ i, 0 < ω (x i))
    {c : ℝ≥0∞} (hc : 0 < c) (hctop : c < ∞) :
    0 < c * labelledGibbsWeight β ω x ∧ c * labelledGibbsWeight β ω x < ∞ := by
  exact ⟨ENNReal.mul_pos hc.ne' (labelledGibbsWeight_pos_of_injective β hx hω).ne',
    ENNReal.mul_lt_top hctop (labelledGibbsWeight_lt_top β ω x)⟩

/-- The finite-tuple logarithmic density ratio in v1 equation (12). The common normalizing
constant cancels exactly, and all sums are valid in the empty sector. -/
theorem log_sector_density_ratio {n : ℕ} (β : ℝ) {ω d : ℝ → ℝ}
    {x y : Fin n → ℝ} (hx : Function.Injective x) (hy : Function.Injective y)
    (hωx : ∀ i, 0 < ω (x i)) (hωy : ∀ i, 0 < ω (y i))
    (hd : ∀ i, 0 < d (x i)) {c : ℝ≥0∞} (hc : 0 < c) (hctop : c < ∞) :
    Real.log (((c * labelledGibbsWeight β ω x / tupleJacobian d x) /
      (c * labelledGibbsWeight β ω y)).toReal) =
      -(∑ i, Real.log (d (x i))) +
        β * (∑ i, ∑ j, if i < j then Real.log (|x i - x j| / |y i - y j|) else 0) +
        ∑ i, Real.log (ω (x i) / ω (y i)) := by
  have hcx : 0 < (c * labelledGibbsWeight β ω x).toReal :=
    ENNReal.toReal_pos (scaled_labelledGibbsWeight_pos_lt_top β hx hωx hc hctop).1.ne'
      (scaled_labelledGibbsWeight_pos_lt_top β hx hωx hc hctop).2.ne
  have hcy : 0 < (c * labelledGibbsWeight β ω y).toReal :=
    ENNReal.toReal_pos (scaled_labelledGibbsWeight_pos_lt_top β hy hωy hc hctop).1.ne'
      (scaled_labelledGibbsWeight_pos_lt_top β hy hωy hc hctop).2.ne
  have hj : 0 < (tupleJacobian d x).toReal := by
    simp only [tupleJacobian, ENNReal.toReal_prod,
      ENNReal.toReal_ofReal (abs_nonneg _)]
    exact Finset.prod_pos fun i _ => abs_pos.mpr (hd i).ne'
  have hcReal : 0 < c.toReal := ENNReal.toReal_pos hc.ne' hctop.ne
  have hwx : 0 < (labelledGibbsWeight β ω x).toReal :=
    ENNReal.toReal_pos (labelledGibbsWeight_pos_of_injective β hx hωx).ne'
      (labelledGibbsWeight_lt_top β ω x).ne
  have hwy : 0 < (labelledGibbsWeight β ω y).toReal :=
    ENNReal.toReal_pos (labelledGibbsWeight_pos_of_injective β hy hωy).ne'
      (labelledGibbsWeight_lt_top β ω y).ne
  simp only [ENNReal.toReal_div]
  rw [Real.log_div (div_pos hcx hj).ne' hcy.ne', Real.log_div hcx.ne' hj.ne']
  simp only [ENNReal.toReal_mul]
  rw [Real.log_mul hcReal.ne' hwx.ne', Real.log_mul hcReal.ne' hwy.ne',
    log_labelledGibbsWeight β hx hωx, log_labelledGibbsWeight β hy hωy,
    log_tupleJacobian x hd]
  have hp : (∑ i, ∑ j, if i < j then Real.log (|x i - x j| / |y i - y j|) else 0) =
      (∑ i, ∑ j, if i < j then Real.log |x i - x j| else 0) -
      (∑ i, ∑ j, if i < j then Real.log |y i - y j| else 0) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs with hij
    · exact Real.log_div (abs_pos.mpr (sub_ne_zero.mpr (hx.ne hij.ne))).ne'
        (abs_pos.mpr (sub_ne_zero.mpr (hy.ne hij.ne))).ne'
    · simp
  have hw : (∑ i, Real.log (ω (x i) / ω (y i))) =
      (∑ i, Real.log (ω (x i))) - ∑ i, Real.log (ω (y i)) := by
    simp_rw [Real.log_div (hωx _).ne' (hωy _).ne', Finset.sum_sub_distrib]
  rw [hp, hw]
  ring

end SineBetaTailTriviality
end
