module

public import SineBetaMom.SecularGenusOne
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators

namespace SineBetaMom

/-- The genus-one factor parametrized by a reciprocal eigenvalue. Zero
reciprocals are allowed for padding an indexed spectrum. -/
noncomputable def reciprocalGenusOneFactor (r : ℝ) (z : ℂ) : ℂ :=
  (1 - z * (r : ℂ)) * Complex.exp (z * (r : ℂ))

theorem reciprocalGenusOneFactor_inv_eq_genusOneFactor (x : ℝ) (z : ℂ) :
    reciprocalGenusOneFactor x⁻¹ z = genusOneFactor x z := by
  simp only [reciprocalGenusOneFactor, genusOneFactor, Complex.ofReal_inv, div_eq_mul_inv]

theorem norm_primaryFactor_le_exp_sq_half (w : ℂ) :
    ‖(1 - w) * Complex.exp w‖ ≤ Real.exp (‖w‖^2 / 2) := by
  have hS : ‖1-w‖^2 = 1 - 2*w.re + ‖w‖^2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
      Complex.one_im, zero_sub]
    ring
  have hExp (a : ℝ) : (Real.exp a)^2 = Real.exp (2*a) := by
    rw [pow_two, ← Real.exp_add, two_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (Real.exp_nonneg _)).mp
  rw [norm_mul, mul_pow, Complex.norm_exp, hS, hExp, hExp]
  have h : 1 - 2*w.re + ‖w‖^2 ≤ Real.exp (‖w‖^2 - 2*w.re) := by
    convert Real.add_one_le_exp (‖w‖^2 - 2*w.re) using 1
    ring
  calc
    _ ≤ Real.exp (‖w‖^2 - 2*w.re) * Real.exp (2*w.re) :=
      mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem norm_primaryFactor_sub_one_le {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖(1 - w) * Complex.exp w - 1‖ ≤ 3 * ‖w‖ ^ 2 := by
  have h := Complex.norm_exp_sub_one_sub_id_le hw
  have he := Complex.norm_exp_sub_one_le hw
  have hEq : (1 - w) * Complex.exp w - 1 =
      (Complex.exp w - 1 - w) - w * (Complex.exp w - 1) := by ring
  rw [hEq]
  calc
    _ ≤ ‖Complex.exp w - 1 - w‖ + ‖w * (Complex.exp w - 1)‖ := norm_sub_le _ _
    _ ≤ ‖w‖^2 + ‖w‖ * (2*‖w‖) := by
      rw [norm_mul]
      exact add_le_add h (mul_le_mul_of_nonneg_left he (norm_nonneg _))
    _ = _ := by ring

/-- On bounded arguments, the first-order terms cancel in the difference of
two primary factors. The estimate only requires their difference to have
norm at most one. -/
theorem norm_primaryFactor_sub_le {a b : ℂ} {M : ℝ} (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M)
    (hΔ : ‖a-b‖ ≤ 1) :
    ‖(1-a) * Complex.exp a - (1-b) * Complex.exp b‖ ≤
      (Real.exp M * (2+M)) * ((‖a‖+‖b‖) * ‖a-b‖) := by
  let d := a-b
  have hB : 0 ≤ M := (norm_nonneg a).trans ha
  have hExp : Complex.exp a = Complex.exp b * Complex.exp d := by
    rw [← Complex.exp_add]
    congr 1
    dsimp [d]
    ring
  have hEq : (1-a) * Complex.exp a - (1-b) * Complex.exp b =
      Complex.exp b * ((1-a) * (Complex.exp d - 1 - d) - a*d) := by
    rw [hExp]
    dsimp [d]
    ring
  have hSmall : ‖Complex.exp d - 1 - d‖ ≤ ‖d‖^2 :=
    Complex.norm_exp_sub_one_sub_id_le hΔ
  have hOne : ‖1-a‖ ≤ 1+M := (norm_sub_le _ _).trans (by simpa using add_le_add_left ha 1)
  have hDist : ‖d‖ ≤ ‖a‖+‖b‖ := norm_sub_le _ _
  have hInside : ‖(1-a) * (Complex.exp d - 1 - d) - a*d‖ ≤
      (2+M) * ((‖a‖+‖b‖) * ‖d‖) := by
    calc
      _ ≤ ‖(1-a) * (Complex.exp d - 1 - d)‖ + ‖a*d‖ := norm_sub_le _ _
      _ ≤ (1+M)*‖d‖^2 + ‖a‖*‖d‖ := by
        rw [norm_mul, norm_mul]
        exact add_le_add
          (mul_le_mul hOne hSmall (norm_nonneg _) (by positivity)) le_rfl
      _ ≤ (1+M)*((‖a‖+‖b‖)*‖d‖) + (‖a‖+‖b‖)*‖d‖ := by
        rw [pow_two]
        gcongr
        exact le_add_of_nonneg_right (norm_nonneg _)
      _ = _ := by ring
  rw [hEq, norm_mul]
  calc
    _ ≤ Real.exp M * ((2+M) * ((‖a‖+‖b‖) * ‖d‖)) :=
      mul_le_mul ((Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr hb))
        hInside (norm_nonneg _) (Real.exp_nonneg _)
    _ = _ := by ring

/-- A product-difference estimate that remains valid at zero factors. -/
theorem norm_finsetProd_sub_finsetProd_le_exp_sum_mul_sum {ι : Type*}
    (s : Finset ι) (f g : ι → ℂ) (c : ι → ℝ)
    (hc : ∀ i ∈ s, 0 ≤ c i) (hf : ∀ i ∈ s, ‖f i‖ ≤ Real.exp (c i))
    (hg : ∀ i ∈ s, ‖g i‖ ≤ Real.exp (c i)) :
    ‖(∏ i ∈ s, f i) - (∏ i ∈ s, g i)‖ ≤
      Real.exp (∑ i ∈ s, c i) * ∑ i ∈ s, ‖f i - g i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      have hiMem := Finset.mem_insert_self i s
      have hci : 0 ≤ c i := hc i hiMem
      have hfi := hf i hiMem
      have hgi (j : ι) (hj : j ∈ s) := hg j (Finset.mem_insert_of_mem hj)
      have hRest := ih (fun j hj => hc j (Finset.mem_insert_of_mem hj))
        (fun j hj => hf j (Finset.mem_insert_of_mem hj)) hgi
      let E := Real.exp (∑ j ∈ s, c j)
      let S := ∑ j ∈ s, ‖f j - g j‖
      have hG : ‖∏ j ∈ s, g j‖ ≤ E := by
        refine (Finset.norm_prod_le _ _).trans ?_
        change (∏ j ∈ s, ‖g j‖) ≤ Real.exp (∑ j ∈ s, c j)
        rw [Real.exp_sum]
        exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hgi
      have hExp : 1 ≤ Real.exp (c i) := by
        simpa only [Real.exp_zero] using (Real.exp_le_exp.mpr hci)
      rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi, Finset.sum_insert hi,
        Real.exp_add,
        show f i * (∏ j ∈ s, f j) - g i * (∏ j ∈ s, g j) =
          f i * ((∏ j ∈ s, f j) - (∏ j ∈ s, g j)) +
            (f i-g i) * (∏ j ∈ s, g j) by ring]
      calc
        _ ≤ ‖f i * ((∏ j ∈ s, f j) - (∏ j ∈ s, g j))‖ +
            ‖(f i-g i) * (∏ j ∈ s, g j)‖ := norm_add_le _ _
        _ ≤ Real.exp (c i)*(E*S) + ‖f i-g i‖*E := by
          rw [norm_mul, norm_mul]
          exact add_le_add (mul_le_mul hfi hRest (norm_nonneg _) (Real.exp_nonneg _))
            (mul_le_mul_of_nonneg_left hG (norm_nonneg _))
        _ ≤ Real.exp (c i)*(E*S) + Real.exp (c i)*(‖f i-g i‖*E) :=
          add_le_add le_rfl (le_mul_of_one_le_left
            (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)) hExp)
        _ = _ := by dsimp [E, S]; ring

end SineBetaMom

end
