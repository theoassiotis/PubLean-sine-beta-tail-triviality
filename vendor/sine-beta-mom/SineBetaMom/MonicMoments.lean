module

public import SineBetaMom.Szego
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators Polynomial
open Polynomial Finset

namespace SineBetaMom

/-- The two polynomial entries of the Szegő recurrence, with the same signs
as the evaluated recurrence `szegoPair`. -/
noncomputable def szegoPolynomialPair (α : ℕ → ℂ) : ℕ → ℂ[X] × ℂ[X]
  | 0 => (1, 1)
  | n+1 =>
      let (p, q) := szegoPolynomialPair α n
      (X*p - C (star (α n))*q, q - C (α n)*(X*p))

theorem szegoPolynomialPair_agree {α γ : ℕ → ℂ} {k : ℕ}
    (h : ∀ j < k, α j = γ j) : szegoPolynomialPair α k = szegoPolynomialPair γ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [szegoPolynomialPair, h k (Nat.lt_succ_self _),
      ih (fun j hj => h j (Nat.lt_succ_of_lt hj))]

theorem szegoPolynomialPair_eval (α : ℕ → ℂ) (x : ℂ) (k : ℕ) :
    (((szegoPolynomialPair α k).1).eval x, ((szegoPolynomialPair α k).2).eval x) =
      szegoPair α x k := by
  induction k with
  | zero => simp [szegoPolynomialPair, szegoPair]
  | succ k ih =>
    apply Prod.ext
    · simp only [szegoPolynomialPair, szegoPair, eval_sub, eval_mul, eval_X, eval_C]
      rw [show (szegoPair α x k).1 = ((szegoPolynomialPair α k).1).eval x from
        (congrArg Prod.fst ih).symm,
        show (szegoPair α x k).2 = ((szegoPolynomialPair α k).2).eval x from
        (congrArg Prod.snd ih).symm]
    · simp only [szegoPolynomialPair, szegoPair, eval_sub, eval_mul, eval_X, eval_C]
      rw [show (szegoPair α x k).1 = ((szegoPolynomialPair α k).1).eval x from
        (congrArg Prod.fst ih).symm,
        show (szegoPair α x k).2 = ((szegoPolynomialPair α k).2).eval x from
        (congrArg Prod.snd ih).symm]
      ring

/-- The squared Szegő norm at degree `j` for unit total mass. -/
noncomputable def szegoNormProduct (α : ℕ → ℂ) (j : ℕ) : ℝ :=
  ∏ k ∈ range j, (1 - ‖α k‖^2)

theorem szegoNormProduct_agree {α γ : ℕ → ℂ} {j : ℕ}
    (h : ∀ k < j, α k = γ k) : szegoNormProduct α j = szegoNormProduct γ j := by
  apply Finset.prod_congr rfl
  intro k hk
  rw [h k (Finset.mem_range.mp hk)]

/-- The positive moments obtained successively from the monic Szegő recurrence.
The moment of order `j+1` has top coefficient `conj α_j` times the squared
norm at degree `j`, and its lower terms involve the earlier moments only. -/
noncomputable def szegoMoment (α : ℕ → ℂ) : ℕ → ℂ
  | 0 => 1
  | j+1 => (szegoNormProduct α j : ℂ) * star (α j) -
      ∑ k : Fin j, ((szegoPolynomialPair α j).1).coeff k.val * szegoMoment α (k.val+1)
termination_by j => j
decreasing_by exact Nat.succ_lt_succ k.isLt

theorem szegoMoment_agree {α γ : ℕ → ℂ} {j : ℕ} (h : ∀ k < j, α k = γ k) :
    szegoMoment α j = szegoMoment γ j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => simp only [szegoMoment]
    | succ j =>
      have h' (k : ℕ) (hk : k < j) := h k (Nat.lt_succ_of_lt hk)
      rw [szegoMoment, szegoMoment, szegoNormProduct_agree h', h j (Nat.lt_succ_self _),
        szegoPolynomialPair_agree h']
      congr 1
      exact Finset.sum_congr rfl fun k _ => congrArg
        (((szegoPolynomialPair γ j).1).coeff k.val * ·)
        (ih (k.val+1) (Nat.succ_lt_succ k.isLt) (fun l hl => h l (hl.trans (Nat.succ_lt_succ k.isLt))))

                                                                           
                                        
theorem szegoMoment_succ_sub {α γ : ℕ → ℂ} {j : ℕ} (h : ∀ k < j, α k = γ k) :
    szegoMoment α (j+1) - szegoMoment γ (j+1) =
      (szegoNormProduct α j : ℂ) * (star (α j) - star (γ j)) := by
  rw [szegoMoment, szegoMoment, ← szegoNormProduct_agree h, ← szegoPolynomialPair_agree h]
  have hs : (∑ k : Fin j, ((szegoPolynomialPair α j).1).coeff k.val * szegoMoment α (k.val+1)) =
      (∑ k : Fin j, ((szegoPolynomialPair α j).1).coeff k.val * szegoMoment γ (k.val+1)) := by
    apply Finset.sum_congr rfl
    intro k _
    rw [szegoMoment_agree fun l hl => h l (hl.trans_le (Nat.succ_le_of_lt k.isLt))]
  rw [hs]
  ring

section Differentiability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {α : E → ℕ → ℂ}

private theorem differentiable_star_complex : Differentiable ℝ (star : ℂ → ℂ) := by
  rw [Complex.star_def]
  exact Complex.differentiable_conj

theorem differentiable_szegoPolynomialPair_coeff (hα : ∀ j, Differentiable ℝ (fun x => α x j))
    (j : ℕ) : ∀ k : ℕ,
    Differentiable ℝ (fun x => ((szegoPolynomialPair (α x) j).1).coeff k) ∧
      Differentiable ℝ (fun x => ((szegoPolynomialPair (α x) j).2).coeff k) := by
  induction j with
  | zero =>
    intro k
    exact ⟨differentiable_const _, differentiable_const _⟩
  | succ j ih =>
    intro k
    have hX : Differentiable ℝ (fun x => (X * (szegoPolynomialPair (α x) j).1).coeff k) := by
      cases k with
      | zero => simpa only [coeff_X_mul_zero] using (differentiable_const (c := (0:ℂ)))
      | succ k => simpa only [coeff_X_mul] using (ih k).1
    have hs : Differentiable ℝ (fun x => star (α x j)) :=
      differentiable_star_complex.comp (hα j)
    constructor
    · simp only [szegoPolynomialPair, coeff_sub, coeff_C_mul]
      exact hX.fun_sub (hs.fun_mul (ih k).2)
    · simp only [szegoPolynomialPair, coeff_sub, coeff_C_mul]
      exact (ih k).2.fun_sub ((hα j).fun_mul hX)

theorem differentiable_szegoNormProduct (hα : ∀ j, Differentiable ℝ (fun x => α x j)) (j : ℕ) :
    Differentiable ℝ (fun x => szegoNormProduct (α x) j) := by
  induction j with
  | zero => simp [szegoNormProduct]
  | succ j ih =>
    have hNorm : Differentiable ℝ (fun x => ‖α x j‖^2) := by
      rw [show (fun x => ‖α x j‖^2) = fun x =>
        (α x j).re * (α x j).re + (α x j).im * (α x j).im by
        funext x
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]]
      have hr : Differentiable ℝ (fun x => (α x j).re) := Complex.reCLM.differentiable.comp (hα j)
      have hi : Differentiable ℝ (fun x => (α x j).im) := Complex.imCLM.differentiable.comp (hα j)
      exact (hr.fun_mul hr).fun_add (hi.fun_mul hi)
    simpa only [szegoNormProduct, Finset.prod_range_succ] using
      ih.fun_mul ((differentiable_const 1).fun_sub hNorm)

theorem differentiable_szegoMoment (hα : ∀ j, Differentiable ℝ (fun x => α x j)) (j : ℕ) :
    Differentiable ℝ (fun x => szegoMoment (α x) j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => simpa only [szegoMoment] using (differentiable_const (c := (1 : ℂ)))
    | succ j =>
      conv => enter [2, x]; rw [szegoMoment]
      apply Differentiable.fun_sub
      · have h : Differentiable ℝ (fun x => star (α x j)) :=
          differentiable_star_complex.comp (hα j)
        exact (Complex.differentiable_ofReal.comp (differentiable_szegoNormProduct hα j)).fun_mul h
      · let F (k : Fin j) (x : E) :=
          ((szegoPolynomialPair (α x) j).1).coeff k.val * szegoMoment (α x) (k.val+1)
        have h (k : Fin j) : Differentiable ℝ (F k) :=
          ((differentiable_szegoPolynomialPair_coeff hα j k.val).1).fun_mul
            (ih (k.val+1) (Nat.succ_lt_succ k.isLt))
        change Differentiable ℝ (fun x => ∑ k, F k x)
        rw [show (fun x => ∑ k, F k x) = ∑ k, F k by
          funext x
          rw [Finset.sum_apply]]
        exact Differentiable.sum fun k _ => h k

end Differentiability

end SineBetaMom

end
