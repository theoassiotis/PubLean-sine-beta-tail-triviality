module

public import SineBetaMom.SpectralWeightTilt
public import SineBetaMom.DysonBridge
public import SineBetaMom.VerblunskyDiskLaw
public import Mathlib.Probability.Distributions.Gamma
import SineBetaMom.FiniteCorrelation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal

namespace SineBetaMom

/-- The ambient coefficient coordinates are total mass, disk parameters
in their descending order, and the terminal radian phase. -/
abbrev SpectralGammaTarget (n : ℕ) := ℝ × ((Fin n → ℂ) × ℝ)

/-- Disk shape for the j-th descending-order Verblunsky coordinate. -/
noncomputable def spectralGammaDiskShape (β : ℝ) {n : ℕ} (j : Fin n) : ℝ :=
  β / 2 * ((n - j.val : ℕ) : ℝ)

theorem spectralGammaDiskShape_pos {β : ℝ} (hβ : 0 < β) {n : ℕ} (j : Fin n) :
    0 < spectralGammaDiskShape β j :=
  mul_pos (half_pos hβ) (Nat.cast_pos.mpr (Nat.sub_pos_of_lt j.isLt))

/-- Each residual is strictly positive on the open disk. -/
noncomputable def spectralGammaResidual {n : ℕ} (α : Fin n → ℂ) (j : Fin n) : ℝ :=
  1 - ‖α j‖ ^ 2

theorem spectralGammaResidual_pos {n : ℕ} {α : Fin n → ℂ} (hα : ∀ j, ‖α j‖ < 1)
    (j : Fin n) : 0 < spectralGammaResidual α j := by
  unfold spectralGammaResidual
  nlinarith [norm_nonneg (α j), hα j, mul_pos (sub_pos.mpr (hα j)) (show 0 < 1 + ‖α j‖ by positivity)]

/-- Density on the ordered angular chamber and positive, unconstrained
raw masses. The factorial is the number of angle orderings. -/
noncomputable def spectralGammaSourceDensity (β : ℝ) {n : ℕ}
    (θ : Angles (n + 1)) (w : Fin (n + 1) → ℝ) : ℝ :=
  (Nat.factorial (n + 1) : ℝ) / circularZ β (n + 1) *
    circularWeight β θ * ∏ i, gammaPDFReal (β / 2) 1 (w i)

/-- Planar density of the j-th disk coefficient in descending order. -/
noncomputable def spectralGammaDiskDensity (β : ℝ) {n : ℕ} (j : Fin n) (z : ℂ) : ℝ :=
  spectralGammaDiskShape β j / Real.pi * (1 - ‖z‖ ^ 2) ^ (spectralGammaDiskShape β j - 1)

noncomputable def spectralGammaTargetDensity (β : ℝ) {n : ℕ} (s : ℝ) (α : Fin n → ℂ) : ℝ :=
  gammaPDFReal ((n + 1 : ℕ) * (β / 2)) 1 s *
    (∏ j, spectralGammaDiskDensity β j (α j)) / (2 * Real.pi)

/-- The spectral-to-coefficient Jacobian density factor, in the ambient
chart carrying the total mass as a separate real coordinate. -/
noncomputable def spectralGammaJacobianFactor {n : ℕ} (s : ℝ)
    (w : Fin (n + 1) → ℝ) (α : Fin n → ℂ) : ℝ :=
  s * (∏ j, spectralGammaResidual α j) / ((2 : ℝ) ^ n * ∏ i, w i)

theorem spectralGammaJacobianFactor_pos {n : ℕ} {s : ℝ} (hs : 0 < s)
    {w : Fin (n + 1) → ℝ} (hw : ∀ i, 0 < w i) {α : Fin n → ℂ} (hα : ∀ j, ‖α j‖ < 1) :
    0 < spectralGammaJacobianFactor s w α :=
  div_pos (mul_pos hs (Finset.prod_pos fun j _ => spectralGammaResidual_pos hα j))
    (mul_pos (pow_pos (by norm_num) _) (Finset.prod_pos fun i _ => hw i))

theorem prod_normalizedSpectralGammaWeights {N : ℕ} (w : Fin N → ℝ) (s : ℝ) :
    (∏ i, w i / s) = (∏ i, w i) / s ^ N := by
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem prod_descending_nat (n : ℕ) :
    (∏ i : Fin n, (n - i.val)) = n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp only [Fin.prod_univ_succ, Fin.val_zero, Nat.sub_zero, Fin.val_succ,
        Nat.succ_sub_succ_eq_sub, ih, Nat.factorial_succ]

theorem prod_spectralGammaDiskShape_div_pi (β : ℝ) (n : ℕ) :
    (∏ j : Fin n, spectralGammaDiskShape β j / Real.pi) =
      (β / 2 / Real.pi) ^ n * (n.factorial : ℝ) := by
  simp only [spectralGammaDiskShape]
  have h (j : Fin n) : β / 2 * ((n - j.val : ℕ) : ℝ) / Real.pi =
      (β / 2 / Real.pi) * ((n - j.val : ℕ) : ℝ) := by ring
  simp_rw [h]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_prod, prod_descending_nat]

/-- Dyson and the two Gamma recurrences identify the exact scalar in
the raw-mass normalizing factor. -/
theorem spectralGamma_density_constant_eq {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    (Nat.factorial (n + 1) : ℝ) /
        (circularZ β (n + 1) * Real.Gamma (β / 2) ^ (n + 1)) =
      (β / 2) ^ n * (n.factorial : ℝ) /
        ((2 * Real.pi) ^ (n + 1) * Real.Gamma ((n + 1 : ℕ) * (β / 2))) := by
  let a := β / 2
  let A : ℝ := ((n + 1 : ℕ) : ℝ) * a
  have ha : 0 < a := half_pos hβ
  have hA : 0 < A := mul_pos (by positivity) ha
  have harg : 1 + β * ((n + 1 : ℕ) : ℝ) / 2 = A + 1 := by dsimp [A, a]; ring
  rw [circularZ_eq_dysonCircularZ (n + 1) hβ, dysonCircularZ, harg]
  change (Nat.factorial (n + 1) : ℝ) / (((2 * Real.pi) ^ (n + 1) *
      Real.Gamma (A + 1) / Real.Gamma (1 + a) ^ (n + 1)) * Real.Gamma a ^ (n + 1)) =
    a ^ n * (n.factorial : ℝ) / ((2 * Real.pi) ^ (n + 1) * Real.Gamma A)
  rw [Real.Gamma_add_one hA.ne', add_comm 1 a, Real.Gamma_add_one ha.ne', mul_pow a (Real.Gamma a),
    Nat.factorial_succ, Nat.cast_mul, pow_succ a n]
  have hΓa := (Real.Gamma_pos_of_pos ha).ne'
  have hΓA := (Real.Gamma_pos_of_pos hA).ne'
  have hπ : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  field_simp [ha.ne', hΓa, hΓA, hπ, hA.ne']
  dsimp [A]

private theorem gammaPDFReal_rate_one_of_pos {a x : ℝ} (hx : 0 < x) :
    gammaPDFReal a 1 x = x ^ (a - 1) * Real.exp (-x) / Real.Gamma a := by
  rw [gammaPDFReal, ite_eq_left hx.le, one_mul, Real.one_rpow, one_div]
  ring

theorem prod_gammaPDFReal_rate_one {N : ℕ} (a : ℝ) (w : Fin N → ℝ)
    (hw : ∀ i, 0 < w i) :
    (∏ i, gammaPDFReal a 1 (w i)) =
      Real.exp (-(∑ i, w i)) * (∏ i, w i ^ (a - 1)) / Real.Gamma a ^ N := by
  simp_rw [gammaPDFReal_rate_one_of_pos (hw _), Finset.prod_div_distrib,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, Finset.sum_neg_distrib, mul_comm (Real.exp _)]

private theorem prod_spectralGammaDiskDensity {n : ℕ} (β : ℝ) (α : Fin n → ℂ) :
    (∏ j, spectralGammaDiskDensity β j (α j)) =
      ((β / 2 / Real.pi) ^ n * (n.factorial : ℝ)) *
        ∏ j, spectralGammaResidual α j ^ (spectralGammaDiskShape β j - 1) := by
  simp only [spectralGammaDiskDensity, spectralGammaResidual, Finset.prod_mul_distrib,
    prod_spectralGammaDiskShape_div_pi]

theorem spectralGamma_residualProducts {n : ℕ} (β : ℝ) (α : Fin n → ℂ)
    (hα : ∀ j, ‖α j‖ < 1) :
    (∏ j, spectralGammaResidual α j) *
      (∏ j, spectralGammaResidual α j ^ (spectralGammaDiskShape β j - 1)) =
        (∏ j, spectralGammaResidual α j ^ (n - j.val : ℕ)) ^ (β / 2) := by
  rw [← Finset.prod_mul_distrib, prod_rpow_nonneg _ _
    (fun j _ => pow_nonneg (spectralGammaResidual_pos hα j).le _)]
  apply Finset.prod_congr rfl
  intro j _
  let r := spectralGammaResidual α j
  have hr : 0 < r := spectralGammaResidual_pos hα j
  have hL := Real.rpow_add hr 1 (spectralGammaDiskShape β j - 1)
  rw [show (1 : ℝ) + (spectralGammaDiskShape β j - 1) =
    spectralGammaDiskShape β j by ring, Real.rpow_one] at hL
  rw [← hL, spectralGammaDiskShape, mul_comm (β / 2), Real.rpow_mul hr.le, Real.rpow_natCast]

private theorem circularWeight_two_rpow {N : ℕ} (a : ℝ) (θ : Angles N) :
    circularWeight 2 θ ^ a = circularWeight (2 * a) θ := by
  let r (i j : Fin N) := if i < j then ‖unitPoint (θ i) - unitPoint (θ j)‖ ^ (2 : ℝ) else 1
  have hr (i j : Fin N) : 0 ≤ r i j := by
    dsimp [r]
    split <;> positivity
  change (∏ i, ∏ j, r i j) ^ a = _
  rw [prod_rpow_nonneg _ _ (fun i _ => Finset.prod_nonneg fun j _ => hr i j)]
  unfold circularWeight pairProduct
  apply Finset.prod_congr rfl
  intro i _
  rw [prod_rpow_nonneg _ _ (fun j _ => hr i j)]
  apply Finset.prod_congr rfl
  intro j _
  dsimp only [r]
  split
  · rw [Real.rpow_mul (norm_nonneg _)]
  · exact Real.one_rpow a

private theorem spectralGamma_mass_cancellation {n : ℕ} (a s C : ℝ)
    (w : Fin (n + 1) → ℝ) (hs : 0 < s) (hC : 0 ≤ C) (hw : ∀ i, 0 < w i) :
    s ^ (((n + 1 : ℕ) : ℝ) * a) *
        ((∏ i, w i) * C / s ^ (n + 1)) ^ a / (∏ i, w i) =
      C ^ a * ∏ i, w i ^ (a - 1) := by
  have hW : 0 < ∏ i, w i := Finset.prod_pos fun i _ => hw i
  have hDiv : (∏ i, w i) ^ a / (∏ i, w i) = ∏ i, w i ^ (a - 1) := by
    rw [prod_rpow_nonneg _ _ (fun i _ => (hw i).le), ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun i _ => by
      rw [Real.rpow_sub (hw i), Real.rpow_one]
  rw [Real.div_rpow (mul_nonneg hW.le hC) (pow_nonneg hs.le _),
    Real.mul_rpow hW.le hC, ← Real.rpow_natCast_mul hs.le]
  have hS : 0 < s ^ (((n + 1 : ℕ) : ℝ) * a) := Real.rpow_pos_of_pos hs _
  rw [← hDiv]
  field_simp [hS.ne', hW.ne']

/-- Pointwise density identity for the ambient Jacobian. The determinant
premise is the normalized Toeplitz determinant in atomic OPUC. -/
theorem spectralGammaSourceDensity_eq_target_mul_jacobian {β : ℝ} (hβ : 0 < β)
    {n : ℕ} (θ : Angles (n + 1)) (w : Fin (n + 1) → ℝ) (α : Fin n → ℂ)
    (hw : ∀ i, 0 < w i) (hα : ∀ j, ‖α j‖ < 1)
    (hDet : (∏ i, w i) * circularWeight 2 θ / (∑ i, w i) ^ (n + 1) =
      ∏ j, spectralGammaResidual α j ^ (n - j.val : ℕ)) :
    spectralGammaSourceDensity β θ w =
      spectralGammaTargetDensity β (∑ i, w i) α * spectralGammaJacobianFactor (∑ i, w i) w α := by
  let a := β / 2
  let s := ∑ i, w i
  let A : ℝ := ((n + 1 : ℕ) : ℝ) * a
  have hs : 0 < s := Finset.sum_pos (fun i _ => hw i) ⟨0, Finset.mem_univ _⟩
  have hπ : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  have hG : Real.Gamma A ≠ 0 := (Real.Gamma_pos_of_pos (mul_pos (by positivity) (half_pos hβ))).ne'
  have hW : (∏ i, w i) ≠ 0 := (Finset.prod_pos fun i _ => hw i).ne'
  have hMass := spectralGamma_mass_cancellation a s (circularWeight 2 θ) w hs
    (circularWeight_nonneg 2 θ) hw
  rw [circularWeight_two_rpow, show 2 * a = β by dsimp [a]; ring] at hMass
  have hD := spectralGamma_residualProducts β α hα
  have hD' :
      (∏ j, spectralGammaResidual α j) *
          (∏ j, spectralGammaResidual α j ^ (spectralGammaDiskShape β j - 1)) =
        ((∏ i, w i) * circularWeight 2 θ / s ^ (n + 1)) ^ a := by
    rw [hD]
    exact congrArg (fun x : ℝ => x ^ a) hDet.symm
  have hPow : s ^ (A - 1) * s = s ^ A := by
    rw [← Real.rpow_add_one hs.ne']
    congr 1
    ring
  have hTarget :
      spectralGammaTargetDensity β s α * spectralGammaJacobianFactor s w α =
        (a ^ n * (n.factorial : ℝ) / ((2 * Real.pi) ^ (n + 1) * Real.Gamma A)) *
        Real.exp (-s) *
        (s ^ A * ((∏ i, w i) * circularWeight 2 θ / s ^ (n + 1)) ^ a / (∏ i, w i)) := by
    rw [spectralGammaTargetDensity, spectralGammaJacobianFactor,
      gammaPDFReal_rate_one_of_pos hs, prod_spectralGammaDiskDensity]
    change s ^ (A - 1) * Real.exp (-s) / Real.Gamma A *
      ((a / Real.pi) ^ n * (n.factorial : ℝ) *
        ∏ j, spectralGammaResidual α j ^ (spectralGammaDiskShape β j - 1)) /
      (2 * Real.pi) * (s * (∏ j, spectralGammaResidual α j) / ((2 : ℝ) ^ n * ∏ i, w i)) = _
    rw [← hD', ← hPow, pow_succ (2 * Real.pi) n, mul_pow, div_pow]
    field_simp [hπ, hG, hW]
  rw [spectralGammaSourceDensity, prod_gammaPDFReal_rate_one a w hw]
  change (Nat.factorial (n + 1) : ℝ) / circularZ β (n + 1) * circularWeight β θ *
      (Real.exp (-s) * (∏ i, w i ^ (a - 1)) / Real.Gamma a ^ (n + 1)) =
    spectralGammaTargetDensity β s α * spectralGammaJacobianFactor s w α
  rw [hTarget, hMass, ← spectralGamma_density_constant_eq hβ n]
  dsimp [a]
  ring

end SineBetaMom

end
