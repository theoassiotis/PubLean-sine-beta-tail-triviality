module

public import SineBetaMom.FiniteLaws
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section

open scoped BigOperators ComplexConjugate

namespace SineBetaMom

/-- The two evaluations of the Szegő polynomials from §3 at a common argument. -/
noncomputable def szegoPair (α : ℕ → ℂ) (z : ℂ) : ℕ → ℂ × ℂ
  | 0 => (1, 1)
  | n + 1 =>
      let (p, q) := szegoPair α z n
      (z * p - star (α n) * q, q - z * α n * p)

noncomputable abbrev szegoPhi (α : ℕ → ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  (szegoPair α z n).1

noncomputable abbrev szegoRev (α : ℕ → ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  (szegoPair α z n).2

@[simp]
theorem szegoPhi_zero (α : ℕ → ℂ) (z : ℂ) : szegoPhi α 0 z = 1 := rfl

@[simp]
theorem szegoRev_zero (α : ℕ → ℂ) (z : ℂ) : szegoRev α 0 z = 1 := rfl

theorem szegoPhi_succ (α : ℕ → ℂ) (n : ℕ) (z : ℂ) :
    szegoPhi α (n+1) z = z * szegoPhi α n z - star (α n) * szegoRev α n z := rfl

theorem szegoRev_succ (α : ℕ → ℂ) (n : ℕ) (z : ℂ) :
    szegoRev α (n+1) z = szegoRev α n z - z * α n * szegoPhi α n z := rfl

theorem szegoPhi_eq_reversal_on_circle (α : ℕ → ℂ) {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) :
    szegoPhi α n z = z ^ n * star (szegoRev α n z) := by
  have hzstar : z * star z = 1 := by
    simpa [hz] using Complex.mul_conj' z
  induction n with
  | zero => simp
  | succ n ih =>
      have hstar : star (szegoPhi α n z) = (star z)^n * szegoRev α n z := by
        rw [ih, star_mul, star_pow, star_star, mul_comm]
      rw [szegoPhi_succ, szegoRev_succ, star_sub, star_mul, star_mul, hstar, pow_succ]
      calc
        _ = (z^n * z) * star (szegoRev α n z) -
            (z * star z) * (z^n * (star z)^n) * (star (α n) * szegoRev α n z) := by
          rw [ih, ← mul_pow z (star z), hzstar, one_pow]
          ring
        _ = _ := by ring

theorem norm_szegoPhi_eq_rev_on_circle (α : ℕ → ℂ) {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) :
    ‖szegoPhi α n z‖ = ‖szegoRev α n z‖ := by
  rw [szegoPhi_eq_reversal_on_circle α hz, norm_mul, norm_pow, hz, one_pow, one_mul, norm_star]

noncomputable def szegoPhasor (α : ℕ → ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  z * szegoPhi α n z / szegoRev α n z

theorem norm_szegoPhasor (α : ℕ → ℂ) {z : ℂ} (hz : ‖z‖ = 1) {n : ℕ}
    (h : szegoRev α n z ≠ 0) : ‖szegoPhasor α n z‖ = 1 := by
  unfold szegoPhasor
  rw [norm_div, norm_mul, hz, one_mul, norm_szegoPhi_eq_rev_on_circle α hz,
    div_self (norm_ne_zero_iff.mpr h)]

theorem szegoRev_succ_factor (α : ℕ → ℂ) {z : ℂ} {n : ℕ}
    (h : szegoRev α n z ≠ 0) :
    szegoRev α (n+1) z = szegoRev α n z * (1 - α n * szegoPhasor α n z) := by
  rw [szegoRev_succ, szegoPhasor]
  field_simp [h]

theorem szegoRev_ne_zero_on_circle (α : ℕ → ℂ) (hα : ∀ n, ‖α n‖ < 1)
    {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) : szegoRev α n z ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [szegoRev_succ_factor α ih]
      refine mul_ne_zero ih (sub_ne_zero.mpr ?_)
      intro he
      have he' := congrArg norm he
      rw [norm_mul, norm_szegoPhasor α hz ih, mul_one, norm_one] at he'
      exact (hα n).ne he'.symm

private theorem szegoPhasor_succ (α : ℕ → ℂ) (hα : ∀ n, ‖α n‖ < 1)
    {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) :
    szegoPhasor α (n+1) z =
      z * szegoPhasor α n z *
        (star (1 - α n * szegoPhasor α n z) / (1 - α n * szegoPhasor α n z)) := by
  have hRev := szegoRev_ne_zero_on_circle α hα hz n
  have hzph := norm_szegoPhasor α hz hRev
  let u := szegoPhasor α n z
  have hu : u * star u = 1 := by simpa [u, hzph] using Complex.mul_conj' u
  have huStar : u * (star (1 - α n * u)) = u - star (α n) := by
    rw [star_sub, star_one, star_mul]
    calc
      _ = u - (u * star u) * star (α n) := by ring
      _ = _ := by rw [hu, one_mul]
  have hzP : z * szegoPhi α n z = u * szegoRev α n z := by
    change _ = (z * szegoPhi α n z / szegoRev α n z) * szegoRev α n z
    exact (div_mul_cancel₀ _ hRev).symm
  conv_lhs => unfold szegoPhasor
  rw [szegoPhi_succ, szegoRev_succ_factor α hRev, hzP]
  change z * (u * szegoRev α n z - star (α n) * szegoRev α n z) /
      (szegoRev α n z * (1 - α n * u)) =
        z * u * (star (1 - α n * u) / (1 - α n * u))
  calc
    _ = z * (u - star (α n)) / (1 - α n * u) := by
      rw [← sub_mul, ← mul_assoc, mul_comm (szegoRev α n z), mul_div_mul_right _ _ hRev]
    _ = _ := by
      rw [← huStar]
      simp only [div_eq_mul_inv, mul_assoc]

private theorem star_div_eq_unitPoint (w : ℂ) (hw : w ≠ 0) :
    star w / w = unitPoint (-2 * (Complex.log w).im) := by
  calc
    _ = Complex.exp (star (Complex.log w) - Complex.log w) := by
      change _ = Complex.exp (conj (Complex.log w) - Complex.log w)
      rw [Complex.exp_sub, Complex.exp_conj, Complex.exp_log hw]
      rfl
    _ = _ := by
      unfold unitPoint
      congr 1
      apply Complex.ext
      · simp [Complex.mul_re, Complex.conj_re]
      · simp [Complex.mul_im, Complex.conj_im]
        ring

/-- The real Prüfer phase in §3, using the principal logarithm. -/
noncomputable def szegoPhase (α : ℕ → ℂ) (θ : ℝ) : ℕ → ℝ
  | 0 => θ
  | n+1 =>
      let p := szegoPhase α θ n
      p + θ - 2 * (Complex.log (1 - α n * unitPoint p)).im

@[simp]
theorem szegoPhase_zero (α : ℕ → ℂ) (θ : ℝ) : szegoPhase α θ 0 = θ := rfl

theorem szegoPhase_succ (α : ℕ → ℂ) (θ : ℝ) (n : ℕ) :
    szegoPhase α θ (n+1) = szegoPhase α θ n + θ -
      2 * (Complex.log (1 - α n * unitPoint (szegoPhase α θ n))).im := rfl

theorem szegoPhase_matches_phasor (α : ℕ → ℂ) (hα : ∀ n, ‖α n‖ < 1)
    (θ : ℝ) (n : ℕ) :
    unitPoint (szegoPhase α θ n) = szegoPhasor α n (unitPoint θ) := by
  induction n with
  | zero => simp [szegoPhasor]
  | succ n ih =>
      have hnon : 1 - α n * szegoPhasor α n (unitPoint θ) ≠ 0 := by
        have hRev := szegoRev_ne_zero_on_circle α hα (norm_unitPoint θ) n
        have hn := norm_szegoPhasor α (norm_unitPoint θ) hRev
        intro he
        have he' := congrArg norm (sub_eq_zero.mp he)
        rw [norm_one, norm_mul, hn, mul_one] at he'
        exact (hα n).ne he'.symm
      rw [szegoPhase_succ, sub_eq_add_neg, unitPoint_add, unitPoint_add, ih,
        szegoPhasor_succ α hα (norm_unitPoint θ), star_div_eq_unitPoint _ hnon]
      rw [neg_mul]
      ring

theorem szegoRev_eq_product (α : ℕ → ℂ) (hα : ∀ n, ‖α n‖ < 1) (θ : ℝ) (n : ℕ) :
    szegoRev α n (unitPoint θ) = ∏ j ∈ Finset.range n, (1 - α j * unitPoint (szegoPhase α θ j)) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.prod_range_succ, ← ih,
        szegoRev_succ_factor α (szegoRev_ne_zero_on_circle α hα (norm_unitPoint θ) n),
        szegoPhase_matches_phasor α hα]

theorem szegoPhase_block_increment (α : ℕ → ℂ) (θ : ℝ) (j ℓ : ℕ) :
    szegoPhase α θ (j+ℓ) - szegoPhase α θ j - (ℓ : ℝ)*θ =
      -2 * ∑ k ∈ Finset.range ℓ, (Complex.log
        (1 - α (j+k) * unitPoint (szegoPhase α θ (j+k)))).im := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ, Nat.add_succ, szegoPhase_succ]
      linarith only [ih]

/-- The terminal paraorthogonal polynomial in the Killip–Nenciu representation. -/
noncomputable def paraorthogonal (α : ℕ → ℂ) (n : ℕ) (η z : ℂ) : ℂ :=
  szegoRev α n z - z * η * szegoPhi α n z

theorem norm_paraorthogonal_le (α : ℕ → ℂ) (n : ℕ) {η z : ℂ}
    (hη : ‖η‖ = 1) (hz : ‖z‖ = 1) :
    ‖paraorthogonal α n η z‖ ≤ 2 * ‖szegoRev α n z‖ := by
  have h := norm_sub_le (szegoRev α n z) (z * η * szegoPhi α n z)
  unfold paraorthogonal
  rw [norm_mul, norm_mul, hz, hη, one_mul, one_mul,
    norm_szegoPhi_eq_rev_on_circle α hz, ← two_mul] at h
  exact h

end SineBetaMom

end
