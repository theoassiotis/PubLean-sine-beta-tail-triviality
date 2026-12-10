module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace SineBetaMom

/-- The positive argument of the inverse-gamma Laplace kernel at log-height (x). -/
noncomputable def hyperbolicClockLaplaceScale (rate x : ℝ) : ℝ :=
  rate * Real.exp (2 * x) / 2

/-- The inverse-gamma Laplace kernel at positive gamma coordinate (g). -/
noncomputable def hyperbolicClockLaplaceKernel (s g : ℝ) : ℝ :=
  Real.exp (-(s / g))

/-- The first log-height derivative of the inverse-gamma Laplace kernel. -/
noncomputable def hyperbolicClockLaplaceKernelD1 (s g : ℝ) : ℝ :=
  (-2 * (s / g)) * hyperbolicClockLaplaceKernel s g

/-- The second log-height derivative of the inverse-gamma Laplace kernel. -/
noncomputable def hyperbolicClockLaplaceKernelD2 (s g : ℝ) : ℝ :=
  (4 * ((s / g)^2 - s / g)) * hyperbolicClockLaplaceKernel s g

/-- The third log-height derivative of the inverse-gamma Laplace kernel. -/
noncomputable def hyperbolicClockLaplaceKernelD3 (s g : ℝ) : ℝ :=
  (-8 * (s / g)^3 + 24 * (s / g)^2 - 8 * (s / g)) * hyperbolicClockLaplaceKernel s g

theorem hasDerivAt_hyperbolicClockLaplaceScale (rate x : ℝ) :
    HasDerivAt (hyperbolicClockLaplaceScale rate) (2 * hyperbolicClockLaplaceScale rate x) x := by
  convert (((Real.hasDerivAt_exp (2*x)).comp x ((hasDerivAt_id x).const_mul 2)).const_mul
    rate).div_const 2 using 1
  · ext y
    simp [hyperbolicClockLaplaceScale]
  · unfold hyperbolicClockLaplaceScale
    ring

private theorem hasDerivAt_hyperbolicClockLaplaceArgument (rate x g : ℝ) :
    HasDerivAt (fun y => hyperbolicClockLaplaceScale rate y / g)
      (2 * (hyperbolicClockLaplaceScale rate x / g)) x := by
  convert (hasDerivAt_hyperbolicClockLaplaceScale rate x).div_const g using 1
  ring

theorem hasDerivAt_hyperbolicClockLaplaceKernel (rate x g : ℝ) :
    HasDerivAt (fun y => hyperbolicClockLaplaceKernel (hyperbolicClockLaplaceScale rate y) g)
      (hyperbolicClockLaplaceKernelD1 (hyperbolicClockLaplaceScale rate x) g) x := by
  convert (hasDerivAt_hyperbolicClockLaplaceArgument rate x g).neg.exp using 1
  · rfl
  · simp only [hyperbolicClockLaplaceKernelD1, hyperbolicClockLaplaceKernel, Pi.neg_apply]
    ring

theorem hasDerivAt_hyperbolicClockLaplaceKernelD1 (rate x g : ℝ) :
    HasDerivAt (fun y => hyperbolicClockLaplaceKernelD1 (hyperbolicClockLaplaceScale rate y) g)
      (hyperbolicClockLaplaceKernelD2 (hyperbolicClockLaplaceScale rate x) g) x := by
  convert ((hasDerivAt_hyperbolicClockLaplaceArgument rate x g).const_mul (-2)).mul
    (hasDerivAt_hyperbolicClockLaplaceKernel rate x g) using 1
  · rfl
  · simp only [hyperbolicClockLaplaceKernelD1, hyperbolicClockLaplaceKernelD2]
    ring

theorem hasDerivAt_hyperbolicClockLaplaceKernelD2 (rate x g : ℝ) :
    HasDerivAt (fun y => hyperbolicClockLaplaceKernelD2 (hyperbolicClockLaplaceScale rate y) g)
      (hyperbolicClockLaplaceKernelD3 (hyperbolicClockLaplaceScale rate x) g) x := by
  have h := hasDerivAt_hyperbolicClockLaplaceArgument rate x g
  convert (((h.pow 2).sub h).const_mul 4).mul (hasDerivAt_hyperbolicClockLaplaceKernel rate x g)
    using 1
  · rfl
  · simp only [hyperbolicClockLaplaceKernelD1, hyperbolicClockLaplaceKernelD3, Pi.sub_apply, Pi.pow_apply]
    ring

theorem hyperbolicClockLaplace_pow_mul_exp_neg_le_factorial {z : ℝ} (hz : 0 ≤ z) (m : ℕ) :
    z ^ m * Real.exp (-z) ≤ (m.factorial : ℝ) := by
  have hFact : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have h := (div_le_iff₀ hFact).mp (Real.pow_div_factorial_le_exp z hz m)
  rw [Real.exp_neg, ← div_eq_mul_inv]
  apply (div_le_iff₀ (Real.exp_pos z)).mpr
  rwa [mul_comm]

theorem hyperbolicClockLaplaceKernel_pos (s g : ℝ) :
    0 < hyperbolicClockLaplaceKernel s g := Real.exp_pos _

theorem hyperbolicClockLaplaceKernel_le_one {s g : ℝ} (hs : 0 ≤ s) (hg : 0 ≤ g) :
    hyperbolicClockLaplaceKernel s g ≤ 1 := by
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg hs hg))

theorem abs_hyperbolicClockLaplaceKernelD1_le {s g : ℝ} (hs : 0 ≤ s) (hg : 0 ≤ g) :
    |hyperbolicClockLaplaceKernelD1 s g| ≤ 2 := by
  let z := s / g
  have hz : 0 ≤ z := div_nonneg hs hg
  have h := hyperbolicClockLaplace_pow_mul_exp_neg_le_factorial hz 1
  norm_num at h
  unfold hyperbolicClockLaplaceKernelD1 hyperbolicClockLaplaceKernel
  rw [abs_mul, abs_mul, abs_of_nonneg (Real.exp_pos _).le, abs_of_nonneg hz]
  norm_num
  linarith only [h]

theorem abs_hyperbolicClockLaplaceKernelD2_le {s g : ℝ} (hs : 0 ≤ s) (hg : 0 ≤ g) :
    |hyperbolicClockLaplaceKernelD2 s g| ≤ 12 := by
  let z := s / g
  have hz : 0 ≤ z := div_nonneg hs hg
  have h1 := hyperbolicClockLaplace_pow_mul_exp_neg_le_factorial hz 1
  have h2 := hyperbolicClockLaplace_pow_mul_exp_neg_le_factorial hz 2
  norm_num at h1 h2
  have hForm : hyperbolicClockLaplaceKernelD2 s g =
      4 * (z^2 * Real.exp (-z) - z * Real.exp (-z)) := by
    unfold hyperbolicClockLaplaceKernelD2 hyperbolicClockLaplaceKernel z
    ring
  rw [hForm, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_sub _ _) (by norm_num))
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity : 0 ≤ z * Real.exp (-z))]
  linarith only [h1,h2]

theorem abs_hyperbolicClockLaplaceKernelD3_le {s g : ℝ} (hs : 0 ≤ s) (hg : 0 ≤ g) :
    |hyperbolicClockLaplaceKernelD3 s g| ≤ 104 := by
  let z := s / g
  have hz : 0 ≤ z := div_nonneg hs hg
  have h1 := hyperbolicClockLaplace_pow_mul_exp_neg_le_factorial hz 1
  have h2 := hyperbolicClockLaplace_pow_mul_exp_neg_le_factorial hz 2
  have h3 := hyperbolicClockLaplace_pow_mul_exp_neg_le_factorial hz 3
  norm_num at h1 h2 h3
  have hForm : hyperbolicClockLaplaceKernelD3 s g =
      (-8) * (z^3 * Real.exp (-z)) + 24 * (z^2 * Real.exp (-z)) -
        8 * (z * Real.exp (-z)) := by
    unfold hyperbolicClockLaplaceKernelD3 hyperbolicClockLaplaceKernel z
    ring
  rw [hForm]
  apply (abs_sub _ _).trans
  apply le_trans (add_le_add (abs_add_le _ _) le_rfl)
  simp only [abs_mul, abs_neg, abs_of_nonneg (show 0 ≤ z ^ 3 * Real.exp (-z) by positivity),
    abs_of_nonneg (show 0 ≤ z ^ 2 * Real.exp (-z) by positivity),
    abs_of_nonneg (show 0 ≤ z * Real.exp (-z) by positivity)]
  norm_num
  linarith only [h1,h2,h3]

end SineBetaMom

end
