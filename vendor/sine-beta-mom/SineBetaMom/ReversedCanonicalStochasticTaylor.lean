module

public import SineBetaMom.ReversedCanonicalStochasticIncrement
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace SineBetaMom

private theorem abs_arctan_sub_self_le_cube_nonneg {x : ℝ} (hx : 0 ≤ x) :
    |Real.arctan x-x| ≤ |x|^3 := by
  have hD (t : ℝ) (_ht : t ∈ Icc (0:ℝ) x) :
      HasDerivWithinAt (fun t : ℝ => t-Real.arctan t)
        (1-1/(1+t^2)) (Icc 0 x) t :=
    ((hasDerivAt_id t).sub (Real.hasDerivAt_arctan t)).hasDerivWithinAt
  have hB (t : ℝ) (ht : t ∈ Ico (0:ℝ) x) : ‖1-1/(1+t^2)‖ ≤ x^2 := by
    have hDen : 0 < 1+t^2 := by positivity
    have hEq : 1-1/(1+t^2) = t^2/(1+t^2) := by field_simp; ring
    rw [hEq,Real.norm_of_nonneg (by positivity)]
    calc
      t^2/(1+t^2) ≤ t^2 := div_le_self (sq_nonneg _) (by nlinarith [sq_nonneg t])
      _ ≤ x^2 := pow_le_pow_left₀ ht.1 ht.2.le _
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hD hB x ⟨hx,le_rfl⟩
  simpa only [Real.arctan_zero,sub_zero,Real.norm_eq_abs,abs_sub_comm,
    abs_of_nonneg hx,pow_succ,mul_comm] using h

/-- A global cubic remainder for the centered arctangent, with no chart
or smallness hypothesis. The nonoptimal constant one is convenient for meshes. -/
theorem reversedCanonicalStochastic_arctan_remainder (x : ℝ) :
    |Real.arctan x-x| ≤ |x|^3 := by
  by_cases hx : 0 ≤ x
  · exact abs_arctan_sub_self_le_cube_nonneg hx
  · have h := abs_arctan_sub_self_le_cube_nonneg (neg_nonneg.mpr (le_of_not_ge hx))
    simpa only [Real.arctan_neg,neg_sub_neg,abs_sub_comm,abs_neg] using h

/-- The coordinate dot and oriented cross terms relative to a nonzero
frame. These do not divide by either individual coordinate. -/
def reversedCanonicalStochasticDot (p d : ℝ × ℝ) : ℝ := p.1*d.1+p.2*d.2
def reversedCanonicalStochasticCross (p d : ℝ × ℝ) : ℝ := p.1*d.2-p.2*d.1

/-- The small continuous change of twice arg(A-iB), normalized to vanish
at a zero increment. Its denominator is positive on a sufficiently small
relative neighborhood of every nonzero frame, including A=0. -/
noncomputable def reversedCanonicalStochasticAngleIncrement (p d : ℝ × ℝ) : ℝ :=
  -2*Real.arctan (reversedCanonicalStochasticCross p d /
    (canonicalPhaseRadiusSq p+reversedCanonicalStochasticDot p d))

/-- The linear and quadratic terms in dot/cross coordinates are exactly
the already checked phase differential and Hessian, for every nonzero frame. -/
theorem reversedCanonicalStochasticAngle_taylor_coefficients {p : ℝ × ℝ}
    (hp : canonicalPhaseRadiusSq p ≠ 0) (d : ℝ × ℝ) :
    canonicalPhaseAngleDifferential p d =
      -2*(reversedCanonicalStochasticCross p d/canonicalPhaseRadiusSq p) ∧
    (1/2:ℝ)*canonicalPhaseAngleHessianQuadratic p d =
      2*(reversedCanonicalStochasticCross p d/canonicalPhaseRadiusSq p)*
        (reversedCanonicalStochasticDot p d/canonicalPhaseRadiusSq p) := by
  constructor <;>
    simp [canonicalPhaseAngleDifferential,canonicalPhaseAngleGradient,
      canonicalPhaseAngleHessianQuadratic,canonicalPhaseAngleHessian,
      reversedCanonicalStochasticCross,reversedCanonicalStochasticDot]
  all_goals field_simp [hp] <;> ring


private theorem abs_arctan_ratio_taylor_le {v w α : ℝ} (hα : 0 ≤ α)
    (hv : |v| ≤ 1/2) (hvα : |v| ≤ α) (hwα : |w| ≤ α) :
    |-2*Real.arctan (w/(1+v))+2*w-2*w*v| ≤ 20*α^3 := by
  have hvBounds := abs_le.mp hv
  have hDen : 0 < 1+v := by linarith
  have hDenHalf : (1/2:ℝ) ≤ 1+v := by linarith
  have hU : |w/(1+v)| ≤ 2*α := by
    rw [abs_div,abs_of_pos hDen,div_le_iff₀ hDen]
    exact hwα.trans (by nlinarith)
  have hPow : v^2 ≤ α^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg v) hvα 2
  have hProd : |w| * v^2 ≤ α^3 := by
    calc
      _ ≤ α*α^2 := mul_le_mul hwα hPow (sq_nonneg v) hα
      _ = _ := by ring
  have hEq : w/(1+v)-(w-w*v) = w*v^2/(1+v) := by field_simp; ring
  have hRat : |w/(1+v)-(w-w*v)| ≤ 2*α^3 := by
    rw [hEq,abs_div,abs_mul,abs_of_nonneg (sq_nonneg v),abs_of_pos hDen,
      div_le_iff₀ hDen]
    exact hProd.trans (by nlinarith [pow_nonneg hα 3])
  have hAt : |Real.arctan (w/(1+v))-w/(1+v)| ≤ 8*α^3 := by
    exact (reversedCanonicalStochastic_arctan_remainder _).trans
      ((pow_le_pow_left₀ (abs_nonneg _) hU 3).trans_eq (by ring))
  have hExpr : -2*Real.arctan (w/(1+v))+2*w-2*w*v =
      -2*((Real.arctan (w/(1+v))-w/(1+v))+(w/(1+v)-(w-w*v))) := by ring
  rw [hExpr,abs_mul]
  norm_num only [abs_neg, abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  have hTri := abs_add_le (Real.arctan (w/(1+v))-w/(1+v)) (w/(1+v)-(w-w*v))
  nlinarith

/-- A quantitative second-order angle expansion with a cubic relative
remainder. The lower-radius condition does not select a coordinate chart. -/
theorem reversedCanonicalStochasticAngle_remainder_relative {p : ℝ × ℝ}
    (hp : 0 < canonicalPhaseRadiusSq p) (d : ℝ × ℝ) {α : ℝ} (hα : 0 ≤ α)
    (hSmall : |reversedCanonicalStochasticDot p d/canonicalPhaseRadiusSq p| ≤ 1/2)
    (hDot : |reversedCanonicalStochasticDot p d/canonicalPhaseRadiusSq p| ≤ α)
    (hCross : |reversedCanonicalStochasticCross p d/canonicalPhaseRadiusSq p| ≤ α) :
    |reversedCanonicalStochasticAngleIncrement p d - canonicalPhaseAngleDifferential p d -
      (1/2:ℝ)*canonicalPhaseAngleHessianQuadratic p d| ≤ 20*α^3 := by
  obtain ⟨hD,hH⟩ := reversedCanonicalStochasticAngle_taylor_coefficients hp.ne' d
  rw [hD,hH]
  have hRatio : reversedCanonicalStochasticCross p d /
      (canonicalPhaseRadiusSq p+reversedCanonicalStochasticDot p d) =
      (reversedCanonicalStochasticCross p d/canonicalPhaseRadiusSq p) /
        (1+reversedCanonicalStochasticDot p d/canonicalPhaseRadiusSq p) := by
    field_simp
  unfold reversedCanonicalStochasticAngleIncrement
  rw [hRatio]
  convert abs_arctan_ratio_taylor_le hα hSmall hDot hCross using 1 <;> ring


theorem reversedCanonicalStochastic_abs_dot_cross_le {p d : ℝ × ℝ} {M : ℝ} (hp : ‖p‖ ≤ M) :
    |reversedCanonicalStochasticDot p d| ≤ 2*M*‖d‖ ∧
    |reversedCanonicalStochasticCross p d| ≤ 2*M*‖d‖ := by
  have h₁ : |p.1| ≤ M := by
    exact (show |p.1| ≤ ‖p‖ by rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]; exact le_max_left _ _).trans hp
  have h₂ : |p.2| ≤ M := by
    exact (show |p.2| ≤ ‖p‖ by rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]; exact le_max_right _ _).trans hp
  have hd₁ : |d.1| ≤ ‖d‖ := by rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]; exact le_max_left _ _
  have hd₂ : |d.2| ≤ ‖d‖ := by rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]; exact le_max_right _ _
  have hM : 0 ≤ M := (norm_nonneg p).trans hp
  have hb (i j : ℝ) (hi : |i| ≤ M) (hj : |j| ≤ ‖d‖) : |i*j| ≤ M*‖d‖ := by
    rw [abs_mul]
    exact mul_le_mul hi hj (abs_nonneg _) hM
  constructor
  · exact (abs_add_le _ _).trans (by
      have := add_le_add (hb p.1 d.1 h₁ hd₁) (hb p.2 d.2 h₂ hd₂)
      linarith)
  · exact (show |p.1*d.2-p.2*d.1| ≤ |p.1*d.2|+|p.2*d.1| by
      simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le (p.1*d.2) 0 (p.2*d.1)).trans (by
      have := add_le_add (hb p.1 d.2 h₁ hd₂) (hb p.2 d.1 h₂ hd₁)
      linarith)

/-- A uniform cubic angle remainder on any bounded set of frames with
radius squared bounded away from zero. It covers crossings of either axis.
The smallness radius and constant are explicit for use after localization. -/
theorem reversedCanonicalStochasticAngle_remainder_bound {M r : ℝ} (hM : 0 < M) (hr : 0 < r)
    {p : ℝ × ℝ} (hp : ‖p‖ ≤ M) (hRad : r ≤ canonicalPhaseRadiusSq p)
    (d : ℝ × ℝ) (hd : ‖d‖ ≤ r/(4*M)) :
    |reversedCanonicalStochasticAngleIncrement p d - canonicalPhaseAngleDifferential p d -
      (1/2:ℝ)*canonicalPhaseAngleHessianQuadratic p d| ≤
        (20*(2*M/r)^3)*‖d‖^3 := by
  have hR : 0 < canonicalPhaseRadiusSq p := hr.trans_le hRad
  obtain ⟨hDot,hCross⟩ := reversedCanonicalStochastic_abs_dot_cross_le (d := d) hp
  let α := (2*M/r)*‖d‖
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hEq : α*r = 2*M*‖d‖ := by dsimp [α]; field_simp
  have hSmallα : α ≤ 1/2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 4*M)).mp hd
    nlinarith
  have hBound (x : ℝ) (hx : |x| ≤ 2*M*‖d‖) :
      |x/canonicalPhaseRadiusSq p| ≤ α := by
    rw [abs_div,abs_of_pos hR]
    calc
      _ ≤ (2*M*‖d‖)/canonicalPhaseRadiusSq p := div_le_div_of_nonneg_right hx hR.le
      _ ≤ (2*M*‖d‖)/r := div_le_div_of_nonneg_left (by positivity) hr hRad
      _ = α := by dsimp [α]; ring
  have hD := hBound _ hDot
  have hC := hBound _ hCross
  exact (reversedCanonicalStochasticAngle_remainder_relative hR d hα (hD.trans hSmallα) hD hC).trans_eq
    (by dsimp [α]; ring)

end SineBetaMom

end
