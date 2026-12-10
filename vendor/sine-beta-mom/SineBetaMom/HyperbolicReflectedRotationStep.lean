module

public import SineBetaMom.HyperbolicConditionedGeneratorRotation
public import SineBetaMom.HyperbolicEndpointLikelihoodStep
public import SineBetaMom.BrownianPredictableRotation
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity

@[expose] public section

open Complex
open scoped ComplexConjugate

namespace SineBetaMom

/-- Cosine and sine of the reflected orthogonal matrix in the normalized
Möbius differential. The argument is the endpoint displacement divided
by the current height. -/
noncomputable def hyperbolicRotationCos (u : ℝ) : ℝ := (1-u^2)/(1+u^2)

noncomputable def hyperbolicRotationSin (u : ℝ) : ℝ := 2*u/(1+u^2)

theorem hyperbolicRotationCos_sq_add_sin_sq (u : ℝ) :
    hyperbolicRotationCos u ^2 + hyperbolicRotationSin u ^2 = 1 := by
  unfold hyperbolicRotationCos hyperbolicRotationSin
  have h : 0 < 1+u^2 := by positivity
  field_simp
  ring

theorem hyperbolicEndpointShift_eq_rotation {q δ x y : ℝ} (hy : 0 < y) :
    let u := (q-x)/y
    hyperbolicEndpointThetaX q δ x y = (δ+1)*hyperbolicRotationSin u ∧
      hyperbolicEndpointThetaY q δ x y = δ-(δ+1)*hyperbolicRotationCos u := by
  intro u
  have h := hyperbolicEndpointTheta_eq_normalized (q := q) (δ := δ) (x := x) hy
  refine ⟨?_,?_⟩
  · rw [h.1]
    unfold hyperbolicRotationSin
    dsimp only [u]
    ring
  · rw [h.2]
    unfold hyperbolicRotationCos
    dsimp only [u]
    have hR : (1+((q-x)/y)^2) ≠ 0 := (show 0 < 1+((q-x)/y)^2 by positivity).ne'
    field_simp
    ring

theorem hyperbolicRotation_horizontal_compensation {q δ x y : ℝ} (hy : 0 < y) :
    let u := (q-x)/y
    hyperbolicRotationCos u * hyperbolicEndpointThetaX q δ x y +
      hyperbolicRotationSin u * hyperbolicEndpointThetaY q δ x y = δ*hyperbolicRotationSin u := by
  intro u
  obtain ⟨hx,hy'⟩ := hyperbolicEndpointShift_eq_rotation (q := q) (δ := δ) (x := x) hy
  rw [hx,hy']
  ring

theorem hyperbolicRotation_vertical_compensation {q δ x y : ℝ} (hy : 0 < y) :
    let u := (q-x)/y
    hyperbolicRotationSin u * hyperbolicEndpointThetaX q δ x y -
      hyperbolicRotationCos u * hyperbolicEndpointThetaY q δ x y =
        (δ+1) - δ*hyperbolicRotationCos u := by
  intro u
  obtain ⟨hx,hy'⟩ := hyperbolicEndpointShift_eq_rotation (q := q) (δ := δ) (x := x) hy
  rw [hx,hy']
  linear_combination (δ+1)*hyperbolicRotationCos_sq_add_sin_sq u

def hyperbolicRotationDenominator (u : ℝ) : ℂ := ⟨u,1⟩

theorem hyperbolicRotationDenominator_norm_ge (u : ℝ) :
    1 ≤ ‖hyperbolicRotationDenominator u‖ := by
  simpa [hyperbolicRotationDenominator] using Complex.abs_im_le_norm (hyperbolicRotationDenominator u)

theorem hyperbolicRotationDenominator_ne (u : ℝ) :
    hyperbolicRotationDenominator u ≠ 0 := by
  have h := hyperbolicRotationDenominator_norm_ge u
  contrapose! h
  simp [h]

noncomputable def hyperbolicRotationComplexMultiplier (u : ℝ) : ℂ :=
  star (hyperbolicRotationDenominator u) / hyperbolicRotationDenominator u

theorem norm_hyperbolicRotationComplexMultiplier (u : ℝ) :
    ‖hyperbolicRotationComplexMultiplier u‖ = 1 := by
  rw [hyperbolicRotationComplexMultiplier,norm_div,norm_star,div_self]
  exact norm_ne_zero_iff.mpr (hyperbolicRotationDenominator_ne u)

noncomputable def hyperbolicRotationComplexQuadratic (u : ℝ) : ℂ :=
  -hyperbolicRotationComplexMultiplier u / hyperbolicRotationDenominator u

theorem norm_hyperbolicRotationComplexQuadratic_le (u : ℝ) :
    ‖hyperbolicRotationComplexQuadratic u‖ ≤ 1 := by
  rw [hyperbolicRotationComplexQuadratic,norm_div,norm_neg,norm_hyperbolicRotationComplexMultiplier]
  have h := hyperbolicRotationDenominator_norm_ge u
  exact (div_le_iff₀ (zero_lt_one.trans_le h)).mpr (by simpa only [one_mul] using h)

theorem hyperbolicRotationComplexMultiplier_re_im (u : ℝ) :
    (hyperbolicRotationComplexMultiplier u).re = -hyperbolicRotationCos u ∧
    (hyperbolicRotationComplexMultiplier u).im = -hyperbolicRotationSin u := by
  have hu : 0 < 1+u^2 := by positivity
  unfold hyperbolicRotationComplexMultiplier hyperbolicRotationCos hyperbolicRotationSin
  constructor
  · rw [Complex.div_re]
    simp only [Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.normSq_apply,
      hyperbolicRotationDenominator]
    field_simp
    ring
  · rw [Complex.div_im]
    simp only [Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.normSq_apply,
      hyperbolicRotationDenominator]
    field_simp
    ring

noncomputable def hyperbolicRotationComplexStep (q x y a v : ℝ) : ℂ :=
  ⟨(hyperbolicReflectedRotationX q (x+y*a) (y*Real.exp v) - hyperbolicReflectedRotationX q x y) /
      hyperbolicReflectedRotationY q x y,
    (hyperbolicReflectedRotationY q (x+y*a) (y*Real.exp v) - hyperbolicReflectedRotationY q x y) /
      hyperbolicReflectedRotationY q x y⟩

theorem hyperbolicRotationComplexStep_eq {q x y : ℝ} (hy : 0 < y) (a v : ℝ) :
    let u := (q-x)/y
    let d := hyperbolicRotationDenominator u
    let h : ℂ := ⟨-a, Real.exp v-1⟩
    hyperbolicRotationComplexStep q x y a v = hyperbolicRotationComplexMultiplier u * h / (1+h/d) := by
  intro u d h
  let A := q^2+1
  let R : ℂ := ⟨q-x,y⟩
  let R' : ℂ := ⟨q-(x+y*a),y*Real.exp v⟩
  have hR : R ≠ 0 := by
    intro h
    exact hy.ne' (congrArg Complex.im h)
  have hR' : R' ≠ 0 := by
    intro h
    exact (mul_pos hy (Real.exp_pos v)).ne' (congrArg Complex.im h)
  have hA : 0 < A := by dsimp [A]; positivity
  let f (z : ℂ) : ℂ := (q : ℂ) - (A : ℂ)/z
  have hF (s t : ℝ) :
      f ⟨q-s,t⟩ = ⟨hyperbolicReflectedRotationX q s t, hyperbolicReflectedRotationY q s t⟩ := by
    apply Complex.ext <;>
      simp [f,A,Complex.div_re,Complex.div_im,Complex.normSq_apply, hyperbolicReflectedRotationX,
        hyperbolicReflectedRotationY,hyperbolicEndpointRadiusSq,pow_two]
  have hL : hyperbolicRotationComplexStep q x y a v =
      (f R'-f R)/(hyperbolicReflectedRotationY q x y : ℂ) := by
    rw [show R = ⟨q-x,y⟩ from rfl, show R' = ⟨q-(x+y*a),y*Real.exp v⟩ from rfl,hF,hF]
    have hpos := hyperbolicReflectedRotationY_pos q x hy
    apply Complex.ext <;> simp [hyperbolicRotationComplexStep,
      Complex.normSq_apply,div_eq_mul_inv] <;> ring_nf <;> field_simp [hpos.ne'] <;> simp
  have hDR : R = (y : ℂ)*d := by
    apply Complex.ext
    · simp [R,d,hyperbolicRotationDenominator,u]
      field_simp [hy.ne']
    · simp [R,d,hyperbolicRotationDenominator]
  have hDR' : R' = (y : ℂ)*(d+h) := by
    apply Complex.ext
    · simp [R',d,h,hyperbolicRotationDenominator,u]
      field_simp [hy.ne']
      ring
    · simp [R',d,h,hyperbolicRotationDenominator]
  have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hdc : d ≠ 0 := hyperbolicRotationDenominator_ne u
  have hdh : d+h ≠ 0 := fun hz => hR' (by rw [hDR',hz,mul_zero])
  have hY : ((hyperbolicReflectedRotationY q x y : ℝ) : ℂ) =
      (A : ℂ) / ((y : ℂ)*star d*d) := by
    have hDen : (y : ℂ)*star d*d = (((y*(1+u^2) : ℝ)) : ℂ) := by
      apply Complex.ext
      · rw [Complex.ofReal_re]
        simp [d,hyperbolicRotationDenominator]
        ring
      · rw [Complex.ofReal_im]
        simp [d,hyperbolicRotationDenominator]
    rw [hDen]
    norm_cast
    unfold hyperbolicReflectedRotationY hyperbolicEndpointRadiusSq
    have hU : 0 < 1+u^2 := by positivity
    dsimp only [A,u]
    field_simp [hy.ne']
    ring
  have hAc : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  rw [hL,hDR,hDR',hY]
  dsimp only [f,hyperbolicRotationComplexMultiplier]
  change ((q : ℂ) - (A : ℂ)/((y : ℂ)*(d+h)) - ((q : ℂ)-(A : ℂ)/((y : ℂ)*d))) /
     ((A : ℂ)/((y : ℂ)*star d*d)) = star d/d*h/(1+h/d)
  field_simp [hyc,hdc,hdh,hAc]
  ring

end SineBetaMom

end
