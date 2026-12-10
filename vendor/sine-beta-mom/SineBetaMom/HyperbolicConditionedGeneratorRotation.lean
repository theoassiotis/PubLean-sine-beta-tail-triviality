module

public import SineBetaMom.HyperbolicConditionedGeneratorDoob
public import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

open Filter
open scoped Topology

namespace SineBetaMom

/-- Real coordinate of the reflection of Li–Valkó's boundary rotation (70)
across the imaginary axis. -/
noncomputable def hyperbolicReflectedRotationX (q x y : ℝ) : ℝ :=
  q - (q^2 + 1) * (q - x) / hyperbolicEndpointRadiusSq q x y

/-- Height of Li–Valkó's boundary rotation (70), which is preserved by the
reflection across the imaginary axis. -/
noncomputable def hyperbolicReflectedRotationY (q x y : ℝ) : ℝ :=
  (q^2 + 1) * y / hyperbolicEndpointRadiusSq q x y

theorem hyperbolicReflectedRotationY_pos (q x : ℝ) {y : ℝ} (hy : 0 < y) :
    0 < hyperbolicReflectedRotationY q x y :=
  div_pos (mul_pos (by positivity) hy) (hyperbolicEndpointRadiusSq_pos q x hy)

/-- The reflected rotation is jointly twice continuously differentiable on
the upper half-plane. -/
theorem contDiffAt_hyperbolicReflectedRotation {q x y : ℝ} (hy : 0 < y) :
    ContDiffAt ℝ 2 (fun p : ℝ × ℝ => (hyperbolicReflectedRotationX q p.1 p.2,
      hyperbolicReflectedRotationY q p.1 p.2)) (x,y) := by
  have hR := (hyperbolicEndpointRadiusSq_pos q x hy).ne'
  unfold hyperbolicReflectedRotationX hyperbolicReflectedRotationY hyperbolicEndpointRadiusSq
  fun_prop (disch := exact hR)

private noncomputable def rotationDiagonal (q x y : ℝ) : ℝ :=
  (q^2 + 1) * ((q - x)^2 - y^2) / (hyperbolicEndpointRadiusSq q x y)^2

private noncomputable def rotationOffDiagonal (q x y : ℝ) : ℝ :=
  2 * (q^2 + 1) * (q - x) * y / (hyperbolicEndpointRadiusSq q x y)^2

private theorem hasDerivAt_reflectedRotationX_x {q x y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun u => hyperbolicReflectedRotationX q u y) (-rotationDiagonal q x y) x := by
  have h := (((hasDerivAt_id x).const_sub q).const_mul (q^2 + 1)).fun_div
    (hasDerivAt_hyperbolicEndpointRadiusSq_x q x y) (hyperbolicEndpointRadiusSq_pos q x hy).ne'
  refine (h.const_sub q).congr_deriv ?_
  simp only [id_eq]
  unfold rotationDiagonal hyperbolicEndpointRadiusSq
  ring

private theorem hasDerivAt_reflectedRotationX_y {q x y : ℝ} (hy : 0 < y) :
    HasDerivAt (hyperbolicReflectedRotationX q x) (rotationOffDiagonal q x y) y := by
  have h := (hasDerivAt_const y ((q^2 + 1) * (q - x))).fun_div
    (hasDerivAt_hyperbolicEndpointRadiusSq_y q x y) (hyperbolicEndpointRadiusSq_pos q x hy).ne'
  refine (h.const_sub q).congr_deriv ?_
  unfold rotationOffDiagonal
  ring

private theorem hasDerivAt_reflectedRotationY_x {q x y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun u => hyperbolicReflectedRotationY q u y) (rotationOffDiagonal q x y) x := by
  have h := (hasDerivAt_const x ((q^2 + 1) * y)).fun_div
    (hasDerivAt_hyperbolicEndpointRadiusSq_x q x y) (hyperbolicEndpointRadiusSq_pos q x hy).ne'
  refine h.congr_deriv ?_
  unfold rotationOffDiagonal
  ring

private theorem hasDerivAt_reflectedRotationY_y {q x y : ℝ} (hy : 0 < y) :
    HasDerivAt (hyperbolicReflectedRotationY q x) (rotationDiagonal q x y) y := by
  have h := ((hasDerivAt_id y).const_mul (q^2 + 1)).fun_div
    (hasDerivAt_hyperbolicEndpointRadiusSq_y q x y) (hyperbolicEndpointRadiusSq_pos q x hy).ne'
  refine h.congr_deriv ?_
  simp only [id_eq]
  unfold rotationDiagonal hyperbolicEndpointRadiusSq
  ring

private theorem hasDerivAt_rotationDiagonal_x {q x y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun u => rotationDiagonal q u y)
      (2 * (q^2 + 1) * (q - x) * ((q - x)^2 - 3 * y^2) / (hyperbolicEndpointRadiusSq q x y)^3) x := by
  have hR := (hyperbolicEndpointRadiusSq_pos q x hy).ne'
  have h := ((((hasDerivAt_id x).const_sub q).pow 2).sub_const (y^2)).const_mul (q^2 + 1)
  refine (h.fun_div ((hasDerivAt_hyperbolicEndpointRadiusSq_x q x y).pow 2)
    (pow_ne_zero _ hR)).congr_deriv ?_
  simp only [Pi.pow_apply, id_eq]
  field_simp [hR]
  unfold hyperbolicEndpointRadiusSq
  ring

private theorem hasDerivAt_rotationDiagonal_y {q x y : ℝ} (hy : 0 < y) :
    HasDerivAt (rotationDiagonal q x)
      (- (2 * (q^2 + 1) * y * (3 * (q - x)^2 - y^2) / (hyperbolicEndpointRadiusSq q x y)^3)) y := by
  have hR := (hyperbolicEndpointRadiusSq_pos q x hy).ne'
  have h := (((hasDerivAt_id y).pow 2).const_sub ((q - x)^2)).const_mul (q^2 + 1)
  refine (h.fun_div ((hasDerivAt_hyperbolicEndpointRadiusSq_y q x y).pow 2)
    (pow_ne_zero _ hR)).congr_deriv ?_
  simp only [Pi.pow_apply, id_eq]
  field_simp [hR]
  unfold hyperbolicEndpointRadiusSq
  ring

private theorem hasDerivAt_rotationOffDiagonal_x {q x y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun u => rotationOffDiagonal q u y)
      (2 * (q^2 + 1) * y * (3 * (q - x)^2 - y^2) / (hyperbolicEndpointRadiusSq q x y)^3) x := by
  have hR := (hyperbolicEndpointRadiusSq_pos q x hy).ne'
  have h := (((hasDerivAt_id x).const_sub q).const_mul (2 * (q^2 + 1))).mul_const y
  refine (h.fun_div ((hasDerivAt_hyperbolicEndpointRadiusSq_x q x y).pow 2)
    (pow_ne_zero _ hR)).congr_deriv ?_
  simp only [Pi.pow_apply, id_eq]
  field_simp [hR]
  unfold hyperbolicEndpointRadiusSq
  ring

private theorem hasDerivAt_rotationOffDiagonal_y {q x y : ℝ} (hy : 0 < y) :
    HasDerivAt (rotationOffDiagonal q x)
      (2 * (q^2 + 1) * (q - x) * ((q - x)^2 - 3 * y^2) / (hyperbolicEndpointRadiusSq q x y)^3) y := by
  have hR := (hyperbolicEndpointRadiusSq_pos q x hy).ne'
  have h := (hasDerivAt_id y).const_mul (2 * (q^2 + 1) * (q - x))
  refine (h.fun_div ((hasDerivAt_hyperbolicEndpointRadiusSq_y q x y).pow 2)
    (pow_ne_zero _ hR)).congr_deriv ?_
  simp only [Pi.pow_apply, id_eq]
  field_simp [hR]
  unfold hyperbolicEndpointRadiusSq
  ring

theorem hyperbolicReflectedRotationX_laplacian {q x y : ℝ} (hy : 0 < y) :
    deriv (deriv (fun u => hyperbolicReflectedRotationX q u y)) x +
      deriv (deriv (hyperbolicReflectedRotationX q x)) y = 0 := by
  have hxx := ((hasDerivAt_rotationDiagonal_x (q := q) (x := x) hy).neg.congr_of_eventuallyEq
    (Eventually.of_forall fun u => (hasDerivAt_reflectedRotationX_x (q := q) (x := u) hy).deriv)).deriv
  have hyy := ((hasDerivAt_rotationOffDiagonal_y (q := q) (x := x) hy).congr_of_eventuallyEq
    (by
      filter_upwards [eventually_gt_nhds hy] with u hu
      exact (hasDerivAt_reflectedRotationX_y (q := q) (x := x) hu).deriv)).deriv
  rw [hxx, hyy, neg_add_cancel]

theorem hyperbolicReflectedRotationY_laplacian {q x y : ℝ} (hy : 0 < y) :
    deriv (deriv (fun u => hyperbolicReflectedRotationY q u y)) x +
      deriv (deriv (hyperbolicReflectedRotationY q x)) y = 0 := by
  have hxx := ((hasDerivAt_rotationOffDiagonal_x (q := q) (x := x) hy).congr_of_eventuallyEq
    (Eventually.of_forall fun u => (hasDerivAt_reflectedRotationY_x (q := q) (x := u) hy).deriv)).deriv
  have hyy := ((hasDerivAt_rotationDiagonal_y (q := q) (x := x) hy).congr_of_eventuallyEq
    (by
      filter_upwards [eventually_gt_nhds hy] with u hu
      exact (hasDerivAt_reflectedRotationY_y (q := q) (x := x) hu).deriv)).deriv
  rw [hxx, hyy, add_neg_cancel]

/-- The exact coordinate drifts after rotation and reflection in the real
tilt. This evaluates the differential expression on the two coordinates. -/
theorem hyperbolicConditionedDiffusionGenerator_reflectedRotation {q δ x y : ℝ} (hy : 0 < y) :
    hyperbolicConditionedDiffusionGenerator q δ (hyperbolicReflectedRotationX q) x y = 0 ∧
    hyperbolicConditionedDiffusionGenerator q δ (hyperbolicReflectedRotationY q) x y =
      (δ + 1) * hyperbolicReflectedRotationY q x y := by
  constructor
  · unfold hyperbolicConditionedDiffusionGenerator
    rw [hyperbolicReflectedRotationX_laplacian hy,
      (hasDerivAt_reflectedRotationX_x hy).deriv, (hasDerivAt_reflectedRotationX_y hy).deriv]
    unfold hyperbolicConditionedDriftX hyperbolicConditionedDriftY rotationDiagonal rotationOffDiagonal
    ring
  · unfold hyperbolicConditionedDiffusionGenerator
    rw [hyperbolicReflectedRotationY_laplacian hy,
      (hasDerivAt_reflectedRotationY_x hy).deriv, (hasDerivAt_reflectedRotationY_y hy).deriv]
    unfold hyperbolicConditionedDriftX hyperbolicConditionedDriftY
      rotationDiagonal rotationOffDiagonal hyperbolicReflectedRotationY
    field_simp [(hyperbolicEndpointRadiusSq_pos q x hy).ne']
    unfold hyperbolicEndpointRadiusSq
    ring

/-- The two transformed coordinate drifts, expressed directly as
the conjugated differential operator `h⁻¹ L(h ·)`. -/
theorem hyperbolicEndpointDoobGenerator_reflectedRotation {q δ x y : ℝ} (hy : 0 < y) :
    hyperbolicEndpointDoobGenerator q δ (hyperbolicReflectedRotationX q) x y = 0 ∧
    hyperbolicEndpointDoobGenerator q δ (hyperbolicReflectedRotationY q) x y =
      (δ + 1) * hyperbolicReflectedRotationY q x y := by
  have hJoint := contDiffAt_hyperbolicReflectedRotation (q := q) (x := x) hy
  have hLineX : ContDiffAt ℝ 2 (fun u : ℝ => (u,y)) x := contDiffAt_id.prodMk contDiffAt_const
  have hLineY : ContDiffAt ℝ 2 (fun u : ℝ => (x,u)) y := contDiffAt_const.prodMk contDiffAt_id
  have hSlicesX := hJoint.comp x hLineX
  have hSlicesY := hJoint.comp y hLineY
  rw [hyperbolicEndpointDoobGenerator_eq_conditioned hy hSlicesX.fst hSlicesY.fst,
    hyperbolicEndpointDoobGenerator_eq_conditioned hy hSlicesX.snd hSlicesY.snd]
  exact hyperbolicConditionedDiffusionGenerator_reflectedRotation hy

/-- The covariance matrix after rotation and reflection is the identity
matrix times the squared transformed height. -/
theorem hyperbolicReflectedRotation_covariance {q x y : ℝ} (hy : 0 < y) :
    let xx := deriv (fun u => hyperbolicReflectedRotationX q u y) x
    let xy := deriv (hyperbolicReflectedRotationX q x) y
    let yx := deriv (fun u => hyperbolicReflectedRotationY q u y) x
    let yy := deriv (hyperbolicReflectedRotationY q x) y
    y^2 * (xx^2 + xy^2) = (hyperbolicReflectedRotationY q x y)^2 ∧
    y^2 * (xx*yx + xy*yy) = 0 ∧
    y^2 * (yx^2 + yy^2) = (hyperbolicReflectedRotationY q x y)^2 := by
  dsimp only
  rw [(hasDerivAt_reflectedRotationX_x hy).deriv, (hasDerivAt_reflectedRotationX_y hy).deriv,
    (hasDerivAt_reflectedRotationY_x hy).deriv, (hasDerivAt_reflectedRotationY_y hy).deriv]
  have hDiag : y^2 * ((rotationDiagonal q x y)^2 + (rotationOffDiagonal q x y)^2) =
      (hyperbolicReflectedRotationY q x y)^2 := by
    unfold rotationDiagonal rotationOffDiagonal hyperbolicReflectedRotationY
    field_simp [(hyperbolicEndpointRadiusSq_pos q x hy).ne']
    unfold hyperbolicEndpointRadiusSq
    ring
  refine ⟨by simpa only [neg_sq] using hDiag, by ring, ?_⟩
  rwa [add_comm]

/-- The deterministic Li–Valkó coordinate rotation sends the initial upper
half-plane point to itself, also after horizontal reflection. -/
theorem hyperbolicReflectedRotation_initial (q : ℝ) :
    hyperbolicReflectedRotationX q 0 1 = 0 ∧ hyperbolicReflectedRotationY q 0 1 = 1 := by
  have hq : q^2 + 1 ≠ 0 := (by positivity : (0 : ℝ) < q^2 + 1).ne'
  constructor
  · unfold hyperbolicReflectedRotationX hyperbolicEndpointRadiusSq
    simp only [sub_zero, one_pow]
    field_simp [hq]
    ring
  · unfold hyperbolicReflectedRotationY hyperbolicEndpointRadiusSq
    simp [hq]

/-- The complex boundary rotation in equation (70) has the opposite
horizontal coordinate under reflection and the same height. -/
theorem hyperbolicReflectedRotation_eq_reflection_liValko {q x y : ℝ} (hy : 0 < y) :
    let z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
    let rotated : ℂ := ((q : ℂ) * z + 1) / ((q : ℂ) - z)
    rotated.re = -hyperbolicReflectedRotationX q x y ∧
      rotated.im = hyperbolicReflectedRotationY q x y := by
  dsimp only
  have hNorm : Complex.normSq ((q : ℂ) - ((x : ℂ) + (y : ℂ) * Complex.I)) =
      hyperbolicEndpointRadiusSq q x y := by
    simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, hyperbolicEndpointRadiusSq, pow_two]
  constructor
  · rw [Complex.div_re, hNorm]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, Complex.mul_im, Complex.add_im, Complex.sub_im,
      Complex.one_re, Complex.one_im, mul_zero, zero_mul, sub_zero, add_zero, zero_add, mul_one]
    unfold hyperbolicReflectedRotationX
    field_simp [(hyperbolicEndpointRadiusSq_pos q x hy).ne']
    unfold hyperbolicEndpointRadiusSq
    ring
  · rw [Complex.div_im, hNorm]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, Complex.mul_im, Complex.add_im, Complex.sub_im,
      Complex.one_re, Complex.one_im, mul_zero, zero_mul, sub_zero, add_zero, zero_add, mul_one]
    unfold hyperbolicReflectedRotationY
    ring

/-- The two explicit real drifts combine to the complex drift of
Li–Valkó (72) before rotation, at real tilt. -/
theorem hyperbolicConditionedDrift_eq_liValko {q δ x y : ℝ} :
    let z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
    let zConj : ℂ := (x : ℂ) - (y : ℂ) * Complex.I
    let drift : ℂ := (y : ℂ) * (Complex.I * ((δ + 1 : ℝ) : ℂ) *
      ((z - (q : ℂ)) / (zConj - (q : ℂ))))
    drift.re = hyperbolicConditionedDriftX q δ x y ∧ drift.im = hyperbolicConditionedDriftY q δ x y := by
  dsimp only
  have hNorm : Complex.normSq (((x : ℂ) - (y : ℂ) * Complex.I) - (q : ℂ)) =
      hyperbolicEndpointRadiusSq q x y := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_zero, add_zero]
    unfold hyperbolicEndpointRadiusSq
    ring
  constructor <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im, hNorm,
      Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul, mul_zero, mul_one, one_mul,
      zero_add, add_zero, sub_zero, zero_sub]
  · unfold hyperbolicConditionedDriftX
    ring
  · unfold hyperbolicConditionedDriftY
    ring

end SineBetaMom

end
