module

public import SineBetaMom.FiniteJacobiDiracTransfer
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

open Matrix

namespace SineBetaMom

/-- The symplectic matrix used in the Dirac equation (23). -/
def finiteJacobiJ : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; 1, 0]

/-- The canonical-system coefficient `Xᵀ X/(2y)` on one cell. -/
noncomputable def finiteJacobiHamiltonian (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / (2 * (y : ℂ))) • ((finiteJacobiX x y)ᵀ * finiteJacobiX x y)

theorem finiteJacobiHamiltonian_eq_entries (x y : ℝ) :
    finiteJacobiHamiltonian x y =
      !![1 / (2*(y:ℂ)), -(x:ℂ) / (2*(y:ℂ));
        -(x:ℂ) / (2*(y:ℂ)), ((x:ℂ)^2+(y:ℂ)^2) / (2*(y:ℂ))] := by
  ext i j
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  all_goals simp [finiteJacobiHamiltonian, finiteJacobiX, Matrix.mul_apply,
    Fin.sum_univ_two, div_eq_mul_inv]
  all_goals ring

private theorem finiteJacobiJ_mul_J :
    finiteJacobiJ * finiteJacobiJ = -(1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [finiteJacobiJ, Matrix.mul_fin_two]
  ext i j
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  all_goals simp

private theorem finiteJacobiNegJ_eq :
    -finiteJacobiJ = !![0, 1; -1, 0] := by
  ext i j
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  all_goals simp [finiteJacobiJ]

/-- The rotation generator after the affine coordinate change. -/
theorem finiteJacobiXInv_mul_negJ_mul_X (x y : ℝ) (hy : y ≠ 0) :
    finiteJacobiXInv x y * (-finiteJacobiJ * finiteJacobiX x y) =
      (-2 : ℂ) • (finiteJacobiJ * finiteJacobiHamiltonian x y) := by
  have hy' : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy
  rw [finiteJacobiNegJ_eq, finiteJacobiHamiltonian_eq_entries, finiteJacobiJ,
    finiteJacobiXInv, finiteJacobiX]
  simp only [Matrix.mul_fin_two]
  ext i j
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  all_goals simp
  all_goals field_simp
  all_goals ring

private theorem hasDerivAt_mulVec_const {p : ℂ → Fin 2 → ℂ} {p' : Fin 2 → ℂ} {t : ℂ}
    (h : HasDerivAt p p' t) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    HasDerivAt (fun t' => M *ᵥ p t') (M *ᵥ p') t := by
  rw [hasDerivAt_pi] at h ⊢
  intro i
  simp only [Matrix.mulVec, dotProduct]
  apply HasDerivAt.fun_sum
  intro j _
  exact (h j).const_mul (M i j)

private theorem hasDerivAt_finiteJacobiRotation_mulVec (p : Fin 2 → ℂ) (t : ℂ) :
    HasDerivAt (fun t' => finiteJacobiRotation t' *ᵥ p)
      ((-finiteJacobiJ) *ᵥ (finiteJacobiRotation t *ᵥ p)) t := by
  apply hasDerivAt_pi.mpr
  intro i
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · have h := ((Complex.hasDerivAt_cos t).mul_const (p 0)).add
        ((Complex.hasDerivAt_sin t).mul_const (p 1))
    change HasDerivAt (fun s => Complex.cos s * p 0 + Complex.sin s * p 1)
      (-Complex.sin t * p 0 + Complex.cos t * p 1) t at h
    simpa [finiteJacobiRotation, finiteJacobiJ, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
  · have h := ((Complex.hasDerivAt_sin t).neg.mul_const (p 0)).add
        ((Complex.hasDerivAt_cos t).mul_const (p 1))
    change HasDerivAt (fun s => -Complex.sin s * p 0 + Complex.cos s * p 1)
      (-Complex.cos t * p 0 + -Complex.sin t * p 1) t at h
    simpa [finiteJacobiRotation, finiteJacobiJ, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, neg_add, add_comm] using h

/-- Continuous propagation inside one cell. The complex time variable is
also useful for encoding differentiation along real time. -/
noncomputable def finiteJacobiCellSolution (x y : ℝ) (z a : ℂ) (p : Fin 2 → ℂ)
    (t : ℂ) : Fin 2 → ℂ :=
  finiteJacobiCanonicalStep x y ((z/2) * (t-a)) *ᵥ p

/-- The exact derivative on a constant-height cell. In the source
convention this is `H' = -z J R H`. -/
theorem hasDerivAt_finiteJacobiCellSolution (x y : ℝ) (hy : y ≠ 0)
    (z a : ℂ) (p : Fin 2 → ℂ) (t : ℂ) :
    HasDerivAt (finiteJacobiCellSolution x y z a p)
      ((-z) • (finiteJacobiJ *ᵥ (finiteJacobiHamiltonian x y *ᵥ
        finiteJacobiCellSolution x y z a p t))) t := by
  let θ (s : ℂ) := (z/2) * (s-a)
  let H := finiteJacobiCellSolution x y z a p
  let X := finiteJacobiX x y
  let Xinv := finiteJacobiXInv x y
  have hθ : HasDerivAt θ (z/2) t := by
    simpa only [θ, mul_one, id_eq] using ((hasDerivAt_id t).sub_const a).const_mul (z/2)
  have hRot := (hasDerivAt_finiteJacobiRotation_mulVec (X *ᵥ p) (θ t)).scomp t hθ
  have h := hasDerivAt_mulVec_const hRot Xinv
  have hLift : X *ᵥ H t = finiteJacobiRotation (θ t) *ᵥ (X *ᵥ p) := by
    simp only [H, finiteJacobiCellSolution, Matrix.mulVec_mulVec]
    change ((finiteJacobiX x y) * finiteJacobiCanonicalStep x y (θ t)) *ᵥ p =
      (finiteJacobiRotation (θ t) * X) *ᵥ p
    rw [finiteJacobiX_mul_canonicalStep x y _ hy]
  have hDerivative :
      Xinv *ᵥ ((z/2) • ((-finiteJacobiJ) *ᵥ
        (finiteJacobiRotation (θ t) *ᵥ (X *ᵥ p)))) =
        (-z) • (finiteJacobiJ *ᵥ (finiteJacobiHamiltonian x y *ᵥ H t)) := by
    rw [Matrix.mulVec_smul, ← hLift]
    simp only [Matrix.mulVec_mulVec]
    change (z / 2) • ((finiteJacobiXInv x y * (-finiteJacobiJ * finiteJacobiX x y)) *ᵥ H t) = _
    rw [finiteJacobiXInv_mul_negJ_mul_X x y hy, Matrix.smul_mulVec, smul_smul,
      show (z/2) * (-2 : ℂ) = -z by ring]
  rw [hDerivative] at h
  convert h using 1
  funext s
  simp only [finiteJacobiCellSolution, finiteJacobiCanonicalStep, Matrix.mulVec_mulVec,
    Function.comp_def, θ, Xinv, X]

/-- The canonical-system equation in the form `J H' = z R H`. -/
theorem finiteJacobiCellSolution_dirac (x y : ℝ) (hy : y ≠ 0)
    (z a : ℂ) (p : Fin 2 → ℂ) (t : ℂ) :
    finiteJacobiJ *ᵥ deriv (finiteJacobiCellSolution x y z a p) t =
      z • (finiteJacobiHamiltonian x y *ᵥ finiteJacobiCellSolution x y z a p t) := by
  rw [(hasDerivAt_finiteJacobiCellSolution x y hy z a p t).deriv, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, finiteJacobiJ_mul_J]
  simp only [Matrix.one_mulVec, Matrix.neg_mulVec, neg_smul, smul_neg, neg_neg]

end SineBetaMom

end
