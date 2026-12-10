module

public import SineBetaMom.DiracGreenEigenfunction
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

@[expose] public section

open Filter Matrix
open scoped Matrix Topology

namespace SineBetaMom

/-- Translate and dilate the upper half-plane path, sending `a + i*b` to `i`. -/
noncomputable def diracAffineNormalize (P : DiracPath) (a b : ℝ) : DiracPath where
  x t := (P.x t - a) / b
  y t := P.y t / b
  endpoint := (P.endpoint-a) / b

/-- The corresponding change of a canonical solution vector. -/
def diracAffineVector (a b : ℝ) (v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![v 0-a*v 1, b*v 1]

theorem diracAffineVector_leftBoundary (a b : ℝ) :
    diracAffineVector a b diracLeftBoundary = diracLeftBoundary := by
  ext i
  fin_cases i <;> simp [diracAffineVector, diracLeftBoundary]

theorem diracAffineVector_inverse {a b : ℝ} (hb : b ≠ 0) (v : Fin 2 → ℝ) :
    diracAffineVector (-a/b) b⁻¹ (diracAffineVector a b v) = v := by
  ext i
  fin_cases i <;> simp [diracAffineVector] <;> field_simp <;> ring

/-- The Hamiltonian in scalar form at a positive height. -/
theorem diracHamiltonian_eq_explicit {P : DiracPath} {t : ℝ} (ht : 0 < P.y t) :
    diracHamiltonian P t =
      (2*P.y t)⁻¹ • !![1, -(P.x t); -(P.x t), (P.x t)^2+(P.y t)^2] := by
  let r := Real.sqrt (2*P.y t)
  have hr : r⁻¹ ^ 2 = (2*P.y t)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by positivity : 0 ≤ 2*P.y t)]
  change (r⁻¹ • !![(1 : ℝ), -(P.x t); 0, P.y t])ᵀ *
    (r⁻¹ • !![(1 : ℝ), -(P.x t); 0, P.y t]) = _
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_two, hr]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, pow_two]

theorem diracCanonicalRHS_eq_components {P : DiracPath} {t : ℝ} (ht : 0 < P.y t)
    (z : ℝ) (v : Fin 2 → ℝ) :
    diracCanonicalRHS P z t v =
      ![z * (-(P.x t) * v 0 + ((P.x t)^2 + (P.y t)^2) * v 1) / (2*P.y t),
        z * (-v 0 + P.x t * v 1) / (2*P.y t)] := by
  rw [diracCanonicalRHS, diracHamiltonian_eq_explicit ht]
  ext i
  fin_cases i <;>
    simp [diracJ, Matrix.mulVec, dotProduct, Fin.sum_univ_two, div_eq_mul_inv] <;> ring

/-- Affine changes in the driving path commute with the canonical equation. -/
theorem diracCanonicalRHS_affineNormalize {P : DiracPath} {t a b : ℝ} (ht : 0 < P.y t) (hb : 0 < b)
    (z : ℝ) (v : Fin 2 → ℝ) :
    diracCanonicalRHS (diracAffineNormalize P a b) z t (diracAffineVector a b v) =
      diracAffineVector a b (diracCanonicalRHS P z t v) := by
  have ht' : 0 < (diracAffineNormalize P a b).y t := div_pos ht hb
  rw [diracCanonicalRHS_eq_components ht' z, diracCanonicalRHS_eq_components ht z]
  ext i
  fin_cases i <;> simp [diracAffineVector, diracAffineNormalize]
  all_goals field_simp [ht.ne', hb.ne']
  all_goals ring

theorem hasDerivAt_diracAffineVector {F : ℝ → Fin 2 → ℝ} {v : Fin 2 → ℝ} {t : ℝ}
    (h : HasDerivAt F v t) (a b : ℝ) :
    HasDerivAt (fun u => diracAffineVector a b (F u)) (diracAffineVector a b v) t := by
  apply hasDerivAt_pi.mpr
  intro i
  have hD := hasDerivAt_pi.mp h
  fin_cases i
  · exact (hD 0).sub ((hD 1).const_mul a)
  · exact (hD 1).const_mul b

theorem hasDerivAt_diracCanonicalRHS_affineNormalize {P : DiracPath} {t a b z : ℝ}
    (ht : 0 < P.y t) (hb : 0 < b) {F : ℝ → Fin 2 → ℝ}
    (h : HasDerivAt F (diracCanonicalRHS P z t (F t)) t) :
    HasDerivAt (fun u => diracAffineVector a b (F u))
      (diracCanonicalRHS (diracAffineNormalize P a b) z t (diracAffineVector a b (F t))) t := by
  rw [diracCanonicalRHS_affineNormalize ht hb]
  exact hasDerivAt_diracAffineVector h a b

theorem continuous_diracAffineVector (a b : ℝ) : Continuous (diracAffineVector a b) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact (continuous_apply 0).sub (continuous_const.mul (continuous_apply 1))
  · exact continuous_const.mul (continuous_apply 1)

theorem tendsto_diracAffineVector_leftBoundary {ι : Type*} {l : Filter ι} {F : ι → Fin 2 → ℝ}
    (h : Tendsto F l (𝓝 diracLeftBoundary)) (a b : ℝ) :
    Tendsto (fun t => diracAffineVector a b (F t)) l (𝓝 diracLeftBoundary) := by
  simpa only [Function.comp_def, diracAffineVector_leftBoundary] using
    (continuous_diracAffineVector a b).continuousAt.tendsto.comp h

/-- The two coordinates in the unscaled frame used in the stochastic
canonical equation. Their direction is unchanged by affine normalization. -/
def diracUnscaledCoordinates (P : DiracPath) (t : ℝ) (v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![v 0 - P.x t * v 1, P.y t * v 1]

theorem diracUnscaledCoordinates_affineNormalize {P : DiracPath} {t a b : ℝ} (hb : b ≠ 0) (v : Fin 2 → ℝ) :
    diracUnscaledCoordinates (diracAffineNormalize P a b) t (diracAffineVector a b v) =
      diracUnscaledCoordinates P t v := by
  ext i
  fin_cases i <;> simp [diracUnscaledCoordinates, diracAffineNormalize, diracAffineVector]
  all_goals field_simp [hb]
  all_goals ring

theorem diracUnscaledCoordinates_eq_at_anchor {P : DiracPath} {t : ℝ} (ht : P.y t ≠ 0)
    (v : Fin 2 → ℝ) :
    diracUnscaledCoordinates P t v = diracAffineVector (P.x t) (P.y t) v := rfl

end SineBetaMom

end
