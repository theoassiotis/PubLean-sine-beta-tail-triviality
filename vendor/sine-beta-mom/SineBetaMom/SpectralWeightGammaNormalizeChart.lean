module

public import SineBetaMom.SpectralWeightGammaLaw
public import SineBetaMom.ChartDensityChange
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FunProp

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace SineBetaMom

/-- Total mass and the first n normalized weights. -/
noncomputable def spectralGammaNormalize {n : ℕ} (w : Fin (n + 1) → ℝ) :
    ℝ × SpectralWeightCoordinates n :=
  (∑ i, w i, fun i => w i.castSucc / ∑ j, w j)

/-- Restore the raw positive weights from mass and free simplex coordinates. -/
noncomputable def spectralGammaUnnormalize {n : ℕ} (p : ℝ × SpectralWeightCoordinates n) :
    Fin (n + 1) → ℝ := fun i => p.1 * spectralWeights p.2 i

theorem measurable_spectralGammaNormalize (n : ℕ) :
    Measurable (spectralGammaNormalize (n := n)) := by
  unfold spectralGammaNormalize
  fun_prop

theorem continuous_spectralGammaUnnormalize (n : ℕ) :
    Continuous (spectralGammaUnnormalize (n := n)) := by
  apply continuous_pi
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [spectralGammaUnnormalize, spectralWeights_last]
    fun_prop
  · simp only [spectralGammaUnnormalize, spectralWeights_castSucc]
    fun_prop

theorem spectralGammaUnnormalize_sum {n : ℕ} (p : ℝ × SpectralWeightCoordinates n) :
    ∑ i, spectralGammaUnnormalize p i = p.1 := by
  simp only [spectralGammaUnnormalize, ← Finset.mul_sum, spectralWeights_sum, mul_one]

theorem spectralGammaNormalize_unnormalize {n : ℕ} {p : ℝ × SpectralWeightCoordinates n}
    (hp : p.1 ≠ 0) : spectralGammaNormalize (spectralGammaUnnormalize p) = p := by
  apply Prod.ext
  · exact spectralGammaUnnormalize_sum p
  · funext i
    change spectralGammaUnnormalize p i.castSucc / (∑ j, spectralGammaUnnormalize p j) = p.2 i
    rw [spectralGammaUnnormalize_sum]
    simpa only [spectralGammaUnnormalize, spectralWeights_castSucc] using mul_div_cancel_left₀ (p.2 i) hp

theorem spectralGammaUnnormalize_normalize {n : ℕ} {w : Fin (n + 1) → ℝ}
    (hw : (∑ i, w i) ≠ 0) : spectralGammaUnnormalize (spectralGammaNormalize w) = w := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [spectralGammaUnnormalize, spectralGammaNormalize, spectralWeights_last]
    change (∑ i, w i) * (1 - ∑ j : Fin n, w j.castSucc / ∑ i, w i) = w (Fin.last n)
    rw [← Finset.sum_div]
    field_simp
    rw [Fin.sum_univ_castSucc]
    ring
  · simp only [spectralGammaUnnormalize, spectralGammaNormalize, spectralWeights_castSucc]
    exact mul_div_cancel₀ _ hw

theorem spectralGammaNormalize_mem {n : ℕ} {w : Fin (n + 1) → ℝ}
    (hw : w ∈ spectralGammaPositiveWeightSet (n + 1)) :
    spectralGammaNormalize w ∈ Ioi 0 ×ˢ spectralSimplex n := by
  have hw' : ∀ i, 0 < w i := fun i => hw i (mem_univ i)
  have hs : 0 < ∑ i, w i := Finset.sum_pos (fun i _ => hw' i) Finset.univ_nonempty
  refine ⟨hs, ?_⟩
  apply (spectralWeights_pos_iff _).mp
  have hInv := spectralGammaUnnormalize_normalize hs.ne'
  intro i
  have hi := congrFun hInv i
  change (∑ j, w j) * spectralWeights (spectralGammaNormalize w).2 i = w i at hi
  exact (mul_pos_iff_of_pos_left hs).mp (hi ▸ hw' i)

theorem spectralGammaUnnormalize_mem {n : ℕ} {p : ℝ × SpectralWeightCoordinates n}
    (hp : p ∈ Ioi 0 ×ˢ spectralSimplex n) :
    spectralGammaUnnormalize p ∈ spectralGammaPositiveWeightSet (n + 1) := by
  intro i _
  exact mul_pos hp.1 ((spectralWeights_pos_iff p.2).mpr hp.2 i)

/-- The last real coordinate stores mass and the first n coordinates store proportions. -/
noncomputable def spectralGammaNormalizeCoordinateEquiv (n : ℕ) :
    (Fin (n + 1) → ℝ) ≃ᵐ (ℝ × SpectralWeightCoordinates n) :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)

@[simp] theorem spectralGammaNormalizeCoordinateEquiv_apply {n : ℕ}
    (x : Fin (n + 1) → ℝ) :
    spectralGammaNormalizeCoordinateEquiv n x = (x (Fin.last n), fun i => x i.castSucc) := by
  simp [spectralGammaNormalizeCoordinateEquiv, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
  exact Fin.init_def

theorem volume_preserving_spectralGammaNormalizeCoordinateEquiv (n : ℕ) :
    MeasurePreserving (spectralGammaNormalizeCoordinateEquiv n) :=
  volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)

noncomputable def spectralGammaNormalizeDomain (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  spectralGammaNormalizeCoordinateEquiv n ⁻¹' (Ioi 0 ×ˢ spectralSimplex n)

/-- The inverse chart in one ambient real coordinate space. -/
noncomputable def spectralGammaUnnormalizeChart {n : ℕ} (x : Fin (n + 1) → ℝ) :
    Fin (n + 1) → ℝ :=
  spectralGammaUnnormalize (spectralGammaNormalizeCoordinateEquiv n x)


noncomputable def spectralGammaUnnormalizeDeriv {n : ℕ} (x : Fin (n + 1) → ℝ) :
    (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  ContinuousLinearMap.pi (Fin.lastCases
    ((1 - ∑ i : Fin n, x i.castSucc) • ContinuousLinearMap.proj (Fin.last n) -
      x (Fin.last n) • ∑ i : Fin n, ContinuousLinearMap.proj i.castSucc)
    (fun i => x (Fin.last n) • ContinuousLinearMap.proj i.castSucc +
      x i.castSucc • ContinuousLinearMap.proj (Fin.last n)))

@[simp] theorem spectralGammaUnnormalizeDeriv_castSucc {n : ℕ}
    (x y : Fin (n + 1) → ℝ) (i : Fin n) :
    spectralGammaUnnormalizeDeriv x y i.castSucc =
      x (Fin.last n) * y i.castSucc + x i.castSucc * y (Fin.last n) := by
  simp [spectralGammaUnnormalizeDeriv]

@[simp] theorem spectralGammaUnnormalizeDeriv_last {n : ℕ}
    (x y : Fin (n + 1) → ℝ) :
    spectralGammaUnnormalizeDeriv x y (Fin.last n) =
      (1 - ∑ i : Fin n, x i.castSucc) * y (Fin.last n) -
        x (Fin.last n) * ∑ i : Fin n, y i.castSucc := by
  simp [spectralGammaUnnormalizeDeriv, sum_apply]

theorem hasFDerivAt_spectralGammaUnnormalizeChart {n : ℕ} (x : Fin (n + 1) → ℝ) :
    HasFDerivAt spectralGammaUnnormalizeChart (spectralGammaUnnormalizeDeriv x) x := by
  unfold spectralGammaUnnormalizeDeriv
  apply hasFDerivAt_pi.mpr
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.lastCases_last]
    have h := (hasFDerivAt_apply (𝕜 := ℝ) (Fin.last n) x).mul
      ((hasFDerivAt_const (1 : ℝ) x).sub
        (HasFDerivAt.fun_sum (u := Finset.univ) (fun (j : Fin n) _ => hasFDerivAt_apply (𝕜 := ℝ) j.castSucc x)))
    convert h using 1
    · funext y
      simp [spectralGammaUnnormalizeChart, spectralGammaUnnormalize, spectralWeights_last]
    · simp [sub_eq_add_neg, add_comm]
  · simp only [Fin.lastCases_castSucc]
    convert (hasFDerivAt_apply (𝕜 := ℝ) (Fin.last n) x).mul (hasFDerivAt_apply (𝕜 := ℝ) j.castSucc x) using 1
    funext y
    simp [spectralGammaUnnormalizeChart, spectralGammaUnnormalize, spectralWeights_castSucc]

theorem spectralGammaUnnormalizeDeriv_sum {n : ℕ} (x y : Fin (n + 1) → ℝ) :
    ∑ i, spectralGammaUnnormalizeDeriv x y i = y (Fin.last n) := by
  rw [Fin.sum_univ_castSucc]
  simp only [spectralGammaUnnormalizeDeriv_castSucc, spectralGammaUnnormalizeDeriv_last,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

theorem det_spectralGammaUnnormalizeDeriv {n : ℕ} (x : Fin (n + 1) → ℝ) :
    (spectralGammaUnnormalizeDeriv x).det = x (Fin.last n) ^ n := by
  classical
  let M := LinearMap.toMatrix' (spectralGammaUnnormalizeDeriv x).toLinearMap
  let U := M.updateRow (Fin.last n) (Pi.single (Fin.last n) 1)
  have hEntry (i : Fin n) (j : Fin (n + 1)) :
      M i.castSucc j = x (Fin.last n) * (Pi.single j 1 : Fin (n + 1) → ℝ) i.castSucc +
        x i.castSucc * (Pi.single j 1 : Fin (n + 1) → ℝ) (Fin.last n) := by
    change spectralGammaUnnormalizeDeriv x (Pi.single j 1) i.castSucc = _
    exact spectralGammaUnnormalizeDeriv_castSucc x _ i
  have hSum (j : Fin (n + 1)) : ∑ i, M i j = (Pi.single (Fin.last n) 1 : Fin (n + 1) → ℝ) j := by
    change (∑ i, spectralGammaUnnormalizeDeriv x (Pi.single j 1) i) = _
    rw [spectralGammaUnnormalizeDeriv_sum]
    simp [Pi.single_apply, eq_comm]
  have hDet : U.det = M.det := by
    have h := Matrix.det_updateRow_sum M (Fin.last n) (fun _ => (1 : ℝ))
    have hS : (∑ i, (1 : ℝ) • M i) = Pi.single (Fin.last n) 1 := by
      ext j
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, one_mul] using hSum j
    rw [hS, one_smul] at h
    exact h
  have hTri : U.IsUpperTriangular := by
    intro i j
    change j < i → U i j = 0
    refine Fin.lastCases ?_ (fun k => ?_) i
    · intro hji
      change (M.updateRow (Fin.last n) (Pi.single (Fin.last n) 1)) (Fin.last n) j = 0
      rw [Matrix.updateRow_self]
      simp [(ne_of_lt hji).symm]
    · intro hji
      have hk : k.castSucc ≠ Fin.last n := Fin.castSucc_ne_last k
      have hj : j ≠ Fin.last n := by intro h; subst j; exact (not_lt_of_ge (Fin.le_last _)) hji
      have hkj : k.castSucc ≠ j := (ne_of_lt hji).symm
      change (M.updateRow (Fin.last n) (Pi.single (Fin.last n) 1)) k.castSucc j = 0
      rw [Matrix.updateRow_ne hk, hEntry]
      simp [hkj, hj.symm]
  change (spectralGammaUnnormalizeDeriv x).toLinearMap.det = _
  rw [← LinearMap.det_toMatrix']
  change M.det = _
  rw [← hDet, Matrix.det_of_isUpperTriangular hTri, Fin.prod_univ_castSucc]
  have hDiag (i : Fin n) : U i.castSucc i.castSucc = x (Fin.last n) := by
    change (M.updateRow (Fin.last n) (Pi.single (Fin.last n) 1)) i.castSucc i.castSucc = _
    rw [Matrix.updateRow_ne (Fin.castSucc_ne_last i), hEntry]
    simp [(Fin.castSucc_ne_last i).symm]
  have hLast : U (Fin.last n) (Fin.last n) = 1 := by
    change (M.updateRow (Fin.last n) (Pi.single (Fin.last n) 1)) (Fin.last n) (Fin.last n) = 1
    rw [Matrix.updateRow_self]
    simp
  simp only [hDiag, hLast, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_one]

end SineBetaMom

end
