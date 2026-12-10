module

public import SineBetaMom.FiniteJacobiCanonicalReal

@[expose] public section

open Matrix Set Filter MeasureTheory
open scoped Topology

namespace SineBetaMom

theorem diracHamiltonian_eq_entries_of_pos {P : DiracPath} {t : ℝ} (hy : 0 < P.y t) :
    diracHamiltonian P t =
      !![1 / (2 * P.y t), -P.x t / (2 * P.y t);
        -P.x t / (2 * P.y t), ((P.x t)^2 + (P.y t)^2) / (2 * P.y t)] := by
  have hScale : (√(2 * P.y t))⁻¹ * (√(2 * P.y t))⁻¹ = 1 / (2 * P.y t) := by
    rw [← mul_inv, ← pow_two, Real.sq_sqrt (by positivity : 0 ≤ 2 * P.y t)]
    simp only [one_div]
  unfold diracHamiltonian diracFrame
  rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hScale]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, div_eq_mul_inv] <;> ring

theorem diracFrame_finiteJacobiDiracPath_eq_cell {N k : ℕ} (hN : 0 < N) (γ : ℕ → ℂ)
    (hk : k < N) {t : ℝ} (ht : t ∈ Ico ((k : ℝ) / N) (((k + 1 : ℕ) : ℝ) / N)) :
    diracFrame (finiteJacobiDiracPath γ N) t =
      (√(2 * (finiteJacobiWalk γ k).2))⁻¹ •
        !![1, -(finiteJacobiWalk γ k).1; 0, (finiteJacobiWalk γ k).2] := by
  rw [diracFrame, (finiteJacobiDiracPath_eq_cell hN γ hk ht).1,
    (finiteJacobiDiracPath_eq_cell hN γ hk ht).2]

private theorem finiteJacobi_generator_re {P : DiracPath} {t : ℝ} (hy : 0 < P.y t)
    (z : ℝ) (p : Fin 2 → ℂ) :
    (fun i => (((-(z : ℂ)) • (finiteJacobiJ *ᵥ
      (finiteJacobiHamiltonian (P.x t) (P.y t) *ᵥ p))) i).re) =
      (-z) • (diracJ *ᵥ (diracHamiltonian P t *ᵥ (fun i => (p i).re))) := by
  have hH : finiteJacobiHamiltonian (P.x t) (P.y t) =
      (fun i j => ((diracHamiltonian P t i j : ℝ) : ℂ)) := by
    rw [finiteJacobiHamiltonian_eq_entries, diracHamiltonian_eq_entries_of_pos hy]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> push_cast <;> rfl
  rw [hH]
  ext i
  fin_cases i <;>
    simp [finiteJacobiJ, diracJ, Matrix.mulVec, dotProduct, Matrix.vecMul, Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re] <;> ring

theorem hasDerivAt_finiteJacobiCanonicalReal_of_mem_cell {N : ℕ} (hN : 0 < N)
    (γ : ℕ → ℂ) (hDisk : ∀ k, k + 1 < N → ‖γ k‖ < 1) {k : ℕ} (hk : k < N)
    (z : ℝ) {t : ℝ} (ht : t ∈ Ioo ((k : ℝ) / N) (((k + 1 : ℕ) : ℝ) / N)) :
    HasDerivAt (finiteJacobiCanonicalReal γ N z)
      ((-z) • (diracJ *ᵥ (diracHamiltonian (finiteJacobiDiracPath γ N) t *ᵥ
        finiteJacobiCanonicalReal γ N z t))) t := by
  have hy : (finiteJacobiWalk γ k).2 ≠ 0 :=
    (finiteJacobiWalk_y_pos γ (fun j hj => hDisk j (by omega))).ne'
  have hComplex := hasDerivAt_finiteJacobiCellSolution_real
    (finiteJacobiWalk γ k).1 (finiteJacobiWalk γ k).2 hy (z : ℂ) ((k : ℝ) / N)
    (finiteJacobiDiracNode γ ((z : ℂ) / (2 * (N : ℂ))) k) t
  have hReal : HasDerivAt (finiteJacobiCellReal γ N k z)
      (fun i => (((-(z : ℂ)) • (finiteJacobiJ *ᵥ
        (finiteJacobiHamiltonian (finiteJacobiWalk γ k).1 (finiteJacobiWalk γ k).2 *ᵥ
          finiteJacobiCellPath γ N k (z : ℂ) t))) i).re) t := by
    apply hasDerivAt_pi.mpr
    intro i
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_pi.mp hComplex) i)
  have hIoo : ∀ᶠ s in 𝓝 t, s ∈ Ioo ((k : ℝ) / N) (((k + 1 : ℕ) : ℝ) / N) :=
    isOpen_Ioo.mem_nhds ht
  have hLoc : finiteJacobiCanonicalReal γ N z =ᶠ[𝓝 t] finiteJacobiCellReal γ N k z :=
    hIoo.mono fun s hs =>
      finiteJacobiCanonicalReal_eq_cell hN γ hDisk hk z (Ioo_subset_Icc_self hs)
  have he := finiteJacobiDiracPath_eq_cell hN γ hk (Ioo_subset_Ico_self ht)
  have hGen := finiteJacobi_generator_re (finiteJacobiDiracPath_y_pos γ hN hDisk t)
    z (finiteJacobiCellPath γ N k (z : ℂ) t)
  rw [he.1, he.2] at hGen
  rw [hGen] at hReal
  have hValue := finiteJacobiCanonicalReal_eq_cell hN γ hDisk hk z (Ioo_subset_Icc_self ht)
  change HasDerivAt (finiteJacobiCellReal γ N k z)
    ((-z) • (diracJ *ᵥ (diracHamiltonian (finiteJacobiDiracPath γ N) t *ᵥ
      finiteJacobiCellReal γ N k z t))) t at hReal
  rw [← hValue] at hReal
  exact hReal.congr_of_eventuallyEq hLoc

/-- The real first-order canonical equation holds away from the finite mesh,
hence almost everywhere in physical time. -/
theorem ae_hasDerivAt_finiteJacobiCanonicalReal (γ : ℕ → ℂ) {N : ℕ} (hN : 0 < N)
    (hDisk : ∀ k, k + 1 < N → ‖γ k‖ < 1) (z : ℝ) :
    ∀ᵐ t ∂volume, t ∈ Ioo (0 : ℝ) 1 →
      HasDerivAt (finiteJacobiCanonicalReal γ N z)
        ((-z) • (diracJ *ᵥ (diracHamiltonian (finiteJacobiDiracPath γ N) t *ᵥ
          finiteJacobiCanonicalReal γ N z t))) t := by
  have hNoMesh : ∀ᵐ t ∂(volume : Measure ℝ), ∀ k : ℕ, t ≠ (k : ℝ) / N := by
    apply ae_all_iff.2
    intro k
    simp only [ae_iff, not_not, setOf_eq_eq_singleton, measure_singleton]
  filter_upwards [hNoMesh] with t hNo ht
  let k := finiteJacobiCellIndex N t
  have hk : k < N := finiteJacobiCellIndex_lt hN t
  have hNR : 0 < (N : ℝ) := by positivity
  have hIndex := finiteJacobiCellIndex_eq_floor hN (Ioo_subset_Ico_self ht)
  have hLeft : (k : ℝ) / N ≤ t := by
    apply (div_le_iff₀ hNR).2
    dsimp only [k]
    rw [hIndex]
    simpa only [mul_comm t (N : ℝ)] using Nat.floor_le (mul_nonneg hNR.le ht.1.le)
  have hRight : t < ((k + 1 : ℕ) : ℝ) / N := by
    apply (lt_div_iff₀ hNR).2
    dsimp only [k]
    rw [hIndex]
    simpa only [mul_comm t (N : ℝ)] using Nat.lt_succ_floor ((N : ℝ) * t)
  exact hasDerivAt_finiteJacobiCanonicalReal_of_mem_cell hN γ hDisk hk z
    ⟨lt_of_le_of_ne hLeft (hNo k).symm, hRight⟩

theorem ae_finiteJacobiCanonicalReal_dirac (γ : ℕ → ℂ) {N : ℕ} (hN : 0 < N)
    (hDisk : ∀ k, k + 1 < N → ‖γ k‖ < 1) (z : ℝ) :
    ∀ᵐ t ∂volume, t ∈ Ioo (0 : ℝ) 1 →
      diracJ *ᵥ deriv (finiteJacobiCanonicalReal γ N z) t =
        z • (diracHamiltonian (finiteJacobiDiracPath γ N) t *ᵥ finiteJacobiCanonicalReal γ N z t) := by
  have hJJ : diracJ * diracJ = -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diracJ, Matrix.mul_apply, Fin.sum_univ_two]
  filter_upwards [ae_hasDerivAt_finiteJacobiCanonicalReal γ hN hDisk z] with t ht hI
  rw [(ht hI).deriv, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hJJ]
  simp only [Matrix.neg_mulVec, Matrix.one_mulVec, neg_smul, smul_neg, neg_neg]

end SineBetaMom

end
