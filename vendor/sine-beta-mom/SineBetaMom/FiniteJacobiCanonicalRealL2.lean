module

public import SineBetaMom.FiniteJacobiCanonicalRealODE
public import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section

open Matrix Set Filter MeasureTheory
open scoped Topology BigOperators

namespace SineBetaMom

noncomputable def finiteJacobiCanonicalRealFrame (γ : ℕ → ℂ) (N : ℕ) (z : ℝ)
    (p : ℝ × Fin 2) : ℝ :=
  (diracFrame (finiteJacobiDiracPath γ N) p.1 *ᵥ finiteJacobiCanonicalReal γ N z p.1) p.2

theorem finiteJacobiCellIndex_mem_cell {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    t ∈ Ico ((finiteJacobiCellIndex N t : ℝ) / N)
      (((finiteJacobiCellIndex N t + 1 : ℕ) : ℝ) / N) := by
  have hNR : 0 < (N : ℝ) := by positivity
  rw [finiteJacobiCellIndex_eq_floor hN ht]
  constructor
  · apply (div_le_iff₀ hNR).2
    simpa only [mul_comm t (N : ℝ)] using Nat.floor_le (mul_nonneg hNR.le ht.1)
  · apply (lt_div_iff₀ hNR).2
    simpa only [mul_comm t (N : ℝ)] using Nat.lt_succ_floor ((N : ℝ) * t)

theorem measurable_diracFrame_entries {P : DiracPath} (hx : Measurable P.x) (hy : Measurable P.y)
    (i j : Fin 2) : Measurable (fun t => diracFrame P t i j) := by
  fin_cases i <;> fin_cases j <;> simp only [diracFrame, Matrix.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply] <;> fun_prop

theorem aestronglyMeasurable_finiteJacobiCanonicalRealFrame (γ : ℕ → ℂ) {N : ℕ} (hN : 0 < N)
    (hDisk : ∀ k, k + 1 < N → ‖γ k‖ < 1) (z : ℝ) :
    AEStronglyMeasurable (finiteJacobiCanonicalRealFrame γ N z) diracHilbertVolume := by
  have hCont : ContinuousOn (finiteJacobiCanonicalReal γ N z) (Icc (0 : ℝ) 1) := by
    simpa only [uIcc_of_le zero_le_one] using
      (absolutelyContinuousOnInterval_finiteJacobiCanonicalReal γ hN hDisk z).continuousOn
  have hH : AEMeasurable (finiteJacobiCanonicalReal γ N z) diracTimeVolume :=
    (hCont.mono Ico_subset_Icc_self).aemeasurable measurableSet_Ico
  have hV (i : Fin 2) : AEMeasurable
      (fun t => (diracFrame (finiteJacobiDiracPath γ N) t *ᵥ finiteJacobiCanonicalReal γ N z t) i)
      diracTimeVolume := by
    have h := Finset.aemeasurable_sum Finset.univ (fun j _ =>
      (measurable_diracFrame_entries (measurable_finiteJacobiDiracPath_x γ N)
        (measurable_finiteJacobiDiracPath_y γ N) i j).aemeasurable.mul (hH.eval j))
    convert h using 1
    funext t
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.mul_apply]
  have hPair (i : Fin 2) : AEMeasurable
      (fun p : ℝ × Fin 2 => (diracFrame (finiteJacobiDiracPath γ N) p.1 *ᵥ
        finiteJacobiCanonicalReal γ N z p.1) i) diracHilbertVolume :=
    (hV i).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have hSum := Finset.aemeasurable_sum Finset.univ (fun i _ => (hPair i).indicator
    ((measurableSet_singleton i).preimage measurable_snd))
  apply AEMeasurable.aestronglyMeasurable
  convert hSum using 1
  funext p
  simp [finiteJacobiCanonicalRealFrame, Set.indicator, Finset.sum_apply]

theorem exists_bound_finiteJacobiCanonicalRealFrame (γ : ℕ → ℂ) {N : ℕ} (hN : 0 < N)
    (hDisk : ∀ k, k + 1 < N → ‖γ k‖ < 1) (z : ℝ) :
    ∃ C : ℝ, ∀ t ∈ Ico (0 : ℝ) 1, ∀ i : Fin 2,
      ‖finiteJacobiCanonicalRealFrame γ N z (t, i)‖ ≤ C := by
  let F (j : Fin N) : Matrix (Fin 2) (Fin 2) ℝ :=
    (√(2 * (finiteJacobiWalk γ j.val).2))⁻¹ •
      !![1, -(finiteJacobiWalk γ j.val).1; 0, (finiteJacobiWalk γ j.val).2]
  have hC (j : Fin N) : ∃ C : ℝ, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖F j *ᵥ finiteJacobiCellReal γ N j.val z t‖ ≤ C := by
    have hy : (finiteJacobiWalk γ j.val).2 ≠ 0 :=
      (finiteJacobiWalk_y_pos γ (fun k hk => hDisk k (by have := j.isLt; omega))).ne'
    apply isCompact_Icc.exists_bound_of_continuousOn
    exact ((continuous_const : Continuous (fun _ : ℝ => F j)).matrix_mulVec
      (contDiff_finiteJacobiCellReal γ N j.val hy z).continuous).continuousOn
  choose C hC using hC
  refine ⟨∑ j : Fin N, |C j|, ?_⟩
  intro t ht i
  let j : Fin N := ⟨finiteJacobiCellIndex N t, finiteJacobiCellIndex_lt hN t⟩
  have hCell := finiteJacobiCellIndex_mem_cell hN ht
  have hFrame := diracFrame_finiteJacobiDiracPath_eq_cell hN γ j.isLt hCell
  have hValue := finiteJacobiCanonicalReal_eq_cell hN γ hDisk j.isLt z (Ico_subset_Icc_self hCell)
  unfold finiteJacobiCanonicalRealFrame
  rw [hFrame, hValue]
  exact (norm_le_pi_norm (F j *ᵥ finiteJacobiCellReal γ N j.val z t) i).trans
    ((hC j t (Ico_subset_Icc_self ht)).trans ((le_abs_self (C j)).trans
      (Finset.single_le_sum (fun k _ => abs_nonneg (C k)) (Finset.mem_univ j))))

theorem memLp_finiteJacobiCanonicalRealFrame (γ : ℕ → ℂ) {N : ℕ} (hN : 0 < N)
    (hDisk : ∀ k, k + 1 < N → ‖γ k‖ < 1) (z : ℝ) :
    MemLp (finiteJacobiCanonicalRealFrame γ N z) 2 diracHilbertVolume := by
  obtain ⟨C, hC⟩ := exists_bound_finiteJacobiCanonicalRealFrame γ hN hDisk z
  apply MemLp.of_bound (aestronglyMeasurable_finiteJacobiCanonicalRealFrame γ hN hDisk z) C
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := diracTimeVolume)
    (ν := Measure.count)).ae ae_diracTimeVolume_mem] with p hp
  exact hC p.1 hp p.2

theorem diracFrame_mulVec_eq_zero_iff {P : DiracPath} {t : ℝ} (hy : 0 < P.y t)
    (v : Fin 2 → ℝ) : diracFrame P t *ᵥ v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have hs : (√(2 * P.y t))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 (by positivity)).ne'
    have h₁ := congrFun h 1
    have h₁' : (√(2 * P.y t))⁻¹ * P.y t * v 1 = 0 := by
      simpa [diracFrame, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_assoc] using h₁
    have hv₁ : v 1 = 0 := (mul_eq_zero.mp h₁').resolve_left (mul_ne_zero hs hy.ne')
    have h₀ := congrFun h 0
    have h₀' : (√(2 * P.y t))⁻¹ * v 0 = 0 := by
      simpa [diracFrame, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hv₁] using h₀
    have hv₀ : v 0 = 0 := (mul_eq_zero.mp h₀').resolve_left hs
    ext i
    fin_cases i <;> assumption
  · rintro rfl
    exact Matrix.mulVec_zero _

/-- The weighted L² candidate cannot vanish: frame invertibility gives a.e.
vanishing of the continuous canonical path, contradicting its left value. -/
theorem finiteJacobiCanonicalRealFrame_toLp_ne_zero (γ : ℕ → ℂ) {N : ℕ} (hN : 0 < N)
    (hDisk : ∀ k, k + 1 < N → ‖γ k‖ < 1) (z : ℝ) :
    (memLp_finiteJacobiCanonicalRealFrame γ hN hDisk z).toLp
      (finiteJacobiCanonicalRealFrame γ N z) ≠ 0 := by
  let hMem := memLp_finiteJacobiCanonicalRealFrame γ hN hDisk z
  intro hZero
  have hAe : finiteJacobiCanonicalRealFrame γ N z =ᵐ[diracHilbertVolume] 0 :=
    hMem.coeFn_toLp.symm.trans ((Lp.ext_iff.mp hZero).trans (Lp.coeFn_zero ℝ 2 diracHilbertVolume))
  have hCoords : ∀ᵐ t ∂diracTimeVolume, ∀ i : Fin 2,
      finiteJacobiCanonicalRealFrame γ N z (t, i) = 0 :=
    (Measure.ae_ae_of_ae_prod hAe).mono fun t ht => Measure.ae_count_iff.mp ht
  have hH : finiteJacobiCanonicalReal γ N z =ᵐ[diracTimeVolume] 0 := by
    filter_upwards [hCoords] with t ht
    apply (diracFrame_mulVec_eq_zero_iff (finiteJacobiDiracPath_y_pos γ hN hDisk t) _).1
    exact funext ht
  have hCont : ContinuousOn (finiteJacobiCanonicalReal γ N z) (Icc (0 : ℝ) 1) := by
    simpa only [uIcc_of_le zero_le_one] using
      (absolutelyContinuousOnInterval_finiteJacobiCanonicalReal γ hN hDisk z).continuousOn
  change finiteJacobiCanonicalReal γ N z =ᵐ[volume.restrict (Ico (0 : ℝ) 1)] 0 at hH
  rw [Measure.restrict_congr_set Ico_ae_eq_Icc] at hH
  have hReg : Icc (0 : ℝ) 1 ⊆ closure (interior (Icc (0 : ℝ) 1)) := by
    rw [interior_Icc, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
  have hEq := MeasureTheory.Measure.eqOn_of_ae_eq hH hCont continuousOn_const hReg
  have hAtZero := congrFun (hEq (by norm_num : (0 : ℝ) ∈ Icc 0 1)) 0
  rw [finiteJacobiCanonicalReal_zero] at hAtZero
  norm_num [diracLeftBoundary] at hAtZero

end SineBetaMom

end
