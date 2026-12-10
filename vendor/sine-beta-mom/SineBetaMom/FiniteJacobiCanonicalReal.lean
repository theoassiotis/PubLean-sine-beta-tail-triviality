module

public import SineBetaMom.FiniteJacobiDiracTracePath
public import SineBetaMom.DiracGreenKernel
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

@[expose] public section

open Matrix Set Filter
open scoped Topology

namespace SineBetaMom

/-- The real-coordinate canonical solution at a real spectral parameter. -/
noncomputable def finiteJacobiCanonicalReal (γ : ℕ → ℂ) (N : ℕ) (z t : ℝ) : Fin 2 → ℝ :=
  fun i => (finiteJacobiPath γ N (z : ℂ) t i).re

noncomputable def finiteJacobiCellReal (γ : ℕ → ℂ) (N k : ℕ) (z t : ℝ) : Fin 2 → ℝ :=
  fun i => (finiteJacobiCellPath γ N k (z : ℂ) t i).re

theorem finiteJacobiCanonicalReal_zero (γ : ℕ → ℂ) (N : ℕ) (z : ℝ) :
    finiteJacobiCanonicalReal γ N z 0 = diracLeftBoundary := by
  ext i
  simp only [finiteJacobiCanonicalReal, finiteJacobiPath_zero]
  fin_cases i <;> rfl

theorem finiteJacobiCanonicalReal_eq_cell {N : ℕ} (hN : 0 < N) (γ : ℕ → ℂ)
    (hDisk : ∀ k, k + 1 < N → ‖γ k‖ < 1) {k : ℕ} (hk : k < N)
    (z : ℝ) {t : ℝ} (ht : t ∈ finiteJacobiCellInterval N k) :
    finiteJacobiCanonicalReal γ N z t = finiteJacobiCellReal γ N k z t := by
  ext i
  exact congrArg (fun p : Fin 2 → ℂ => (p i).re) (finiteJacobiPath_eq_cell hN γ hDisk hk (z : ℂ) ht)

theorem contDiff_finiteJacobiCellReal (γ : ℕ → ℂ) (N k : ℕ)
    (hy : (finiteJacobiWalk γ k).2 ≠ 0) (z : ℝ) :
    ContDiff ℝ 1 (finiteJacobiCellReal γ N k z) := by
  let D (t : ℝ) : Fin 2 → ℂ :=
    (-(z : ℂ)) • (finiteJacobiJ *ᵥ
      (finiteJacobiHamiltonian (finiteJacobiWalk γ k).1 (finiteJacobiWalk γ k).2 *ᵥ
        finiteJacobiCellPath γ N k (z : ℂ) t))
  have hD (t : ℝ) : HasDerivAt (finiteJacobiCellReal γ N k z) (fun i => (D t i).re) t := by
    apply hasDerivAt_pi.mpr
    intro i
    have h := (hasDerivAt_pi.mp
      (hasDerivAt_finiteJacobiCellSolution_real (finiteJacobiWalk γ k).1 (finiteJacobiWalk γ k).2 hy (z : ℂ) ((k : ℝ) / N)
        (finiteJacobiDiracNode γ ((z : ℂ) / (2 * (N : ℂ))) k) t)) i
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
  have hC : Continuous (finiteJacobiCellPath γ N k (z : ℂ)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (hasDerivAt_finiteJacobiCellSolution_real (finiteJacobiWalk γ k).1 (finiteJacobiWalk γ k).2 hy (z : ℂ) ((k : ℝ) / N)
      (finiteJacobiDiracNode γ ((z : ℂ) / (2 * (N : ℂ))) k) t).continuousAt
  have hCD : Continuous D := by
    change Continuous (fun t => (-(z : ℂ)) • (finiteJacobiJ *ᵥ
      (finiteJacobiHamiltonian (finiteJacobiWalk γ k).1 (finiteJacobiWalk γ k).2 *ᵥ
        finiteJacobiCellPath γ N k (z : ℂ) t)))
    exact (continuous_const : Continuous (fun _ : ℝ => (-(z : ℂ)))).smul
      ((continuous_const : Continuous (fun _ : ℝ => finiteJacobiJ)).matrix_mulVec
        ((continuous_const : Continuous (fun _ : ℝ =>
          finiteJacobiHamiltonian (finiteJacobiWalk γ k).1 (finiteJacobiWalk γ k).2)).matrix_mulVec hC))
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (hD t).differentiableAt, ?_⟩
  have hRealD : Continuous (fun t => fun i => (D t i).re) :=
    continuous_pi fun i => Complex.continuous_re.comp ((continuous_apply i).comp hCD)
  convert hRealD using 1
  funext t
  exact (hD t).deriv

/-- Gluing two adjacent Lipschitz intervals only uses the triangle inequality. -/
theorem finiteJacobi_lipschitz_glue {E : Type*} [PseudoMetricSpace E] {f : ℝ → E}
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) {K L : NNReal}
    (hL : LipschitzOnWith K f (Icc a b)) (hR : LipschitzOnWith L f (Icc b c)) :
    LipschitzOnWith (max K L) f (Icc a c) := by
  have hL' := hL.weaken (le_max_left K L)
  have hR' := hR.weaken (le_max_right K L)
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  wlog hxy : x ≤ y generalizing x y
  · simpa only [dist_comm] using this y hy x hx (le_of_not_ge hxy)
  by_cases hxb : x ≤ b
  · by_cases hyb : y ≤ b
    · exact hL'.dist_le_mul x ⟨hx.1, hxb⟩ y ⟨hy.1, hyb⟩
    · have hby : b ≤ y := le_of_not_ge hyb
      calc
        dist (f x) (f y) ≤ dist (f x) (f b) + dist (f b) (f y) := dist_triangle _ _ _
        _ ≤ (max K L : NNReal) * dist x b + (max K L : NNReal) * dist b y :=
          add_le_add (hL'.dist_le_mul x ⟨hx.1, hxb⟩ b ⟨hab, le_rfl⟩)
            (hR'.dist_le_mul b ⟨le_rfl, hbc⟩ y ⟨hby, hy.2⟩)
        _ = (max K L : NNReal) * dist x y := by
          rw [Real.dist_eq, Real.dist_eq, Real.dist_eq,
            abs_of_nonpos (sub_nonpos.mpr hxb), abs_of_nonpos (sub_nonpos.mpr hby),
            abs_of_nonpos (sub_nonpos.mpr hxy)]
          ring
  · have hbx : b ≤ x := le_of_not_ge hxb
    exact hR'.dist_le_mul x ⟨hbx, hx.2⟩ y ⟨hbx.trans hxy, hy.2⟩

theorem exists_lipschitzOnWith_finiteJacobi_partition {E : Type*} [PseudoMetricSpace E]
    {f : ℝ → E} {N : ℕ} (hN : 0 < N)
    (hCell : ∀ k < N, ∃ K : NNReal,
      LipschitzOnWith K f (Icc ((k : ℝ) / N) (((k + 1 : ℕ) : ℝ) / N))) :
    ∃ K : NNReal, LipschitzOnWith K f (Icc (0 : ℝ) 1) := by
  have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hAux : ∀ k : ℕ, k ≤ N → ∃ K : NNReal,
      LipschitzOnWith K f (Icc (0 : ℝ) ((k : ℝ) / N)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨0, LipschitzOnWith.of_dist_le_mul ?_⟩
      intro x hx y hy
      simp only [Nat.cast_zero, zero_div, mem_Icc] at hx hy
      have hx₀ : x = 0 := by linarith [hx.1, hx.2]
      have hy₀ : y = 0 := by linarith [hy.1, hy.2]
      simp [hx₀, hy₀]
    | succ k ih =>
      intro hk
      obtain ⟨K, hK⟩ := ih (by omega)
      obtain ⟨L, hL⟩ := hCell k (by omega)
      refine ⟨max K L, finiteJacobi_lipschitz_glue (by positivity) ?_ hK hL⟩
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (Nat.cast_nonneg N)
  simpa only [div_self hNR] using hAux N le_rfl

theorem exists_lipschitzOnWith_finiteJacobiCanonicalReal (γ : ℕ → ℂ) {N : ℕ} (hN : 0 < N)
    (hDisk : ∀ k, k + 1 < N → ‖γ k‖ < 1) (z : ℝ) :
    ∃ K : NNReal, LipschitzOnWith K (finiteJacobiCanonicalReal γ N z) (Icc (0 : ℝ) 1) := by
  apply exists_lipschitzOnWith_finiteJacobi_partition hN
  intro k hk
  have hy : (finiteJacobiWalk γ k).2 ≠ 0 :=
    (finiteJacobiWalk_y_pos γ (fun j hj => hDisk j (by omega))).ne'
  obtain ⟨K, hK⟩ := (contDiff_finiteJacobiCellReal γ N k hy z).contDiffOn.exists_lipschitzOnWith
    (by decide) (convex_Icc ((k : ℝ) / N) (((k + 1 : ℕ) : ℝ) / N)) isCompact_Icc
  refine ⟨K, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  rw [finiteJacobiCanonicalReal_eq_cell hN γ hDisk hk z hx,
    finiteJacobiCanonicalReal_eq_cell hN γ hDisk hk z hy]
  exact hK.dist_le_mul x hx y hy

/-- The finite canonical solution is absolutely continuous on the complete
closed physical interval, including all mesh points and the right endpoint. -/
theorem absolutelyContinuousOnInterval_finiteJacobiCanonicalReal (γ : ℕ → ℂ) {N : ℕ}
    (hN : 0 < N) (hDisk : ∀ k, k + 1 < N → ‖γ k‖ < 1) (z : ℝ) :
    AbsolutelyContinuousOnInterval (finiteJacobiCanonicalReal γ N z) 0 1 := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_finiteJacobiCanonicalReal γ hN hDisk z
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K := K)
  simpa only [uIcc_of_le zero_le_one] using hK

end SineBetaMom

end
