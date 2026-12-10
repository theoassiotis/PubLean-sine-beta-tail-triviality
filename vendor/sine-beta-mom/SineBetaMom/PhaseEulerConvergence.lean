module

public import SineBetaMom.PhaseEulerDifference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Set

namespace SineBetaMom

theorem euler_grid_gronwall {N : ℕ} {τ q : ℕ → ℝ} (hτ : Monotone τ)
    {A e : ℝ} (hA : 0 ≤ A) (he : 0 ≤ e)
    (hQ : ∀ j ≤ N, q j ≤ A * ∑ i ∈ Finset.range j, (τ (i+1)-τ i) * (q i+e)) :
    ∀ j ≤ N, q j ≤ e * (Real.exp (A * (τ j - τ 0)) - 1) := by
  let E (j : ℕ) := Real.exp (A * (τ j - τ 0))
  have hE0 : E 0 = 1 := by simp [E]
  have hStep (i : ℕ) : A * (τ (i+1)-τ i) * E i ≤ E (i+1) - E i := by
    have hAdd : A * (τ (i+1)-τ 0) = A * (τ (i+1)-τ i) + A * (τ i-τ 0) := by ring
    have h := mul_le_mul_of_nonneg_right
      (Real.add_one_le_exp (A * (τ (i+1)-τ i))) (Real.exp_pos (A * (τ i-τ 0))).le
    simp only [E, hAdd, Real.exp_add]
    linarith [h]
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    refine (hQ j hj).trans ?_
    have hIH (i : ℕ) (hi : i ∈ Finset.range j) : q i + e ≤ e * E i := by
      have hij := Finset.mem_range.mp hi
      have h := ih i hij (hij.le.trans hj)
      change q i ≤ e * (E i - 1) at h
      linarith
    calc
      _ ≤ A * ∑ i ∈ Finset.range j, (τ (i+1)-τ i) * (e * E i) := by
        apply mul_le_mul_of_nonneg_left _ hA
        exact Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (hIH i hi) (sub_nonneg.mpr (hτ (Nat.le_succ i)))
      _ = e * ∑ i ∈ Finset.range j, A * (τ (i+1)-τ i) * E i := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ ≤ e * ∑ i ∈ Finset.range j, (E (i+1)-E i) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hStep i) he
      _ = _ := by rw [Finset.sum_range_sub, hE0]

theorem phaseEuler_refinement_grid_bounds {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P)
    {β δ spectral : ℝ} {τ : ℕ → ℝ} (hτ : Monotone τ) {r : ℕ} (hr : 0 < r) (n : ℕ)
    {x₀ : P.Sample → ℝ} (hx₀ : @Measurable P.Sample ℝ (noisePast P (τ 0)) _ x₀)
    {K η : ℝ} (hη : 0 ≤ η)
    (hSlope : ∀ s ∈ Icc (τ 0) (τ (n*r)), ∀ t ∈ Icc (τ 0) (τ (n*r)), s ≤ t →
      |phaseEulerSpectral β spectral t - phaseEulerSpectral β spectral s| ≤ K * (t-s))
    (hMesh : ∀ i < n, τ ((i+1)*r) - τ (i*r) ≤ η) :
    let X := phaseEulerGrid P β δ spectral τ x₀
    let Y := phaseEulerGrid P β δ spectral (fun i => τ (i*r)) x₀
    let Z := phaseEulerInterpolated P β δ spectral (fun i => τ (i*r)) n x₀
    let L := τ (n*r) - τ 0
    let e := 2 * ((K + |δ|)^2 * L + 4) * η
    let A := 4 * (δ^2 * L + 2)
    (∀ j ≤ n*r, (∫ ω, (X j ω - Z (τ j) ω)^2 ∂P.law) ≤
      e * (Real.exp (A * (τ j - τ 0)) - 1)) ∧
    (∀ i < n*r, (∫ ω, (X i ω - Y (i/r) ω)^2 ∂P.law) ≤ 2 * e * Real.exp (A * L)) := by
  let σ (i : ℕ) := τ (i*r)
  have hσ : Monotone σ := fun _ _ h => hτ (Nat.mul_le_mul_right r h)
  have hxσ : @Measurable P.Sample ℝ (noisePast P (σ 0)) _ x₀ := by
    unfold σ
    rw [Nat.zero_mul]
    exact hx₀
  let X := phaseEulerGrid P β δ spectral τ x₀
  let Y := phaseEulerGrid P β δ spectral σ x₀
  let Z := phaseEulerInterpolated P β δ spectral σ n x₀
  let L := τ (n*r) - τ 0
  let A := 4 * (δ^2 * L + 2)
  let e := 2 * ((K + |δ|)^2 * L + 4) * η
  let q (i : ℕ) := ∫ ω, (X i ω - Z (τ i) ω)^2 ∂P.law
  have hL : 0 ≤ L := sub_nonneg.mpr (hτ (Nat.zero_le _))
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have he : 0 ≤ e := by dsimp only [e]; positivity
  have ⟨hY, hL2⟩ := phaseEuler_refined_frozen_adapted_and_memLp hNoise hτ r hx₀
    (β := β) (δ := δ) (spectral := spectral)
  change (∀ i, @Measurable P.Sample ℝ (noisePast P (τ i)) _ (Y (i/r))) at hY
  change (∀ i, MemLp (fun ω => X i ω - Y (i/r) ω) 2 P.law) at hL2
  have hLocal (i : ℕ) (hi : i < n*r) :
      MemLp (fun ω => Z (τ i) ω - Y (i/r) ω) 2 P.law ∧
        (∫ ω, (Z (τ i) ω - Y (i/r) ω)^2 ∂P.law) ≤ e := by
    let k := i/r
    have hk : k < n := (Nat.div_lt_iff_lt_mul hr).mpr hi
    have hki : k*r ≤ i := Nat.div_mul_le_self _ _
    have hik : i ≤ (k+1)*r := by
      have h := Nat.mod_lt i hr
      have hEq : k*r + i%r = i := by rw [Nat.mul_comm]; exact Nat.div_add_mod i r
      rw [show (k+1)*r = k*r+r from Nat.succ_mul _ _]
      omega
    have hLeft := hτ hki
    have hRight := hτ hik
    have hCell : (fun ω => Z (τ i) ω - Y k ω) = fun ω =>
        phaseEulerStep P β δ spectral (σ k) (τ i) (Y k ω) ω := by
      funext ω
      change phaseEulerInterpolated P β δ spectral σ n x₀ (τ i) ω -
        phaseEulerGrid P β δ spectral σ x₀ k ω = _
      rw [phaseEulerInterpolated_in_cell hσ x₀ hk hLeft hRight, add_sub_cancel_left]
    have hMeas := measurable_phaseEulerGrid_past hσ hxσ k (β := β) (δ := δ) (spectral := spectral)
    have hD₀ : 0 ≤ τ i - σ k := sub_nonneg.mpr hLeft
    have hDη : τ i - σ k ≤ η := (sub_le_sub_right hRight _).trans (hMesh k hk)
    have hDL : τ i - σ k ≤ L := sub_le_sub (hτ hi.le) (hτ (Nat.zero_le (k*r)))
    have hSlope' := hSlope (σ k) ⟨hτ (Nat.zero_le _), hLeft.trans (hτ hi.le)⟩
      (τ i) ⟨hτ (Nat.zero_le _), hτ hi.le⟩ hLeft
    have hStep := integral_phaseEulerStep_sq_le hNoise hLeft hSlope' hMeas (δ := δ)
    constructor
    · change MemLp (fun ω => Z (τ i) ω - Y k ω) 2 P.law
      rw [hCell]
      exact phaseEulerStep_memLp hNoise hLeft hMeas
    · refine (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun ω => by
        change (Z (τ i) ω - Y k ω)^2 = _
        rw [congrFun hCell ω]))).trans (hStep.trans ?_)
      have hSq : (τ i - σ k)^2 ≤ L*η := by
        rw [pow_two]
        exact mul_le_mul hDL hDη hD₀ hL
      dsimp only [e]
      calc
        _ ≤ 2 * ((K + |δ|)^2 * (L*η) + 4*η) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_left hSq (sq_nonneg _))
              (mul_le_mul_of_nonneg_left hDη (by norm_num))) (by norm_num)
        _ = _ := by ring
  have hFrozen (i : ℕ) (hi : i < n*r) :
      (∫ ω, (X i ω - Y (i/r) ω)^2 ∂P.law) ≤ 2 * (q i + e) := by
    obtain ⟨hLoc, hLocE⟩ := hLocal i hi
    have hX := phaseEulerGrid_sub_initial_memLp hNoise hτ hx₀ i (β := β) (δ := δ) (spectral := spectral)
    have hZ := phaseEulerInterpolated_sub_initial_memLp hNoise hσ hxσ n (τ i)
      (β := β) (δ := δ) (spectral := spectral)
    have hDiff : MemLp (fun ω => X i ω - Z (τ i) ω) 2 P.law := by
      have hEq : (fun ω => X i ω - Z (τ i) ω) =
          (fun ω => X i ω - x₀ ω) - (fun ω => Z (τ i) ω - x₀ ω) := by
        funext ω
        simp only [Pi.sub_apply, sub_sub_sub_cancel_right]
      rw [hEq]
      exact hX.sub hZ
    calc
      _ = ∫ ω, ((X i ω - Z (τ i) ω) + (Z (τ i) ω - Y (i/r) ω))^2 ∂P.law := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun ω => by ring
      _ ≤ 2 * (q i + (∫ ω, (Z (τ i) ω - Y (i/r) ω)^2 ∂P.law)) :=
        integral_sq_add_le_of_memLp hDiff hLoc
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl hLocE) (by norm_num)
  have hRec (j : ℕ) (hj : j ≤ n*r) :
      q j ≤ A * ∑ i ∈ Finset.range j, (τ (i+1) - τ i) * (q i + e) := by
    have hEq (ω : P.Sample) :
        X j ω - Z (τ j) ω = ∑ i ∈ Finset.range j,
          (phaseEulerStep P β δ spectral (τ i) (τ (i+1)) (X i ω) ω -
            phaseEulerStep P β δ spectral (τ i) (τ (i+1)) (Y (i/r) ω) ω) := by
      conv_lhs => rw [show X j ω = _ from phaseEulerGrid_eq_sum P β δ spectral τ x₀ j ω,
        show Z (τ j) ω = _ from phaseEulerInterpolated_eq_refined_prefix hτ hr hj x₀ ω]
      rw [Finset.sum_sub_distrib, add_sub_add_left_eq_sub]
    have hB := integral_phaseEulerFrozen_difference_sq_le hNoise hτ j
      (measurable_phaseEulerGrid_past hτ hx₀) hY hL2 (β := β) (δ := δ) (spectral := spectral)
    change (∫ ω, (X j ω - Z (τ j) ω)^2 ∂P.law) ≤ _
    simp_rw [hEq]
    refine hB.trans ?_
    have hLen : τ j - τ 0 ≤ L := sub_le_sub_right (hτ hj) _
    have hTime (i : ℕ) : 0 ≤ τ (i+1) - τ i := sub_nonneg.mpr (hτ (Nat.le_succ i))
    calc
      _ ≤ 2 * (δ^2 * L + 2) *
          ∑ i ∈ Finset.range j, (τ (i+1)-τ i) * (∫ ω, (X i ω - Y (i/r) ω)^2 ∂P.law) := by
        gcongr
        exact Finset.sum_nonneg fun i _ => mul_nonneg (hTime i) (integral_nonneg fun _ => sq_nonneg _)
      _ ≤ 2 * (δ^2 * L + 2) * ∑ i ∈ Finset.range j, (τ (i+1)-τ i) * (2 * (q i + e)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (hFrozen i ((Finset.mem_range.mp hi).trans_le hj)) (hTime i))
            (by positivity)
      _ = _ := by
        have h : (∑ i ∈ Finset.range j, (τ (i+1)-τ i) * (2 * (q i + e))) =
            2 * ∑ i ∈ Finset.range j, (τ (i+1)-τ i) * (q i + e) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        rw [h]
        dsimp only [A]
        ring
  have hG := euler_grid_gronwall hτ hA he hRec
  refine ⟨hG, fun i hi => (hFrozen i hi).trans ?_⟩
  have hExp : Real.exp (A * (τ i - τ 0)) ≤ Real.exp (A * L) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right (hτ hi.le) _) hA)
  have hMul := mul_le_mul_of_nonneg_left hExp he
  linarith only [hG i hi.le, hMul]

/-- Coarse-to-fine error at every fine grid point. The constant depends
on the total time and spectral drift bound, with linear dependence on
the maximum coarse cell length. -/
theorem integral_phaseEulerGrid_refinement_error_sq_le {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P)
    {β δ spectral : ℝ} {τ : ℕ → ℝ} (hτ : Monotone τ) {r : ℕ} (hr : 0 < r) (n : ℕ)
    {x₀ : P.Sample → ℝ} (hx₀ : @Measurable P.Sample ℝ (noisePast P (τ 0)) _ x₀)
    {K η : ℝ} (hη : 0 ≤ η)
    (hSlope : ∀ s ∈ Icc (τ 0) (τ (n*r)), ∀ t ∈ Icc (τ 0) (τ (n*r)), s ≤ t →
      |phaseEulerSpectral β spectral t - phaseEulerSpectral β spectral s| ≤ K * (t-s))
    (hMesh : ∀ i < n, τ ((i+1)*r) - τ (i*r) ≤ η)
    {j : ℕ} (hj : j ≤ n*r) :
    let X := phaseEulerGrid P β δ spectral τ x₀
    let Y := phaseEulerInterpolated P β δ spectral (fun i => τ (i*r)) n x₀
    let L := τ (n*r) - τ 0
    (∫ ω, (X j ω - Y (τ j) ω)^2 ∂P.law) ≤
      (2 * ((K + |δ|)^2 * L + 4) * η) *
        (Real.exp (4 * (δ^2 * L + 2) * (τ j - τ 0)) - 1) :=
  (phaseEuler_refinement_grid_bounds hNoise hτ hr n hx₀ hη hSlope hMesh (δ := δ)).1 j hj

/-- The refining-grid error bound is uniform over the entire compact time
interval, with no moment assumption on the common starting phase. -/
theorem integral_phaseEulerInterpolated_refinement_error_sq_le {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P)
    {β δ spectral : ℝ} {τ : ℕ → ℝ} (hτ : Monotone τ) {r : ℕ} (hr : 0 < r) (n : ℕ)
    {x₀ : P.Sample → ℝ} (hx₀ : @Measurable P.Sample ℝ (noisePast P (τ 0)) _ x₀)
    {K η : ℝ} (hη : 0 ≤ η)
    (hSlope : ∀ s ∈ Icc (τ 0) (τ (n*r)), ∀ t ∈ Icc (τ 0) (τ (n*r)), s ≤ t →
      |phaseEulerSpectral β spectral t - phaseEulerSpectral β spectral s| ≤ K * (t-s))
    (hMesh : ∀ i < n, τ ((i+1)*r) - τ (i*r) ≤ η)
    {t : ℝ} (ht : t ∈ Icc (τ 0) (τ (n*r))) :
    let X := phaseEulerInterpolated P β δ spectral τ (n*r) x₀
    let Y := phaseEulerInterpolated P β δ spectral (fun i => τ (i*r)) n x₀
    let L := τ (n*r) - τ 0
    let A := 4 * (δ^2 * L + 2)
    let e := 2 * ((K + |δ|)^2 * L + 4) * η
    (∫ ω, (X t ω - Y t ω)^2 ∂P.law) ≤ A * L * e * Real.exp (A * L) := by
  classical
  let ν (i : ℕ) := min t (τ i)
  have hν : Monotone ν := fun i j hij => min_le_min_left t (hτ hij)
  let X := phaseEulerGrid P β δ spectral τ x₀
  let Y := phaseEulerGrid P β δ spectral (fun i => τ (i*r)) x₀
  let U (i : ℕ) : P.Sample → ℝ := if τ i ≤ t then X i else 0
  let V (i : ℕ) : P.Sample → ℝ := if τ i ≤ t then Y (i/r) else 0
  obtain ⟨hY, hLp⟩ := phaseEuler_refined_frozen_adapted_and_memLp hNoise hτ r hx₀
    (β := β) (δ := δ) (spectral := spectral)
  have hU (i : ℕ) : @Measurable P.Sample ℝ (noisePast P (ν i)) _ (U i) := by
    by_cases hi : τ i ≤ t
    · unfold ν U
      rw [min_eq_right hi, ite_eq_left hi]
      exact measurable_phaseEulerGrid_past hτ hx₀ i
    · unfold U
      rw [ite_eq_right hi]
      exact measurable_const
  have hV (i : ℕ) : @Measurable P.Sample ℝ (noisePast P (ν i)) _ (V i) := by
    by_cases hi : τ i ≤ t
    · unfold ν V
      rw [min_eq_right hi, ite_eq_left hi]
      exact hY i
    · unfold V
      rw [ite_eq_right hi]
      exact measurable_const
  have hUV (i : ℕ) : MemLp (fun ω => U i ω - V i ω) 2 P.law := by
    by_cases hi : τ i ≤ t
    · unfold U V
      rw [ite_eq_left hi, ite_eq_left hi]
      exact hLp i
    · simp [U, V, hi]
  let L := τ (n*r) - τ 0
  let A := 4 * (δ^2 * L + 2)
  let e := 2 * ((K + |δ|)^2 * L + 4) * η
  have hL : 0 ≤ L := sub_nonneg.mpr (hτ (Nat.zero_le _))
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have he : 0 ≤ e := by dsimp only [e]; positivity
  have hφ (i : ℕ) (hi : i < n*r) :
      (∫ ω, (U i ω - V i ω)^2 ∂P.law) ≤ 2 * e * Real.exp (A * L) := by
    by_cases h : τ i ≤ t
    · unfold U V
      rw [ite_eq_left h, ite_eq_left h]
      exact (phaseEuler_refinement_grid_bounds hNoise hτ hr n hx₀ hη hSlope hMesh (δ := δ)).2 i hi
    · simp only [U, V, ite_eq_right h, Pi.zero_apply, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0),
        integral_zero]
      positivity
  have hEq (ω : P.Sample) :
      phaseEulerInterpolated P β δ spectral τ (n*r) x₀ t ω -
        phaseEulerInterpolated P β δ spectral (fun i => τ (i*r)) n x₀ t ω =
      ∑ i ∈ Finset.range (n*r),
        (phaseEulerStep P β δ spectral (ν i) (ν (i+1)) (U i ω) ω -
          phaseEulerStep P β δ spectral (ν i) (ν (i+1)) (V i ω) ω) := by
    rw [phaseEulerInterpolated_eq_refined_sum hτ hr]
    unfold phaseEulerInterpolated
    rw [Finset.sum_sub_distrib, add_sub_add_left_eq_sub]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      rw [phaseEulerStep_clamped_eq_min hτ]
      by_cases hi : τ i ≤ t
      · simp only [U, ite_eq_left hi, X, ν]
      · have hti : t ≤ τ i := le_of_not_ge hi
        simp only [U, ite_eq_right hi, ν, min_eq_left hti,
          min_eq_left (hti.trans (hτ (Nat.le_succ i))), phaseEulerStep_self]
    · apply Finset.sum_congr rfl
      intro i _
      by_cases hi : τ i ≤ t
      · simp only [V, ite_eq_left hi, ν, Y]
      · have hti : t ≤ τ i := le_of_not_ge hi
        simp only [V, ite_eq_right hi, ν, min_eq_left hti,
          min_eq_left (hti.trans (hτ (Nat.le_succ i))), phaseEulerStep_self]
  dsimp only
  simp_rw [hEq]
  refine (integral_phaseEulerFrozen_difference_sq_le hNoise hν (n*r) hU hV hUV
    (β := β) (δ := δ) (spectral := spectral)).trans ?_
  have hTime (i : ℕ) : 0 ≤ ν (i+1) - ν i := sub_nonneg.mpr (hν (Nat.le_succ i))
  have hT : ν (n*r) - ν 0 ≤ L := by
    dsimp only [ν, L]
    rw [min_eq_left ht.2, min_eq_right ht.1]
    exact sub_le_sub_right ht.2 _
  have hPos : 0 ≤ ν (n*r) - ν 0 := sub_nonneg.mpr (hν (Nat.zero_le _))
  calc
    _ ≤ 2 * (δ^2 * (ν (n*r) - ν 0) + 2) *
        ∑ i ∈ Finset.range (n*r), (ν (i+1)-ν i) * (2 * e * Real.exp (A * L)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (hφ i (Finset.mem_range.mp hi)) (hTime i)) (by positivity)
    _ = (4 * (δ^2 * (ν (n*r) - ν 0) + 2)) * (ν (n*r) - ν 0) * e * Real.exp (A * L) := by
      rw [← Finset.sum_mul, Finset.sum_range_sub]
      ring
    _ ≤ _ := by
      change _ ≤ A * L * e * Real.exp (A * L)
      dsimp only [A]
      gcongr

end SineBetaMom

end
