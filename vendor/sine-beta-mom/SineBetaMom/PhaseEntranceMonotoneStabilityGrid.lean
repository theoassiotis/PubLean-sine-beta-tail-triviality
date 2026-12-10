module

public import SineBetaMom.PhaseEulerMaximal
import SineBetaMom.PhaseEulerConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace SineBetaMom

/-- The maximum of two Euler grids with the same noise, forcing and times
is stable in the second moment of their initial difference. -/
theorem measure_phaseEulerGrid_initial_maximal_le {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P)
    {β δ spectral : ℝ} {τ : ℕ → ℝ} (hτ : Monotone τ) (n : ℕ)
    {x y : P.Sample → ℝ}
    (hx : @Measurable P.Sample ℝ (noisePast P (τ 0)) _ x)
    (hy : @Measurable P.Sample ℝ (noisePast P (τ 0)) _ y)
    (hXY : MemLp (fun ω => x ω-y ω) 2 P.law) {ε : ℝ} (hε : 0 < ε) :
    let X := phaseEulerGrid P β δ spectral τ x
    let Y := phaseEulerGrid P β δ spectral τ y
    let L := τ n - τ 0
    let Q := ∫ ω, (x ω-y ω)^2 ∂P.law
    let C := 2 * (δ^2*L+2) * L * Real.exp (4*(δ^2*L+2)*L)
    P.law {ω | ∃ j ≤ n, ε ≤ |X j ω-Y j ω|} ≤
      ENNReal.ofReal Q / ENNReal.ofReal ((ε/2)^2) +
        ENNReal.ofReal (C*Q) / ENNReal.ofReal ((ε/4)^2) := by
  intro X Y L Q C
  let q (j : ℕ) := ∫ ω, (X j ω-Y j ω)^2 ∂P.law
  let S (j : ℕ) (ω : P.Sample) := ∑ i ∈ Finset.range j,
    (phaseEulerStep P β δ spectral (τ i) (τ (i+1)) (X i ω) ω -
      phaseEulerStep P β δ spectral (τ i) (τ (i+1)) (Y i ω) ω)
  let A := 4*(δ^2*L+2)
  have hL : 0 ≤ L := sub_nonneg.mpr (hτ (Nat.zero_le _))
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hQ : 0 ≤ Q := integral_nonneg fun _ => sq_nonneg _
  have htime (i : ℕ) : 0 ≤ τ (i+1)-τ i := sub_nonneg.mpr (hτ (Nat.le_succ i))
  have hXm (i : ℕ) : @Measurable P.Sample ℝ (noisePast P (τ i)) _ (X i) :=
    measurable_phaseEulerGrid_past hτ hx i
  have hYm (i : ℕ) : @Measurable P.Sample ℝ (noisePast P (τ i)) _ (Y i) :=
    measurable_phaseEulerGrid_past hτ hy i
  have hS (j : ℕ) : MemLp (S j) 2 P.law := memLp_finsetSum _ fun i _ =>
    (phaseEulerStep_memLp hNoise (hτ (Nat.le_succ i)) (hXm i)).sub
      (phaseEulerStep_memLp hNoise (hτ (Nat.le_succ i)) (hYm i))
  have hEq (j : ℕ) (ω : P.Sample) : X j ω-Y j ω = (x ω-y ω)+S j ω := by
    conv_lhs => rw [show X j ω = _ from phaseEulerGrid_eq_sum P β δ spectral τ x j ω,
      show Y j ω = _ from phaseEulerGrid_eq_sum P β δ spectral τ y j ω]
    unfold S
    rw [Finset.sum_sub_distrib]
    ring
  have hMem (j : ℕ) : MemLp (fun ω => X j ω-Y j ω) 2 P.law :=
    MemLp.ae_eq (Eventually.of_forall fun ω => (hEq j ω).symm) (hXY.add (hS j))
  have hRec (j : ℕ) (hj : j ≤ n) : q j - 2*Q ≤
      A * ∑ i ∈ Finset.range j, (τ (i+1)-τ i) * ((q i-2*Q)+2*Q) := by
    have h := integral_phaseEulerFrozen_difference_sq_le hNoise hτ j hXm hYm hMem
      (β := β) (δ := δ) (spectral := spectral)
    have hjL : τ j - τ 0 ≤ L := sub_le_sub_right (hτ hj) _
    have hsNonneg : 0 ≤ ∑ i ∈ Finset.range j, (τ (i+1)-τ i)*q i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (htime i) (integral_nonneg fun _ => sq_nonneg _)
    have hInt := integral_sq_add_le_of_memLp hXY (hS j)
    have hS' : (∫ ω, S j ω^2 ∂P.law) ≤ 2*(δ^2*L+2) *
        ∑ i ∈ Finset.range j, (τ (i+1)-τ i)*q i := by
      refine h.trans (mul_le_mul_of_nonneg_right ?_ hsNonneg)
      gcongr
    change (∫ ω, ((x ω-y ω)+S j ω)^2 ∂P.law) ≤
      2*(Q+∫ ω, S j ω^2 ∂P.law) at hInt
    simp_rw [← hEq j] at hInt
    simp only [sub_add_cancel]
    dsimp only [q] at hInt ⊢
    dsimp only [A]
    nlinarith only [hInt,hS']
  have hGr := euler_grid_gronwall hτ hA (mul_nonneg (by norm_num) hQ) hRec
  have hq (j : ℕ) (hj : j ≤ n) : q j ≤ 2*Q*Real.exp (A*L) := by
    have hExp : Real.exp (A*(τ j-τ 0)) ≤ Real.exp (A*L) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right (hτ hj) _) hA)
    have h := hGr j hj
    have hm := mul_le_mul_of_nonneg_left hExp (mul_nonneg (by norm_num) hQ : 0≤2*Q)
    linarith only [h,hm]
  have hsum : (∑ i ∈ Finset.range n, (τ (i+1)-τ i)*q i) ≤ L*(2*Q*Real.exp (A*L)) := by
    calc
      _ ≤ ∑ i ∈ Finset.range n, (τ (i+1)-τ i)*(2*Q*Real.exp (A*L)) :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hq i (Finset.mem_range.mp hi).le) (htime i)
      _ = _ := by rw [← Finset.sum_mul, Finset.sum_range_sub]
  let B₀ := {ω | ε/2 ≤ |x ω-y ω|}
  let B₁ := {ω | ∃ j ≤ n, ε/2 ≤ |S j ω|}
  have hBad : {ω | ∃ j ≤ n, ε ≤ |X j ω-Y j ω|} ⊆ B₀ ∪ B₁ := by
    rintro ω ⟨j,hj,hω⟩
    by_cases he : ω ∈ B₀
    · exact Or.inl he
    · refine Or.inr ⟨j,hj,?_⟩
      have h0 : |x ω-y ω| < ε/2 := lt_of_not_ge he
      rw [hEq] at hω
      have h := hω.trans (abs_add_le _ _)
      linarith
  have hM₀ : P.law B₀ ≤ ENNReal.ofReal Q / ENNReal.ofReal ((ε/2)^2) :=
    measure_abs_ge_le_of_memLp hXY (half_pos hε)
  have hM₁ : P.law B₁ ≤ ENNReal.ofReal (C*Q) / ENNReal.ofReal ((ε/4)^2) := by
    have h := measure_phaseEulerFrozenPrefix_maximal_le hNoise hτ n hXm hYm hMem
      (half_pos hε) (β := β) (δ := δ) (spectral := spectral)
    refine h.trans ?_
    rw [show (ε/2)/2 = ε/4 by ring]
    apply ENNReal.div_le_div _ le_rfl
    apply ENNReal.ofReal_le_ofReal
    change (δ^2*L+2) * (∑ i ∈ Finset.range n, (τ (i+1)-τ i)*q i) ≤ C*Q
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by dsimp only [C,A]; ring)
  exact (measure_mono hBad).trans ((measure_union_le B₀ B₁).trans (add_le_add hM₀ hM₁))

end SineBetaMom

end
