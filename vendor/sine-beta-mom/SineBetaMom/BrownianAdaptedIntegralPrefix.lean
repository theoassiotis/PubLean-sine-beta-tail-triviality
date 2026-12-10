module

public import SineBetaMom.BrownianAdaptedIntegralMesh
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

def brownianAdaptedUniformClampedSum (P : PhaseModel) (F : ℝ → P.Sample → ℝ × ℝ)
    (a b : ℝ) (n : ℕ) (t : ℝ) : P.Sample → ℝ :=
  brownianAdaptedPartitionSum P F (fun i ↦ min t (phaseEulerUniformGrid a b n i)) n

theorem tendsto_brownianAdaptedUniformClampedSum_integral {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P)
    {F : ℝ → P.Sample → ℝ × ℝ}
    (hF : ∀ t, @Measurable _ _ (noisePast P t) _ (F t))
    {M : ℝ} (hBound : ∀ t ω, ‖F t ω‖ ≤ M) {a b t : ℝ} (hab : a ≤ b)
    (ht : t ∈ Icc a b)
    (hCont : ∀ᵐ ω ∂P.law, ContinuousOn (fun s ↦ F s ω) (Icc a t)) :
    Tendsto (fun n ↦ eLpNorm (brownianAdaptedUniformClampedSum P F a b n t -
      brownianAdaptedUniformIntegral hNoise hF hBound ht.1 hCont) 2 P.law) atTop (𝓝 0) := by
  apply tendsto_brownianAdaptedPartitionSum_integral hNoise hF hBound ht.1 hCont
    (fun n i ↦ min t (phaseEulerUniformGrid a b n i)) (fun n ↦ n)
  · intro n
    exact monotone_const.min (monotone_phaseEulerUniformGrid hab n)
  · intro n _
    simp only [phaseEulerUniformGrid_zero, min_eq_right ht.1]
  · intro n hn
    simp only [phaseEulerUniformGrid_last a b hn, min_eq_left ht.2]
  · intro d hd
    have hStep : Tendsto (fun n : ℕ ↦ (b-a)/(n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [hStep.eventually_lt_const hd] with n hn
    intro i _
    have hmono := monotone_phaseEulerUniformGrid hab n (Nat.le_succ i)
    by_cases hR : phaseEulerUniformGrid a b n (i+1) ≤ t
    · simpa only [min_eq_right hR, min_eq_right (hmono.trans hR), phaseEulerUniformGrid_step] using hn
    · by_cases hL : phaseEulerUniformGrid a b n i ≤ t
      · rw [min_eq_left (le_of_not_ge hR), min_eq_right hL]
        exact (sub_le_sub_right (le_of_not_ge hR) _).trans_lt
          (by simpa only [phaseEulerUniformGrid_step] using hn)
      · simp only [min_eq_left (le_of_not_ge hL), min_eq_left ((le_of_not_ge hL).trans hmono),
          sub_self]
        exact hd

def brownianAdaptedUniformPrefixIndex (a b t : ℝ) (n : ℕ) : ℕ :=
  min n ⌊(n:ℝ)*((t-a)/(b-a))⌋₊

def brownianAdaptedUniformPrefixSum (P : PhaseModel) (F : ℝ → P.Sample → ℝ × ℝ)
    (a b t : ℝ) (n : ℕ) : P.Sample → ℝ :=
  brownianAdaptedPartitionSum P F (phaseEulerUniformGrid a b n)
    (brownianAdaptedUniformPrefixIndex a b t n)

theorem brownianAdaptedUniformPrefixIndex_cell {a b t : ℝ} (hab : a < b)
    (ht : t ∈ Icc a b) {n : ℕ} (hn : 0 < n) :
    let k := brownianAdaptedUniformPrefixIndex a b t n
    k ≤ n ∧ phaseEulerUniformGrid a b n k ≤ t ∧
      t ≤ phaseEulerUniformGrid a b n (k+1) := by
  let x := (n:ℝ)*((t-a)/(b-a))
  have hba : 0 < b-a := sub_pos.mpr hab
  have hx0 : 0 ≤ x := mul_nonneg (Nat.cast_nonneg _) (div_nonneg (sub_nonneg.mpr ht.1) hba.le)
  have hxN : x ≤ (n:ℝ) := by
    dsimp [x]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) ((div_le_one hba).mpr (by linarith [ht.2]))
  have hfloorN : ⌊x⌋₊ ≤ n := Nat.floor_le_of_le hxN
  have hk : brownianAdaptedUniformPrefixIndex a b t n = ⌊x⌋₊ := Nat.min_eq_right hfloorN
  change brownianAdaptedUniformPrefixIndex a b t n ≤ n ∧ _
  rw [hk]
  have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hstep : 0 < (b-a)/(n:ℝ) := div_pos hba (by exact_mod_cast hn)
  have hcancel : x*((b-a)/(n:ℝ)) = t-a := by dsimp [x]; field_simp
  refine ⟨hfloorN, ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_right (Nat.floor_le hx0) hstep.le
    rw [hcancel] at h
    dsimp [phaseEulerUniformGrid]
    linarith
  · have h := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one x).le hstep.le
    rw [hcancel] at h
    simp only [phaseEulerUniformGrid, Nat.cast_add, Nat.cast_one]
    linarith

theorem brownianAdaptedPartitionSum_clamped_in_cell (P : PhaseModel)
    (F : ℝ → P.Sample → ℝ × ℝ) {τ : ℕ → ℝ} (hτ : Monotone τ)
    {n k : ℕ} (hk : k ≤ n) {t : ℝ} (hL : τ k ≤ t) (hR : t ≤ τ (k+1))
    (htN : t ≤ τ n) (ω : P.Sample) :
    brownianAdaptedPartitionSum P F (fun i ↦ min t (τ i)) n ω =
      brownianAdaptedPartitionSum P F τ k ω +
        ((F (τ k) ω).1*(noiseIncrement P (τ k) t ω).1 +
          (F (τ k) ω).2*(noiseIncrement P (τ k) t ω).2) := by
  by_cases hkn : k = n
  · subst k
    have ht : t = τ n := le_antisymm htN hL
    subst t
    have hEq := brownianAdaptedPartitionSum_congr P F n
      (fun i hi ↦ min_eq_right (hτ hi))
    rw [hEq]
    simp [noiseIncrement]
  · have hkn' : k < n := lt_of_le_of_ne hk hkn
    let G (i : ℕ) :=
      ((F (min t (τ i)) ω).1*(noiseIncrement P (min t (τ i)) (min t (τ (i+1))) ω).1 +
        (F (min t (τ i)) ω).2*(noiseIncrement P (min t (τ i)) (min t (τ (i+1))) ω).2)
    have hTrunc : (∑ i ∈ Finset.range n, G i) = ∑ i ∈ Finset.range (k+1), G i := by
      symm
      apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hkn'))
      intro i _ hi
      have hki : k+1 ≤ i := le_of_not_gt (fun h ↦ hi (Finset.mem_range.mpr h))
      have hti := hR.trans (hτ hki)
      simp [G, min_eq_left hti, min_eq_left (hti.trans (hτ (Nat.le_succ i))), noiseIncrement]
    change (∑ i ∈ Finset.range n, G i) = _
    rw [hTrunc, Finset.sum_range_succ]
    have hPrior : (∑ i ∈ Finset.range k, G i) = brownianAdaptedPartitionSum P F τ k ω := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      simp only [G, min_eq_right ((hτ hi'.le).trans hL),
        min_eq_right ((hτ (Nat.succ_le_of_lt hi')).trans hL)]
    rw [hPrior]
    simp only [G, min_eq_right hL, min_eq_left hR]

end SineBetaMom

end
