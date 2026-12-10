module

public import SineBetaMom.HyperbolicWeightedStep
public import SineBetaMom.PhaseEulerCells
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

/-- On a nonempty uniform grid, subtracting the whole horizontal increment
amounts to subtracting one from every normalized left-point weight. -/
theorem hyperbolicNormalizedLeftSum_sub_increment_eq (P : PhaseModel) (c a b : ℝ)
    {n : ℕ} (hn : 0 < n) (ω : P.Sample) :
    hyperbolicNormalizedLeftSum P c a b n ω - (noiseIncrement P a b ω).1 =
      let t := phaseEulerUniformGrid a b n
      ∑ j ∈ Finset.range n,
        (hyperbolicRelativeWeight P c a (t j) ω - 1) * (noiseIncrement P (t j) (t (j+1)) ω).1 := by
  dsimp only [hyperbolicNormalizedLeftSum]
  simp only [sub_mul, one_mul, Finset.sum_sub_distrib]
  congr 1
  change (noiseIncrement P a b ω).1 =
    ∑ j ∈ Finset.range n, ((P.noise (phaseEulerUniformGrid a b n (j+1)) ω).1 -
      (P.noise (phaseEulerUniformGrid a b n j) ω).1)
  rw [Finset.sum_range_sub (fun j => (P.noise (phaseEulerUniformGrid a b n j) ω).1) n,
    phaseEulerUniformGrid_zero, phaseEulerUniformGrid_last a b hn]
  rfl

private theorem fineHyperbolicCells_nonoverlap {J : Type*} [Fintype J] {a b : J → ℝ}
    (h : NonoverlappingTimeCells Finset.univ a b) {m : ℕ} (hm : 0 < m) :
    NonoverlappingTimeCells (Finset.univ : Finset (J × Fin m))
      (fun p => phaseEulerUniformGrid (a p.1) (b p.1) m p.2.val)
      (fun p => phaseEulerUniformGrid (a p.1) (b p.1) m (p.2.val+1)) := by
  let τ (j : J) := phaseEulerUniformGrid (a j) (b j) m
  have hτ (j : J) := monotone_phaseEulerUniformGrid (h.1 j (Finset.mem_univ _)) m
  have hA (j : J) (k : ℕ) : a j ≤ τ j k := by
    simpa only [τ, phaseEulerUniformGrid_zero] using hτ j (Nat.zero_le k)
  have hB (j : J) (k : Fin m) : τ j (k.val+1) ≤ b j :=
    (hτ j (Nat.succ_le_of_lt k.isLt)).trans_eq (phaseEulerUniformGrid_last _ _ hm)
  have hZ (j : J) (hj : a j = b j) (k l : ℕ) : τ j k = τ j l := by
    simp [τ,phaseEulerUniformGrid,hj]
  refine ⟨fun p _ => hτ p.1 (Nat.le_succ _),?_⟩
  rintro ⟨j,k⟩ _ ⟨l,i⟩ _ hp
  rcases eq_or_ne j l with rfl | hjl
  · have hki : k.val ≠ i.val := fun hval => hp (congrArg (Prod.mk j) (Fin.ext hval))
    rcases lt_or_gt_of_ne hki with hk | hi
    · exact Or.inl (hτ j (Nat.succ_le_of_lt hk))
    · exact Or.inr (Or.inl (hτ j (Nat.succ_le_of_lt hi)))
  · rcases h.2 j (Finset.mem_univ _) l (Finset.mem_univ _) hjl with hj | hl | hz | hz
    · exact Or.inl ((hB j k).trans (hj.trans (hA l i.val)))
    · exact Or.inr (Or.inl ((hB l i).trans (hl.trans (hA j k.val))))
    · exact Or.inr (Or.inr (Or.inl (hZ j hz k.val (k.val+1))))
    · exact Or.inr (Or.inr (Or.inr (hZ l hz i.val (i.val+1))))

/-- A bounded raw-past multiplier on each coarse interval can be carried
unchanged through the fine grids. The left-sum isometry bounds the resulting
mean square by the sum of squared coarse lengths. -/
theorem hyperbolicWeightedStep_fineRow_memLp_and_sq_le
    {P : PhaseModel} [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P)
    {J : Type*} [Fintype J] {a b : J → ℝ} (h : NonoverlappingTimeCells Finset.univ a b)
    {c T R : ℝ} (hT : ∀ j, b j-a j ≤ T) (_hR : 0 ≤ R)
    {F : J → P.Sample → ℝ}
    (hF : ∀ j, @Measurable P.Sample ℝ (noisePast P (a j)) inferInstance (F j))
    (hFb : ∀ j ω, |F j ω| ≤ R) {m : ℕ} (hm : 0 < m) :
    let S (ω : P.Sample) := ∑ j, F j ω * (hyperbolicNormalizedLeftSum P c (a j) (b j) m ω -
      (noiseIncrement P (a j) (b j) ω).1)
    MemLp S 2 P.law ∧ (∫ ω, (S ω)^2 ∂P.law) ≤
      R^2 * hyperbolicRelativeWeightMomentBound c T * ∑ j, (b j-a j)^2 := by
  classical
  let τ (j : J) := phaseEulerUniformGrid (a j) (b j) m
  let u (p : J × Fin m) := τ p.1 p.2.val
  let v (p : J × Fin m) := τ p.1 (p.2.val+1)
  let Y (p : J × Fin m) (ω : P.Sample) := hyperbolicRelativeWeight P c (a p.1) (u p) ω - 1
  let H (p : J × Fin m) (ω : P.Sample) := F p.1 ω * Y p ω
  let K := hyperbolicRelativeWeightMomentBound c T
  let Z (ω : P.Sample) := ∑ p : J × Fin m, H p ω * (noiseIncrement P (u p) (v p) ω).1
  let S (ω : P.Sample) := ∑ j, F j ω * (hyperbolicNormalizedLeftSum P c (a j) (b j) m ω -
    (noiseIncrement P (a j) (b j) ω).1)
  have hτ (j : J) := monotone_phaseEulerUniformGrid (h.1 j (Finset.mem_univ _)) m
  have hu (p : J × Fin m) : a p.1 ≤ u p := by
    simpa only [u,τ,phaseEulerUniformGrid_zero] using hτ p.1 (Nat.zero_le p.2.val)
  have hv (p : J × Fin m) : v p ≤ b p.1 :=
    (hτ p.1 (Nat.succ_le_of_lt p.2.isLt)).trans_eq (phaseEulerUniformGrid_last _ _ hm)
  have hCells : NonoverlappingTimeCells (Finset.univ : Finset (J × Fin m)) u v :=
    fineHyperbolicCells_nonoverlap h hm
  have hH (p : J × Fin m) : @Measurable P.Sample ℝ (noisePast P (u p)) inferInstance (H p) :=
    ((hF p.1).mono (monotone_noisePast P (hu p)) le_rfl).mul
      ((measurable_hyperbolicRelativeWeight_past P c (hu p) le_rfl).sub_const 1)
  have hYLp (p : J × Fin m) : MemLp (Y p) 2 P.law :=
    (memLp_hyperbolicRelativeWeight hNoise (hu p) c).sub (memLp_const 1)
  have hHLp (p : J × Fin m) : MemLp (H p) 2 P.law := by
    have hM := (hH p).mono (noisePast_le_space hNoise (u p)) le_rfl
    apply ((hYLp p).norm.const_mul R).mono' hM.aestronglyMeasurable
    exact Eventually.of_forall fun ω => by
      change ‖F p.1 ω * Y p ω‖ ≤ R * ‖Y p ω‖
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_right (hFb p.1 ω) (abs_nonneg _)
  have hNorm (p : J × Fin m) :
      (∫ ω, (H p ω)^2 ∂P.law) ≤ R^2 * K * (b p.1-a p.1) := by
    have hud := sub_le_sub_right ((hCells.1 p (Finset.mem_univ _)).trans (hv p)) (a p.1)
    have hY := integral_hyperbolicRelativeWeight_sub_one_sq_le hNoise (hu p) (hud.trans (hT p.1)) c
    calc
      _ ≤ ∫ ω, R^2*(Y p ω)^2 ∂P.law := by
        refine integral_mono (hHLp p).integrable_sq ((hYLp p).integrable_sq.const_mul _) fun ω => ?_
        rw [show (H p ω)^2 = (F p.1 ω)^2*(Y p ω)^2 by unfold H; rw [mul_pow]]
        exact mul_le_mul_of_nonneg_right
          (by rw [← sq_abs (F p.1 ω)]; exact pow_le_pow_left₀ (abs_nonneg _) (hFb p.1 ω) 2) (sq_nonneg _)
      _ = R^2 * ∫ ω, (Y p ω)^2 ∂P.law := integral_const_mul _ _
      _ ≤ R^2 * (K * (u p-a p.1)) := mul_le_mul_of_nonneg_left hY (sq_nonneg _)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left hud
          (mul_nonneg (sq_nonneg _) (hyperbolicRelativeWeightMomentBound_nonneg c T))
  have hEq : S = Z := by
    funext ω
    unfold S Z
    simp_rw [hyperbolicNormalizedLeftSum_sub_increment_eq P c _ _ hm ω, Finset.mul_sum]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    let G (i : ℕ) := (F j ω * (hyperbolicRelativeWeight P c (a j) (τ j i) ω - 1)) *
      (noiseIncrement P (τ j i) (τ j (i+1)) ω).1
    have hg : (∑ y : Fin m, H (j,y) ω * (noiseIncrement P (u (j,y)) (v (j,y)) ω).1) =
        ∑ i ∈ Finset.range m,G i := Fin.sum_univ_eq_sum_range G m
    rw [hg]
    exact Finset.sum_congr rfl fun i _ => by unfold G τ; ring
  have hIsometry := integral_adaptedNoiseCells_sq hNoise Finset.univ hCells
    (F := H) (H := fun _ _ => 0) (fun p _ => hH p) (fun _ _ => measurable_const)
    (fun p _ => hHLp p) (fun _ _ => memLp_const 0)
  have hZ : MemLp Z 2 P.law ∧
      (∫ ω, (Z ω)^2 ∂P.law) =
        ∑ p : J × Fin m, (v p-u p) * (∫ ω, (H p ω)^2 ∂P.law) := by
    simpa only [Z,zero_mul,add_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] using hIsometry
  change MemLp S 2 P.law ∧ (∫ ω, (S ω)^2 ∂P.law) ≤ R^2*K*∑ j, (b j-a j)^2
  rw [hEq]
  refine ⟨hZ.1,?_⟩
  rw [hZ.2]
  calc
    _ ≤ ∑ p : J × Fin m, (v p-u p) * (R^2*K*(b p.1-a p.1)) :=
      Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hNorm p) (sub_nonneg.mpr (hCells.1 p hp))
    _ = R^2*K*∑ j, (b j-a j)^2 := by
      rw [Fintype.sum_prod_type,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      change (∑ k : Fin m, (v (j,k)-u (j,k))*(R^2*K*(b j-a j))) = _
      rw [← Finset.sum_mul]
      have hSum : (∑ k : Fin m, (v (j,k)-u (j,k))) = b j-a j := by
        change (∑ k : Fin m, (τ j (k.val+1)-τ j k.val)) = _
        rw [Fin.sum_univ_eq_sum_range (fun k => τ j (k+1)-τ j k),
          Finset.sum_range_sub (τ j) m]
        simp only [τ,phaseEulerUniformGrid_zero,phaseEulerUniformGrid_last _ _ hm]
      rw [hSum]
      ring

end SineBetaMom

end
