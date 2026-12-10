module

public import SineBetaMom.BrownianWeightedIntegralDisjoint
public import SineBetaMom.BrownianWeightedIntegralL2
public import SineBetaMom.BrownianWeightedIntegralBlockLimit

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal Topology

namespace SineBetaMom

/-- The uniform left sums on disjoint intervals have their exact product law,
even when the intervals are not on a common uniform grid. -/
theorem hasLaw_brownianUniformWeightedBlocks {Ω J : Type*} [MeasurableSpace Ω]
    [Fintype J] [DecidableEq J] {μ : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B μ) (g : J → ℝ → ℝ) {a b : J → ℝ}
    (hab : ∀ j, a j ≤ b j) (hDisjoint : ∀ j k, j ≠ k → b j ≤ a k ∨ b k ≤ a j) (n : ℕ) :
    HasLaw (fun ω j => brownianUniformWeightedSum B (g j) (a j) (b j) n ω)
      (Measure.pi fun j => gaussianReal 0 (brownianUniformWeightedVariance (g j) (a j) (b j) n)) μ := by
  let u (j : J) := phaseEulerUniformGrid (a j) (b j) n
  let l (i : J × Fin n) := (u i.1 i.2.val).toNNReal
  let r (i : J × Fin n) := (u i.1 (i.2.val+1)).toNNReal
  let f (i : J × Fin n) := g i.1 (u i.1 i.2.val)
  have hU (j : J) : Monotone (u j) := monotone_phaseEulerUniformGrid (hab j) n
  have hLR (i : J × Fin n) : l i ≤ r i :=
    Real.toNNReal_mono (hU i.1 (Nat.le_succ _))
  have hD (i j : J × Fin n) (hij : i ≠ j) : r i ≤ l j ∨ r j ≤ l i := by
    by_cases hSame : i.1 = j.1
    · have hIndex : i.2 ≠ j.2 := fun h => hij (Prod.ext hSame h)
      rcases lt_or_gt_of_ne hIndex with h | h
      · left
        apply Real.toNNReal_mono
        rw [hSame]
        exact hU j.1 (Nat.succ_le_of_lt h)
      · right
        apply Real.toNNReal_mono
        rw [hSame]
        exact hU j.1 (Nat.succ_le_of_lt h)
    · have hEnd (k : J × Fin n) : u k.1 (k.2.val+1) ≤ b k.1 :=
        (phaseEulerUniformGrid_mem_Icc (hab k.1) (Nat.zero_lt_of_lt k.2.isLt)
          (Nat.succ_le_of_lt k.2.isLt)).2
      have hStart (k : J × Fin n) : a k.1 ≤ u k.1 k.2.val :=
        (phaseEulerUniformGrid_mem_Icc (hab k.1) (Nat.zero_lt_of_lt k.2.isLt) k.2.isLt.le).1
      rcases hDisjoint i.1 j.1 hSame with h | h
      · exact Or.inl (Real.toNNReal_mono ((hEnd i).trans (h.trans (hStart j))))
      · exact Or.inr (Real.toNNReal_mono ((hEnd j).trans (h.trans (hStart i))))
  have hF := hasLaw_brownianDisjointWeightedBlockSums hB hLR hD f Prod.fst
  let e (j : J) : {i : J × Fin n // i.1 = j} ≃ Fin n :=
    ⟨fun i => i.val.2, fun i => ⟨(j,i),rfl⟩,
      fun i => Subtype.ext (Prod.ext i.property.symm rfl), fun _ => rfl⟩
  have hVariances (j : J) :
      (∑ i : {i : J × Fin n // i.1 = j},
        NNReal.mk ((f i.val)^2) (sq_nonneg _) * nndist (r i.val : ℝ) (l i.val : ℝ)) =
        brownianUniformWeightedVariance (g j) (a j) (b j) n := by
    unfold brownianUniformWeightedVariance brownianWeightedVariance
    trans ∑ i : Fin n, NNReal.mk ((f (j,i))^2) (sq_nonneg _) *
      nndist (r (j,i) : ℝ) (l (j,i) : ℝ)
    · exact (Equiv.sum_comp (e j).symm _).symm
    · apply Finset.sum_congr rfl
      intro i _
      have hEq : nndist (r (j,i) : ℝ) (l (j,i) : ℝ) = r (j,i) - l (j,i) := by
        apply NNReal.coe_injective
        rw [NNReal.coe_sub (hLR (j,i))]
        change dist (r (j,i) : ℝ) (l (j,i) : ℝ) = _
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hLR (j,i))))]
      rw [hEq]
      rfl
  have hMeasures :
      (Measure.pi fun j => gaussianReal 0 (∑ i : {i : J × Fin n // i.1 = j},
        NNReal.mk ((f i.val)^2) (sq_nonneg _) * nndist (r i.val : ℝ) (l i.val : ℝ))) =
      (Measure.pi fun j => gaussianReal 0 (brownianUniformWeightedVariance (g j) (a j) (b j) n)) := by
    simp_rw [hVariances]
  rw [hMeasures] at hF
  apply hF.congr
  refine Eventually.of_forall fun ω => ?_
  funext j
  let F (i : {i : J × Fin n // i.1 = j}) := f i.val * (B (r i.val) ω - B (l i.val) ω)
  change (∑ i : Fin n, F ((e j).symm i)) = ∑ i, F i
  exact Equiv.sum_comp (e j).symm F

/-- On disjoint intervals the L² left-sum limits form an independent
Gaussian block row with the exact variance integrals. -/
theorem exists_brownianUniformWeightedBlockIntegrals {Ω J : Type*} [MeasurableSpace Ω]
    [Fintype J] [DecidableEq J] {μ : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B μ) {g : J → ℝ → ℝ} (hg : ∀ j, Continuous (g j))
    {a b : J → ℝ} (ha : ∀ j, 0 ≤ a j) (hab : ∀ j, a j ≤ b j)
    (hDisjoint : ∀ j k, j ≠ k → b j ≤ a k ∨ b k ≤ a j) :
    ∃ I : Ω → J → ℝ, HasLaw I (Measure.pi fun j => gaussianReal 0
        ((∫ t in a j..b j, (g j t)^2).toNNReal)) μ ∧
      ∀ j, MemLp (fun ω => I ω j) 2 μ ∧
        Tendsto (fun n => eLpNorm (fun ω =>
          brownianUniformWeightedSum B (g j) (a j) (b j) n ω - I ω j) 2 μ)
          atTop (𝓝 0) := by
  let : IsProbabilityMeasure μ := hB.isGaussianProcess.isProbabilityMeasure
  have hParts (j : J) := exists_brownianUniformWeightedIntegral hB (hg j) (ha j) (hab j)
  choose L hLp hL hConv using hParts
  let I (ω : Ω) (j : J) := L j ω
  have hI : AEMeasurable I μ := AEMeasurable.of_eval fun j => (hL j).aemeasurable
  refine ⟨I, ?_, fun j => ⟨hLp j,hConv j⟩⟩
  exact hasLaw_centeredGaussianPi_of_tendsto_eLpNorm hI
    (hasLaw_brownianUniformWeightedBlocks hB g hab hDisjoint)
    (fun j => tendsto_brownianUniformWeightedVariance (hg j) (ha j) (hab j)) hConv

end SineBetaMom

end
