module

public import SineBetaMom.ReversedCanonicalStochasticRiemann

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Interval Topology

namespace SineBetaMom

/-- The global chart-free phase differential is jointly continuous away
from the zero vector. -/
theorem continuousOn_reversedCanonicalStochastic_differential
    {X : Type*} [TopologicalSpace X] {K : Set X} {p v : X → ℝ × ℝ}
    (hp : ContinuousOn p K) (hv : ContinuousOn v K)
    (hne : ∀ x ∈ K, p x ≠ 0) :
    ContinuousOn (fun x => canonicalPhaseAngleDifferential (p x) (v x)) K := by
  have hR : ContinuousOn (fun x => canonicalPhaseRadiusSq (p x)) K := by
    unfold canonicalPhaseRadiusSq
    exact (hp.fst.pow 2).add (hp.snd.pow 2)
  have hR0 : ∀ x ∈ K, canonicalPhaseRadiusSq (p x) ≠ 0 :=
    fun x hx => (canonicalPhaseRadiusSq_pos (hne x hx)).ne'
  have h := (((hp.snd.const_mul 2).div hR hR0).mul hv.fst).add
      (((hp.fst.const_mul (-2)).div hR hR0).mul hv.snd)
  apply h.congr
  intro x hx
  simp [canonicalPhaseAngleDifferential,canonicalPhaseAngleGradient]


/-- Frozen right-frame canonical increments converge, after applying the
left phase differential, to the actual diagonal finite-variation integral. -/
theorem tendsto_reversedCanonicalStochastic_finiteVariation
    {a b : ℝ} (hab : a ≤ b) {p g : ℝ → ℝ × ℝ} {x y : ℝ → ℝ}
    (hp : ContinuousOn p (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hx : ContinuousOn x (Icc a b)) (hy : ContinuousOn y (Icc a b))
    (hne : ∀ t ∈ Icc a b, p t ≠ 0) :
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n,
      canonicalPhaseAngleDifferential (p (phaseEulerUniformGrid a b n j))
        (∫ u in phaseEulerUniformGrid a b n j..phaseEulerUniformGrid a b n (j+1),
          ( (g u).1-x (phaseEulerUniformGrid a b n (j+1))*(g u).2,
            y (phaseEulerUniformGrid a b n (j+1))*(g u).2))) atTop
      (𝓝 (∫ u in Icc a b,
        canonicalPhaseAngleDifferential (p u) ((g u).1-x u*(g u).2,y u*(g u).2))) := by
  let K := Icc a b
  let F : ℝ × (ℝ × ℝ) → ℝ := fun q => canonicalPhaseAngleDifferential (p q.1)
    ((g q.2.2).1-x q.2.1*(g q.2.2).2,y q.2.1*(g q.2.2).2)
  have hL : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => p q.1) (K ×ˢ (K ×ˢ K)) :=
    hp.comp continuous_fst.continuousOn (fun _ h => h.1)
  have hG : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => g q.2.2) (K ×ˢ (K ×ˢ K)) :=
    hg.comp (continuous_snd.snd).continuousOn (fun _ h => h.2.2)
  have hX : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => x q.2.1) (K ×ˢ (K ×ˢ K)) :=
    hx.comp (continuous_snd.fst).continuousOn (fun _ h => h.2.1)
  have hY : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => y q.2.1) (K ×ˢ (K ×ˢ K)) :=
    hy.comp (continuous_snd.fst).continuousOn (fun _ h => h.2.1)
  have hF : ContinuousOn F (K ×ˢ (K ×ˢ K)) :=
    continuousOn_reversedCanonicalStochastic_differential hL
      ((hG.fst.sub (hX.mul hG.snd)).prodMk (hY.mul hG.snd))
      (fun q hq => hne q.1 hq.1)
  have h := tendsto_reversedCanonicalStochastic_diagonal_integral hab hF
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  apply Finset.sum_congr rfl
  intro j hj
  let s := phaseEulerUniformGrid a b n j
  let t := phaseEulerUniformGrid a b n (j+1)
  have hSub : uIcc s t ⊆ Icc a b := by
    rw [Set.uIcc_of_le (monotone_phaseEulerUniformGrid hab n (Nat.le_succ j))]
    exact Icc_subset_Icc
      (phaseEulerUniformGrid_mem_Icc hab hn (Finset.mem_range.mp hj).le).1
      (phaseEulerUniformGrid_mem_Icc hab hn (Nat.succ_le_of_lt (Finset.mem_range.mp hj))).2
  have hI : IntervalIntegrable (fun u => ((g u).1-x t*(g u).2,y t*(g u).2)) volume s t :=
    ((hg.fst.sub (continuousOn_const.mul hg.snd)).prodMk
      (continuousOn_const.mul hg.snd)).mono hSub |>.intervalIntegrable
  exact (canonicalPhaseAngleDifferential (p s)).intervalIntegral_comp_comm hI

end SineBetaMom

end
