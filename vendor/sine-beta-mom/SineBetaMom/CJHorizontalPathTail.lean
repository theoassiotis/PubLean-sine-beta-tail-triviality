module

public import SineBetaMom.CJHorizontalPathSourceBound
public import SineBetaMom.CJHorizontalPathClippingError

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal

namespace SineBetaMom

theorem cjHorizontalSourceLaw_isProbabilityMeasure {β δ : ℝ}
    (hβ : 0 < β) (hδ : 0 ≤ δ) (n : ℕ) : IsProbabilityMeasure (cjVerticalSourceLaw β δ n) := by
  have hs (j : Fin n) : 0 < cjVerticalSourceShape β n j :=
    (by positivity : 0 < β / 2).trans_le (cjVerticalSourceShape_ge hβ n j)
  let _ (j : Fin n) := cjBetaPrimeLaw_isProbabilityMeasure (hs j)
    (by have := hs j; positivity : 0 < cjVerticalSourceShape β n j + 2 * δ + 1)
  exact inferInstanceAs (IsProbabilityMeasure (Measure.pi _))

theorem measurableSet_cjHorizontal_weighted_tail {Y : Type*} [MeasurableSpace Y]
    {n : ℕ} (c : Y → Fin n → ℝ) (hc : ∀ j, Measurable (fun y => c y j))
    (w : ℕ → ℝ) (R : ℝ) :
    MeasurableSet {a : Y × (Fin n → ℝ) | ∃ k < n,
      R * w k ≤ |cjHorizontalPartial (c a.1) n a.2 - cjHorizontalPartial (c a.1) k a.2|} := by
  have hPartial (k : ℕ) : Measurable (fun a : Y × (Fin n → ℝ) => cjHorizontalPartial (c a.1) k a.2) := by
    apply Finset.measurable_sum
    intro j _
    exact ((hc j).comp measurable_fst).mul ((measurable_pi_apply j).comp measurable_snd)
  have hSet : {a : Y × (Fin n → ℝ) | ∃ k < n,
      R * w k ≤ |cjHorizontalPartial (c a.1) n a.2 - cjHorizontalPartial (c a.1) k a.2|} =
      ⋃ k : ℕ, {a | k < n ∧
        R * w k ≤ |cjHorizontalPartial (c a.1) n a.2 - cjHorizontalPartial (c a.1) k a.2|} := by
    ext a
    simp
  rw [hSet]
  apply MeasurableSet.iUnion
  intro k
  by_cases hk : k < n
  · have hAbs : Measurable (fun a : Y × (Fin n → ℝ) =>
        |cjHorizontalPartial (c a.1) n a.2 - cjHorizontalPartial (c a.1) k a.2|) := by
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using ((hPartial n).sub (hPartial k)).norm
    simpa only [hk, true_and] using (measurableSet_le measurable_const hAbs)
  · simp only [hk, false_and, ofPred_false]
    exact MeasurableSet.empty

/-- Averaging the vertical envelope gives the complete hybrid-row tail.
All constants are independent of n; the actual terminal coefficient is used. -/
theorem cjHorizontal_hybrid_tail {β δ ε T p t K R : ℝ} {L n : ℕ}
    (hβ : 0 < β) (hδ : 0 ≤ δ) (hε : 0 < ε) (hεc : ε < cjVerticalDriftRate β δ)
    (hT : 0 ≤ T) (hL : 2 ≤ β * (L : ℝ)) (hp : 0 < p) (hp₁ : p ≤ 1)
    (hGap : p ≤ 2 * (cjVerticalDriftRate β δ - ε - t))
    (ht : 0 ≤ t) (hK : 0 ≤ K) (hR : 0 < R) :
    (cjVerticalSourceLaw β δ n).prod
      (Measure.pi fun j : Fin (n + 1) => cjHorizontalHybridLaw β δ T L j)
      {a | ∃ k < n + 1, R * cjVerticalSourceBase n k ^ t ≤
        |cjHorizontalPartial (cjHorizontalSourceCoefficient a.1) (n + 1) a.2 -
          cjHorizontalPartial (cjHorizontalSourceCoefficient a.1) k a.2|} ≤
      cjVerticalSourceLaw β δ n {y | K < cjVerticalSourceKappa β δ ε n y} +
        ENNReal.ofReal (64 * K ^ (2 : ℕ) * (4 / β + T ^ (2 : ℕ) * (L : ℝ)) /
          (p * R ^ (2 : ℕ))) := by
  let μ := cjVerticalSourceLaw β δ n
  let ν := Measure.pi fun j : Fin (n + 1) => cjHorizontalHybridLaw β δ T L j
  let _ (j : Fin (n + 1)) := cjHorizontalHybridLaw_isProbabilityMeasure hβ hδ T L j
  have hs (j : Fin n) : 0 < cjVerticalSourceShape β n j :=
    (by positivity : 0 < β / 2).trans_le (cjVerticalSourceShape_ge hβ n j)
  let _ (j : Fin n) := cjBetaPrimeLaw_isProbabilityMeasure (hs j)
    (by have := hs j; positivity : 0 < cjVerticalSourceShape β n j + 2 * δ + 1)
  letI : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))
  let c := cjHorizontalSourceCoefficient (n := n)
  let A : Set (Fin n → ℝ) := {y | cjVerticalSourceKappa β δ ε n y ≤ K ∧
    ∀ j : Fin (n + 1), c y j ^ (2 : ℕ) ≤
      4 * K ^ (2 : ℕ) * cjHorizontalMeshBase j ^ (2 * (cjVerticalDriftRate β δ - ε))}
  have hA : MeasurableSet A := by
    change MeasurableSet ({y | cjVerticalSourceKappa β δ ε n y ≤ K} ∩
      {y | ∀ j : Fin (n + 1), c y j ^ (2 : ℕ) ≤
        4 * K ^ (2 : ℕ) * cjHorizontalMeshBase j ^ (2 * (cjVerticalDriftRate β δ - ε))})
    apply (measurableSet_le ((cjProposition34_real hβ hδ hε hεc).1 n) measurable_const).inter
    have hSet : {y : Fin n → ℝ | ∀ j : Fin (n + 1), c y j ^ (2 : ℕ) ≤
      4 * K ^ (2 : ℕ) * cjHorizontalMeshBase j ^ (2 * (cjVerticalDriftRate β δ - ε))} =
      ⋂ j : Fin (n + 1), {y | c y j ^ (2 : ℕ) ≤
        4 * K ^ (2 : ℕ) * cjHorizontalMeshBase j ^ (2 * (cjVerticalDriftRate β δ - ε))} := by ext y; simp
    rw [hSet]
    apply MeasurableSet.iInter
    intro j
    exact measurableSet_le ((measurable_cjHorizontalSourceCoefficient n j).pow_const 2) measurable_const
  let E : Set ((Fin n → ℝ) × (Fin (n + 1) → ℝ)) := {a | ∃ k < n + 1,
    R * cjVerticalSourceBase n k ^ t ≤
      |cjHorizontalPartial (c a.1) (n + 1) a.2 - cjHorizontalPartial (c a.1) k a.2|}
  have hAE : ∀ᵐ a ∂μ.prod ν,
      a ∈ E → K < cjVerticalSourceKappa β δ ε n a.1 ∨ (a.1 ∈ A ∧ a ∈ E) := by
    have hPull := (measurePreserving_fst (μ := μ) (ν := ν)).quasiMeasurePreserving.ae
      (ae_cjHorizontalSourceCoefficient_sq_le hβ hδ hε hεc n)
    filter_upwards [hPull] with a ha hEa
    by_cases hBad : K < cjVerticalSourceKappa β δ ε n a.1
    · exact Or.inl hBad
    · refine Or.inr ⟨⟨le_of_not_gt hBad, fun j => ?_⟩, hEa⟩
      have hκ := ((cjProposition34_real hβ hδ hε hεc).2.1 n a.1).le
      have hSq := (sq_le_sq₀ hκ hK).mpr (le_of_not_gt hBad)
      exact (ha j).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hSq (by norm_num)) (Real.rpow_nonneg (cjHorizontalMeshBase_pos (Nat.succ_pos _) j).le _))
  have hBadSet : MeasurableSet {y | K < cjVerticalSourceKappa β δ ε n y} :=
    measurableSet_lt measurable_const ((cjProposition34_real hβ hδ hε hεc).1 n)
  have hBad := (measurePreserving_fst (μ := μ) (ν := ν)).measure_preimage hBadSet.nullMeasurableSet
  have hGood := cjHorizontal_hybrid_source_good_bound (μ := μ) hβ hδ hT hL hp hp₁ hGap ht hR
    c (measurable_cjHorizontalSourceCoefficient n) hA (fun y hy => hy.2)
  have hMono : μ.prod ν E ≤ μ.prod ν
      (Prod.fst ⁻¹' {y | K < cjVerticalSourceKappa β δ ε n y} ∪ {a | a.1 ∈ A ∧ a ∈ E}) := by
    apply measure_mono_ae
    filter_upwards [hAE] with a ha
    exact ha
  exact hMono.trans ((measure_union_le _ _).trans
    (add_le_add (le_of_eq hBad) hGood))

/-- Explicit rank-uniform tail for the exact finite Pearson row. No
truncation remains in the sampled law; clipping occurs only in the proof. -/
theorem cjHorizontal_source_tail {β δ ε T p t K R : ℝ} {L n : ℕ}
    (hβ : 0 < β) (hδ : 0 ≤ δ) (hε : 0 < ε) (hεc : ε < cjVerticalDriftRate β δ)
    (hT : 0 < T) (hL : 2 ≤ β * (L : ℝ)) (hp : 0 < p) (hp₁ : p ≤ 1)
    (hGap : p ≤ 2 * (cjVerticalDriftRate β δ - ε - t))
    (ht : 0 ≤ t) (hK : 0 ≤ K) (hR : 0 < R) :
    (cjVerticalSourceLaw β δ n).prod
      (Measure.pi fun j : Fin (n + 1) => cjPearsonLaw (cjHorizontalPearsonShape β δ j))
      {a | ∃ k < n + 1, R * cjVerticalSourceBase n k ^ t ≤
        |cjHorizontalPartial (cjHorizontalSourceCoefficient a.1) (n + 1) a.2 -
          cjHorizontalPartial (cjHorizontalSourceCoefficient a.1) k a.2|} ≤
      ENNReal.ofReal ((∑ r : Fin L, cjHorizontalLowRankMoment β δ r.val) / T ^ (1 / 2 : ℝ)) +
      cjVerticalSourceLaw β δ n {y | K < cjVerticalSourceKappa β δ ε n y} +
        ENNReal.ofReal (64 * K ^ (2 : ℕ) * (4 / β + T ^ (2 : ℕ) * (L : ℝ)) /
          (p * R ^ (2 : ℕ))) := by
  let _ := cjHorizontalSourceLaw_isProbabilityMeasure hβ hδ n
  have hCouple := cjHorizontal_product_clipping_event_bound (μ := cjVerticalSourceLaw β δ n)
    (T := T) hβ hδ L n (measurableSet_cjHorizontal_weighted_tail
      cjHorizontalSourceCoefficient (measurable_cjHorizontalSourceCoefficient n)
      (fun k => cjVerticalSourceBase n k ^ t) R)
  exact hCouple.trans ((add_le_add
    (cjHorizontalHybridMap_changed_moment_bound hβ hδ hT L n)
    (cjHorizontal_hybrid_tail hβ hδ hε hεc hT.le hL hp hp₁ hGap ht hK hR)).trans_eq (by
      rw [add_assoc]))

end SineBetaMom

end
