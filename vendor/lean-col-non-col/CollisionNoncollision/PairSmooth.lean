module

public import CollisionNoncollision.PairDerivative
public import CollisionNoncollision.PairStatistic
public import CollisionNoncollision.WindowChart
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The finite smooth representative for the pair statistic in Lemma 2.2.
The exterior terms are finite after restriction to a window containing the
spatial cutoff. Labels distinguish particles even when positions coincide. -/

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory Set
open scoped ContDiff ENNReal

noncomputable section

private theorem pairStatistic_toReal_ofTuple {n : ℕ} (y : Tuple n) {spatialCut h : ℝ → ℝ}
    (hs : ∀ t, 0 ≤ spatialCut t) (hh : ∀ t, 0 ≤ h t) :
    (pairStatistic spatialCut h (SineBetaDLR.Configuration.ofTuple y)).toReal =
      ∑ p : Fin 2 ↪ Fin n,
        spatialCut (y (p 0)) * spatialCut (y (p 1)) * h (y (p 0) - y (p 1)) := by
  rw [pairStatistic, factorialMeasure_ofTuple, lintegral_sum_measure]
  simp only [lintegral_dirac, tsum_fintype]
  unfold pairWeight
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
  apply Finset.sum_congr rfl
  intro p _
  exact ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (hs _) (hs _)) (hh _))

/-- In a window containing the spatial support and all moving coordinates,
the sector test is the finite pair test on the frozen and moving labels. -/
theorem pairCutoff_sectorRep_eqOn {spatialCut h Φ : ℝ → ℝ} {s R : ℝ}
    {m n : ℕ} (hsR : s ≤ R) (η : Configuration) (y : Tuple m)
    (hy : SineBetaDLR.Configuration.ofTuple y = interior R (exterior s η))
    (hs : ∀ t ∉ window R, spatialCut t = 0)
    (hSpatial : ∀ t, 0 ≤ spatialCut t) (hGap : ∀ t, 0 ≤ h t) :
    EqOn (sectorRep s η (pairCutoff spatialCut h Φ) (n := n))
      (fun x => Φ (finitePairSum (fun a b => spatialCut a * spatialCut b * h (a - b))
        (Fin.append y x))) (windowTuples s n) := by
  intro x hx
  change pairCutoff spatialCut h Φ ((exterior s η).add (SineBetaDLR.Configuration.ofTuple x)) = _
  rw [pairCutoff, pairStatistic_eq_interior hs, interior_add_ofTuple hsR hx, ← hy,
    ← ofTuple_append, pairStatistic_toReal_ofTuple _ hSpatial hGap]
  rfl

/-- The full finite pair sum, with every coordinate allowed to move. -/
theorem contDiff_finitePairSum {g : ℝ → ℝ → ℝ} {n : ℕ}
    (hg : ContDiff ℝ ∞ (fun p : ℝ × ℝ => g p.1 p.2)) :
    ContDiff ℝ ∞ (finitePairSum g (n := n)) := by
  unfold finitePairSum
  apply ContDiff.sum
  intro p _
  exact hg.comp ((contDiff_apply ℝ (fun _ : Fin n => ℝ) (p 0)).prodMk
    (contDiff_apply ℝ (fun _ : Fin n => ℝ) (p 1)))

/-- The local smoothness clause of Lemma 2.2. The two finite lists in the
concatenation are the moving window coordinates and the frozen exterior
coordinates seen by the compactly supported spatial cutoff. -/
theorem pairCutoff_localSmooth {spatialCut h Φ : ℝ → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hs : ∀ t ∉ window r₀, spatialCut t = 0)
    (hSpatial : ContDiff ℝ ∞ spatialCut) (hGap : ContDiff ℝ ∞ h) (hPhi : ContDiff ℝ ∞ Φ)
    (hSpatial0 : ∀ t, 0 ≤ spatialCut t) (hGap0 : ∀ t, 0 ≤ h t) (hPhi0 : ∀ t, Φ t ∈ Icc 0 1) :
    IsLocalSmooth (pairCutoff spatialCut h Φ) := by
  refine ⟨isLocal_pairCutoff hr₀ hs hSpatial.continuous.measurable hGap.continuous.measurable
    hPhi.continuous.measurable, ⟨1, fun θ => ?_⟩, ?_⟩
  · exact (abs_of_nonneg (hPhi0 _).1).trans_le (hPhi0 _).2
  intro r _ η n
  let R := max r r₀
  have hrR : r ≤ R := le_max_left _ _
  have hr₀R : r₀ ≤ R := le_max_right _ _
  have hsR : ∀ t ∉ window R, spatialCut t = 0 :=
    fun t ht => hs t (fun ht' => ht (window_subset_of_le hr₀R ht'))
  obtain ⟨y', hy'⟩ := SineBetaDLR.Configuration.exists_tuple_of_mem_fibre (measurableSet_window R)
    ((exterior r η).restrict_fibre (measurableSet_window R) (Metric.isBounded_Ioo (-R) R))
  let m := (exterior r η).count (window R)
  let y : Tuple m := fun i => (y' i : ℝ)
  have hy : SineBetaDLR.Configuration.ofTuple y = interior R (exterior r η) := hy'
  let g (x : Tuple n) := Φ (∑ p : Fin 2 ↪ Fin (m + n),
    spatialCut (Fin.append y x (p 0)) * spatialCut (Fin.append y x (p 1)) *
        h (Fin.append y x (p 0) - Fin.append y x (p 1)))
  have hg : ContDiff ℝ ∞ g := by
    have happ (i : Fin (m + n)) : ContDiff ℝ ∞ (fun x : Tuple n => Fin.append y x i) := by
      refine Fin.addCases ?_ ?_ i
      · intro j
        simpa only [Fin.append_left] using (contDiff_const (c := y j) (E := Tuple n))
      · intro j
        simpa only [Fin.append_right] using (contDiff_apply ℝ (fun _ : Fin n => ℝ) (n := ∞) j)
    apply hPhi.comp
    apply ContDiff.sum
    intro p _
    exact ((hSpatial.comp (happ (p 0))).mul (hSpatial.comp (happ (p 1)))).mul
      (hGap.comp ((happ (p 0)).sub (happ (p 1))))
  exact hg.contDiffOn.congr (pairCutoff_sectorRep_eqOn hrR η y hy hsR hSpatial0 hGap0)

end

end CollisionNoncollision

end
