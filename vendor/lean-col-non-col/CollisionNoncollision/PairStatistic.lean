module

public import CollisionNoncollision.FactorialChart
public import CollisionNoncollision.Statements
public import Mathlib.Data.Fintype.CardEmbedding

/-! The factorial pair statistic and its lower bound at a collision, (2.4)–(2.5)
and the last step of Lemma 2.2. The two terms come from distinct particle indices. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory Set
open scoped ENNReal

noncomputable section

/-- Exactly the configurations with a repeated particle position contribute
an ordered factorial atom at the repeated pair. -/
theorem factorialMeasure_repeatedPair (θ : Configuration) (x : ℝ) :
    factorialMeasure θ 2 {pairTuple x x} =
      (θ.count {x} : ℝ≥0∞) * ((θ.count {x} - 1 : ℕ) : ℝ≥0∞) := by
  classical
  let n := θ.count {x}
  let y : Tuple n := fun _ => x
  have ht : SineBetaDLR.Configuration.ofTuple y = θ.restrict {x} (measurableSet_singleton x) := by
    apply SineBetaDLR.Configuration.ext_measure
    change (∑ _i : Fin n, Measure.dirac x) = θ.measure.restrict {x}
    rw [Measure.restrict_singleton, θ.measure_eq_count (measurableSet_singleton x)
      Bornology.isBounded_singleton]
    simp [n, Nat.cast_smul_eq_nsmul]
  have hpair : univ.pi (fun _ : Fin 2 => ({x} : Set ℝ)) = {pairTuple x x} := by
    ext z
    simp only [mem_univ_pi, mem_singleton_iff]
    exact ⟨fun hz => funext fun i => by fin_cases i <;> exact hz _,
      fun hz i => by subst z; fin_cases i <;> rfl⟩
  have hm := factorialMeasure_restrict θ (measurableSet_singleton x) 2
  rw [hpair, ← ht, factorialMeasure_ofTuple] at hm
  have he : (fun i : Fin 2 ↪ Fin n => Measure.dirac (y ∘ i)) =
      fun _ => Measure.dirac (pairTuple x x) := by
    funext i
    congr 1
    funext j
    fin_cases j <;> rfl
  rw [he] at hm
  have happ := congrArg (fun ν : Measure (Tuple 2) => ν {pairTuple x x}) hm
  change ((factorialMeasure θ 2).restrict {pairTuple x x}) {pairTuple x x} =
    (Measure.sum (fun _ : Fin 2 ↪ Fin n => Measure.dirac (pairTuple x x))) {pairTuple x x} at happ
  rw [Measure.restrict_apply_self, Measure.sum_apply _ (measurableSet_singleton _)] at happ
  simp only [Measure.dirac_apply_of_mem (mem_singleton _), tsum_fintype, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_embedding_eq, Fintype.card_fin,
    Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.cast_mul, Nat.sub_zero] at happ
  simpa only [mul_comm] using happ

def pairWeight (spatialCut h : ℝ → ℝ) (z : Tuple 2) : ℝ≥0∞ :=
  ENNReal.ofReal (spatialCut (z 0) * spatialCut (z 1) * h (z 0 - z 1))

def pairStatistic (spatialCut h : ℝ → ℝ) (θ : Configuration) : ℝ≥0∞ :=
  ∫⁻ z, pairWeight spatialCut h z ∂(factorialMeasure θ 2)

def pairCutoff (spatialCut h Φ : ℝ → ℝ) (θ : Configuration) : ℝ :=
  Φ ((pairStatistic spatialCut h θ).toReal)

theorem measurable_pairWeight {spatialCut h : ℝ → ℝ} (hSpatial : Measurable spatialCut) (hh : Measurable h) :
    Measurable (pairWeight spatialCut h) :=
  (((hSpatial.comp (measurable_pi_apply 0)).mul (hSpatial.comp (measurable_pi_apply 1))).mul
    (hh.comp ((measurable_pi_apply 0).sub (measurable_pi_apply 1)))).ennreal_ofReal

theorem measurable_pairStatistic {spatialCut h : ℝ → ℝ} (hSpatial : Measurable spatialCut) (hh : Measurable h) :
    Measurable (pairStatistic spatialCut h) :=
  measurable_lintegral_factorialMeasure 2 (measurable_pairWeight hSpatial hh)

theorem pairStatistic_eq_interior {spatialCut h : ℝ → ℝ} {r : ℝ}
    (hs : ∀ x ∉ window r, spatialCut x = 0) (θ : Configuration) :
    pairStatistic spatialCut h θ = pairStatistic spatialCut h (interior r θ) := by
  have he : (windowTuples r 2).indicator (pairWeight spatialCut h) = pairWeight spatialCut h := by
    funext z
    by_cases hz : z ∈ windowTuples r 2
    · exact indicator_of_mem hz _
    · rw [indicator_of_notMem hz]
      have hn : z 0 ∉ window r ∨ z 1 ∉ window r := by
        by_contra! hnot
        apply hz
        intro i _
        fin_cases i
        · exact hnot.1
        · exact hnot.2
      rcases hn with hn | hn <;> simp [pairWeight, hs _ hn]
  unfold pairStatistic
  have hm : MeasurableSet (windowTuples r 2) :=
    MeasurableSet.univ_pi fun _ => measurableSet_window r
  calc
    _ = ∫⁻ z in windowTuples r 2, pairWeight spatialCut h z ∂(factorialMeasure θ 2) := by
      rw [← lintegral_indicator hm, he]
    _ = _ := by
      rw [windowTuples, factorialMeasure_restrict θ (measurableSet_window r)]
      rfl

theorem pairStatistic_lt_top {spatialCut h : ℝ → ℝ} {r : ℝ}
    (hs : ∀ x ∉ window r, spatialCut x = 0) (θ : Configuration) : pairStatistic spatialCut h θ < ⊤ := by
  rw [pairStatistic_eq_interior hs]
  have hθ := θ.restrict_fibre (measurableSet_window r) (Metric.isBounded_Ioo (-r) r)
  obtain ⟨x, hx⟩ := SineBetaDLR.Configuration.exists_tuple_of_mem_fibre
    (measurableSet_window r) hθ
  have hrepr : SineBetaDLR.Configuration.ofTuple (fun i => (x i : ℝ)) = interior r θ := hx
  rw [← hrepr, pairStatistic, factorialMeasure_ofTuple, lintegral_sum_measure]
  simp only [lintegral_dirac, tsum_fintype]
  exact ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top

theorem isLocal_pairCutoff {spatialCut h Φ : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hs : ∀ x ∉ window r, spatialCut x = 0) (hSpatial : Measurable spatialCut) (hh : Measurable h)
    (hΦ : Measurable Φ) : IsLocal (pairCutoff spatialCut h Φ) := by
  refine ⟨r, hr, ?_⟩
  have hm : Measurable (pairCutoff spatialCut h Φ) :=
    hΦ.comp ((measurable_pairStatistic hSpatial hh).ennreal_toReal)
  have he : pairCutoff spatialCut h Φ = pairCutoff spatialCut h Φ ∘ interior r := by
    funext θ
    simp only [pairCutoff, Function.comp_apply, pairStatistic_eq_interior hs θ]
  rw [he]
  exact hm.comp (comap_measurable (interior r))

/-- The source's test equals one at every actual collision in the spatial plateau. -/
theorem pairCutoff_eq_one_at_collision {spatialCut h Φ : ℝ → ℝ} {r x : ℝ} {θ : Configuration}
    (hs : ∀ y ∉ window r, spatialCut y = 0) (hSpatial : spatialCut x = 1) (hh : h 0 = 1)
    (hΦ : ∀ t, 1 ≤ t → Φ t = 1) (hx : 2 ≤ θ.measure {x}) :
    pairCutoff spatialCut h Φ θ = 1 := by
  have hn : 2 ≤ θ.count {x} := by
    rw [θ.measure_eq_count (measurableSet_singleton x) Bornology.isBounded_singleton] at hx
    exact_mod_cast hx
  have hmass : 2 ≤ factorialMeasure θ 2 {pairTuple x x} := by
    rw [factorialMeasure_repeatedPair]
    have hcast : (2 : ℝ≥0∞) ≤ (θ.count {x} : ℝ≥0∞) := by exact_mod_cast hn
    have hsub : (1 : ℝ≥0∞) ≤ ((θ.count {x} - 1 : ℕ) : ℝ≥0∞) := by
      exact_mod_cast (show 1 ≤ θ.count {x} - 1 by omega)
    simpa using mul_le_mul' hcast hsub
  have hw : pairWeight spatialCut h (pairTuple x x) = 1 := by simp [pairWeight, pairTuple, hSpatial, hh]
  have hle : 2 ≤ pairStatistic spatialCut h θ := by
    calc
      2 ≤ factorialMeasure θ 2 {pairTuple x x} := hmass
      _ = ∫⁻ z, pairWeight spatialCut h z ∂((factorialMeasure θ 2).restrict {pairTuple x x}) := by
        rw [Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac, hw, smul_eq_mul, mul_one]
      _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl
  apply hΦ
  have hreal := ENNReal.toReal_mono (pairStatistic_lt_top hs θ).ne hle
  exact one_le_two.trans (by simpa using hreal)

end

end CollisionNoncollision

end
