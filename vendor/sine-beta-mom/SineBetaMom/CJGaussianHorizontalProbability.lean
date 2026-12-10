module

public import SineBetaMom.CJGaussianHorizontalLocal

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace SineBetaMom

/-- Good vertical environments needed by the horizontal local estimate. -/
def cjGaussianHorizontalGoodSet {YEnv : Type*} {m : ℕ}
    (Y Z step : YEnv → Fin m → ℝ) (B q a : ℝ) : Set YEnv :=
  {y | ∀ j, |Y y j| ≤ B ∧ |Y y j - Z y j| ≤ q ∧ |step y j - 1| ≤ a}

theorem measurableSet_cjGaussianHorizontalGoodSet {YEnv : Type*} [MeasurableSpace YEnv] {m : ℕ}
    (Y Z step : YEnv → Fin m → ℝ) (B q a : ℝ)
    (hY : ∀ j, Measurable (fun y => Y y j)) (hZ : ∀ j, Measurable (fun y => Z y j))
    (hStep : ∀ j, Measurable (fun y => step y j)) :
    MeasurableSet (cjGaussianHorizontalGoodSet Y Z step B q a) := by
  have hSet : cjGaussianHorizontalGoodSet Y Z step B q a =
      ⋂ j : Fin m, {y | |Y y j| ≤ B ∧ |Y y j - Z y j| ≤ q ∧ |step y j - 1| ≤ a} := by
    ext y
    simp [cjGaussianHorizontalGoodSet]
  rw [hSet]
  apply MeasurableSet.iInter
  intro j
  have hAbsY : Measurable (fun y => |Y y j|) := by
    simpa only [Real.norm_eq_abs] using (hY j).norm
  have hAbsD : Measurable (fun y => |Y y j - Z y j|) := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using ((hY j).sub (hZ j)).norm
  have hAbsS : Measurable (fun y => |step y j - 1|) := by
    simpa only [Real.norm_eq_abs] using ((hStep j).sub_const 1).norm
  exact (measurableSet_le hAbsY measurable_const).inter
    ((measurableSet_le hAbsD measurable_const).inter (measurableSet_le hAbsS measurable_const))

theorem measure_cjGaussianHorizontalGoodSet_compl_le {YEnv : Type*} [MeasurableSpace YEnv]
    (η : Measure YEnv) {m : ℕ} (Y Z step : YEnv → Fin m → ℝ) (B q a : ℝ) :
    η (cjGaussianHorizontalGoodSet Y Z step B q a)ᶜ ≤
      η {y | ∃ j, B < |Y y j|} + η {y | ∃ j, q < |Y y j - Z y j|} +
        η {y | ∃ j, a < |step y j - 1|} := by
  have hSub : (cjGaussianHorizontalGoodSet Y Z step B q a)ᶜ ⊆
      ({y | ∃ j, B < |Y y j|} ∪ {y | ∃ j, q < |Y y j - Z y j|}) ∪
        {y | ∃ j, a < |step y j - 1|} := by
    intro y hy
    change ¬ (∀ j, |Y y j| ≤ B ∧ |Y y j - Z y j| ≤ q ∧ |step y j - 1| ≤ a) at hy
    obtain ⟨j,hj⟩ := not_forall.mp hy
    by_cases h₁ : |Y y j| ≤ B
    · by_cases h₂ : |Y y j - Z y j| ≤ q
      · exact Or.inr ⟨j, lt_of_not_ge (fun h₃ => hj ⟨h₁,h₂,h₃⟩)⟩
      · exact Or.inl (Or.inr ⟨j, lt_of_not_ge h₂⟩)
    · exact Or.inl (Or.inl ⟨j, lt_of_not_ge h₁⟩)
  exact (measure_mono hSub).trans ((measure_union_le _ _).trans
    (add_le_add (measure_union_le _ _) le_rfl))

/-- Fully concrete compact-prefix horizontal error bound. Its probability
inputs are exactly vertical tightness, vertical prefix approximation, and
small maximum vertical step error. -/
theorem cjGaussianHorizontal_local_probability_bound {YEnv : Type*} [MeasurableSpace YEnv]
    {η : Measure YEnv} [IsProbabilityMeasure η] {m n : ℕ} {β δ : ℝ}
    (hβ : 0 < β) (hδ : 0 ≤ δ) (hmn : m ≤ n)
    (dclock : Fin m → ℝ) (hClock : ∀ j, 0 ≤ dclock j)
    (hSafe : ∀ j : Fin m,
      1 / 2 < finiteVerblunskyShape β (cjGaussianHorizontalPrefixEmbedding hmn j).castSucc + δ)
    {B q a e R : ℝ} (hB : 0 ≤ B) (hq : 0 ≤ q) (ha : 0 ≤ a) (hR : 0 < R)
    (Y Z step : YEnv → Fin m → ℝ)
    (hY : ∀ j, Measurable (fun y => Y y j)) (hZ : ∀ j, Measurable (fun y => Z y j))
    (hStep : ∀ j, Measurable (fun y => step y j))
    (hError : ∀ j : Fin m, cjGaussianHorizontalCouplingError δ
      (finiteVerblunskyShape β (cjGaussianHorizontalPrefixEmbedding hmn j).castSucc) ≤ e) :
    η.prod (Measure.pi fun j : Fin n =>
      cjGaussianPearsonCoupling δ (finiteVerblunskyShape β j.castSucc))
      {v | ∃ k ≤ m, R ≤ |cjGaussianHorizontalDifference dclock
        (fun j => cjGaussianHorizontalTrueWeight (Y v.1 j) (step v.1 j)) (Z v.1) k
          (fun j => v.2 (cjGaussianHorizontalPrefixEmbedding hmn j))|} ≤
      η {y | ∃ j, B < |Y y j|} + η {y | ∃ j, q < |Y y j - Z y j|} +
        η {y | ∃ j, a < |step y j - 1|} + ENNReal.ofReal
          (2 * ((B * (1 + a / 2)) ^ (2 : ℕ) * e + (q + B * a / 2) ^ (2 : ℕ)) *
            (∑ j, dclock j) / R ^ (2 : ℕ)) := by
  have h := cjGaussianHorizontal_trimmed_weight_maximal (η := η) hβ hδ hmn dclock hClock hSafe
    hB hq ha hR Y Z step hY hZ hStep
    (measurableSet_cjGaussianHorizontalGoodSet Y Z step B q a hY hZ hStep)
    (fun y hy j => (hy j).1) (fun y hy j => (hy j).2.1) (fun y hy j => (hy j).2.2) hError
  exact h.trans (add_le_add (measure_cjGaussianHorizontalGoodSet_compl_le η Y Z step B q a) le_rfl)

/-- Uniform safe-shape and coupling-error inputs for every compact physical
prefix. No L² claim is imposed on the unused low-rank end of the full row. -/
theorem eventually_cjGaussianHorizontal_compact_prefix_inputs {β δ T e : ℝ}
    (hβ : 0 < β) (hδ : 0 ≤ δ) (hT : T < 1) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ∀ m (hmn : m ≤ n), (m : ℝ) / ((n : ℝ) + 1) ≤ T →
      ∀ j : Fin m,
        (1 ≤ finiteVerblunskyShape β (cjGaussianHorizontalPrefixEmbedding hmn j).castSucc) ∧
        (cjGaussianHorizontalCouplingError δ
          (finiteVerblunskyShape β (cjGaussianHorizontalPrefixEmbedding hmn j).castSucc) ≤ e) := by
  obtain ⟨S, hS, hErr⟩ := exists_cjGaussianHorizontalCouplingError_cutoff hδ he
  obtain ⟨L, hL⟩ := exists_nat_gt (2 * S / β)
  have hLS : S ≤ β * (L : ℝ) / 2 := by
    have h := (div_lt_iff₀ hβ).mp hL
    nlinarith
  filter_upwards [eventually_cjGaussianClock_remaining hT L] with n hn
  intro m hmn hmT j
  have hShape := cjGaussianHorizontalPrefixEmbedding_shape_ge hβ hmn (hn m hmn hmT) j
  have hMin := hLS.trans hShape
  exact ⟨hS.trans hMin, hErr _ hMin⟩

end SineBetaMom

end
