module

public import SineBetaMom.CJGaussianCoupling
public import SineBetaMom.CJGaussianClock
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace SineBetaMom

/-- A uniform fourth-moment guard for all sufficiently large disk shapes. -/
theorem exists_cjGaussianBetaPrime_four_le_four_threshold {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ S : ℝ, 4 < S ∧ ∀ s : ℝ, S ≤ s →
      Integrable (fun z : ℝ => z^4) (cjGaussianBetaPrimeLaw s δ) ∧
        (∫ z, z^4 ∂cjGaussianBetaPrimeLaw s δ) ≤ 4 := by
  have hEvt := (tendsto_integral_cjGaussianBetaPrime_four hδ).eventually_lt_const (by norm_num : (3 : ℝ) < 4)
  obtain ⟨M,hM⟩ := eventually_atTop.1 hEvt
  refine ⟨max 5 M, (by linarith [le_max_left (5 : ℝ) M]), ?_⟩
  intro s hs
  have hs₄ : 4 < s := by linarith [le_max_left (5 : ℝ) M]
  exact ⟨integrable_cjGaussianBetaPrime_pow hs₄ hδ (by decide),
    (hM s ((le_max_right _ _).trans hs)).le⟩

private theorem cjGaussian_fourth_markov {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} (hX : Measurable X) (hI : Integrable (fun p => X p^4) μ)
    {a : ℝ} (ha : 0 < a) :
    μ {p | a ≤ |X p|} ≤ ENNReal.ofReal ((∫ p, X p^4 ∂μ) / a^4) := by
  have hA : 0 < a^4 := pow_pos ha _
  have hMeas : Measurable (fun p => ENNReal.ofReal (X p^4)) := hX.pow_const 4 |>.ennreal_ofReal
  have hMarkov := meas_ge_le_lintegral_div (μ := μ) hMeas.aemeasurable
    (ENNReal.ofReal_pos.mpr hA).ne' ENNReal.ofReal_ne_top
  have hIncl : {p | a ≤ |X p|} ⊆ {p | ENNReal.ofReal (a^4) ≤ ENNReal.ofReal (X p^4)} := by
    intro p hp
    apply ENNReal.ofReal_le_ofReal
    calc
      a^4 ≤ |X p|^4 := pow_le_pow_left₀ ha.le hp _
      _ = X p^4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
  apply (measure_mono hIncl).trans
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun p => by positivity),
    ← ENNReal.ofReal_div_of_pos hA] at hMarkov
  exact hMarkov

/-- Finite fourth-moment union bound, with the mesh-square sum controlled
by the maximal mesh width times its total elapsed time. -/
theorem cjGaussian_finite_fourth_jump_bound {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    {μ : Measure Ω} (I : Finset ι) (X : ι → Ω → ℝ) (d : ι → ℝ)
    (hX : ∀ j ∈ I, Measurable (X j))
    (hI : ∀ j ∈ I, Integrable (fun p => X j p^4) μ)
    (hFour : ∀ j ∈ I, (∫ p, X j p^4 ∂μ) ≤ 4 * d j^2)
    {a dmax T : ℝ} (ha : 0 < a) (hdmax : 0 ≤ dmax)
    (hd : ∀ j ∈ I, 0 ≤ d j) (hCap : ∀ j ∈ I, d j ≤ dmax)
    (hSum : (∑ j ∈ I, d j) ≤ T) :
    μ {p | ∃ j ∈ I, a ≤ |X j p|} ≤ ENNReal.ofReal (4*dmax*T/a^4) := by
  have hA : 0 < a^4 := pow_pos ha _
  have hUnion : {p | ∃ j ∈ I, a ≤ |X j p|} = ⋃ j ∈ I, {p | a ≤ |X j p|} := by ext p; simp
  rw [hUnion]
  apply (measure_biUnion_finset_le I _).trans
  have hOne (j : ι) (hj : j ∈ I) : μ {p | a ≤ |X j p|} ≤ ENNReal.ofReal (4*d j^2/a^4) :=
    (cjGaussian_fourth_markov (hX j hj) (hI j hj) ha).trans
      (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hFour j hj) hA.le))
  apply (Finset.sum_le_sum fun j hj => hOne j hj).trans
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hSquare : (∑ j ∈ I, d j^2) ≤ dmax * ∑ j ∈ I, d j := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    simpa only [pow_two] using mul_le_mul_of_nonneg_right (hCap j hj) (hd j hj)
  have hTotal := hSquare.trans (mul_le_mul_of_nonneg_left hSum hdmax)
  calc
    (∑ j ∈ I, 4*d j^2/a^4) = (4/a^4) * ∑ j ∈ I, d j^2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ ≤ (4/a^4) * (dmax*T) := mul_le_mul_of_nonneg_left hTotal (by positivity)
    _ = _ := by ring


/-- The actual finite vertical increment, read from the first marginal of
its exact beta-prime/Gaussian coupling. -/
noncomputable def cjGaussianVerticalJump {n : ℕ} (s : Fin n → ℝ)
    (j : Fin n) (p : Fin n → ℝ × ℝ) : ℝ :=
  Real.sqrt (2 / s j) * (p j).1

private theorem cjGaussianBetaPrimeCoupling_four {δ s : ℝ}
    (hδ : 0 ≤ δ) (hs : 4 < s) :
    Integrable (fun z : ℝ × ℝ => z.1^4) (cjGaussianBetaPrimeCoupling δ s) ∧
      (∫ z : ℝ × ℝ, z.1^4 ∂cjGaussianBetaPrimeCoupling δ s) =
        ∫ z : ℝ, z^4 ∂cjGaussianBetaPrimeLaw s δ := by
  have hs₀ : 0 < s := by linarith
  have hp : MeasurePreserving (Prod.fst : ℝ × ℝ → ℝ)
      (cjGaussianBetaPrimeCoupling δ s) (cjGaussianBetaPrimeLaw s δ) :=
    ⟨measurable_fst, (cjGaussianBetaPrimeCoupling_marginals hδ hs₀).1⟩
  constructor
  · exact (hp.integrable_comp (by fun_prop)).mpr
      (integrable_cjGaussianBetaPrime_pow hs hδ (by norm_num))
  · rw [← (cjGaussianBetaPrimeCoupling_marginals hδ hs₀).1,
      integral_map measurable_fst.aemeasurable (by fun_prop)]

theorem integrable_cjGaussianVerticalJump_four {δ : ℝ} (hδ : 0 ≤ δ)
    {n : ℕ} (s : Fin n → ℝ) (hs : ∀ j, 0 < s j) (j : Fin n) (hj : 4 < s j) :
    Integrable (fun p => cjGaussianVerticalJump s j p ^ 4)
      (Measure.pi fun j => cjGaussianBetaPrimeCoupling δ (s j)) := by
  let (j : Fin n) : IsProbabilityMeasure (cjGaussianBetaPrimeCoupling δ (s j)) :=
    cjGaussianBetaPrimeCoupling_isProbabilityMeasure hδ (hs j)
  have hI := integrable_comp_eval (μ := fun j : Fin n => cjGaussianBetaPrimeCoupling δ (s j))
    (cjGaussianBetaPrimeCoupling_four hδ hj).1
  simpa only [cjGaussianVerticalJump, mul_pow] using hI.const_mul (Real.sqrt (2 / s j) ^ 4)

theorem integral_cjGaussianVerticalJump_four {δ : ℝ} (hδ : 0 ≤ δ)
    {n : ℕ} (s : Fin n → ℝ) (hs : ∀ j, 0 < s j) (j : Fin n) :
    (∫ p, cjGaussianVerticalJump s j p ^ 4
      ∂Measure.pi fun j => cjGaussianBetaPrimeCoupling δ (s j)) =
      (2 / s j)^2 * ∫ z, z^4 ∂cjGaussianBetaPrimeLaw (s j) δ := by
  let (j : Fin n) : IsProbabilityMeasure (cjGaussianBetaPrimeCoupling δ (s j)) :=
    cjGaussianBetaPrimeCoupling_isProbabilityMeasure hδ (hs j)
  simp only [cjGaussianVerticalJump, mul_pow, integral_const_mul]
  rw [integral_comp_eval (μ := fun j : Fin n => cjGaussianBetaPrimeCoupling δ (s j))
      (i := j) (f := fun z : ℝ × ℝ => z.1^4) (by fun_prop),
    ← (cjGaussianBetaPrimeCoupling_marginals hδ (hs j)).1,
    integral_map measurable_fst.aemeasurable (by fun_prop)]
  have hSq : Real.sqrt (2 / s j)^4 = (2 / s j)^2 := by
    rw [show (4 : ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt (div_nonneg (by norm_num) (hs j).le)]
  rw [hSq]

/-- The bulk union bound for the original vertical increments on an exact
finite product coupling. The threshold is uniform over every array and prefix. -/
theorem exists_cjGaussianVertical_bulk_jump_bound {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ S : ℝ, 4 < S ∧ ∀ {n m : ℕ}, m ≤ n →
      ∀ (s : Fin n → ℝ), (∀ j, 0 < s j) →
      (∀ j : Fin n, j.val < m → S ≤ s j) →
      ∀ {a dmax T : ℝ}, 0 < a → 0 ≤ dmax →
      (∀ j : Fin n, j.val < m → 2 / s j ≤ dmax) →
      (∑ j ∈ cjVerticalPrefixIndices n m, 2 / s j) ≤ T →
      (Measure.pi fun j => cjGaussianBetaPrimeCoupling δ (s j))
        {p | ∃ j : Fin n, j.val < m ∧ a ≤ |cjGaussianVerticalJump s j p|} ≤
        ENNReal.ofReal (4*dmax*T/a^4) := by
  obtain ⟨S, hS, hFour⟩ := exists_cjGaussianBetaPrime_four_le_four_threshold hδ
  refine ⟨S, hS, ?_⟩
  intro n m hm s hs hHigh a dmax T ha hdmax hCap hSum
  have hMem (j : Fin n) : j ∈ cjVerticalPrefixIndices n m ↔ j.val < m := by
    simp [cjVerticalPrefixIndices]
  have hInt (j : Fin n) (hj : j ∈ cjVerticalPrefixIndices n m) :=
    integrable_cjGaussianVerticalJump_four hδ s hs j (hS.trans_le (hHigh j ((hMem j).mp hj)))
  have hMoment (j : Fin n) (hj : j ∈ cjVerticalPrefixIndices n m) :
      (∫ p, cjGaussianVerticalJump s j p^4
        ∂Measure.pi fun j => cjGaussianBetaPrimeCoupling δ (s j)) ≤ 4*(2/s j)^2 := by
    rw [integral_cjGaussianVerticalJump_four hδ s hs j]
    nlinarith [mul_le_mul_of_nonneg_left (hFour (s j) (hHigh j ((hMem j).mp hj))).2
      (sq_nonneg (2/s j))]
  have hBound := cjGaussian_finite_fourth_jump_bound (cjVerticalPrefixIndices n m)
    (cjGaussianVerticalJump s) (fun j => 2/s j)
    (fun j _ => by unfold cjGaussianVerticalJump; fun_prop) hInt hMoment ha hdmax
    (fun j _ => div_nonneg (by norm_num) (hs j).le) (fun j hj => hCap j ((hMem j).mp hj)) hSum
  simpa only [hMem] using hBound


/-- Uniform bounds for the exact disk mesh on a compact physical interval.
The row has `n` disks and its separate terminal coefficient at physical time one. -/
theorem cjGaussianVertical_physical_bulk_mesh_bound {β T : ℝ}
    (hβ : 0 < β) (hT : T < 1) {n m : ℕ} (hm : m ≤ n)
    (hmT : (m : ℝ) / ((n : ℝ)+1) ≤ T) :
    (∀ j : Fin n, j.val < m →
      2 / finiteVerblunskyShape β j.castSucc ≤ (4 / (β*(1-T))) / ((n : ℝ)+1)) ∧
    (∑ j ∈ cjVerticalPrefixIndices n m, 2 / finiteVerblunskyShape β j.castSucc) ≤
      4 / (β*(1-T)) := by
  let C := 4 / (β*(1-T))
  have hC : 0 < C := by dsimp [C]; positivity
  have hn : 0 < (n : ℝ)+1 := by positivity
  have hCap (j : Fin n) (hj : j.val < m) :
      2 / finiteVerblunskyShape β j.castSucc ≤ C / ((n : ℝ)+1) := by
    have hM := (div_le_iff₀ hn).mp hmT
    have hJ : (j.val : ℝ)+1 ≤ (m : ℝ) := by exact_mod_cast hj
    have hD : ((n : ℝ)+1)*(1-T) ≤ ((n-j.val : ℕ) : ℝ) := by
      rw [Nat.cast_sub (Nat.le_of_lt j.isLt)]
      nlinarith
    have hDpos : 0 < ((n-j.val : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt j.isLt
    rw [finiteVerblunskyShape_castSucc]
    calc
      2 / (β * ((n-j.val : ℕ) : ℝ) / 2) = 4 / (β * ((n-j.val : ℕ) : ℝ)) := by ring
      _ ≤ 4 / (β * (((n : ℝ)+1)*(1-T))) := by
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul_of_nonneg_left hD hβ.le)
      _ = C / ((n : ℝ)+1) := by
        dsimp [C]
        field_simp
        <;> ring
  refine ⟨hCap, ?_⟩
  calc
    (∑ j ∈ cjVerticalPrefixIndices n m, 2 / finiteVerblunskyShape β j.castSucc) ≤
        ∑ j ∈ cjVerticalPrefixIndices n m, C / ((n : ℝ)+1) := by
      apply Finset.sum_le_sum
      intro j hj
      exact hCap j (by simpa [cjVerticalPrefixIndices] using hj)
    _ ≤ ∑ _j : Fin n, C / ((n : ℝ)+1) := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
    _ = (n : ℝ) * (C / ((n : ℝ)+1)) := by simp
    _ ≤ ((n : ℝ)+1) * (C / ((n : ℝ)+1)) := by
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = C := by field_simp

/-- A quantitative physical-bulk jump bound, uniform over all prefixes in a
fixed compact interval and with the exact source row size `n+1`. -/
theorem eventually_cjGaussianVertical_physical_bulk_jump_bound {β δ T : ℝ}
    (hβ : 0 < β) (hδ : 0 ≤ δ) (hT : T < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ m ≤ n, (m : ℝ) / ((n : ℝ)+1) ≤ T →
      ∀ a : ℝ, 0 < a →
      (Measure.pi fun j : Fin n => cjGaussianBetaPrimeCoupling δ
        (finiteVerblunskyShape β j.castSucc))
        {p | ∃ j : Fin n, j.val < m ∧ a ≤
          |cjGaussianVerticalJump (fun j => finiteVerblunskyShape β j.castSucc) j p|} ≤
        ENNReal.ofReal (4*(4/(β*(1-T)))^2 / (((n : ℝ)+1)*a^4)) := by
  obtain ⟨S, hS, hBound⟩ := exists_cjGaussianVertical_bulk_jump_bound hδ
  obtain ⟨M : ℕ, hM⟩ := exists_nat_gt (2*S/β)
  filter_upwards [eventually_cjGaussianClock_remaining hT M] with n hn m hm hmT a ha
  have hHigh (j : Fin n) (hj : j.val < m) :
      S ≤ finiteVerblunskyShape β j.castSucc := by
    have hRem : M ≤ n-j.val := (hn m hm hmT).trans (Nat.sub_le_sub_left (Nat.le_of_lt hj) n)
    have hMR : (M : ℝ) ≤ ((n-j.val : ℕ) : ℝ) := by exact_mod_cast hRem
    have hMS : 2*S < (M : ℝ)*β := (div_lt_iff₀ hβ).mp hM
    rw [finiteVerblunskyShape_castSucc]
    nlinarith
  obtain ⟨hCap,hSum⟩ := cjGaussianVertical_physical_bulk_mesh_bound hβ hT hm hmT
  have h := hBound hm (fun j => finiteVerblunskyShape β j.castSucc)
    (fun j => by
      rw [finiteVerblunskyShape_castSucc]
      exact div_pos (mul_pos hβ (by exact_mod_cast Nat.sub_pos_of_lt j.isLt)) (by norm_num)) hHigh ha
    (show 0 ≤ (4/(β*(1-T)))/((n : ℝ)+1) by positivity) hCap hSum
  convert h using 2 <;> field_simp <;> ring


/-- The maximal exact finite vertical jump tends to zero in probability,
uniformly over every prefix in a fixed compact physical interval. -/
theorem eventually_cjGaussianVertical_physical_bulk_jump_probability_lt {β δ T a ε : ℝ}
    (hβ : 0 < β) (hδ : 0 ≤ δ) (hT : T < 1) (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ m ≤ n, (m : ℝ) / ((n : ℝ)+1) ≤ T →
      (Measure.pi fun j : Fin n => cjGaussianBetaPrimeCoupling δ
        (finiteVerblunskyShape β j.castSucc))
        {p | ∃ j : Fin n, j.val < m ∧ a ≤
          |cjGaussianVerticalJump (fun j => finiteVerblunskyShape β j.castSucc) j p|} <
        ENNReal.ofReal ε := by
  have hDen : Tendsto (fun n : ℕ => ((n : ℝ)+1)*a^4) atTop atTop :=
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).atTop_mul_const (pow_pos ha _)
  have hRate : Tendsto (fun n : ℕ =>
      4*(4/(β*(1-T)))^2 / (((n : ℝ)+1)*a^4)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hDen
  filter_upwards [eventually_cjGaussianVertical_physical_bulk_jump_bound hβ hδ hT,
    hRate.eventually_lt_const hε] with n hn hRateN m hm hmT
  exact (hn m hm hmT a ha).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr hRateN)

end SineBetaMom

end
