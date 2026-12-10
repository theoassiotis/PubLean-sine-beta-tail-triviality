module

public import SineBetaMom.BrownianWeightedIntegralPathLaw
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Instances.Rat
import Mathlib.Probability.Moments.Covariance
import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

open Filter MeasureTheory MeasurableSpace ProbabilityTheory Set
open scoped BigOperators NNReal ProbabilityTheory Topology

namespace SineBetaMom

/-- Unit indicator of a half-open interval used in Brownian step weights. -/
noncomputable def brownianIntervalIndicator (a b : ℝ) (x : ℝ) : ℝ :=
  (Ioc a b).indicator (fun _ : ℝ => 1) x

private theorem brownianIntervalIndicator_mul (a b c d x : ℝ) :
    brownianIntervalIndicator a b x * brownianIntervalIndicator c d x = brownianIntervalIndicator (max a c) (min b d) x := by
  have h : x ∈ Ioc (max a c) (min b d) ↔ x ∈ Ioc a b ∧ x ∈ Ioc c d := by
    simp only [mem_Ioc, max_lt_iff, le_min_iff]
    tauto
  by_cases h₁ : x ∈ Ioc a b <;> by_cases h₂ : x ∈ Ioc c d <;>
    simp [brownianIntervalIndicator, indicator, h, h₁, h₂]

private theorem integrable_brownianIntervalIndicator (a b : ℝ) : Integrable (brownianIntervalIndicator a b) volume := by
  change Integrable ((Ioc a b).indicator (fun _ : ℝ => (1 : ℝ))) volume
  rw [integrable_indicator_iff measurableSet_Ioc]
  exact integrableOn_const (by simp)

private theorem brownianIntervalIndicator_sub {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (x : ℝ) :
    brownianIntervalIndicator a c x - brownianIntervalIndicator a b x = brownianIntervalIndicator b c x := by
  by_cases h₁ : x ≤ b
  · have h₃ := h₁.trans hbc
    simp [brownianIntervalIndicator, indicator, mem_Ioc, h₁, h₃, not_lt_of_ge h₁]
  · have h₄ := lt_of_not_ge h₁
    have h₂ := hab.trans_lt h₄
    simp [brownianIntervalIndicator, indicator, mem_Ioc, h₁, h₂, h₄]

private theorem covariance_brownianIncrements_eq_brownianIntervalIndicator {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ)
    {a b c d : ℝ≥0} (hab : a ≤ b) (hcd : c ≤ d) :
    covariance (fun ω => B b ω - B a ω) (fun ω => B d ω - B c ω) μ =
      ∫ x, brownianIntervalIndicator a b x * brownianIntervalIndicator c d x := by
  let : IsProbabilityMeasure μ := hB.isGaussianProcess.isProbabilityMeasure
  have hL (t : ℝ≥0) := (hB.hasLaw_eval t).memLp (memLp_id_gaussianReal 2)
  have hCov (s t : ℝ≥0) : covariance (B s) (B t) μ =
      ∫ x, brownianIntervalIndicator 0 s x * brownianIntervalIndicator 0 t x := by
    simp_rw [brownianIntervalIndicator_mul]
    rw [hB.covariance_fun_eval, max_self]
    change _ = ∫ x, (Ioc (0 : ℝ) (min (s : ℝ) (t : ℝ))).indicator (1 : ℝ → ℝ) x
    rw [integral_indicator_one measurableSet_Ioc, Real.volume_real_Ioc_of_le (le_min s.coe_nonneg t.coe_nonneg), sub_zero]
    rfl
  rw [covariance_fun_sub_fun_sub (hL _) (hL _) (hL _) (hL _)]
  simp_rw [hCov]
  have hInt (s t : ℝ≥0) : Integrable (fun x => brownianIntervalIndicator 0 s x * brownianIntervalIndicator 0 t x) volume := by
    simp_rw [brownianIntervalIndicator_mul]
    exact integrable_brownianIntervalIndicator _ _
  let I (s t : ℝ≥0) := fun x => brownianIntervalIndicator 0 s x * brownianIntervalIndicator 0 t x
  change (∫ x, I b d x) - (∫ x, I b c x) - (∫ x, I a d x) + (∫ x, I a c x) = _
  have hMove (r s t u : ℝ) : r-s-t+u = (r-s)-(t-u) := by ring
  rw [hMove, ← integral_sub (hInt b d) (hInt b c), ← integral_sub (hInt a d) (hInt a c)]
  have hSub := integral_sub ((hInt b d).sub (hInt b c)) ((hInt a d).sub (hInt a c))
  simp only [Pi.sub_apply] at hSub
  rw [← hSub]
  congr 1
  funext x
  simp only [← sub_mul, ← mul_sub,
    brownianIntervalIndicator_sub a.coe_nonneg (NNReal.coe_le_coe.mpr hab),
    brownianIntervalIndicator_sub c.coe_nonneg (NNReal.coe_le_coe.mpr hcd)]

/-- The deterministic step function corresponding to a weighted row of Brownian increments. -/
noncomputable def brownianStepWeight {ι : Type*} [Fintype ι]
    (a b : ι → ℝ≥0) (w : ι → ℝ) (x : ℝ) : ℝ :=
  ∑ i, w i * brownianIntervalIndicator (a i) (b i) x

/-- The real Brownian isometry for any finite collection of weighted increments.
The intervals may overlap. -/
theorem integral_sq_brownianWeightedIncrements {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {μ : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B μ)
    {a b : ι → ℝ≥0} (hab : ∀ i, a i ≤ b i) (w : ι → ℝ) :
    (∫ ω, (∑ i, w i * (B (b i) ω - B (a i) ω))^2 ∂μ) =
      ∫ x, (brownianStepWeight a b w x)^2 := by
  let : IsProbabilityMeasure μ := hB.isGaussianProcess.isProbabilityMeasure
  let X (i : ι) (ω : Ω) := w i * (B (b i) ω - B (a i) ω)
  have hX (i : ι) : MemLp (X i) 2 μ :=
    ((hB.hasLaw_sub (b i) (a i)).memLp (memLp_id_gaussianReal 2)).const_mul (w i)
  have hM (i : ι) : ∫ ω, X i ω ∂μ = 0 := by
    unfold X
    rw [integral_const_mul]
    change w i * (∫ ω, (B (b i) - B (a i)) ω ∂μ) = 0
    rw [(hB.hasLaw_sub (b i) (a i)).integral_eq, integral_id_gaussianReal, mul_zero]
  have hS : MemLp (fun ω => ∑ i, X i ω) 2 μ := memLp_finsetSum _ (fun i _ => hX i)
  have hMean : ∫ ω, (∑ i, X i ω) ∂μ = 0 := by
    rw [integral_finsetSum _ (fun i _ => (hX i).integrable (by norm_num))]
    simp only [hM, Finset.sum_const_zero]
  change (∫ ω, (∑ i, X i ω)^2 ∂μ) = _
  rw [← variance_of_integral_eq_zero hS.aemeasurable hMean, ← covariance_self hS.aemeasurable,
    covariance_fun_sum_fun_sum hX hX]
  let f (i j : ι) (x : ℝ) := (w i * w j) * brownianIntervalIndicator (max (a i : ℝ) (a j : ℝ))
    (min (b i : ℝ) (b j : ℝ)) x
  have hf (i j : ι) : Integrable (f i j) volume := (integrable_brownianIntervalIndicator _ _).const_mul _
  have hCov (i j : ι) : covariance (X i) (X j) μ = ∫ x, f i j x := by
    unfold X
    rw [covariance_const_mul_left, covariance_const_mul_right,
      covariance_brownianIncrements_eq_brownianIntervalIndicator hB (hab i) (hab j), ← mul_assoc]
    simp_rw [brownianIntervalIndicator_mul, f, integral_const_mul]
  simp_rw [hCov, ← integral_finsetSum _ (fun j _ => hf _ j)]
  rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hf i j))]
  congr 1
  funext x
  simp only [brownianStepWeight, pow_two, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [show f i j x = (w i * w j) * (brownianIntervalIndicator (a i) (b i) x * brownianIntervalIndicator (a j) (b j) x) by
    rw [brownianIntervalIndicator_mul]]
  ring

private theorem sum_adjacent_brownianIntervalIndicator (t : ℕ → ℝ) (ht : Monotone t)
    (n : ℕ) (x : ℝ) :
    (∑ i ∈ Finset.range n, brownianIntervalIndicator (t i) (t (i+1)) x) =
      brownianIntervalIndicator (t 0) (t n) x := by
  induction n with
  | zero => simp [brownianIntervalIndicator]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, ← brownianIntervalIndicator_sub (ht (Nat.zero_le n))
      (ht (Nat.le_succ n))]
    ring

/-- The left-point step weight on the uniform grid of a real time interval. -/
noncomputable def brownianUniformStepWeight (g : ℝ → ℝ) (a b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, g (phaseEulerUniformGrid a b n i) * brownianIntervalIndicator
      (phaseEulerUniformGrid a b n i) (phaseEulerUniformGrid a b n (i+1)) x

/-- The uniform left-step weight approximates a continuous weight uniformly
on its interval, with error zero off that interval. -/
theorem eventually_brownianUniformStepWeight_abs_sub_le {g : ℝ → ℝ}
    (hg : Continuous g) {a b : ℝ} (hab : a ≤ b) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x, |brownianUniformStepWeight g a b n x -
      g x * brownianIntervalIndicator a b x| ≤ ε * brownianIntervalIndicator a b x := by
  obtain ⟨d, hd, hD⟩ := (Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg.continuousOn)) ε hε
  have hStep : Tendsto (fun n : ℕ => (b-a)/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [hStep.eventually_lt_const hd, eventually_gt_atTop 0] with n hnd hn
  intro x
  let t := phaseEulerUniformGrid a b n
  have hT : Monotone t := monotone_phaseEulerUniformGrid hab n
  have hInd : (∑ i ∈ Finset.range n, brownianIntervalIndicator (t i) (t (i+1)) x) =
      brownianIntervalIndicator a b x := by
    simpa only [t, phaseEulerUniformGrid_zero, phaseEulerUniformGrid_last a b hn] using
      sum_adjacent_brownianIntervalIndicator t hT n x
  have hEq : brownianUniformStepWeight g a b n x - g x * brownianIntervalIndicator a b x =
      ∑ i ∈ Finset.range n, (g (t i) - g x) * brownianIntervalIndicator (t i) (t (i+1)) x := by
    simp only [brownianUniformStepWeight, ← hInd, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← sub_mul, t]
  rw [hEq, ← hInd, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  by_cases hx : x ∈ Ioc (t i) (t (i+1))
  · have hti := phaseEulerUniformGrid_mem_Icc hab hn (Finset.mem_range.mp hi).le
    have htj := phaseEulerUniformGrid_mem_Icc hab hn (Finset.mem_range.mp hi)
    have hx' : x ∈ Icc a b := ⟨hti.1.trans hx.1.le, hx.2.trans htj.2⟩
    have hdist : dist (t i) x < d := (dist_phaseEulerUniformGrid_le_step ⟨hx.1.le,hx.2⟩).trans_lt hnd
    have h := (hD (t i) hti x hx' hdist).le
    simpa [brownianIntervalIndicator, hx, Real.dist_eq] using h
  · simp [brownianIntervalIndicator, hx]

private theorem eventually_brownianUniformStepWeight_append {g : ℝ → ℝ} (hg : Continuous g)
    {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x, |brownianUniformStepWeight g a c n x -
      brownianUniformStepWeight g a b n x - brownianUniformStepWeight g b c n x| ≤
      (2*ε) * brownianIntervalIndicator a c x := by
  filter_upwards [eventually_brownianUniformStepWeight_abs_sub_le hg (hab.trans hbc) hε,
    eventually_brownianUniformStepWeight_abs_sub_le hg hab hε,
    eventually_brownianUniformStepWeight_abs_sub_le hg hbc hε] with n hAC hAB hBC
  intro x
  let A := brownianUniformStepWeight g a c n x - g x * brownianIntervalIndicator a c x
  let B := brownianUniformStepWeight g a b n x - g x * brownianIntervalIndicator a b x
  let C := brownianUniformStepWeight g b c n x - g x * brownianIntervalIndicator b c x
  have hI := brownianIntervalIndicator_sub hab hbc x
  have hSplit : brownianUniformStepWeight g a c n x - brownianUniformStepWeight g a b n x -
      brownianUniformStepWeight g b c n x = A - (B+C) := by
    unfold A B C
    rw [← hI]
    ring
  rw [hSplit]
  have h : |A-(B+C)| ≤ |A| + (|B|+|C|) := by
    have ht : |A-(B+C)| ≤ |A|+|B+C| := by
      simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le A 0 (B+C)
    exact ht.trans (add_le_add_right (abs_add_le B C) |A|)
  have h₁ := hAC x
  have h₂ := hAB x
  have h₃ := hBC x
  change |A| ≤ _ at h₁
  change |B| ≤ _ at h₂
  change |C| ≤ _ at h₃
  refine h.trans ((add_le_add h₁ (add_le_add h₂ h₃)).trans_eq ?_)
  rw [← hI]
  ring

/-- Splitting an interval at any interior time produces an asymptotically
additive row of stochastic left sums in L², with arbitrary real endpoints. -/
theorem tendsto_eLpNorm_brownianUniformWeightedSum_append {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W μ)
    {g : ℝ → ℝ} (hg : Continuous g) {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    Tendsto (fun n => eLpNorm (fun ω => brownianUniformWeightedSum W g a c n ω -
      brownianUniformWeightedSum W g a b n ω - brownianUniformWeightedSum W g b c n ω) 2 μ)
      atTop (𝓝 0) := by
  let : IsProbabilityMeasure μ := hW.isGaussianProcess.isProbabilityMeasure
  let U (p q : ℝ) (n : ℕ) := brownianUniformWeightedSum W g p q n
  let Q (p q : ℝ) (n : ℕ) := brownianUniformStepWeight g p q n
  let F (n : ℕ) (ω : Ω) := U a c n ω - U a b n ω - U b c n ω
  let G (n : ℕ) (x : ℝ) := Q a c n x - Q a b n x - Q b c n x
  have hF (n : ℕ) : MemLp (F n) 2 μ :=
    (((hasLaw_brownianUniformWeightedSum hW g (hab.trans hbc) n).memLp (memLp_id_gaussianReal 2)).sub
      ((hasLaw_brownianUniformWeightedSum hW g hab n).memLp (memLp_id_gaussianReal 2))).sub
      ((hasLaw_brownianUniformWeightedSum hW g hbc n).memLp (memLp_id_gaussianReal 2))
  have hIso (n : ℕ) : ∫ ω, (F n ω)^2 ∂μ = ∫ x, (G n x)^2 := by
    let T := Fin n ⊕ (Fin n ⊕ Fin n)
    let L (p q : ℝ) (i : Fin n) := (phaseEulerUniformGrid p q n i.val).toNNReal
    let R (p q : ℝ) (i : Fin n) := (phaseEulerUniformGrid p q n (i.val+1)).toNNReal
    let H (p q : ℝ) (i : Fin n) := g (phaseEulerUniformGrid p q n i.val)
    let l : T → ℝ≥0 := Sum.elim (L a c) (Sum.elim (L a b) (L b c))
    let r : T → ℝ≥0 := Sum.elim (R a c) (Sum.elim (R a b) (R b c))
    let w : T → ℝ := Sum.elim (H a c) (Sum.elim (-H a b) (-H b c))
    have hOrder {p q : ℝ} (hpq : p ≤ q) (i : Fin n) : L p q i ≤ R p q i :=
      Real.toNNReal_mono (monotone_phaseEulerUniformGrid hpq n (Nat.le_succ i.val))
    have hLR (i : T) : l i ≤ r i := by
      rcases i with i | (i | i)
      · exact hOrder (hab.trans hbc) i
      · exact hOrder hab i
      · exact hOrder hbc i
    have hQ {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (j : ℕ) :
        ((phaseEulerUniformGrid p q n j).toNNReal : ℝ) = phaseEulerUniformGrid p q n j := by
      apply Real.coe_toNNReal
      exact hp.trans (by simpa only [phaseEulerUniformGrid_zero] using
        monotone_phaseEulerUniformGrid hpq n (Nat.zero_le j))
    have hRes := integral_sq_brownianWeightedIncrements hW hLR w
    have hE (ω : Ω) : (∑ i : T, w i * (W (r i) ω - W (l i) ω)) = F n ω := by
      have hs (p q : ℝ) : (∑ i : Fin n, H p q i * (W (R p q i) ω - W (L p q i) ω)) =
          U p q n ω := by
        unfold U
        rw [brownianUniformWeightedSum_eq_sum_range]
        exact Fin.sum_univ_eq_sum_range (fun j => g (phaseEulerUniformGrid p q n j) *
          (W (phaseEulerUniformGrid p q n (j+1)).toNNReal ω -
            W (phaseEulerUniformGrid p q n j).toNNReal ω)) n
      simp only [T, Fintype.sum_sum_type, l, r, w, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply,
        neg_mul, Finset.sum_neg_distrib, hs, F]
      ring
    have hK (x : ℝ) : brownianStepWeight l r w x = G n x := by
      have hs (p q : ℝ) (hp : 0 ≤ p) (hpq : p ≤ q) : (∑ i : Fin n, H p q i *
          brownianIntervalIndicator (L p q i) (R p q i) x) = Q p q n x := by
        simp only [L, R, H, hQ hp hpq, Q, brownianUniformStepWeight]
        exact Fin.sum_univ_eq_sum_range (fun j => g (phaseEulerUniformGrid p q n j) *
          brownianIntervalIndicator (phaseEulerUniformGrid p q n j)
            (phaseEulerUniformGrid p q n (j+1)) x) n
      simp only [brownianStepWeight, T, Fintype.sum_sum_type, l, r, w, Sum.elim_inl,
        Sum.elim_inr, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, G,
        hs a c ha (hab.trans hbc), hs a b ha hab, hs b c (ha.trans hab) hbc]
      ring
    simpa only [hE, hK] using hRes
  let V (n : ℕ) : Lp ℝ 2 μ := (hF n).toLp (F n)
  have hT : Tendsto V atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let δ := ε/(2*(1+(c-a)))
    have hδ : 0 < δ := div_pos hε (by linarith)
    filter_upwards [eventually_brownianUniformStepWeight_append hg hab hbc hδ] with n hn
    have hB (x : ℝ) : (G n x)^2 ≤ (2*δ)^2 * brownianIntervalIndicator a c x := by
      have h := hn x
      change |G n x| ≤ _ at h
      have hS := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs] at hS
      by_cases hx : x ∈ Ioc a c <;> simpa [brownianIntervalIndicator, hx] using hS
    have hI : (∫ x, (G n x)^2) ≤ (2*δ)^2*(c-a) := by
      refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
        ((integrable_brownianIntervalIndicator a c).const_mul _)
        (Eventually.of_forall hB)).trans_eq ?_
      rw [integral_const_mul]
      congr 1
      change (∫ x, (Ioc a c).indicator (1 : ℝ → ℝ) x) = _
      rw [integral_indicator_one measurableSet_Ioc, Real.volume_real_Ioc_of_le (hab.trans hbc)]
    have hSmall : (2*δ)^2*(c-a) < ε^2 := by
      dsimp [δ]
      have hCe : 0 ≤ c-a := sub_nonneg.mpr (hab.trans hbc)
      rw [show 2 * (ε / (2 * (1+(c-a)))) = ε/(1+(c-a)) by
          field_simp,
        div_pow, div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < (1+(c-a))^2)]
      exact mul_lt_mul_of_pos_left (by nlinarith [sq_nonneg (c-a)]) (by positivity)
    have hSq : ‖V n‖^2 < ε^2 := by
      rw [sq_norm_toLp_real, hIso n]
      exact hI.trans_lt hSmall
    rw [dist_zero_right]
    exact lt_of_not_ge fun h => (not_lt_of_ge (pow_le_pow_left₀ hε.le h 2)) hSq
  have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' F hF 0 (MemLp.zero)).mp hT
  simpa only [Lp.coeFn_zero, sub_zero, F, U] using h

/-- The L² limits of weighted Brownian left sums are additive under any ordered
split of the real integration interval. -/
theorem ae_brownianUniformWeightedIntegral_append {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W μ)
    {g : ℝ → ℝ} (hg : Continuous g) {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    {X Y Z : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hZ : MemLp Z 2 μ)
    (hTX : Tendsto (fun n => eLpNorm (brownianUniformWeightedSum W g a c n - X) 2 μ) atTop (𝓝 0))
    (hTY : Tendsto (fun n => eLpNorm (brownianUniformWeightedSum W g a b n - Y) 2 μ) atTop (𝓝 0))
    (hTZ : Tendsto (fun n => eLpNorm (brownianUniformWeightedSum W g b c n - Z) 2 μ) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, X ω - Y ω = Z ω := by
  let : IsProbabilityMeasure μ := hW.isGaussianProcess.isProbabilityMeasure
  let U (p q : ℝ) (n : ℕ) := brownianUniformWeightedSum W g p q n
  have hU {p q : ℝ} (h : p ≤ q) (n : ℕ) : MemLp (U p q n) 2 μ :=
    (hasLaw_brownianUniformWeightedSum hW g h n).memLp (memLp_id_gaussianReal 2)
  let F (n : ℕ) := U a c n - U a b n - U b c n
  have hF (n : ℕ) : MemLp (F n) 2 μ :=
    (((hU (hab.trans hbc) n).sub (hU hab n)).sub (hU hbc n))
  let V (n : ℕ) : Lp ℝ 2 μ := (hF n).toLp (F n)
  have hT (p q : ℝ) (h : p ≤ q) (A : Ω → ℝ) (hA : MemLp A 2 μ)
      (hE : Tendsto (fun n => eLpNorm (U p q n - A) 2 μ) atTop (𝓝 0)) :
      Tendsto (fun n => (hU h n).toLp (U p q n)) atTop (𝓝 (hA.toLp A)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (U p q) (hU h) A hA).mpr hE
  have hS : Tendsto V atTop (𝓝 (hX.toLp X - hY.toLp Y - hZ.toLp Z)) := by
    convert ((hT a c (hab.trans hbc) X hX hTX).sub (hT a b hab Y hY hTY)).sub
      (hT b c hbc Z hZ hTZ) using 1
    funext n
    simp only [V, F, ← MemLp.toLp_sub]
  have h0 : Tendsto V atTop (𝓝 0) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' F hF 0 MemLp.zero).mpr
    simp only [sub_zero]
    exact tendsto_eLpNorm_brownianUniformWeightedSum_append hW hg ha hab hbc
  have hEq := tendsto_nhds_unique hS h0
  have hAe : (fun ω => ((hX.toLp X - hY.toLp Y - hZ.toLp Z : Lp ℝ 2 μ) : Ω → ℝ) ω) =ᵐ[μ]
      fun ω => X ω - Y ω - Z ω := by
    have hSub₁ := Lp.coeFn_sub (hX.toLp X) (hY.toLp Y)
    have hSub₂ := Lp.coeFn_sub (hX.toLp X - hY.toLp Y) (hZ.toLp Z)
    filter_upwards [hSub₁, hSub₂, hX.coeFn_toLp, hY.coeFn_toLp, hZ.coeFn_toLp] with ω h₁ h₂ hx hy hz
    simpa only [Pi.sub_apply, h₁, hx, hy, hz] using h₂
  rw [hEq] at hAe
  filter_upwards [hAe, Lp.coeFn_zero ℝ 2 μ] with ω hω hω'
  change ((0 : Lp ℝ 2 μ) : Ω → ℝ) ω = X ω - Y ω - Z ω at hω
  have hZero : ((0 : Lp ℝ 2 μ) : Ω → ℝ) ω = 0 := hω'
  rw [hZero] at hω
  exact sub_eq_zero.mp hω.symm

/-- A coordinate-measurable horizontal process on the original independent
product space. Its increments are uniform left-sum limits for every ordered
nonnegative time interval. -/
theorem exists_brownianUniformWeightedProcess {D : Type*} [MeasurableSpace D]
    {η : Measure D} [IsProbabilityMeasure η] {μ : Measure OneSidedRealPath}
    (hμ : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μ)
    {g : D × ℝ → ℝ} (hG : Measurable g)
    (hC : ∀ᵐ d ∂η, Continuous (fun u => g (d,u))) :
    ∃ X : ℝ≥0 → D × OneSidedRealPath → ℝ, (∀ u, Measurable (X u)) ∧
      (∀ᵐ p ∂η.prod μ, X 0 p = 0) ∧
      ∀ a b : ℝ≥0, a ≤ b → TendstoInMeasure (η.prod μ)
        (fun n (p : D × OneSidedRealPath) =>
          brownianUniformWeightedSum (fun u (q : OneSidedRealPath) => q u)
            (fun u => g (p.1,u)) (a : ℝ) (b : ℝ) n p.2)
        atTop (fun p => X b p - X a p) := by
  let : IsProbabilityMeasure μ := hμ.isGaussianProcess.isProbabilityMeasure
  let B (u : ℝ≥0) (p : OneSidedRealPath) := p u
  let S (a b : ℝ≥0) (n : ℕ) (p : D × OneSidedRealPath) :=
    brownianUniformWeightedSum B (fun u => g (p.1,u)) (a : ℝ) (b : ℝ) n p.2
  have hI (a b : ℝ≥0) (hab : a ≤ b) := exists_joint_brownianUniformWeightedIntegral
    hμ hμ hG hC (NNReal.coe_nonneg a) (NNReal.coe_le_coe.mpr hab)
  choose I hM hL hP _ using hI
  let X (u : ℝ≥0) := I 0 u zero_le
  refine ⟨X, fun u => hM 0 u zero_le, ?_, ?_⟩
  · have hS (n : ℕ) (p : D × OneSidedRealPath) : S 0 0 n p = 0 := by
      simp [S, B, brownianUniformWeightedSum_eq_sum_range, phaseEulerUniformGrid]
    have h0 : TendstoInMeasure (η.prod μ) (S 0 0) atTop (fun _ => (0 : ℝ)) := by
      intro ε hε
      simp [hS, hε.not_ge]
    exact tendstoInMeasure_ae_unique (hP 0 0 zero_le) h0
  · intro a b hab
    have hAdd : ∀ᵐ p ∂η.prod μ, X b p - X a p = I a b hab p := by
      have hMeas : MeasurableSet {p | X b p - X a p = I a b hab p} :=
        measurableSet_eq_fun ((hM 0 b zero_le).sub (hM 0 a zero_le)) (hM a b hab)
      apply (Measure.ae_prod_iff_ae_ae hMeas).mpr
      filter_upwards [hC, hL 0 b zero_le, hL 0 a zero_le, hL a b hab] with d hc hb ha hab'
      exact ae_brownianUniformWeightedIntegral_append hμ hc (by norm_num)
        (NNReal.coe_nonneg a) (NNReal.coe_le_coe.mpr hab) hb.1 ha.1 hab'.1 hb.2 ha.2 hab'.2
    have hEq : (fun p => X b p - X a p) =ᵐ[η.prod μ] I a b hab := hAdd
    exact TendstoInMeasure.congr_right hEq.symm (hP a b hab)

private theorem jointWeightedArrayLaw_eq_of_finite {D : Type*} [MeasurableSpace D]
    {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    {μ : Measure α} {ν : Measure γ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F : α → D × (ℝ≥0 → ℝ)} {G : γ → D × (ℝ≥0 → ℝ)}
    (hF : Measurable F) (hG : Measurable G)
    (hf : ∀ n (t : Fin (n+1) → ℝ≥0), Monotone t → t 0 = 0 →
      μ.map (fun p => ((F p).1, fun i => (F p).2 (t i))) =
        ν.map (fun p => ((G p).1, fun i => (G p).2 (t i)))) :
    μ.map F = ν.map G := by
  let C : Set (Set D) := {s | MeasurableSet s}
  let A := measurableCylinders (fun _ : ℝ≥0 => ℝ)
  have hGen : generateFrom (image2 (· ×ˢ ·) C A) =
      (inferInstance : MeasurableSpace (D × (ℝ≥0 → ℝ))) :=
    generateFrom_eq_prod generateFrom_measurableSet generateFrom_measurableCylinders
      isCountablySpanning_measurableSet
      ⟨fun _ => univ, fun _ => univ_mem_measurableCylinders _, Set.iUnion_const _⟩
  let : IsProbabilityMeasure (μ.map F) :=
    (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure (ν.map G) :=
    (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).2 inferInstance
  refine ext_of_generate_finite _ hGen.symm (isPiSystem_measurableSet.prod
    isPiSystem_measurableCylinders) ?_ (by simp)
  rintro _ ⟨S, hS, T, hT, rfl⟩
  obtain ⟨s, U, hU, rfl⟩ := (mem_measurableCylinders T).mp hT
  let u : Fin (s.card+1) → ℝ≥0 := Fin.cons 0 (fun j => ((s.equivFin.symm j : s) : ℝ≥0))
  let σ := Tuple.sort u
  let t := u ∘ σ
  have ht : Monotone t := Tuple.monotone_sort u
  have ht0 : t 0 = 0 := by
    apply le_antisymm _ zero_le
    have h := ht (Fin.zero_le (σ.symm 0))
    simpa [t, u] using h
  let P (z : D × (Fin (s.card+1) → ℝ)) :=
    (z.1, fun i : s => z.2 (σ.symm (s.equivFin i).succ))
  let πs (z : D × (ℝ≥0 → ℝ)) := (z.1, fun i : s => z.2 i.val)
  have hP : Measurable P := measurable_fst.prodMk (Measurable.of_eval fun i =>
    (measurable_pi_apply (σ.symm (s.equivFin i).succ)).comp measurable_snd)
  have hπs : Measurable πs := measurable_fst.prodMk (Measurable.of_eval fun i =>
    (measurable_pi_apply i.val).comp measurable_snd)
  have hFin : Measurable (fun z : D × (ℝ≥0 → ℝ) => (z.1, fun i => z.2 (t i))) :=
    measurable_fst.prodMk (Measurable.of_eval fun i =>
      (measurable_pi_apply (t i)).comp measurable_snd)
  have hL := congrArg (Measure.map P) (hf s.card t ht ht0)
  have hFF : Measurable (fun p => ((F p).1, fun i => (F p).2 (t i))) := hFin.comp hF
  have hGG : Measurable (fun p => ((G p).1, fun i => (G p).2 (t i))) := hFin.comp hG
  rw [Measure.map_map hP hFF, Measure.map_map hP hGG] at hL
  have hR (z : D × (ℝ≥0 → ℝ)) : P (z.1, fun i => z.2 (t i)) = πs z := by
    refine Prod.ext rfl (funext fun i => ?_)
    change z.2 (t (σ.symm (s.equivFin i).succ)) = z.2 i.val
    simp [t, u]
  have hRF : P ∘ (fun p => ((F p).1, fun i => (F p).2 (t i))) = πs ∘ F :=
    funext fun p => hR (F p)
  have hRG : P ∘ (fun p => ((G p).1, fun i => (G p).2 (t i))) = πs ∘ G :=
    funext fun p => hR (G p)
  rw [hRF, hRG, ← Measure.map_map hπs hF, ← Measure.map_map hπs hG] at hL
  change MeasurableSet S at hS
  have hPre : πs ⁻¹' (S ×ˢ U) = S ×ˢ cylinder s U := rfl
  change μ.map F (S ×ˢ cylinder s U) = ν.map G (S ×ˢ cylinder s U)
  have hL' := congrArg (fun m : Measure (D × (s → ℝ)) => m (S ×ˢ U)) hL
  simpa only [Measure.map_apply hπs (hS.prod hU), hPre] using hL'

private theorem rationalWeightedPathEvaluation_measurableEmbedding :
    MeasurableEmbedding (fun (p : OneSidedRealPath) (q : ℚ) => p (q : ℝ).toNNReal) := by
  let : PolishSpace OneSidedRealPath := {
    toSecondCountableTopology := inferInstance,
    toIsCompletelyMetrizableSpace := inferInstance }
  have h : Measurable (fun (p : OneSidedRealPath) (q : ℚ) => p (q : ℝ).toNNReal) :=
    Measurable.of_eval fun q => ContinuousMap.measurable_eval (q : ℝ).toNNReal
  apply h.measurableEmbedding
  intro f g hfg
  have hDec : DenseRange Real.toNNReal := Function.Surjective.denseRange fun u =>
    ⟨(u:ℝ), Real.toNNReal_coe⟩
  have hDense := hDec.comp Rat.denseRange_cast continuous_real_toNNReal
  exact DFunLike.coe_injective
    (hDense.equalizer f.continuous g.continuous (funext fun q => congrFun hfg q))

/-- A continuous horizontal Itô left-sum process exists on the original
independent product space. The clock law retains the whole weight environment. -/
theorem exists_brownianUniformWeightedContinuousProcess {D : Type*} [MeasurableSpace D]
    {η : Measure D} [IsProbabilityMeasure η] {μ ν : Measure OneSidedRealPath}
    (hμ : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μ)
    (hν : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) ν)
    {g : D × ℝ → ℝ} (hG : Measurable g) (hC : ∀ d, Continuous (fun u => g (d,u))) :
    ∃ X : D × OneSidedRealPath → OneSidedRealPath, Measurable X ∧
      (∀ᵐ p ∂η.prod μ, X p 0 = 0) ∧
      (∀ a b : ℝ≥0, a ≤ b → TendstoInMeasure (η.prod μ)
        (fun n (p : D × OneSidedRealPath) =>
          brownianUniformWeightedSum (fun u (q : OneSidedRealPath) => q u)
            (fun u => g (p.1,u)) (a : ℝ) (b : ℝ) n p.2)
        atTop (fun p => X p b - X p a)) ∧
      (η.prod μ).map (fun p => (p.1, X p)) = (η.prod ν).map (fun p => (p.1,
        brownianWeightedClockPath (fun u => g (p.1,u)) (hC p.1) p.2)) := by
  let : IsProbabilityMeasure μ := hμ.isGaussianProcess.isProbabilityMeasure
  let : IsProbabilityMeasure ν := hν.isGaussianProcess.isProbabilityMeasure
  obtain ⟨Z, hZ, h0, hI⟩ := exists_brownianUniformWeightedProcess (η := η) hμ hG (Eventually.of_forall hC)
  let Y (p : D × OneSidedRealPath) := brownianWeightedClockPath (fun u => g (p.1,u)) (hC p.1) p.2
  have hY : Measurable Y := measurable_brownianWeightedClockPath hG hC
  let F (p : D × OneSidedRealPath) : D × (ℝ≥0 → ℝ) := (p.1, fun u => Z u p)
  let G (p : D × OneSidedRealPath) : D × (ℝ≥0 → ℝ) := (p.1, fun u => Y p u)
  have hF : Measurable F := measurable_fst.prodMk (Measurable.of_eval hZ)
  have hGM : Measurable G := measurable_fst.prodMk (Measurable.of_eval fun u =>
    (ContinuousMap.measurable_eval u).comp hY)
  have hAll : (η.prod μ).map F = (η.prod ν).map G := by
    apply jointWeightedArrayLaw_eq_of_finite hF hGM
    intro n t ht ht0
    exact map_brownianUniformWeightedEvaluations_eq_clock hμ hν hG (Eventually.of_forall hC)
      hZ h0 hI t ht ht0
  let r (v : ℝ≥0 → ℝ) (q : ℚ) := v (q : ℝ).toNNReal
  have hr : Measurable r := Measurable.of_eval fun q => measurable_pi_apply (q : ℝ).toNNReal
  let inv := rationalWeightedPathEvaluation_measurableEmbedding.invFun
  have hInv : Measurable inv := rationalWeightedPathEvaluation_measurableEmbedding.measurable_invFun
  let Q (v : D × (ℝ≥0 → ℝ)) := inv (r v.2)
  have hQ : Measurable Q := hInv.comp (hr.comp measurable_snd)
  let X := Q ∘ F
  have hX : Measurable X := hQ.comp hF
  have hRecover (p : D × OneSidedRealPath) : Q (G p) = Y p :=
    rationalWeightedPathEvaluation_measurableEmbedding.leftInverse_invFun (Y p)
  have hEq (u : ℝ≥0) : (fun p => X p u) =ᵐ[η.prod μ] Z u := by
    let A (z : D × (ℝ≥0 → ℝ)) := Q z u = z.2 u
    have hMeas : MeasurableSet {z | A z} := measurableSet_eq_fun
      ((ContinuousMap.measurable_eval u).comp hQ) ((measurable_pi_apply u).comp measurable_snd)
    have hGood : ∀ᵐ z ∂(η.prod ν).map G, A z :=
      (ae_map_iff hGM.aemeasurable hMeas).mpr (Eventually.of_forall fun p => congrArg (fun q => q u) (hRecover p))
    rw [← hAll] at hGood
    exact (ae_map_iff hF.aemeasurable hMeas).mp hGood
  have hX0 : ∀ᵐ p ∂η.prod μ, X p 0 = 0 := (hEq 0).trans h0
  have hXI (a b : ℝ≥0) (hab : a ≤ b) : TendstoInMeasure (η.prod μ)
      (fun n (p : D × OneSidedRealPath) =>
        brownianUniformWeightedSum (fun u (q : OneSidedRealPath) => q u)
          (fun u => g (p.1,u)) (a : ℝ) (b : ℝ) n p.2)
      atTop (fun p => X p b - X p a) :=
    TendstoInMeasure.congr_right (((hEq b).sub (hEq a)).symm) (hI a b hab)
  exact ⟨X, hX, hX0, hXI, map_brownianUniformWeightedPath_eq_clock hμ hν hG hC hX hX0 hXI⟩

end SineBetaMom

end
