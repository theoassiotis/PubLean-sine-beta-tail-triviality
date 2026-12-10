module

public import SineBetaMom.CJVerticalDiffusionMoments
public import SineBetaMom.CJVerticalPathProposition34

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace SineBetaMom

private theorem cjVerticalDiffusion_sum_prefix {n k : ℕ} (hk : k ≤ n) (f : ℕ → ℝ) :
    (∑ j ∈ cjVerticalPrefixIndices n k, f j.val) = ∑ j ∈ Finset.range k, f j := by
  classical
  apply Finset.sum_bij (fun j _ => j.val)
  · intro j hj
    simpa [cjVerticalPrefixIndices] using hj
  · intro j _ i _ h
    exact Fin.ext h
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    exact ⟨⟨j, hj'.trans_le hk⟩, by simp [cjVerticalPrefixIndices, hj'], rfl⟩
  · simp

private theorem cjVerticalDiffusion_Y_rpow {n : ℕ} (k : ℕ) (r : ℝ) (x : Fin n → ℝ) :
    cjVerticalY k x ^ r = ∏ j : Fin n, (if j.val < k then |x j| ^ r else 1) := by
  have h : cjVerticalY k x ^ r = ∏ j ∈ cjVerticalPrefixIndices n k, |x j| ^ r := by
    unfold cjVerticalY
    induction cjVerticalPrefixIndices n k using Finset.induction_on with
    | empty => simp
    | @insert j S hj ih =>
      rw [Finset.prod_insert hj, Finset.prod_insert hj, Real.mul_rpow (abs_nonneg _)
        (Finset.prod_nonneg fun i _ => abs_nonneg (x i)), ih]
  simpa only [cjVerticalPrefixIndices, Finset.prod_filter] using h

/-- Exact moment for a prefix, assuming admissibility only for its used
factors. Unused terminal-near disk factors impose no tilt restriction. -/
theorem integral_cjVerticalY_rpow_prefix {n k : ℕ} {s t : Fin n → ℝ} {r : ℝ}
    (hs : ∀ j, 0 < s j) (ht : ∀ j, 0 < t j)
    (hr : ∀ j, j.val < k → -s j < r ∧ r < t j) :
    (∫ x, cjVerticalY k x ^ r ∂Measure.pi (fun j => cjBetaPrimeLaw (s j) (t j))) =
      cjVerticalMomentProduct s t r k := by
  letI : ∀ j, IsProbabilityMeasure (cjBetaPrimeLaw (s j) (t j)) :=
    fun j => cjBetaPrimeLaw_isProbabilityMeasure (hs j) (ht j)
  simp_rw [cjVerticalDiffusion_Y_rpow]
  change (∫ x, ∏ j : Fin n, (fun y => if j.val < k then |y| ^ r else 1) (x j)
    ∂Measure.pi (fun j => cjBetaPrimeLaw (s j) (t j))) = _
  rw [integral_fintype_prod_eq_prod (fun (j : Fin n) (y : ℝ) => if j.val < k then |y| ^ r else 1)]
  unfold cjVerticalMomentProduct cjVerticalPrefixIndices
  rw [Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro j _
  by_cases hj : j.val < k
  · simp only [if_pos hj]
    unfold cjVerticalMoment
    rw [← integral_cjBetaPrime_rpow (hs j) (ht j) (hr j hj).1 (hr j hj).2]
    apply integral_congr_ae
    filter_upwards [ae_cjBetaPrime_pos (s j) (t j)] with y hy
    rw [abs_of_pos hy]
  · simp [hj]

theorem integrable_cjVerticalY_rpow_prefix {n k : ℕ} {s t : Fin n → ℝ} {r : ℝ}
    (hs : ∀ j, 0 < s j) (ht : ∀ j, 0 < t j)
    (hr : ∀ j, j.val < k → -s j < r ∧ r < t j) :
    Integrable (fun x => cjVerticalY k x ^ r)
      (Measure.pi (fun j => cjBetaPrimeLaw (s j) (t j))) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_cjVerticalY_rpow_prefix hs ht hr]
  exact (Finset.prod_pos (fun j hj => cjVerticalMoment_pos (hs j) (ht j)
    (hr j (Finset.mem_filter.mp hj).2).1 (hr j (Finset.mem_filter.mp hj).2).2)).ne'

theorem log_integral_cjVerticalY_prefix {β δ r : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    {n k : ℕ} (hk : k ≤ n)
    (hr : ∀ j : Fin n, j.val < k → |r| < cjVerticalSourceShape β n j) :
    Real.log (∫ x, cjVerticalY k x ^ r ∂cjVerticalSourceLaw β δ n) =
      ∑ j ∈ Finset.range k, cjVerticalGammaLog (β * ((n-j : ℕ) : ℝ) / 2) (2*δ+1) r := by
  let s (j : Fin n) := cjVerticalSourceShape β n j
  let t (j : Fin n) := s j + 2*δ+1
  have hs (j : Fin n) : 0 < s j := (by positivity : 0 < β/2).trans_le (cjVerticalSourceShape_ge hβ n j)
  have ht (j : Fin n) : 0 < t j := by have := hs j; dsimp [t]; linarith
  have hAd (j : Fin n) (hj : j.val < k) : -s j < r ∧ r < t j := by
    have hh := abs_lt.mp (hr j hj)
    dsimp [t]
    constructor <;> linarith [hh.1, hh.2]
  change Real.log (∫ x, cjVerticalY k x ^ r ∂Measure.pi (fun j => cjBetaPrimeLaw (s j) (t j))) = _
  rw [integral_cjVerticalY_rpow_prefix hs ht hAd]
  unfold cjVerticalMomentProduct
  rw [Real.log_prod (s := cjVerticalPrefixIndices n k)
    (f := fun j => cjVerticalMoment (s j) (t j) r) (fun j hj => (cjVerticalMoment_pos (hs j) (ht j)
    (hAd j (Finset.mem_filter.mp hj).2).1 (hAd j (Finset.mem_filter.mp hj).2).2).ne')]
  rw [← cjVerticalDiffusion_sum_prefix hk]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := (Finset.mem_filter.mp hj).2
  have hsG := (Real.Gamma_pos_of_pos (hs j)).ne'
  have htG := (Real.Gamma_pos_of_pos (ht j)).ne'
  have hsr := (Real.Gamma_pos_of_pos (by linarith [(hAd j hj').1] : 0 < s j+r)).ne'
  have htr := (Real.Gamma_pos_of_pos (by linarith [(hAd j hj').2] : 0 < t j-r)).ne'
  unfold cjVerticalMoment cjVerticalGammaLog
  rw [Real.log_div (mul_ne_zero hsr htr) (mul_ne_zero hsG htG),
    Real.log_mul hsr htr, Real.log_mul hsG htG]
  dsimp [s,t,cjVerticalSourceShape]
  rw [show β * ((n-j.val : ℕ) : ℝ) / 2 + 2*δ+1-r =
    β * ((n-j.val : ℕ) : ℝ) / 2 + (2*δ+1)-r by ring]
  ring

theorem cjVerticalDiffusion_eventually_admissible {β : ℝ} (hβ : 0 < β) (r : ℝ)
    {k : ℕ → ℕ} (hk : ∀ n, k n ≤ n) {t : ℝ} (ht : t < 1)
    (hRatio : Tendsto (fun n => (k n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 t)) :
    ∀ᶠ n in atTop, ∀ j : Fin n, j.val < k n → |r| < cjVerticalSourceShape β n j := by
  have hTail := cjVerticalDiffusion_remaining_tendsto hk ht hRatio
  have hCast : Tendsto (fun n => ((n-k n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hTail
  have hBulk : Tendsto (fun n => (β/2) * (((n-k n : ℕ) : ℝ) + 1)) atTop atTop :=
    (tendsto_atTop_add_const_right _ 1 hCast).const_mul_atTop (half_pos hβ)
  filter_upwards [hBulk.eventually_gt_atTop |r|] with n hn
  intro j hj
  have hkn := hk n
  have hNat : n-k n+1 ≤ n-j.val := by omega
  have hReal : ((n-k n : ℕ) : ℝ) + 1 ≤ ((n-j.val : ℕ) : ℝ) := by exact_mod_cast hNat
  apply hn.trans_le
  unfold cjVerticalSourceShape
  nlinarith [mul_le_mul_of_nonneg_left hReal (half_pos hβ).le]

theorem eventually_integrable_exp_log_cjVerticalY {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ) (r : ℝ)
    {k : ℕ → ℕ} (hk : ∀ n, k n ≤ n) {t : ℝ} (ht : t < 1)
    (hRatio : Tendsto (fun n => (k n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 t)) :
    ∀ᶠ n in atTop, Integrable (fun x => Real.exp (r * Real.log (cjVerticalY (k n) x)))
      (cjVerticalSourceLaw β δ n) := by
  filter_upwards [cjVerticalDiffusion_eventually_admissible hβ r hk ht hRatio] with n hn
  have hs (j : Fin n) : 0 < cjVerticalSourceShape β n j :=
    (by positivity : 0 < β/2).trans_le (cjVerticalSourceShape_ge hβ n j)
  have ht' (j : Fin n) : 0 < cjVerticalSourceShape β n j+2*δ+1 := by have := hs j; linarith
  have hAd (j : Fin n) (hj : j.val < k n) :
      -cjVerticalSourceShape β n j < r ∧ r < cjVerticalSourceShape β n j+2*δ+1 := by
    have hh := abs_lt.mp (hn j hj)
    constructor <;> linarith [hh.1,hh.2]
  apply (integrable_cjVerticalY_rpow_prefix hs ht' hAd).congr
  filter_upwards [ae_cjVerticalY_pos hs ht'] with x hx
  rw [Real.rpow_def_of_pos (hx (k n)), mul_comm]

/-- Exact signed logarithmic MGF limit of every bulk vertical prefix. The
tilt is any fixed real number: prefix admissibility eventually follows
from the diverging remaining number of disk steps. -/
theorem tendsto_log_mgf_cjVerticalY {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ) (r : ℝ)
    {k : ℕ → ℕ} (hk : ∀ n, k n ≤ n) {t : ℝ} (ht : t < 1)
    (hRatio : Tendsto (fun n => (k n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 t)) :
    Tendsto (fun n => Real.log (∫ x, Real.exp (r * Real.log (cjVerticalY (k n) x))
      ∂cjVerticalSourceLaw β δ n)) atTop
      (𝓝 ((2*r*(2*δ+1-r)/β) * Real.log (1-t))) := by
  have hAd := cjVerticalDiffusion_eventually_admissible hβ r hk ht hRatio
  apply (tendsto_cjVerticalGammaLog_prefix hβ (2*δ+1) r hk ht hRatio).congr'
  filter_upwards [hAd] with n hn
  rw [← log_integral_cjVerticalY_prefix hβ hδ (hk n) hn]
  congr 1
  apply integral_congr_ae
  have hs (j : Fin n) : 0 < cjVerticalSourceShape β n j :=
    (by positivity : 0 < β/2).trans_le (cjVerticalSourceShape_ge hβ n j)
  have ht (j : Fin n) : 0 < cjVerticalSourceShape β n j+2*δ+1 := by have := hs j; linarith
  filter_upwards [ae_cjVerticalY_pos hs ht] with x hx
  rw [Real.rpow_def_of_pos (hx (k n)), mul_comm]

/-- With physical time `u=-(4/β)log(1-t)`, the limiting log MGF has
Gaussian mean `-(δ+1/2)u` and variance `u`. -/
theorem cjVerticalDiffusion_gaussian_exponent (β δ r t : ℝ) :
    (2*r*(2*δ+1-r)/β) * Real.log (1-t) =
      r * (-(δ+1/2) * (-(4/β) * Real.log (1-t))) +
        (r^2/2) * (-(4/β) * Real.log (1-t)) := by ring

end SineBetaMom

end
