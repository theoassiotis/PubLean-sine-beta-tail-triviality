module

public import CollisionNoncollision.SectorGraph
public import CollisionNoncollision.IncreasingWindowClosability

/-! The countable-sector passage in Lemma 3.1. The proof takes vanishing on
each fixed labelled sector with the exterior already integrated. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory Set
open scoped Topology ENNReal

noncomputable section

/-- Energy in one actual labelled sector, including the conditional `1/n!`. -/
def labelledSectorEnergy (μ : Law) (r : ℝ) (p : SectorDensities)
    (n : ℕ) (f : Configuration → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, sectorEnergyDensity r f x ∂(sectorMeasure μ r (p r n))

/-- Tonelli turns the checked sector disintegration into an actual countable
sum of labelled-sector energies. -/
theorem coreWindowEnergy_eq_tsum_labelledSectorEnergy {μ : Law} {r : ℝ} {p : SectorDensities}
    (hr : 0 < r) (hreg : ∀ n, IsSectorDensity μ r n (p r n))
    {f : Configuration → ℝ} (hf : IsLocalSmooth f) :
    coreWindowEnergy μ r f = ∑' n, labelledSectorEnergy μ r p n f := by
  have hm (n : ℕ) : Measurable (fun η => (↑(n.factorial) : ℝ≥0∞)⁻¹ *
      ∫⁻ x, (p r n (η, x) : ℝ≥0∞) * sectorEnergyDensity r f (η, x) ∂(windowVolume r n)) := by
    let : SigmaFinite (windowVolume r n) := by unfold windowVolume; infer_instance
    exact measurable_const.mul (((hreg n).1.coe_nnreal_ennreal.mul
      (measurable_sectorEnergyDensity hf hr n)).lintegral_prod_right')
  rw [coreWindowEnergy, lintegral_windowSquare_disintegrate hr hreg hf,
    lintegral_tsum (fun n => (hm n).aemeasurable)]
  apply tsum_congr
  intro n
  exact (lintegral_sectorMeasure (hreg n).1 (measurable_sectorEnergyDensity hf hr n)).symm

/-- The actual window energy is the monotone exhaustion by finite sectors. -/
theorem coreWindowEnergy_eq_iSup_sectorTruncation {μ : Law} {r : ℝ} {p : SectorDensities}
    (hr : 0 < r) (hreg : ∀ n, IsSectorDensity μ r n (p r n))
    {f : Configuration → ℝ} (hf : IsLocalSmooth f) :
    coreWindowEnergy μ r f = ⨆ N : ℕ, ∑ n ∈ Finset.range N, labelledSectorEnergy μ r p n f := by
  rw [coreWindowEnergy_eq_tsum_labelledSectorEnergy hr hreg hf]
  exact ENNReal.tsum_eq_iSup_nat

/-- Fixed labelled-sector vanishing implies vanishing of every finite
sector truncation, with no uniform-in-sector claim hidden in the premise. -/
theorem tendsto_sectorTruncation_zero {μ : Law} {r : ℝ} {p : SectorDensities}
    {u : ℕ → Configuration → ℝ}
    (hsector : ∀ n, Tendsto (fun j => labelledSectorEnergy μ r p n (u j)) atTop (𝓝 0))
    (N : ℕ) :
    Tendsto (fun j => ∑ n ∈ Finset.range N, labelledSectorEnergy μ r p n (u j)) atTop (𝓝 0) := by
  induction N with
  | zero => simp
  | succ N ih =>
      simp only [Finset.sum_range_succ]
      simpa only [add_zero] using ih.add (hsector N)

private theorem labelledSectorEnergy_le_sub_add {μ : Law} {r : ℝ} {p : SectorDensities}
    (hr : 0 < r) (n : ℕ) {f g : Configuration → ℝ} (hf : IsLocalSmooth f) (hg : IsLocalSmooth g) :
    labelledSectorEnergy μ r p n f ≤
      2 * labelledSectorEnergy μ r p n (f - g) + 2 * labelledSectorEnergy μ r p n g := by
  have hp (x : Configuration × Tuple n) : sectorEnergyDensity r f x ≤
      2 * sectorEnergyDensity r (f - g) x + 2 * sectorEnergyDensity r g x := by
    have hsum : ∑ i : Fin n, (sectorPartial r f i x) ^ 2 ≤
        ∑ i : Fin n, (2 * (sectorPartial r (f - g) i x) ^ 2 + 2 * (sectorPartial r g i x) ^ 2) := by
      apply Finset.sum_le_sum
      intro i _
      rw [sectorPartial_sub hf hg hr i x]
      nlinarith [sq_nonneg (sectorPartial r f i x - 2 * sectorPartial r g i x)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
    simp only [sectorEnergyDensity, ← ENNReal.ofReal_ofNat (n := 2),
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  unfold labelledSectorEnergy
  apply (lintegral_mono hp).trans_eq
  rw [lintegral_add_left (show Measurable (fun x : Configuration × Tuple n =>
      (2 : ℝ≥0∞) * sectorEnergyDensity r (f - g) x) from
      measurable_const.mul (measurable_sectorEnergyDensity (hf.sub hg) hr n)),
    lintegral_const_mul _ (measurable_sectorEnergyDensity (hf.sub hg) hr n),
    lintegral_const_mul _ (measurable_sectorEnergyDensity hg hr n)]

/-- Uniform global energy-Cauchy control permits the finite-sector bounds
to pass to the whole window without interchanging two limits. -/
theorem coreWindowEnergy_tendsto_zero_of_labelledSectorEnergy {μ : Law} {r : ℝ}
    {p : SectorDensities} (hr : 0 < r) (hreg : ∀ n, IsSectorDensity μ r n (p r n))
    {u : ℕ → Core μ} (hC : EnergyCauchy μ u)
    (hsector : ∀ n, Tendsto (fun j => labelledSectorEnergy μ r p n (u j).val) atTop (𝓝 0)) :
    Tendsto (fun j => coreWindowEnergy μ r (u j).val) atTop (𝓝 0) := by
  let trunc (N : ℕ) (f : Configuration → ℝ) := ∑ n ∈ Finset.range N, labelledSectorEnergy μ r p n f
  have htrunc (N : ℕ) : Tendsto (fun j => trunc N (u j).val) atTop (𝓝 0) :=
    tendsto_sectorTruncation_zero hsector N
  have hle (N : ℕ) {f : Configuration → ℝ} (hf : IsLocalSmooth f) : trunc N f ≤ preEnergy μ f := by
    calc
      trunc N f ≤ coreWindowEnergy μ r f := by
        rw [coreWindowEnergy_eq_iSup_sectorTruncation hr hreg hf]
        exact le_iSup (fun j => trunc j f) N
      _ ≤ preEnergy μ f := lintegral_mono (windowSquare_le_squareField hf hr)
  have hyoung (N : ℕ) {f g : Configuration → ℝ} (hf : IsLocalSmooth f) (hg : IsLocalSmooth g) :
      trunc N f ≤ 2 * trunc N (f - g) + 2 * trunc N g := by
    unfold trunc
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun n _ => labelledSectorEnergy_le_sub_add hr n hf hg
  apply ENNReal.tendsto_nhds_zero.2
  intro ε hε
  obtain ⟨M, hM⟩ := hC (ε / 4) (ENNReal.div_pos_iff.2 ⟨hε.ne', by norm_num⟩)
  filter_upwards [eventually_ge_atTop M] with j hj
  rw [coreWindowEnergy_eq_iSup_sectorTruncation hr hreg (u j).property.1]
  apply iSup_le
  intro N
  have hm := ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞)) (htrunc N) (Or.inr (by norm_num))
  have hlim : Tendsto (fun k => 2 * (ε / 4) + 2 * trunc N (u k).val) atTop (𝓝 (2 * (ε / 4))) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds (x := (2 : ℝ≥0∞) * (ε / 4))).add hm
  have hsmall : trunc N (u j).val ≤ 2 * (ε / 4) := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    filter_upwards [eventually_ge_atTop M] with k hk
    have hdiff := (hle N ((u j).property.1.sub (u k).property.1)).trans (hM j k hj hk).le
    exact (hyoung N (u j).property.1 (u k).property.1).trans
      (add_le_add (mul_le_mul_right hdiff 2) le_rfl)
  exact hsmall.trans ((mul_le_mul_left (by norm_num : (2 : ℝ≥0∞) ≤ 4) _).trans_eq
    (ENNReal.mul_div_cancel (by norm_num) (by norm_num)))

/-- This finishes the two countable passages of Lemma 3.1 conditional on
the vanishing of the exterior-integrated energy in each fixed labelled sector. -/
theorem closable_of_labelledSectorVanishing {μ : Law} {p : SectorDensities}
    (hreg : SectorRegularity μ p)
    (hsector : ∀ u : ℕ → Core μ, ApproximatesL2 μ u 0 → EnergyCauchy μ u → ∀ m n : ℕ,
      Tendsto (fun j => labelledSectorEnergy μ ((m : ℝ) + 1) p n (u j).val) atTop (𝓝 0)) : Closable μ := by
  apply closable_of_fixedWindowVanishing
  intro u hL hC m
  have hr : 0 < (m : ℝ) + 1 := by positivity
  exact coreWindowEnergy_tendsto_zero_of_labelledSectorEnergy hr (hreg _ hr) hC (hsector u hL hC m)

end
end CollisionNoncollision
