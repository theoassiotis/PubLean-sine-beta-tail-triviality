module

public import SineBetaDLR.CyclicGapSymmetrization
public import SineBetaDLR.RootedCyclicGapLaw
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

open MeasureTheory Set Filter Fin.NatCast
open scoped Classical ENNReal BigOperators Topology

namespace SineBetaDLR
noncomputable section

/-- The exact above-tangent coupling conclusion (75). Its proof for the singular
simplex Gibbs law, using Moreau regularization and a coupling limit, is separate. -/
def CyclicGapBregmanCouplingBound {n : ℕ} [NeZero n] (β : ℝ)
    (π : Measure ((Fin n → ℝ) × (Fin n → ℝ))) (H : ℝ≥0∞) : Prop :=
  (∫⁻ p, ENNReal.ofReal (cyclicGapEnergyBregman β p.1 p.2) ∂π) ≤ H

/-- Equation (67), conditional only on the explicit above-tangent bound (75).
The deterministic curvature argument supplies the ratio cost rather than
assuming the transport conclusion. -/
theorem cyclicGap_totalCost_le_of_bregmanCouplingBound {n : ℕ} [NeZero n]
    (hn : 3 ≤ n) {β : ℝ} (hβ : 0 < β)
    (π : Measure ((Fin n → ℝ) × (Fin n → ℝ))) {H : ℝ≥0∞}
    (hsupport : ∀ᵐ p ∂π, cyclicGapPairPositive p ∧
      (∑ i, p.1 i = (n : ℝ)) ∧ (∑ i, p.2 i = (n : ℝ)))
    (h75 : CyclicGapBregmanCouplingBound β π H) :
    (∫⁻ p, cyclicGapTotalCost p ∂π) ≤ H / ENNReal.ofReal β := by
  apply (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr hβ))
    (Or.inl ENNReal.ofReal_ne_top)).mpr
  rw [mul_comm, ← lintegral_const_mul _ measurable_cyclicGapTotalCost]
  refine (lintegral_mono_ae ?_).trans h75
  filter_upwards [hsupport] with p hp
  rw [cyclicGapTotalCost_eq_ofReal_sum hp.1, ← ENNReal.ofReal_mul hβ.le]
  exact ENNReal.ofReal_le_ofReal (cyclicGapEnergyBregman_ge_sum_gapRatioCost hn hβ.le
    (fun i => (hp.1 i).1) (fun i => (hp.1 i).2) hp.2.1 hp.2.2)

/-- Equations (67)–(68): cyclic averaging retains the marginals, and spreads
the checked total ratio-cost estimate uniformly over the `n` coordinates. -/
theorem cyclicGap_coordinateCost_le_of_bregmanCouplingBound {n : ℕ} [NeZero n]
    (hn : 3 ≤ n) {β : ℝ} (hβ : 0 < β)
    (π : Measure ((Fin n → ℝ) × (Fin n → ℝ))) {H : ℝ≥0∞}
    (hsupport : ∀ᵐ p ∂π, cyclicGapPairPositive p ∧
      (∑ i, p.1 i = (n : ℝ)) ∧ (∑ i, p.2 i = (n : ℝ)))
    (h75 : CyclicGapBregmanCouplingBound β π H) (i : Fin n) :
    (∫⁻ p, cyclicGapCoordinateCost i p ∂cyclicGapSymmetrize π) ≤
      H / (ENNReal.ofReal β * n) := by
  rw [lintegral_cyclicGapCoordinateCost_eq_total_div,
    lintegral_cyclicGapTotalCost_symmetrize]
  have hdiv : H / (ENNReal.ofReal β * n) = H / ENNReal.ofReal β / n := by
    simp only [div_eq_mul_inv, ENNReal.mul_inv (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr hβ))
      (Or.inl ENNReal.ofReal_ne_top), mul_assoc]
  rw [hdiv]
  exact ENNReal.div_le_div_right
    (cyclicGap_totalCost_le_of_bregmanCouplingBound hn hβ π hsupport h75) _

/-- A cyclic-invariant coupling satisfying both exact marginals and the full
conditional conclusions (67)–(68). The candidate is the explicit finite cyclic
average, so no existence or symmetry assertion is hidden in this statement. -/
theorem cyclicGap_symmetrizedCoupling_transport {n : ℕ} [NeZero n]
    (hn : 3 ≤ n) {β : ℝ} (hβ : 0 < β)
    (π : Measure ((Fin n → ℝ) × (Fin n → ℝ)))
    (α ν : Measure (Fin n → ℝ))
    (hfst : π.map Prod.fst = α) (hsnd : π.map Prod.snd = ν)
    (hα : ∀ k : Fin n, α.map (cyclicGapRotate k) = α)
    (hν : ∀ k : Fin n, ν.map (cyclicGapRotate k) = ν)
    {H : ℝ≥0∞}
    (hsupport : ∀ᵐ p ∂π, cyclicGapPairPositive p ∧
      (∑ i, p.1 i = (n : ℝ)) ∧ (∑ i, p.2 i = (n : ℝ)))
    (h75 : CyclicGapBregmanCouplingBound β π H) :
    (cyclicGapSymmetrize π).map Prod.fst = α ∧
    (cyclicGapSymmetrize π).map Prod.snd = ν ∧
    (∀ k : Fin n, (cyclicGapSymmetrize π).map (cyclicGapPairRotate k) =
      cyclicGapSymmetrize π) ∧
    (∀ᵐ p ∂cyclicGapSymmetrize π, cyclicGapPairPositive p) ∧
    (∫⁻ p, cyclicGapTotalCost p ∂cyclicGapSymmetrize π) ≤ H / ENNReal.ofReal β ∧
    (∀ i : Fin n, (∫⁻ p, cyclicGapCoordinateCost i p ∂cyclicGapSymmetrize π) ≤
      H / (ENNReal.ofReal β * n)) := by
  refine ⟨cyclicGapSymmetrize_fst π α hfst hα,
    cyclicGapSymmetrize_snd π ν hsnd hν, cyclicGapSymmetrize_invariant π,
    ae_cyclicGapPairPositive_symmetrize π (hsupport.mono (fun p hp => hp.1)), ?_, ?_⟩
  · rw [lintegral_cyclicGapTotalCost_symmetrize]
    exact cyclicGap_totalCost_le_of_bregmanCouplingBound hn hβ π hsupport h75
  · exact cyclicGap_coordinateCost_le_of_bregmanCouplingBound hn hβ π hsupport h75

/-- A positive simplex coordinate is bounded by the total length. -/
theorem cyclicGap_coordinate_le_total {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ j, 0 < x j) (htotal : ∑ j, x j = (n : ℝ)) (i : Fin n) :
    x i ≤ (n : ℝ) := by
  rw [← htotal]
  exact Finset.single_le_sum (fun j hj => (hx j).le) (Finset.mem_univ i)

/-- Positive simplex support makes every coordinate integrable. -/
theorem integrable_cyclicGap_coordinate {n : ℕ} (μ : Measure (Fin n → ℝ))
    [IsFiniteMeasure μ]
    (hsupport : ∀ᵐ x ∂μ, (∀ i, 0 < x i) ∧ ∑ i, x i = (n : ℝ)) (i : Fin n) :
    Integrable (fun x => x i) μ := by
  apply Integrable.of_bound (measurable_pi_apply i).aestronglyMeasurable (n : ℝ)
  filter_upwards [hsupport] with x hx
  rw [Real.norm_eq_abs, abs_of_pos (hx.1 i)]
  exact cyclicGap_coordinate_le_total hx.1 hx.2 i

/-- Equation (78): cyclic invariance and the deterministic sum of gaps imply
mean one for every coordinate of a probability supported on the simplex. -/
theorem integral_cyclicGap_coordinate_eq_one {n : ℕ} [NeZero n]
    (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (hinvariant : ∀ k : Fin n, μ.map (cyclicGapRotate k) = μ)
    (hsupport : ∀ᵐ x ∂μ, (∀ i, 0 < x i) ∧ ∑ i, x i = (n : ℝ)) (i : Fin n) :
    (∫ x, x i ∂μ) = 1 := by
  have hsame (j : Fin n) : (∫ x, x j ∂μ) = ∫ x, x i ∂μ := by
    have he := integral_map (μ := μ) (measurable_cyclicGapRotate (j-i)).aemeasurable
      ((measurable_pi_apply i).aestronglyMeasurable)
    rw [hinvariant] at he
    simpa [cyclicGapRotate] using he.symm
  have hsum : (∑ j : Fin n, ∫ x, x j ∂μ) = (n : ℝ) := by
    rw [← integral_finsetSum _ (fun j hj => integrable_cyclicGap_coordinate μ hsupport j)]
    rw [integral_congr_ae (hsupport.mono (fun x hx => hx.2))]
    simp
  simp_rw [hsame] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  exact (mul_left_cancel₀ hn (by simpa using hsum : (n : ℝ) * (∫ x, x i ∂μ) = n * 1))

/-- Equation (78) for the actual uniformly rooted cyclic-gap law extracted
from a configuration probability. -/
theorem integral_rootedCyclicGapLaw_coordinate_eq_one (n : ℕ) [NeZero n]
    (μ : Measure Configuration) [IsProbabilityMeasure μ] (i : Fin n) :
    (∫ x, x i ∂rootedCyclicGapLaw n μ) = 1 := by
  exact integral_cyclicGap_coordinate_eq_one (rootedCyclicGapLaw n μ)
    (rootedCyclicGapLaw_invariant n μ) (rootedCyclicGapLaw_ae_mem_simplex n μ) i

/-- Equation (79), with the paper's first-coordinate cutoff supplied by its
unit first moment and the explicit positive ratio-cost gap. -/
theorem measure_coordinate_difference_le_of_mean_one
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y)
    (hpos : ∀ᵐ ω ∂μ, 0 < X ω ∧ 0 < Y ω)
    (hXi : Integrable X μ) (hmean : (∫ ω, X ω ∂μ) = 1)
    {ε M : ℝ} (hε : 0 < ε) (hM : 0 < M) :
    μ {ω | ε < |Y ω - X ω|} ≤ 1 / ENNReal.ofReal M +
      (∫⁻ ω, ENNReal.ofReal (gapRatioCost (Y ω / X ω)) ∂μ) /
        ENNReal.ofReal (gapRatioCostGap (ε / M)) := by
  have htail : μ {ω | M < X ω} ≤ 1 / ENNReal.ofReal M := by
    calc
      μ {ω | M < X ω} ≤ μ {ω | ENNReal.ofReal M ≤ ENNReal.ofReal (X ω)} := by
        apply measure_mono
        intro ω hω
        exact ENNReal.ofReal_le_ofReal hω.le
      _ ≤ (∫⁻ ω, ENNReal.ofReal (X ω) ∂μ) / ENNReal.ofReal M :=
        meas_ge_le_lintegral_div hX.ennreal_ofReal.aemeasurable
          (ENNReal.ofReal_ne_zero_iff.mpr hM) ENNReal.ofReal_ne_top
      _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hXi
          (hpos.mono (fun ω hω => hω.1.le)), hmean, ENNReal.ofReal_one]
  exact (measure_coordinate_difference_le μ hX hY hpos hε hM).trans
    (add_le_add htail le_rfl)

/-- The numerical good-sector step in (77): `L/2 ≤ n` converts the sector
entropy divided by `n` into twice the averaged entropy divided by `L`.
Weights need not sum to one for this estimate. -/
theorem weighted_goodSector_cost_le {σ : Type*} (I : Finset σ)
    (p C H : σ → ℝ≥0∞) (N : σ → ℕ) {β L : ℝ} (hβ : 0 < β) (hL : 0 < L)
    (hN : ∀ s ∈ I, L / 2 ≤ (N s : ℝ))
    (hcost : ∀ s ∈ I, C s ≤ H s / (ENNReal.ofReal β * N s)) :
    (∑ s ∈ I, p s * C s) ≤
      (2 : ℝ≥0∞) * (∑ s ∈ I, p s * H s) / ENNReal.ofReal (β * L) := by
  have hden (s : σ) (hs : s ∈ I) :
      ENNReal.ofReal (β * L / 2) ≤ ENNReal.ofReal β * N s := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hβ.le]
    apply ENNReal.ofReal_le_ofReal
    have he := mul_le_mul_of_nonneg_left (hN s hs) hβ.le
    nlinarith
  calc
    _ ≤ ∑ s ∈ I, p s * (H s / ENNReal.ofReal (β * L / 2)) := by
      apply Finset.sum_le_sum
      intro s hs
      exact mul_le_mul le_rfl ((hcost s hs).trans
        (ENNReal.div_le_div_left (hden s hs) _)) (by positivity) (by positivity)
    _ = (∑ s ∈ I, p s * H s) / ENNReal.ofReal (β * L / 2) := by
      simp only [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
    _ = _ := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
      simp only [ENNReal.ofReal_ofNat, div_eq_mul_inv,
        ENNReal.mul_inv (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr (mul_pos hβ hL)))
          (Or.inl ENNReal.ofReal_ne_top), inv_inv]
      rw [mul_left_comm, mul_comm 2, mul_comm (ENNReal.ofReal (β * L))⁻¹]

/-- Averaged entropy may be enlarged from the good sectors to any containing
finite collection, since all weights and entropy values are nonnegative. -/
theorem weighted_goodSector_cost_le_total_entropy {σ : Type*} (I J : Finset σ)
    (hIJ : I ⊆ J) (p C H : σ → ℝ≥0∞) (N : σ → ℕ)
    {β L : ℝ} (hβ : 0 < β) (hL : 0 < L)
    (hN : ∀ s ∈ I, L / 2 ≤ (N s : ℝ))
    (hcost : ∀ s ∈ I, C s ≤ H s / (ENNReal.ofReal β * N s)) :
    (∑ s ∈ I, p s * C s) ≤
      (2 : ℝ≥0∞) * (∑ s ∈ J, p s * H s) / ENNReal.ofReal (β * L) := by
  refine (weighted_goodSector_cost_le I p C H N hβ hL hN hcost).trans ?_
  exact ENNReal.div_le_div_right (mul_le_mul le_rfl
    (Finset.sum_le_sum_of_subset_of_nonneg hIJ (fun s hs hnot => by positivity))
    (by positivity) (by positivity)) _

/-- The full entropy average may include all count sectors, including the
small and bad sectors omitted from the transport estimate. -/
theorem weighted_goodSector_cost_le_tsum_entropy {σ : Type*} (I : Finset σ)
    (p C H : σ → ℝ≥0∞) (N : σ → ℕ)
    {β L : ℝ} (hβ : 0 < β) (hL : 0 < L)
    (hN : ∀ s ∈ I, L / 2 ≤ (N s : ℝ))
    (hcost : ∀ s ∈ I, C s ≤ H s / (ENNReal.ofReal β * N s)) :
    (∑ s ∈ I, p s * C s) ≤
      (2 : ℝ≥0∞) * (∑' s, p s * H s) / ENNReal.ofReal (β * L) := by
  refine (weighted_goodSector_cost_le I p C H N hβ hL hN hcost).trans ?_
  exact ENNReal.div_le_div_right
    (mul_le_mul le_rfl (ENNReal.sum_le_tsum I) (by positivity) (by positivity)) _

/-- Equation (77) with the sector costs constructed from the Bregman coupling
premise (75), for arbitrary sector weights and a selected coordinate per sector. -/
theorem weighted_goodSector_coordinateCost_le_of_bregmanCouplingBound
    {σ : Type*} (I : Finset σ) (N : σ → ℕ) [∀ s, NeZero (N s)]
    (p H : σ → ℝ≥0∞)
    (π : (s : σ) → Measure ((Fin (N s) → ℝ) × (Fin (N s) → ℝ)))
    (i : (s : σ) → Fin (N s)) {β L : ℝ} (hβ : 0 < β) (hL : 0 < L)
    (hN3 : ∀ s ∈ I, 3 ≤ N s) (hN : ∀ s ∈ I, L / 2 ≤ (N s : ℝ))
    (hsupport : ∀ s ∈ I, ∀ᵐ q ∂π s, cyclicGapPairPositive q ∧
      (∑ j, q.1 j = (N s : ℝ)) ∧ (∑ j, q.2 j = (N s : ℝ)))
    (h75 : ∀ s ∈ I, CyclicGapBregmanCouplingBound β (π s) (H s)) :
    (∑ s ∈ I, p s * ∫⁻ q, cyclicGapCoordinateCost (i s) q ∂cyclicGapSymmetrize (π s)) ≤
      (2 : ℝ≥0∞) * (∑ s ∈ I, p s * H s) / ENNReal.ofReal (β * L) := by
  exact weighted_goodSector_cost_le I p _ H N hβ hL hN (fun s hs =>
    cyclicGap_coordinateCost_le_of_bregmanCouplingBound (hN3 s hs) hβ (π s)
      (hsupport s hs) (h75 s hs) (i s))

/-- The union-bound part of (80), with any finite set of gap coordinates.
This includes the first and last `k` gaps and also overlapping end blocks. -/
theorem measure_finiteBlock_difference_le_of_mean_one
    {κ Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (I : Finset κ)
    {X Y : κ → Ω → ℝ} (hX : ∀ i ∈ I, Measurable (X i))
    (hY : ∀ i ∈ I, Measurable (Y i))
    (hpos : ∀ i ∈ I, ∀ᵐ ω ∂μ, 0 < X i ω ∧ 0 < Y i ω)
    (hXi : ∀ i ∈ I, Integrable (X i) μ)
    (hmean : ∀ i ∈ I, (∫ ω, X i ω ∂μ) = 1)
    {C : ℝ≥0∞}
    (hcost : ∀ i ∈ I, (∫⁻ ω, ENNReal.ofReal (gapRatioCost (Y i ω / X i ω)) ∂μ) ≤ C)
    {ε M : ℝ} (hε : 0 < ε) (hM : 0 < M) :
    μ {ω | ∃ i ∈ I, ε < |Y i ω - X i ω|} ≤
      (I.card : ℝ≥0∞) * (1 / ENNReal.ofReal M + C /
        ENNReal.ofReal (gapRatioCostGap (ε / M))) := by
  calc
    _ = μ (⋃ i ∈ I, {ω | ε < |Y i ω - X i ω|}) := by
      congr 1
      ext ω
      simp
    _ ≤ ∑ i ∈ I, μ {ω | ε < |Y i ω - X i ω|} := measure_biUnion_finset_le _ _
    _ ≤ ∑ i ∈ I, (1 / ENNReal.ofReal M + C /
        ENNReal.ofReal (gapRatioCostGap (ε / M))) := by
      apply Finset.sum_le_sum
      intro i hi
      exact (measure_coordinate_difference_le_of_mean_one μ (hX i hi) (hY i hi)
        (hpos i hi) (hXi i hi) (hmean i hi) hε hM).trans
          (add_le_add le_rfl (ENNReal.div_le_div_right (hcost i hi) _))
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]

/-- The weighted union bound used in (80). Only the sum of sector weights is
bounded; individual sector weights can vary freely. -/
theorem weighted_sectorError_le {σ : Type*} (I : Finset σ)
    (p E C : σ → ℝ≥0∞) (K a b : ℝ≥0∞)
    (hp : (∑ s ∈ I, p s) ≤ 1)
    (hE : ∀ s ∈ I, E s ≤ K * (a + C s * b)) :
    (∑ s ∈ I, p s * E s) ≤ K * a + K * (∑ s ∈ I, p s * C s) * b := by
  calc
    _ ≤ ∑ s ∈ I, p s * (K * (a + C s * b)) := by
      apply Finset.sum_le_sum
      intro s hs
      exact mul_le_mul le_rfl (hE s hs) (by positivity) (by positivity)
    _ = (∑ s ∈ I, p s) * (K * a) + K * (∑ s ∈ I, p s * C s) * b := by
      simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
      congr 1
      rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro s hs
      rw [mul_comm (p s) K, mul_assoc]
    _ ≤ _ := by
      have he := mul_le_mul hp (le_refl (K * a)) (by positivity) (by positivity)
      simpa only [one_mul] using add_le_add he (le_refl (K * (∑ s ∈ I, p s * C s) * b))

/-- The cutoff argument in (80), isolated as a numerical implication. A fixed
number of coordinates and vanishing weighted ratio cost suffice. -/
theorem tendsto_zero_of_gapRatioCost_cutoff {ι : Type*} {l : Filter ι}
    {E C : ι → ℝ≥0∞} (K : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hC : Tendsto C l (𝓝 0))
    (hE : ∀ M : ℝ, 0 < M → ∀ᶠ i in l,
      E i ≤ (K : ℝ≥0∞) / ENNReal.ofReal M +
        (K : ℝ≥0∞) * C i / ENNReal.ofReal (gapRatioCostGap (ε / M))) :
    Tendsto E l (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro δ hδ
  have hhalf : 0 < δ / 2 := ENNReal.half_pos hδ.ne'
  have ht : Tendsto (fun m : ℕ => (K : ℝ≥0∞) * (m : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul
      ENNReal.tendsto_inv_nat_nhds_zero (Or.inr (by finiteness : (K : ℝ≥0∞) ≠ ⊤))
  obtain ⟨m, hm⟩ := eventually_atTop.mp (ENNReal.tendsto_nhds_zero.mp ht (δ / 2) hhalf)
  let M : ℝ := ((m+1 : ℕ) : ℝ)
  have hM : 0 < M := by dsimp [M]; positivity
  have htail : (K : ℝ≥0∞) / ENNReal.ofReal M ≤ δ / 2 := by
    simpa only [M, ENNReal.ofReal_natCast, div_eq_mul_inv] using hm (m+1) (by omega)
  have hc : ENNReal.ofReal (gapRatioCostGap (ε / M)) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (gapRatioCostGap_pos (div_pos hε hM))
  have hcCost : Tendsto (fun i => (K : ℝ≥0∞) * C i /
      ENNReal.ofReal (gapRatioCostGap (ε / M))) l (𝓝 0) := by
    have hk := ENNReal.Tendsto.const_mul hC
      (Or.inr (by finiteness : (K : ℝ≥0∞) ≠ ⊤))
    simpa only [mul_zero, zero_mul, div_eq_mul_inv] using ENNReal.Tendsto.mul_const hk
      (Or.inr (by simp [hc]) : (K : ℝ≥0∞) * 0 ≠ 0 ∨
        (ENNReal.ofReal (gapRatioCostGap (ε / M)))⁻¹ ≠ ⊤)
  filter_upwards [hE M hM, ENNReal.tendsto_nhds_zero.mp hcCost (δ/2) hhalf] with i hi hsmall
  exact hi.trans ((add_le_add htail hsmall).trans_eq (ENNReal.add_halves δ))

/-- Equation (80) for a varying collection of good sectors and any uniformly
bounded finite gap blocks. Sector probability weights are allowed to depend on
the limiting parameter. The source's two end blocks have at most `2*k` members. -/
theorem tendsto_weighted_sectorBlock_probability_zero
    {ι σ : Type*} {l : Filter ι} {Ω κ : σ → Type*}
    [∀ s, MeasurableSpace (Ω s)]
    (I : ι → Finset σ) (p C : ι → σ → ℝ≥0∞)
    (μ : (i : ι) → (s : σ) → Measure (Ω s))
    (B : (i : ι) → (s : σ) → Finset (κ s))
    {X Y : (i : ι) → (s : σ) → κ s → Ω s → ℝ} (K : ℕ)
    (hp : ∀ i, (∑ s ∈ I i, p i s) ≤ 1)
    (hcard : ∀ i s, s ∈ I i → (B i s).card ≤ K)
    (hX : ∀ i s, s ∈ I i → ∀ k ∈ B i s, Measurable (X i s k))
    (hY : ∀ i s, s ∈ I i → ∀ k ∈ B i s, Measurable (Y i s k))
    (hpos : ∀ i s, s ∈ I i → ∀ k ∈ B i s,
      ∀ᵐ ω ∂μ i s, 0 < X i s k ω ∧ 0 < Y i s k ω)
    (hXi : ∀ i s, s ∈ I i → ∀ k ∈ B i s, Integrable (X i s k) (μ i s))
    (hmean : ∀ i s, s ∈ I i → ∀ k ∈ B i s, (∫ ω, X i s k ω ∂μ i s) = 1)
    (hcost : ∀ i s, s ∈ I i → ∀ k ∈ B i s,
      (∫⁻ ω, ENNReal.ofReal (gapRatioCost (Y i s k ω / X i s k ω)) ∂μ i s) ≤ C i s)
    (hC : Tendsto (fun i => ∑ s ∈ I i, p i s * C i s) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i => ∑ s ∈ I i, p i s *
      μ i s {ω | ∃ k ∈ B i s, ε < |Y i s k ω - X i s k ω|}) l (𝓝 0) := by
  apply tendsto_zero_of_gapRatioCost_cutoff K hε hC
  intro M hM
  apply Eventually.of_forall
  intro i
  have hblock (s : σ) (hs : s ∈ I i) :
      μ i s {ω | ∃ k ∈ B i s, ε < |Y i s k ω - X i s k ω|} ≤
        (K : ℝ≥0∞) * (1 / ENNReal.ofReal M + C i s *
          (ENNReal.ofReal (gapRatioCostGap (ε / M)))⁻¹) := by
    have he := measure_finiteBlock_difference_le_of_mean_one (μ i s) (B i s)
      (hX i s hs) (hY i s hs) (hpos i s hs) (hXi i s hs) (hmean i s hs)
      (hcost i s hs) hε hM
    refine he.trans ?_
    simp only [div_eq_mul_inv]
    exact mul_le_mul (by exact_mod_cast hcard i s hs) le_rfl (by positivity) (by positivity)
  have he := weighted_sectorError_le (I i) (p i) _ (C i) (K : ℝ≥0∞)
    (1 / ENNReal.ofReal M) (ENNReal.ofReal (gapRatioCostGap (ε / M)))⁻¹ (hp i) hblock
  simpa only [div_eq_mul_inv, mul_one, one_mul] using he

/-- Integrability transfers from a simplex-supported first marginal. -/
theorem integrable_cyclicGap_fst_coordinate {n : ℕ}
    (π : Measure ((Fin n → ℝ) × (Fin n → ℝ)))
    (ν : Measure (Fin n → ℝ)) [IsFiniteMeasure ν]
    (hfst : π.map Prod.fst = ν)
    (hsupport : ∀ᵐ x ∂ν, (∀ j, 0 < x j) ∧ ∑ j, x j = (n : ℝ)) (i : Fin n) :
    Integrable (fun q => q.1 i) π := by
  have hi := integrable_cyclicGap_coordinate ν hsupport i
  rw [← hfst] at hi
  exact hi.comp_measurable measurable_fst

/-- Mean one transfers from a cyclic simplex first marginal to a coupling. -/
theorem integral_cyclicGap_fst_coordinate_eq_one {n : ℕ} [NeZero n]
    (π : Measure ((Fin n → ℝ) × (Fin n → ℝ)))
    (ν : Measure (Fin n → ℝ)) [IsProbabilityMeasure ν]
    (hfst : π.map Prod.fst = ν)
    (hinvariant : ∀ k : Fin n, ν.map (cyclicGapRotate k) = ν)
    (hsupport : ∀ᵐ x ∂ν, (∀ j, 0 < x j) ∧ ∑ j, x j = (n : ℝ)) (i : Fin n) :
    (∫ q, q.1 i ∂π) = 1 := by
  have he := integral_map (μ := π) measurable_fst.aemeasurable
    (measurable_pi_apply i).aestronglyMeasurable
  rw [hfst] at he
  rw [← he]
  exact integral_cyclicGap_coordinate_eq_one ν hinvariant hsupport i

/-- The conditional good-sector conclusion (80), assembled from the exact
Bregman coupling premise (75), cyclic averaging, mean one, and a vanishing
normalized averaged entropy bound. Every reference law is a probability on
the positive simplex and invariant under cyclic shifts. No transport estimate
is assumed as a premise. -/
theorem tendsto_weighted_goodSector_block_probability_zero_of_bregmanCouplingBound
    {ι σ : Type*} {l : Filter ι} (N : σ → ℕ) [∀ s, NeZero (N s)]
    (I : ι → Finset σ) (p H : ι → σ → ℝ≥0∞)
    (π : (t : ι) → (s : σ) → Measure ((Fin (N s) → ℝ) × (Fin (N s) → ℝ)))
    (ν : (s : σ) → Measure (Fin (N s) → ℝ)) [∀ s, IsProbabilityMeasure (ν s)]
    (B : (t : ι) → (s : σ) → Finset (Fin (N s))) (K : ℕ)
    {β : ℝ} (hβ : 0 < β) (L : ι → ℝ) (hL : ∀ᶠ t in l, 0 < L t)
    (hp : ∀ t, (∑ s ∈ I t, p t s) ≤ 1)
    (hcard : ∀ t s, s ∈ I t → (B t s).card ≤ K)
    (hN3 : ∀ t s, s ∈ I t → 3 ≤ N s)
    (hN : ∀ t s, s ∈ I t → L t / 2 ≤ (N s : ℝ))
    (hfst : ∀ t s, s ∈ I t → (π t s).map Prod.fst = ν s)
    (hinvariant : ∀ s (k : Fin (N s)), (ν s).map (cyclicGapRotate k) = ν s)
    (hrefSupport : ∀ s, ∀ᵐ x ∂ν s, (∀ j, 0 < x j) ∧ ∑ j, x j = (N s : ℝ))
    (hsupport : ∀ t s, s ∈ I t → ∀ᵐ q ∂π t s, cyclicGapPairPositive q ∧
      (∑ j, q.1 j = (N s : ℝ)) ∧ (∑ j, q.2 j = (N s : ℝ)))
    (h75 : ∀ t s, s ∈ I t → CyclicGapBregmanCouplingBound β (π t s) (H t s))
    (hH : Tendsto (fun t => (2 : ℝ≥0∞) * (∑' s, p t s * H t s) /
      ENNReal.ofReal (β * L t)) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun t => ∑ s ∈ I t, p t s *
      cyclicGapSymmetrize (π t s) {q | ∃ k ∈ B t s, ε < |q.2 k - q.1 k|}) l (𝓝 0) := by
  let C : ι → σ → ℝ≥0∞ := fun t s => H t s / (ENNReal.ofReal β * N s)
  have hC : Tendsto (fun t => ∑ s ∈ I t, p t s * C t s) l (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hH
      (Eventually.of_forall (fun t => bot_le))
    filter_upwards [hL] with t ht
    exact weighted_goodSector_cost_le_tsum_entropy (I t) (p t) (C t) (H t) N hβ ht
      (hN t) (fun s hs => le_rfl)
  have hsymFst (t : ι) (s : σ) (hs : s ∈ I t) :
      (cyclicGapSymmetrize (π t s)).map Prod.fst = ν s :=
    cyclicGapSymmetrize_fst (π t s) (ν s) (hfst t s hs) (hinvariant s)
  apply tendsto_weighted_sectorBlock_probability_zero I p C
    (fun t s => cyclicGapSymmetrize (π t s)) B K hp hcard
    (fun t s hs k hk => (measurable_pi_apply k).comp measurable_fst)
    (fun t s hs k hk => (measurable_pi_apply k).comp measurable_snd)
    (fun t s hs k hk => ?_) (fun t s hs k hk => ?_) (fun t s hs k hk => ?_)
    (fun t s hs k hk => ?_) hC hε
  · exact (ae_cyclicGapPairPositive_symmetrize (π t s)
      ((hsupport t s hs).mono (fun q hq => hq.1))).mono (fun q hq => hq k)
  · exact integrable_cyclicGap_fst_coordinate _ (ν s) (hsymFst t s hs) (hrefSupport s) k
  · exact integral_cyclicGap_fst_coordinate_eq_one _ (ν s) (hsymFst t s hs)
      (hinvariant s) (hrefSupport s) k
  · exact cyclicGap_coordinateCost_le_of_bregmanCouplingBound (hN3 t s hs) hβ (π t s)
      (hsupport t s hs) (h75 t s hs) k

/-- The first `k` and last `k` coordinates, with zero-based cyclic indices.
When `k > n` repeated indices collapse, as required for a finite union bound. -/
def cyclicGapEndBlock {n : ℕ} [NeZero n] (k : ℕ) : Finset (Fin n) :=
  (Finset.range k).image (fun j : ℕ => (j : Fin n)) ∪
    (Finset.range k).image (fun j : ℕ => (-1 : Fin n) - (j : Fin n))

/-- The two end blocks contain at most `2*k` distinct gap coordinates. -/
theorem cyclicGapEndBlock_card_le {n : ℕ} [NeZero n] (k : ℕ) :
    (cyclicGapEndBlock (n := n) k).card ≤ 2 * k := by
  refine (Finset.card_union_le _ _).trans ?_
  have h₁ := Finset.card_image_le (s := Finset.range k) (f := fun j => (j : Fin n))
  have h₂ := Finset.card_image_le (s := Finset.range k)
    (f := fun j => (-1 : Fin n) - (j : Fin n))
  simpa only [Finset.card_range, two_mul] using Nat.add_le_add h₁ h₂

/-- Equation (80) for exactly the first and last `k` cyclic gaps. -/
theorem tendsto_weighted_goodSector_endBlock_probability_zero_of_bregmanCouplingBound
    {ι σ : Type*} {l : Filter ι} (N : σ → ℕ) [∀ s, NeZero (N s)]
    (I : ι → Finset σ) (p H : ι → σ → ℝ≥0∞)
    (π : (t : ι) → (s : σ) → Measure ((Fin (N s) → ℝ) × (Fin (N s) → ℝ)))
    (ν : (s : σ) → Measure (Fin (N s) → ℝ)) [∀ s, IsProbabilityMeasure (ν s)]
    (k : ℕ)
    {β : ℝ} (hβ : 0 < β) (L : ι → ℝ) (hL : ∀ᶠ t in l, 0 < L t)
    (hp : ∀ t, (∑ s ∈ I t, p t s) ≤ 1)
    (hN3 : ∀ t s, s ∈ I t → 3 ≤ N s)
    (hN : ∀ t s, s ∈ I t → L t / 2 ≤ (N s : ℝ))
    (hfst : ∀ t s, s ∈ I t → (π t s).map Prod.fst = ν s)
    (hinvariant : ∀ s (k : Fin (N s)), (ν s).map (cyclicGapRotate k) = ν s)
    (hrefSupport : ∀ s, ∀ᵐ x ∂ν s, (∀ j, 0 < x j) ∧ ∑ j, x j = (N s : ℝ))
    (hsupport : ∀ t s, s ∈ I t → ∀ᵐ q ∂π t s, cyclicGapPairPositive q ∧
      (∑ j, q.1 j = (N s : ℝ)) ∧ (∑ j, q.2 j = (N s : ℝ)))
    (h75 : ∀ t s, s ∈ I t → CyclicGapBregmanCouplingBound β (π t s) (H t s))
    (hH : Tendsto (fun t => (2 : ℝ≥0∞) * (∑' s, p t s * H t s) /
      ENNReal.ofReal (β * L t)) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun t => ∑ s ∈ I t, p t s *
      cyclicGapSymmetrize (π t s) {q | ∃ j ∈ cyclicGapEndBlock (n := N s) k, ε < |q.2 j - q.1 j|}) l (𝓝 0) := by
  exact tendsto_weighted_goodSector_block_probability_zero_of_bregmanCouplingBound
    N I p H π ν (fun _ s => cyclicGapEndBlock (n := N s) k) (2*k) hβ L hL hp
    (fun _ _ _ => cyclicGapEndBlock_card_le k) hN3 hN hfst hinvariant hrefSupport
    hsupport h75 hH hε

end
end SineBetaDLR
end
