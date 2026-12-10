module

public import SineBetaMom.PhaseEulerUniform
public import SineBetaMom.PhaseEulerMaximal
import SineBetaMom.BrownianNoiseExistenceGrid
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace SineBetaMom

private theorem uniform_observation_maximal_le {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P) (β δ spectral : ℝ)
    {a b : ℝ} (hab : a ≤ b) {x₀ : P.Sample → ℝ}
    (hx₀ : @Measurable P.Sample ℝ (noisePast P a) _ x₀)
    {K : ℝ} (hSlope : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      |phaseEulerSpectral β spectral t - phaseEulerSpectral β spectral s| ≤ K * (t-s))
    {n r k : ℕ} (hn : 0 < n) (hr : 0 < r) (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    let V (m : ℕ) := phaseEulerUniform P β δ spectral a b m x₀
    let obs := phaseEulerUniformGrid a b (n*r*k)
    let L := b-a
    let A := 4 * (δ^2 * L + 2)
    let e := 2 * ((K + |δ|)^2 * L + 4) * (L / (n : ℝ))
    P.law {ω | ∃ j ≤ n*r*k, ε ≤ |V (n*r) (obs j) ω - V n (obs j) ω|} ≤
      ENNReal.ofReal ((δ^2 * L + 2) * L * (2 * e * Real.exp (A * L))) / ENNReal.ofReal ((ε/2)^2) := by
  let T (m : ℕ) := phaseEulerUniformGrid a b m
  let τ := T (n*r)
  let σ := T n
  let ν := T (n*r*k)
  let X := phaseEulerGrid P β δ spectral τ x₀
  let Y := phaseEulerGrid P β δ spectral σ x₀
  let U (i : ℕ) := X (i/k)
  let V (i : ℕ) := Y ((i/k)/r)
  let W (m : ℕ) := phaseEulerUniform P β δ spectral a b m x₀
  let L := b-a
  let A := 4 * (δ^2 * L + 2)
  let e := 2 * ((K + |δ|)^2 * L + 4) * (L / (n : ℝ))
  have hτ : Monotone τ := monotone_phaseEulerUniformGrid hab (n*r)
  have hν : Monotone ν := monotone_phaseEulerUniformGrid hab (n*r*k)
  have hσ : Monotone σ := monotone_phaseEulerUniformGrid hab n
  have hτRef : (fun i => ν (i*k)) = τ :=
    funext (phaseEulerUniformGrid_refine a b hk)
  have hσRef : (fun i => τ (i*r)) = σ :=
    funext (phaseEulerUniformGrid_refine a b hr)
  have hσRef' : (fun i => ν (i*(r*k))) = σ := by
    change (fun i => T (n*r*k) (i*(r*k))) = _
    simp only [Nat.mul_assoc]
    exact funext (phaseEulerUniformGrid_refine a b (Nat.mul_pos hr hk))
  have hτ0 : τ 0 = a := phaseEulerUniformGrid_zero a b _
  have hτ1 : τ (n*r) = b := phaseEulerUniformGrid_last a b (Nat.mul_pos hn hr)
  have hν0 : ν 0 = a := phaseEulerUniformGrid_zero a b _
  have hν1 : ν (n*r*k) = b := phaseEulerUniformGrid_last a b (Nat.mul_pos (Nat.mul_pos hn hr) hk)
  have hx : @Measurable P.Sample ℝ (noisePast P (τ 0)) _ x₀ := by rw [hτ0]; exact hx₀
  have hτPast (i : ℕ) : τ (i/k) ≤ ν i := by
    rw [← hτRef]
    exact hν (Nat.div_mul_le_self _ _)
  obtain ⟨hY, hUV⟩ := phaseEuler_refined_frozen_adapted_and_memLp hNoise hτ r hx
    (β := β) (δ := δ) (spectral := spectral)
  rw [hσRef] at hY hUV
  have hUm (i : ℕ) : @Measurable P.Sample ℝ (noisePast P (ν i)) _ (U i) :=
    (measurable_phaseEulerGrid_past hτ hx (i/k)).mono (monotone_noisePast P (hτPast i)) le_rfl
  have hVm (i : ℕ) : @Measurable P.Sample ℝ (noisePast P (ν i)) _ (V i) :=
    (hY (i/k)).mono (monotone_noisePast P (hτPast i)) le_rfl
  have hLp (i : ℕ) : MemLp (fun ω => U i ω - V i ω) 2 P.law := hUV (i/k)
  have hSlope' : ∀ s ∈ Icc (τ 0) (τ (n*r)), ∀ t ∈ Icc (τ 0) (τ (n*r)), s ≤ t →
      |phaseEulerSpectral β spectral t - phaseEulerSpectral β spectral s| ≤ K * (t-s) := by
    rw [hτ0,hτ1]
    exact hSlope
  have hMesh (i : ℕ) (_ : i < n) : τ ((i+1)*r) - τ (i*r) ≤ L/(n : ℝ) := by
    change phaseEulerUniformGrid a b (n*r) ((i+1)*r) -
      phaseEulerUniformGrid a b (n*r) (i*r) ≤ _
    rw [phaseEulerUniformGrid_refine a b hr, phaseEulerUniformGrid_refine a b hr,
      phaseEulerUniformGrid_step]
  have hη : 0 ≤ L/(n : ℝ) := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg _)
  have hLocal := (phaseEuler_refinement_grid_bounds hNoise hτ hr n hx hη hSlope' hMesh
    (δ := δ)).2
  rw [hσRef, hτ0, hτ1] at hLocal
  have hBound (i : ℕ) (hi : i < n*r*k) : (∫ ω, (U i ω - V i ω)^2 ∂P.law) ≤
      2 * e * Real.exp (A * L) :=
    hLocal (i/k) ((Nat.div_lt_iff_lt_mul hk).mpr hi)
  have hEq (j : ℕ) (hj : j ≤ n*r*k) (ω : P.Sample) :
      W (n*r) (ν j) ω - W n (ν j) ω =
      ∑ i ∈ Finset.range j,
        (phaseEulerStep P β δ spectral (ν i) (ν (i+1)) (U i ω) ω -
          phaseEulerStep P β δ spectral (ν i) (ν (i+1)) (V i ω) ω) := by
    have hFine := phaseEulerInterpolated_eq_refined_prefix hν hk hj x₀ ω
      (β := β) (δ := δ) (spectral := spectral)
    have hj' : j ≤ n*(r*k) := by simpa only [← Nat.mul_assoc] using hj
    have hCoarse := phaseEulerInterpolated_eq_refined_prefix hν (Nat.mul_pos hr hk) hj' x₀ ω
      (β := β) (δ := δ) (spectral := spectral)
    rw [hτRef] at hFine
    rw [hσRef'] at hCoarse
    have hF' : W (n*r) (ν j) ω = _ := hFine
    have hY' : W n (ν j) ω = _ := hCoarse
    rw [hF', hY', add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have he : i / (r*k) = i / k / r := by rw [Nat.div_div_eq_div_mul, Nat.mul_comm]
    rw [he]
  have hEvent : {ω | ∃ j ≤ n*r*k, ε ≤ |W (n*r) (ν j) ω - W n (ν j) ω|} =
      {ω | ∃ j ≤ n*r*k, ε ≤ |∑ i ∈ Finset.range j,
        (phaseEulerStep P β δ spectral (ν i) (ν (i+1)) (U i ω) ω -
          phaseEulerStep P β δ spectral (ν i) (ν (i+1)) (V i ω) ω)|} := by
    ext ω
    constructor <;> rintro ⟨j,hj,hω⟩
    · exact ⟨j,hj,hEq j hj ω ▸ hω⟩
    · exact ⟨j,hj,(hEq j hj ω).symm ▸ hω⟩
  dsimp only
  change P.law {ω | ∃ j ≤ n*r*k, ε ≤ |W (n*r) (ν j) ω - W n (ν j) ω|} ≤ _
  rw [hEvent]
  refine (measure_phaseEulerFrozenPrefix_maximal_le hNoise hν (n*r*k) hUm hVm hLp hε
    (β := β) (δ := δ) (spectral := spectral)).trans ?_
  rw [hν0, hν1]
  apply ENNReal.div_le_div _ le_rfl
  apply ENNReal.ofReal_le_ofReal
  have hSL : (∑ i ∈ Finset.range (n*r*k), (ν (i+1) - ν i)) = L := by
    rw [Finset.sum_range_sub, hν0, hν1]
  have hL : 0 ≤ L := sub_nonneg.mpr hab
  calc
    _ ≤ (δ^2 * L + 2) * ∑ i ∈ Finset.range (n*r*k), (ν (i+1) - ν i) *
        (2 * e * Real.exp (A * L)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
        (hBound i (Finset.mem_range.mp hi)) (sub_nonneg.mpr (hν (Nat.le_succ i)))) (by positivity)
    _ = _ := by rw [← Finset.sum_mul, hSL]; ring

private theorem tendsto_uniformGrid_dyadic_approx {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b) :
    ∃ j : ℕ → ℕ, (∀ k, j k ≤ 32^k) ∧
      Tendsto (fun k => phaseEulerUniformGrid a b (32^k) (j k)) atTop (𝓝 t) := by
  let L := b-a
  have hL : 0 < L := sub_pos.mpr hab
  let u := ((t-a) / L).toNNReal
  have hu : (u : ℝ) = (t-a)/L := Real.coe_toNNReal _ (div_nonneg (sub_nonneg.mpr ht.1) hL.le)
  have hu1 : (u : ℝ) ≤ 1 := by
    rw [hu, div_le_one hL]
    exact sub_le_sub_right ht.2 _
  let j (k : ℕ) := brownianGridIndex k u
  have hj (k : ℕ) : j k ≤ 32^k := by
    have hj' : (j k : ℝ) ≤ (u : ℝ) * (32 : ℝ)^k := Nat.floor_le (by positivity)
    have h := hj'.trans (mul_le_mul_of_nonneg_right hu1 (show 0 ≤ (32 : ℝ)^k by positivity))
    rw [one_mul] at h
    exact_mod_cast h
  have hEq (k : ℕ) : phaseEulerUniformGrid a b (32^k) (j k) =
      a + L * (brownianGridApprox k u : ℝ) := by
    simp [phaseEulerUniformGrid, brownianGridApprox, brownianGridPoint, j, L, div_eq_mul_inv]
    ring
  have hT : Tendsto (fun k => (brownianGridApprox k u : ℝ)) atTop (𝓝 (u : ℝ)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hI : Tendsto (fun k : ℕ => ((32 : ℝ)^k)⁻¹) atTop (𝓝 0) := by
      simp only [← inv_pow]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    filter_upwards [hI.eventually_lt_const hε] with k hk
    rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr
      (brownianGridApprox_le k u)))]
    exact (brownianGridApprox_sub_lt k u).trans hk
  refine ⟨j, hj, ?_⟩
  have h : a + L * (u : ℝ) = t := by rw [hu]; field_simp; ring
  simp_rw [hEq]
  have hTc : Tendsto (fun k => a + L * (brownianGridApprox k u : ℝ)) atTop
      (𝓝 (a + L * (u : ℝ))) := tendsto_const_nhds.add (tendsto_const_nhds.mul hT)
  rwa [h] at hTc

/-- A uniform-in-time probability bound for the interpolants on nested
uniform partitions. The same finite maximal inequality is applied on
denser observation grids without changing either interpolant. -/
theorem exists_measure_phaseEulerUniform_refinement_maximal_le {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P)
    (β δ spectral : ℝ) {a b : ℝ} (hab : a < b) {x₀ : P.Sample → ℝ}
    (hx₀ : @Measurable P.Sample ℝ (noisePast P a) _ x₀) :
    ∃ C ≥ 0, ∀ {n r : ℕ}, 0 < n → 0 < r → ∀ {ε : ℝ}, 0 < ε →
      P.law {ω | ∃ t ∈ Icc a b, ε < |phaseEulerUniform P β δ spectral a b (n*r) x₀ t ω -
        phaseEulerUniform P β δ spectral a b n x₀ t ω|} ≤
        ENNReal.ofReal (C / (n : ℝ)) / ENNReal.ofReal ((ε/2)^2) := by
  obtain ⟨K, _, hSlope⟩ := exists_phaseEulerSpectral_bound hab.le (β := β) (spectral := spectral)
  let L := b-a
  let A := 4 * (δ^2 * L + 2)
  let C := (δ^2 * L + 2) * L * (2 * (2 * ((K + |δ|)^2 * L + 4) * L) * Real.exp (A * L))
  have hL : 0 ≤ L := sub_nonneg.mpr hab.le
  have hC : 0 ≤ C := by dsimp only [C, A]; positivity
  refine ⟨C, hC, fun {n r} hn hr {ε} hε => ?_⟩
  let V (m : ℕ) := phaseEulerUniform P β δ spectral a b m x₀
  let M (k : ℕ) := n*r*32^k
  let τ (k : ℕ) := phaseEulerUniformGrid a b (M k)
  let D (t : ℝ) (ω : P.Sample) := V (n*r) t ω - V n t ω
  let E (k : ℕ) := {ω | ∃ j ≤ M k, ε ≤ |D (τ k j) ω|}
  have hm (k : ℕ) : 0 < M k := Nat.mul_pos (Nat.mul_pos hn hr) (by positivity)
  have hE (k : ℕ) : P.law (E k) ≤ ENNReal.ofReal (C / (n : ℝ)) / ENNReal.ofReal ((ε/2)^2) := by
    have h := uniform_observation_maximal_le hNoise β δ spectral hab.le hx₀ hSlope hn hr
      (show 0 < (32 : ℕ)^k by positivity) hε
    refine h.trans_eq ?_
    congr 2
    simp only [C, div_eq_mul_inv]
    ring
  have hMono : Monotone E := by
    apply monotone_nat_of_le_succ
    intro k ω hω
    obtain ⟨j,hj,hjω⟩ := hω
    have hNext : M (k+1) = M k * 32 := by simp only [M, pow_succ, Nat.mul_assoc]
    refine ⟨j*32, by rw [hNext]; exact Nat.mul_le_mul_right _ hj, ?_⟩
    have hTime : τ (k+1) (j*32) = τ k j := by
      change phaseEulerUniformGrid a b (M (k+1)) _ = _
      rw [hNext]
      exact phaseEulerUniformGrid_refine a b (by decide : 0 < (32 : ℕ)) j
    rw [hTime]
    exact hjω
  have hCont : ∀ᵐ ω ∂P.law, Continuous (fun t => D t ω) := by
    filter_upwards [hNoise.2.1] with ω hω
    exact (continuous_phaseEulerInterpolated _ _ x₀ ω hω.1).sub
      (continuous_phaseEulerInterpolated _ _ x₀ ω hω.1)
  have hSub : ∀ᵐ ω ∂P.law,
      ω ∈ {ω | ∃ t ∈ Icc a b, ε < |D t ω|} → ω ∈ ⋃ k, E k := by
    filter_upwards [hCont] with ω hω hη
    obtain ⟨t,ht,hSep⟩ := hη
    obtain ⟨j,hj,hJ⟩ := tendsto_uniformGrid_dyadic_approx hab ht
    have hTime (k : ℕ) : τ k (j k*(n*r)) = phaseEulerUniformGrid a b (32^k) (j k) := by
      change phaseEulerUniformGrid a b (n*r*32^k) _ = _
      rw [Nat.mul_comm (n*r) (32^k)]
      exact phaseEulerUniformGrid_refine a b (Nat.mul_pos hn hr) (j k)
    have hT : Tendsto (fun k => |D (τ k (j k*(n*r))) ω|) atTop (𝓝 |D t ω|) := by
      simp_rw [hTime]
      exact (hω.abs.continuousAt.tendsto.comp hJ)
    obtain ⟨k,hk⟩ := (hT.eventually_const_lt hSep).exists
    refine mem_iUnion.mpr ⟨k, j k*(n*r), ?_, hk.le⟩
    exact (Nat.mul_le_mul_right _ (hj k)).trans_eq (Nat.mul_comm _ _)
  exact (measure_mono_ae hSub).trans (by rw [hMono.measure_iUnion]; exact iSup_le hE)

private theorem phaseEuler_geometric_probability_bound (C : ℝ) (n : ℕ) :
    ENNReal.ofReal (C / (32 : ℝ)^n) / ENNReal.ofReal (((1 / 2 : ℝ)^n / 2)^2) =
      ENNReal.ofReal (4*C) * (8⁻¹ : ℝ≥0∞)^n := by
  rw [← ENNReal.ofReal_div_of_pos (by positivity)]
  have hD : (((1 / 2 : ℝ)^n / 2)^2) = (((4 : ℝ)^n)⁻¹) / 4 := by
    rw [div_pow, pow_right_comm (1 / 2 : ℝ) n 2, ← inv_pow]
    norm_num
  have h : (C / (32 : ℝ)^n) / (((1 / 2 : ℝ)^n / 2)^2) =
      (4*C) * ((8 : ℝ)⁻¹)^n := by
    rw [hD, inv_pow, show (32 : ℝ) = 8*4 by norm_num, mul_pow]
    field_simp
  rw [h, ENNReal.ofReal_mul' (by positivity), ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (8 : ℝ))]
  norm_num

private theorem tendstoUniformlyOn_limUnder_geometric {F : ℕ → ℝ → ℝ} {S : Set ℝ}
    {N : ℕ} (h : ∀ n ≥ N, ∀ t ∈ S, |F (n+1) t - F n t| ≤ (1 / 2 : ℝ)^n) :
    TendstoUniformlyOn F (fun t => limUnder atTop fun n => F n t) atTop S := by
  have hShift (k : ℕ) (hk : N ≤ k) (t : ℝ) (ht : t ∈ S) (n : ℕ) :
      dist ((fun i => F (i+k) t) n) ((fun i => F (i+k) t) (n+1)) ≤
        (1 / 2 : ℝ)^k * (1 / 2 : ℝ)^n := by
    change dist (F (n+k) t) (F (n+1+k) t) ≤ _
    rw [show n+1+k = n+k+1 by omega]
    rw [dist_comm, Real.dist_eq, ← pow_add, Nat.add_comm k n]
    exact h (n+k) (hk.trans (Nat.le_add_left _ _)) t ht
  have hT (t : ℝ) (ht : t ∈ S) :
      Tendsto (fun n => F n t) atTop (𝓝 (limUnder atTop fun n => F n t)) := by
    have hC := cauchySeq_of_le_geometric _ _ (by norm_num : (1 / 2 : ℝ) < 1) (hShift N le_rfl t ht)
    have hL := (tendsto_add_atTop_iff_nat (f := fun n => F n t) N).mp hC.tendsto_limUnder
    rw [hL.limUnder_eq]
    exact hL
  have hBound (k : ℕ) (hk : N ≤ k) (t : ℝ) (ht : t ∈ S) :
      dist (F k t) (limUnder atTop fun n => F n t) ≤ 2 * (1 / 2 : ℝ)^k := by
    have hl := dist_le_of_le_geometric_of_tendsto₀ (1 / 2 : ℝ) ((1 / 2 : ℝ)^k) (by norm_num)
      (hShift k hk t ht) ((hT t ht).comp (tendsto_add_atTop_nat k))
    convert hl using 1
    · simp only [zero_add]
    · ring
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hDecay : Tendsto (fun n : ℕ => 2 * (1 / 2 : ℝ)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul <|
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
  filter_upwards [eventually_ge_atTop N, hDecay.eventually_lt_const hε] with n hn hSmall t ht
  rw [dist_comm]
  exact (hBound n hn t ht).trans_lt hSmall

/-- The pathwise limit along powers of 32 of the uniform phase Euler
interpolants. The preceding maximal estimate controls this limit on the
whole compact time interval. -/
noncomputable def phaseEulerUniformLimit (P : PhaseModel) (β δ spectral a b : ℝ)
    (x₀ : P.Sample → ℝ) (t : ℝ) (ω : P.Sample) : ℝ :=
  limUnder atTop fun n => phaseEulerUniform P β δ spectral a b (32^n) x₀ t ω

theorem measurable_phaseEulerUniformLimit_past {P : PhaseModel} {β δ spectral a b : ℝ}
    (hab : a ≤ b) {x₀ : P.Sample → ℝ} (hx₀ : @Measurable P.Sample ℝ (noisePast P a) _ x₀)
    {t : ℝ} (ht : a ≤ t) :
    @Measurable P.Sample ℝ (noisePast P t) _ (phaseEulerUniformLimit P β δ spectral a b x₀ t) := by
  let : MeasurableSpace P.Sample := noisePast P t
  exact (StronglyMeasurable.limUnder (l := atTop) fun n =>
    (measurable_phaseEulerUniform_past hab hx₀ (32^n) ht).stronglyMeasurable).measurable

@[simp] theorem phaseEulerUniformLimit_start {P : PhaseModel} {β δ spectral a b : ℝ}
    (hab : a ≤ b) (x₀ : P.Sample → ℝ) (ω : P.Sample) :
    phaseEulerUniformLimit P β δ spectral a b x₀ a ω = x₀ ω := by
  unfold phaseEulerUniformLimit
  simp only [phaseEulerUniform_start hab]
  exact tendsto_const_nhds.limUnder_eq

theorem ae_phaseEulerUniformLimit_uniformly {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) (β δ spectral : ℝ) {a b : ℝ} (hab : a < b)
    {x₀ : P.Sample → ℝ} (hx₀ : @Measurable P.Sample ℝ (noisePast P a) _ x₀) :
    ∀ᵐ ω ∂P.law,
      TendstoUniformlyOn (fun n t => phaseEulerUniform P β δ spectral a b (32^n) x₀ t ω)
        (fun t => phaseEulerUniformLimit P β δ spectral a b x₀ t ω) atTop (Icc a b) := by
  obtain ⟨C, hC, hBound⟩ := exists_measure_phaseEulerUniform_refinement_maximal_le
    hNoise β δ spectral hab hx₀
  let V (n : ℕ) := phaseEulerUniform P β δ spectral a b (32^n) x₀
  let E (n : ℕ) := {ω | ∃ t ∈ Icc a b, (1 / 2 : ℝ)^n < |V (n+1) t ω - V n t ω|}
  have hE (n : ℕ) : P.law (E n) ≤ ENNReal.ofReal (4*C) * (2⁻¹ : ℝ≥0∞)^n := by
    have h := hBound (n := 32^n) (r := 32) (by positivity) (by decide)
      (ε := (1 / 2 : ℝ)^n) (by positivity)
    simp only [← pow_succ] at h
    refine h.trans ?_
    push_cast
    rw [phaseEuler_geometric_probability_bound]
    exact mul_le_mul_right (pow_le_pow_left'
      (show (8⁻¹ : ℝ≥0∞) ≤ 2⁻¹ from ENNReal.inv_le_inv.mpr (by norm_num)) _) _
  have hEs : (∑' n, ENNReal.ofReal (4*C) * (2⁻¹ : ℝ≥0∞)^n) ≠ ∞ := by
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num)
  have hS : (∑' n, P.law (E n)) ≠ ∞ := ne_top_of_le_ne_top hEs (ENNReal.tsum_le_tsum hE)
  filter_upwards [ae_eventually_notMem hS] with ω hω
  obtain ⟨N,hN⟩ := eventually_atTop.mp hω
  exact tendstoUniformlyOn_limUnder_geometric (N := N) fun n hn t ht =>
    le_of_not_gt fun h => hN n hn ⟨t,ht,h⟩

theorem ae_continuousOn_phaseEulerUniformLimit {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) (β δ spectral : ℝ) {a b : ℝ} (hab : a < b)
    {x₀ : P.Sample → ℝ} (hx₀ : @Measurable P.Sample ℝ (noisePast P a) _ x₀) :
    ∀ᵐ ω ∂P.law, ContinuousOn (fun t => phaseEulerUniformLimit P β δ spectral a b x₀ t ω) (Icc a b) := by
  filter_upwards [ae_phaseEulerUniformLimit_uniformly hNoise β δ spectral hab hx₀, hNoise.2.1]
    with ω hω hNoiseω
  refine hω.continuousOn (Eventually.of_forall fun n => ?_).frequently
  unfold phaseEulerUniform
  exact (continuous_phaseEulerInterpolated _ _ x₀ ω hNoiseω.1).continuousOn

theorem phaseEulerUniformLimit_L2_at {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) (β δ spectral : ℝ) {a b : ℝ} (hab : a < b)
    {x₀ : P.Sample → ℝ} (hx₀ : @Measurable P.Sample ℝ (noisePast P a) _ x₀)
    {t : ℝ} (ht : t ∈ Icc a b) :
    let X := phaseEulerUniformLimit P β δ spectral a b x₀
    MemLp (fun ω => X t ω - x₀ ω) 2 P.law ∧
      Tendsto (fun n : ℕ => eLpNorm
        (fun ω => phaseEulerUniform P β δ spectral a b n x₀ t ω - X t ω) 2 P.law)
        atTop (𝓝 0) := by
  let X := phaseEulerUniformLimit P β δ spectral a b x₀
  let V (n : ℕ) := phaseEulerUniform P β δ spectral a b n x₀
  obtain ⟨y, hyM, hyL, hyT⟩ := exists_phaseEulerUniform_L2_limit_at
    hNoise β δ spectral hab.le hx₀ ht
  have hMeas (n : ℕ) : AEStronglyMeasurable (V n t) P.law :=
    ((measurable_phaseEulerUniform_past hab.le hx₀ n ht.1).mono
      (noisePast_le_space hNoise t) le_rfl).aestronglyMeasurable
  have hAE : ∀ᵐ ω ∂P.law, Tendsto (fun n => V (32^n) t ω) atTop (𝓝 (X t ω)) := by
    filter_upwards [ae_phaseEulerUniformLimit_uniformly hNoise β δ spectral hab hx₀] with ω hω
    exact hω.tendsto_at ht
  have hXprob := tendstoInMeasure_of_tendsto_ae (fun n => hMeas (32^n)) hAE
  have hyProb : TendstoInMeasure P.law (fun n => V n t) atTop y :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hyT
  have hPow : Tendsto (fun n : ℕ => (32 : ℕ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hyP := hyProb.comp hPow
  have hEq : X t =ᵐ[P.law] y := tendstoInMeasure_ae_unique hXprob hyP
  refine ⟨MemLp.ae_eq (hEq.symm.sub EventuallyEq.rfl) hyL, ?_⟩
  refine hyT.congr fun n => ?_
  apply eLpNorm_congr_ae
  exact EventuallyEq.rfl.sub hEq.symm

/-- The L² error of the continuous Euler limit is uniform in time and
of order one over the number of cells. -/
theorem exists_integral_phaseEulerUniformLimit_error_sq_bound {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) (β δ spectral : ℝ) {a b : ℝ} (hab : a < b)
    {x₀ : P.Sample → ℝ} (hx₀ : @Measurable P.Sample ℝ (noisePast P a) _ x₀) :
    ∃ C ≥ 0, ∀ {n : ℕ}, 0 < n → ∀ {t : ℝ}, t ∈ Icc a b →
      (∫ ω, (phaseEulerUniform P β δ spectral a b n x₀ t ω -
        phaseEulerUniformLimit P β δ spectral a b x₀ t ω)^2 ∂P.law) ≤ C * (n : ℝ)⁻¹ := by
  obtain ⟨C, hC, hBound⟩ := exists_integral_phaseEulerUniform_difference_sq_bound
    hNoise β δ spectral hab.le hx₀
  refine ⟨C, hC, fun {n} hn {t} ht => ?_⟩
  let U (m : ℕ) (ω : P.Sample) := phaseEulerUniform P β δ spectral a b m x₀ t ω - x₀ ω
  let U₀ (ω : P.Sample) := phaseEulerUniformLimit P β δ spectral a b x₀ t ω - x₀ ω
  have hU (m : ℕ) : MemLp (U m) 2 P.law :=
    phaseEulerUniform_sub_initial_memLp hNoise hab.le hx₀ m t
  obtain ⟨hU₀, hErr⟩ := phaseEulerUniformLimit_L2_at hNoise β δ spectral hab hx₀ ht
  change MemLp U₀ 2 P.law at hU₀
  have hNorm (m : ℕ) : eLpNorm (U m - U₀) 2 P.law =
      eLpNorm (fun ω => phaseEulerUniform P β δ spectral a b m x₀ t ω -
        phaseEulerUniformLimit P β δ spectral a b x₀ t ω) 2 P.law := by
    congr 1
    funext ω
    simp only [Pi.sub_apply, U, U₀, sub_sub_sub_cancel_right]
  have hT : Tendsto (fun m => (hU m).toLp (U m)) atTop (𝓝 (hU₀.toLp U₀)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' U hU U₀ hU₀).mpr <|
      hErr.congr fun m => (hNorm m).symm
  have hTl := ((tendsto_const_nhds (x := (hU n).toLp (U n))).sub hT).norm.pow 2
  have hSq (m : ℕ) : ‖(hU n).toLp (U n) - (hU m).toLp (U m)‖^2 =
      ∫ ω, (phaseEulerUniform P β δ spectral a b n x₀ t ω -
        phaseEulerUniform P β δ spectral a b m x₀ t ω)^2 ∂P.law := by
    rw [← MemLp.toLp_sub (hU n) (hU m), sq_norm_toLp_real]
    apply integral_congr_ae
    exact Eventually.of_forall fun ω => by simp only [Pi.sub_apply, U, sub_sub_sub_cancel_right]
  have hSq₀ : ‖(hU n).toLp (U n) - hU₀.toLp U₀‖^2 =
      ∫ ω, (phaseEulerUniform P β δ spectral a b n x₀ t ω -
        phaseEulerUniformLimit P β δ spectral a b x₀ t ω)^2 ∂P.law := by
    rw [← MemLp.toLp_sub (hU n) hU₀, sq_norm_toLp_real]
    apply integral_congr_ae
    exact Eventually.of_forall fun ω => by simp only [Pi.sub_apply, U, U₀, sub_sub_sub_cancel_right]
  simp only [hSq, hSq₀] at hTl
  have hInv : Tendsto (fun m : ℕ => (m : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hLim : Tendsto (fun m : ℕ => C * ((n : ℝ)⁻¹ + (m : ℝ)⁻¹)) atTop (𝓝 (C*(n : ℝ)⁻¹)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := C)).mul
      ((tendsto_const_nhds (x := (n : ℝ)⁻¹)).add hInv)
  exact le_of_tendsto_of_tendsto hTl hLim
    ((eventually_gt_atTop (0 : ℕ)).mono fun m hm => hBound hn hm ht)

end SineBetaMom

end
