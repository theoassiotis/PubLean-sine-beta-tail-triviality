module

public import SineBetaMom.PhaseEntranceMonotoneCompact
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace SineBetaMom

private theorem phaseEulerUniformLimit_of_le_start {P : PhaseModel} {β δ spectral a b t : ℝ}
    (hab : a ≤ b) (ht : t ≤ a) (x₀ : P.Sample → ℝ) (ω : P.Sample) :
    phaseEulerUniformLimit P β δ spectral a b x₀ t ω = x₀ ω := by
  have h (n : ℕ) : phaseEulerUniform P β δ spectral a b n x₀ t ω = x₀ ω := by
    unfold phaseEulerUniform phaseEulerInterpolated
    apply add_eq_left.mpr
    apply Finset.sum_eq_zero
    intro i _
    have hm := monotone_phaseEulerUniformGrid hab n (Nat.zero_le i)
    rw [phaseEulerUniformGrid_zero] at hm
    rw [phaseEulerClampedTime_of_le_left (ht.trans hm), phaseEulerStep_self]
  unfold phaseEulerUniformLimit
  simp only [h]
  exact tendsto_const_nhds.limUnder_eq

theorem measurable_phaseEntranceZeroStart_past {P : PhaseModel} (β δ spectral : ℝ)
    (n : ℕ) (t : ℝ) :
    @Measurable P.Sample ℝ (noisePast P t) _ (phaseEntranceZeroStart P β δ spectral n t) := by
  have hn : -(n : ℝ) ≤ n := by simp
  rcases le_total (-(n : ℝ)) t with ht | ht
  · exact measurable_phaseEulerUniformLimit_past hn measurable_const ht
  · have h : phaseEntranceZeroStart P β δ spectral n t = fun _ => 0 := by
      funext ω
      exact phaseEulerUniformLimit_of_le_start hn ht (fun _ => 0) ω
    rw [h]
    exact measurable_const

/-- The literal pointwise limit of the finite zero-start phase paths. -/
noncomputable def phaseEntranceLimit (P : PhaseModel) (β δ spectral : ℝ)
    (t : ℝ) (ω : P.Sample) : ℝ :=
  limUnder atTop (fun n => phaseEntranceZeroStart P β δ spectral n t ω)

theorem measurable_phaseEntranceLimit_past {P : PhaseModel} (β δ spectral t : ℝ) :
    @Measurable P.Sample ℝ (noisePast P t) _ (phaseEntranceLimit P β δ spectral t) := by
  let : MeasurableSpace P.Sample := noisePast P t
  exact (StronglyMeasurable.limUnder (l := atTop) fun n =>
    (measurable_phaseEntranceZeroStart_past (P := P) β δ spectral n t).stronglyMeasurable).measurable

private theorem exists_nat_mem_Icc_neg (t : ℝ) :
    ∃ R : ℕ, t ∈ Icc (-(R : ℝ)) (R : ℝ) := by
  obtain ⟨R,hR⟩ := exists_nat_ge |t|
  exact ⟨R, (neg_le_neg hR).trans (neg_abs_le _), (le_abs_self _).trans hR⟩

/-- The cofinal pointwise supremum exists simultaneously at every real time. -/
theorem ae_phaseEntranceLimit_tendsto_and_ciSup {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {β δ spectral : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    (hSpectral : 0 ≤ spectral) :
    ∀ᵐ ω ∂P.law, ∀ (R : ℕ) (t : ℝ), t ∈ Icc (-(R : ℝ)) (R : ℝ) →
      Tendsto (fun n => phaseEntranceZeroStart P β δ spectral n t ω) atTop
        (𝓝 (phaseEntranceLimit P β δ spectral t ω)) ∧
      phaseEntranceLimit P β δ spectral t ω = ⨆ n : ℕ,
        phaseEntranceZeroStart P β δ spectral (n+R) t ω := by
  filter_upwards [ae_phaseEntranceZeroStart_mono hNoise hβ.le hSpectral (δ := δ),
    ae_phaseEntranceZeroStart_bounded_on_compacts hNoise hβ hδ hSpectral] with ω hMono hBound R t ht
  let X (n : ℕ) := phaseEntranceZeroStart P β δ spectral n t ω
  have htR (n : ℕ) (hn : R ≤ n) : t ∈ Icc (-(n : ℝ)) (n : ℝ) := by
    have h : (R : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    exact ⟨(neg_le_neg h).trans ht.1,ht.2.trans h⟩
  let Y (n : ℕ) := X (n+R)
  have hY : Monotone Y := fun n m h =>
    hMono (n+R) (m+R) (Nat.add_le_add_right h R) t (htR (n+R) (Nat.le_add_left R n))
  obtain ⟨C,hC⟩ := hBound R
  have hCY : BddAbove (range Y) := ⟨C, by
    rintro _ ⟨n,rfl⟩
    exact (hC (n+R) (Nat.le_add_left R n) t ht).2⟩
  have hT₀ := tendsto_atTop_ciSup hY hCY
  have hT : Tendsto X atTop (𝓝 (⨆ n, Y n)) :=
    (tendsto_add_atTop_iff_nat R).mp hT₀
  have h : phaseEntranceLimit P β δ spectral t ω = ⨆ n, Y n := hT.limUnder_eq
  exact ⟨h ▸ hT,h⟩

theorem ae_phaseEntranceLimit_tendsto {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {β δ spectral : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    (hSpectral : 0 ≤ spectral) :
    ∀ᵐ ω ∂P.law, ∀ t : ℝ,
      Tendsto (fun n => phaseEntranceZeroStart P β δ spectral n t ω) atTop
        (𝓝 (phaseEntranceLimit P β δ spectral t ω)) := by
  filter_upwards [ae_phaseEntranceLimit_tendsto_and_ciSup hNoise hβ hδ hSpectral] with ω hω t
  obtain ⟨R,hR⟩ := exists_nat_mem_Icc_neg t
  exact (hω R t hR).1

/-- The pointwise limit already has the required zero entrance at
negative infinity. -/
theorem ae_phaseEntranceLimit_tendsto_zero {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {β δ spectral : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    (hSpectral : 0 ≤ spectral) :
    ∀ᵐ ω ∂P.law, Tendsto (fun t => phaseEntranceLimit P β δ spectral t ω) atBot (𝓝 0) := by
  filter_upwards [ae_phaseEntranceLimit_tendsto hNoise hβ hδ hSpectral,
    ae_phaseEntranceZeroStart_nonneg hNoise hβ.le hSpectral (δ := δ),
    ae_phaseEntranceZeroStart_uniformly_small_in_past hNoise hβ hδ hSpectral]
    with ω hT hNonneg hSmall
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k,hk⟩ := (hSmall (ε/2) (half_pos hε)).exists
  filter_upwards [eventually_le_atBot (-(k : ℝ))] with t ht
  obtain ⟨R,hR⟩ := exists_nat_mem_Icc_neg t
  have hA : ∀ᶠ n : ℕ in atTop, phaseEntranceZeroStart P β δ spectral n t ω ∈ Icc 0 (ε/2) := by
    filter_upwards [eventually_ge_atTop (max k R)] with n hn
    have hRn := (le_max_right k R).trans hn
    have hkn := (le_max_left k R).trans hn
    have hR' : (R : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hRn
    have ht₁ := (neg_le_neg hR').trans hR.1
    exact ⟨hNonneg n t ⟨ht₁,hR.2.trans hR'⟩, (hk n hkn t ⟨ht₁,ht⟩).le⟩
  have hB := isClosed_Icc.mem_of_tendsto (hT t) hA
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hB.1]
  exact hB.2.trans_lt (half_lt_self hε)

end SineBetaMom

end
