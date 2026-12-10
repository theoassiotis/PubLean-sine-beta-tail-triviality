module

public import CollisionNoncollision.RationalSkeletonSupermartingale
public import CollisionNoncollision.CompactContainment

/-! Quasi-everywhere supermartingales for the actual rational form skeleton. -/

@[expose] public section
namespace CollisionNoncollision
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
noncomputable section

theorem quasiEverywhere_rationalSkeleton_ae_avoid_capacity_null
    {μ : Law} (hcl : Closable μ) {N : Set Configuration} (hNcap : capacity μ N = 0)
    (K : ℚ≥0 → Kernel Configuration Configuration) [∀ q, IsMarkovKernel (K q)]
    (hCK : ∀ s t : ℚ≥0, K (s + t) = K t ∘ₖ K s) (h0 : K 0 = Kernel.id)
    (hGood : ∀ θ ∉ N, ∀ q : ℚ≥0, K q θ = properFormTransitionKernel hcl (rationalNNReal q) θ)
    {M : Set Configuration} (hM : MeasurableSet M) (hMcap : capacity μ M = 0) :
    QuasiEverywhere μ (fun θ => ∀ᵐ ω ∂rationalMarkovKernel K hCK θ, ∀ q : ℚ≥0, ω q ∉ M) := by
  have hNqe : QuasiEverywhere μ (fun θ => θ ∉ N) := by
    change capacity μ {θ | ¬ θ ∉ N} = 0
    have he : {θ | ¬ θ ∉ N} = N := by ext θ; simp
    rwa [he]
  have hMqe : QuasiEverywhere μ (fun θ => θ ∉ M) := by
    change capacity μ {θ | ¬ θ ∉ M} = 0
    have he : {θ | ¬ θ ∉ M} = M := by ext θ; simp
    rwa [he]
  have hM0 : (μ : Measure Configuration) M = 0 :=
    le_antisymm ((measure_le_capacity μ M).trans_eq hMcap) bot_le
  have hEach (q : ℚ≥0) : QuasiEverywhere μ
      (fun θ => ∀ᵐ ω ∂rationalMarkovKernel K hCK θ, ω q ∉ M) := by
    rcases eq_or_lt_of_le (show (0 : ℚ≥0) ≤ q from bot_le) with hq0 | hq
    · subst q
      exact hMqe.mono fun θ hθ => (rationalMarkovKernel_starts K hCK h0 θ).mono
        (fun ω hω => hω ▸ hθ)
    · refine (QuasiEverywhere.and hcl hNqe
        (quasiEverywhere_properFormTransitionKernel_apply_null hcl (rationalNNReal_pos hq) hM hM0)).mono ?_
      intro θ ⟨hθN, hθM⟩
      have hz : (rationalMarkovKernel K hCK θ) ((fun ω => ω q) ⁻¹' M) = 0 := by
        rw [← Measure.map_apply (measurable_pi_apply q) hM,
          rationalMarkovKernel_coordinate_law K hCK θ q, hGood θ hθN q]
        exact hθM
      exact ae_iff.mpr (by simpa only [not_not, Set.preimage] using hz)
  exact (QuasiEverywhere.forall_countable hcl hEach).mono fun _ hθ => ae_all_iff.mpr hθ

/-- A bounded nonnegative Borel excessive observable gives an actual
Mathlib supermartingale on the published pointwise rational CK skeleton. -/
theorem quasiEverywhere_discounted_rationalSkeleton_supermartingale
    {μ : Law} (hcl : Closable μ) {N : Set Configuration} (hN : MeasurableSet N)
    (hNcap : capacity μ N = 0)
    (K : ℚ≥0 → Kernel Configuration Configuration) [∀ q, IsMarkovKernel (K q)]
    (hCK : ∀ s t : ℚ≥0, K (s + t) = K t ∘ₖ K s) (h0 : K 0 = Kernel.id)
    (hGood : ∀ θ ∉ N, ∀ q : ℚ≥0, K q θ = properFormTransitionKernel hcl (rationalNNReal q) θ)
    (a : ℝ) {e : Configuration → ℝ} (hem : Measurable e) {C : ℝ}
    (he01 : ∀ θ, e θ ∈ Icc (0 : ℝ) C)
    (hEx : ∀ q : ℚ≥0, QuasiEverywhere μ (fun θ => Real.exp (-a * (q : ℝ)) *
      (∫ η, e η ∂properFormTransitionKernel hcl (rationalNNReal q) θ) ≤ e θ)) :
    QuasiEverywhere μ (fun θ => Supermartingale (discountedSkeletonObservable a e)
      (rationalSkeletonFiltration Configuration) (rationalMarkovKernel K hCK θ)) := by
  let M := {θ : Configuration | ¬ ∀ q : ℚ≥0, Real.exp (-a * (q : ℝ)) *
    (∫ η, e η ∂properFormTransitionKernel hcl (rationalNNReal q) θ) ≤ e θ}
  have hM : MeasurableSet M := by
    change MeasurableSet ({θ : Configuration | ∀ q : ℚ≥0, Real.exp (-a * (q : ℝ)) *
      (∫ η, e η ∂properFormTransitionKernel hcl (rationalNNReal q) θ) ≤ e θ}ᶜ)
    apply MeasurableSet.compl
    have he : {θ : Configuration | ∀ q : ℚ≥0, Real.exp (-a * (q : ℝ)) *
        (∫ η, e η ∂properFormTransitionKernel hcl (rationalNNReal q) θ) ≤ e θ} =
        ⋂ q : ℚ≥0, {θ | Real.exp (-a * (q : ℝ)) *
          (∫ η, e η ∂properFormTransitionKernel hcl (rationalNNReal q) θ) ≤ e θ} := by ext θ; simp
    rw [he]
    exact MeasurableSet.iInter fun q => measurableSet_le
      (measurable_const.mul hem.stronglyMeasurable.integral_kernel.measurable) hem
  have hMcap : capacity μ M = 0 := QuasiEverywhere.forall_countable hcl hEx
  have hAvoid := quasiEverywhere_rationalSkeleton_ae_avoid_capacity_null hcl hNcap K hCK h0 hGood
    (hN.union hM) (capacity_union_eq_zero hcl hNcap hMcap)
  refine hAvoid.mono fun θ hθ => supermartingale_discounted_rationalSkeleton_of_ae_excessive
    K hCK h0 θ a hem he01 (fun r s => ?_)
  filter_upwards [hθ] with ω hω
  have hNotN : ω r ∉ N := fun hh => hω r (Or.inl hh)
  have hNotM : ω r ∉ M := fun hh => hω r (Or.inr hh)
  have hAll : ∀ q : ℚ≥0, Real.exp (-a * (q : ℝ)) *
      (∫ η, e η ∂properFormTransitionKernel hcl (rationalNNReal q) (ω r)) ≤ e (ω r) :=
    not_not.mp hNotM
  rw [hGood (ω r) hNotN s]
  exact hAll s

end
end CollisionNoncollision
end
