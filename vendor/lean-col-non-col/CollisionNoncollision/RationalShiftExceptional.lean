module

public import CollisionNoncollision.RationalMarkovShift
public import CollisionNoncollision.RationalStateLimits

/-! At positive rational restart times every stationary sample-almost-sure
event holds from capacity-quasi-every starting configuration. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

noncomputable section

theorem quasiEverywhere_rationalShift_ae_of_mixed_ae {μ : Law} (hcl : Closable μ)
    {N : Set Configuration} (hNcap : capacity μ N = 0)
    (K : ℚ≥0 → Kernel Configuration Configuration) [∀ q, IsMarkovKernel (K q)]
    (hCK : ∀ r s : ℚ≥0, K (r + s) = K s ∘ₖ K r)
    (hGood : ∀ θ ∉ N, ∀ q : ℚ≥0, K q θ = properFormTransitionKernel hcl (rationalNNReal q) θ)
    {p : (ℚ≥0 → Configuration) → Prop}
    (hp : ∀ᵐ ω ∂((μ : Measure Configuration).bind (rationalMarkovKernel K hCK)), p ω) :
    QuasiEverywhere μ (fun θ => ∀ᵐ ω ∂rationalMarkovKernel K hCK θ,
      ∀ r : ℚ≥0, 0 < r → p (rationalMarkovShift r ω)) := by
  let L := rationalMarkovKernel K hCK
  obtain ⟨B, hBsub, hBm, hBzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hp)
  let C : Set Configuration := {θ | L θ B ≠ 0}
  have hCm : MeasurableSet C := (measurableSet_eq_fun (L.measurable_coe hBm) measurable_const).compl
  have hCzero : (μ : Measure Configuration) C = 0 := by
    rw [Measure.bind_apply hBm L.aemeasurable] at hBzero
    exact ae_iff.mp ((lintegral_eq_zero_iff (L.measurable_coe hBm)).mp hBzero)
  have hQN : QuasiEverywhere μ (fun θ => θ ∉ N) := by
    simpa only [QuasiEverywhere, not_not, ofPred_mem_eq] using hNcap
  have hEach (r : ℚ≥0) :
      QuasiEverywhere μ (fun θ => ∀ᵐ ω ∂L θ, 0 < r → p (rationalMarkovShift r ω)) := by
    by_cases hr : 0 < r
    · refine (QuasiEverywhere.and hcl hQN
        (quasiEverywhere_properFormTransitionKernel_apply_null hcl (rationalNNReal_pos hr) hCm hCzero)).mono ?_
      rintro θ ⟨hθ, hθ0⟩
      have hKC : K r θ C = 0 := by rwa [hGood θ hθ r]
      have hB : ((L θ).map (rationalMarkovShift r)) B = 0 := by
        rw [rationalMarkovKernel_shift_law K hCK r θ, Measure.bind_apply hBm L.aemeasurable]
        apply (lintegral_eq_zero_iff (L.measurable_coe hBm)).mpr
        exact ae_iff.mpr hKC
      have hAvoid : ∀ᵐ ω ∂L θ, rationalMarkovShift r ω ∉ B := by
        apply ae_iff.mpr
        rw [Measure.map_apply (measurable_rationalMarkovShift r) hBm] at hB
        simpa only [not_not, Set.preimage] using hB
      exact hAvoid.mono fun ω hω _ => not_not.mp (fun hh => hω (hBsub hh))
    · exact (show QuasiEverywhere μ (fun _ => True) from by simp [QuasiEverywhere]).mono
        fun _ _ => Eventually.of_forall fun _ h => (hr h).elim
  exact (QuasiEverywhere.forall_countable hcl hEach).mono fun _ h =>
    (ae_all_iff.mpr h : ∀ᵐ ω ∂L _, ∀ r : ℚ≥0, 0 < r → p (rationalMarkovShift r ω))

theorem rational_hasNoJumps_of_positive_shifts {E : Type*} [TopologicalSpace E]
    {ω : ℚ≥0 → E} (hω : ∀ r : ℚ≥0, 0 < r → RationalHasNoJumps (rationalMarkovShift r ω)) :
    RationalHasNoJumps ω := by
  intro t ht x y hx hy
  obtain ⟨r, hr0, hrt⟩ := exists_rat_btwn ht
  let rPos : ℚ≥0 := ⟨r, by exact_mod_cast hr0.le⟩
  have hrtPos : 0 < t - (rPos : ℝ) := sub_pos.mpr hrt
  have hrPos : 0 < rPos := by exact_mod_cast hr0
  have hPlus : Continuous (fun s : ℝ => (rPos : ℝ) + s) := continuous_const.add continuous_id
  have hEq : (rPos : ℝ) + (t - (rPos : ℝ)) = t := by ring
  have hLeft : Tendsto (fun q : ℚ≥0 => rPos + q) (rationalLeft (t - (rPos : ℝ))) (rationalLeft t) := by
    apply tendsto_comap_iff.mpr
    simp only [Function.comp_def, rationalRealClock, NNRat.cast_add]
    have hClock : Tendsto rationalRealClock (rationalLeft (t - (rPos : ℝ))) (𝓝 (t - (rPos : ℝ))) :=
      tendsto_comap.mono_right nhdsWithin_le_nhds
    have h := (hPlus.tendsto (t - (rPos : ℝ))).comp hClock
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa only [Function.comp_def, rationalRealClock, hEq] using h, ?_⟩
    filter_upwards [(tendsto_comap (f := rationalRealClock)).eventually (self_mem_nhdsWithin : Iio (t - (rPos : ℝ)) ∈ 𝓝[<] (t - (rPos : ℝ)))]
      with q hq
    change (rPos : ℝ) + (q : ℝ) < t
    change (q : ℝ) < t - (rPos : ℝ) at hq
    linarith
  have hRight : Tendsto (fun q : ℚ≥0 => rPos + q) (rationalRight (t - (rPos : ℝ))) (rationalRight t) := by
    apply tendsto_comap_iff.mpr
    simp only [Function.comp_def, rationalRealClock, NNRat.cast_add]
    have hClock : Tendsto rationalRealClock (rationalRight (t - (rPos : ℝ))) (𝓝 (t - (rPos : ℝ))) :=
      tendsto_comap.mono_right nhdsWithin_le_nhds
    have h := (hPlus.tendsto (t - (rPos : ℝ))).comp hClock
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa only [Function.comp_def, rationalRealClock, hEq] using h, ?_⟩
    filter_upwards [(tendsto_comap (f := rationalRealClock)).eventually (self_mem_nhdsWithin : Ioi (t - (rPos : ℝ)) ∈ 𝓝[>] (t - (rPos : ℝ)))]
      with q hq
    change t < (rPos : ℝ) + (q : ℝ)
    change t - (rPos : ℝ) < (q : ℝ) at hq
    linarith
  exact hω rPos hrPos _ hrtPos x y (hx.comp hLeft) (hy.comp hRight)

end

end CollisionNoncollision

end
