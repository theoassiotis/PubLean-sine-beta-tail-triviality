module

public import SineBetaDLR.MarkedConfigurationBorel
public import SineBetaDLR.VagueRootContinuity
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Classical ENNReal CompactlySupported BoundedContinuousFunction

namespace SineBetaDLR.Configuration
noncomputable section

local instance campbellRootVagueTopology : TopologicalSpace Configuration := vagueTopology

/-- Vague integration is continuous for a jointly continuous integrand whose
spatial support is contained in one fixed compact set. -/
theorem continuous_counting_integral_compact {G : Configuration × ℝ → ℝ}
    (hG : Continuous G) {K : Set ℝ} (hK : IsCompact K)
    (hS : ∀ γ x, x ∉ K → G (γ, x) = 0) :
    Continuous (fun γ : Configuration => ∫ x, G (γ, x) ∂γ.measure) := by
  have hi (γ η : Configuration) : Integrable (fun x => G (γ, x)) η.measure :=
    (hG.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hK (by
        intro x hx
        by_contra h
        exact hx (hS γ x h)))
  obtain ⟨c, hc1, hcS, _, hcRange⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    hK isOpen_univ (subset_univ K)
  have hcN (x : ℝ) : 0 ≤ c x := (hcRange x).1
  apply continuous_iff_continuousAt.mpr
  intro γ
  let M := ∫ x, c x ∂γ.measure
  have hM : 0 ≤ M := integral_nonneg hcN
  have hcontC := continuous_integral_test c c.continuous hcS
  have hcontG : Continuous (fun η : Configuration => ∫ x, G (γ, x) ∂η.measure) :=
    continuous_integral_test _ (hG.comp (continuous_const.prodMk continuous_id))
      (HasCompactSupport.of_support_subset_isCompact hK (by
        intro x hx
        by_contra h
        exact hx (hS γ x h)))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / (2 * (M + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδeq : δ * (M + 1) = ε / 2 := by dsimp [δ]; field_simp
  obtain ⟨U, hU, hUnif⟩ := hK.mem_uniformity_of_prod
    (f := fun η x => G (η, x)) (s := univ) hG.continuousOn (mem_univ γ)
    (Metric.dist_mem_uniformity hδ)
  have hUnear : ∀ᶠ η in 𝓝 γ, η ∈ U := by simpa using hU
  have hmass : ∀ᶠ η in 𝓝 γ, (∫ x, c x ∂η.measure) < M + 1 :=
    hcontC.continuousAt.eventually (Iio_mem_nhds (lt_add_one M))
  have hnear : ∀ᶠ η in 𝓝 γ,
      dist (∫ x, G (γ, x) ∂η.measure) (∫ x, G (γ, x) ∂γ.measure) < ε / 2 :=
    Metric.tendsto_nhds.mp hcontG.continuousAt (ε / 2) (by positivity)
  filter_upwards [hUnear, hmass, hnear] with η hη hηM hηG
  have hdiff (x : ℝ) : ‖G (η, x) - G (γ, x)‖ ≤ δ * c x := by
    by_cases hx : x ∈ K
    · have hcx : c x = 1 := hc1 hx
      rw [hcx, mul_one]
      have hu : dist (G (η, x)) (G (γ, x)) < δ := hUnif η hη x hx
      exact le_of_lt (by simpa only [Real.dist_eq, Real.norm_eq_abs] using hu)
    · rw [hS η x hx, hS γ x hx, sub_self, norm_zero]
      exact mul_nonneg hδ.le (hcN x)
  have hbound : ‖(∫ x, G (η, x) ∂η.measure) - (∫ x, G (γ, x) ∂η.measure)‖ ≤
      δ * (∫ x, c x ∂η.measure) := by
    rw [← integral_sub (hi η η) (hi γ η)]
    calc
      _ ≤ ∫ x, ‖G (η, x) - G (γ, x)‖ ∂η.measure := norm_integral_le_integral_norm _
      _ ≤ ∫ x, δ * c x ∂η.measure := integral_mono ((hi η η).sub (hi γ η)).norm
        ((c.continuous.integrable_of_hasCompactSupport hcS).const_mul δ) hdiff
      _ = _ := integral_const_mul _ _
  have hsmall := hbound.trans_lt ((mul_lt_mul_of_pos_left hηM hδ).trans_eq hδeq)
  have htri := dist_triangle (∫ x, G (η, x) ∂η.measure)
    (∫ x, G (γ, x) ∂η.measure) (∫ x, G (γ, x) ∂γ.measure)
  simp only [Real.dist_eq, Real.norm_eq_abs] at hsmall htri hηG ⊢
  linarith

private def markedToRooted (p : markedAtomLocus) : RootedConfiguration :=
  ⟨p.val, by
    have hp : 0 < p.val.1.measure {p.val.2} := p.property
    rw [p.val.1.measure_eq_count (measurableSet_singleton _) Bornology.isBounded_singleton] at hp
    exact_mod_cast hp⟩

theorem continuous_reducedRoot_marked :
    Continuous (fun p : markedAtomLocus => reducedRoot p.val) :=
  continuous_reducedRoot_rooted.comp
    (show Continuous markedToRooted from continuous_subtype_val.subtype_mk _)

/-- The compactly weighted reduced Campbell statistic. -/
def campbellRootObservable (χ : ℝ →C_c ℝ) (F : Configuration →ᵇ ℝ) (γ : Configuration) : ℝ :=
  ∫ x, χ x * F (reducedRoot (γ, x)) ∂γ.measure

private theorem exists_root_extension (F : Configuration →ᵇ ℝ) :
    ∃ g : (Configuration × ℝ) →ᵇ ℝ,
      ∀ γ, (fun x => g (γ, x)) =ᵐ[γ.measure] (fun x => F (reducedRoot (γ, x))) := by
  let f : markedAtomLocus →ᵇ ℝ :=
    F.compContinuous ⟨fun p => reducedRoot p.val, continuous_reducedRoot_marked⟩
  obtain ⟨g, _, hg⟩ := exists_markedAtomLocus_bounded_extension f
  refine ⟨g, fun γ => ?_⟩
  filter_upwards [γ.measure.support_mem_ae] with x hx
  have hp : (γ, x) ∈ markedAtomLocus :=
    lt_of_lt_of_le (by norm_num) (γ.one_le_measure_singleton_of_mem_support hx)
  have he := congrArg (fun h : markedAtomLocus →ᵇ ℝ => h ⟨(γ, x), hp⟩) hg
  exact he

theorem continuous_campbellRootObservable (χ : ℝ →C_c ℝ) (F : Configuration →ᵇ ℝ) :
    Continuous (campbellRootObservable χ F) := by
  obtain ⟨g, hg⟩ := exists_root_extension F
  have he (γ : Configuration) : campbellRootObservable χ F γ =
      ∫ x, χ x * g (γ, x) ∂γ.measure := by
    apply integral_congr_ae
    filter_upwards [hg γ] with x hx
    rw [hx]
  simp_rw [funext he]
  exact continuous_counting_integral_compact
    ((χ.continuous.comp continuous_snd).mul g.continuous) χ.hasCompactSupport
    (fun γ x hx => by
      change χ x * g (γ, x) = 0
      rw [image_eq_zero_of_notMem_tsupport hx, zero_mul])

theorem integrable_campbellRootIntegrand (χ : ℝ →C_c ℝ) (F : Configuration →ᵇ ℝ)
    (γ : Configuration) : Integrable (fun x => χ x * F (reducedRoot (γ, x))) γ.measure := by
  obtain ⟨g, hg⟩ := exists_root_extension F
  have hi : Integrable (fun x => χ x * g (γ, x)) γ.measure :=
    (χ.continuous.mul (g.continuous.comp (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
      (χ.hasCompactSupport.mul_right)
  apply hi.congr
  filter_upwards [hg γ] with x hx
  rw [hx]

/-- A deterministic local-count bound, for any bounded Borel set containing
the support of the root weight. -/
theorem norm_campbellRootObservable_le (χ : ℝ →C_c ℝ) (F : Configuration →ᵇ ℝ)
    (γ : Configuration) {S : Set ℝ} (hS : MeasurableSet S) (hB : Bornology.IsBounded S)
    (hχ : tsupport χ ⊆ S) :
    ‖campbellRootObservable χ F γ‖ ≤
      (‖χ.toBoundedContinuousFunction‖ * ‖F‖) * (γ.count S : ℝ) := by
  let ν := γ.measure.restrict S
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by
    rw [γ.measure_eq_count hS hB]
    exact ENNReal.natCast_ne_top _)
  have he : (∫ x, χ x * F (reducedRoot (γ, x)) ∂ν) = campbellRootObservable χ F γ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (hχ ht)), zero_mul])
  have hn := norm_integral_le_of_norm_le_const (μ := ν)
    (Eventually.of_forall (fun x => show ‖χ x * F (reducedRoot (γ, x))‖ ≤
        ‖χ.toBoundedContinuousFunction‖ * ‖F‖ from by
      rw [norm_mul]
      exact mul_le_mul (χ.toBoundedContinuousFunction.norm_coe_le_norm x)
        (F.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)))
  have hm : ν.real univ = (γ.count S : ℝ) := by
    rw [Measure.real_def, show ν univ = γ.measure S from Measure.restrict_apply_univ S,
      γ.measure_eq_count hS hB]
    simp
  rw [he, hm] at hn
  simpa only [mul_comm] using hn

theorem sq_campbellRootObservable_le (χ : ℝ →C_c ℝ) (F : Configuration →ᵇ ℝ)
    (γ : Configuration) {S : Set ℝ} (hS : MeasurableSet S) (hB : Bornology.IsBounded S)
    (hχ : tsupport χ ⊆ S) :
    (campbellRootObservable χ F γ) ^ 2 ≤
      (‖χ.toBoundedContinuousFunction‖ * ‖F‖) ^ 2 * (γ.count S : ℝ) ^ 2 := by
  have h := norm_campbellRootObservable_le χ F γ hS hB hχ
  have h' := sq_le_sq₀ (norm_nonneg (campbellRootObservable χ F γ))
    (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Nat.cast_nonneg _)) |>.mpr h
  simpa only [Real.norm_eq_abs, sq_abs, mul_pow] using h'

/-- One fixed symmetric box, depending only on the root weight, controls
the square for every configuration. -/
theorem exists_box_sq_campbellRootObservable_le (χ : ℝ →C_c ℝ)
    (F : Configuration →ᵇ ℝ) :
    ∃ n : ℕ, ∀ γ : Configuration,
      (campbellRootObservable χ F γ) ^ 2 ≤
        (‖χ.toBoundedContinuousFunction‖ * ‖F‖) ^ 2 *
          (γ.count (Icc (-(n : ℝ)) (n : ℝ)) : ℝ) ^ 2 := by
  obtain ⟨R, _, hR⟩ := χ.hasCompactSupport.isBounded.subset_closedBall_lt (0 : ℝ) (0 : ℝ)
  obtain ⟨n, hn⟩ := exists_nat_gt R
  refine ⟨n, fun γ => sq_campbellRootObservable_le χ F γ measurableSet_Icc
    (Metric.isBounded_Icc _ _) ?_⟩
  intro x hx
  have hnorm : ‖x‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hR hx
  exact abs_le.mp (by simpa only [Real.norm_eq_abs] using hnorm.trans hn.le)

theorem measurable_campbellRootObservable (χ : ℝ →C_c ℝ) (F : Configuration →ᵇ ℝ) :
    Measurable (campbellRootObservable χ F) :=
  (continuous_campbellRootObservable χ F).measurable

end
end SineBetaDLR.Configuration
end
