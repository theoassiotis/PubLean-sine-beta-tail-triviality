module

public import SineBetaDLR.ConfigurationBorel
public import SineBetaDLR.ReducedPalm
public import Mathlib.Topology.MetricSpace.ThickenedIndicator

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Classical ENNReal CompactlySupported

namespace SineBetaDLR.Configuration
noncomputable section

local instance instVagueTopologyRoots : TopologicalSpace Configuration := vagueTopology

private def localMajorant (K : Set ℝ) (x : ℝ) : ℝ :=
  (thickenedIndicator (show (0 : ℝ) < 1 by norm_num) K x : ℝ)

private theorem continuous_localMajorant (K : Set ℝ) : Continuous (localMajorant K) :=
  NNReal.continuous_coe.comp (thickenedIndicator (show (0 : ℝ) < 1 by norm_num) K).continuous

private theorem compactSupport_localMajorant {K : Set ℝ} (hK : IsCompact K) :
    HasCompactSupport (localMajorant K) := by
  apply HasCompactSupport.of_support_subset_isCompact (hK.cthickening (r := 1))
  intro x hx
  by_contra h
  apply hx
  simp only [localMajorant, NNReal.coe_eq_zero]
  exact thickenedIndicator_zero (by norm_num) _
    (fun h' => h (Metric.thickening_subset_cthickening 1 K h'))

private theorem shifted_compactSupport {f : ℝ → ℝ} (hc : HasCompactSupport f) (t : ℝ) :
    HasCompactSupport (fun x => f (x - t)) :=
  hc.comp_homeomorph (Homeomorph.subRight t)

/-- The compact test integral remains continuous when both the configuration
and the displacement of the test move. -/
theorem continuous_integral_shifted_test {f : ℝ → ℝ} (hf : Continuous f)
    (hc : HasCompactSupport f) :
    Continuous (fun p : Configuration × ℝ => ∫ x, f (x - p.2) ∂p.1.measure) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨R, _, hR⟩ := hc.isBounded.subset_closedBall_lt (0 : ℝ) (0 : ℝ)
  let K := Metric.closedBall (0 : ℝ) (R + ‖p.2‖ + 1)
  have hK : IsCompact K := isCompact_closedBall _ _
  let c := localMajorant K
  have hcC : Continuous c := continuous_localMajorant K
  have hcS : HasCompactSupport c := compactSupport_localMajorant hK
  have hcN (x : ℝ) : 0 ≤ c x := NNReal.coe_nonneg _
  have hc1 {x : ℝ} (hx : x ∈ K) : c x = 1 := by
    simp only [c, localMajorant, thickenedIndicator_one _ _ hx, NNReal.coe_one]
  have hz (t x : ℝ) (ht : ‖t - p.2‖ < 1) (hx : x ∉ K) : f (x - t) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hs
    have hnorm : ‖x - t‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hs
    have ht' : ‖t‖ < ‖p.2‖ + 1 := by
      have hn := norm_add_le (t - p.2) p.2
      rw [sub_add_cancel] at hn
      linarith
    apply hx
    change dist x 0 ≤ R + ‖p.2‖ + 1
    rw [dist_zero_right]
    have hn := norm_add_le (x - t) t
    rw [sub_add_cancel] at hn
    linarith
  let M := ∫ x, c x ∂p.1.measure
  have hM : 0 ≤ M := integral_nonneg hcN
  have hcontC : Continuous (fun q : Configuration × ℝ => ∫ x, c x ∂q.1.measure) :=
    (continuous_integral_test c hcC hcS).comp continuous_fst
  have hcontF : Continuous (fun q : Configuration × ℝ => ∫ x, f (x - p.2) ∂q.1.measure) :=
    (continuous_integral_test _ (hf.comp (continuous_id.sub continuous_const))
      (shifted_compactSupport hc p.2)).comp continuous_fst
  have hu : UniformContinuous f :=
    CompactlySupportedContinuousMapClass.uniformContinuous (⟨⟨f, hf⟩, hc⟩ : ℝ →C_c ℝ)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / (2 * (M + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδeq : δ * (M + 1) = ε / 2 := by dsimp [δ]; field_simp
  obtain ⟨d, hd, hdU⟩ := Metric.uniformContinuous_iff.mp hu δ hδ
  have hmass : ∀ᶠ q in 𝓝 p, (∫ x, c x ∂q.1.measure) < M + 1 :=
    hcontC.continuousAt.eventually (Iio_mem_nhds (lt_add_one M))
  have hnear : ∀ᶠ q in 𝓝 p,
      dist (∫ x, f (x - p.2) ∂q.1.measure) (∫ x, f (x - p.2) ∂p.1.measure) < ε / 2 :=
    Metric.tendsto_nhds.mp hcontF.continuousAt (ε / 2) (by positivity)
  have ht : ∀ᶠ q : Configuration × ℝ in 𝓝 p, ‖q.2 - p.2‖ < min 1 d :=
    ((continuous_snd.sub continuous_const).norm.continuousAt).eventually_lt_const (by
      change ‖p.2 - p.2‖ < min 1 d
      simpa using (lt_min (by norm_num : (0 : ℝ) < 1) hd))
  filter_upwards [hmass, hnear, ht] with q hqM hqF hqt
  have hdiff (x : ℝ) : ‖f (x - q.2) - f (x - p.2)‖ ≤ δ * c x := by
    by_cases hx : x ∈ K
    · rw [hc1 hx, mul_one]
      apply le_of_lt
      have hd' : dist (x - q.2) (x - p.2) < d := by
        rw [Real.dist_eq, show (x - q.2) - (x - p.2) = -(q.2 - p.2) by ring, abs_neg]
        simpa only [Real.norm_eq_abs] using (lt_min_iff.mp hqt).2
      simpa [Real.dist_eq, Real.norm_eq_abs] using hdU hd'
    · rw [hz q.2 x (lt_min_iff.mp hqt).1 hx, hz p.2 x (by simp) hx, sub_self, norm_zero]
      exact mul_nonneg hδ.le (hcN x)
  have hi (t : ℝ) : Integrable (fun x => f (x - t)) q.1.measure :=
    (hf.comp (continuous_id.sub continuous_const)).integrable_of_hasCompactSupport
      (shifted_compactSupport hc t)
  have hbound : ‖(∫ x, f (x - q.2) ∂q.1.measure) -
      (∫ x, f (x - p.2) ∂q.1.measure)‖ ≤ δ * (∫ x, c x ∂q.1.measure) := by
    rw [← integral_sub (hi q.2) (hi p.2)]
    calc
      _ ≤ ∫ x, ‖f (x - q.2) - f (x - p.2)‖ ∂q.1.measure := norm_integral_le_integral_norm _
      _ ≤ ∫ x, δ * c x ∂q.1.measure := integral_mono ((hi q.2).sub (hi p.2)).norm
        ((hcC.integrable_of_hasCompactSupport hcS).const_mul δ) hdiff
      _ = _ := integral_const_mul _ _
  have hsmall := hbound.trans_lt ((mul_lt_mul_of_pos_left hqM hδ).trans_eq hδeq)
  have htri := dist_triangle (∫ x, f (x - q.2) ∂q.1.measure)
    (∫ x, f (x - p.2) ∂q.1.measure) (∫ x, f (x - p.2) ∂p.1.measure)
  simp only [Real.dist_eq, Real.norm_eq_abs] at hsmall htri hqF ⊢
  linarith

                                                                         
theorem continuous_translate_joint : Continuous (fun p : Configuration × ℝ => p.1.translate p.2) := by
  apply continuous_iInf_rng.mpr
  intro f
  apply continuous_induced_rng.mpr
  have heq (p : Configuration × ℝ) :
      (∫ x, f.val x ∂(p.1.translate p.2).measure) = ∫ x, f.val (x - p.2) ∂p.1.measure :=
    integral_map (measurable_id.sub_const p.2).aemeasurable f.property.1.aestronglyMeasurable
  simp_rw [Function.comp_def, heq]
  exact continuous_integral_shifted_test f.property.1 f.property.2

/-- Roots carry an actual occurrence. The count is positive even when the
configuration has several occurrences at the same location. -/
abbrev RootedConfiguration :=
  {p : Configuration × ℝ // 0 < p.1.count {p.2}}

theorem count_singleton_pos_iff_one_le (γ : Configuration) (x : ℝ) :
    0 < γ.count {x} ↔ 1 ≤ γ.measure {x} := by
  rw [γ.measure_eq_count (measurableSet_singleton _) (Bornology.isBounded_singleton)]
  norm_cast

/-- Erasing an occurrence subtracts exactly its test value. -/
theorem integral_eraseAtom_of_atom {f : ℝ → ℝ} (hf : Continuous f)
    (hc : HasCompactSupport f) (γ : Configuration) {x : ℝ} (hx : 1 ≤ γ.measure {x}) :
    (∫ y, f y ∂(γ.eraseAtom x).measure) = (∫ y, f y ∂γ.measure) - f x := by
  have h := integral_add_measure (ν := Measure.dirac x)
    (hf.integrable_of_hasCompactSupport hc (μ := (γ.eraseAtom x).measure))
    (integrable_dirac (by simp))
  rw [γ.eraseAtom_measure_add_dirac hx, integral_dirac] at h
  linarith

/-- Deleting the marked occurrence is continuous on configurations with a
root, including at collisions and at roots of higher multiplicity. -/
theorem continuous_eraseAtom_rooted :
    Continuous (fun p : RootedConfiguration => p.val.1.eraseAtom p.val.2) := by
  apply continuous_iInf_rng.mpr
  intro f
  apply continuous_induced_rng.mpr
  have heq (p : RootedConfiguration) :
      (∫ y, f.val y ∂(p.val.1.eraseAtom p.val.2).measure) =
        (∫ y, f.val y ∂p.val.1.measure) - f.val p.val.2 :=
    integral_eraseAtom_of_atom f.property.1 f.property.2 _
      ((count_singleton_pos_iff_one_le _ _).mp p.property)
  simp_rw [Function.comp_def, heq]
  exact ((continuous_integral_test f.val f.property.1 f.property.2).comp
    continuous_subtype_val.fst).sub (f.property.1.comp continuous_subtype_val.snd)

/-- Recenter at the root and remove one occurrence. Both operations are
continuous in the vague topology on the genuine-root subtype. -/
theorem continuous_reducedRoot_rooted :
    Continuous (fun p : RootedConfiguration => reducedRoot p.val) :=
  continuous_translate_joint.comp (continuous_eraseAtom_rooted.prodMk
    continuous_subtype_val.snd)

/-- The continuous reduced-root operation has the exact test integral obtained
by translating and subtracting one Dirac mass at zero. -/
theorem integral_reducedRoot_rooted {f : ℝ → ℝ} (hf : Continuous f)
    (hc : HasCompactSupport f) (p : RootedConfiguration) :
    (∫ y, f y ∂(reducedRoot p.val).measure) =
      (∫ y, f (y - p.val.2) ∂p.val.1.measure) - f 0 := by
  change (∫ y, f y ∂((p.val.1.eraseAtom p.val.2).translate p.val.2).measure) = _
  rw [show (∫ y, f y ∂((p.val.1.eraseAtom p.val.2).translate p.val.2).measure) =
      ∫ y, f (y - p.val.2) ∂(p.val.1.eraseAtom p.val.2).measure from
    integral_map (measurable_id.sub_const p.val.2).aemeasurable hf.aestronglyMeasurable]
  rw [integral_eraseAtom_of_atom (f := fun y => f (y - p.val.2))
    (hf.comp (continuous_id.sub continuous_const)) (shifted_compactSupport hc p.val.2)
    p.val.1 ((count_singleton_pos_iff_one_le _ _).mp p.property), sub_self]

end
end SineBetaDLR.Configuration
end
