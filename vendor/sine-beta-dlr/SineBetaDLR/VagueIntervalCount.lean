module

public import SineBetaDLR.ConfigurationVague
public import Mathlib.Topology.UrysohnsLemma

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaDLR.Configuration

noncomputable section

local instance instVagueTopologyVagueIntervalCount : TopologicalSpace Configuration := Configuration.vagueTopology

/-- A location of zero mass has a neighborhood of zero mass, since the
configuration is locally finite and integer-valued. -/
theorem exists_ball_measure_zero_of_singleton_zero (γ : Configuration) {x : ℝ}
    (hx : γ.measure {x} = 0) :
    ∃ r : ℝ, 0 < r ∧ γ.measure (Metric.ball x r) = 0 := by
  have hn : x ∉ γ.measure.support := fun h => by
    have h' := γ.one_le_measure_singleton_of_mem_support h
    simp [hx] at h'
  rw [Measure.mem_support_iff_forall] at hn
  push Not at hn
  obtain ⟨S, hS, hZ⟩ := hn
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hS
  exact ⟨r, hr, measure_mono_null hsub (nonpos_iff_eq_zero.mp hZ)⟩

private theorem indicator_one_integral_eq_count (γ : Configuration) {S : Set ℝ}
    (hS : MeasurableSet S) (hB : Bornology.IsBounded S) :
    (∫ x, S.indicator (fun _ => (1 : ℝ)) x ∂γ.measure) = (γ.count S : ℝ) := by
  change (∫ x, S.indicator (1 : ℝ → ℝ) x ∂γ.measure) = _
  rw [integral_indicator_one hS, Measure.real, γ.measure_eq_count hS hB, ENNReal.toReal_natCast]

private theorem integrable_indicator_one_of_bounded (γ : Configuration) {S : Set ℝ}
    (hS : MeasurableSet S) (hB : Bornology.IsBounded S) :
    Integrable (S.indicator (fun _ => (1 : ℝ))) γ.measure := by
  rw [integrable_indicator_iff hS]
  have : IsFiniteMeasure (γ.measure.restrict S) := by
    constructor
    rw [Measure.restrict_apply_univ, γ.measure_eq_count hS hB]
    exact ENNReal.natCast_lt_top _
  exact integrable_const _

/-- Compact interval counts are continuous at configurations with no endpoint
atoms. The two compactly supported tests agree with the exact count there. -/
theorem tendsto_count_Icc_toReal {ι : Type*} {l : Filter ι} {γ : Configuration}
    {γs : ι → Configuration} (h : Tendsto γs l (𝓝 γ)) {a b : ℝ}
    (ha : γ.measure {a} = 0) (hb : γ.measure {b} = 0) :
    Tendsto (fun i => (γs i).count (Icc a b) : ι → ℝ) l (𝓝 (γ.count (Icc a b) : ℝ)) := by
  obtain ⟨r, hr, hγr⟩ := γ.exists_ball_measure_zero_of_singleton_zero ha
  obtain ⟨s, hs, hγs⟩ := γ.exists_ball_measure_zero_of_singleton_zero hb
  let d := min r s / 2
  have hd : 0 < d := half_pos (lt_min hr hs)
  have hdr : d < r := (half_lt_self (lt_min hr hs)).trans_le (min_le_left _ _)
  have hds : d < s := (half_lt_self (lt_min hr hs)).trans_le (min_le_right _ _)
  let A := Icc a b
  let I := Icc (a+d) (b-d)
  let O := Ioo (a-d) (b+d)
  have hIO : I ⊆ Ioo a b := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hAO : A ⊆ O := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨f, hfi, hfc, hfs, hfb⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    isCompact_Icc isOpen_Ioo hIO
  obtain ⟨g, hga, hgc, hgs, hgb⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    isCompact_Icc isOpen_Ioo hAO
  let e := A.indicator (fun _ => (1 : ℝ))
  have he (ξ : Configuration) : Integrable e ξ.measure :=
    integrable_indicator_one_of_bounded ξ measurableSet_Icc (Metric.isBounded_Icc _ _)
  have hInt (ξ : Configuration) : (∫ x, e x ∂ξ.measure) = (ξ.count A : ℝ) :=
    indicator_one_integral_eq_count ξ measurableSet_Icc (Metric.isBounded_Icc _ _)
  have he₁ {x : ℝ} (hx : x ∈ A) : e x = 1 := by simp only [e, indicator_of_mem hx]
  have he₀ {x : ℝ} (hx : x ∉ A) : e x = 0 := by simp only [e, indicator_of_notMem hx]
  have hf x : f x ≤ e x := by
    by_cases hx : x ∈ A
    · exact (hfb x).2.trans_eq (he₁ hx).symm
    · rw [show f x = 0 from image_eq_zero_of_notMem_tsupport (fun h => hx
        (Ioo_subset_Icc_self (hfs h))), he₀ hx]
  have hg x : e x ≤ g x := by
    by_cases hx : x ∈ A
    · have hg₁ : g x = 1 := by simpa using hga hx
      rw [he₁ hx, hg₁]
    · rw [he₀ hx]
      exact (hgb x).1
  have hNull : ∀ᵐ x ∂γ.measure, x ∉ Metric.ball a r ∪ Metric.ball b s := by
    exact ae_iff.mpr (by
      simpa only [not_not, ofPred_mem_eq] using measure_union_null hγr hγs)
  have hLowerEq : (fun x => f x) =ᵐ[γ.measure] e := by
    filter_upwards [hNull] with x hx
    by_cases hxa : x ∈ A
    · have hi : x ∈ I := by
        have hxa' : a ≤ x ∧ x ≤ b := hxa
        refine ⟨?_, ?_⟩
        · by_contra! hh
          exact hx (Or.inl (show x ∈ Metric.ball a r by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxa'.1)]
            linarith))
        · by_contra! hh
          exact hx (Or.inr (show x ∈ Metric.ball b s by
            rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxa'.2)]
            linarith))
      have hf₁ : f x = 1 := by simpa using hfi hi
      rw [hf₁, he₁ hxa]
    · rw [show f x = 0 from image_eq_zero_of_notMem_tsupport (fun hh => hxa
        (Ioo_subset_Icc_self (hfs hh))), he₀ hxa]
  have hUpperEq : (fun x => g x) =ᵐ[γ.measure] e := by
    filter_upwards [hNull] with x hx
    by_cases hxa : x ∈ A
    · have hg₁ : g x = 1 := by simpa using hga hxa
      rw [hg₁, he₁ hxa]
    · have hxo : x ∉ O := by
        intro ho
        have hx' : x < a ∨ b < x := by
          by_cases hax : a ≤ x
          · exact Or.inr (lt_of_not_ge fun hxb => hxa ⟨hax, hxb⟩)
          · exact Or.inl (lt_of_not_ge hax)
        rcases hx' with hxa | hxb
        · exact hx (Or.inl (show x ∈ Metric.ball a r by
            rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxa.le)]
            linarith [ho.1]))
        · exact hx (Or.inr (show x ∈ Metric.ball b s by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxb.le)]
            linarith [ho.2]))
      rw [show g x = 0 from image_eq_zero_of_notMem_tsupport (fun hh => hxo (hgs hh)),
        he₀ hxa]
  have hft := (continuous_integral_test f f.continuous hfc).continuousAt.tendsto.comp h
  have hgt := (continuous_integral_test g g.continuous hgc).continuousAt.tendsto.comp h
  rw [integral_congr_ae hLowerEq, hInt] at hft
  rw [integral_congr_ae hUpperEq, hInt] at hgt
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hft hgt (fun i => ?_) (fun i => ?_)
  · rw [← hInt]
    exact integral_mono (f.continuous.integrable_of_hasCompactSupport hfc) (he _) hf
  · rw [← hInt]
    exact integral_mono (he _) (g.continuous.integrable_of_hasCompactSupport hgc) hg

/-- The natural count itself is eventually constant at a vague limit with
zero endpoint masses. -/
theorem eventually_count_Icc_eq {ι : Type*} {l : Filter ι} {γ : Configuration}
    {γs : ι → Configuration} (h : Tendsto γs l (𝓝 γ)) {a b : ℝ}
    (ha : γ.measure {a} = 0) (hb : γ.measure {b} = 0) :
    ∀ᶠ i in l, (γs i).count (Icc a b) = γ.count (Icc a b) := by
  let n := γ.count (Icc a b)
  have hR := tendsto_count_Icc_toReal h ha hb
  have hl : (n : ℝ) - 1 < (n : ℝ) := by linarith
  have hu : (n : ℝ) < (n : ℝ) + 1 := by linarith
  filter_upwards [hR.eventually (eventually_gt_nhds hl), hR.eventually (eventually_lt_nhds hu)]
    with i hl' hu'
  let k := (γs i).count (Icc a b)
  change k = n
  have h₁ : n < k+1 := by exact_mod_cast (show (n : ℝ) < (k : ℝ) + 1 from by
    change (n : ℝ) - 1 < (k : ℝ) at hl'
    linarith)
  have h₂ : k < n+1 := by exact_mod_cast hu'
  omega

private theorem exists_common_interval_probe {ι : Type*} {l : Filter ι} {γ : Configuration}
    {γs : ι → Configuration} (h : Tendsto γs l (𝓝 γ)) {a b : ℝ}
    (ha : γ.measure {a} = 0) (hb : γ.measure {b} = 0) :
    ∃ χ : C(ℝ, ℝ),
      (fun x => χ x) =ᵐ[γ.measure] (Icc a b).indicator (1 : ℝ → ℝ) ∧
      ∀ᶠ i in l, (fun x => χ x) =ᵐ[(γs i).measure] (Icc a b).indicator (1 : ℝ → ℝ) := by
  obtain ⟨r, hr, hγr⟩ := γ.exists_ball_measure_zero_of_singleton_zero ha
  obtain ⟨s, hs, hγs⟩ := γ.exists_ball_measure_zero_of_singleton_zero hb
  let d := min r s / 2
  have hd : 0 < d := half_pos (lt_min hr hs)
  have hdr : d < r := (half_lt_self (lt_min hr hs)).trans_le (min_le_left _ _)
  have hds : d < s := (half_lt_self (lt_min hr hs)).trans_le (min_le_right _ _)
  let A := Icc (a-d) (a+d)
  let B := Icc (b-d) (b+d)
  have hA : γ.measure A = 0 := measure_mono_null (fun x hx => by
    have hax : a - d ≤ x ∧ x ≤ a + d := hx
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hax.1], by linarith [hax.2]⟩) hγr
  have hB : γ.measure B = 0 := measure_mono_null (fun x hx => by
    have hbx : b - d ≤ x ∧ x ≤ b + d := hx
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hbx.1], by linarith [hbx.2]⟩) hγs
  have hSub {x : ℝ} (hx : x ∈ A) : γ.measure {x} = 0 :=
    measure_mono_null (singleton_subset_iff.mpr hx) hA
  have hSub' {x : ℝ} (hx : x ∈ B) : γ.measure {x} = 0 :=
    measure_mono_null (singleton_subset_iff.mpr hx) hB
  have ha₁ : a-d ∈ A := left_mem_Icc.mpr (by linarith)
  have ha₂ : a+d ∈ A := right_mem_Icc.mpr (by linarith)
  have hb₁ : b-d ∈ B := left_mem_Icc.mpr (by linarith)
  have hb₂ : b+d ∈ B := right_mem_Icc.mpr (by linarith)
  have hAev := eventually_count_Icc_eq h (hSub ha₁) (hSub ha₂)
  have hBev := eventually_count_Icc_eq h (hSub' hb₁) (hSub' hb₂)
  have hAEv : ∀ᶠ i in l, (γs i).measure A = 0 := by
    filter_upwards [hAev] with i hi
    change (γs i).count A = γ.count A at hi
    rw [(γs i).measure_eq_count measurableSet_Icc (Metric.isBounded_Icc _ _), hi,
      ← γ.measure_eq_count measurableSet_Icc (Metric.isBounded_Icc _ _), hA]
  have hBEv : ∀ᶠ i in l, (γs i).measure B = 0 := by
    filter_upwards [hBev] with i hi
    change (γs i).count B = γ.count B at hi
    rw [(γs i).measure_eq_count measurableSet_Icc (Metric.isBounded_Icc _ _), hi,
      ← γ.measure_eq_count measurableSet_Icc (Metric.isBounded_Icc _ _), hB]
  have hS : Icc (a+d) (b-d) ⊆ Ioo a b := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨χ, hOne, _, hSupp, _⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen isCompact_Icc isOpen_Ioo hS
  have he (ζ : Configuration) (hζA : ζ.measure A = 0) (hζB : ζ.measure B = 0) :
      (fun x => χ x) =ᵐ[ζ.measure] (Icc a b).indicator (1 : ℝ → ℝ) := by
    have hNull : ∀ᵐ x ∂ζ.measure, x ∉ A ∪ B := ae_iff.mpr (by
      simpa only [not_not, ofPred_mem_eq] using measure_union_null hζA hζB)
    filter_upwards [hNull] with x hx
    by_cases hm : x ∈ Icc a b
    · have hi : x ∈ Icc (a+d) (b-d) := by
        constructor
        · by_contra! hbad
          exact hx (Or.inl ⟨by linarith [hm.1], hbad.le⟩)
        · by_contra! hbad
          exact hx (Or.inr ⟨hbad.le, by linarith [hm.2]⟩)
      simpa only [indicator_of_mem hm] using hOne hi
    · rw [indicator_of_notMem hm]
      exact image_eq_zero_of_notMem_tsupport (fun hχ => hm (Ioo_subset_Icc_self (hSupp hχ)))
  refine ⟨χ, he γ hA hB, ?_⟩
  filter_upwards [hAEv, hBEv] with i hi hj
  exact he (γs i) hi hj

/-- Restriction to a closed interval preserves vague convergence at endpoints
of zero mass. -/
theorem tendsto_restrict_Icc {ι : Type*} {l : Filter ι} {γ : Configuration}
    {γs : ι → Configuration} (h : Tendsto γs l (𝓝 γ)) {a b : ℝ}
    (ha : γ.measure {a} = 0) (hb : γ.measure {b} = 0) :
    Tendsto (fun i => (γs i).restrict (Icc a b) measurableSet_Icc) l
      (𝓝 (γ.restrict (Icc a b) measurableSet_Icc)) := by
  obtain ⟨χ, hχ, hχe⟩ := exists_common_interval_probe h ha hb
  simp only [nhds_iInf, tendsto_iInf, nhds_induced, tendsto_comap_iff]
  rintro ⟨f, hf, hs⟩
  have hc : Continuous (fun x => χ x * f x) := χ.continuous.mul hf
  have hcS : HasCompactSupport (fun x => χ x * f x) := hs.mul_left (f := (χ : ℝ → ℝ))
  have hg := (continuous_integral_test _ hc hcS).continuousAt.tendsto.comp h
  have he (ζ : Configuration)
      (hζ : (fun x => χ x) =ᵐ[ζ.measure] (Icc a b).indicator (1 : ℝ → ℝ)) :
      (∫ x, χ x * f x ∂ζ.measure) = ∫ x, f x ∂(ζ.restrict (Icc a b) measurableSet_Icc).measure := by
    change (∫ x, χ x * f x ∂ζ.measure) = ∫ x in Icc a b, f x ∂ζ.measure
    rw [← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards [hζ] with x hx
    rw [hx]
    by_cases hz : x ∈ Icc a b <;> simp [hz]
  rw [he γ hχ] at hg
  apply hg.congr'
  filter_upwards [hχe] with i hi
  exact he (γs i) hi

/-- Restriction to the exterior of a closed interval also preserves vague
convergence at endpoints of zero mass. -/
theorem tendsto_restrict_compl_Icc {ι : Type*} {l : Filter ι} {γ : Configuration}
    {γs : ι → Configuration} (h : Tendsto γs l (𝓝 γ)) {a b : ℝ}
    (ha : γ.measure {a} = 0) (hb : γ.measure {b} = 0) :
    Tendsto (fun i => (γs i).restrict (Icc a b)ᶜ measurableSet_Icc.compl) l
      (𝓝 (γ.restrict (Icc a b)ᶜ measurableSet_Icc.compl)) := by
  have hIn := tendsto_restrict_Icc h ha hb
  simp only [nhds_iInf, tendsto_iInf, nhds_induced, tendsto_comap_iff]
  rintro ⟨f, hf, hs⟩
  let g := fun ζ : Configuration => ∫ x, f x ∂ζ.measure
  have hg : Continuous g := continuous_integral_test f hf hs
  have he (ζ : Configuration) :
      g (ζ.restrict (Icc a b)ᶜ measurableSet_Icc.compl) =
        g ζ - g (ζ.restrict (Icc a b) measurableSet_Icc) := by
    have h₀ := hf.integrable_of_hasCompactSupport (μ := ζ.measure) hs
    have hh := integral_add_measure (h₀.restrict (s := Icc a b))
      (h₀.restrict (s := (Icc a b)ᶜ))
    rw [Measure.restrict_add_restrict_compl measurableSet_Icc] at hh
    change g ζ = g (ζ.restrict (Icc a b) measurableSet_Icc) +
      g (ζ.restrict (Icc a b)ᶜ measurableSet_Icc.compl) at hh
    linarith
  change Tendsto (fun i => g ((γs i).restrict (Icc a b)ᶜ measurableSet_Icc.compl)) l
    (𝓝 (g (γ.restrict (Icc a b)ᶜ measurableSet_Icc.compl)))
  simp_rw [he]
  exact (hg.continuousAt.tendsto.comp h).sub (hg.continuousAt.tendsto.comp hIn)

end

end SineBetaDLR.Configuration

end
