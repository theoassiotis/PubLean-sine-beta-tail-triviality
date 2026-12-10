module

public import SineBetaDLR.VagueIntervalCount
public import SineBetaDLR.VagueCompactFamily
public import SineBetaDLR.DLRUniformMove

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace SineBetaDLR

noncomputable section

local instance instVagueLocalDLRCutoff : TopologicalSpace Configuration := Configuration.vagueTopology

private theorem exists_common_endpoint_gap {ι : Type*} {l : Filter ι} {γ : Configuration}
    {γs : ι → Configuration} (h : Tendsto γs l (𝓝 γ)) {a : ℝ}
    (ha : γ.measure {a} = 0) :
    ∃ d : ℝ, 0 < d ∧ γ.measure (Icc (a-d) (a+d)) = 0 ∧
      ∀ᶠ i in l, (γs i).measure (Icc (a-d) (a+d)) = 0 := by
  obtain ⟨r, hr, hZ⟩ := γ.exists_ball_measure_zero_of_singleton_zero ha
  let d := r/2
  have hd : 0 < d := half_pos hr
  let s := Icc (a-d) (a+d)
  have hsub : s ⊆ Metric.ball a r := by
    intro x hx
    have hx' : a-d ≤ x ∧ x ≤ a+d := hx
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    dsimp [d] at hx'
    exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
  have hz : γ.measure s = 0 := measure_mono_null hsub hZ
  have hPoint {x : ℝ} (hx : x ∈ s) : γ.measure {x} = 0 :=
    measure_mono_null (singleton_subset_iff.mpr hx) hz
  have h₁ : a-d ∈ s := left_mem_Icc.mpr (by linarith)
  have h₂ : a+d ∈ s := right_mem_Icc.mpr (by linarith)
  refine ⟨d, hd, hz, ?_⟩
  filter_upwards [Configuration.eventually_count_Icc_eq h (hPoint h₁) (hPoint h₂)] with i hi
  change (γs i).count s = γ.count s at hi
  rw [(γs i).measure_eq_count measurableSet_Icc (Metric.isBounded_Icc _ _), hi,
    ← γ.measure_eq_count measurableSet_Icc (Metric.isBounded_Icc _ _), hz]

private def clippedExteriorRow (d : ℝ) (p : ℝ × ℝ) : ℝ :=
  -Real.log (max d |p.1-p.2|) + Real.log (max d |p.2|)

private theorem continuous_clippedExteriorRow {d : ℝ} (hd : 0 < d) :
    Continuous (clippedExteriorRow d) :=
  ((continuous_const.max (continuous_fst.sub continuous_snd).abs).log
    (fun _ => (hd.trans_le (le_max_left _ _)).ne')).neg.add
      ((continuous_const.max continuous_snd.abs).log
        (fun _ => (hd.trans_le (le_max_left _ _)).ne'))

/-- A fixed cutoff of the origin-anchored exterior row is continuous,
uniformly over the compact resampling window, at configurations that give
zero mass to the four endpoints. -/
theorem tendstoUniformlyOn_dlrAnchoredCutoffRow_of_vague
    {ι : Type*} {l : Filter ι} {γ : Configuration} {γs : ι → Configuration}
    (h : Tendsto γs l (𝓝 γ)) (Λ : Window) {a b : ℝ} (hΛ : Λ.carrier = Icc a b)
    (ha₀ : a ≤ 0) (hb₀ : 0 ≤ b) (p : ℕ) (ha : γ.measure {a} = 0)
    (hb : γ.measure {b} = 0) (hpa : γ.measure {-(p : ℝ)/2} = 0)
    (hpb : γ.measure {(p : ℝ)/2} = 0) :
    TendstoUniformlyOn (fun i => dlrAnchoredCutoffRow Λ (γs i) p)
      (dlrAnchoredCutoffRow Λ γ p) l Λ.carrier := by
  let C := cutoff p
  let D := C \ Λ.carrier
  have hC : MeasurableSet C := measurableSet_Icc
  have hD : MeasurableSet D := hC.diff Λ.measurable
  have hK : IsCompact Λ.carrier := hΛ ▸ isCompact_Icc
  let restrictD (ζ : Configuration) := ζ.restrict D hD
  have hCvg : Tendsto (fun i => (γs i).restrict C hC) l (𝓝 (γ.restrict C hC)) :=
    Configuration.tendsto_restrict_Icc h hpa hpb
  have hca : (γ.restrict C hC).measure {a} = 0 := by
    change (γ.measure.restrict C) {a} = 0
    rw [Measure.restrict_apply (measurableSet_singleton _)]
    exact measure_mono_null inter_subset_left ha
  have hcb : (γ.restrict C hC).measure {b} = 0 := by
    change (γ.measure.restrict C) {b} = 0
    rw [Measure.restrict_apply (measurableSet_singleton _)]
    exact measure_mono_null inter_subset_left hb
  have hcD : Tendsto (fun i => restrictD (γs i)) l (𝓝 (restrictD γ)) := by
    have h' := Configuration.tendsto_restrict_compl_Icc hCvg hca hcb
    have he (ζ : Configuration) :
        (ζ.restrict C hC).restrict (Icc a b)ᶜ measurableSet_Icc.compl = restrictD ζ := by
      apply Configuration.ext_measure
      change (ζ.measure.restrict C).restrict (Icc a b)ᶜ = ζ.measure.restrict D
      rw [Measure.restrict_restrict measurableSet_Icc.compl]
      congr 1
      change (Icc a b)ᶜ ∩ C = C \ Λ.carrier
      rw [hΛ, sdiff_eq, inter_comm]
    simp only [he] at h'
    exact h'
  obtain ⟨r, hr, hγa, hea⟩ := exists_common_endpoint_gap h ha
  obtain ⟨s, hs, hγb, heb⟩ := exists_common_endpoint_gap h hb
  let d := min r s
  have hd : 0 < d := lt_min hr hs
  have hdr : d ≤ r := min_le_left _ _
  have hds : d ≤ s := min_le_right _ _
  obtain ⟨χ, hχC, hχS, _, _⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    (X := ℝ) (show IsCompact C from isCompact_Icc) isOpen_univ (subset_univ C)
  have hχ {y : ℝ} (hy : y ∈ C) : χ y = 1 := by simpa using hχC hy
  let F := fun q : ℝ × ℝ => clippedExteriorRow d q * χ q.2
  have hF : Continuous F := continuous_clippedExteriorRow hd |>.mul
    (χ.continuous.comp continuous_snd)
  have hF0 (t y : ℝ) (hy : y ∉ tsupport χ) : F (t,y) = 0 := by
    simp [F, image_eq_zero_of_notMem_tsupport hy]
  have hUnif := Configuration.tendstoUniformlyOn_integral_compact_family hcD hF hχS hK hF0
  have hEq (ζ : Configuration) (hza : ζ.measure (Icc (a-r) (a+r)) = 0)
      (hzb : ζ.measure (Icc (b-s) (b+s)) = 0) (x : ℝ) (hx : x ∈ Λ.carrier) :
      (∫ y, F (x,y) ∂(restrictD ζ).measure) = dlrAnchoredCutoffRow Λ ζ p x := by
    change (∫ y in D, F (x,y) ∂ζ.measure) =
      ∫ y in D, dlrAnchoredExteriorRow x y ∂ζ.measure
    have hNull : ∀ᵐ y ∂ζ.measure,
      y ∉ Icc (a-r) (a+r) ∪ Icc (b-s) (b+s) := ae_iff.mpr (by
        simpa only [not_not, ofPred_mem_eq] using measure_union_null hza hzb)
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hD, ae_restrict_of_ae hNull] with y hy hGap
    have hx' : a ≤ x ∧ x ≤ b := by rw [hΛ] at hx; exact hx
    have hy' : y ∉ Icc a b := by
      have h := hy.2
      rwa [hΛ] at h
    have hdist : d ≤ |x-y| ∧ d ≤ |y| := by
      by_cases hya : a ≤ y
      · have hyb : b < y := lt_of_not_ge (fun h => hy' ⟨hya,h⟩)
        have hys : b+s < y := lt_of_not_ge (fun h => hGap (Or.inr ⟨by linarith,h⟩))
        rw [abs_of_nonpos (by linarith [hx'.2] : x-y ≤ 0),
          abs_of_nonneg (by linarith : 0 ≤ y)]
        exact ⟨by linarith [hx'.2], by linarith⟩
      · have hya' : y < a := lt_of_not_ge hya
        have hyr : y < a-r := lt_of_not_ge (fun h => hGap (Or.inl ⟨h,by linarith⟩))
        rw [abs_of_nonneg (by linarith [hx'.1] : 0 ≤ x-y),
          abs_of_nonpos (by linarith : y ≤ 0)]
        exact ⟨by linarith [hx'.1], by linarith⟩
    simp only [F, clippedExteriorRow, dlrAnchoredExteriorRow, logKernel, hχ hy.1,
      max_eq_right hdist.1, max_eq_right hdist.2, mul_one, abs_neg, sub_neg_eq_add]
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hUnif ε hε, hea, heb]
    with i hi hia hib x hx
  rw [← hEq γ hγa hγb x hx, ← hEq (γs i) hia hib x hx]
  exact hi x hx

end

end SineBetaDLR

end
