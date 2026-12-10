module

public import CollisionNoncollision.OpenDiscountRepresentation
public import CollisionNoncollision.RecurrentHitCoordinates
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

                                                                      
                                                                                        

@[expose] public section
namespace CollisionNoncollision
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped Classical ENNReal NNReal Topology
noncomputable section

def openOccupationVolume (O : Set Configuration) (t : ℝ) (ω : Path) : ℝ≥0∞ :=
  ∫⁻ s in Icc (0 : ℝ) t, (Sum.inl '' O).indicator (1 : State → ℝ≥0∞) (ω.val s.toNNReal)

def openOccupation (O : Set Configuration) (t : ℝ) (ω : Path) : ℝ :=
  (openOccupationVolume O t ω).toReal

private theorem measurableSet_living_target {O : Set Configuration} (hO : MeasurableSet O) :
    MeasurableSet (Sum.inl '' O : Set State) :=
  measurableSet_sum_iff.mpr ⟨by rwa [preimage_image_eq _ Sum.inl_injective], by simp⟩

theorem measurable_openOccupationVolume_joint {O : Set Configuration} (hO : MeasurableSet O) :
    Measurable (fun p : ℝ × Path => openOccupationVolume O p.1 p.2) := by
  let F (q : (ℝ × Path) × ℝ) : ℝ≥0∞ :=
    {q : (ℝ × Path) × ℝ | 0 ≤ q.2 ∧ q.2 ≤ q.1.1}.indicator
      (fun q => (Sum.inl '' O).indicator (1 : State → ℝ≥0∞) (q.1.2.val q.2.toNNReal)) q
  have hF : Measurable F := by
    apply Measurable.indicator _ ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst.fst))
    exact (measurable_const.indicator (measurableSet_living_target hO)).comp
      (measurable_pathEval_realTime_joint.comp (measurable_snd.prodMk measurable_fst.snd))
  have hInt := hF.lintegral_prod_right' (ν := (volume : Measure ℝ))
  convert hInt using 1
  funext p
  change (∫⁻ s in Icc (0 : ℝ) p.1, _) = ∫⁻ s, F (p, s)
  rw [← lintegral_indicator measurableSet_Icc]
  rfl

theorem measurable_openOccupation_joint {O : Set Configuration} (hO : MeasurableSet O) :
    Measurable (fun p : ℝ × Path => openOccupation O p.1 p.2) :=
  (measurable_openOccupationVolume_joint hO).ennreal_toReal

theorem openOccupationVolume_le (O : Set Configuration) (t : ℝ) (ω : Path) :
    openOccupationVolume O t ω ≤ ENNReal.ofReal t := by
  calc
    _ ≤ ∫⁻ s in Icc (0 : ℝ) t, (1 : ℝ≥0∞) := by
      apply lintegral_mono
      intro s
      by_cases hs : ω.val s.toNNReal ∈ Sum.inl '' O <;> simp [hs]
    _ = _ := by simp [Real.volume_Icc]

theorem openOccupationVolume_ne_top (O : Set Configuration) (t : ℝ) (ω : Path) :
    openOccupationVolume O t ω ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (openOccupationVolume_le O t ω)

theorem openOccupation_nonneg (O : Set Configuration) (t : ℝ) (ω : Path) :
    0 ≤ openOccupation O t ω := ENNReal.toReal_nonneg

theorem openOccupation_le {O : Set Configuration} {t : ℝ} (ht : 0 ≤ t) (ω : Path) :
    openOccupation O t ω ≤ t := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (openOccupationVolume_le O t ω)
  simpa [openOccupation, ENNReal.toReal_ofReal ht] using h

theorem openOccupationVolume_eq_zero_of_not_hit (O : Set Configuration) {t : ℝ}
    (ω : Path) (hno : ω ∉ hitsByTime O t.toNNReal) : openOccupationVolume O t ω = 0 := by
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have hnot : ω.val s.toNNReal ∉ Sum.inl '' O := by
    intro hh
    exact hno ⟨s.toNNReal, Real.toNNReal_mono hs.2, hh⟩
  exact indicator_of_notMem hnot _

/-- Every open visit strictly before the horizon contributes a positive interval
of occupation, including visits at time zero. -/
theorem openOccupationVolume_pos_of_hit {O : Set Configuration} (hO : IsOpen O)
    {t : ℝ} (ht : 0 < t) (ω : Path) (hhit : ω ∈ hitsByTime O t.toNNReal) :
    0 < openOccupationVolume O t ω := by
  obtain ⟨k, hk, hωk⟩ := (hitsByTime_open_iff_dense_before hO ω (Real.toNNReal_pos.mpr ht)).mp hhit
  let s : ℝ := denseSeq Time k
  have hs0 : 0 ≤ s := (denseSeq Time k).coe_nonneg
  have hst : s < t := by
    simpa only [s, ← NNReal.coe_lt_coe, Real.coe_toNNReal t ht.le] using hk
  have hN : {u : ℝ | ω.val u.toNNReal ∈ Sum.inl '' O} ∈ 𝓝[Ici s] s := by
    apply (path_realTime_rightContinuous_joint ω s).preimage_mem_nhdsWithin
    have hωs : ω.val s.toNNReal ∈ Sum.inl '' O := by simpa [s] using hωk
    exact (isOpenMap_inl O hO).mem_nhds hωs
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hN
  let b := min (s + δ / 2) t
  have hsb : s < b := lt_min (by linarith) hst
  have hb : b ≤ t := min_le_right _ _
  have hbd : b ≤ s + δ / 2 := min_le_left _ _
  have hLow : volume (Ioo s b) ≤ openOccupationVolume O t ω := by
    rw [← lintegral_indicator_one measurableSet_Ioo]
    unfold openOccupationVolume
    rw [← lintegral_indicator measurableSet_Icc]
    apply lintegral_mono
    intro u
    by_cases hu : u ∈ Ioo s b
    · have hucc : u ∈ Icc (0 : ℝ) t := ⟨hs0.trans hu.1.le, hu.2.le.trans hb⟩
      have hball : u ∈ Metric.ball s δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1.le)]
        have hu2 := hu.2
        linarith
      have hvisit := hsub ⟨hball, hu.1.le⟩
      change ω.val u.toNNReal ∈ Sum.inl '' O at hvisit
      rw [indicator_of_mem hu, indicator_of_mem hucc, indicator_of_mem hvisit]
      rfl
    · rw [indicator_of_notMem hu]
      exact bot_le
  apply lt_of_lt_of_le _ hLow
  rw [Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hsb)

theorem openOccupation_pos_iff_hit {O : Set Configuration} (hO : IsOpen O)
    {t : ℝ} (ht : 0 < t) (ω : Path) :
    0 < openOccupation O t ω ↔ ω ∈ hitsByTime O t.toNNReal := by
  constructor
  · intro hpos
    by_contra hn
    have hz := openOccupationVolume_eq_zero_of_not_hit O ω hn
    simp [openOccupation, hz] at hpos
  · intro hh
    exact (ENNReal.toReal_pos (ne_of_gt (openOccupationVolume_pos_of_hit hO ht ω hh))
      (openOccupationVolume_ne_top O t ω))

/-- Exponential soft detection by occupation, with penalty coefficient `n+1`. -/
def openSoftHit (O : Set Configuration) (n : ℕ) (t : ℝ) (ω : Path) : ℝ≥0∞ :=
  ENNReal.ofReal (1 - Real.exp (-(((n : ℝ) + 1) * openOccupation O t ω)))

theorem measurable_openSoftHit_joint {O : Set Configuration} (hO : MeasurableSet O) (n : ℕ) :
    Measurable (fun p : ℝ × Path => openSoftHit O n p.1 p.2) :=
  (measurable_const.sub (Real.measurable_exp.comp
    ((measurable_const.mul (measurable_openOccupation_joint hO)).neg))).ennreal_ofReal

theorem openSoftHit_le_one (O : Set Configuration) (n : ℕ) (t : ℝ) (ω : Path) :
    openSoftHit O n t ω ≤ 1 := by
  exact (ENNReal.ofReal_le_ofReal (by linarith [Real.exp_pos (-(((n : ℝ) + 1) * openOccupation O t ω))])).trans_eq ENNReal.ofReal_one

theorem openSoftHit_mono (O : Set Configuration) (t : ℝ) (ω : Path) :
    Monotone (fun n => openSoftHit O n t ω) := by
  intro n m hnm
  apply ENNReal.ofReal_le_ofReal
  have hnm' : (n : ℝ) ≤ m := Nat.cast_le.mpr hnm
  have hexp : Real.exp (-(((m : ℝ) + 1) * openOccupation O t ω)) ≤
      Real.exp (-(((n : ℝ) + 1) * openOccupation O t ω)) := by
    apply Real.exp_le_exp.mpr
    nlinarith [openOccupation_nonneg O t ω]
  linarith

/-- The soft occupation detectors increase to the exact open-hit indicator. -/
theorem tendsto_openSoftHit {O : Set Configuration} (hO : IsOpen O)
    {t : ℝ} (ht : 0 < t) (ω : Path) :
    Tendsto (fun n => openSoftHit O n t ω) atTop
      (𝓝 ((hitsByTime O t.toNNReal).indicator (1 : Path → ℝ≥0∞) ω)) := by
  by_cases hh : ω ∈ hitsByTime O t.toNNReal
  · have hpos := (openOccupation_pos_iff_hit hO ht ω).mpr hh
    have hmul : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * openOccupation O t ω) atTop atTop :=
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).atTop_mul_const hpos
    have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul
    have hlim := (ENNReal.continuous_ofReal.tendsto (1 - 0)).comp
      ((tendsto_const_nhds (x := (1 : ℝ))).sub he)
    simpa [openSoftHit, indicator_of_mem hh, Function.comp_def] using hlim
  · have hz : openOccupation O t ω = 0 := by
      rw [openOccupation, openOccupationVolume_eq_zero_of_not_hit O ω hh, ENNReal.toReal_zero]
    simp only [openSoftHit, hz, mul_zero, neg_zero, Real.exp_zero, sub_self, ENNReal.ofReal_zero,
      indicator_of_notMem hh]
    exact tendsto_const_nhds

                                                                         
                                         
theorem tendsto_mixed_openSoftHit {μ : Law} (X : ProperlyAssociatedDiffusion μ)
    {O : Set Configuration} (hO : IsOpen O) :
    Tendsto (fun n => ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) *
      (∫⁻ ω, openSoftHit O n t ω ∂((μ : Measure Configuration).bind X.laws)))
      atTop (𝓝 (mixedDiscountedHitMass X O)) := by
  let : IsMarkovKernel X.laws := X.markov
  let P := (μ : Measure Configuration).bind X.laws
  have hmeas (n : ℕ) : Measurable (fun t => ENNReal.ofReal (Real.exp (-t)) *
      (∫⁻ ω, openSoftHit O n t ω ∂P)) :=
    (Real.measurable_exp.comp measurable_neg).ennreal_ofReal.mul
      ((measurable_openSoftHit_joint hO.measurableSet n).lintegral_prod_right' (ν := P))
  apply lintegral_tendsto_of_tendsto_of_monotone (fun n => (hmeas n).aemeasurable)
  · exact Eventually.of_forall fun t n m hnm => mul_le_mul' le_rfl
      (lintegral_mono fun ω => openSoftHit_mono O t ω hnm)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hinner : Tendsto (fun n => ∫⁻ ω, openSoftHit O n t ω ∂P) atTop
        (𝓝 (P (hitsByTime O t.toNNReal))) := by
      have hh := lintegral_tendsto_of_tendsto_of_monotone
        (μ := P) (fun n => ((measurable_openSoftHit_joint hO.measurableSet n).comp
          (measurable_const.prodMk measurable_id)).aemeasurable)
        (Eventually.of_forall fun ω => openSoftHit_mono O t ω)
        (Eventually.of_forall fun ω => tendsto_openSoftHit hO ht ω)
      simpa only [Function.comp_apply, id_eq, lintegral_indicator_one (measurableSet_hitsByTime_of_isOpen hO _)] using hh
    exact ENNReal.Tendsto.const_mul hinner (Or.inr ENNReal.ofReal_ne_top)


end
end CollisionNoncollision
