module

public import SineBetaMom.DiracResolventProbability
public import SineBetaMom.HyperbolicBrownianMeasurable

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

private theorem le_on_initialInterval_of_rat {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Ico 0 1)) (hg : ContinuousOn g (Ico 0 1))
    (hRat : ∀ q : ℚ, (q : ℝ) ∈ Ico 0 1 → f q ≤ g q) :
    ∀ t ∈ Ico 0 1, f t ≤ g t := by
  let D := Ico (0 : ℝ) 1 ∩ range (fun q : ℚ => (q : ℝ))
  have hD : D ⊆ Ico 0 1 := inter_subset_left
  intro t ht
  have hClose : t ∈ closure D := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨q, hqt, hqU⟩ := exists_rat_btwn (lt_min (lt_add_of_pos_right t hε) ht.2)
    refine ⟨(q : ℝ), ⟨⟨ht.1.trans hqt.le, hqU.trans_le (min_le_right _ _)⟩,
      mem_range_self q⟩, ?_⟩
    rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hqt.le)]
    linarith [hqU.trans_le (min_le_left (t+ε) 1)]
  let hNe : (𝓝[D] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hClose
  refine le_of_tendsto_of_tendsto ((hf t ht).mono hD) ((hg t ht).mono hD) ?_
  filter_upwards [eventually_mem_nhdsWithin (a := t) (s := D)] with z hz
  obtain ⟨q, rfl⟩ := hz.2
  exact hRat q hz.1

/-- A continuous limiting path with almost-sure finite envelope bounds
has a measurable positive choice of envelope mark. -/
theorem exists_measurable_diracPathBounds_mark
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → DiracPath} {c₁ c₂ c₃ : ℝ}
    (hx : Measurable (fun w : Ω × ℝ => (P w.1).x w.2))
    (hy : Measurable (fun w : Ω × ℝ => (P w.1).y w.2))
    (he : Measurable (fun ω => (P ω).endpoint))
    (hCont : ∀ᵐ ω ∂μ, ContinuousOn (P ω).x (Ico 0 1) ∧ ContinuousOn (P ω).y (Ico 0 1))
    (hBound : ∀ᵐ ω ∂μ, ∃ K ≥ 1, DiracPathBounds (P ω) 0 c₁ c₂ c₃ K) :
    ∃ mark : Ω → ℝ, Measurable mark ∧ (∀ ω, 1 ≤ mark ω) ∧
      ∀ᵐ ω ∂μ, DiracPathBounds (P ω) 0 c₁ c₂ c₃ (mark ω) := by
  classical
  let ratio (q : ℚ) (ω : Ω) : ℝ :=
    if (q : ℝ) ∈ Ico 0 1 then
      max ((1-(q : ℝ))^c₂ / (P ω).y q)
        (max ((P ω).y q / (1-(q : ℝ))^c₁) (|(P ω).endpoint-(P ω).x q| / (1-(q : ℝ))^c₃))
    else 0
  let supRatio (ω : Ω) : ℝ≥0∞ := ⨆ q : ℚ, ENNReal.ofReal (ratio q ω)
  let mark (ω : Ω) : ℝ := 1 + (supRatio ω).toReal
  have hRatioMeas (q : ℚ) : Measurable (ratio q) := by
    by_cases hq : (q : ℝ) ∈ Ico 0 1
    · have hqM : Measurable (fun ω : Ω => (ω, (q : ℝ))) := measurable_id.prodMk measurable_const
      have hY := hy.comp hqM
      have hAbs : Measurable (fun ω => |(P ω).endpoint - (P ω).x q|) := by
        simpa only [Real.norm_eq_abs, Pi.sub_apply, Function.comp_def] using (he.sub (hx.comp hqM)).norm
      simpa only [ratio, ite_eq_left hq, Pi.div_apply, Function.comp_def] using
        (measurable_const.div hY).max ((hY.div_const _).max (hAbs.div_const _))
    · simp only [ratio, ite_eq_right hq]
      exact measurable_const
  have hSupMeas : Measurable supRatio := Measurable.iSup fun q => (hRatioMeas q).ennreal_ofReal
  have hMarkLower (ω : Ω) : 1 ≤ mark ω := le_add_of_nonneg_right ENNReal.toReal_nonneg
  refine ⟨mark, measurable_const.add hSupMeas.ennreal_toReal, hMarkLower, ?_⟩
  filter_upwards [hCont, hBound] with ω hC hB
  obtain ⟨K, hK, hReg⟩ := hB
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hPos (q : ℚ) (hq : (q : ℝ) ∈ Ico 0 1) : 0 < 1-(q : ℝ) := sub_pos.mpr hq.2
  have hSupBound : supRatio ω ≤ ENNReal.ofReal K := by
    refine iSup_le fun q => ?_
    apply ENNReal.ofReal_le_ofReal
    by_cases hq : (q : ℝ) ∈ Ico 0 1
    · have hY := hReg.height_pos hK₀ hq
      have hL := hReg.lower _ hq
      have hU := hReg.upper _ hq
      have hE := hReg.right _ hq
      simp [diracStepRadius] at hL hU hE
      simp only [ratio, ite_eq_left hq, max_le_iff]
      refine ⟨(div_le_iff₀ hY).mpr ?_, (div_le_iff₀ (Real.rpow_pos_of_pos (hPos q hq) _)).mpr hU,
        (div_le_iff₀ (Real.rpow_pos_of_pos (hPos q hq) _)).mpr hE⟩
      simpa only [mul_comm K ((P ω).y (q : ℝ))] using (div_le_iff₀ hK₀).mp
        (by simpa only [div_eq_mul_inv, mul_comm ((1-(q : ℝ))^c₂) K⁻¹] using hL)
    · simpa only [ratio, ite_eq_right hq] using hK₀.le
  have hSupFinite : supRatio ω ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hSupBound
  have hRat (q : ℚ) (hq : (q : ℝ) ∈ Ico 0 1) : ratio q ω ≤ mark ω := by
    have hn : 0 ≤ ratio q ω := by
      simp only [ratio, ite_eq_left hq]
      exact (div_nonneg (Real.rpow_nonneg (hPos q hq).le _)
        (hReg.height_pos hK₀ hq).le).trans (le_max_left _ _)
    have hLe := ENNReal.toReal_mono hSupFinite
      (le_iSup (fun q => ENNReal.ofReal (ratio q ω)) q)
    rw [ENNReal.toReal_ofReal hn] at hLe
    exact hLe.trans (le_add_of_nonneg_left zero_le_one)
  have hR (c : ℝ) : ContinuousOn (fun t : ℝ => (1-t)^c) (Ico 0 1) :=
    (continuous_const.sub continuous_id).continuousOn.rpow_const fun _ ht =>
      Or.inl (sub_pos.mpr ht.2).ne'
  have hM : 0 < mark ω := zero_lt_one.trans_le (hMarkLower ω)
  have hLower : ∀ t ∈ Ico (0 : ℝ) 1, (mark ω)⁻¹ * (1-t)^c₂ ≤ (P ω).y t := by
    apply le_on_initialInterval_of_rat ((hR c₂).const_mul _) hC.2
    intro q hq
    have h := hRat q hq
    simp only [ratio, ite_eq_left hq, max_le_iff] at h
    have hL := (div_le_iff₀ (hReg.height_pos hK₀ hq)).mp h.1
    rw [mul_comm (mark ω)⁻¹, ← div_eq_mul_inv]
    exact (div_le_iff₀ hM).mpr (by simpa only [mul_comm (mark ω) ((P ω).y (q : ℝ))] using hL)
  have hUpper : ∀ t ∈ Ico (0 : ℝ) 1, (P ω).y t ≤ mark ω * (1-t)^c₁ := by
    apply le_on_initialInterval_of_rat hC.2 ((hR c₁).const_mul _)
    intro q hq
    have h := hRat q hq
    simp only [ratio, ite_eq_left hq, max_le_iff] at h
    exact (div_le_iff₀ (Real.rpow_pos_of_pos (hPos q hq) _)).mp h.2.1
  have hRight : ∀ t ∈ Ico (0 : ℝ) 1, |(P ω).endpoint - (P ω).x t| ≤ mark ω * (1-t)^c₃ := by
    apply le_on_initialInterval_of_rat ((continuousOn_const.sub hC.1).abs) ((hR c₃).const_mul _)
    intro q hq
    have h := hRat q hq
    simp only [ratio, ite_eq_left hq, max_le_iff] at h
    exact (div_le_iff₀ (Real.rpow_pos_of_pos (hPos q hq) _)).mp h.2.2
  exact ⟨by simpa [diracStepRadius] using hLower,
    by simpa [diracStepRadius] using hUpper,
    by simpa [diracStepRadius] using hRight⟩

/-- The exact Brownian canonical-system limit has a finite measurable
envelope for the same exponent margin as the finite Jacobi paths. -/
theorem exists_measurable_hyperbolicBrownianEnvelope
    {μ ν : Measure OneSidedRealPath}
    (hμ : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μ)
    (hν : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) ν)
    {β δ ε : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    (hε : 0 < ε) (hεc : ε < hyperbolicDecayRate β δ) :
    ∃ mark : OneSidedRealPath × OneSidedRealPath → ℝ,
      Measurable mark ∧ (∀ p, 1 ≤ mark p) ∧
      ∀ᵐ p ∂μ.prod ν, DiracPathBounds (hyperbolicBrownianDiracPath β δ p) 0
        (hyperbolicDecayRate β δ-ε) (hyperbolicDecayRate β δ+ε)
        (hyperbolicDecayRate β δ-ε) (mark p) := by
  obtain ⟨hx, hy, he⟩ := measurable_hyperbolicBrownianDiracPath β δ
  exact exists_measurable_diracPathBounds_mark hx hy he
    (Eventually.of_forall fun p => continuousOn_hyperbolicLimitPath
      (continuous_extendOneSidedPath p.1) (continuous_extendOneSidedPath p.2))
    ((ae_diracPathBounds_hyperbolicBrownian hμ hν hβ hδ).mono fun _ hp => hp ε hε hεc)

end SineBetaMom

end
