module

public import SineBetaDLR.ReplacementLaw
public import SineBetaDLR.DilationMoments

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal

namespace SineBetaDLR

noncomputable section

/-- The finite circular linear arc-variance estimate needed in Section 6.
It has the same intensity normalization as the uncentered circular law. -/
def LinearCircularArcCountBound (β : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N → ∀ a b : ℝ,
    0 ≤ a → a ≤ b → b ≤ N →
    (∫⁻ η : Configuration, ENNReal.ofReal (((η.count (Icc a b) : ℝ) - (b - a)) ^ 2)
      ∂periodicGibbsConfigurationLaw β N) ≤ ENNReal.ofReal (C * (b - a))

theorem Configuration.count_Icc_dilate {c : ℝ} (hc : 0 < c)
    (γ : Configuration) (a b : ℝ) :
    (γ.dilate c hc).count (Icc (c * a) (c * b)) = γ.count (Icc a b) := by
  have h : Measurable (fun x : ℝ => c * x) := measurable_id.const_mul c
  have hpre : (fun x : ℝ => c * x) ⁻¹' Icc (c * a) (c * b) = Icc a b := by
    ext x
    change (c * a ≤ c * x ∧ c * x ≤ c * b) ↔ (a ≤ x ∧ x ≤ b)
    simp [mul_le_mul_iff_right₀ hc]
  unfold Configuration.count
  change ⌊((γ.measure.map (fun x : ℝ => c * x)) (Icc (c * a) (c * b))).toReal⌋₊ = _
  rw [Measure.map_apply h measurableSet_Icc, hpre]

theorem circularReplacement_integral_count {β L : ℝ} (hβ : 0 < β) (hL : 0 < L)
    (N : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L) :
    (∫ η : Configuration, (η.count (Icc a b) : ℝ) ∂circularReplacement β L hL N) =
      ((N : ℝ) / L) * (b - a) := by
  let P : PointProcess := ⟨circularReplacement β L hL N, circularReplacement_probability hβ hL N⟩
  change (∫ η : Configuration, (η.count (Icc a b) : ℝ) ∂(P : Measure Configuration)) = _
  rw [integral_count_Icc, intensityMeasure_apply _ measurableSet_Icc]
  change (∫⁻ η, η.measure (Icc a b) ∂circularReplacement β L hL N).toReal = _
  rw [circularReplacement_intensity hβ hL N measurableSet_Icc, box_of_pos hL,
    inter_eq_left.mpr (Icc_subset_Icc ha hb), Real.volume_Icc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (div_nonneg (Nat.cast_nonneg N) hL.le),
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

theorem circularReplacement_count_secondMoment_le {β L C : ℝ} (hL : 0 < L)
    (hVar : ∀ N : ℕ, 0 < N → ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ N →
      (∫⁻ η : Configuration, ENNReal.ofReal (((η.count (Icc a b) : ℝ) - (b - a)) ^ 2)
        ∂periodicGibbsConfigurationLaw β N) ≤ ENNReal.ofReal (C * (b - a)))
    (N : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L) :
    (∫⁻ η : Configuration, ENNReal.ofReal
      (((η.count (Icc a b) : ℝ) - ((N : ℝ) / L) * (b - a)) ^ 2)
      ∂circularReplacement β L hL N) ≤
        ENNReal.ofReal (C * ((N : ℝ) / L) * (b - a)) := by
  by_cases hN : 0 < N
  · let c := (N : ℝ) / L
    have hc : 0 < c := div_pos (Nat.cast_pos.mpr hN) hL
    have hcs : c * L = (N : ℝ) := div_mul_cancel₀ _ hL.ne'
    have hVar' := hVar N hN (c * a) (c * b) (mul_nonneg hc.le ha)
      (mul_le_mul_of_nonneg_left hab hc.le)
      ((mul_le_mul_of_nonneg_left hb hc.le).trans_eq hcs)
    have hm : Measurable (fun η : Configuration => ENNReal.ofReal
        (((η.count (Icc (c * a) (c * b)) : ℝ) - (c * b - c * a)) ^ 2)) := by
      have h1 := (measurable_of_countable (fun j : ℕ => (j : ℝ))).comp
        (Configuration.measurable_count (s := Icc (c * a) (c * b)) measurableSet_Icc)
      exact ((h1.sub_const _).pow_const 2).ennreal_ofReal
    rw [← circularReplacement_map_dilate hL N hN, lintegral_map hm
      (Configuration.measurable_dilate hc)] at hVar'
    simp only [Configuration.count_Icc_dilate hc] at hVar'
    rw [← mul_sub, ← mul_assoc] at hVar'
    exact hVar'
  · have hZero : N = 0 := by omega
    subst N
    have hm : Measurable (fun η : Configuration =>
        ENNReal.ofReal (((η.count (Icc a b) : ℝ) - ((0 : ℝ) / L) * (b - a)) ^ 2)) := by
      have h1 := (measurable_of_countable (fun j : ℕ => (j : ℝ))).comp
        (Configuration.measurable_count (s := Icc a b) measurableSet_Icc)
      exact ((h1.sub_const _).pow_const 2).ennreal_ofReal
    rw [circularReplacement_zero]
    simp only [Nat.cast_zero]
    rw [lintegral_dirac' _ hm]
    simp [Configuration.count]

private theorem count_arc_le_fibre {a b L : ℝ} {N : ℕ} {η : Configuration}
    (hL : 0 < L) (ha : 0 ≤ a) (hb : b ≤ L) (hη : η ∈ Configuration.fibre (box L) N) :
    η.count (Icc a b) ≤ N := by
  have hSub : Icc a b ⊆ box L := by
    rw [box_of_pos hL]
    exact Icc_subset_Icc ha hb
  have h := measure_mono (μ := η.measure) hSub
  rw [hη.2, η.measure_eq_count measurableSet_Icc (Metric.isBounded_Icc _ _)] at h
  exact_mod_cast h

private theorem integrable_shiftedCount_sq_circularReplacement {β L : ℝ}
    (hβ : 0 < β) (hL : 0 < L) (N : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ L)
    (w : ℝ) :
    Integrable (fun η : Configuration => ((η.count (Icc a b) : ℝ) - w) ^ 2)
      (circularReplacement β L hL N) := by
  let _ := circularReplacement_probability hβ hL N
  have hm : Measurable (fun η : Configuration => (η.count (Icc a b) : ℝ)) :=
    (measurable_of_countable (fun j : ℕ => (j : ℝ))).comp
      (Configuration.measurable_count measurableSet_Icc)
  apply (integrable_const (((N : ℝ) + |w|) ^ 2)).mono'
    ((hm.sub_const w).pow_const 2).aestronglyMeasurable
  filter_upwards [ae_circularReplacement_mem_fibre hβ hL N] with η hη
  have h : (η.count (Icc a b) : ℝ) ≤ N := by exact_mod_cast count_arc_le_fibre hL ha hb hη
  have hAbs : |(η.count (Icc a b) : ℝ) - w| ≤ N + |w| := by
    calc
      _ ≤ |(η.count (Icc a b) : ℝ)| + |w| := abs_sub _ _
      _ ≤ _ := by
        rw [abs_of_nonneg (show 0 ≤ (η.count (Icc a b) : ℝ) from Nat.cast_nonneg _)]
        exact add_le_add h le_rfl
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact sq_le_sq.mpr (by simpa only [abs_of_nonneg (by positivity : 0 ≤ (N : ℝ) + |w|)] using hAbs)

/-- Conditional variance plus squared conditional bias. The centering is
the exact circular intensity, including the empty sector. -/
theorem circularReplacement_shiftedCount_sq {β L : ℝ} (hβ : 0 < β) (hL : 0 < L)
    (N : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L) (w : ℝ) :
    let R := circularReplacement β L hL N
    let m := ((N : ℝ) / L) * (b - a)
    (∫⁻ η : Configuration, ENNReal.ofReal (((η.count (Icc a b) : ℝ) - w) ^ 2) ∂R) =
      (∫⁻ η : Configuration, ENNReal.ofReal (((η.count (Icc a b) : ℝ) - m) ^ 2) ∂R) +
        ENNReal.ofReal ((m - w) ^ 2) := by
  let R := circularReplacement β L hL N
  let Y := fun η : Configuration => (η.count (Icc a b) : ℝ)
  let m := ((N : ℝ) / L) * (b - a)
  let _ : IsProbabilityMeasure R := circularReplacement_probability hβ hL N
  have hI (v : ℝ) : Integrable (fun η => (Y η - v) ^ 2) R :=
    integrable_shiftedCount_sq_circularReplacement hβ hL N ha hb v
  have hY : Integrable Y R := by
    have hm : Measurable Y := (measurable_of_countable (fun j : ℕ => (j : ℝ))).comp
      (Configuration.measurable_count measurableSet_Icc)
    apply (integrable_const (N : ℝ)).mono' hm.aestronglyMeasurable
    filter_upwards [ae_circularReplacement_mem_fibre hβ hL N] with η hη
    change ‖(η.count (Icc a b) : ℝ)‖ ≤ (N : ℝ)
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (η.count (Icc a b) : ℝ) from Nat.cast_nonneg _)]
    exact_mod_cast count_arc_le_fibre hL ha hb hη
  have hYmean : (∫ η, Y η ∂R) = m := circularReplacement_integral_count hβ hL N ha hab hb
  have hCenter : (∫ η, Y η - m ∂R) = 0 := by
    rw [integral_sub hY (integrable_const m), hYmean]
    simp
  have hConst := integrable_const (μ := R) ((m - w) ^ 2)
  have hCross := (hY.sub (integrable_const m)).const_mul (2 * (m - w))
  have hEq : (∫ η, (Y η - w) ^ 2 ∂R) =
      (∫ η, (Y η - m) ^ 2 ∂R) + (m - w) ^ 2 := by
    have h₁ := integral_add ((hI m).add hCross) hConst
    have h₂ := integral_add (hI m) hCross
    simp only [Pi.add_apply, Pi.sub_apply] at h₁ h₂
    calc
      _ = ∫ η, ((Y η - m) ^ 2 + (2 * (m - w)) * (Y η - m)) + (m - w) ^ 2 ∂R := by
        apply integral_congr_ae
        filter_upwards with η
        ring
      _ = _ := by
        rw [h₁, h₂, integral_const_mul, hCenter]
        simp
  change (∫⁻ η, ENNReal.ofReal ((Y η - w) ^ 2) ∂R) =
    (∫⁻ η, ENNReal.ofReal ((Y η - m) ^ 2) ∂R) + ENNReal.ofReal ((m - w) ^ 2)
  rw [← ofReal_integral_eq_lintegral_ofReal (hI w) (ae_of_all _ (fun _ => sq_nonneg _)),
    ← ofReal_integral_eq_lintegral_ofReal (hI m) (ae_of_all _ (fun _ => sq_nonneg _)),
    hEq, ENNReal.ofReal_add (integral_nonneg (fun _ => sq_nonneg _)) (sq_nonneg _)]

/-- The signed change of the count within a bounded arc of the replacement
window, using closed endpoints for both configurations. -/
def replacementArcDiscrepancy (a b : ℝ) (p : Configuration × Configuration) : ℝ :=
  (p.2.count (Icc a b) : ℝ) - (p.1.count (Icc a b) : ℝ)

private theorem measurable_real_count_Icc (a b : ℝ) :
    Measurable (fun γ : Configuration => (γ.count (Icc a b) : ℝ)) :=
  (measurable_of_countable (fun j : ℕ => (j : ℝ))).comp
    (Configuration.measurable_count measurableSet_Icc)

theorem measurable_replacementArcDiscrepancy (a b : ℝ) :
    Measurable (replacementArcDiscrepancy a b) := by
  have h := measurable_real_count_Icc a b
  exact (h.comp measurable_snd).sub (h.comp measurable_fst)

theorem lintegral_realCount_box {P : PointProcess} (hP : UnitIntensity P)
    {L : ℝ} (hL : 0 < L) :
    (∫⁻ γ : Configuration, ENNReal.ofReal (γ.count (box L) : ℝ) ∂(P : Measure Configuration)) =
      ENNReal.ofReal L := by
  simp_rw [ENNReal.ofReal_natCast, ← fun γ : Configuration =>
    γ.measure_eq_count (measurableSet_box L) (isBounded_box L)]
  rw [hP (box L) (measurableSet_box L) (isBounded_box L), box_of_pos hL, Real.volume_Icc, sub_zero]

theorem replacementArcDiscrepancy_secondMoment_le {β L C : ℝ} {P : PointProcess}
    (hβ : 0 < β) (hL : 0 < L) (hI : UnitIntensity P) (hC : 0 ≤ C)
    (hVar : ∀ N : ℕ, 0 < N → ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ N →
      (∫⁻ η : Configuration, ENNReal.ofReal (((η.count (Icc a b) : ℝ) - (b - a)) ^ 2)
        ∂periodicGibbsConfigurationLaw β N) ≤ ENNReal.ofReal (C * (b - a)))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ L) :
    (∫⁻ p, ENNReal.ofReal ((replacementArcDiscrepancy a b p) ^ 2)
      ∂circularReplacementJoint P β hL) ≤
      ENNReal.ofReal (C * (b - a)) + 2 * countDiscrepancySecondMoment P a b +
        ENNReal.ofReal (2 * ((b - a) / L) ^ 2) * countDiscrepancySecondMoment P 0 L := by
  let N := fun γ : Configuration => γ.count (box L)
  let K := circularReplacementKernel β hL N (Configuration.measurable_count (measurableSet_box L))
  let _ : IsMarkovKernel K := circularReplacementKernel_markov hβ hL N
    (Configuration.measurable_count (measurableSet_box L))
  let len := b - a
  let c := len / L
  let p := fun γ : Configuration => (γ.count (Icc a b) : ℝ) - len
  let q := fun γ : Configuration => (N γ : ℝ) - L
  let f₁ := fun γ : Configuration => ENNReal.ofReal ((C * len / L) * (N γ : ℝ))
  let f₂ := fun γ : Configuration => (2 : ℝ≥0∞) * ENNReal.ofReal ((p γ) ^ 2)
  let f₃ := fun γ : Configuration => ENNReal.ofReal (2 * c ^ 2) * ENNReal.ofReal ((q γ) ^ 2)
  have hMean : ∀ γ,
      (∫⁻ η, ENNReal.ofReal ((replacementArcDiscrepancy a b (γ, η)) ^ 2) ∂K γ) ≤
        f₁ γ + f₂ γ + f₃ γ := by
    intro γ
    let w := (γ.count (Icc a b) : ℝ)
    let m := (N γ : ℝ) / L * len
    change (∫⁻ η : Configuration, ENNReal.ofReal (((η.count (Icc a b) : ℝ) - w) ^ 2)
      ∂circularReplacement β L hL (N γ)) ≤ _
    rw [circularReplacement_shiftedCount_sq hβ hL (N γ) ha hab hb w]
    have hVar' := circularReplacement_count_secondMoment_le hL hVar (N γ) ha hab hb
    have hVar'' : (∫⁻ η : Configuration, ENNReal.ofReal (((η.count (Icc a b) : ℝ) - m) ^ 2)
      ∂circularReplacement β L hL (N γ)) ≤ f₁ γ := by
      convert hVar' using 1
      dsimp [f₁, len]
      ring_nf
    have hBias : (m - w) ^ 2 ≤ 2 * (p γ) ^ 2 + (2 * c ^ 2) * (q γ) ^ 2 := by
      have hId : m - w = c * q γ - p γ := by
        dsimp [m, w, c, q, p]
        field_simp [hL.ne']
        ring
      rw [hId]
      nlinarith [sq_nonneg (c * q γ + p γ)]
    have hBias' := ENNReal.ofReal_le_ofReal hBias
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * c ^ 2)] at hBias'
    have hBias'' : ENNReal.ofReal ((m - w) ^ 2) ≤ f₂ γ + f₃ γ := by
      simpa [f₂, f₃] using hBias'
    exact (add_le_add hVar'' hBias'').trans_eq (add_assoc _ _ _).symm
  have hf₁M : Measurable f₁ :=
    (((measurable_of_countable (fun j : ℕ => (j : ℝ))).comp
      (Configuration.measurable_count (measurableSet_box L))).const_mul _).ennreal_ofReal
  have hf₂M : Measurable f₂ :=
    ((((measurable_real_count_Icc a b).sub_const len).pow_const 2).ennreal_ofReal).const_mul _
  have hCoeff : 0 ≤ C * len / L := div_nonneg (mul_nonneg hC (sub_nonneg.mpr hab)) hL.le
  have hf₁ : (∫⁻ γ, f₁ γ ∂(P : Measure Configuration)) = ENNReal.ofReal (C * len) := by
    simp only [f₁, ENNReal.ofReal_mul hCoeff]
    have hm : Measurable (fun γ : Configuration => ENNReal.ofReal (N γ : ℝ)) :=
      (((measurable_of_countable (fun j : ℕ => (j : ℝ))).comp
        (Configuration.measurable_count (measurableSet_box L)))).ennreal_ofReal
    rw [lintegral_const_mul _ hm, lintegral_realCount_box hI hL,
      ← ENNReal.ofReal_mul hCoeff, div_mul_cancel₀ _ hL.ne']
  have hf₂ : (∫⁻ γ, f₂ γ ∂(P : Measure Configuration)) =
      2 * countDiscrepancySecondMoment P a b := by
    unfold f₂ countDiscrepancySecondMoment
    exact lintegral_const_mul _ (((measurable_real_count_Icc a b).sub_const len).pow_const 2).ennreal_ofReal
  have hf₃ : (∫⁻ γ, f₃ γ ∂(P : Measure Configuration)) =
      ENNReal.ofReal (2 * c ^ 2) * countDiscrepancySecondMoment P 0 L := by
    unfold f₃ q N countDiscrepancySecondMoment
    simp only [box_of_pos hL, sub_zero]
    exact lintegral_const_mul _ (((measurable_real_count_Icc 0 L).sub_const L).pow_const 2).ennreal_ofReal
  change (∫⁻ z, ENNReal.ofReal ((replacementArcDiscrepancy a b z) ^ 2)
    ∂((P : Measure Configuration) ⊗ₘ K)) ≤ _
  rw [Measure.lintegral_compProd (((measurable_replacementArcDiscrepancy a b).pow_const 2).ennreal_ofReal)]
  refine (lintegral_mono hMean).trans_eq ?_
  have hSum₁ := lintegral_add_left (μ := (P : Measure Configuration)) (hf₁M.add hf₂M) f₃
  have hSum₂ := lintegral_add_left (μ := (P : Measure Configuration)) hf₁M f₂
  simp only [Pi.add_apply] at hSum₁
  rw [hSum₁, hSum₂, hf₁, hf₂, hf₃]

/-- Lemma 6.3 with an explicit constant, using the two linear count bounds. -/
theorem replacementArcDiscrepancy_linear {β : ℝ} {P : PointProcess}
    (hβ : 0 < β) (hI : UnitIntensity P) (hP : LinearCountDiscrepancy P)
    (hCβ : LinearCircularArcCountBound β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℝ} (hL : 0 < L) {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ L →
      (∫⁻ p, ENNReal.ofReal ((replacementArcDiscrepancy a b p) ^ 2)
        ∂circularReplacementJoint P β hL) ≤ ENNReal.ofReal (C * (b - a)) := by
  obtain ⟨C, hC, hVar⟩ := hCβ
  obtain ⟨D, hD, hP⟩ := hP
  refine ⟨C + 4 * D, by positivity, fun {L} hL {a b} ha hab hb => ?_⟩
  let len := b - a
  have hlen : 0 ≤ len := sub_nonneg.mpr hab
  have hlenL : len ≤ L := by dsimp [len]; linarith
  have hRatio : 0 ≤ len / L := div_nonneg hlen hL.le
  have hRatio₁ : len / L ≤ 1 := (div_le_one hL).mpr hlenL
  have hSq : (len / L) ^ 2 ≤ len / L := by nlinarith [mul_nonneg hRatio (sub_nonneg.mpr hRatio₁)]
  have hLen : (len / L) ^ 2 * L ≤ len :=
    (mul_le_mul_of_nonneg_right hSq hL.le).trans_eq (div_mul_cancel₀ _ hL.ne')
  have hTail : (2 * (len / L) ^ 2) * (D * L) ≤ 2 * D * len := by
    calc
      _ = (2 * D) * ((len / L) ^ 2 * L) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hLen (by positivity)
  apply (replacementArcDiscrepancy_secondMoment_le hβ hL hI hC hVar ha hab hb).trans
  change ENNReal.ofReal (C * len) + 2 * countDiscrepancySecondMoment P a b +
    ENNReal.ofReal (2 * (len / L) ^ 2) * countDiscrepancySecondMoment P 0 L ≤ _
  have hBox : countDiscrepancySecondMoment P 0 L ≤ ENNReal.ofReal (D * L) := by
    simpa only [sub_zero] using hP 0 L hL.le
  have hTwo : (2 : ℝ≥0∞) * ENNReal.ofReal (D * len) = ENNReal.ofReal (2 * D * len) := by
    rw [mul_assoc, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  calc
    _ ≤ ENNReal.ofReal (C * len) + 2 * ENNReal.ofReal (D * len) +
        ENNReal.ofReal (2 * (len / L) ^ 2) * ENNReal.ofReal (D * L) := by
      gcongr
      · exact hP a b hab
    _ ≤ ENNReal.ofReal (C * len) + ENNReal.ofReal (2 * D * len) +
        ENNReal.ofReal (2 * D * len) := by
      rw [hTwo, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * (len / L) ^ 2)]
      exact add_le_add_right (ENNReal.ofReal_le_ofReal hTail) _
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      change C * len + 2 * D * len + 2 * D * len = (C + 4 * D) * len
      ring

end

end SineBetaDLR

end
