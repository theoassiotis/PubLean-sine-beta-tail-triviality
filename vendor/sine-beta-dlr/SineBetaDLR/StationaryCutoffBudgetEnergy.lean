module

public import SineBetaDLR.PointEnergyMeasurability
public import SineBetaDLR.StationaryStripErgodic

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaDLR

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem continuous_ereal_sub_real (b : ℝ) : Continuous (fun x : EReal => x - (b : EReal)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hp : ContinuousAt (fun y : EReal => (y, ((-b : ℝ) : EReal))) x :=
    continuousAt_id.prodMk continuousAt_const
  have ha : ContinuousAt (fun p : EReal × EReal => p.1 + p.2) (x, ((-b : ℝ) : EReal)) :=
    EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))
  simpa only [Function.comp_def, EReal.coe_neg, sub_eq_add_neg] using ContinuousAt.comp (f := fun y : EReal => (y, ((-b : ℝ) : EReal))) (x := x) ha hp

private theorem ereal_add_real_sub_real (x : EReal) (a b : ℝ) :
    x + (a : EReal) - (b : EReal) = x + ((a - b : ℝ) : EReal) := by
  rw [EReal.coe_sub]
  simp only [sub_eq_add_neg, add_assoc]

/-- The checked planar comparison gives a uniform lower bound for the
renormalized cutoff energies, including the infinite case. -/
theorem DivergenceCompatible.electricCutoffLowerBound_le_cutoffEnergy {q ε : ℝ}
    {γ : Configuration} {E : Plane → Plane} (hD : DivergenceCompatible γ E)
    (hL : LocallyLq q E) (hq : 1 ≤ q) (hq₂ : q < 2) (hε : 0 < ε) (hε₂ : ε < 1 / 2) :
    (electricCutoffLowerBound 4 : EReal) ≤ cutoffEnergy γ E ε := by
  have hs : (1 / 2 : ℝ) ≤ Real.sqrt (1 / 2 : ℝ) := by
    apply (Real.le_sqrt (by norm_num) (by norm_num)).mpr
    norm_num
  have hFixed : (electricCutoffLowerBound 4 : EReal) ≤
      ((Real.log (1 / 2 : ℝ) - 4 * (1 / 2 : ℝ) : ℝ) : EReal) := by
    apply EReal.coe_le_coe_iff.mpr
    unfold electricCutoffLowerBound
    linarith
  have hcmp := hD.cutoffEnergy_le_add hL hq hq₂ hε hε₂
  rw [EReal.coe_sub] at hFixed
  exact hFixed.trans (EReal.sub_le_of_le_add
    ((log_le_cutoffEnergy γ E (1 / 2)).trans hcmp))

private theorem shifted_raw_budget {μ : Measure Ω} [IsProbabilityMeasure μ]
    (u : Ω → ℝ≥0∞) {b c C : ℝ} (hcb : c ≤ b)
    (hLower : ∀ᵐ x ∂μ, (b : EReal) ≤ (u x : EReal) + (c : EReal))
    (hBudget : ((∫⁻ x, u x ∂μ) : EReal) + (c : EReal) ≤ (C : EReal)) :
    b ≤ C ∧
    (∫⁻ x, ((u x : EReal) + (c : EReal) - (b : EReal)).toENNReal ∂μ) ≤
      ENNReal.ofReal (C - b) := by
  have hd : 0 ≤ b - c := sub_nonneg.mpr hcb
  let D := ENNReal.ofReal (b - c)
  have hDE : (D : EReal) = ((b - c : ℝ) : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left hd]
  have hD : ∀ᵐ x ∂μ, D ≤ u x := by
    filter_upwards [hLower] with x hx
    apply EReal.coe_ennreal_le_coe_ennreal_iff.mp
    rw [hDE, EReal.coe_sub]
    exact EReal.sub_le_of_le_add hx
  have hDExpect : D ≤ ∫⁻ x, u x ∂μ := by
    simpa only [lintegral_const, measure_univ, mul_one] using lintegral_mono_ae hD
  have hBudgetRaw : ((∫⁻ x, u x ∂μ) : EReal) ≤ ((C - c : ℝ) : EReal) := by
    rw [EReal.coe_sub]
    exact (EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _))
      (Or.inl (EReal.coe_ne_top _))).mpr hBudget
  have hC : b ≤ C := by
    have h : (D : EReal) ≤ ((C - c : ℝ) : EReal) :=
      (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hDExpect).trans hBudgetRaw
    rw [hDE] at h
    exact (sub_le_sub_iff_right c).mp (EReal.coe_le_coe_iff.mp h)
  refine ⟨hC, ?_⟩
  have hRaw : (∫⁻ x, u x ∂μ) ≤ ENNReal.ofReal (C - c) := by
    simpa only [EReal.toENNReal_coe, EReal.real_coe_toENNReal] using
      EReal.toENNReal_le_toENNReal hBudgetRaw
  have hShift (x : Ω) : ((u x : EReal) + (c : EReal) - (b : EReal)).toENNReal = u x - D := by
    rw [ereal_add_real_sub_real, show c - b = -(b - c) by ring, EReal.coe_neg,
      ← sub_eq_add_neg, EReal.toENNReal_sub (EReal.coe_nonneg.mpr hd),
      EReal.toENNReal_coe, EReal.real_coe_toENNReal]
  simp_rw [hShift]
  rw [lintegral_sub measurable_const (by simp) hD, lintegral_const, measure_univ, mul_one]
  calc
    _ ≤ ENNReal.ofReal (C - c) - D := tsub_le_tsub_right hRaw _
    _ = _ := by
      rw [← ENNReal.ofReal_sub _ hd]
      congr 1
      ring

/-- A signed expected cutoff budget survives the one-sided limit for a
single common compatible field and bounds the original process energy. -/
theorem processEnergy_le_of_cutoffBudgets {q : ℝ} (hq : 1 ≤ q) (hq₂ : q < 2)
    (P : PointProcess) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {γ : Ω → Configuration} (hγ : Measurable γ)
    (hLaw : μ.map γ = (P : Measure Configuration))
    {E : Ω → Plane → Plane}
    (hCompat : ∀ᵐ x ∂μ, LocallyLq q (E x) ∧ DivergenceCompatible (γ x) (E x))
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝[>] (0 : ℝ)))
    {u : ℕ → Ω → ℝ≥0∞} (hMeas : ∀ n, Measurable (u n))
    (hEq : ∀ n, ∀ᵐ x ∂μ, cutoffEnergy (γ x) (E x) (ε n) =
      (u n x : EReal) + (Real.log (ε n) : EReal))
    {C : ℝ}
    (hBudget : ∀ᶠ n : ℕ in atTop,
      ((∫⁻ x, u n x ∂μ) : EReal) + (Real.log (ε n) : EReal) ≤ (C : EReal)) :
    processEnergy q P ≤ (C : EReal) := by
  let : Fact (1 ≤ ENNReal.ofReal q) := ⟨by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hq⟩
  let B := electricCutoffLowerBound 4
  let v (n : ℕ) (x : Ω) : ℝ≥0∞ := ((u n x : EReal) + (Real.log (ε n) : EReal) - (B : EReal)).toENNReal
  have hv (n : ℕ) : Measurable (v n) :=
    (((hMeas n).coe_ereal_ennreal.add_const _).sub_const _).ereal_toENNReal
  have hsmall : ∀ᶠ n : ℕ in atTop, 0 < ε n ∧ ε n < 1 / 2 :=
    (hε.eventually self_mem_nhdsWithin).and
      ((hε.mono_right nhdsWithin_le_nhds).eventually (Iio_mem_nhds (by norm_num)))
  have hlog : ∀ᶠ n : ℕ in atTop, Real.log (ε n) ≤ B :=
    (Real.tendsto_log_nhdsGT_zero.comp hε).eventually (eventually_le_atBot B)
  have hV : ∀ᶠ n : ℕ in atTop, B ≤ C ∧ (∫⁻ x, v n x ∂μ) ≤ ENNReal.ofReal (C - B) := by
    filter_upwards [hsmall, hlog, hBudget] with n hn hl hb
    apply shifted_raw_budget (u n) hl _ hb
    filter_upwards [hCompat, hEq n] with x hx hEx
    rw [← hEx]
    exact hx.2.electricCutoffLowerBound_le_cutoffEnergy hx.1 hq hq₂ hn.1 hn.2
  have hBC : B ≤ C := (hV.exists.choose_spec).1
  have hEnergyLower := pointEnergy_ge_electricCutoffLowerBound hq hq₂
  have hPoint := aemeasurable_pointEnergy q hq hq₂ (P : Measure Configuration)
  have hShiftPoint : AEMeasurable (fun z => (pointEnergy q z - (B : EReal)).toENNReal) (μ.map γ) := by
    rw [hLaw]
    exact (hPoint.sub_const _).ereal_toENNReal
  have hDom : ∀ᵐ x ∂μ, (pointEnergy q (γ x) - (B : EReal)).toENNReal ≤
      liminf (fun n => v n x) atTop := by
    have hAll : ∀ᵐ x ∂μ, ∀ n, cutoffEnergy (γ x) (E x) (ε n) =
        (u n x : EReal) + (Real.log (ε n) : EReal) := ae_all_iff.mpr hEq
    filter_upwards [hCompat, hAll] with x hx he
    let L := liminf (cutoffEnergy (γ x) (E x)) (𝓝[>] (0 : ℝ))
    have hLim : IsFieldEnergy (γ x) (E x) L := hx.2.tendsto_cutoffEnergy hx.1 hq hq₂
    have hT := ((EReal.continuous_toENNReal.comp (continuous_ereal_sub_real B)).tendsto L).comp
      (hLim.comp hε)
    have hT' : Tendsto (fun n => v n x) atTop (𝓝 ((L - (B : EReal)).toENNReal)) := by
      apply hT.congr'
      exact Eventually.of_forall fun n => by
        change (cutoffEnergy (γ x) (E x) (ε n) - (B : EReal)).toENNReal = v n x
        rw [he n]
    have hLE : pointEnergy q (γ x) ≤ L := sInf_le ⟨E x, hx.1, hx.2, hLim⟩
    rw [hT'.liminf_eq]
    exact EReal.toENNReal_le_toENNReal (EReal.sub_le_sub hLE le_rfl)
  have hExpected : (∫⁻ z, (pointEnergy q z - (B : EReal)).toENNReal ∂(P : Measure Configuration)) ≤
      ENNReal.ofReal (C - B) := by
    rw [← hLaw, lintegral_map' hShiftPoint hγ.aemeasurable]
    calc
      _ ≤ ∫⁻ x, liminf (fun n => v n x) atTop ∂μ := lintegral_mono_ae hDom
      _ ≤ liminf (fun n => ∫⁻ x, v n x ∂μ) atTop := lintegral_liminf_le hv
      _ ≤ liminf (fun _ : ℕ => ENNReal.ofReal (C - B)) atTop :=
        liminf_le_liminf (hV.mono fun _ hn => hn.2)
      _ = _ := liminf_const _
  rw [processEnergy_eq_shifted_lintegral q P B hPoint hEnergyLower]
  calc
    _ ≤ (ENNReal.ofReal (C - B) : EReal) + (B : EReal) :=
      add_le_add (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hExpected) le_rfl
    _ = _ := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left (sub_nonneg.mpr hBC),
        ← EReal.coe_add, sub_add_cancel]

/-- The local square observables used in Definition 2.6, including the
electrostatic factor `(2π)⁻¹` and the actual truncation of one common field. -/
def scaledCutoffSquareField (γ : Ω → Configuration) (E : Ω → Plane → Plane)
    (ε : ℝ) (z : Ω × Plane) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 * Real.pi)⁻¹) * ENNReal.ofReal (‖truncatedField (γ z.1) (E z.1) ε z.2‖ ^ 2)

theorem measurable_scaledCutoffSquareField {γ : Ω → Configuration} (hγ : Measurable γ)
    {E : Ω → Plane → Plane} (hE : Measurable (Function.uncurry E)) (ε : ℝ) :
    Measurable (scaledCutoffSquareField γ E ε) := by
  have hCorrection : Measurable (fun z : Ω × Plane => cutoffCorrection (γ z.1) ε z.2) :=
    (measurable_cutoffCorrection ε).comp ((hγ.comp measurable_fst).prodMk measurable_snd)
  have hTruncated : Measurable (fun z : Ω × Plane => truncatedField (γ z.1) (E z.1) ε z.2) :=
    hE.sub hCorrection
  exact (hTruncated.norm.pow_const 2).ennreal_ofReal.const_mul _

omit [MeasurableSpace Ω] in
theorem stripEnergy_eq_closedStripAverage_add_log {γ : Ω → Configuration}
    {E : Ω → Plane → Plane} (x : Ω) (ε : ℝ) {R : ℝ} (hR : 0 < R) :
    stripEnergy (γ x) (E x) ε R =
      (closedStripAverage (scaledCutoffSquareField γ E ε) R x : EReal) + (Real.log ε : EReal) := by
  rw [closedStripAverage_eq_length hR]
  simp only [scaledCutoffSquareField]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    ← ENNReal.ofReal_inv_of_pos (by positivity : 0 < 2 * R),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (by positivity : 0 ≤ 2 * R))]
  rfl

omit [MeasurableSpace Ω] in
/-- The literal real-radii strip limsup commutes with the finite logarithmic
offset. The normalization is checked before taking the limit. -/
theorem cutoffEnergy_eq_limsup_scaledCutoffSquareField (γ : Ω → Configuration)
    (E : Ω → Plane → Plane) (x : Ω) (ε : ℝ) :
    cutoffEnergy (γ x) (E x) ε =
      ((limsup (fun R : ℝ => closedStripAverage (scaledCutoffSquareField γ E ε) R x) atTop :
        ℝ≥0∞) : EReal) + (Real.log ε : EReal) := by
  let f (R : ℝ) := closedStripAverage (scaledCutoffSquareField γ E ε) R x
  let H (s : ℝ≥0∞) := (s : EReal) + (Real.log ε : EReal)
  have hMono : Monotone H :=
    fun _ _ h => add_le_add (EReal.coe_ennreal_strictMono.monotone h) le_rfl
  have hCont : Continuous H := by
    simpa only [Function.comp_def, H, EReal.coe_neg, sub_eq_add_neg, neg_neg] using
      (continuous_ereal_sub_real (-Real.log ε)).comp continuous_coe_ennreal_ereal
  have heq : stripEnergy (γ x) (E x) ε =ᶠ[atTop] H ∘ f := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    exact stripEnergy_eq_closedStripAverage_add_log x ε (zero_lt_one.trans_le hR)
  rw [cutoffEnergy, limsup_congr heq]
  exact (hMono.map_limsup_of_continuousAt f hCont.continuousAt).symm

/-- Uniform signed unit-cell budgets suffice for the exact stationary process
energy. Only the squared truncations need integer product-a.e. covariance.
One field is used across all radii and all cutoffs. -/
theorem processEnergy_le_of_integerStationaryCutoffBudgets {q : ℝ} (hq : 1 ≤ q) (hq₂ : q < 2)
    (P : PointProcess) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {γ : Ω → Configuration} (hγ : Measurable γ)
    (hLaw : μ.map γ = (P : Measure Configuration))
    {E : Ω → Plane → Plane} (hE : Measurable (Function.uncurry E))
    (hCompat : ∀ᵐ x ∂μ, LocallyLq q (E x) ∧ DivergenceCompatible (γ x) (E x))
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝[>] (0 : ℝ)))
    (act : ℤ → Ω → Ω) (hMeas : ∀ j, Measurable (act j))
    (hZero : ∀ x, act 0 x = x) (hAdd : ∀ s t x, act s (act t x) = act (s + t) x)
    (hStat : ∀ j, μ.map (act j) = μ)
    (hCov : ∀ (n : ℕ) (j : ℤ), ∀ᵐ p ∂μ.prod (volume : Measure Plane),
      scaledCutoffSquareField γ E (ε n) (act j p.1, p.2) =
        scaledCutoffSquareField γ E (ε n) (p.1, p.2 + onAxis (j : ℝ)))
    {C : ℝ}
    (hBudget : ∀ᶠ n : ℕ in atTop,
      ((∫⁻ x, horizontalCellMass (scaledCutoffSquareField γ E (ε n)) x 0 1 ∂μ) : EReal) +
        (Real.log (ε n) : EReal) ≤ (C : EReal)) :
    processEnergy q P ≤ (C : EReal) := by
  let F (n : ℕ) := scaledCutoffSquareField γ E (ε n)
  let u (n : ℕ) (x : Ω) := limsup (fun R : ℝ => closedStripAverage (F n) R x) atTop
  have hF (n : ℕ) : Measurable (F n) := measurable_scaledCutoffSquareField hγ hE (ε n)
  refine processEnergy_le_of_cutoffBudgets hq hq₂ P hγ hLaw hCompat hε
    (u := u) (fun n => measurable_limsup_closedStripAverage (hF n)) ?_ ?_
  · intro n
    exact Eventually.of_forall (fun x => cutoffEnergy_eq_limsup_scaledCutoffSquareField γ E x (ε n))
  · filter_upwards [hBudget] with n hn
    have hFinite : (∫⁻ x, horizontalCellMass (F n) x 0 1 ∂μ) ≠ ⊤ := by
      intro ht
      change ((∫⁻ x, horizontalCellMass (F n) x 0 1 ∂μ) : EReal) +
        (Real.log (ε n) : EReal) ≤ (C : EReal) at hn
      rw [ht, EReal.coe_ennreal_top, EReal.top_add_coe] at hn
      exact (EReal.coe_lt_top C).not_ge hn
    have hBound := lintegral_limsup_closedStripAverage_le_of_integerShifts act hMeas hZero hAdd
      hStat (hF n) (hCov n) hFinite
    exact (add_le_add (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hBound) le_rfl).trans hn

/-- Unit-cell budgets for a real horizontal action used at integer shifts. -/
theorem processEnergy_le_of_stationaryCutoffBudgets {q : ℝ} (hq : 1 ≤ q) (hq₂ : q < 2)
    (P : PointProcess) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {γ : Ω → Configuration} (hγ : Measurable γ)
    (hLaw : μ.map γ = (P : Measure Configuration))
    {E : Ω → Plane → Plane} (hE : Measurable (Function.uncurry E))
    (hCompat : ∀ᵐ x ∂μ, LocallyLq q (E x) ∧ DivergenceCompatible (γ x) (E x))
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝[>] (0 : ℝ)))
    (A : StationaryFieldAverages.HorizontalAction Ω)
    (hStat : ∀ j : ℤ, μ.map (A.act (j : ℝ)) = μ)
    (hCov : ∀ (n : ℕ) (j : ℤ), ∀ᵐ p ∂μ.prod (volume : Measure Plane),
      scaledCutoffSquareField γ E (ε n) (A.act (j : ℝ) p.1, p.2) =
        scaledCutoffSquareField γ E (ε n) (p.1, p.2 + onAxis (j : ℝ)))
    {C : ℝ}
    (hBudget : ∀ᶠ n : ℕ in atTop,
      ((∫⁻ x, horizontalCellMass (scaledCutoffSquareField γ E (ε n)) x 0 1 ∂μ) : EReal) +
        (Real.log (ε n) : EReal) ≤ (C : EReal)) :
    processEnergy q P ≤ (C : EReal) :=
  processEnergy_le_of_integerStationaryCutoffBudgets hq hq₂ P hγ hLaw hE hCompat hε
    (fun j => A.act (j : ℝ)) (fun _ => A.measurable_fixed _)
    (fun x => by simpa only [Int.cast_zero] using A.zero_act x)
    (fun s t x => by simpa only [Int.cast_add] using A.add_act (s : ℝ) (t : ℝ) x)
    hStat hCov hBudget

end

end SineBetaDLR

end
