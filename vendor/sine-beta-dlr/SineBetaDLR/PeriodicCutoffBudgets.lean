module

public import SineBetaDLR.StationaryCutoffBudgetEnergy
public import SineBetaDLR.PeriodicElectricCompatibilityFieldProperties
public import SineBetaDLR.PeriodicEnergyDyson
public import SineBetaDLR.FieldTranslations
public import SineBetaDLR.PeriodicElectricEnergyIdentityCell
public import SineBetaDLR.CircularGapPalmLaw

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaDLR

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Integer shift covariance and stationarity make the expected mass in a
length-N cell exactly N times its expected mass in a unit cell. -/
theorem lintegral_horizontalCellMass_nat_eq_mul {μ : Measure Ω}
    (A : StationaryFieldAverages.HorizontalAction Ω)
    (hStat : ∀ j : ℤ, μ.map (A.act (j : ℝ)) = μ)
    {F : Ω × Plane → ℝ≥0∞} (hF : Measurable F)
    (hCov : ∀ j : ℤ, ∀ᵐ p ∂μ.prod (volume : Measure Plane),
      F (A.act (j : ℝ) p.1, p.2) = F (p.1, p.2 + onAxis (j : ℝ))) (N : ℕ) :
    (∫⁻ x, horizontalCellMass F x 0 (N : ℝ) ∂μ) =
      (N : ℝ≥0∞) * ∫⁻ x, horizontalCellMass F x 0 1 ∂μ := by
  have hUnit (n : ℕ) :
      (∫⁻ x, horizontalCellMass F x (n : ℝ) ((n : ℝ) + 1) ∂μ) =
        ∫⁻ x, horizontalCellMass F x 0 1 ∂μ := by
    calc
      _ = ∫⁻ x, horizontalCellMass F (A.act (n : ℝ) x) 0 1 ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [Measure.ae_ae_of_ae_prod (hCov (n : ℤ))] with x hx
        have h := horizontalCellMass_shift_eq hF ((n : ℤ) : ℝ) 0 1 hx
        simpa only [Int.cast_natCast, zero_add, add_comm (1 : ℝ)] using h.symm
      _ = _ := by
        rw [← lintegral_map (measurable_horizontalCellMass hF 0 1) (A.measurable_fixed _),
          ← Int.cast_natCast, hStat]
  induction N with
  | zero => simp [horizontalCellMass]
  | succ n ih =>
    have hJoin (x : Ω) :
        horizontalCellMass F x 0 (n : ℝ) + horizontalCellMass F x (n : ℝ) ((n : ℝ) + 1) =
          horizontalCellMass F x 0 ((n : ℝ) + 1) :=
      horizontalCellMass_join F x (Nat.cast_nonneg _) (by linarith)
    simp_rw [Nat.cast_succ, ← hJoin]
    rw [lintegral_add_left (measurable_horizontalCellMass hF 0 n), ih, hUnit, add_mul, one_mul]

private theorem horizontalCellMass_period_blocks {F : Ω × Plane → ℝ≥0∞}
    (hF : Measurable F) (x : Ω) {p : ℝ} (hp : 0 < p)
    (hPer : ∀ᵐ X ∂(volume : Measure Plane), F (x, X + onAxis p) = F (x, X))
    (n : ℕ) :
    horizontalCellMass F x (-(n : ℝ) * p) ((n : ℝ) * p) =
      (2 * (n : ℝ≥0∞)) * horizontalCellMass F x 0 p := by
  let m (a b : ℝ) := horizontalCellMass F x a b
  have hstep (a b : ℝ) : m a b = m (a + p) (b + p) :=
    horizontalCellMass_shift_eq hF p a b (by
      filter_upwards [hPer] with X hX
      exact hX.symm)
  have hShift (n : ℕ) (a b : ℝ) : m (a + n * p) (b + n * p) = m a b := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp_rw [Nat.cast_succ, show ∀ t : ℝ, t + ((n : ℝ) + 1) * p = (t + n * p) + p from
        fun _ => by ring]
      rw [← hstep, ih]
  have hpₙ (n : ℕ) : m 0 (n * p) = (n : ℝ≥0∞) * m 0 p := by
    induction n with
    | zero =>
      simp only [Nat.cast_zero, zero_mul]
      change (∫⁻ X in (fun X : Plane => X 0) ⁻¹' Ico (0 : ℝ) 0, F (x, X)) = 0
      rw [Set.Ico_self, Set.preimage_empty, Measure.restrict_empty, lintegral_zero_measure]
    | succ n ih =>
      have hOne : m ((n : ℝ) * p) ((n + 1 : ℝ) * p) = m 0 p := by
        simpa only [zero_add, add_mul, one_mul, add_comm p] using hShift n 0 p
      have hJoin : m 0 ((n : ℝ) * p) + m ((n : ℝ) * p) (((n : ℝ) + 1) * p) =
          m 0 (((n : ℝ) + 1) * p) :=
        horizontalCellMass_join F x (by positivity)
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hp.le)
      rw [Nat.cast_succ, ← hJoin, ih, hOne, Nat.cast_succ, add_mul, one_mul]
  have hmₙ (n : ℕ) : m (-(n : ℝ) * p) 0 = (n : ℝ≥0∞) * m 0 p := by
    have h := hShift n (-(n : ℝ) * p) 0
    rw [show -(n : ℝ) * p + (n : ℝ) * p = 0 by ring, zero_add, hpₙ] at h
    exact h.symm
  rw [← horizontalCellMass_join F x (b := 0)
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hp.le)
    (by positivity)]
  change m (-(n : ℝ) * p) 0 + m 0 ((n : ℝ) * p) = _
  rw [hmₙ, hpₙ, ← two_mul, mul_assoc]

/-- A periodic nonnegative section has a real-radii upper strip mean equal
to its single-period mass divided by the length. Infinite mass is allowed. -/
theorem limsup_closedStripAverage_eq_periodicCellMass {F : Ω × Plane → ℝ≥0∞}
    (hF : Measurable F) (x : Ω) {p : ℝ} (hp : 0 < p)
    (hPer : ∀ᵐ X ∂(volume : Measure Plane), F (x, X + onAxis p) = F (x, X)) :
    limsup (fun R : ℝ => closedStripAverage F R x) atTop =
      (ENNReal.ofReal p)⁻¹ * horizontalCellMass F x 0 p := by
  let a (R : ℝ) := closedStripAverage F R x
  have hMul : Tendsto (fun R : ℝ => p * R) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hp).mpr tendsto_id
  have hDiv : Tendsto (fun R : ℝ => R / p) atTop atTop :=
    (tendsto_div_const_atTop_of_pos hp).mpr tendsto_id
  have hScale : limsup a atTop = limsup (fun R : ℝ => a (p * R)) atTop := by
    apply le_antisymm _ (hMul.limsup_comp_le_limsup (u := a))
    have h := hDiv.limsup_comp_le_limsup (u := fun R : ℝ => a (p * R))
    have hId : (fun R : ℝ => a (p * (R / p))) = a := by
      funext R
      congr 1
      field_simp
    simpa only [Function.comp_def, hId] using h
  let F₀ (R : ℝ) := (ENNReal.ofReal (2 * p))⁻¹ * (∫⁻ X in strip (p * R), F (x, X))
  have hF₀ : Monotone F₀ := by
    intro R S hRS
    apply mul_le_mul' le_rfl
    apply lintegral_mono_set
    intro X hX
    have h := mul_le_mul_of_nonneg_left hRS hp.le
    exact ⟨(neg_le_neg h).trans hX.1, hX.2.trans h⟩
  have hAt (R : ℝ) (hR : 0 < R) :
      a (p * R) = (ENNReal.ofReal R)⁻¹ * F₀ R := by
    have hEq : (ENNReal.ofReal (2 * (p * R)))⁻¹ =
        (ENNReal.ofReal R)⁻¹ * (ENNReal.ofReal (2 * p))⁻¹ := by
      rw [← ENNReal.ofReal_inv_of_pos (by positivity : 0 < 2 * (p * R)),
        ← ENNReal.ofReal_inv_of_pos hR, ← ENNReal.ofReal_inv_of_pos (by positivity : 0 < 2 * p),
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hR.le)]
      congr 1
      field_simp
    dsimp only [a, F₀]
    rw [closedStripAverage_eq_length (mul_pos hp hR), hEq, mul_assoc]
  have hReal : (fun R : ℝ => a (p * R)) =ᶠ[atTop] fun R : ℝ => (ENNReal.ofReal R)⁻¹ * F₀ R := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    exact hAt R (zero_lt_one.trans_le hR)
  have hNat : (fun n : ℕ => (ENNReal.ofReal (n : ℝ))⁻¹ * F₀ (n : ℝ)) =ᶠ[atTop] fun _ : ℕ =>
      (ENNReal.ofReal p)⁻¹ * horizontalCellMass F x 0 p := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [← hAt _ hn']
    dsimp only [a]
    rw [closedStripAverage_eq_length (mul_pos hp hn'), lintegral_closedStrip_eq_horizontalCellMass,
      show p * (n : ℝ) = (n : ℝ) * p by ring, ← neg_mul,
      horizontalCellMass_period_blocks hF x hp hPer n, ← mul_assoc]
    congr 1
    rw [← ENNReal.ofReal_inv_of_pos (by positivity : 0 < 2 * ((n : ℝ) * p)),
      ← ENNReal.ofReal_inv_of_pos hp]
    have hcoeff : (2 * (n : ℝ≥0∞)) = ENNReal.ofReal (2 * (n : ℝ)) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
    rw [hcoeff, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  change limsup a atTop = _
  rw [hScale, limsup_congr hReal, limsup_normalized_monotone_natCast F₀ hF₀,
    limsup_congr hNat, limsup_const]

/-- Exact identification of the renormalized cutoff with a single period
average for the original, real-radii strip convention. -/
theorem cutoffEnergy_eq_periodicCellMass_add_log {γ : Ω → Configuration} (hγ : Measurable γ)
    {E : Ω → Plane → Plane} (hE : Measurable (Function.uncurry E))
    (x : Ω) (ε : ℝ) {p : ℝ} (hp : 0 < p)
    (hPer : ∀ᵐ X ∂(volume : Measure Plane),
      scaledCutoffSquareField γ E ε (x, X + onAxis p) = scaledCutoffSquareField γ E ε (x, X)) :
    cutoffEnergy (γ x) (E x) ε =
      (((ENNReal.ofReal p)⁻¹ * horizontalCellMass (scaledCutoffSquareField γ E ε) x 0 p : ℝ≥0∞) :
        EReal) + (Real.log ε : EReal) := by
  rw [cutoffEnergy_eq_limsup_scaledCutoffSquareField γ E x ε,
    limsup_closedStripAverage_eq_periodicCellMass (measurable_scaledCutoffSquareField hγ hE ε) x hp hPer]

/-- A sufficiently small cutoff upper bound gives an upper bound at every
positive cutoff by the checked planar comparison. -/
theorem DivergenceCompatible.cutoffEnergy_le_of_eventually_upper {q ε w : ℝ}
    {γ : Configuration} {E : Plane → Plane} (hD : DivergenceCompatible γ E)
    (hL : LocallyLq q E) (hq : 1 ≤ q) (hq₂ : q < 2) (hε : 0 < ε)
    (hSmall : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ), cutoffEnergy γ E η ≤ ((w + 4 * η : ℝ) : EReal)) :
    cutoffEnergy γ E ε ≤ ((w + 4 * ε : ℝ) : EReal) := by
  have hc : Continuous (fun η : ℝ => w + 4 * η + 4 * ε) := by fun_prop
  have hT : Tendsto (fun η : ℝ => ((w + 4 * η + 4 * ε : ℝ) : EReal))
      (𝓝[>] (0 : ℝ)) (𝓝 ((w + 4 * ε : ℝ) : EReal)) := by
    apply EReal.tendsto_coe.mpr
    simpa only [mul_zero, add_zero] using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hT
  filter_upwards [hSmall, self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hε)]
    with η hη hpos hlt
  rw [EReal.coe_add]
  exact (hD.cutoffEnergy_le_add hL hq hq₂ hpos hlt).trans (add_le_add hη le_rfl)

/-- A convergent small-cutoff period bound and the stationarity of a
periodic field law give the exact expected signed unit-cell budget.
The error is `4 * ε` at every positive cutoff. -/
theorem expected_unitCutoffBudget_le_of_periodicCellBudget {q : ℝ}
    (hq : 1 ≤ q) (hq₂ : q < 2)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {γ : Ω → Configuration} (hγ : Measurable γ)
    {E : Ω → Plane → Plane} (hE : Measurable (Function.uncurry E))
    (hCompat : ∀ᵐ x ∂μ, LocallyLq q (E x) ∧ DivergenceCompatible (γ x) (E x))
    (A : StationaryFieldAverages.HorizontalAction Ω) (hStat : ∀ j : ℤ, μ.map (A.act (j : ℝ)) = μ)
    {N : ℕ} (hN : 0 < N)
    (hPer : ∀ᵐ x ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᵐ X ∂(volume : Measure Plane),
      scaledCutoffSquareField γ E ε (x, X + onAxis (N : ℝ)) =
        scaledCutoffSquareField γ E ε (x, X))
    {w : Ω → ℝ} (hW : Integrable w μ) {C : ℝ} (hAvg : (∫ x, w x ∂μ) ≤ C)
    (hSmall : ∀ᵐ x ∂μ, ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ),
      (((N : ℝ≥0∞)⁻¹ * horizontalCellMass (scaledCutoffSquareField γ E η) x 0 (N : ℝ) :
        ℝ≥0∞) : EReal) + (Real.log η : EReal) ≤ ((w x + 4 * η : ℝ) : EReal))
    {ε : ℝ} (hε : 0 < ε)
    (hCov : ∀ j : ℤ, ∀ᵐ p ∂μ.prod (volume : Measure Plane),
      scaledCutoffSquareField γ E ε (A.act (j : ℝ) p.1, p.2) =
        scaledCutoffSquareField γ E ε (p.1, p.2 + onAxis (j : ℝ))) :
    ((∫⁻ x, horizontalCellMass (scaledCutoffSquareField γ E ε) x 0 1 ∂μ) : EReal) +
        (Real.log ε : EReal) ≤ ((C + 4 * ε : ℝ) : EReal) := by
  let F := scaledCutoffSquareField γ E ε
  have hF : Measurable F := measurable_scaledCutoffSquareField hγ hE ε
  let u (x : Ω) := (N : ℝ≥0∞)⁻¹ * horizontalCellMass F x 0 (N : ℝ)
  have hPoint : ∀ᵐ x ∂μ, (u x : EReal) + (Real.log ε : EReal) ≤ ((w x + 4 * ε : ℝ) : EReal) := by
    filter_upwards [hCompat, hPer, hSmall] with x hCx hPx hSx
    have hsmallCutoff : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ),
        cutoffEnergy (γ x) (E x) η ≤ ((w x + 4 * η : ℝ) : EReal) := by
      filter_upwards [hSx, (self_mem_nhdsWithin : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ), η ∈ Ioi 0)]
        with η hη hPos
      rw [cutoffEnergy_eq_periodicCellMass_add_log hγ hE x η (Nat.cast_pos.mpr hN)
        (hPx η hPos), ENNReal.ofReal_natCast]
      exact hη
    have h := hCx.2.cutoffEnergy_le_of_eventually_upper hCx.1 hq hq₂ hε hsmallCutoff
    rw [cutoffEnergy_eq_periodicCellMass_add_log hγ hE x ε (Nat.cast_pos.mpr hN)
      (hPx ε hε), ENNReal.ofReal_natCast] at h
    exact h
  let b (x : Ω) := w x + 4 * ε - Real.log ε
  have hb : Integrable b μ := (hW.add (integrable_const _)).sub (integrable_const _)
  have hbNonneg : ∀ᵐ x ∂μ, 0 ≤ b x := by
    filter_upwards [hPoint] with x hx
    apply EReal.coe_nonneg.mp
    change (0 : EReal) ≤ ((w x + 4 * ε - Real.log ε : ℝ) : EReal)
    rw [EReal.coe_sub]
    apply (EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))).mpr
    rw [zero_add]
    exact (le_add_of_nonneg_left (EReal.coe_ennreal_nonneg (u x))).trans hx
  have hExpected : (∫⁻ x, u x ∂μ) ≤ ENNReal.ofReal (∫ x, b x ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hb hbNonneg]
    apply lintegral_mono_ae
    filter_upwards [hPoint] with x hx
    have h : (u x : EReal) ≤ (b x : EReal) := by
      dsimp only [b]
      rw [EReal.coe_sub]
      exact (EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _))
        (Or.inl (EReal.coe_ne_top _))).mpr hx
    simpa only [EReal.toENNReal_coe, EReal.real_coe_toENNReal] using EReal.toENNReal_le_toENNReal h
  have hUnit : (∫⁻ x, u x ∂μ) = ∫⁻ x, horizontalCellMass F x 0 1 ∂μ := by
    simp_rw [u, lintegral_const_mul _ (measurable_horizontalCellMass hF 0 (N : ℝ))]
    rw [lintegral_horizontalCellMass_nat_eq_mul A hStat hF hCov, ← mul_assoc,
      ENNReal.inv_mul_cancel (by exact_mod_cast hN.ne') (by simp), one_mul]
  have hbEval : (∫ x, b x ∂μ) = (∫ x, w x ∂μ) + 4 * ε - Real.log ε := by
    let c : Ω → ℝ := fun _ => 4 * ε
    let d : Ω → ℝ := fun _ => Real.log ε
    have hc : Integrable c μ := integrable_const _
    have hd : Integrable d μ := integrable_const _
    calc
      _ = (∫ x, (w + c) x ∂μ) - ∫ x, d x ∂μ := integral_sub (hW.add hc) hd
      _ = _ := by
        simp only [Pi.add_apply, integral_add hW hc, c, d, integral_const, probReal_univ,
          one_smul]
  calc
    _ = ((∫⁻ x, u x ∂μ) : EReal) + (Real.log ε : EReal) := by rw [hUnit]
    _ ≤ (ENNReal.ofReal (∫ x, b x ∂μ) : EReal) + (Real.log ε : EReal) :=
      add_le_add (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hExpected) le_rfl
    _ = (((∫ x, w x ∂μ) + 4 * ε : ℝ) : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left (integral_nonneg_of_ae hbNonneg), hbEval,
        ← EReal.coe_add, sub_add_cancel]
    _ ≤ _ := EReal.coe_le_coe_iff.mpr (add_le_add_left hAvg _)

                                                                                            
def centeredPeriodicTuple (N : ℕ) (hN : 0 < N) (θ : Fin N → CircularAngle) : Fin N → ℝ :=
  fun i => centeredCircleRepresentative (N : ℝ) (Nat.cast_pos.mpr hN) (rescaleCircularAngle N hN (θ i))

theorem measurable_centeredPeriodicTuple (N : ℕ) (hN : 0 < N) :
    Measurable (centeredPeriodicTuple N hN) := by
  apply measurable_pi_iff.mpr
  intro i
  exact (measurable_centeredCircleRepresentative _ _).comp
    ((measurable_rescaleCircularAngle N hN).comp (measurable_pi_apply i))

theorem centeredPeriodicTuple_mem (N : ℕ) (hN : 0 < N) (θ : Fin N → CircularAngle) (i : Fin N) :
    centeredPeriodicTuple N hN θ i ∈ periodicCell (N : ℝ) :=
  centeredCircleRepresentative_mem _ _ _

@[simp] theorem coe_centeredPeriodicTuple (N : ℕ) (hN : 0 < N) (θ : Fin N → CircularAngle)
    (i : Fin N) : (centeredPeriodicTuple N hN θ i : AddCircle (N : ℝ)) =
      rescaleCircularAngle N hN (θ i) :=
  coe_centeredCircleRepresentative _ _ _

theorem centeredPeriodicTuple_quotient (N : ℕ) (hN : 0 < N) (θ : Fin N → ℝ)
    (hθ : ∀ i, θ i ∈ Ico (-Real.pi) Real.pi) :
    centeredPeriodicTuple N hN (circularQuotientTuple N θ) =
      fun i => (N : ℝ) / (2 * Real.pi) * θ i := by
  funext i
  have heq : rescaleCircularAngle N hN (circularQuotientTuple N θ i) =
      (((N : ℝ) / (2 * Real.pi) * θ i : ℝ) : AddCircle (N : ℝ)) := by
    change (AddCircle.equivAddCircle _ _ _ _ (θ i : CircularAngle)) = _
    rw [AddCircle.equivAddCircle_apply_mk]
    congr 1
    ring
  unfold centeredPeriodicTuple
  rw [heq]
  exact centeredCircleRepresentative_coe _ _ (circular_scaled_tuple_mem_cell θ hθ i)

private theorem measurable_centeredPeriodicTuple_add_half (N : ℕ) (hN : 0 < N) :
    Measurable (fun θ : Fin N → CircularAngle => fun i => centeredPeriodicTuple N hN θ i + (N : ℝ) / 2) := by
  exact measurable_pi_iff.mpr (fun i =>
    ((measurable_pi_apply i).comp (measurable_centeredPeriodicTuple N hN)).add_const _)

/-- Translating the centered row by half a period gives the exact Gibbs coordinates on `[0,N)`. -/
theorem map_centeredPeriodicTuple_add_half (β : ℝ) (N : ℕ) (hN : 0 < N) :
    (circularAngleLaw β N).map
      (fun θ => fun i => centeredPeriodicTuple N hN θ i + (N : ℝ) / 2) = periodicCoordinateGibbs β N := by
  rw [circularAngleLaw, Measure.map_map (measurable_centeredPeriodicTuple_add_half N hN)
    (measurable_circularQuotientTuple N), periodicCoordinateGibbs_eq_circular_map β N hN]
  apply Measure.map_congr
  filter_upwards [ae_labelledCircularLaw_mem β N] with θ hθ
  funext i
  simp only [comp_apply, centeredPeriodicTuple_quotient N hN θ hθ, unfoldCircularTuple,
    unfoldCircularAngle]

private theorem periodicEnergyValue_add_const (N : ℕ) (hN : 0 < N) (u : Fin N → ℝ) (t : ℝ) :
    periodicEnergyValue N (fun i => u i + t) = periodicEnergyValue N u := by
  rw [periodicEnergyValue_eq_two_hamiltonian N hN, periodicEnergyValue_eq_two_hamiltonian N hN]
  simp only [periodicHamiltonianValue, periodicChord, add_sub_add_right_eq_sub]

/-- Integrability and uniform mean bound of the algebraic energy per unit length of the centered row. -/
theorem centeredPeriodicTuple_energyBudget {β : ℝ} (hβ : 0 < β) (N : ℕ) (hN : 0 < N) :
    Integrable (fun θ => periodicEnergyValue N (centeredPeriodicTuple N hN θ) / (N : ℝ))
        (circularAngleLaw β N) ∧
      (∫ θ, periodicEnergyValue N (centeredPeriodicTuple N hN θ) / (N : ℝ) ∂circularAngleLaw β N) ≤
        circularPeriodicEnergyExpectationConstant β := by
  let T (θ : Fin N → CircularAngle) := fun i => centeredPeriodicTuple N hN θ i + (N : ℝ) / 2
  have hT : MeasurePreserving T (circularAngleLaw β N) (periodicCoordinateGibbs β N) :=
    ⟨measurable_centeredPeriodicTuple_add_half N hN, map_centeredPeriodicTuple_add_half β N hN⟩
  have hRaw := integrable_periodicEnergyValue_gibbs hβ N hN
  have hEq (θ : Fin N → CircularAngle) :
      periodicEnergyValue N (T θ) = periodicEnergyValue N (centeredPeriodicTuple N hN θ) :=
    periodicEnergyValue_add_const N hN _ _
  have hRawT : Integrable (fun θ => periodicEnergyValue N (centeredPeriodicTuple N hN θ))
      (circularAngleLaw β N) := by
    have hComp := hT.integrable_comp_of_integrable hRaw
    apply hComp.congr
    exact ae_of_all _ hEq
  refine ⟨hRawT.div_const _, ?_⟩
  rw [integral_div]
  apply (div_le_iff₀ (Nat.cast_pos.mpr hN)).mpr
  calc
    (∫ θ, periodicEnergyValue N (centeredPeriodicTuple N hN θ) ∂circularAngleLaw β N) =
        ∫ u, periodicEnergyValue N u ∂periodicCoordinateGibbs β N := by
      have hMeas : AEStronglyMeasurable (periodicEnergyValue N) ((circularAngleLaw β N).map T) :=
        hT.map_eq.symm ▸ hRaw.aestronglyMeasurable
      rw [← hT.map_eq, integral_map hT.measurable.aemeasurable hMeas]
      simp only [hEq]
    _ ≤ _ := integral_periodicEnergyValue_le hβ N hN

/-- The neutral periodic planar field carried by the circular sample. -/
def periodicCircularField (N : ℕ) (hN : 0 < N) (θ : Fin N → CircularAngle) : Plane → Plane :=
  periodicPlanarField (centeredPeriodicTuple N hN θ)

set_option maxHeartbeats 600000 in
theorem measurable_periodicCircularField (N : ℕ) (hN : 0 < N) :
    Measurable (uncurry (periodicCircularField N hN)) := by
  have hTuple : Measurable (fun p : (Fin N → CircularAngle) × Plane =>
      (centeredPeriodicTuple N hN p.1, p.2)) :=
    ((measurable_centeredPeriodicTuple N hN).comp measurable_fst).prodMk measurable_snd
  change Measurable ((fun p : (Fin N → ℝ) × Plane => periodicPlanarField p.1 p.2) ∘
    (fun p : (Fin N → CircularAngle) × Plane => (centeredPeriodicTuple N hN p.1, p.2)))
  exact (measurable_periodicPlanarField N).comp hTuple

theorem periodicCircularField_compatible {q : ℝ} (hq : 0 < q) (hq₂ : q < 2)
    (N : ℕ) (hN : 0 < N) (θ : Fin N → CircularAngle) :
    LocallyLq q (periodicCircularField N hN θ) ∧
      DivergenceCompatible (periodicCircularLift N hN θ) (periodicCircularField N hN θ) :=
  ⟨locallyLq_periodicPlanarField hN hq hq₂ _, divergenceCompatible_periodicPlanarField hN _⟩

/-- Positive horizontal shift subtracts that amount from the particle positions. -/
def periodicCircularHorizontalAction (N : ℕ) (hN : 0 < N) :
    StationaryFieldAverages.HorizontalAction (Fin N → CircularAngle) where
  act t := rotateCircularAngles ((rescaleCircularAngle N hN).symm (-(t : AddCircle (N : ℝ))))
  measurable_act := by
    have hSymm : Continuous (rescaleCircularAngle N hN).symm :=
      (AddCircle.homeomorphAddCircle (2 * Real.pi) (N : ℝ) Real.two_pi_pos.ne'
        (Nat.cast_pos.mpr hN).ne').symm.continuous
    have hCast : Measurable (fun t : ℝ => (t : AddCircle (N : ℝ))) := AddCircle.measurable_mk'
    have hShift : Measurable (fun p : ℝ × (Fin N → CircularAngle) => -(p.1 : AddCircle (N : ℝ))) :=
      (hCast.comp measurable_fst).neg
    exact measurable_pi_iff.mpr (fun i => (hSymm.measurable.comp hShift).add
      ((measurable_pi_apply i).comp measurable_snd))
  zero_act θ := by
    funext i
    simp [rotateCircularAngles]
  add_act s t θ := by
    funext i
    simp only [rotateCircularAngles, AddCircle.coe_add, neg_add, map_add]
    abel

theorem periodicCircularHorizontalAction_stationary (β : ℝ) (N : ℕ) (hN : 0 < N) (t : ℝ) :
    (circularAngleLaw β N).map ((periodicCircularHorizontalAction N hN).act t) = circularAngleLaw β N :=
  circularAngleLaw_rotation_invariant β N _

theorem periodicCircularHorizontalAction_configuration (N : ℕ) (hN : 0 < N) (t : ℝ)
    (θ : Fin N → CircularAngle) :
    periodicCircularLift N hN ((periodicCircularHorizontalAction N hN).act t θ) =
      (periodicCircularLift N hN θ).translate t :=
  (periodicCircularLift_translate N hN θ t).symm

theorem periodicCircularHorizontalAction_field (N : ℕ) (hN : 0 < N) (t : ℝ)
    (θ : Fin N → CircularAngle) :
    periodicCircularField N hN ((periodicCircularHorizontalAction N hN).act t θ) =
      translateField t (periodicCircularField N hN θ) := by
  let u := centeredPeriodicTuple N hN θ
  let v := centeredPeriodicTuple N hN ((periodicCircularHorizontalAction N hN).act t θ)
  have hQuot (i : Fin N) : (v i : AddCircle (N : ℝ)) = ((u i - t : ℝ) : AddCircle (N : ℝ)) := by
    simp [v, u, periodicCircularHorizontalAction, rotateCircularAngles,
      map_add, sub_eq_add_neg, add_comm]
  have hInteger (i : Fin N) : ∃ k : ℤ, v i = (u i - t) + (k : ℝ) * N := by
    have hZero : ((v i - (u i - t) : ℝ) : AddCircle (N : ℝ)) = 0 := by
      rw [AddCircle.coe_sub, hQuot, sub_self]
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (N : ℝ)).mp hZero
    rw [zsmul_eq_mul] at hk
    exact ⟨k, by linarith⟩
  choose k hk using hInteger
  have hv : v = fun i => (u i - t) + (k i : ℝ) * N := funext hk
  funext X
  change periodicPlanarField v X = periodicPlanarField u (X + onAxis t)
  rw [hv, periodicPlanarField_add_periods hN]
  have heq : (fun i => u i - t) = fun i => u i + -t := by simp only [sub_eq_add_neg]
  have hAxis : onAxis (-t) = -onAxis t := by
    apply planeToComplex.injective
    simp only [planeToComplex_onAxis, map_neg, Complex.ofReal_neg]
  rw [heq, ← periodicPlanarField_translate u (-t) (X + onAxis t), hAxis, add_neg_cancel_right]

/-- The actual jointly sampled truncated vector field. -/
def periodicCircularCutoffField (N : ℕ) (hN : 0 < N) (ε : ℝ)
    (p : (Fin N → CircularAngle) × Plane) : Plane :=
  truncatedField (periodicCircularLift N hN p.1) (periodicCircularField N hN p.1) ε p.2

theorem measurable_periodicCircularCutoffField (N : ℕ) (hN : 0 < N) (ε : ℝ) :
    Measurable (periodicCircularCutoffField N hN ε) := by
  have hCorrection := (measurable_cutoffCorrection ε).comp
    (((measurable_periodicCircularLift N hN).comp measurable_fst).prodMk measurable_snd)
  exact (measurable_periodicCircularField N hN).sub hCorrection

theorem periodicCircularCutoffField_covariance (N : ℕ) (hN : 0 < N) (ε t : ℝ)
    (θ : Fin N → CircularAngle) (X : Plane) :
    periodicCircularCutoffField N hN ε ((periodicCircularHorizontalAction N hN).act t θ, X) =
      periodicCircularCutoffField N hN ε (θ, X + onAxis t) := by
  simp only [periodicCircularCutoffField, periodicCircularHorizontalAction_configuration,
    periodicCircularHorizontalAction_field, truncatedField_translate]

theorem periodicCircularSquareField_covariance (N : ℕ) (hN : 0 < N) (ε t : ℝ)
    (θ : Fin N → CircularAngle) (X : Plane) :
    scaledCutoffSquareField (periodicCircularLift N hN) (periodicCircularField N hN) ε
        ((periodicCircularHorizontalAction N hN).act t θ, X) =
      scaledCutoffSquareField (periodicCircularLift N hN) (periodicCircularField N hN) ε
        (θ, X + onAxis t) :=
  congrArg (fun Y : Plane => ENNReal.ofReal ((2 * Real.pi)⁻¹) * ENNReal.ofReal (‖Y‖ ^ 2))
    (periodicCircularCutoffField_covariance N hN ε t θ X)

theorem periodicCircularSquareField_periodic (N : ℕ) (hN : 0 < N) (ε : ℝ)
    (θ : Fin N → CircularAngle) (X : Plane) :
    scaledCutoffSquareField (periodicCircularLift N hN) (periodicCircularField N hN) ε
        (θ, X + onAxis (N : ℝ)) =
      scaledCutoffSquareField (periodicCircularLift N hN) (periodicCircularField N hN) ε (θ, X) := by
  have hAct : (periodicCircularHorizontalAction N hN).act (N : ℝ) θ = θ := by
    funext i
    simp [periodicCircularHorizontalAction, rotateCircularAngles, AddCircle.coe_period]
  rw [← periodicCircularSquareField_covariance N hN ε (N : ℝ) θ X, hAct]

/-- The exact uniform expected unit-cell cutoff budget of the periodic circular field,
once the small-radius cylinder estimate is available. -/
theorem expected_periodicCircular_unitCutoffBudget_le {β q : ℝ} (hβ : 0 < β)
    (hq : 1 ≤ q) (hq₂ : q < 2) (N : ℕ) (hN : 0 < N)
    (hSmall : ∀ᵐ θ ∂circularAngleLaw β N, ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ),
      (((N : ℝ≥0∞)⁻¹ * horizontalCellMass
        (scaledCutoffSquareField (periodicCircularLift N hN) (periodicCircularField N hN) η)
        θ 0 (N : ℝ) : ℝ≥0∞) : EReal) + (Real.log η : EReal) ≤
          ((periodicEnergyValue N (centeredPeriodicTuple N hN θ) / (N : ℝ) + 4 * η : ℝ) : EReal))
    {ε : ℝ} (hε : 0 < ε) :
    ((∫⁻ θ, horizontalCellMass
      (scaledCutoffSquareField (periodicCircularLift N hN) (periodicCircularField N hN) ε)
      θ 0 1 ∂circularAngleLaw β N) : EReal) + (Real.log ε : EReal) ≤
        ((circularPeriodicEnergyExpectationConstant β + 4 * ε : ℝ) : EReal) := by
  let : IsProbabilityMeasure (circularAngleLaw β N) := circularAngleLaw_probability hβ N
  obtain ⟨hW, hAvg⟩ := centeredPeriodicTuple_energyBudget hβ N hN
  exact expected_unitCutoffBudget_le_of_periodicCellBudget hq hq₂
    (measurable_periodicCircularLift N hN) (measurable_periodicCircularField N hN)
    (ae_of_all _ (periodicCircularField_compatible (zero_lt_one.trans_le hq) hq₂ N hN))
    (periodicCircularHorizontalAction N hN)
    (fun j => periodicCircularHorizontalAction_stationary β N hN (j : ℝ)) hN
    (ae_of_all _ (fun θ ε _ => ae_of_all _ (periodicCircularSquareField_periodic N hN ε θ)))
    hW hAvg hSmall hε
    (fun j => ae_of_all _ (fun p => periodicCircularSquareField_covariance N hN ε (j : ℝ) p.1 p.2))

private theorem horizontalCellMass_centered_eq_period {F : Ω × Plane → ℝ≥0∞}
    (hF : Measurable F) (x : Ω) {p : ℝ} (hp : 0 < p)
    (hPer : ∀ᵐ X ∂(volume : Measure Plane), F (x, X + onAxis p) = F (x, X)) :
    horizontalCellMass F x (-p / 2) (p / 2) = horizontalCellMass F x 0 p := by
  have hShift := horizontalCellMass_shift_eq hF p (-p / 2) 0
    (x := x) (y := x) (hPer.mono fun _ hX => hX.symm)
  rw [show -p / 2 + p = p / 2 by ring, zero_add] at hShift
  rw [← horizontalCellMass_join F x (b := 0) (by linarith) (by linarith), hShift,
    add_comm, horizontalCellMass_join F x (by linarith) (by linarith)]

private theorem shiftedPeriodicCellMass_eq_centered {N : ℕ} (hN : 0 < N)
    (u : Fin N → ℝ) (η : ℝ) :
    horizontalCellMass (scaledCutoffSquareField
      (periodicOfTuple (N : ℝ) (Nat.cast_pos.mpr hN)) periodicPlanarField η)
      (fun i => u i + (N : ℝ) / 2) 0 (N : ℝ) =
    horizontalCellMass (scaledCutoffSquareField
      (periodicOfTuple (N : ℝ) (Nat.cast_pos.mpr hN)) periodicPlanarField η) u 0 (N : ℝ) := by
  have hp : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  let d := (N : ℝ) / 2
  let γ := @periodicOfTuple N (N : ℝ) hp
  let F := scaledCutoffSquareField γ periodicPlanarField η
  have hF : Measurable F := measurable_scaledCutoffSquareField (E := @periodicPlanarField N)
    (measurable_periodicOfTuple N (N : ℝ) hp) (measurable_periodicPlanarField N) η
  have hGamma : γ (fun i => u i + d) = (γ u).translate (-d) := by
    dsimp only [γ]
    rw [periodicOfTuple_translate]
    simp only [sub_neg_eq_add]
  have hPlanar : periodicPlanarField (fun i => u i + d) = translateField (-d) (periodicPlanarField u) := by
    funext X
    change periodicPlanarField (fun i => u i + d) X = periodicPlanarField u (X + onAxis (-d))
    have hAxis : onAxis (-d) = -onAxis d := by
      apply planeToComplex.injective
      simp only [planeToComplex_onAxis, map_neg, Complex.ofReal_neg]
    rw [← periodicPlanarField_translate u d (X + onAxis (-d)), hAxis, neg_add_cancel_right]
  have hCov (X : Plane) : F ((fun i => u i + d), X) = F (u, X + onAxis (-d)) := by
    simp only [F, scaledCutoffSquareField, hGamma, hPlanar, truncatedField_translate]
  have hMass := horizontalCellMass_shift_eq hF (-d) 0 (N : ℝ) (ae_of_all _ hCov)
  rw [zero_add, show (N : ℝ) + -d = (N : ℝ) / 2 by dsimp [d]; ring,
    show -d = -(N : ℝ) / 2 by dsimp [d]; ring] at hMass
  have hPeriod (X : Plane) : F (u, X + onAxis (N : ℝ)) = F (u, X) := by
    unfold F scaledCutoffSquareField
    exact congrArg (fun Y : Plane => ENNReal.ofReal ((2 * Real.pi)⁻¹) * ENNReal.ofReal (‖Y‖ ^ 2))
      (periodicElectricTruncatedField_periodic hN u η X)
  exact hMass.trans (horizontalCellMass_centered_eq_period hF u hp (ae_of_all _ hPeriod))

private theorem periodicCell_normalized_signed_mass {N : ℕ} (hN : 0 < N)
    (u : Fin N → ℝ) {η : ℝ}
    (hI : IntegrableOn (fun X => ‖periodicElectricTruncatedField hN u η X‖ ^ 2) (periodicElectricCell N))
    (hId : (2 * Real.pi)⁻¹ * (∫ X in periodicElectricCell N, ‖periodicElectricTruncatedField hN u η X‖ ^ 2) +
      (N : ℝ) * Real.log η = periodicEnergyValue N u + 4 * (N : ℝ) * η) :
    (((N : ℝ≥0∞)⁻¹ * horizontalCellMass (scaledCutoffSquareField
      (periodicOfTuple (N : ℝ) (Nat.cast_pos.mpr hN)) periodicPlanarField η) u 0 (N : ℝ) :
      ℝ≥0∞) : EReal) + (Real.log η : EReal) =
      ((periodicEnergyValue N u / (N : ℝ) + 4 * η : ℝ) : EReal) := by
  let f (X : Plane) := ‖periodicElectricTruncatedField hN u η X‖ ^ 2
  let μ := (volume : Measure Plane).restrict (periodicElectricCell N)
  have hp : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNonneg : 0 ≤ (2 * Real.pi)⁻¹ * ∫ X, f X ∂μ := by
    exact mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
  have hInt : Integrable f μ := hI
  change ((((N : ℝ≥0∞)⁻¹ *
      (∫⁻ X, ENNReal.ofReal ((2 * Real.pi)⁻¹) * ENNReal.ofReal (f X) ∂μ)) : ℝ≥0∞) : EReal) +
      (Real.log η : EReal) = _
  rw [lintegral_const_mul'' _ (hInt.aestronglyMeasurable.aemeasurable.ennreal_ofReal),
    ← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun _ => sq_nonneg _),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_inv_of_pos hp, ← ENNReal.ofReal_mul (inv_nonneg.mpr hp.le),
    EReal.coe_ennreal_ofReal, max_eq_left (mul_nonneg (inv_nonneg.mpr hp.le) hNonneg),
    ← EReal.coe_add, EReal.coe_eq_coe_iff]
  change (N : ℝ)⁻¹ * ((2 * Real.pi)⁻¹ * (∫ X in periodicElectricCell N, f X)) + Real.log η = _
  change (2 * Real.pi)⁻¹ * (∫ X in periodicElectricCell N, f X) + (N : ℝ) * Real.log η = _ at hId
  calc
    _ = ((2 * Real.pi)⁻¹ * (∫ X in periodicElectricCell N, f X) + (N : ℝ) * Real.log η) / (N : ℝ) := by
      rw [add_div, mul_div_cancel_left₀ _ hp.ne', div_eq_mul_inv]
      ring
    _ = _ := by
      rw [hId, add_div, show 4 * (N : ℝ) * η = (N : ℝ) * (4 * η) by ring,
        mul_div_cancel_left₀ _ hp.ne']

/-- The real one-cell computation on simple interior rows gives the exact signed
small-cutoff equality for almost every sample under the centered circular law. -/
theorem ae_periodicCircular_smallCutoffCellIdentity {β : ℝ} (N : ℕ) (hN : 0 < N)
    (hI : ∀ {u : Fin N → ℝ} {η : ℝ}, PeriodicElectricSmallCutoff u η →
      IntegrableOn (fun X => ‖periodicElectricTruncatedField hN u η X‖ ^ 2) (periodicElectricCell N))
    (hId : ∀ {u : Fin N → ℝ} {η : ℝ}, PeriodicElectricSmallCutoff u η →
      (2 * Real.pi)⁻¹ * (∫ X in periodicElectricCell N, ‖periodicElectricTruncatedField hN u η X‖ ^ 2) +
        (N : ℝ) * Real.log η = periodicEnergyValue N u + 4 * (N : ℝ) * η) :
    ∀ᵐ θ ∂circularAngleLaw β N, ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ),
      (((N : ℝ≥0∞)⁻¹ * horizontalCellMass
        (scaledCutoffSquareField (periodicCircularLift N hN) (periodicCircularField N hN) η)
        θ 0 (N : ℝ) : ℝ≥0∞) : EReal) + (Real.log η : EReal) =
          ((periodicEnergyValue N (centeredPeriodicTuple N hN θ) / (N : ℝ) + 4 * η : ℝ) : EReal) := by
  let U (θ : Fin N → CircularAngle) := fun i => centeredPeriodicTuple N hN θ i + (N : ℝ) / 2
  have hPre : ∀ᵐ y ∂(circularAngleLaw β N).map U,
      Function.Injective y ∧ ∀ i, y i ∈ Ioo 0 (N : ℝ) := by
    rw [show (circularAngleLaw β N).map U = _ from map_centeredPeriodicTuple_add_half β N hN]
    exact ae_periodicCoordinateGibbs_injective_Ioo β N hN
  filter_upwards [ae_of_ae_map (measurable_centeredPeriodicTuple_add_half N hN).aemeasurable hPre]
    with θ hΘ
  filter_upwards [eventually_periodicElectricSmallCutoff (U θ) hΘ.2 hΘ.1] with η hη
  have hCell := periodicCell_normalized_signed_mass hN (U θ) (hI hη) (hId hη)
  rw [shiftedPeriodicCellMass_eq_centered hN (centeredPeriodicTuple N hN θ) η,
    periodicEnergyValue_add_const N hN] at hCell
  exact hCell

/-- The exact real cylinder identity gives the expected signed unit-cell
cutoff budget for the whole circular sequence. -/
theorem expected_periodicCircular_unitCutoffBudget_le_of_cellIdentity {β : ℝ}
    (hβ : 0 < β) (N : ℕ) (hN : 0 < N)
    (hI : ∀ {u : Fin N → ℝ} {η : ℝ}, PeriodicElectricSmallCutoff u η →
      IntegrableOn (fun X => ‖periodicElectricTruncatedField hN u η X‖ ^ 2) (periodicElectricCell N))
    (hId : ∀ {u : Fin N → ℝ} {η : ℝ}, PeriodicElectricSmallCutoff u η →
      (2 * Real.pi)⁻¹ * (∫ X in periodicElectricCell N, ‖periodicElectricTruncatedField hN u η X‖ ^ 2) +
        (N : ℝ) * Real.log η = periodicEnergyValue N u + 4 * (N : ℝ) * η)
    {ε : ℝ} (hε : 0 < ε) :
    ((∫⁻ θ, horizontalCellMass
      (scaledCutoffSquareField (periodicCircularLift N hN) (periodicCircularField N hN) ε)
      θ 0 1 ∂circularAngleLaw β N) : EReal) + (Real.log ε : EReal) ≤
        ((circularPeriodicEnergyExpectationConstant β + 4 * ε : ℝ) : EReal) :=
  expected_periodicCircular_unitCutoffBudget_le hβ (by rfl : (1 : ℝ) ≤ 1)
    (by norm_num : (1 : ℝ) < 2) N hN
    ((ae_periodicCircular_smallCutoffCellIdentity N hN hI hId).mono fun _ h => h.mono fun _ hEq => hEq.le) hε

/-- The real one-cell identities imply the uniform raw squared-norm estimate
on every integer translate of the unit cell. -/
theorem expected_periodicCircular_cutoffSquareCell_le_of_cellIdentity {β : ℝ}
    (hβ : 0 < β) (N : ℕ) (hN : 0 < N)
    (hI : ∀ {u : Fin N → ℝ} {η : ℝ}, PeriodicElectricSmallCutoff u η →
      IntegrableOn (fun X => ‖periodicElectricTruncatedField hN u η X‖ ^ 2) (periodicElectricCell N))
    (hId : ∀ {u : Fin N → ℝ} {η : ℝ}, PeriodicElectricSmallCutoff u η →
      (2 * Real.pi)⁻¹ * (∫ X in periodicElectricCell N, ‖periodicElectricTruncatedField hN u η X‖ ^ 2) +
        (N : ℝ) * Real.log η = periodicEnergyValue N u + 4 * (N : ℝ) * η)
    {ε : ℝ} (hε : 0 < ε) (j : ℤ) :
    (∫⁻ θ, horizontalCellMass
      (fun p => ENNReal.ofReal (‖periodicCircularCutoffField N hN ε p‖ ^ 2)) θ (j : ℝ) ((j : ℝ) + 1)
        ∂circularAngleLaw β N) ≤
      ENNReal.ofReal ((2 * Real.pi) * (circularPeriodicEnergyExpectationConstant β + 4 * ε - Real.log ε)) := by
  let μ := circularAngleLaw β N
  let F := fun p => ENNReal.ofReal (‖periodicCircularCutoffField N hN ε p‖ ^ 2)
  let S := scaledCutoffSquareField (periodicCircularLift N hN) (periodicCircularField N hN) ε
  let c := ENNReal.ofReal ((2 * Real.pi)⁻¹)
  have hF : Measurable F := ((measurable_periodicCircularCutoffField N hN ε).norm.pow_const 2).ennreal_ofReal
  have hSection (θ : Fin N → CircularAngle) : Measurable (fun X : Plane => F (θ, X)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  have hMass (θ : Fin N → CircularAngle) :
      horizontalCellMass S θ 0 1 = c * horizontalCellMass F θ 0 1 := by
    unfold horizontalCellMass
    exact lintegral_const_mul c (hSection θ)
  have hExpected : (∫⁻ θ, horizontalCellMass S θ 0 1 ∂μ) = c * ∫⁻ θ, horizontalCellMass F θ 0 1 ∂μ := by
    simp_rw [hMass]
    exact lintegral_const_mul c (measurable_horizontalCellMass hF 0 1)
  have hBudget := expected_periodicCircular_unitCutoffBudget_le_of_cellIdentity hβ N hN hI hId hε
  have hUnit : (∫⁻ θ, horizontalCellMass S θ 0 1 ∂μ) ≤
      ENNReal.ofReal (circularPeriodicEnergyExpectationConstant β + 4 * ε - Real.log ε) := by
    have hb : ((∫⁻ θ, horizontalCellMass S θ 0 1 ∂μ) : EReal) ≤
        ((circularPeriodicEnergyExpectationConstant β + 4 * ε - Real.log ε : ℝ) : EReal) := by
      rw [EReal.coe_sub]
      exact (EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))).mpr hBudget
    simpa only [EReal.toENNReal_coe, EReal.real_coe_toENNReal] using EReal.toENNReal_le_toENNReal hb
  have hShift (θ : Fin N → CircularAngle) :
      horizontalCellMass F ((periodicCircularHorizontalAction N hN).act (j : ℝ) θ) 0 1 =
        horizontalCellMass F θ (j : ℝ) ((j : ℝ) + 1) := by
    simpa only [zero_add, add_comm (1 : ℝ)] using horizontalCellMass_shift_eq hF (j : ℝ) 0 1
      (ae_of_all _ (fun X => congrArg (fun Y : Plane => ENNReal.ofReal (‖Y‖ ^ 2))
        (periodicCircularCutoffField_covariance N hN ε (j : ℝ) θ X)))
  have hSame : (∫⁻ θ, horizontalCellMass F θ (j : ℝ) ((j : ℝ) + 1) ∂μ) =
      ∫⁻ θ, horizontalCellMass F θ 0 1 ∂μ := by
    simp_rw [← hShift]
    rw [← lintegral_map (measurable_horizontalCellMass hF 0 1)
      ((periodicCircularHorizontalAction N hN).measurable_fixed _)]
    exact congrArg (fun m => ∫⁻ θ, horizontalCellMass F θ 0 1 ∂m)
      (periodicCircularHorizontalAction_stationary β N hN (j : ℝ))
  change (∫⁻ θ, horizontalCellMass F θ (j : ℝ) ((j : ℝ) + 1) ∂μ) ≤ _
  rw [hSame]
  have hc : ENNReal.ofReal (2 * Real.pi) * c = 1 := by
    dsimp only [c]
    rw [← ENNReal.ofReal_mul Real.two_pi_pos.le, mul_inv_cancel₀ Real.two_pi_pos.ne', ENNReal.ofReal_one]
  calc
    _ = ENNReal.ofReal (2 * Real.pi) * (∫⁻ θ, horizontalCellMass S θ 0 1 ∂μ) := by
      rw [hExpected, ← mul_assoc, hc, one_mul]
    _ ≤ ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal
        (circularPeriodicEnergyExpectationConstant β + 4 * ε - Real.log ε) := mul_le_mul' le_rfl hUnit
    _ = _ := (ENNReal.ofReal_mul Real.two_pi_pos.le).symm

end

end SineBetaDLR

end
