module

public import SineBetaDLR.DLRUniformMoveFiniteTail
public import SineBetaDLR.DLRUniformMovePeriodicMoment

/-! Expected tails in a centered finite circular configuration. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaDLR

noncomputable section

/-- A centered representative has no atom at any prescribed location. -/
theorem ae_circularConfigurationLaw_measure_singleton_eq_zero {β : ℝ} (hβ : 0 < β)
    {N : ℕ} (hN : 0 < N) (x : ℝ) :
    ∀ᵐ γ ∂circularConfigurationLaw β N, γ.measure {x} = 0 := by
  rw [← periodicCircularLaw_restrict_cell β N hN]
  have hMeas : MeasurableSet {γ : Configuration | γ.measure {x} = 0} :=
    measurableSet_eq_fun (Configuration.measurable_apply (measurableSet_singleton x)) measurable_const
  rw [ae_map_iff (Configuration.measurable_restrict (s := circularCell N) measurableSet_Ico).aemeasurable
    hMeas]
  filter_upwards [ae_measure_singleton_eq_zero (periodicCircularProcess_unitIntensity β hβ N hN) x]
    with γ hγ
  exact le_antisymm ((Measure.restrict_apply_le (μ := γ.measure) (circularCell N) {x}).trans_eq hγ) bot_le

private theorem lintegral_abs_dlrFarSideDiscrepancy_le {β C : ℝ}
    (hβ : 0 < β) (hC : 0 ≤ C)
    (hV : ∀ N : ℕ, 0 < N → ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ N →
      (∫⁻ γ : Configuration, ENNReal.ofReal (((γ.count (Icc a b) : ℝ)-(b-a))^2)
        ∂periodicGibbsConfigurationLaw β N) ≤ ENNReal.ofReal (C*(b-a)))
    {N : ℕ} (hN : 0 < N) (side : BoundarySide) {A t : ℝ}
    (hA : 0 ≤ A) (ht : 0 ≤ t) (hAt : A+t ≤ (N : ℝ)/2) :
    (∫⁻ γ, ENNReal.ofReal |dlrFarSideDiscrepancy side A (γ,t)| ∂circularConfigurationLaw β N) ≤
      ENNReal.ofReal (Real.sqrt (C*t)) := by
  let μ := circularConfigurationLaw β N
  let _ : IsProbabilityMeasure μ := circularConfigurationLaw_probability hβ N
  let D := fun γ : Configuration => dlrFarSideDiscrepancy side A (γ,t)
  have hm : Measurable D :=
    (measurable_dlrFarSideDiscrepancy side A).comp (measurable_id.prodMk measurable_const)
  have hM := lintegral_abs_mul_le_rpow μ (f := D) (g := fun _ => (1 : ℝ)) hm measurable_const
  simp only [mul_one, one_pow, ENNReal.ofReal_one, lintegral_const, measure_univ,
    mul_one, ENNReal.one_rpow] at hM
  calc
    _ ≤ (∫⁻ γ, ENNReal.ofReal ((D γ)^2) ∂μ) ^ (1/2 : ℝ) := hM
    _ ≤ ENNReal.ofReal (C*t) ^ (1/2 : ℝ) := by
      apply ENNReal.rpow_le_rpow _ (by norm_num)
      cases side
      · have hVar := circularConfigurationLaw_centered_arc_variance_le hV hN
          (a := -A-t) (b := -A) (by linarith) (by linarith) (by linarith)
        rwa [show -A-(-A-t) = t by ring] at hVar
      · have hVar := circularConfigurationLaw_centered_arc_variance_le hV hN
          (a := A) (b := A+t) (by linarith) (by linarith) hAt
        rwa [add_sub_cancel_left] at hVar
    _ = _ := by rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC ht) (by norm_num),
      Real.sqrt_eq_rpow]

private theorem lintegral_scaled_abs_dlrFarSideDiscrepancy_le {β C : ℝ}
    (hβ : 0 < β) (hC : 0 ≤ C)
    (hV : ∀ N : ℕ, 0 < N → ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ N →
      (∫⁻ γ : Configuration, ENNReal.ofReal (((γ.count (Icc a b) : ℝ)-(b-a))^2)
        ∂periodicGibbsConfigurationLaw β N) ≤ ENNReal.ofReal (C*(b-a)))
    {N : ℕ} (hN : 0 < N) (side : BoundarySide) {A t k : ℝ}
    (hA : 0 ≤ A) (ht : 0 ≤ t) (hAt : A+t ≤ (N : ℝ)/2) (hk : 0 ≤ k) :
    (∫⁻ γ, ENNReal.ofReal (k*|dlrFarSideDiscrepancy side A (γ,t)|)
      ∂circularConfigurationLaw β N) ≤ ENNReal.ofReal (k*Real.sqrt (C*t)) := by
  simp_rw [ENNReal.ofReal_mul hk]
  have hm := (measurable_dlrFarSideDiscrepancy side A).comp
    (measurable_id.prodMk (measurable_const (a := t)))
  have hm' : Measurable (fun γ : Configuration =>
      ENNReal.ofReal |dlrFarSideDiscrepancy side A (γ,t)|) := by
    simpa only [Function.comp_apply, id_eq, Real.norm_eq_abs] using hm.norm.ennreal_ofReal
  rw [lintegral_const_mul _ hm']
  exact mul_le_mul' le_rfl (lintegral_abs_dlrFarSideDiscrepancy_le hβ hC hV hN side hA ht hAt)

private theorem integrable_dlrSideTailProfile {S : ℝ} (hS : 0 ≤ S) :
    IntegrableOn (fun t : ℝ => (1+t)^(-(3/2 : ℝ))) (Ioi S) := by
  simpa only [add_comm] using
    (integrableOn_add_rpow_Ioi_of_lt (a := -(3/2 : ℝ)) (m := 1) (c := S)
      (by norm_num) (by linarith))

private theorem integral_dlrSideTailProfile {S : ℝ} (hS : 0 ≤ S) :
    (∫ t in Ioi S, (1 + t)^(-(3 / 2 : ℝ))) = 2 / Real.sqrt (1+S) := by
  have hd : ∀ t ∈ Ici S, HasDerivAt (fun u : ℝ => -2 * (1 + u)^(-(1/2 : ℝ)))
      ((1+t)^(-(3/2 : ℝ))) t := by
    intro t ht
    have hp : 1+t ≠ 0 := by linarith [ht.out]
    convert (((hasDerivAt_id t).const_add 1).rpow_const (p := -(1/2 : ℝ)) (Or.inl hp)).const_mul (-2)
      using 1
    · ext u
      simp only [id_eq]
    · norm_num
      ring
  have ht0 := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/2)
  have ht : Tendsto (fun u : ℝ => -2 * (1+u)^(-(1/2 : ℝ))) atTop (𝓝 0) := by
    convert (ht0.comp (tendsto_atTop_add_const_left _ 1 tendsto_id)).const_mul (-2) using 1 <;> simp
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd (integrable_dlrSideTailProfile hS) ht,
    Real.rpow_neg (by linarith : 0 ≤ 1+S),
    ← Real.sqrt_eq_rpow]
  ring

/-- Each side contributes two normalized endpoints and an integrated tail;
their total expected size is bounded uniformly in the outer radius. -/
theorem lintegral_dlrFarSideCutoffTailError_le {β C : ℝ}
    (hβ : 0 < β) (hC : 0 ≤ C)
    (hV : ∀ N : ℕ, 0 < N → ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ N →
      (∫⁻ γ : Configuration, ENNReal.ofReal (((γ.count (Icc a b) : ℝ)-(b-a))^2)
        ∂periodicGibbsConfigurationLaw β N) ≤ ENNReal.ofReal (C*(b-a)))
    {N : ℕ} (hN : 0 < N) (side : BoundarySide) {A S T : ℝ}
    (hA : 0 ≤ A) (hS : 0 ≤ S) (hST : S ≤ T) (hAT : A+T ≤ (N : ℝ)/2) :
    (∫⁻ γ, ENNReal.ofReal (dlrFarSideCutoffTailError side A S T γ)
      ∂circularConfigurationLaw β N) ≤ ENNReal.ofReal (4*Real.sqrt C / Real.sqrt (1+S)) := by
  let μ := circularConfigurationLaw β N
  let _ : IsProbabilityMeasure μ := circularConfigurationLaw_probability hβ N
  let D := dlrFarSideDiscrepancy side A
  let E := fun t γ => ENNReal.ofReal |D (γ,t)/(1+t)|
  let J := fun γ => ENNReal.ofReal (∫ t in Ioc S T, |D (γ,t)|/(1+t)^2)
  let ν := (volume : Measure ℝ).restrict (Ioc S T)
  have hM := measurable_dlrFarSideDiscrepancy side A
  have hE (t : ℝ) : Measurable (E t) := by
    have hm := (hM.comp (measurable_id.prodMk (measurable_const (a := t)))).div_const (1+t)
    simpa only [E, D, Function.comp_apply, id_eq, Real.norm_eq_abs] using hm.norm.ennreal_ofReal
  have hPoint (t : ℝ) (ht : t ∈ Icc S T) :
      (∫⁻ γ, E t γ ∂μ) ≤ ENNReal.ofReal (Real.sqrt C / Real.sqrt (1+S)) := by
    have ht₀ := hS.trans ht.1
    have hp : 0 < 1+t := by linarith
    have hsqrt : 0 < Real.sqrt (1+t) := Real.sqrt_pos_of_pos hp
    have hF := lintegral_scaled_abs_dlrFarSideDiscrepancy_le hβ hC hV hN side hA ht₀
      (by linarith [ht.2]) (inv_nonneg.mpr hp.le)
    simp_rw [mul_comm ((1+t)⁻¹), ← div_eq_mul_inv] at hF
    simp only [E, abs_div, abs_of_pos hp]
    refine hF.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.sqrt_mul hC]
    calc
      _ ≤ Real.sqrt C * Real.sqrt (1+t)/(1+t) := by
        gcongr
        linarith
      _ = Real.sqrt C / Real.sqrt (1+t) := by
        have hRatio : Real.sqrt (1+t)/(1+t) = 1/Real.sqrt (1+t) := by
          calc
            _ = Real.sqrt (1+t) / (Real.sqrt (1+t))^2 := by rw [Real.sq_sqrt hp.le]
            _ = _ := by field_simp
        rw [mul_div_assoc, hRatio, mul_one_div]
      _ ≤ _ := div_le_div_of_nonneg_left (Real.sqrt_nonneg C)
        (Real.sqrt_pos_of_pos (by linarith)) (Real.sqrt_le_sqrt (by linarith [ht.1]))
  let F := fun p : Configuration × ℝ => ENNReal.ofReal (|D p|/(1+p.2)^2)
  have hDen : Measurable (fun p : Configuration × ℝ => (1+p.2)^2) :=
    (measurable_snd.const_add (1 : ℝ)).pow_const 2
  have hmF : Measurable F := by
    simpa only [F, D, Real.norm_eq_abs, Pi.div_apply] using (hM.norm.div hDen).ennreal_ofReal
  have hEq (γ : Configuration) : J γ = ∫⁻ t, F (γ,t) ∂ν :=
    ofReal_integral_eq_lintegral_ofReal (integrable_dlrWeightedSide_finite side A γ hS)
      (ae_of_all _ fun _ => div_nonneg (abs_nonneg _) (sq_nonneg _))
  have hJ : (∫⁻ γ, J γ ∂μ) ≤ ENNReal.ofReal (2*Real.sqrt C / Real.sqrt (1+S)) := by
    simp_rw [hEq]
    rw [← lintegral_prod F hmF.aemeasurable, lintegral_prod_symm F hmF.aemeasurable]
    let G := fun t : ℝ => Real.sqrt C * (1+t)^(-(3/2 : ℝ))
    calc
      _ ≤ ∫⁻ t, ENNReal.ofReal (G t) ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc S T) measurableSet_Ioc] with t ht
        have ht₀ := hS.trans ht.1.le
        have hp : 0 < 1+t := by linarith
        have hF := lintegral_scaled_abs_dlrFarSideDiscrepancy_le hβ hC hV hN side hA ht₀
          (by linarith [ht.2]) (inv_nonneg.mpr (sq_nonneg (1+t)))
        simp_rw [mul_comm (((1+t)^2)⁻¹), ← div_eq_mul_inv] at hF
        refine hF.trans (ENNReal.ofReal_le_ofReal ?_)
        rw [Real.sqrt_mul hC]
        calc
          _ ≤ Real.sqrt C * Real.sqrt (1+t)/(1+t)^2 := by
            gcongr
            linarith
          _ = G t := by
            dsimp [G]
            rw [mul_div_assoc]
            congr 1
            rw [Real.sqrt_eq_rpow, ← Real.rpow_two, ← Real.rpow_sub hp]
            norm_num
      _ ≤ ∫⁻ t in Ioi S, ENNReal.ofReal (G t) :=
        lintegral_mono_set (fun _ ht => ht.1)
      _ = _ := by
        have hInt : IntegrableOn G (Ioi S) := (integrable_dlrSideTailProfile hS).const_mul _
        rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_restrict_of_forall_mem measurableSet_Ioi
          (fun t ht => mul_nonneg (Real.sqrt_nonneg C) (Real.rpow_nonneg (by linarith [ht.out]) _))),
          show (∫ t in Ioi S, G t) = _ from integral_const_mul _ _, integral_dlrSideTailProfile hS]
        congr 1
        ring
  have hSplit (γ : Configuration) : ENNReal.ofReal (dlrFarSideCutoffTailError side A S T γ) =
      E S γ + E T γ + J γ := by
    unfold dlrFarSideCutoffTailError
    rw [ENNReal.ofReal_add (add_nonneg (abs_nonneg _) (abs_nonneg _))
      (integral_nonneg fun _ => div_nonneg (abs_nonneg _) (sq_nonneg _)),
      ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  simp_rw [hSplit]
  change (∫⁻ γ, (E S+E T) γ+J γ ∂μ) ≤ _
  rw [lintegral_add_left ((hE S).add (hE T))]
  simp only [Pi.add_apply, lintegral_add_left (hE S)]
  refine (add_le_add (add_le_add (hPoint S ⟨le_rfl,hST⟩) (hPoint T ⟨hST,le_rfl⟩)) hJ).trans_eq ?_
  rw [← ENNReal.ofReal_add (div_nonneg (Real.sqrt_nonneg C) (Real.sqrt_nonneg _))
      (div_nonneg (Real.sqrt_nonneg C) (Real.sqrt_nonneg _)),
    ← ENNReal.ofReal_add (add_nonneg (div_nonneg (Real.sqrt_nonneg C) (Real.sqrt_nonneg _))
      (div_nonneg (Real.sqrt_nonneg C) (Real.sqrt_nonneg _)))
      (div_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg C)) (Real.sqrt_nonneg _))]
  congr 1
  ring

/-- The explicit uniform bound in the finite circular law. -/
def dlrFiniteLineTailBound (A B C : ℝ) (p : ℕ) : ℝ :=
  8*B*Real.sqrt C / Real.sqrt (1+(p : ℝ)/2-A) + 8*B^2/((p : ℝ)/2)

theorem tendsto_dlrFiniteLineTailBound (A B C : ℝ) :
    Tendsto (dlrFiniteLineTailBound A B C) atTop (𝓝 0) := by
  have hNat : Tendsto (fun p : ℕ => (p : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hHalf : Tendsto (fun p : ℕ => (p : ℝ)/2) atTop atTop :=
    (tendsto_div_const_atTop_of_pos (by norm_num)).2 hNat
  have hShift : Tendsto (fun p : ℕ => 1+(p : ℝ)/2-A) atTop atTop := by
    have h := tendsto_atTop_add_const_left _ (1-A) hHalf
    convert h using 1
    funext p
    ring
  have h := ((Real.tendsto_sqrt_atTop.comp hShift).const_div_atTop (8*B*Real.sqrt C)).add
    (hHalf.const_div_atTop (8*B^2))
  unfold dlrFiniteLineTailBound
  simpa only [dlrFiniteLineTailBound, Function.comp_apply, zero_add] using h

/-- The finite-line tail is uniformly small in expectation for all outer
ranks `N ≥ p`. The two cutoffs use the exact closed intervals of the source. -/
theorem lintegral_dlrFiniteLineTailEnvelope_le {β C : ℝ}
    (hβ : 0 < β) (hC : 0 ≤ C)
    (hV : ∀ N : ℕ, 0 < N → ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ N →
      (∫⁻ γ : Configuration, ENNReal.ofReal (((γ.count (Icc a b) : ℝ)-(b-a))^2)
        ∂periodicGibbsConfigurationLaw β N) ≤ ENNReal.ofReal (C*(b-a)))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) {p N : ℕ} (hp : 0 < p)
    (hpA : A ≤ (p : ℝ)/2) (hpN : p ≤ N) :
    (∫⁻ γ, ENNReal.ofReal (dlrFiniteLineTailEnvelope A B p N γ) ∂circularConfigurationLaw β N) ≤
      ENNReal.ofReal (dlrFiniteLineTailBound A B C p) := by
  let S := (p : ℝ)/2-A
  let T := (N : ℝ)/2-A
  let K := 8*B^2/((p : ℝ)/2)
  let D := fun s => dlrFarSideCutoffTailError s A S T
  let U := 4*Real.sqrt C / Real.sqrt (1+S)
  let μ := circularConfigurationLaw β N
  let _ : IsProbabilityMeasure μ := circularConfigurationLaw_probability hβ N
  have hS : 0 ≤ S := sub_nonneg.mpr hpA
  have hST : S ≤ T := sub_le_sub_right
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hpN) (by norm_num)) A
  have hAT : A+T ≤ (N : ℝ)/2 := by dsimp [T]; linarith
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hPoint (γ : Configuration) : ENNReal.ofReal (dlrFiniteLineTailEnvelope A B p N γ) =
      ENNReal.ofReal B * (ENNReal.ofReal (D .left γ) + ENNReal.ofReal (D .right γ)) +
        ENNReal.ofReal K := by
    have hL := dlrFarSideCutoffTailError_nonneg .left A S T γ
    have hR := dlrFarSideCutoffTailError_nonneg .right A S T γ
    change ENNReal.ofReal (B*(D .left γ+D .right γ)+K) = _
    rw [ENNReal.ofReal_add (mul_nonneg hB (add_nonneg hL hR)) hK,
      ENNReal.ofReal_mul hB, ENNReal.ofReal_add hL hR]
  have hm (s : BoundarySide) : Measurable (fun γ => ENNReal.ofReal (D s γ)) :=
    (measurable_dlrFarSideCutoffTailError s A S T).ennreal_ofReal
  simp_rw [hPoint]
  let F (s : BoundarySide) (γ : Configuration) := ENNReal.ofReal (D s γ)
  have hLeft : Measurable (F .left) := hm .left
  have hF : Measurable (F .left + F .right) := (hm .left).add (hm .right)
  change (∫⁻ γ, ENNReal.ofReal B * (F .left + F .right) γ + ENNReal.ofReal K ∂μ) ≤ _
  rw [lintegral_add_left (hF.const_mul _), lintegral_const_mul _ hF,
    lintegral_const, measure_univ, mul_one]
  simp only [Pi.add_apply, lintegral_add_left hLeft]
  have hSide (s : BoundarySide) : (∫⁻ γ, ENNReal.ofReal (D s γ) ∂μ) ≤ ENNReal.ofReal U :=
    lintegral_dlrFarSideCutoffTailError_le hβ hC hV (hp.trans_le hpN) s hA hS hST hAT
  change ENNReal.ofReal B * ((∫⁻ γ, ENNReal.ofReal (D .left γ) ∂μ) +
    (∫⁻ γ, ENNReal.ofReal (D .right γ) ∂μ)) + ENNReal.ofReal K ≤ _
  refine (add_le_add (mul_le_mul' le_rfl (add_le_add (hSide .left) (hSide .right))) le_rfl).trans_eq ?_
  rw [← ENNReal.ofReal_add hU hU, ← ENNReal.ofReal_mul hB,
    ← ENNReal.ofReal_add (mul_nonneg hB (add_nonneg hU hU)) hK]
  congr 1
  dsimp [U,K,S,dlrFiniteLineTailBound]
  rw [show 1 + ((p : ℝ)/2-A) = 1+(p : ℝ)/2-A by ring]
  ring

/-- The same uniform bound in probability, with the arbitrary positive
threshold kept explicit for the two-cutoff limit. -/
theorem measure_dlrFiniteLineTailEnvelope_ge_le {β C : ℝ}
    (hβ : 0 < β) (hC : 0 ≤ C)
    (hV : ∀ N : ℕ, 0 < N → ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ N →
      (∫⁻ γ : Configuration, ENNReal.ofReal (((γ.count (Icc a b) : ℝ)-(b-a))^2)
        ∂periodicGibbsConfigurationLaw β N) ≤ ENNReal.ofReal (C*(b-a)))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) {p N : ℕ} (hp : 0 < p)
    (hpA : A ≤ (p : ℝ)/2) (hpN : p ≤ N) {ε : ℝ} (hε : 0 < ε) :
    circularConfigurationLaw β N {γ | ε ≤ dlrFiniteLineTailEnvelope A B p N γ} ≤
      ENNReal.ofReal (dlrFiniteLineTailBound A B C p) / ENNReal.ofReal ε := by
  have hε' := (ENNReal.ofReal_pos.mpr hε).ne'
  have hSet : {γ | ε ≤ dlrFiniteLineTailEnvelope A B p N γ} =
      {γ | ENNReal.ofReal ε ≤ ENNReal.ofReal (dlrFiniteLineTailEnvelope A B p N γ)} := by
    ext γ
    simp only [mem_ofPred_eq, ENNReal.ofReal_le_ofReal_iff (dlrFiniteLineTailEnvelope_nonneg A hB p N γ)]
  rw [hSet]
  refine (meas_ge_le_lintegral_div
    (measurable_dlrFiniteLineTailEnvelope A B p N).ennreal_ofReal.aemeasurable
    hε' ENNReal.ofReal_ne_top).trans ?_
  exact ENNReal.div_le_div_right (lintegral_dlrFiniteLineTailEnvelope_le hβ hC hV hA hB hp hpA hpN) _

end

end SineBetaDLR

end
