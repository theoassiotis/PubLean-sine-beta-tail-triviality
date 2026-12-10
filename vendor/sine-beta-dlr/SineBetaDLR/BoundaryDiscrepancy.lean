module

public import SineBetaDLR.ExteriorStochastic

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal Topology

namespace SineBetaDLR
noncomputable section

namespace Configuration

private def countExhaustion (j : ℕ) : Set ℝ := Icc (-(j : ℝ)) j

private theorem measurable_restricted_Icc_endpoints (j : ℕ) :
    Measurable (fun p : Configuration × (ℝ × ℝ) =>
      p.1.measure.restrict (countExhaustion j) (Icc p.2.1 p.2.2)) := by
  let κ := restrictedCountKernel (countExhaustion j) measurableSet_Icc
  let _ : IsSFiniteKernel κ := restrictedCountKernel_sFinite measurableSet_Icc
    (Metric.isBounded_Icc _ _)
  let κ' : Kernel (Configuration × (ℝ × ℝ)) ℝ := κ.comap Prod.fst measurable_fst
  let B : Set ((Configuration × (ℝ × ℝ)) × ℝ) :=
    {p | p.1.2.1 ≤ p.2 ∧ p.2 ≤ p.1.2.2}
  have hB : MeasurableSet B :=
    (measurableSet_le measurable_fst.snd.fst measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst.snd.snd)
  exact Kernel.measurable_kernel_prodMk_left (κ := κ') hB

/-- Interval counts with jointly varying endpoints. -/
theorem measurable_real_count_Icc_endpoints :
    Measurable (fun p : Configuration × (ℝ × ℝ) => (p.1.count (Icc p.2.1 p.2.2) : ℝ)) := by
  let g := fun j (p : Configuration × (ℝ × ℝ)) =>
    p.1.measure.restrict (countExhaustion j) (Icc p.2.1 p.2.2)
  have hEq (p : Configuration × (ℝ × ℝ)) :
      (⨆ j : ℕ, g j p) = p.1.measure (Icc p.2.1 p.2.2) := by
    apply le_antisymm (iSup_le fun j => Measure.restrict_le_self _)
    obtain ⟨j, hj⟩ := exists_nat_ge (max (-p.2.1) p.2.2)
    have hsub : Icc p.2.1 p.2.2 ⊆ countExhaustion j := by
      refine Icc_subset_Icc ?_ ((le_max_right _ _).trans hj)
      linarith [((le_max_left (-p.2.1) p.2.2).trans hj)]
    rw [← Measure.restrict_eq_self p.1.measure hsub]
    exact le_iSup (fun j => g j p) j
  have hg : Measurable (fun p => ⨆ j : ℕ, g j p) :=
    Measurable.iSup measurable_restricted_Icc_endpoints
  convert hg.ennreal_toReal using 1
  funext p
  rw [hEq p, p.1.measure_eq_count measurableSet_Icc (Metric.isBounded_Icc _ _)]
  simp

end Configuration

/-- The two endpoints of the comparison interval. -/
inductive BoundarySide where
  | left
  | right

/-- Signed count of replacement minus original interior at distance at most
s from the selected endpoint. -/
def boundaryInteriorDiscrepancy (A : BoundarySide) (L : ℝ)
    (p : (Configuration × Configuration) × ℝ) : ℝ :=
  match A with
  | .left => replacementArcDiscrepancy 0 p.2 p.1
  | .right => replacementArcDiscrepancy (L - p.2) L p.1

/-- Exterior count minus Lebesgue length at distance at most t from the
selected endpoint. On configurations with no atom at the boundary the
closed and half-open conventions agree. -/
def boundaryExteriorDiscrepancy (A : BoundarySide) (L : ℝ)
    (p : (Configuration × Configuration) × ℝ) : ℝ :=
  match A with
  | .left => (p.1.1.count (Icc (-p.2) 0) : ℝ) - p.2
  | .right => (p.1.1.count (Icc L (L + p.2)) : ℝ) - p.2

theorem measurable_boundaryInteriorDiscrepancy (A : BoundarySide) (L : ℝ) :
    Measurable (boundaryInteriorDiscrepancy A L) := by
  let Q := (Configuration × Configuration) × ℝ
  have hX : Measurable (fun p : Q => p.1.1) := measurable_fst.fst
  have hY : Measurable (fun p : Q => p.1.2) := measurable_fst.snd
  have hs : Measurable (fun p : Q => p.2) := measurable_snd
  cases A
  · change Measurable (fun p : Q => (p.1.2.count (Icc 0 p.2) : ℝ) - (p.1.1.count (Icc 0 p.2) : ℝ))
    let E : Q → ℝ × ℝ := fun p => (0, p.2)
    have hE : Measurable E := measurable_const.prodMk hs
    simpa only [boundaryInteriorDiscrepancy, replacementArcDiscrepancy,
      E, Function.comp_def, Pi.sub_def] using
      (Configuration.measurable_real_count_Icc_endpoints.comp (hY.prodMk hE)).sub
        (Configuration.measurable_real_count_Icc_endpoints.comp (hX.prodMk hE))
  · change Measurable (fun p : Q => (p.1.2.count (Icc (L-p.2) L) : ℝ) - (p.1.1.count (Icc (L-p.2) L) : ℝ))
    let E : Q → ℝ × ℝ := fun p => (L - p.2, L)
    have hE : Measurable E := (measurable_const.sub hs).prodMk measurable_const
    simpa only [boundaryInteriorDiscrepancy, replacementArcDiscrepancy,
      E, Function.comp_def, Pi.sub_def] using
      (Configuration.measurable_real_count_Icc_endpoints.comp (hY.prodMk hE)).sub
        (Configuration.measurable_real_count_Icc_endpoints.comp (hX.prodMk hE))

theorem measurable_boundaryExteriorDiscrepancy (A : BoundarySide) (L : ℝ) :
    Measurable (boundaryExteriorDiscrepancy A L) := by
  cases A
  · exact (Configuration.measurable_real_count_Icc_endpoints.comp
      (measurable_fst.fst.prodMk (measurable_snd.neg.prodMk measurable_const))).sub measurable_snd
  · exact (Configuration.measurable_real_count_Icc_endpoints.comp
      (measurable_fst.fst.prodMk (measurable_const.prodMk (measurable_const.add measurable_snd)))).sub
      measurable_snd

theorem circularReplacementJoint_fst {β L : ℝ} {P : PointProcess} (hβ : 0 < β) (hL : 0 < L) :
    (circularReplacementJoint P β hL).fst = (P : Measure Configuration) := by
  let n := fun γ : Configuration => γ.count (box L)
  have hn : Measurable n := Configuration.measurable_count (measurableSet_box L)
  let _ : IsMarkovKernel (circularReplacementKernel β hL n hn) :=
    circularReplacementKernel_markov hβ hL n hn
  exact Measure.fst_compProd _ _

theorem circularReplacementJoint_probability {β L : ℝ} {P : PointProcess} (hβ : 0 < β) (hL : 0 < L) :
    IsProbabilityMeasure (circularReplacementJoint P β hL) := by
  let n := fun γ : Configuration => γ.count (box L)
  have hn : Measurable n := Configuration.measurable_count (measurableSet_box L)
  let _ : IsMarkovKernel (circularReplacementKernel β hL n hn) :=
    circularReplacementKernel_markov hβ hL n hn
  change IsProbabilityMeasure ((P : Measure Configuration) ⊗ₘ circularReplacementKernel β hL n hn)
  infer_instance

theorem boundaryInteriorDiscrepancy_linear {β : ℝ} {P : PointProcess}
    (hβ : 0 < β) (hI : UnitIntensity P) (hP : LinearCountDiscrepancy P)
    (hCβ : LinearCircularArcCountBound β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℝ} (hL : 0 < L) (A : BoundarySide) {s : ℝ}, s ∈ Ioo 0 L →
      (∫⁻ p, ENNReal.ofReal ((boundaryInteriorDiscrepancy A L (p,s)) ^ 2)
        ∂circularReplacementJoint P β hL) ≤ ENNReal.ofReal (C * s) := by
  obtain ⟨C, hC, hM⟩ := replacementArcDiscrepancy_linear hβ hI hP hCβ
  refine ⟨C, hC, fun {L} hL A {s} hs => ?_⟩
  cases A
  · simpa only [boundaryInteriorDiscrepancy, sub_zero] using hM hL le_rfl hs.1.le hs.2.le
  · simpa only [boundaryInteriorDiscrepancy, sub_sub_cancel] using
      hM hL (sub_nonneg.mpr hs.2.le) (sub_le_self _ hs.1.le) le_rfl

/-- The exterior second moment is the process variance, by the first
marginal identity and stationarity. -/
theorem boundaryExteriorDiscrepancy_secondMoment {β L : ℝ} {P : PointProcess}
    (hβ : 0 < β) (hL : 0 < L) (hP : IsStationary P) (A : BoundarySide) (t : ℝ) :
    (∫⁻ p, ENNReal.ofReal ((boundaryExteriorDiscrepancy A L (p,t)) ^ 2)
      ∂circularReplacementJoint P β hL) = countDiscrepancySecondMoment P 0 t := by
  let a := match A with | .left => -t | .right => L
  let f := fun γ : Configuration => ENNReal.ofReal (((γ.count (Icc a (a + t)) : ℝ) - t) ^ 2)
  have hf : Measurable f := by
    exact ((((measurable_of_countable (fun j : ℕ => (j : ℝ))).comp
      (Configuration.measurable_count measurableSet_Icc)).sub_const t).pow_const 2).ennreal_ofReal
  have hω (p : Configuration × Configuration) :
      ENNReal.ofReal ((boundaryExteriorDiscrepancy A L (p,t)) ^ 2) = f p.1 := by
    cases A <;> simp [boundaryExteriorDiscrepancy, f, a]
  simp_rw [hω, ← lintegral_map hf measurable_fst]
  change (∫⁻ γ, f γ ∂(circularReplacementJoint P β hL).fst) = _
  rw [circularReplacementJoint_fst hβ hL, ← countDiscrepancySecondMoment_translate hP a t]
  simp only [countDiscrepancySecondMoment, add_sub_cancel_left, f]

theorem measurable_countDiscrepancySecondMoment_origin (P : PointProcess) :
    Measurable (fun t => countDiscrepancySecondMoment P 0 t) := by
  let F := fun p : ℝ × Configuration =>
    ENNReal.ofReal (((p.2.count (Icc 0 p.1) : ℝ) - p.1) ^ 2)
  have hF : Measurable F :=
    (((Configuration.measurable_real_count_Icc_endpoints.comp
      (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))).sub
      measurable_fst).pow_const 2).ennreal_ofReal
  have he (t : ℝ) : countDiscrepancySecondMoment P 0 t =
      ∫⁻ γ, F (t,γ) ∂(P : Measure Configuration) := by
    simp only [countDiscrepancySecondMoment, sub_zero, F]
  simp_rw [he]
  exact hF.lintegral_prod_right'

private theorem realCountVariance (P : PointProcess) {C : ℝ} (hC : 0 ≤ C)
    (hP : ∀ a b : ℝ, a ≤ b → countDiscrepancySecondMoment P a b ≤ ENNReal.ofReal (C * (b - a)))
    {t : ℝ} (ht : 0 < t) :
    let v := (countDiscrepancySecondMoment P 0 t).toReal
    ENNReal.ofReal v = countDiscrepancySecondMoment P 0 t ∧ 0 ≤ v ∧ v ≤ C * t := by
  have hBound : countDiscrepancySecondMoment P 0 t ≤ ENNReal.ofReal (C * t) := by
    simpa only [sub_zero] using hP 0 t ht.le
  have hFin := (hBound.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨ENNReal.ofReal_toReal hFin, ENNReal.toReal_nonneg, ?_⟩
  apply ENNReal.toReal_le_of_le_ofReal
  · exact mul_nonneg hC ht.le
  · exact hBound

/-- The signed bilinear tail for one side of the window. -/
def boundarySideTail (A : BoundarySide) (L : ℝ) (p : Configuration × Configuration) : ℝ :=
  ∫ st, exteriorDiscrepancyIntegrand (boundaryInteriorDiscrepancy A L)
    (boundaryExteriorDiscrepancy A L) (p,st) ∂exteriorTailMeasure L

private theorem boundarySideTail_geometry {β : ℝ} {P : PointProcess}
    (hβ : 0 < β) (hP : IsStationary P) (hI : UnitIntensity P)
    (hPVar : LinearCountDiscrepancy P) (hCβ : LinearCircularArcCountBound β) :
    ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧
      let v := fun t : ℝ => (countDiscrepancySecondMoment P 0 t).toReal
      (∀ t > 0, 0 ≤ v t ∧ v t ≤ C * t) ∧
      ∀ {L : ℝ} (hL : 0 < L) (side : BoundarySide),
        let μ := circularReplacementJoint P β hL
        let S := boundaryInteriorDiscrepancy side L
        let D := boundaryExteriorDiscrepancy side L
        (∀ s ∈ Ioo 0 L, (∫⁻ p, ENNReal.ofReal ((S (p,s)) ^ 2) ∂μ) ≤ ENNReal.ofReal (A * s)) ∧
        (∀ t > 0, (∫⁻ p, ENNReal.ofReal ((D (p,t)) ^ 2) ∂μ) ≤ ENNReal.ofReal (v t)) := by
  obtain ⟨A, hA, hIn⟩ := boundaryInteriorDiscrepancy_linear hβ hI hPVar hCβ
  obtain ⟨C, hC, hOut⟩ := hPVar
  refine ⟨C, A, hC, hA, fun t ht => (realCountVariance P hC hOut ht).2, ?_⟩
  intro L hL side
  refine ⟨fun s hs => hIn hL side hs, fun t ht => ?_⟩
  rw [boundaryExteriorDiscrepancy_secondMoment hβ hL hP, (realCountVariance P hC hOut ht).1]

/-- Lemma 6.4 (44), proving absolute integrability on the full joint law
and the scalar first-moment bound for the signed side tail. -/
theorem boundarySideTail_integrable {β : ℝ} {P : PointProcess}
    (hβ : 0 < β) (hP : IsStationary P) (hI : UnitIntensity P)
    (hPVar : LinearCountDiscrepancy P) (hCβ : LinearCircularArcCountBound β) :
    ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧
      ∀ {L : ℝ} (hL : 0 < L) (side : BoundarySide),
        let μ := circularReplacementJoint P β hL
        let v := fun t : ℝ => (countDiscrepancySecondMoment P 0 t).toReal
        let S := boundaryInteriorDiscrepancy side L
        let D := boundaryExteriorDiscrepancy side L
        Integrable (exteriorDiscrepancyIntegrand S D) (μ.prod (exteriorTailMeasure L)) ∧
        Integrable (boundarySideTail side L) μ ∧
        (∫⁻ p, ∫⁻ st, ENNReal.ofReal |exteriorDiscrepancyIntegrand S D (p,st)|
          ∂exteriorTailMeasure L ∂μ) ≤ ENNReal.ofReal (2 * Real.sqrt A * Real.sqrt C * L) ∧
        (∫ p, |boundarySideTail side L p| ∂μ) ≤ Real.sqrt A * exteriorVarianceTailIntegral v L := by
  obtain ⟨C, A, hC, hA, hV, hB⟩ := boundarySideTail_geometry hβ hP hI hPVar hCβ
  refine ⟨C, A, hC, hA, fun {L} hL side => ?_⟩
  let μ := circularReplacementJoint P β hL
  let _ : IsProbabilityMeasure μ := circularReplacementJoint_probability hβ hL
  let _ : SFinite (exteriorTailMeasure L) := by unfold exteriorTailMeasure; infer_instance
  let v := fun t : ℝ => (countDiscrepancySecondMoment P 0 t).toReal
  have hv : Measurable v := (measurable_countDiscrepancySecondMoment_origin P).ennreal_toReal
  have hS := measurable_boundaryInteriorDiscrepancy side L
  have hD := measurable_boundaryExteriorDiscrepancy side L
  obtain ⟨hSM, hDM⟩ := hB hL side
  have hInt := integrable_exteriorDiscrepancyIntegrand (μ := μ) hS hD hv hA hC hV hSM hDM
  refine ⟨hInt, hInt.integral_prod_left, ?_,
    integral_abs_exteriorDiscrepancy_le (μ := μ) hS hD hv hA hC hV hSM hDM⟩
  apply (lintegral_exteriorDiscrepancy_le (μ := μ) hS hD hv hA hC hV hSM hDM).trans
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ Real.sqrt A * (2 * Real.sqrt C * L) :=
      mul_le_mul_of_nonneg_left (exteriorVarianceTailIntegral_le hv hC (fun t ht => (hV t ht).2) hL.le).2
        (Real.sqrt_nonneg _)
    _ = _ := by ring

/-- The absolute mean of the part of a signed side tail beyond a real cutoff
vanishes as the cutoff tends to infinity. -/
theorem tendsto_lintegral_boundarySideTail_remainder {β L : ℝ} {P : PointProcess}
    (hβ : 0 < β) (hL : 0 < L) (hS : IsStationary P) (hI : UnitIntensity P)
    (hLinear : LinearCountDiscrepancy P) (hCircular : LinearCircularArcCountBound β)
    (side : BoundarySide) :
    Tendsto (fun T : ℝ => ∫⁻ (x : (Configuration × Configuration) × (ℝ × ℝ)),
      {z | T < z.2.2}.indicator (fun z => ENNReal.ofReal
        |exteriorDiscrepancyIntegrand (boundaryInteriorDiscrepancy side L)
          (boundaryExteriorDiscrepancy side L) z|) x
      ∂(circularReplacementJoint P β hL).prod (exteriorTailMeasure L)) atTop (𝓝 0) := by
  let μ := (circularReplacementJoint P β hL).prod (exteriorTailMeasure L)
  let f := exteriorDiscrepancyIntegrand (boundaryInteriorDiscrepancy side L)
    (boundaryExteriorDiscrepancy side L)
  let F := fun x => ENNReal.ofReal |f x|
  let A := fun T : ℝ => {x : (Configuration × Configuration) × (ℝ × ℝ) | T < x.2.2}
  have hf : Measurable F := by
    simpa only [F, Real.norm_eq_abs] using
      (measurable_exteriorDiscrepancyIntegrand (measurable_boundaryInteriorDiscrepancy side L)
        (measurable_boundaryExteriorDiscrepancy side L)).norm.ennreal_ofReal
  have hA (T : ℝ) : MeasurableSet (A T) :=
    measurable_snd.snd (measurableSet_Ioi : MeasurableSet (Ioi T))
  obtain ⟨_, _, _, _, hBounds⟩ := boundarySideTail_integrable hβ hS hI hLinear hCircular
  have hInt : Integrable f μ := (hBounds hL side).1
  have hFinite : (∫⁻ x, F x ∂μ) ≠ ∞ := by
    simpa only [F, ← Real.enorm_eq_ofReal_abs] using
      (hasFiniteIntegral_iff_enorm.mp hInt.hasFiniteIntegral).ne
  suffices Tendsto (fun T : ℝ => ∫⁻ x, (A T).indicator F x ∂μ) atTop
      (𝓝 (∫⁻ _x, (0 : ℝ≥0∞) ∂μ)) by simpa only [lintegral_zero] using this
  refine tendsto_lintegral_filter_of_dominated_convergence F
    (Eventually.of_forall fun T => hf.indicator (hA T)) ?_ hFinite ?_
  · exact Eventually.of_forall fun T => ae_of_all _ fun x => by
      by_cases hx : x ∈ A T <;> simp [hx]
  · apply ae_of_all
    intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop x.2.2] with T hT
    exact (indicator_of_notMem (not_lt.mpr hT) F).symm

/-- The absolute mean of the finite endpoint term in (47) is bounded by
the integral of its absolute integrand. This upper bound vanishes at infinity. -/
theorem lintegral_boundarySideEndpoint_le {β L : ℝ} {P : PointProcess}
    (hβ : 0 < β) (hL : 0 < L) (hS : IsStationary P) (hI : UnitIntensity P)
    (hLinear : LinearCountDiscrepancy P) (hCircular : LinearCircularArcCountBound β)
    (side : BoundarySide) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T > 0,
      (∫⁻ p, (∫⁻ s in Ioo (0 : ℝ) L, ENNReal.ofReal
        |boundaryInteriorDiscrepancy side L (p,s) * boundaryExteriorDiscrepancy side L (p,T) /
          (s + T)|) ∂circularReplacementJoint P β hL) ≤ ENNReal.ofReal (C / Real.sqrt T) := by
  obtain ⟨C, A, hC, hA, hV, hBounds⟩ := boundarySideTail_geometry hβ hS hI hLinear hCircular
  refine ⟨(Real.sqrt (A * L) * Real.sqrt C) * L, by positivity, fun T hT => ?_⟩
  let μ := circularReplacementJoint P β hL
  have : IsProbabilityMeasure μ := circularReplacementJoint_probability hβ hL
  let S := boundaryInteriorDiscrepancy side L
  let D := boundaryExteriorDiscrepancy side L
  have hSmeas : Measurable S := measurable_boundaryInteriorDiscrepancy side L
  have hDmeas : Measurable (fun p => D (p,T)) :=
    (measurable_boundaryExteriorDiscrepancy side L).comp (measurable_id.prodMk measurable_const)
  have hFmeas : Measurable (fun x : (Configuration × Configuration) × ℝ =>
      ENNReal.ofReal |S x * D (x.1,T) / (x.2 + T)|) := by
    simpa only [Real.norm_eq_abs, Pi.div_apply, Pi.mul_apply, Function.comp_apply] using
      ((hSmeas.mul (hDmeas.comp measurable_fst)).div (measurable_snd.add_const T)).norm.ennreal_ofReal
  obtain ⟨hIn, hOut⟩ := hBounds hL side
  change (∫⁻ p, (∫⁻ s in Ioo (0 : ℝ) L, ENNReal.ofReal |S (p,s) * D (p,T) / (s + T)|) ∂μ) ≤ _
  rw [lintegral_lintegral_swap hFmeas.aemeasurable]
  let B := (Real.sqrt (A * L) * Real.sqrt C) / Real.sqrt T
  calc
    _ ≤ ∫⁻ _s in Ioo 0 L, ENNReal.ofReal B := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo : MeasurableSet (Ioo 0 L))]
        with s hs
      have hPos : 0 < s + T := add_pos hs.1 hT
      have hS' : Measurable (fun p => S (p,s)) :=
        hSmeas.comp (measurable_id.prodMk measurable_const)
      have hAbs : Measurable (fun p => ENNReal.ofReal |S (p,s) * D (p,T)|) := by
        simpa only [Real.norm_eq_abs, Pi.mul_apply] using (hS'.mul hDmeas).norm.ennreal_ofReal
      simp_rw [abs_div, abs_of_pos hPos, ENNReal.ofReal_div_of_pos hPos,
        ENNReal.div_eq_inv_mul]
      rw [lintegral_const_mul _ hAbs]
      have hc := lintegral_abs_mul_le_rpow μ hS' hDmeas
      have hsBound := (hIn s hs).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hs.2.le hA))
      have htBound := (hOut T hT).trans (ENNReal.ofReal_le_ofReal (hV T hT).2)
      have hc' := hc.trans (mul_le_mul' (ENNReal.rpow_le_rpow hsBound (by norm_num))
        (ENNReal.rpow_le_rpow htBound (by norm_num)))
      refine (mul_le_mul' (le_refl _) hc').trans ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (p := (1 / 2 : ℝ)) (mul_nonneg hA hL.le) (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg (p := (1 / 2 : ℝ)) (mul_nonneg hC hT.le) (by norm_num),
        ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
        ← ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_div_of_pos hPos]
      apply ENNReal.ofReal_le_ofReal
      dsimp only [B]
      rw [Real.sqrt_mul hC, ← mul_assoc, mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hsqrt : 0 < Real.sqrt T := Real.sqrt_pos.2 hT
      rw [← one_div (Real.sqrt T)]
      apply (div_le_div_iff₀ hPos hsqrt).mpr
      rw [Real.mul_self_sqrt hT.le, one_mul]
      linarith [hs.1]
    _ = _ := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ B)]
      congr 1
      dsimp only [B]
      ring

theorem tendsto_lintegral_boundarySideEndpoint {β L : ℝ} {P : PointProcess}
    (hβ : 0 < β) (hL : 0 < L) (hS : IsStationary P) (hI : UnitIntensity P)
    (hLinear : LinearCountDiscrepancy P) (hCircular : LinearCircularArcCountBound β)
    (side : BoundarySide) :
    Tendsto (fun T : ℝ =>
      ∫⁻ p, (∫⁻ s in Ioo (0 : ℝ) L, ENNReal.ofReal
        |boundaryInteriorDiscrepancy side L (p,s) * boundaryExteriorDiscrepancy side L (p,T) /
          (s + T)|) ∂circularReplacementJoint P β hL) atTop (𝓝 0) := by
  obtain ⟨C, _, hBound⟩ := lintegral_boundarySideEndpoint_le hβ hL hS hI hLinear hCircular side
  have hC : Tendsto (fun T : ℝ => C / Real.sqrt T) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul C
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp hC)
    (Eventually.of_forall fun _ => zero_le)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact hBound T hT

def boundarySideTailFirstMoment (P : PointProcess) (β : ℝ) (A : BoundarySide) (L : ℝ) : ℝ :=
  if hL : 0 < L then
    ∫ p, |boundarySideTail A L p| ∂circularReplacementJoint P β hL
  else 0

/-- The stochastic sublinear estimate (49) for each signed bilinear side. -/
theorem boundarySideTailFirstMoment_sublinear {β : ℝ} {P : PointProcess}
    (hβ : 0 < β) (hP : IsStationary P) (hI : UnitIntensity P)
    (hPVar : LinearCountDiscrepancy P) (hsub : SublinearCountDiscrepancy P)
    (hCβ : LinearCircularArcCountBound β) (side : BoundarySide) :
    Tendsto (fun L => boundarySideTailFirstMoment P β side L / L) atTop (𝓝 0) := by
  obtain ⟨C, hC, hV⟩ := hPVar
  obtain ⟨_, A, _, _, hBound⟩ := boundarySideTail_integrable hβ hP hI ⟨C, hC, hV⟩ hCβ
  let v := fun t : ℝ => (countDiscrepancySecondMoment P 0 t).toReal
  have hv : Measurable v := (measurable_countDiscrepancySecondMoment_origin P).ennreal_toReal
  have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hsub
  simp only [ENNReal.toReal_zero] at ht
  have hvSub : Tendsto (fun t => v t / t) atTop (𝓝 0) := by
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    change (countDiscrepancySecondMoment P 0 t / ENNReal.ofReal t).toReal = v t / t
    rw [ENNReal.toReal_div, ENNReal.toReal_ofReal ht.le]
  have hu := (exteriorVarianceTailIntegral_sublinear hv hC
    (fun t ht => (realCountVariance P hC hV ht).2.2) hvSub).const_mul (Real.sqrt A)
  simp only [mul_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    rw [boundarySideTailFirstMoment, dite_eq_left hL]
    exact div_nonneg (integral_nonneg (fun _ => abs_nonneg _)) hL.le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    rw [boundarySideTailFirstMoment, dite_eq_left hL, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hBound hL side).2.2.2 hL.le

end
end SineBetaDLR
end
