module

public import SineBetaDLR.FiniteBoundaryTailLimit
public import SineBetaDLR.FiniteBoundaryBackground
public import SineBetaDLR.CircularRandomSectorMoment

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace SineBetaDLR

noncomputable section

/-- The left exterior is closed at the cutoff and open at the window.
The right exterior has the converse endpoint convention. -/
theorem cutoff_diff_box_eq {L : ℝ} (hL : 0 < L) {p : ℕ} (hp : L ≤ (p : ℝ) / 2) :
    cutoff p \ box L = Ico (-(p : ℝ) / 2) 0 ∪ Ioc L ((p : ℝ) / 2) := by
  ext x
  simp only [cutoff, box_of_pos hL, Set.mem_sdiff, mem_Icc, mem_union, mem_Ico, mem_Ioc,
    not_and_or, not_le]
  constructor
  · rintro ⟨⟨hl, hr⟩, h | h⟩
    · exact Or.inl ⟨hl,h⟩
    · exact Or.inr ⟨h,hr⟩
  · rintro (⟨hl,h⟩ | ⟨h,hr⟩)
    · exact ⟨⟨hl,by linarith⟩,Or.inl h⟩
    · exact ⟨⟨by linarith,hr⟩, Or.inr h⟩

/-- Fixed-window endpoints can be included in the two exterior restrictions
for a measure vanishing at both endpoints. -/
theorem restrict_cutoff_diff_box {μ : Measure ℝ} {L : ℝ} (hL : 0 < L) {p : ℕ}
    (hp : L ≤ (p : ℝ) / 2) (h0 : μ {0} = 0) (hEndpoint : μ {L} = 0) :
    μ.restrict (cutoff p \ box L) =
      μ.restrict (Icc (-((p : ℝ) / 2)) 0) + μ.restrict (Icc L ((p : ℝ) / 2)) := by
  have hDisjoint : Disjoint (Ico (-(p : ℝ) / 2) 0) (Ioc L ((p : ℝ) / 2)) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    linarith [hx.2,hy.1]
  rw [← neg_div, cutoff_diff_box_eq hL hp, Measure.restrict_union hDisjoint measurableSet_Ioc,
    Measure.restrict_congr_set (Ico_ae_eq_Icc' h0),
    Measure.restrict_congr_set (Ioc_ae_eq_Icc' hEndpoint)]

/-- Cancel the common finite-cutoff reference in the exact triple from
Definition 6.1. The resulting move acts from the actual `γ|[0,L]` to `Y`. -/
theorem boundaryPotentialCutoff_split_eq {L : ℝ} (hL : 0 < L)
    {r : ℕ → Configuration} (hr : ∀ j, r j ∈ Configuration.fibre (box L) j)
    {n : Configuration → ℕ} (p : ℕ) (hp : 1 ≤ p ∧ box L ⊆ cutoff p)
    (γ Y : Configuration)
    (hc : n (γ.restrict (box L)ᶜ (intervalWindow L hL).measurable.compl) = γ.count (box L))
    (hY : Y ∈ Configuration.fibre (box L) (γ.count (box L))) :
    let Λ := intervalWindow L hL
    let X := γ.restrict (box L) Λ.measurable
    boundaryPotentialCutoff L hL r n p (γ.restrict (box L)ᶜ Λ.measurable.compl,X,Y) =
      truncatedMove Λ p Y γ +
        ((∫ x, intervalPotential L x ∂Y.measure) - ∫ x, intervalPotential L x ∂X.measure) := by
  let Λ := intervalWindow L hL
  let ξ := γ.restrict Λ.carrierᶜ Λ.measurable.compl
  let X := γ.restrict Λ.carrier Λ.measurable
  have hX : X ∈ Configuration.fibre (box L) (γ.count (box L)) :=
    γ.restrict_fibre Λ.measurable Λ.bounded
  have hX' : X ∈ Configuration.fibre Λ.carrier (n ξ) := hc.symm ▸ hX
  have hY' : Y ∈ Configuration.fibre Λ.carrier (n ξ) := hc.symm ▸ hY
  have hp' : 1 ≤ p ∧ Λ.carrier ⊆ cutoff p := hp
  have hXRestr : X.measure.restrict Λ.carrier = X.measure :=
    Measure.restrict_eq_self_of_ae_mem hX.1
  have hXzero : truncatedMove Λ p X γ = 0 := by
    rw [truncatedMove, hXRestr]
    exact sub_self _
  have hYMove := truncatedMove_glued_reference Λ p Y γ (r (n ξ)) (hr _).1
  have hXMove := truncatedMove_glued_reference Λ p X γ (r (n ξ)) (hr _).1
  change (exteriorPotentialCutoff Λ r n p ξ Y - exteriorPotentialCutoff Λ r n p ξ X) +
      ((∫ x, intervalPotential L x ∂Y.measure) - ∫ x, intervalPotential L x ∂X.measure) =
    truncatedMove Λ p Y γ +
      ((∫ x, intervalPotential L x ∂Y.measure) - ∫ x, intervalPotential L x ∂X.measure)
  simp only [exteriorPotentialCutoff, ite_eq_left (And.intro hp' hY'),
    ite_eq_left (And.intro hp' hX')]
  rw [hYMove, hXMove, hXzero]
  ring

/-- Almost-sure absence of a fixed atom in each circular replacement sector. -/
theorem ae_circularReplacement_measure_singleton_eq_zero {β L : ℝ}
    (hβ : 0 < β) (hL : 0 < L) (N : ℕ) (a : ℝ) :
    ∀ᵐ Y ∂circularReplacement β L hL N, Y.measure {a} = 0 := by
  apply (lintegral_eq_zero_iff (Configuration.measurable_apply (measurableSet_singleton a))).mp
  rw [circularReplacement_intensity hβ hL N (measurableSet_singleton a),
    measure_mono_null inter_subset_left (measure_singleton a), mul_zero]

/-- The candidate and replacement both avoid the two fixed window endpoints
almost surely on the actual joint replacement law. -/
theorem ae_circularReplacementJoint_window_endpoints {β L : ℝ} {P : PointProcess}
    (hβ : 0 < β) (hL : 0 < L) (hI : UnitIntensity P) :
    ∀ᵐ p ∂circularReplacementJoint P β hL,
      p.1.measure {0} = 0 ∧ p.1.measure {L} = 0 ∧
      p.2.measure {0} = 0 ∧ p.2.measure {L} = 0 := by
  apply Measure.ae_compProd_of_ae_ae
  · exact ((measurableSet_eq_fun ((Configuration.measurable_apply (measurableSet_singleton 0)).comp
        measurable_fst) measurable_const).inter
      ((measurableSet_eq_fun ((Configuration.measurable_apply (measurableSet_singleton L)).comp
          measurable_fst) measurable_const).inter
        ((measurableSet_eq_fun ((Configuration.measurable_apply (measurableSet_singleton 0)).comp
            measurable_snd) measurable_const).inter
          (measurableSet_eq_fun ((Configuration.measurable_apply (measurableSet_singleton L)).comp
            measurable_snd) measurable_const))))
  · filter_upwards [ae_measure_singleton_eq_zero hI 0, ae_measure_singleton_eq_zero hI L] with γ h0 hEnd
    filter_upwards [ae_circularReplacement_measure_singleton_eq_zero hβ hL (γ.count (box L)) 0,
      ae_circularReplacement_measure_singleton_eq_zero hβ hL (γ.count (box L)) L] with Y hY0 hYEnd
    exact ⟨h0,hEnd,hY0,hYEnd⟩

theorem ae_circularReplacementJoint_mem_fibre {β L : ℝ} {P : PointProcess}
    (hβ : 0 < β) (hL : 0 < L) :
    ∀ᵐ p ∂circularReplacementJoint P β hL,
      p.2 ∈ Configuration.fibre (box L) (p.1.count (box L)) := by
  apply Measure.ae_compProd_of_ae_ae
    (Configuration.measurableSet_fibre_variable (measurableSet_box L) measurable_snd
      ((Configuration.measurable_count (measurableSet_box L)).comp measurable_fst))
  exact ae_of_all _ fun γ => ae_circularReplacement_mem_fibre hβ hL (γ.count (box L))

/-- The total Lebesgue background in the finite-cutoff decomposition,
centered by its value at the left endpoint. -/
def finiteBoundaryBackgroundDifference (L R : ℝ) (p : Configuration × Configuration) : ℝ :=
  centeredCutoffBackgroundIntegral L R p.2 -
    centeredCutoffBackgroundIntegral L R (p.1.restrict (box L) (measurableSet_box L))

theorem measurable_finiteBoundaryBackgroundDifference {L R : ℝ} (hL : 0 < L) (hR : 0 < R) :
    Measurable (finiteBoundaryBackgroundDifference L R) :=
  let hComp := measurable_centeredCutoffBackgroundIntegral hL hR
  (hComp.comp measurable_snd).sub
    (hComp.comp ((Configuration.measurable_restrict (measurableSet_box L)).comp measurable_fst))

theorem lintegral_abs_finiteBoundaryBackgroundDifference_le {β L R : ℝ} {P : PointProcess}
    (hβ : 0 < β) (hL : 0 < L) (hI : UnitIntensity P) (hR : 2 * L ≤ R) :
    (∫⁻ p, ENNReal.ofReal |finiteBoundaryBackgroundDifference L R p|
      ∂circularReplacementJoint P β hL) ≤ ENNReal.ofReal (8 * L ^ 3 / R) := by
  let μ := circularReplacementJoint P β hL
  let c := 8 * L ^ 2 / R
  have hRpos : 0 < R := by linarith
  have hc : 0 ≤ c := by positivity
  have hN : Measurable (fun p : Configuration × Configuration => (p.1.count (box L) : ℝ≥0∞)) :=
    (measurable_of_countable (fun j : ℕ => (j : ℝ≥0∞))).comp
      ((Configuration.measurable_count (measurableSet_box L)).comp measurable_fst)
  have hMean : (∫⁻ p : Configuration × Configuration, (p.1.count (box L) : ℝ≥0∞) ∂μ) =
      ENNReal.ofReal L := by
    let N := fun γ : Configuration => (γ.count (box L) : ℝ≥0∞)
    have hNm : Measurable N :=
      (measurable_of_countable (fun j : ℕ => (j : ℝ≥0∞))).comp
        (Configuration.measurable_count (measurableSet_box L))
    calc
      _ = ∫⁻ γ, N γ ∂μ.fst := (lintegral_map (μ := μ) hNm measurable_fst).symm
      _ = _ := by rw [circularReplacementJoint_fst hβ hL, hI.lintegral_count_box hL]
  calc
    _ ≤ ∫⁻ p : Configuration × Configuration, ENNReal.ofReal c * (p.1.count (box L) : ℝ≥0∞) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_circularReplacementJoint_mem_fibre hβ hL] with p hp
      have hX := p.1.restrict_fibre (measurableSet_box L) (isBounded_box L)
      have hB := centeredCutoffBackgroundIntegral_sub_abs_le hL hR hX hp
      change |finiteBoundaryBackgroundDifference L R p| ≤ 8 * (p.1.count (box L) : ℝ) * L ^ 2 / R at hB
      have hEq : 8 * (p.1.count (box L) : ℝ) * L ^ 2 / R = c * (p.1.count (box L) : ℝ) := by
        dsimp only [c]
        ring
      rw [hEq] at hB
      simpa only [ENNReal.ofReal_mul hc, ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hB
    _ = _ := by
      rw [lintegral_const_mul _ hN, hMean, ← ENNReal.ofReal_mul hc]
      congr 1
      dsimp only [c]
      ring

theorem tendsto_lintegral_abs_finiteBoundaryBackgroundDifference {β L : ℝ} {P : PointProcess}
    (hβ : 0 < β) (hL : 0 < L) (hI : UnitIntensity P) :
    Tendsto (fun R : ℝ => ∫⁻ p, ENNReal.ofReal |finiteBoundaryBackgroundDifference L R p|
      ∂circularReplacementJoint P β hL) atTop (𝓝 0) := by
  have hBound : Tendsto (fun R : ℝ => ENNReal.ofReal (8 * L ^ 3 / R)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_id.const_div_atTop (8 * L ^ 3))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hBound
    (Eventually.of_forall fun _ => zero_le)
  filter_upwards [eventually_ge_atTop (2 * L)] with R hR
  exact lintegral_abs_finiteBoundaryBackgroundDifference_le hβ hL hI hR

/-- The finite cutoff interaction splits into two centered exterior
interactions and the full-cutoff Lebesgue background. -/
theorem finiteExteriorInteraction_add_compensation {L : ℝ}
    (hL : 0 < L) {p : ℕ} (hp : L ≤ (p : ℝ) / 2) (γ η : Configuration)
    (h0 : γ.measure {0} = 0) (hEnd : γ.measure {L} = 0)
    (hη : η ∈ Configuration.Inside (box L)) :
    let R := (p : ℝ) / 2
    (∫ x, (∫ y in cutoff p \ box L, logKernel (x-y) ∂γ.measure) ∂η.measure) +
      (∫ x, intervalPotential L x ∂η.measure) =
      (∫ x, ((∫ y in Icc (-R) 0, logKernel (x-y) ∂γ.measure) -
        (∫ y in Icc (-R) 0, logKernel (x-y))) ∂η.measure) +
      (∫ x, ((∫ y in Icc L R, logKernel (x-y) ∂γ.measure) -
        (∫ y in Icc L R, logKernel (x-y))) ∂η.measure) +
      ∫ x, cutoffBackground R x ∂η.measure := by
  let R := (p : ℝ) / 2
  let E := fun x => ∫ y in cutoff p \ box L, logKernel (x-y) ∂γ.measure
  let A := fun x => (∫ y in Icc (-R) 0, logKernel (x-y) ∂γ.measure) -
    ∫ y in Icc (-R) 0, logKernel (x-y)
  let B := fun x => (∫ y in Icc L R, logKernel (x-y) ∂γ.measure) -
    ∫ y in Icc L R, logKernel (x-y)
  have hRow (x : ℝ) : E x + intervalPotential L x = A x + B x + cutoffBackground R x := by
    dsimp only [E, A, B, R]
    rw [restrict_cutoff_diff_box hL hp h0 hEnd, integral_add_measure
      (γ.integrable_restrict_bounded measurableSet_Icc (Metric.isBounded_Icc _ _) _)
      (γ.integrable_restrict_bounded measurableSet_Icc (Metric.isBounded_Icc _ _) _),
      cutoffBackground_eq_exterior_add_intervalPotential hL hp x]
    ring
  have hInt (f : ℝ → ℝ) : Integrable f η.measure := by
    rw [← Measure.restrict_eq_self_of_ae_mem hη]
    exact η.integrable_restrict_bounded (measurableSet_box L) (isBounded_box L) f
  change (∫ x, E x ∂η.measure) + (∫ x, intervalPotential L x ∂η.measure) =
    (∫ x, A x ∂η.measure) + (∫ x, B x ∂η.measure) + ∫ x, cutoffBackground R x ∂η.measure
  rw [← integral_add (hInt E) (hInt (intervalPotential L))]
  calc
    _ = ∫ x, ((A x + B x) + cutoffBackground R x) ∂η.measure :=
      integral_congr_ae (ae_of_all _ hRow)
    _ = _ := by
      rw [integral_add (hInt (fun x => A x + B x)) (hInt (cutoffBackground R)),
        integral_add (hInt A) (hInt B)]

private theorem tendsto_lintegral_abs_add_sub_add {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f g : ℝ → Ω → ℝ} {F G : Ω → ℝ}
    (hf : ∀ᶠ R : ℝ in atTop, Measurable (f R)) (hF : Measurable F)
    (h₁ : Tendsto (fun R => ∫⁻ p, ENNReal.ofReal |f R p - F p| ∂μ) atTop (𝓝 0))
    (h₂ : Tendsto (fun R => ∫⁻ p, ENNReal.ofReal |g R p - G p| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun R => ∫⁻ p, ENNReal.ofReal |(f R p + g R p) - (F p + G p)| ∂μ)
      atTop (𝓝 0) := by
  have hT := h₁.add h₂
  rw [zero_add] at hT
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT
    (Eventually.of_forall fun _ => zero_le)
  filter_upwards [hf] with R hMeas
  have hLeft : Measurable (fun p => ENNReal.ofReal |f R p - F p|) := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using (hMeas.sub hF).norm.ennreal_ofReal
  rw [← lintegral_add_left hLeft]
  apply lintegral_mono
  intro p
  change ENNReal.ofReal |(f R p + g R p) - (F p + G p)| ≤
    ENNReal.ofReal |f R p - F p| + ENNReal.ofReal |g R p - G p|
  rw [show (f R p + g R p) - (F p + G p) = (f R p - F p) + (g R p - G p) by ring,
    ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (abs_add_le _ _)

/-- The sum of the finite endpoint and truncated bilinear terms for one side. -/
def finiteBoundarySideApproximation (side : BoundarySide) (L T : ℝ)
    (p : Configuration × Configuration) : ℝ :=
  finiteBoundaryEndpoint side L T p + finiteBoundarySideTail side L T p

theorem measurable_finiteBoundarySideApproximation (side : BoundarySide) (L T : ℝ) :
    Measurable (finiteBoundarySideApproximation side L T) :=
  (measurable_finiteBoundaryEndpoint side L T).add (measurable_finiteBoundarySideTail side L T)

theorem tendsto_lintegral_abs_finiteBoundarySideApproximation_sub {β L : ℝ} {P : PointProcess}
    (hβ : 0 < β) (hL : 0 < L) (hS : IsStationary P) (hI : UnitIntensity P)
    (hLinear : LinearCountDiscrepancy P) (hCircular : LinearCircularArcCountBound β)
    (side : BoundarySide) :
    Tendsto (fun T : ℝ => ∫⁻ p, ENNReal.ofReal
      |finiteBoundarySideApproximation side L T p - boundarySideTail side L p|
      ∂circularReplacementJoint P β hL) atTop (𝓝 0) := by
  simpa only [zero_add, sub_zero, finiteBoundarySideApproximation] using
    (tendsto_lintegral_abs_add_sub_add (F := fun _ => 0)
      (Eventually.of_forall (measurable_finiteBoundaryEndpoint side L)) measurable_const
      (by simpa only [sub_zero] using
        tendsto_lintegral_abs_finiteBoundaryEndpoint hβ hL hS hI hLinear hCircular side)
      (tendsto_lintegral_abs_finiteBoundarySideTail_sub hβ hL hS hI hLinear hCircular side))

/-- Both finite exterior corrections and their joint Lebesgue compensation.
Here `R` is the half-length of the original centered cutoff. -/
def finiteBoundaryApproximation (L R : ℝ) (p : Configuration × Configuration) : ℝ :=
  (finiteBoundarySideApproximation .left L R p + finiteBoundarySideApproximation .right L (R-L) p) +
    finiteBoundaryBackgroundDifference L R p

theorem measurable_finiteBoundaryApproximation {L R : ℝ} (hL : 0 < L) (hR : 0 < R) :
    Measurable (finiteBoundaryApproximation L R) :=
  ((measurable_finiteBoundarySideApproximation .left L R).add
    (measurable_finiteBoundarySideApproximation .right L (R-L))).add
      (measurable_finiteBoundaryBackgroundDifference hL hR)

theorem tendsto_lintegral_abs_finiteBoundaryApproximation_sub {β L : ℝ} {P : PointProcess}
    (hβ : 0 < β) (hL : 0 < L) (hS : IsStationary P) (hI : UnitIntensity P)
    (hLinear : LinearCountDiscrepancy P) (hCircular : LinearCircularArcCountBound β) :
    Tendsto (fun R : ℝ => ∫⁻ p, ENNReal.ofReal
      |finiteBoundaryApproximation L R p - (boundarySideTail .left L p + boundarySideTail .right L p)|
      ∂circularReplacementJoint P β hL) atTop (𝓝 0) := by
  have hLeft := tendsto_lintegral_abs_finiteBoundarySideApproximation_sub hβ hL hS hI hLinear hCircular .left
  have hShift : Tendsto (fun R : ℝ => R - L) atTop atTop := by
    simpa only [sub_eq_add_neg, id_eq] using tendsto_atTop_add_const_right atTop (-L) tendsto_id
  have hRight := (tendsto_lintegral_abs_finiteBoundarySideApproximation_sub
    hβ hL hS hI hLinear hCircular .right).comp hShift
  simp only [Function.comp_def] at hRight
  have hBoth := tendsto_lintegral_abs_add_sub_add
    (Eventually.of_forall (measurable_finiteBoundarySideApproximation .left L))
    (measurable_boundarySideTail .left L) hLeft hRight
  have hMeas : ∀ᶠ R : ℝ in atTop,
      Measurable (fun x => finiteBoundarySideApproximation .left L R x +
        finiteBoundarySideApproximation .right L (R-L) x) :=
    Eventually.of_forall fun R => (measurable_finiteBoundarySideApproximation .left L R).add
      (measurable_finiteBoundarySideApproximation .right L (R-L))
  simpa only [add_zero, sub_zero, finiteBoundaryApproximation, Pi.add_apply] using
    (tendsto_lintegral_abs_add_sub_add (G := fun _ => 0) hMeas
      ((measurable_boundarySideTail .left L).add (measurable_boundarySideTail .right L)) hBoth
      (by simpa only [sub_zero] using tendsto_lintegral_abs_finiteBoundaryBackgroundDifference hβ hL hI))

end
end SineBetaDLR
end
