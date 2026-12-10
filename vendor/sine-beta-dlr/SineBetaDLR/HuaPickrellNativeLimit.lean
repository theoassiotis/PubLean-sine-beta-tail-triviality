module

public import SineBetaDLR.HuaPickrellBoundaryConfiguration
public import SineBetaDLR.ConfigurationVague
public import OrbitalBetaRandomEntire.EnsemblePointConfiguration

@[expose] public section

open Filter MeasureTheory Set
open OrbitalBetaRandomEntire OV.Ensembles
open scoped ENNReal Topology BigOperators

namespace SineBetaDLR

noncomputable section

local instance instVagueTopologyHuaPickrellNative : TopologicalSpace Configuration := Configuration.vagueTopology

/-- Zero in the native Hua–Pickrell parameter convention, with no restriction on β. -/
def nativeZeroHPParameter : HPParameter := ⟨0, by norm_num⟩

private theorem hpZeroWeight_eq {N : ℕ} (β : ℝ) (x : Fin N → ℝ) :
    ENNReal.ofReal (hpRawWeight β 0 x) = huaPickrellZeroWeight β x := by
  rw [huaPickrellZeroWeight_eq_indexPairs]
  simp [hpRawWeight, hpOneBody, hpShift, huaPickrellZeroOneBody, vandermondePower, indexPairs]

private theorem hpZeroRaw_map_x (β : ℝ) (N : ℕ) :
    (hpUnnormalized β 0 N).map OV.Tuple.x = huaPickrellZeroChamberRaw β N := by
  rw [hpUnnormalized_map_x, huaPickrellZeroChamberRaw, huaPickrellDescendingChamber]
  simp_rw [hpZeroWeight_eq]

theorem nativeHuaPickrellZeroRow_map_x (β : ℝ) (hβ : 0 < β) (N : ℕ) :
    ((OV.Orbital.rowLaw (nativeHuaPickrellArrayLaw β hβ nativeZeroHPParameter) N :
      Measure (OV.Tuple N))).map OV.Tuple.x = huaPickrellZeroChamberLaw β N := by
  have hx : Measurable (OV.Tuple.x : OV.Tuple N → Fin N → ℝ) := OV.Tuple.measurable_x
  have h := congrArg (fun μ : Measure (Fin N → ℝ) => μ univ) (hpZeroRaw_map_x β N)
  rw [Measure.map_apply hx MeasurableSet.univ, preimage_univ] at h
  rw [nativeHuaPickrellArrayLaw_rowMeasure]
  change ((hpUnnormalized β 0 N univ)⁻¹ • hpUnnormalized β 0 N).map OV.Tuple.x = _
  rw [Measure.map_smul _ hx.aemeasurable, hpZeroRaw_map_x, h, huaPickrellZeroChamberLaw]

/-- The rank-`N` configuration on the native array, in the actual circular scaling. -/
def nativeHuaPickrellCayleyRow (N : ℕ) (a : OV.InterlacingArray) : Configuration :=
  huaPickrellPrincipalCayleyConfiguration (a.row N).x

theorem measurable_nativeHuaPickrellCayleyRow (N : ℕ) :
    Measurable (nativeHuaPickrellCayleyRow N) :=
  ((measurable_huaPickrellPrincipalCayleyConfiguration N).comp OV.Tuple.measurable_x).comp
    (OV.InterlacingArray.measurable_row N)

theorem nativeHuaPickrellCayleyRow_law (β : ℝ) (hβ : 0 < β) (N : ℕ) :
    (nativeHuaPickrellArrayLaw β hβ nativeZeroHPParameter : Measure OV.InterlacingArray).map
      (nativeHuaPickrellCayleyRow N) = circularConfigurationLaw β N := by
  let μ := nativeHuaPickrellArrayLaw β hβ nativeZeroHPParameter
  have hRow : (OV.Orbital.rowLaw μ N : Measure (OV.Tuple N)) =
      (μ : Measure OV.InterlacingArray).map (fun a => a.row N) :=
    ProbabilityMeasure.toMeasure_map μ
  rw [show nativeHuaPickrellCayleyRow N =
      (huaPickrellPrincipalCayleyConfiguration ∘ OV.Tuple.x) ∘ (fun a : OV.InterlacingArray => a.row N)
      from rfl,
    ← Measure.map_map ((measurable_huaPickrellPrincipalCayleyConfiguration N).comp
      OV.Tuple.measurable_x) (OV.InterlacingArray.measurable_row N), ← hRow,
    ← Measure.map_map (measurable_huaPickrellPrincipalCayleyConfiguration N) OV.Tuple.measurable_x,
    nativeHuaPickrellZeroRow_map_x β hβ N, map_huaPickrellZeroChamberLaw_principalConfiguration]

/-- The reciprocal of the two signed native boundary sequences, with zero omitted. -/
def nativeHuaPickrellCayleyBoundary (a : OV.InterlacingArray) : Configuration :=
  huaPickrellBoundaryConfiguration (nativeArrayBoundary a).pos (nativeArrayBoundary a).neg

theorem measurable_nativeHuaPickrellCayleyBoundary : Measurable nativeHuaPickrellCayleyBoundary := by
  have hp : Measurable (fun ω : OV.Parameters => ω.pos) :=
    measurable_pi_iff.mpr (fun i => (OV.Parameters.continuous_pos i).measurable)
  have hn : Measurable (fun ω : OV.Parameters => ω.neg) :=
    measurable_pi_iff.mpr (fun i => (OV.Parameters.continuous_neg i).measurable)
  exact measurable_huaPickrellBoundaryConfiguration.comp
    ((hp.prodMk hn).comp measurable_nativeArrayBoundary)

/-- Almost-sure vague convergence on the same native array used for the finite laws. -/
theorem nativeHuaPickrellCayleyRow_ae_tendsto (β : ℝ) (hβ : 0 < β) :
    ∀ᵐ a ∂(nativeHuaPickrellArrayLaw β hβ nativeZeroHPParameter : Measure OV.InterlacingArray),
      Tendsto (fun N => nativeHuaPickrellCayleyRow N a) atTop
        (𝓝 (nativeHuaPickrellCayleyBoundary a)) := by
  filter_upwards [nativeHuaPickrell_ae_conditions β hβ nativeZeroHPParameter,
    nativeHuaPickrell_ae_normalized_point_tests (E := ℝ) β hβ nativeZeroHPParameter]
    with a hConditions hTests
  let u := fun (N : ℕ) (j : Fin N) => (a.row N).x j / (N : ℝ)
  let ω := nativeArrayBoundary a
  have hSq := ((a.normalized_conditions_iff ω).mp hConditions).2.2.2
  have hBound : ∃ B : ℝ, ∀ᶠ N in atTop, ∑ j, (u N j) ^ 2 ≤ B := by
    refine ⟨ω.delta + 1, ?_⟩
    filter_upwards [hSq.eventually (eventually_lt_nhds (show ω.delta < ω.delta + 1 by linarith))]
      with N h
    have hEq : (∑ j, (u N j) ^ 2) = (a.row N).sumSq / (N : ℝ) ^ 2 := by
      simp_rw [u, div_pow]
      rw [← Finset.sum_div]
      rfl
    exact hEq.trans_le h.le
  show Tendsto _ _ (@nhds Configuration Configuration.vagueTopology _)
  simp only [nhds_iInf, tendsto_iInf, nhds_induced, tendsto_comap_iff]
  rintro ⟨f, hf, hs⟩
  have h := tendsto_sum_huaPickrellScaledCayley u hBound hf hs
    (hTests (huaPickrellReciprocalTest f) (continuous_huaPickrellReciprocalTest hf hs)
      (huaPickrellReciprocalTest_vanishes_near_zero hs))
  rw [← integral_huaPickrellBoundaryConfiguration ω.pos_sq_summable ω.neg_sq_summable hf hs] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  change (∑ j, f (huaPickrellScaledCayley N (u N j))) =
    ∫ x, f x ∂(nativeHuaPickrellCayleyRow N a).measure
  rw [nativeHuaPickrellCayleyRow, huaPickrellPrincipalCayleyConfiguration,
    Configuration.integral_ofTuple]
  exact Finset.sum_congr rfl fun j _ => congrArg f (huaPickrellScaledCayley_div_eq_principal hN _)

/-- The limit law from the explicit coupled native Hua–Pickrell boundary. -/
def nativeHuaPickrellSineBeta (β : ℝ) (hβ : 0 < β) : PointProcess :=
  (nativeHuaPickrellArrayLaw β hβ nativeZeroHPParameter).map
    nativeHuaPickrellCayleyBoundary

/-- The exact circular weak limit exists for every positive β. -/
theorem isSineBeta_nativeHuaPickrell (β : ℝ) (hβ : 0 < β) :
    IsSineBeta β (nativeHuaPickrellSineBeta β hβ) := by
  intro F hF hMeas hBound
  let μ := nativeHuaPickrellArrayLaw β hβ nativeZeroHPParameter
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hBound
  have hInt (N : ℕ) :
      (∫ γ, F γ ∂circularConfigurationLaw β N) =
        ∫ a, F (nativeHuaPickrellCayleyRow N a) ∂(μ : Measure OV.InterlacingArray) := by
    rw [← nativeHuaPickrellCayleyRow_law β hβ N,
      integral_map_of_stronglyMeasurable (measurable_nativeHuaPickrellCayleyRow N)
        hMeas.stronglyMeasurable]
  simp_rw [hInt]
  rw [nativeHuaPickrellSineBeta, ProbabilityMeasure.toMeasure_map,
    integral_map_of_stronglyMeasurable measurable_nativeHuaPickrellCayleyBoundary
      hMeas.stronglyMeasurable]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => B)
  · exact Eventually.of_forall (fun N =>
      (hMeas.comp (measurable_nativeHuaPickrellCayleyRow N)).aestronglyMeasurable)
  · exact Eventually.of_forall (fun N => ae_of_all _ (fun a => hB _ ⟨_, rfl⟩))
  · exact integrable_const _
  · filter_upwards [nativeHuaPickrellCayleyRow_ae_tendsto β hβ] with a ha
    exact hF.continuousAt.tendsto.comp ha

theorem exists_isSineBeta (β : ℝ) (hβ : 0 < β) : ∃ S : PointProcess, IsSineBeta β S :=
  ⟨nativeHuaPickrellSineBeta β hβ, isSineBeta_nativeHuaPickrell β hβ⟩

end

end SineBetaDLR

end
