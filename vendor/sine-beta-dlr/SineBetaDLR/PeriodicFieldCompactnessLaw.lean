module

public import SineBetaDLR.PeriodicFieldCompactnessCode
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped Classical ENNReal

namespace SineBetaDLR

noncomputable section

/-- A nonnegative lower-semicontinuous observable keeps its expected bound under
weak limits of probability laws. The cap allows infinite values off the code range. -/
theorem lintegral_le_liminf_of_weak_lowerSemicontinuous {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [HasOuterApproxClosed X]
    {P : ℕ → ProbabilityMeasure X} {Q : ProbabilityMeasure X}
    (hP : Tendsto P atTop (𝓝 Q)) {F : X → ℝ≥0∞}
    (hF : Measurable F) (hLsc : LowerSemicontinuous F) :
    (∫⁻ x, F x ∂Q.toMeasure) ≤ atTop.liminf (fun j => ∫⁻ x, F x ∂(P j).toMeasure) := by
  let cap (m : ℕ) (x : X) : ℝ≥0∞ := min (F x) (m : ℝ≥0∞)
  let f (m : ℕ) (x : X) : ℝ := (cap m x).toReal
  have hcap (m : ℕ) : Measurable (cap m) := hF.min measurable_const
  have hcap_ne (m : ℕ) (x : X) : cap m x ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top m) (min_le_right _ _)
  have hCapReal (m : ℕ) (x : X) : ENNReal.ofReal (f m x) = cap m x :=
    ENNReal.ofReal_toReal (hcap_ne m x)
  have hOpen (m : ℕ) (t : ℝ) : IsOpen {x | t < f m x} := by
    by_cases ht : 0 ≤ t
    · have hEq : {x | t < f m x} = F ⁻¹' Ioi (ENNReal.ofReal t) ∩
          {x : X | ENNReal.ofReal t < (m : ℝ≥0∞)} := by
        ext x
        change t < f m x ↔ ENNReal.ofReal t < F x ∧ ENNReal.ofReal t < (m : ℝ≥0∞)
        rw [← lt_min_iff]
        change t < f m x ↔ ENNReal.ofReal t < cap m x
        rw [← hCapReal]
        constructor
        · exact fun h => (ENNReal.ofReal_lt_ofReal_iff (ht.trans_lt h)).mpr h
        · exact fun h => (ENNReal.ofReal_lt_ofReal_iff').mp h |>.1
      rw [hEq]
      apply (hLsc.isOpen_preimage _).inter
      by_cases h : ENNReal.ofReal t < (m : ℝ≥0∞) <;> simp [h]
    · have hEq : {x | t < f m x} = univ :=
        eq_univ_of_forall fun x => (lt_of_not_ge ht).trans_le ENNReal.toReal_nonneg
      rw [hEq]
      exact isOpen_univ
  have hCap (m : ℕ) : (∫⁻ x, cap m x ∂Q.toMeasure) ≤
      atTop.liminf (fun j => ∫⁻ x, F x ∂(P j).toMeasure) := by
    have hLayer (μ : Measure X) : (∫⁻ x, cap m x ∂μ) =
        ∫⁻ t in Ioi (0 : ℝ), μ {x | t < f m x} := by
      simp_rw [← hCapReal]
      exact lintegral_eq_lintegral_meas_lt μ (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
        (hcap m).ennreal_toReal.aemeasurable
    rw [hLayer]
    calc
      _ ≤ ∫⁻ t in Ioi (0 : ℝ), atTop.liminf (fun j => (P j).toMeasure {x | t < f m x}) := by
        apply lintegral_mono
        intro t
        exact ProbabilityMeasure.le_liminf_measure_open_of_tendsto hP (hOpen m t)
      _ ≤ atTop.liminf (fun j => ∫⁻ t in Ioi (0 : ℝ), (P j).toMeasure {x | t < f m x}) := by
        apply lintegral_liminf_le
        intro j
        exact (show Antitone (fun t : ℝ => (P j).toMeasure {x | t < f m x}) from
          fun a b hab => measure_mono fun x hx => hab.trans_lt hx).measurable
      _ ≤ _ := by
        apply liminf_le_liminf (Eventually.of_forall fun j => ?_)
        rw [← hLayer]
        exact lintegral_mono fun x => min_le_left _ _
  have hmono : Monotone cap := fun a b hab x => min_le_min_left _ (by exact_mod_cast hab)
  have hEq (x : X) : (⨆ m : ℕ, cap m x) = F x := by
    change (⨆ m : ℕ, F x ⊓ (m : ℝ≥0∞)) = _
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  calc
    _ = ∫⁻ x, ⨆ m : ℕ, cap m x ∂Q.toMeasure := lintegral_congr fun x => (hEq x).symm
    _ = ⨆ m, ∫⁻ x, cap m x ∂Q.toMeasure := lintegral_iSup hcap hmono
    _ ≤ _ := iSup_le hCap

section HilbertFamily

variable {I : Type*} [Countable I] {H : I → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
  [∀ i, CompleteSpace (H i)] [∀ i, SecondCountableTopology (H i)]
  [∀ i, MeasurableSpace (H i)] [∀ i, BorelSpace (H i)]

/-- Code space for countably many Hilbert fields. The product uses only real coordinates. -/
abbrev HilbertFamilyCoordinateSpace (I : Type*) := I → ℕ → ℝ

theorem exists_hilbertCoordinate_closedBalls_measure_compl_le
    (P : ℕ → Measure (HilbertFamilyCoordinateSpace I)) (B : I → ℝ≥0∞)
    (hB : ∀ i, B i < ⊤)
    (hInt : ∀ n i, (∫⁻ z, hilbertWeakCoordinateSq (H := H i) (z i) ∂P n) ≤ B i)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ R : I → ℝ, ∀ n, P n (univ.pi (fun i => hilbertWeakCoordinates ''
      Metric.closedBall (0 : H i) (R i)))ᶜ ≤ ε := by
  obtain ⟨δ, hδ, hδSum⟩ := ENNReal.exists_pos_tsum_mul_lt_of_countable hε.ne' B
    (fun i => (hB i).ne)
  let C (i : I) : ℝ≥0∞ := ((δ i : ℝ≥0∞))⁻¹
  let K (i : I) : Set (ℕ → ℝ) := {z | hilbertWeakCoordinateSq (H := H i) z ≤ C i}
  have hCtop (i : I) : C i ≠ ⊤ := ENNReal.inv_ne_top.mpr (ENNReal.coe_pos.mpr (hδ i)).ne'
  have hCzero (i : I) : C i ≠ 0 := ENNReal.inv_ne_zero.mpr ENNReal.coe_ne_top
  have hEq (i : I) : K i = hilbertWeakCoordinates '' Metric.closedBall (0 : H i) (Real.sqrt (C i).toReal) :=
    Set.ext fun _ => hilbertWeakCoordinateSq_le_iff (hCtop i)
  refine ⟨fun i => Real.sqrt (C i).toReal, fun n => ?_⟩
  simp_rw [← hEq]
  have hCover : (univ.pi K)ᶜ ⊆ ⋃ i, {z : HilbertFamilyCoordinateSpace I |
      C i ≤ hilbertWeakCoordinateSq (H := H i) (z i)} := by
    intro z hz
    have h : ∃ i, ¬ z i ∈ K i := by
      simpa only [mem_compl_iff, mem_univ_pi, not_forall] using hz
    rcases h with ⟨i, hi⟩
    have hi' : ¬ hilbertWeakCoordinateSq (H := H i) (z i) ≤ C i := hi
    exact mem_iUnion.mpr ⟨i, show C i ≤ hilbertWeakCoordinateSq (H := H i) (z i) from
      (lt_of_not_ge hi').le⟩
  have hEach (i : I) :
      P n {z | C i ≤ hilbertWeakCoordinateSq (H := H i) (z i)} ≤ B i * δ i := by
    have hM := meas_ge_le_lintegral_div (μ := P n)
      ((measurable_hilbertWeakCoordinateSq (H := H i)).comp (measurable_pi_apply i)).aemeasurable
      (hCzero i) (hCtop i)
    apply hM.trans
    rw [div_eq_mul_inv, show (C i)⁻¹ = (δ i : ℝ≥0∞) from inv_inv _]
    exact mul_le_mul' (hInt n i) le_rfl
  exact ((measure_mono hCover).trans ((measure_iUnion_le _).trans
    (ENNReal.tsum_le_tsum hEach))).trans hδSum.le

theorem isTightMeasureSet_hilbert_coordinates_of_squared_bound
    (P : ℕ → Measure (HilbertFamilyCoordinateSpace I)) (B : I → ℝ≥0∞)
    (hB : ∀ i, B i < ⊤)
    (hInt : ∀ n i, (∫⁻ z, hilbertWeakCoordinateSq (H := H i) (z i) ∂P n) ≤ B i) :
    IsTightMeasureSet (range P) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨R, hR⟩ := exists_hilbertCoordinate_closedBalls_measure_compl_le P B hB hInt hε
  refine ⟨univ.pi (fun i => hilbertWeakCoordinates '' Metric.closedBall (0 : H i) (R i)),
    isCompact_univ_pi (fun i => isCompact_image_hilbertWeakCoordinates_closedBall (R i)), ?_⟩
  rintro ν ⟨n, rfl⟩
  exact hR n

private theorem isTight_subsequence_of_tendsto {X : Type*}
    [TopologicalSpace X] [IsCompletelyMetrizableSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {P : ℕ → ProbabilityMeasure X} {Q : ProbabilityMeasure X}
    (h : Tendsto P atTop (𝓝 Q)) :
    IsTightMeasureSet (range fun j => (P j).toMeasure) := by
  let := upgradeIsCompletelyMetrizable X
  have hC := h.isCompact_insert_range
  have hK : IsCompact (closure (range P)) := hC.of_isClosed_subset isClosed_closure
    (closure_minimal (subset_insert _ _) hC.isClosed)
  have ht := isTightMeasureSet_of_isCompact_closure hK
  have hR : {μ : Measure X | ∃ p ∈ range P, (p : Measure X) = μ} =
      range (fun j => (P j).toMeasure) := (range_comp _ _).symm
  exact hR ▸ ht

/-- Tightness and weak compactness for a joint configuration and Hilbert-coordinate law.
The limit keeps the exact first marginal and each expected local squared-norm bound. -/
theorem exists_weakSubsequence_of_hilbert_coordinate_bounds {X : Type*}
    [TopologicalSpace X] [IsCompletelyMetrizableSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]
    (P : ℕ → ProbabilityMeasure (X × HilbertFamilyCoordinateSpace I)) (Pinf : ProbabilityMeasure X)
    (hPinf : Tendsto (fun n => (P n).map Prod.fst) atTop (𝓝 Pinf))
    (B : I → ℝ≥0∞) (hB : ∀ i, B i < ⊤)
    (hInt : ∀ n i, (∫⁻ z, hilbertWeakCoordinateSq (H := H i) (z.2 i) ∂(P n).toMeasure) ≤ B i) :
    ∃ Q : ProbabilityMeasure (X × HilbertFamilyCoordinateSpace I), ∃ s : ℕ → ℕ,
      StrictMono s ∧ Tendsto (P ∘ s) atTop (𝓝 Q) ∧ Q.map Prod.fst = Pinf ∧
      (∀ i, (∫⁻ z, hilbertWeakCoordinateSq (H := H i) (z.2 i) ∂Q.toMeasure) ≤ B i) ∧
      (∀ᵐ z ∂Q.toMeasure, ∀ i, z.2 i ∈ range (hilbertWeakCoordinates : H i → ℕ → ℝ)) := by
  let Y := HilbertFamilyCoordinateSpace I
  have hFt : IsTightMeasureSet (range fun n => ((P n).map Prod.fst).toMeasure) :=
    isTight_subsequence_of_tendsto hPinf
  have hSt : IsTightMeasureSet (range fun n => ((P n).map Prod.snd).toMeasure) := by
    apply isTightMeasureSet_hilbert_coordinates_of_squared_bound
      (H := H) (B := B) _ hB
    intro n i
    have hi : Measurable (fun z : Y => hilbertWeakCoordinateSq (H := H i) (z i)) :=
      (measurable_hilbertWeakCoordinateSq (H := H i)).comp (measurable_pi_apply i)
    rw [ProbabilityMeasure.toMeasure_map, lintegral_map hi measurable_snd]
    exact hInt n i
  let A := range (fun n => (P n).toMeasure)
  have hAR : {μ : Measure (X × Y) | ∃ p ∈ range P, (p : Measure (X × Y)) = μ} = A :=
    (range_comp _ _).symm
  have hF : Measure.fst '' A = range (fun n => ((P n).map Prod.fst).toMeasure) :=
    (range_comp _ _).symm
  have hS : Measure.snd '' A = range (fun n => ((P n).map Prod.snd).toMeasure) :=
    (range_comp _ _).symm
  have hT : IsTightMeasureSet A := IsTightMeasureSet.prodMk (hF.symm ▸ hFt) (hS.symm ▸ hSt)
  have hC := isCompact_closure_of_isTightMeasureSet (S := range P) (hAR.symm ▸ hT)
  obtain ⟨Q, _, s, hs, hQ⟩ := hC.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  have hm : Q.map Prod.fst = Pinf := tendsto_nhds_unique
    (((ProbabilityMeasure.continuous_map continuous_fst).tendsto Q).comp hQ)
    (hPinf.comp hs.tendsto_atTop)
  have hQI (i : I) : (∫⁻ z, hilbertWeakCoordinateSq (H := H i) (z.2 i) ∂Q.toMeasure) ≤ B i := by
    refine (lintegral_le_liminf_of_weak_lowerSemicontinuous hQ
      ((measurable_hilbertWeakCoordinateSq (H := H i)).comp ((measurable_pi_apply i).comp measurable_snd))
      ((lowerSemicontinuous_hilbertWeakCoordinateSq (H := H i)).comp
        ((continuous_apply i).comp continuous_snd))).trans ?_
    simpa only [Function.comp_apply, liminf_const] using (liminf_le_liminf (f := (atTop : Filter ℕ))
      (Eventually.of_forall fun j => hInt (s j) i))
  refine ⟨Q, s, hs, hQ, hm, hQI, ae_all_iff.mpr fun i => ?_⟩
  have hfinite := ae_lt_top' (((measurable_hilbertWeakCoordinateSq (H := H i)).comp
    ((measurable_pi_apply i).comp measurable_snd)).aemeasurable) ((hQI i).trans_lt (hB i)).ne
  filter_upwards [hfinite] with z hz
  by_contra hc
  change hilbertWeakCoordinateSq (H := H i) (z.2 i) < ⊤ at hz
  simp only [hilbertWeakCoordinateSq, ite_eq_right hc, lt_self_iff_false] at hz

end HilbertFamily

end

end SineBetaDLR

end
