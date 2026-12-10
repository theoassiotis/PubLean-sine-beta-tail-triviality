module

public import CollisionNoncollision.CanonicalRationalPath
public import CollisionNoncollision.DyadicJumpDetection
public import CollisionNoncollision.RationalMarkovPastEvents

/-! The entire real past of a reconstructed live continuous trajectory is
measurable from its rational past on the Borel set of good trajectories. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped Classical ENNReal NNReal Topology

noncomputable section

attribute [local instance] configurationPathMetric
local instance : BorelSpace Configuration := SineBetaDLR.Configuration.vague_borelSpace

private theorem exists_rationalPast_approximation {t : Time} {r : ℚ≥0} (ht : t ≤ rationalNNReal r) :
    ∃ q : ℕ → ℚ≥0, (∀ n, q n ≤ r) ∧
      Tendsto (fun n => rationalNNReal (q n)) atTop (𝓝 t) := by
  rcases eq_or_lt_of_le (show 0 ≤ t from zero_le) with h0 | h0
  · subst t
    exact ⟨fun _ => 0, fun _ => zero_le, by simpa only [rationalNNReal_zero] using tendsto_const_nhds⟩
  · have hReal : 0 < (t : ℝ) := h0
    refine ⟨dyadicJumpLeft (t : ℝ), fun n => ?_, ?_⟩
    · exact_mod_cast (dyadicJumpLeft_lt hReal n).le.trans (show (t : ℝ) ≤ (r : ℝ) from ht)
    · have hLeft := (tendsto_dyadicJumpLeft hReal).mono_right nhdsWithin_le_nhds
      simpa only [Function.comp_def, Real.toNNReal_coe,
        show ∀ q : ℚ≥0, (q : ℝ).toNNReal = rationalNNReal q from fun q =>
          Subtype.ext (Real.coe_toNNReal _ (NNRat.cast_nonneg q))] using
        (continuous_real_toNNReal.tendsto (t : ℝ)).comp hLeft

theorem exists_rationalPast_event_on_canonical_good {F : ℕ → Set Configuration}
    (hF : ∀ n, IsCompact (F n)) (r : ℚ≥0) {A : Set Path}
    (hA : MeasurableSet[pathFiltration (rationalNNReal r)] A) :
    ∃ B : Set (ℚ≥0 → Configuration), MeasurableSet[rationalPastFiltration r] B ∧
      ∀ ω, CanonicalRationalPathGood F ω →
        (canonicalRationalPath F hF ω ∈ A ↔ ω ∈ B) := by
  let S : Set (ℚ≥0 → Configuration) := {ω | CanonicalRationalPathGood F ω}
  let m : MeasurableSpace S := (rationalPastFiltration r).comap Subtype.val
  let P : S → Path := fun ω => canonicalRationalPath F hF ω.val
  have hEval (t : Time) (ht : t ≤ rationalNNReal r) :
      Measurable[m, inferInstance] (fun ω : S => (P ω).val t) := by
    let : MeasurableSpace S := m
    obtain ⟨q, hqr, hq⟩ := exists_rationalPast_approximation ht
    have hQ (n : ℕ) : Measurable (fun ω : S => ω.val (q n)) := by
      have hh : Measurable[rationalPastFiltration r, inferInstance]
          (fun ω : ℚ≥0 → Configuration => ω (q n)) := by
        rw [rationalPastFiltration_eq_iSup]
        exact Measurable.iSup' ⟨q n, hqr n⟩ (comap_measurable _)
      exact hh.comp (comap_measurable Subtype.val)
    have hL (ω : S) :
        Tendsto (fun n => ω.val (q n)) atTop (𝓝 (rationalTrajectoryExtend ω.val t)) := by
      have hTrace (n : ℕ) := rationalTrajectoryExtend_eq hF ω.property (q n)
      exact ((continuous_rationalTrajectoryExtend hF ω.property).continuousAt.tendsto.comp hq).congr hTrace
    have hR : Measurable (fun ω : S => rationalTrajectoryExtend ω.val t) :=
      measurable_of_tendsto_metrizable hQ (tendsto_pi_nhds.mpr hL)
    have hEq : (fun ω : S => (P ω).val t) = fun ω : S => .inl (rationalTrajectoryExtend ω.val t) := by
      funext ω
      have hω : CanonicalRationalPathGood F ω.val := ω.property
      rw [show P ω = canonicalRationalPath F hF ω.val from rfl, canonicalRationalPath, dite_eq_left hω]
      rfl
    rw [hEq]
    exact measurable_inl.comp hR
  have hP : Measurable[m, pathFiltration (rationalNNReal r)] P := by
    apply measurable_iff_comap_le.mpr
    rw [pathFiltration, MeasurableSpace.comap_iSup]
    apply iSup_le
    intro t
    rw [MeasurableSpace.comap_comp]
    exact (hEval t.val t.property).comap_le
  obtain ⟨B, hB, hEq⟩ := hP hA
  refine ⟨B, hB, fun ω hω => ?_⟩
  exact (Set.ext_iff.mp hEq ⟨ω, hω⟩).symm

end

end CollisionNoncollision

end
