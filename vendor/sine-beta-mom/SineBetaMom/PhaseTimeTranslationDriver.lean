module

public import SineBetaMom.BrownianCylinderLaw

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace SineBetaMom

/-- Move time zero to `s`, center the Brownian driver there, and reindex the
phase so the spectral parameter in the phase equation has the same meaning. -/
@[reducible] noncomputable def phaseModelTimeTranslate (P : PhaseModel) (β s : ℝ) : PhaseModel :=
  { P with
    noise := fun t ω => P.noise (t+s) ω - P.noise s ω
    phase := fun spectral t => P.phase (spectral * Real.exp (-(β*s/4))) (t+s) }

theorem noiseIncrement_phaseModelTimeTranslate (P : PhaseModel) (β s a b : ℝ) :
    noiseIncrement (phaseModelTimeTranslate P β s) a b = noiseIncrement P (a+s) (b+s) := by
  funext ω
  exact sub_sub_sub_cancel_right _ _ _

/-- The past shifts by the same time translation. Both sides use increments
whose right endpoints lie in the indicated past. -/
theorem noisePast_phaseModelTimeTranslate (P : PhaseModel) (β s t : ℝ) :
    noisePast (phaseModelTimeTranslate P β s) t = noisePast P (t+s) := by
  apply le_antisymm
  · refine iSup_le fun a => iSup_le fun b => iSup_le fun hab => iSup_le fun hbt => ?_
    rw [noiseIncrement_phaseModelTimeTranslate]
    exact (measurable_noiseIncrement_past P (add_le_add hab (le_refl s))
      (add_le_add hbt (le_refl s))).comap_le
  · refine iSup_le fun a => iSup_le fun b => iSup_le fun hab => iSup_le fun hbt => ?_
    have h := measurable_noiseIncrement_past (phaseModelTimeTranslate P β s)
      (sub_le_sub_right hab s) ((sub_le_iff_le_add).mpr hbt)
    rw [noiseIncrement_phaseModelTimeTranslate, sub_add_cancel, sub_add_cancel] at h
    exact h.comap_le

theorem allNoise_phaseModelTimeTranslate (P : PhaseModel) (β s : ℝ) :
    allNoise (phaseModelTimeTranslate P β s) = allNoise P := by
  unfold allNoise
  simp_rw [noisePast_phaseModelTimeTranslate]
  apply le_antisymm
  · exact iSup_le fun t => le_iSup (noisePast P) (t+s)
  · refine iSup_le fun t => ?_
    exact (sub_add_cancel t s).symm ▸ le_iSup (fun u => noisePast P (u+s)) (t-s)

theorem isBrownianNoise_phaseModelTimeTranslate {P : PhaseModel} (hP : IsBrownianNoise P)
    (β s : ℝ) : IsBrownianNoise (phaseModelTimeTranslate P β s) := by
  refine ⟨fun t => (hP.1 (t+s)).sub (hP.1 s), ?_, ?_⟩
  · filter_upwards [hP.2.1] with ω hω
    refine ⟨(hω.1.comp (continuous_id.add continuous_const)).sub continuous_const, ?_⟩
    simp
  · intro a b hab
    have h := hP.2.2 (a+s) (b+s) (add_le_add hab (le_refl s))
    change let G := gaussianReal 0 (Real.toNNReal (b-a))
      Measure.map (noiseIncrement (phaseModelTimeTranslate P β s) a b) P.law = G.prod G ∧
        Indep (noisePast (phaseModelTimeTranslate P β s) a)
          (MeasurableSpace.comap (noiseIncrement (phaseModelTimeTranslate P β s) a b)
            inferInstance) P.law
    rw [noiseIncrement_phaseModelTimeTranslate, noisePast_phaseModelTimeTranslate]
    simpa only [add_sub_add_right_eq_sub] using h

end SineBetaMom

end
