module

public import SineBetaMom.PhaseEntranceSpectralOrder
public import SineBetaMom.PhaseEntranceUniqueness
public import SineBetaMom.PhasePathObservationTransport
public import SineBetaMom.PhaseReferenceVersion
public import SineBetaMom.SinePhaseTransport

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace SineBetaMom

/-- The level set of the terminal angle, in the original real spectral
coordinate and with the full set of integer translates. -/
def terminalPhaseLevelSet (f : C(ℝ, ℝ)) (angle : ℝ) : Set ℝ :=
  {x | ∃ j : ℤ, f x = angle + (2 * Real.pi) * (j : ℝ)}

theorem ae_phase_order_of_solvesPhaseSDE {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    (hS : SolvesPhaseSDE P β δ) {x y : ℝ} (hxy : x ≤ y) :
    ∀ᵐ ω ∂P.law, ∀ t : ℝ, P.phase x t ω ≤ P.phase y t ω := by
  let f := phaseEntranceAllSpectra P β δ
  have hF : SolvesPhaseSDE (phaseWithSameNoise P f) β δ := solvesPhaseSDE_phaseEntranceAllSpectra hNoise hβ hδ
  filter_upwards [ae_phase_eq_of_same_noise_entrance hNoise hδ hS hF x,
    ae_phase_eq_of_same_noise_entrance hNoise hδ hS hF y,
    ae_phaseEntranceAllSpectra_le hNoise hβ hδ hxy] with ω hx hy h t
  exact (hx t).trans_le ((h t).trans_eq (hy t).symm)

private theorem eq_of_le_rational_brackets (f : C(ℝ, ℝ)) (x p : ℝ)
    (hl : ∀ q : ℚ, (q : ℝ) ≤ x → f (q : ℝ) ≤ p)
    (hr : ∀ q : ℚ, x ≤ (q : ℝ) → p ≤ f (q : ℝ)) : f x = p := by
  apply le_antisymm
  · by_contra! h
    have ho : IsOpen (f ⁻¹' Ioi p) := isOpen_Ioi.preimage f.continuous
    obtain ⟨r, hr0, hrsub⟩ := Metric.isOpen_iff.mp ho x h
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (sub_lt_self x hr0)
    have hqb : (q : ℝ) ∈ Metric.ball x r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hq₂.le)]
      linarith
    exact (not_lt_of_ge (hl q hq₂.le)) (hrsub hqb)
  · by_contra! h
    have ho : IsOpen (f ⁻¹' Iio p) := isOpen_Iio.preimage f.continuous
    obtain ⟨r, hr0, hrsub⟩ := Metric.isOpen_iff.mp ho x h
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (lt_add_of_pos_right x hr0)
    have hqb : (q : ℝ) ∈ Metric.ball x r := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hq₁.le)]
      linarith
    exact (not_lt_of_ge (hr q hq₁.le)) (hrsub hqb)

/-- An adapted pathwise version, with equality at all times for each fixed
spectral parameter, still satisfies the raw left-sum phase equation. -/
theorem solvesPhaseSDE_of_ae_same_noise_paths {P : PhaseModel} {β δ : ℝ}
    (hS : SolvesPhaseSDE P β δ) {f : ℝ → ℝ → P.Sample → ℝ}
    (hM : ∀ x t, @Measurable P.Sample ℝ (noisePast P t) inferInstance (f x t))
    (hEq : ∀ x, ∀ᵐ ω ∂P.law, ∀ t, f x t ω = P.phase x t ω) :
    SolvesPhaseSDE (phaseWithSameNoise P f) β δ := by
  intro x
  refine ⟨hM x, ?_, ?_⟩
  · filter_upwards [hEq x, (hS x).2.1] with ω he h
    change Continuous (fun t => P.phase x t ω) ∧ Tendsto (fun t => P.phase x t ω) atBot (𝓝 0) at h
    simpa only [phaseWithSameNoise, show (fun t => f x t ω) = (fun t => P.phase x t ω) from funext he] using h
  · intro a b hab
    apply ((hS x).2.2 a b hab).congr
    intro n
    apply lintegral_congr_ae
    filter_upwards [hEq x] with ω he
    simp only [phaseNoiseSum, phaseWithSameNoise, noiseIncrement, he]

/-- It suffices to identify the rational terminal phases with a continuous
spectral function and to prove that its level set is locally finite. Order
and raw adaptedness recover the exact strong phase model at all real spectra. -/
theorem exists_phaseModel_of_rationalSpectralExtension {P : PhaseModel} [IsProbabilityMeasure P.law]
    {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ) (hNoise : IsBrownianNoise P) (hS : SolvesPhaseSDE P β δ)
    (hT : Measurable P.terminal) (hLaw : P.law.map P.terminal = terminalLaw δ)
    (hI : Indep (MeasurableSpace.comap P.terminal inferInstance) (allNoise P) P.law)
    (hReg : ∀ᵐ ω ∂P.law, ∃ f : C(ℝ, ℝ), (∀ q : ℚ, f (q : ℝ) = P.phase (q : ℝ) 0 ω) ∧
      ∀ R : ℝ, (terminalPhaseLevelSet f (P.terminal ω) ∩ Icc (-R) R).Finite) :
    ∃ Q : PhaseModel, IsPhaseModel Q β δ ∧
      Q.law.map (rationalTerminalPhase Q) = P.law.map (rationalTerminalPhase P) := by
  classical
  let eval (ω : P.Sample) (q : ℚ) := P.phase (q : ℝ) 0 ω
  let f (ω : P.Sample) := phasePathFromRationalValues (eval ω)
  have hMeas : @Measurable P.Sample C(ℝ, ℝ) (noisePast P 0) inferInstance f :=
    measurable_phasePathFromRationalValues.comp (@Measurable.of_eval P.Sample ℚ (fun _ => ℝ)
      (noisePast P 0) _ eval fun q => (hS (q : ℝ)).1 0)
  have hExt (ω : P.Sample) (g : C(ℝ, ℝ)) (hg : ∀ q : ℚ, g (q : ℝ) = P.phase (q : ℝ) 0 ω) :
      f ω = g := by
    have he : eval ω = rationalPathEvaluation g := (funext hg).symm
    exact (congrArg phasePathFromRationalValues he).trans (phasePathFromRationalValues_leftInverse g)
  have hFixed (x : ℝ) : ∀ᵐ ω ∂P.law, f ω x = P.phase x 0 ω := by
    have hL : ∀ᵐ ω ∂P.law, ∀ q : ℚ, (q : ℝ) ≤ x → P.phase (q : ℝ) 0 ω ≤ P.phase x 0 ω := by
      apply ae_all_iff.mpr
      intro q
      by_cases hq : (q : ℝ) ≤ x
      · exact (ae_phase_order_of_solvesPhaseSDE hNoise hβ hδ hS hq).mono fun _ h _ => h 0
      · exact Eventually.of_forall fun _ h => (hq h).elim
    have hR : ∀ᵐ ω ∂P.law, ∀ q : ℚ, x ≤ (q : ℝ) → P.phase x 0 ω ≤ P.phase (q : ℝ) 0 ω := by
      apply ae_all_iff.mpr
      intro q
      by_cases hq : x ≤ (q : ℝ)
      · exact (ae_phase_order_of_solvesPhaseSDE hNoise hβ hδ hS hq).mono fun _ h _ => h 0
      · exact Eventually.of_forall fun _ h => (hq h).elim
    filter_upwards [hL, hR, hReg] with ω hl hr h
    obtain ⟨g, hg, _⟩ := h
    rw [hExt ω g hg]
    exact eq_of_le_rational_brackets g x (P.phase x 0 ω) (fun q hq => (hg q).le.trans (hl q hq))
      (fun q hq => (hr q hq).trans (hg q).ge)
  let patch (x t : ℝ) (ω : P.Sample) := if t = 0 then f ω x else P.phase x t ω
  let S := phaseWithSameNoise P patch
  have hM (x t : ℝ) : @Measurable P.Sample ℝ (noisePast P t) inferInstance (patch x t) := by
    by_cases ht : t = 0
    · subst t
      rw [show patch x 0 = fun ω => f ω x from funext fun _ => by simp [patch]]
      exact (ContinuousMap.measurable_eval x).comp hMeas
    · simpa only [patch, ite_eq_right ht] using (hS x).1 t
  have hEq (x : ℝ) : ∀ᵐ ω ∂P.law, ∀ t, patch x t ω = P.phase x t ω := by
    filter_upwards [hFixed x] with ω h t
    by_cases ht : t = 0
    · simpa [ht, patch] using h
    · simp only [patch, ite_eq_right ht]
  have hSS : SolvesPhaseSDE S β δ := solvesPhaseSDE_of_ae_same_noise_paths hS hM hEq
  have hSReg : ∀ᵐ ω ∂S.law, Continuous (fun spectral => S.phase spectral 0 ω) ∧
      ∀ R : ℝ, (phasePoints S ω ∩ Icc (-R) R).Finite := by
    filter_upwards [hReg] with ω h
    obtain ⟨g, hg, hf⟩ := h
    have he : (fun x => S.phase x 0 ω) = g := by
      funext x
      change (if (0 : ℝ) = 0 then f ω x else P.phase x 0 ω) = g x
      simp [hExt ω g hg]
    refine ⟨he ▸ g.continuous, ?_⟩
    have hSet : phasePoints S ω = terminalPhaseLevelSet g (P.terminal ω) := by
      ext x
      change (∃ j : ℤ, S.phase x 0 ω = S.terminal ω + (2 * Real.pi) * (j : ℝ)) ↔ _
      rw [show S.phase x 0 ω = g x from congrFun he x]
      rfl
    simpa only [hSet] using hf
  obtain ⟨Q, hQ, _, hQLaw⟩ := exists_phaseModel_of_almostSureRegularity
    (P := S) (show IsProbabilityMeasure S.law from ‹IsProbabilityMeasure P.law›) hNoise hSS hT hLaw hI hSReg
  refine ⟨Q, hQ, hQLaw.trans (Measure.map_congr ?_)⟩
  have hRat : ∀ᵐ ω ∂P.law, ∀ q : ℚ, patch (q : ℝ) 0 ω = P.phase (q : ℝ) 0 ω :=
    ae_all_iff.mpr fun q => (hEq (q : ℝ)).mono fun _ h => h 0
  exact hRat.mono fun ω h => Prod.ext (funext h) rfl

end SineBetaMom

end
