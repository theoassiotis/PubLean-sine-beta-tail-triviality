module

public import SineBetaMom.MainResults
public import SineBetaMom.GammaShiftAsymptotic
public import SineBetaMom.MorrisFromSzego
public import SineBetaMom.SecularGenusOne
public import SineBetaMom.SinePhaseTransport
public import SineBetaMom.VerblunskyMixedExact
public import SineBetaMom.KillipNenciuFiniteLaw
public import SineBetaMom.TerminalPhaseCounts
public import SineBetaMom.PhaseReferenceVersion
public import SineBetaMom.JacobiOperatorTransport
public import SineBetaMom.SineOperatorTransport
public import SineBetaMom.PhaseEntranceUniqueness
public import SineBetaMom.PhasePathObservationUniqueness

@[expose] public section

open MeasureTheory

namespace SineBetaMom

/-- The spectral coupling of Valkó–Virág at zero tilt, on a reference
realization of the phase process. -/
def ValkoViragSpectralReference : Prop :=
  ∀ β : ℝ, 0 < β → ∃ S : PhaseModel, IsPhaseModel S β 0 ∧ Nonempty (SineSpectralCoupling β S)

theorem sineBetaFactorialLocalLimitExistence_of_reference (hSine : ValkoViragSpectralReference)
    (hUnique : phaseCountLawUnique) : sineBetaFactorialLocalLimitExistence := by
  intro β m hβ _ S hS
  obtain ⟨Q, hQ, ⟨C⟩⟩ := hSine β hβ
  exact sineBetaFactorialLocalLimit_of_referenceSpectralCoupling hUnique hβ C hQ hS m

theorem phaseExistence_of_references (hJacobi : LiValkoSecularReference)
    (hSine : ValkoViragSpectralReference) : phaseExistence := by
  intro β δ hβ hδ
  rcases hδ.eq_or_lt with h | h
  · rw [← h]
    obtain ⟨S, hS, _⟩ := hSine β hβ
    exact ⟨S, hS⟩
  · obtain ⟨P, _, hP, _⟩ := hJacobi β δ hβ h
    exact ⟨P, hP⟩

theorem lemma2_6_of_killipNenciu_mixedTransform (hKN : KillipNenciuFiniteEvaluations)
    (hTransform : VerblunskyMixedTransform) : lemma2_6 :=
  lemma2_6_of_morris_and_gammaShiftAsymptotic
    (circularMorrisIntegral_of_killipNenciu_mixedTransform hKN hTransform) gammaShiftProductAsymptotic

theorem theorem2_11_of_killipNenciu_mixedTransform (hKN : KillipNenciuFiniteEvaluations)
    (hTransform : VerblunskyMixedTransform) : theorem2_11 :=
  theorem2_11_of_section3_inputs hKN (verblunskyImaginaryMGF_of_mixedTransform hTransform)
    (verblunskyRealMoment_of_mixedTransform hTransform)
    (lemma2_6_of_killipNenciu_mixedTransform hKN hTransform)

/-- Both main theorems from the finite polynomial law, the single-coefficient
transform, the reference couplings, phase-count uniqueness and the normalized
real-zero Cartwright factorization. -/
theorem mainTheorems_of_referenceInputs (hKN : KillipNenciuFiniteEvaluations)
    (hTransform : VerblunskyMixedTransform) (hJacobi : LiValkoSecularReference)
    (hLevin : RealZeroCartwrightFactorization) (hUnique : phaseCountLawUnique)
    (hSine : ValkoViragSpectralReference) : theorem1_7_integer ∧ theorem1_7_real ∧ theorem1_8 := by
  have hOnePoint := lemma2_6_of_killipNenciu_mixedTransform hKN hTransform
  have hSharp := theorem2_11_of_killipNenciu_mixedTransform hKN hTransform
  have hJ := jacobiZetaCouplingExistence_of_liValkoSecularReference hJacobi hLevin hUnique hSharp
  have hS := sineBetaFactorialLocalLimitExistence_of_reference hSine hUnique
  exact ⟨theorem1_7_integer_of_couplingExistence hOnePoint hSharp hJ,
    theorem1_7_real_of_couplingExistence hOnePoint hSharp hJ,
    theorem1_8_of_couplingExistence hOnePoint hSharp hJ hS⟩

/-- Theorem 2.11 through the paper's Section 3 proof, with the reference
finite polynomial law as its sole input. -/
theorem theorem2_11_of_killipNenciu (hKN : KillipNenciuFiniteEvaluations) : theorem2_11 :=
  theorem2_11_of_killipNenciu_mixedTransform hKN verblunskyMixedTransform

theorem lemma2_6_of_killipNenciu (hKN : KillipNenciuFiniteEvaluations) : lemma2_6 :=
  lemma2_6_of_killipNenciu_mixedTransform hKN verblunskyMixedTransform

                                                                             
                                                                            
                                                                    
theorem mainTheorems_of_operatorInputs (hKN : KillipNenciuFiniteEvaluations)
    (hJacobi : LiValkoPointwiseDeterminantReference) (hLevin : RealZeroCartwrightFactorization)
    (hUnique : phaseCountLawUnique) (hSine : ValkoViragSpectralReference) :
    theorem1_7_integer ∧ theorem1_7_real ∧ theorem1_8 :=
  mainTheorems_of_referenceInputs hKN verblunskyMixedTransform
    (liValkoSecularReference_of_pointwiseDeterminant hJacobi) hLevin hUnique hSine

theorem theorem2_11_of_killipNenciuMonic
    (hKN : KillipNenciuMonicFiniteEvaluations) : theorem2_11 :=
  theorem2_11_of_killipNenciu (killipNenciuFiniteEvaluations_of_monic hKN)

/-- The paper's sharp circular Jacobi estimate, with the finite polynomial
law supplied by the checked Killip–Nenciu change of variables. -/
theorem prove_theorem2_11 : theorem2_11 :=
  theorem2_11_of_killipNenciuMonic killipNenciuMonicFiniteEvaluations

/-- The one-point moment asymptotic with its original Barnes–Binet constant. -/
theorem prove_lemma2_6 : lemma2_6 :=
  lemma2_6_of_killipNenciu
    (killipNenciuFiniteEvaluations_of_monic killipNenciuMonicFiniteEvaluations)

/-- The uniqueness-in-law assertion needed from the phase equation at time
zero. Independence supplies the joint law with the terminal angle. -/
def TerminalPhaseArrayLawUnique : Prop :=
  ∀ (β δ : ℝ), 0 < β → 0 ≤ δ → ∀ (P S : PhaseModel),
    IsPhaseModel P β δ → IsPhaseModel S β δ →
    P.law.map (fun ω (q : ℚ) => P.phase (q : ℝ) 0 ω) =
      S.law.map (fun ω (q : ℚ) => S.phase (q : ℝ) 0 ω)

/-- The raw left-sum equation has at most one terminal phase for each fixed
spectral value when the two solutions share a Brownian driver. -/
theorem sameDriverTerminalPhaseUnique : SameDriverTerminalPhaseUnique := by
  intro β δ _ hδ P hProb hNoise hP φ hQ spectral
  let := hProb
  exact (ae_phase_eq_of_same_noise_entrance hNoise hδ hP hQ spectral).mono (fun _ h => h 0)

/-- The entrance condition and the Brownian driver law fix all rational
terminal phase observations jointly. -/
theorem terminalPhaseArrayLawUnique : TerminalPhaseArrayLawUnique := by
  intro β δ hβ hδ P S hP hS
  exact terminalPhaseArrayLaw_eq_of_sameDriverTerminalPhaseUnique sameDriverTerminalPhaseUnique hβ hδ hP hS

theorem prove_phaseCountLawUnique : phaseCountLawUnique :=
  phaseCountLawUnique_of_terminalPhaseArrayLawUnique terminalPhaseArrayLawUnique

/-- The main conclusions using the original monic coefficient law and only
terminal phase uniqueness for transporting the reference realizations. -/
theorem mainTheorems_of_sourceInputs (hKN : KillipNenciuMonicFiniteEvaluations)
    (hJacobi : LiValkoPointwiseDeterminantReference) (hLevin : RealZeroCartwrightFactorization)
    (hUnique : TerminalPhaseArrayLawUnique) (hSine : ValkoViragSpectralReference) :
    theorem1_7_integer ∧ theorem1_7_real ∧ theorem1_8 :=
  mainTheorems_of_operatorInputs (killipNenciuFiniteEvaluations_of_monic hKN) hJacobi hLevin
    (phaseCountLawUnique_of_terminalPhaseArrayLawUnique hUnique) hSine

/-- The operator couplings may be realized separately from the phase models.
Their agreement in law of rational interval counts suffices. -/
theorem mainTheorems_of_separateReferences (hKN : KillipNenciuMonicFiniteEvaluations)
    (hJacobi : LiValkoOperatorAndPhaseReference) (hLevin : RealZeroCartwrightFactorization)
    (hUnique : TerminalPhaseArrayLawUnique) (hSine : ValkoViragOperatorAndPhaseReference) :
    theorem1_7_integer ∧ theorem1_7_real ∧ theorem1_8 := by
  have hSine' : ValkoViragSpectralReference := by
    intro β hβ
    obtain ⟨S, R, hS, hLaw⟩ := hSine β hβ
    exact ⟨S, hS, sineSpectralCoupling_of_operator hβ.le hS R hLaw⟩
  exact mainTheorems_of_sourceInputs hKN (liValkoPointwiseDeterminantReference_of_sharp
    (liValkoPointwiseSecularReference_of_operatorAndPhase hJacobi)
    (theorem2_11_of_killipNenciuMonic hKN)) hLevin hUnique hSine'

/-- Theorem 1.7 needs only the positive-tilt references and shared phase and
Cartwright results. -/
theorem momentTheorems_of_positiveTiltReference
    (hJacobi : LiValkoOperatorAndPhaseReference) (hLevin : RealZeroCartwrightFactorization)
    (hUnique : TerminalPhaseArrayLawUnique) : theorem1_7_integer ∧ theorem1_7_real := by
  have hRef := liValkoSecularReference_of_pointwiseDeterminant
    (liValkoPointwiseDeterminantReference_of_sharp
      (liValkoPointwiseSecularReference_of_operatorAndPhase hJacobi) prove_theorem2_11)
  have hCoupling := jacobiZetaCouplingExistence_of_liValkoSecularReference hRef hLevin
    (phaseCountLawUnique_of_terminalPhaseArrayLawUnique hUnique) prove_theorem2_11
  exact ⟨theorem1_7_integer_of_couplingExistence prove_lemma2_6 prove_theorem2_11 hCoupling,
    theorem1_7_real_of_couplingExistence prove_lemma2_6 prove_theorem2_11 hCoupling⟩

/-- The main conclusions after discharging the finite Killip–Nenciu law. -/
theorem mainTheorems_of_spectralReferences
    (hJacobi : LiValkoOperatorAndPhaseReference) (hLevin : RealZeroCartwrightFactorization)
    (hUnique : TerminalPhaseArrayLawUnique) (hSine : ValkoViragOperatorAndPhaseReference) :
    theorem1_7_integer ∧ theorem1_7_real ∧ theorem1_8 :=
  mainTheorems_of_separateReferences killipNenciuMonicFiniteEvaluations
    hJacobi hLevin hUnique hSine

/-- Both moment limits after discharging the finite law and phase uniqueness. -/
theorem momentTheorems_of_JacobiReference
    (hJacobi : LiValkoOperatorAndPhaseReference) (hLevin : RealZeroCartwrightFactorization) :
    theorem1_7_integer ∧ theorem1_7_real :=
  momentTheorems_of_positiveTiltReference hJacobi hLevin terminalPhaseArrayLawUnique

/-- The main conclusions from the two operator and phase references and the
deterministic factorization. The finite law and uniqueness are checked. -/
theorem mainTheorems_of_operatorReferences
    (hJacobi : LiValkoOperatorAndPhaseReference) (hLevin : RealZeroCartwrightFactorization)
    (hSine : ValkoViragOperatorAndPhaseReference) :
    theorem1_7_integer ∧ theorem1_7_real ∧ theorem1_8 :=
  mainTheorems_of_spectralReferences hJacobi hLevin terminalPhaseArrayLawUnique hSine

end SineBetaMom

end
