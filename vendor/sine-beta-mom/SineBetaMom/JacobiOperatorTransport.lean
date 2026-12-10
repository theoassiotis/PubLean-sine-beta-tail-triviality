module

public import SineBetaMom.PhasePullback
public import SineBetaMom.SecularZeroCount
public import SineBetaMom.SinePhaseTransport
public import SineBetaMom.ReferenceAngleChart
public import SineBetaMom.SecularVersion
public import SineBetaMom.IndexedSpectrumCounts

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

/-- The Jacobi secular convergence on the reference operator space, before
placing the phase equation on that space. The spectral points are real and
locally finite. Equation (15) uses the same reciprocal normalization. -/
structure JacobiOperatorReference (β δ : ℝ) where
  Sample : Type
  space : MeasurableSpace Sample
  standardBorel : @StandardBorelSpace Sample space
  law : @Measure Sample space
  probability : IsProbabilityMeasure law
  angles : (N : ℕ) → Sample → Angles N
  finiteLaw : ∀ N, 0 < N → @MeasurePreserving Sample (Angles N) space inferInstance
    (angles N) law (jacobiLaw β δ N)
  points : Sample → Set ℝ
  rationalCountsMeasurable : ∀ a b : ℚ,
    @Measurable Sample ℝ≥0∞ space inferInstance
      (fun ω => (points ω ∩ Ioo (a : ℝ) (b : ℝ)).encard.toENNReal)
  locallyFinite : ∀ᵐ ω ∂law, ∀ R : ℝ, (points ω ∩ Icc (-R) R).Finite
  secular : Sample → ℂ → ℂ
  jointlyMeasurable : @Measurable (Sample × ℂ) ℂ
    (space.prod inferInstance) inferInstance (Function.uncurry secular)
  entire : ∀ᵐ ω ∂law, Differentiable ℂ (secular ω)
  locallyUniform : ∀ᵐ ω ∂law, TendstoLocallyUniformly
    (fun N : ℕ => centredQ (angles N ω)) (secular ω) atTop
  zeros : ∀ᵐ ω ∂law, secular ω ⁻¹' {0} = Complex.ofReal '' points ω
  determinant : ∀ᵐ ω ∂law, ∃ γ : ℝ, ∀ z, secular ω z =
      Complex.exp (-(γ : ℂ)*z) * ∏' x : points ω, genusOneFactor (x : ℝ) z

attribute [instance] JacobiOperatorReference.space JacobiOperatorReference.standardBorel

noncomputable def JacobiOperatorReference.rationalCounts {β δ : ℝ}
    (R : JacobiOperatorReference β δ) (ω : R.Sample) (ab : ℚ × ℚ) : ℝ≥0∞ :=
  (R.points ω ∩ Ioo (ab.1 : ℝ) (ab.2 : ℝ)).encard.toENNReal

/-- From unlabelled reference angles and the raw locally uniform limit,
restore the labelled Jacobi marginals and choose a measurable entire version.
The resulting space has precisely the original count-observation law. -/
theorem exists_jacobiOperatorReference_of_unlabelledAngles {β δ : ℝ}
    (hβ : 0 ≤ β) (hδ : 0 ≤ δ) {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (θ : (N : ℕ) → Ω → Angles N)
    (hCountLaw : ∀ N, 0 < N → MeasurePreserving (fun ω => angleCountingMeasure (θ N ω)) ν
      (((referenceAnglesVolume N).withDensity (fun η => ENNReal.ofReal (jacobiWeight β δ η /
        ∫ u, jacobiWeight β δ u ∂referenceAnglesVolume N))).map angleCountingMeasure))
    (points : Ω → Set ℝ)
    (hCounts : ∀ a b : ℚ, Measurable
      (fun ω => (points ω ∩ Ioo (a : ℝ) (b : ℝ)).encard.toENNReal))
    (hLocal : ∀ᵐ ω ∂ν, ∀ R : ℝ, (points ω ∩ Icc (-R) R).Finite)
    (ξ : Ω → ℂ → ℂ)
    (hLim : ∀ᵐ ω ∂ν, TendstoLocallyUniformly (fun N : ℕ => centredQ (θ N ω)) (ξ ω) atTop)
    (hZeros : ∀ᵐ ω ∂ν, ξ ω ⁻¹' {0} = Complex.ofReal '' points ω)
    (hDet : ∀ᵐ ω ∂ν, ∃ γ : ℝ, ∀ z, ξ ω z =
      Complex.exp (-(γ : ℂ)*z) * ∏' x : points ω, genusOneFactor (x : ℝ) z) :
    ∃ R : JacobiOperatorReference β δ, R.law.map R.rationalCounts =
      ν.map (fun ω (ab : ℚ × ℚ) =>
        (points ω ∩ Ioo (ab.1 : ℝ) (ab.2 : ℝ)).encard.toENNReal) := by
  let U := (N : ℕ) → AngleLabelChoice N
  let law := ν.prod angleLabelSequenceLaw
  have hRef : MeasurePreserving Prod.fst law ν := measurePreserving_fst
  let principal (N : ℕ) (ω : Ω) : Angles N := fun i => principalAngle (θ N ω i)
  let sorted (N : ℕ) (ω : Ω) := sortAngles (principal N ω)
  have hMap (N : ℕ) (ω : Ω) :
      (angleCountingMeasure (θ N ω)).map principalAngle = angleCountingMeasure (principal N ω) := by
    ext A hA
    rw [Measure.map_apply measurable_principalAngle hA,
      angleCountingMeasure_apply _ (measurable_principalAngle hA), angleCountingMeasure_apply _ hA]
    rfl
  have hSorted (N : ℕ) (hN : 0 < N) :
      MeasurePreserving (sorted N) ν ((jacobiLaw β δ N).map sortAngles) := by
    have hLaw := measurePreserving_principalSorted_of_countingLaw
      (hCountLaw N hN) (measurePreserving_principalJacobiLaw hβ hδ N)
    convert hLaw using 1
    funext ω
    rw [hMap, anglesFromCountingMeasure_angles]
  let angles (N : ℕ) (p : Ω × U) := restoreAngleLabels N (sorted N p.1, p.2 N)
  have hLabels (N : ℕ) (hN : 0 < N) :
      MeasurePreserving (angles N) law (jacobiLaw β δ N) := by
    have := jacobiLaw_isProbabilityMeasure hβ hδ N
    exact measurePreserving_relabelAtRank_of_sortedLaw
      (hSorted N hN) (measurePreserving_permuteJacobiLaw hβ hδ)
  have hAngles (N : ℕ) : Measurable (angles N) := by
    cases N with
    | zero => exact measurable_of_subsingleton_codomain _
    | succ N => exact (hLabels (N+1) (Nat.succ_pos _)).measurable
  have hPoly (N : ℕ) (p : Ω × U) : centredQ (angles N p) = centredQ (θ N p.1) := by
    obtain ⟨σ,hσ⟩ := exists_sortAngles_comp_perm (principal N p.1)
    simp only [angles, centredQ_restoreAngleLabels, sorted, hσ, centredQ_comp_perm]
    funext z
    simp only [principal, centredQ, scaledQ, q, unitPoint_principalAngle]
  have hLim' : ∀ᵐ p ∂law, TendstoLocallyUniformly
      (fun N : ℕ => centredQ (angles N p)) (ξ p.1) atTop := by
    filter_upwards [hRef.quasiMeasurePreserving.ae hLim] with p hp
    change TendstoLocallyUniformly (fun N : ℕ => centredQ (θ N p.1)) (ξ p.1) atTop at hp
    simpa only [hPoly] using hp
  obtain ⟨η, hMeas, hEntire, he, hLimη⟩ :=
    exists_measurable_entire_centredQLimit_version angles hAngles hLim'
  let R : JacobiOperatorReference β δ := {
    Sample := Ω × U
    space := inferInstance
    standardBorel := inferInstance
    law := law
    probability := inferInstance
    angles := angles
    finiteLaw := hLabels
    points := points ∘ Prod.fst
    rationalCountsMeasurable := fun a b => (hCounts a b).comp measurable_fst
    locallyFinite := hRef.quasiMeasurePreserving.ae hLocal
    secular := η
    jointlyMeasurable := hMeas
    entire := hEntire
    locallyUniform := hLimη
    zeros := by
      filter_upwards [he, hRef.quasiMeasurePreserving.ae hZeros] with p hp hz
      change ξ p.1 ⁻¹' {0} = Complex.ofReal '' points p.1 at hz
      rw [hp]
      exact hz
    determinant := by
      filter_upwards [he, hRef.quasiMeasurePreserving.ae hDet] with p hp hz
      change ∃ γ : ℝ, ∀ z, ξ p.1 z =
        Complex.exp (-(γ : ℂ)*z) * ∏' x : points p.1, genusOneFactor (x : ℝ) z at hz
      rw [hp]
      exact hz }
  refine ⟨R, ?_⟩
  let O (ω : Ω) (ab : ℚ × ℚ) := (points ω ∩ Ioo (ab.1 : ℝ) (ab.2 : ℝ)).encard.toENNReal
  have hO : Measurable O := Measurable.of_eval fun ab => hCounts ab.1 ab.2
  change law.map (O ∘ Prod.fst) = ν.map O
  rw [← Measure.map_map hO measurable_fst, hRef.map_eq]

/-- Measurable, ordered eigenvalues give the count inputs of the unlabelled
operator adapter without an additional point-process measurability hypothesis. -/
theorem exists_jacobiOperatorReference_of_indexedSpectrum {β δ : ℝ}
    (hβ : 0 ≤ β) (hδ : 0 ≤ δ) {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (θ : (N : ℕ) → Ω → Angles N)
    (hCountLaw : ∀ N, 0 < N → MeasurePreserving (fun ω => angleCountingMeasure (θ N ω)) ν
      (((referenceAnglesVolume N).withDensity (fun η => ENNReal.ofReal (jacobiWeight β δ η /
        ∫ u, jacobiWeight β δ u ∂referenceAnglesVolume N))).map angleCountingMeasure))
    (eigenvalues : Ω → ℤ → ℝ) (hMeas : ∀ k, Measurable (fun ω => eigenvalues ω k))
    (hOrdered : ∀ᵐ ω ∂ν, StrictMono (eigenvalues ω) ∧
      (∀ x : ℝ, ∃ k : ℤ, eigenvalues ω k < x) ∧ (∀ x : ℝ, ∃ k : ℤ, x < eigenvalues ω k))
    (ξ : Ω → ℂ → ℂ)
    (hLim : ∀ᵐ ω ∂ν, TendstoLocallyUniformly (fun N : ℕ => centredQ (θ N ω)) (ξ ω) atTop)
    (hZeros : ∀ᵐ ω ∂ν, ξ ω ⁻¹' {0} = Complex.ofReal '' Set.range (eigenvalues ω))
    (hDet : ∀ᵐ ω ∂ν, ∃ γ : ℝ, ∀ z, ξ ω z =
      Complex.exp (-(γ : ℂ)*z) * ∏' x : Set.range (eigenvalues ω), genusOneFactor (x : ℝ) z) :
    ∃ R : JacobiOperatorReference β δ, R.law.map R.rationalCounts =
      ν.map (fun ω (ab : ℚ × ℚ) =>
        (Set.range (eigenvalues ω) ∩ Ioo (ab.1 : ℝ) (ab.2 : ℝ)).encard.toENNReal) :=
  exists_jacobiOperatorReference_of_unlabelledAngles hβ hδ ν θ hCountLaw
    (fun ω => Set.range (eigenvalues ω)) (fun _ _ => measurable_range_encard_inter hMeas measurableSet_Ioo)
    (hOrdered.mono fun _ h r => locallyFinite_range_of_ordered h.1 h.2.1 h.2.2 r)
    ξ hLim hZeros hDet

/-- The operator and phase realizations need only have the same spectrum law.
A disintegration over rational counts gives the common phase realization for
the secular coupling, preserving the finite Jacobi laws and equation (15). -/
theorem jacobiSecularReference_of_operator {β δ : ℝ} {P : PhaseModel}
    (hP : IsPhaseModel P β δ) (R : JacobiOperatorReference β δ)
    (hLaw : P.law.map (phaseRationalIntervalCounts P) = R.law.map R.rationalCounts) :
    ∃ (Q : PhaseModel) (ξ : Q.Sample → ℂ → ℂ),
      IsPhaseModel Q β δ ∧ Nonempty (JacobiSecularCoupling β δ Q ξ) ∧
      (∀ᵐ ω ∂Q.law, ∃ γ : ℝ, ∀ z, ξ ω z =
        Complex.exp (-(γ : ℂ)*z) * ∏' x : phasePoints Q ω, genusOneFactor (x : ℝ) z) := by
  let := R.probability
  have hMeas : Measurable R.rationalCounts :=
    Measurable.of_eval fun ab => R.rationalCountsMeasurable ab.1 ab.2
  obtain ⟨ρ, hFst, hSnd, hPoints⟩ := exists_phasePointCoupling_of_rationalCountLaw
    hP R.law R.points R.locallyFinite hMeas hLaw
  let Q := P.pullback ρ Prod.fst
  let ξ (p : Q.Sample) := R.secular p.2
  have hQ : IsPhaseModel Q β δ := isPhaseModel_pullback hFst hP
  refine ⟨Q, ξ, hQ, ⟨{
    angles := fun N p => R.angles N p.2
    finiteLaw := fun N hN => (R.finiteLaw N hN).comp hSnd
    jointlyMeasurable := R.jointlyMeasurable.comp (measurable_fst.snd.prodMk measurable_snd)
    entire := hSnd.quasiMeasurePreserving.ae R.entire
    locallyUniform := hSnd.quasiMeasurePreserving.ae R.locallyUniform
    zeros := ?_ }⟩, ?_⟩
  · filter_upwards [hPoints, hSnd.quasiMeasurePreserving.ae R.zeros] with p hp hz
    change R.secular p.2 ⁻¹' {0} = Complex.ofReal '' phasePoints P p.1
    rw [hp]
    exact hz
  · filter_upwards [hPoints, hSnd.quasiMeasurePreserving.ae R.determinant] with p hp hz
    change ∃ γ : ℝ, ∀ z, R.secular p.2 z =
      Complex.exp (-(γ : ℂ)*z) * ∏' x : phasePoints P p.1, genusOneFactor (x : ℝ) z
    rw [hp]
    exact hz

/-- Operator convergence and the phase representation can be supplied on
their own spaces. The matched observation is the count on rational intervals. -/
def LiValkoOperatorAndPhaseReference : Prop :=
  ∀ β δ : ℝ, 0 < β → 0 < δ → ∃ (P : PhaseModel) (R : JacobiOperatorReference β δ),
    IsPhaseModel P β δ ∧
    P.law.map (phaseRationalIntervalCounts P) = R.law.map R.rationalCounts

theorem liValkoPointwiseSecularReference_of_operatorAndPhase
    (hRef : LiValkoOperatorAndPhaseReference) : LiValkoPointwiseSecularReference := by
  intro β δ hβ hδ
  obtain ⟨P,R,hP,hLaw⟩ := hRef β δ hβ hδ
  exact jacobiSecularReference_of_operator hP R hLaw

end SineBetaMom

end
