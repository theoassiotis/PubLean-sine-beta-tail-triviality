module

public import SineBetaMom.PhaseFactorialKernel
public import SineBetaMom.CouplingTransfer
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Tactic.Linarith

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped CompactlySupported ENNReal MeasureTheory NNReal Topology

namespace SineBetaMom

/-- The countable family of real open intervals with rational endpoints
determines a locally finite point set. -/
noncomputable def phaseRationalIntervalCounts (S : PhaseModel) (ω : S.Sample)
    (ab : ℚ × ℚ) : ℝ≥0∞ :=
  pointCount S (Ioo (ab.1 : ℝ) (ab.2 : ℝ)) ω

theorem measurable_phaseRationalIntervalCounts {β δ : ℝ} {S : PhaseModel}
    (hS : IsPhaseModel S β δ) : Measurable (phaseRationalIntervalCounts S) := by
  obtain ⟨_, _, _, _, _, _, hCount, _⟩ := hS
  exact Measurable.of_eval fun _ => hCount _ measurableSet_Ioo

theorem exists_rationalInterval_avoiding {B : Set ℝ}
    (hB : ∀ R : ℝ, (B ∩ Icc (-R) R).Finite) {x : ℝ} (hx : x ∉ B) :
    ∃ a b : ℚ, x ∈ Ioo (a : ℝ) (b : ℝ) ∧ Disjoint B (Ioo (a : ℝ) (b : ℝ)) := by
  let R := |x| + 1
  let U := Ioo (-R) R ∩ (B ∩ Icc (-R) R)ᶜ
  have hU : IsOpen U := isOpen_Ioo.inter (hB R).isClosed.isOpen_compl
  have hxU : x ∈ U := ⟨abs_lt.mp (lt_add_one _), fun h => hx h.1⟩
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hxU)
  obtain ⟨a, ha₁, ha₂⟩ := exists_rat_btwn (show x - ε < x by linarith)
  obtain ⟨b, hb₁, hb₂⟩ := exists_rat_btwn (show x < x + ε by linarith)
  refine ⟨a, b, ⟨ha₂, hb₁⟩, Set.disjoint_left.mpr ?_⟩
  intro y hyB hyAB
  have hyBall : y ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, Real.dist_eq]
    apply abs_lt.mpr
    exact ⟨by linarith [ha₁, hyAB.1], by linarith [hb₂, hyAB.2]⟩
  have hyU : y ∈ U := hεU hyBall
  exact hyU.2 ⟨hyB, hyU.1.1.le, hyU.1.2.le⟩

private theorem locallyFiniteSet_subset_of_rationalCounts {A B : Set ℝ}
    (hB : ∀ R : ℝ, (B ∩ Icc (-R) R).Finite)
    (hCounts : ∀ a b : ℚ, (A ∩ Ioo (a : ℝ) (b : ℝ)).encard.toENNReal =
      (B ∩ Ioo (a : ℝ) (b : ℝ)).encard.toENNReal) : A ⊆ B := by
  intro x hx
  by_contra hNot
  obtain ⟨a, b, hab, hDisj⟩ := exists_rationalInterval_avoiding hB hNot
  have hNonzero : (Measure.count : Measure ℝ) (A ∩ Ioo (a : ℝ) (b : ℝ)) ≠ 0 :=
    Measure.count_ne_zero_iff.mpr ⟨x, hx, hab⟩
  apply hNonzero
  rw [measure_count_eq_encard, hCounts a b, Set.disjoint_iff_inter_eq_empty.mp hDisj]
  simp

theorem locallyFiniteSets_eq_of_rationalIntervalCounts {A B : Set ℝ}
    (hA : ∀ R : ℝ, (A ∩ Icc (-R) R).Finite)
    (hB : ∀ R : ℝ, (B ∩ Icc (-R) R).Finite)
    (hCounts : ∀ a b : ℚ, (A ∩ Ioo (a : ℝ) (b : ℝ)).encard.toENNReal =
      (B ∩ Ioo (a : ℝ) (b : ℝ)).encard.toENNReal) : A = B :=
  Set.Subset.antisymm
    (locallyFiniteSet_subset_of_rationalCounts hB hCounts)
    (locallyFiniteSet_subset_of_rationalCounts hA fun a b => (hCounts a b).symm)

/-- Equal rational interval counts identify locally finite phase point sets. -/
theorem phasePoints_eq_of_rationalIntervalCounts_eq {P S : PhaseModel}
    {ω : P.Sample} {η : S.Sample}
    (hP : ∀ R : ℝ, (phasePoints P ω ∩ Icc (-R) R).Finite)
    (hS : ∀ R : ℝ, (phasePoints S η ∩ Icc (-R) R).Finite)
    (h : phaseRationalIntervalCounts P ω = phaseRationalIntervalCounts S η) :
    phasePoints P ω = phasePoints S η := by
  exact locallyFiniteSets_eq_of_rationalIntervalCounts hP hS fun a b => congrFun h (a,b)

/-- Couple a phase realization to a reference spectrum specified only in law.
The full reference space can carry other quantities, such as the finite angles. -/
theorem exists_phasePointCoupling_of_rationalCountLaw {β δ : ℝ} {P : PhaseModel}
    (hP : IsPhaseModel P β δ) {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (points : Ω → Set ℝ)
    (hLocal : ∀ᵐ ω ∂ν, ∀ R : ℝ, (points ω ∩ Icc (-R) R).Finite)
    (hMeas : Measurable (fun ω (ab : ℚ × ℚ) =>
      (points ω ∩ Ioo (ab.1 : ℝ) (ab.2 : ℝ)).encard.toENNReal))
    (hLaw : P.law.map (phaseRationalIntervalCounts P) = ν.map (fun ω (ab : ℚ × ℚ) =>
      (points ω ∩ Ioo (ab.1 : ℝ) (ab.2 : ℝ)).encard.toENNReal)) :
    ∃ ρ : Measure (P.Sample × Ω), MeasurePreserving Prod.fst ρ P.law ∧
      MeasurePreserving Prod.snd ρ ν ∧ ∀ᵐ p ∂ρ, phasePoints P p.1 = points p.2 := by
  have := hP.1
  have hNonempty : Nonempty Ω := by
    obtain ⟨ω, _⟩ := nonempty_of_measure_ne_zero (μ := ν) (s := univ) (by simp)
    exact ⟨ω⟩
  obtain ⟨ρ,hFst,hSnd,hObs⟩ := exists_observationCoupling P.law ν
    (measurable_phaseRationalIntervalCounts hP) hMeas hLaw
  refine ⟨ρ,hFst,hSnd,?_⟩
  have hPLocal := hP.2.2.2.2.2.2.2
  filter_upwards [hObs, hFst.quasiMeasurePreserving.ae hPLocal,
    hSnd.quasiMeasurePreserving.ae hLocal] with p hp hP' hR
  exact locallyFiniteSets_eq_of_rationalIntervalCounts hP'.2 hR fun a b => congrFun hp (a,b)

/-- Finite joint count uniqueness gives the law of every measurable array
of count observations, by equality on finite-coordinate cylinders. -/
theorem phaseCountArrayLaw_eq_of_unique (hUnique : phaseCountLawUnique)
    {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ) {P S : PhaseModel}
    (hP : IsPhaseModel P β δ) (hS : IsPhaseModel S β δ)
    {ι : Type*} (A : ι → Set ℝ) (hA : ∀ i, MeasurableSet (A i)) :
    P.law.map (fun ω i => pointCount P (A i) ω) =
      S.law.map (fun η i => pointCount S (A i) η) := by
  have hModelP := hP
  have hModelS := hS
  obtain ⟨hProbP, _, _, _, _, _, hCountsP, _⟩ := hModelP
  obtain ⟨hProbS, _, _, _, _, _, hCountsS, _⟩ := hModelS
  let X (ω : P.Sample) (i : ι) := pointCount P (A i) ω
  let Y (η : S.Sample) (i : ι) := pointCount S (A i) η
  have hX : Measurable X := Measurable.of_eval fun i => hCountsP (A i) (hA i)
  have hY : Measurable Y := Measurable.of_eval fun i => hCountsS (A i) (hA i)
  have hP' : IsProbabilityMeasure (P.law.map X) := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 hProbP
  have hS' : IsProbabilityMeasure (S.law.map Y) := (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 hProbS
  change P.law.map X = S.law.map Y
  refine ext_of_generate_finite (measurableCylinders (fun _ : ι => ℝ≥0∞))
    (generateFrom_measurableCylinders.symm) isPiSystem_measurableCylinders ?_ ?_
  · intro B hB
    obtain ⟨s, T, hT, rfl⟩ := (mem_measurableCylinders B).mp hB
    have hProj : Measurable (fun u : ι → ℝ≥0∞ => fun i : s => u i.val) :=
      Measurable.of_eval fun i => measurable_pi_apply i.val
    have hCyl : MeasurableSet (cylinder s T) := hProj hT
    let e := s.equivFin.symm
    let g (v : Fin s.card → ℝ≥0∞) (i : s) := v (s.equivFin i)
    have hg : Measurable g := Measurable.of_eval fun i => measurable_pi_apply _
    let U (ω : P.Sample) (j : Fin s.card) := pointCount P (A (e j)) ω
    let V (η : S.Sample) (j : Fin s.card) := pointCount S (A (e j)) η
    have hU : Measurable U := Measurable.of_eval fun j => hCountsP _ (hA (e j))
    have hV : Measurable V := Measurable.of_eval fun j => hCountsS _ (hA (e j))
    have hUV : P.law.map U = S.law.map V :=
      hUnique β δ hβ hδ P S hP hS s.card (fun j => A (e j)) (fun j => hA (e j))
    have hPush := congrArg (Measure.map g) hUV
    rw [Measure.map_map hg hU, Measure.map_map hg hV] at hPush
    have hR₁ : g ∘ U = fun (ω : P.Sample) (i : s) => X ω i := by
      funext ω i
      simp [g, U, e, X]
    have hR₂ : g ∘ V = fun (η : S.Sample) (i : s) => Y η i := by
      funext η i
      simp [g, V, e, Y]
    rw [hR₁, hR₂] at hPush
    have hMX : Measurable (fun ω (i : s) => X ω i) := Measurable.of_eval fun i =>
      (measurable_pi_apply i.val).comp hX
    have hMY : Measurable (fun η (i : s) => Y η i) := Measurable.of_eval fun i =>
      (measurable_pi_apply i.val).comp hY
    have hSame := congrArg (fun μ : Measure (s → ℝ≥0∞) => μ T) hPush
    rw [Measure.map_apply hMX hT, Measure.map_apply hMY hT] at hSame
    rw [Measure.map_apply hX hCyl, Measure.map_apply hY hCyl]
    exact hSame
  · rw [measure_univ, measure_univ]

/-- In particular, the complete rational-interval count observations have
the same law under the phase count-law uniqueness input. -/
theorem phaseRationalIntervalCounts_law_eq_of_unique (hUnique : phaseCountLawUnique)
    {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ) {P S : PhaseModel}
    (hP : IsPhaseModel P β δ) (hS : IsPhaseModel S β δ) :
    P.law.map (phaseRationalIntervalCounts P) = S.law.map (phaseRationalIntervalCounts S) :=
  phaseCountArrayLaw_eq_of_unique hUnique hβ hδ hP hS
    (fun ab : ℚ × ℚ => Ioo (ab.1 : ℝ) (ab.2 : ℝ)) (fun _ => measurableSet_Ioo)

/-- Transport a Standard-Borel reference spectral coupling to an arbitrary
target phase realization having the same rational-interval count law. -/
theorem sineSpectralCoupling_of_rationalIntervalCounts_law {β : ℝ} {P S : PhaseModel}
    (C : SineSpectralCoupling β P) [StandardBorelSpace C.Sample]
    (hP : IsPhaseModel P β 0) (hS : IsPhaseModel S β 0)
    (hLaw : S.law.map (phaseRationalIntervalCounts S) = P.law.map (phaseRationalIntervalCounts P)) :
    Nonempty (SineSpectralCoupling β S) := by
  have := hP.1
  have : IsProbabilityMeasure C.law :=
    (Measure.isProbabilityMeasure_map_iff C.phaseLaw.measurable.aemeasurable).mp
      (C.phaseLaw.map_eq.symm ▸ hP.1)
  have hXP := measurable_phaseRationalIntervalCounts hP
  have hLocalP := hP.2.2.2.2.2.2.2
  have hLaw' : S.law.map (phaseRationalIntervalCounts S) =
      C.law.map (phaseRationalIntervalCounts P ∘ C.phaseSample) := by
    rw [← Measure.map_map hXP C.phaseLaw.measurable, C.phaseLaw.map_eq]
    exact hLaw
  obtain ⟨ν, hTarget, hRef, hSet⟩ := exists_phasePointCoupling_of_rationalCountLaw
    hS C.law (fun a => phasePoints P (C.phaseSample a))
    (C.phaseLaw.quasiMeasurePreserving.ae (hLocalP.mono fun _ h => h.2))
    (hXP.comp C.phaseLaw.measurable) hLaw'
  refine ⟨{
    Sample := S.Sample × C.Sample
    space := inferInstance
    law := ν
    phaseSample := Prod.fst
    phaseLaw := hTarget
    angles := fun N p => C.angles N p.2
    finiteLaw := fun N hN => (C.finiteLaw N hN).comp hRef
    localMatch := ?_ }⟩
  intro R hR
  filter_upwards [hSet, hRef.quasiMeasurePreserving.ae (C.localMatch R hR)] with p hp hC
  simpa only [hp] using hC

/-- The complete real point-counting measure has the same law under the
finite joint count-law uniqueness input. No sample-space hypothesis is needed. -/
theorem phasePointObservation_law_eq_of_unique (hUnique : phaseCountLawUnique)
    {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ) {P S : PhaseModel}
    (hP : IsPhaseModel P β δ) (hS : IsPhaseModel S β δ) :
    P.law.map (phasePointObservation P) = S.law.map (phasePointObservation S) := by
  let I := {A : Set ℝ // MeasurableSet A}
  let E (μ : Measure ℝ) (A : I) := μ (A : Set ℝ)
  have hE : Measurable E := Measurable.of_eval fun A => Measure.measurable_coe A.property
  have hComap : (inferInstance : MeasurableSpace (Measure ℝ)) ≤ MeasurableSpace.comap E inferInstance := by
    let mE : MeasurableSpace (Measure ℝ) := MeasurableSpace.comap E inferInstance
    have hE' : @Measurable (Measure ℝ) (I → ℝ≥0∞) mE inferInstance E := comap_measurable E
    have hId : @Measurable (Measure ℝ) (Measure ℝ) mE Measure.instMeasurableSpace id := by
      refine @Measure.measurable_of_measurable_coe ℝ (Measure ℝ) inferInstance mE id ?_
      intro A hA
      exact (measurable_pi_apply (⟨A, hA⟩ : I)).comp hE'
    simpa only [MeasurableSpace.comap_id] using hId.comap_le
  have hMapped : (P.law.map (phasePointObservation P)).map E =
      (S.law.map (phasePointObservation S)).map E := by
    rw [Measure.map_map hE (measurable_phasePointObservation hP),
      Measure.map_map hE (measurable_phasePointObservation hS)]
    have hP' : E ∘ phasePointObservation P = fun ω (A : I) => pointCount P (A : Set ℝ) ω := by
      funext ω A
      exact phasePointObservation_apply P ω A.property
    have hS' : E ∘ phasePointObservation S = fun ω (A : I) => pointCount S (A : Set ℝ) ω := by
      funext ω A
      exact phasePointObservation_apply S ω A.property
    rw [hP', hS']
    exact phaseCountArrayLaw_eq_of_unique hUnique hβ hδ hP hS (fun A : I => (A : Set ℝ)) (fun A => A.property)
  apply Measure.ext
  intro B hB
  obtain ⟨T, hT, rfl⟩ := MeasurableSpace.measurableSet_comap.mp (hComap B hB)
  rw [← Measure.map_apply hE hT, ← Measure.map_apply hE hT, hMapped]

/-- Factorial local-limit test laws can be transported from arbitrary reference
samples by the raw point-measure observation. -/
theorem sineBetaFactorialLocalLimit_of_pointObservation_law {β : ℝ} {m : ℕ}
    {P S : PhaseModel} (L : SineBetaFactorialLocalLimit β m P)
    (hP : IsPhaseModel P β 0) (hS : IsPhaseModel S β 0)
    (hLaw : S.law.map (phasePointObservation S) = P.law.map (phasePointObservation P)) :
    Nonempty (SineBetaFactorialLocalLimit β m S) := by
  let κ := (observationFactorialKernel m).comap (phasePointObservation S) (measurable_phasePointObservation hS)
  have hR : ∀ᵐ ω ∂S.law, κ ω =
      (Measure.count : Measure (Angles m)).restrict (phaseOrderedDistinctTuples S ω) := by
    filter_upwards [hS.2.2.2.2.2.2.2] with ω hω
    exact observationFactorialKernel_apply_of_phaseLocalFinite S ω hω.2 m
  refine ⟨⟨κ, hR, ?_⟩⟩
  intro f g
  let U (μ : Measure ℝ) : ℝ := (∫⁻ x, (f x : ℝ≥0∞) ∂observationFactorialKernel m μ).toReal
  have hU : Measurable U :=
    (ENNReal.continuous_coe.measurable.comp f.continuous.measurable).lintegral_kernel.ennreal_toReal
  have hSReal : (∫ ω, g (phaseFactorialTest κ f ω) ∂S.law) =
      ∫ ω, g (U (phasePointObservation S ω)) ∂S.law := by
    apply integral_congr_ae
    filter_upwards with ω
    simp only [κ, phaseFactorialTest, Kernel.comap_apply, U]
  have hPReal : (∫ ω, g (phaseFactorialTest L.kernel f ω) ∂P.law) =
      ∫ ω, g (U (phasePointObservation P ω)) ∂P.law := by
    apply integral_congr_ae
    filter_upwards [L.realizes, hP.2.2.2.2.2.2.2] with ω hω hc
    simp only [phaseFactorialTest, U, hω, observationFactorialKernel_apply_of_phaseLocalFinite P ω hc.2 m]
  have hBoth : (∫ ω, g (U (phasePointObservation S ω)) ∂S.law) =
      ∫ ω, g (U (phasePointObservation P ω)) ∂P.law := by
    have hComp : Measurable (fun μ => g (U μ)) := g.continuous.measurable.comp hU
    calc
      _ = ∫ μ, g (U μ) ∂(S.law.map (phasePointObservation S)) :=
        (integral_map (measurable_phasePointObservation hS).aemeasurable hComp.aestronglyMeasurable).symm
      _ = ∫ μ, g (U μ) ∂(P.law.map (phasePointObservation P)) := by rw [hLaw]
      _ = _ := integral_map (measurable_phasePointObservation hP).aemeasurable hComp.aestronglyMeasurable
  rw [hSReal, hBoth, ← hPReal]
  exact L.testConvergence f g

/-- The local limit therefore transfers under joint count-law uniqueness,
without a Standard Borel assumption on the reference phase sample. -/
theorem sineBetaFactorialLocalLimit_of_phaseCountLawUnique (hUnique : phaseCountLawUnique)
    {β : ℝ} (hβ : 0 < β) {m : ℕ} {P S : PhaseModel} (L : SineBetaFactorialLocalLimit β m P)
    (hP : IsPhaseModel P β 0) (hS : IsPhaseModel S β 0) :
    Nonempty (SineBetaFactorialLocalLimit β m S) :=
  sineBetaFactorialLocalLimit_of_pointObservation_law L hP hS
    (phasePointObservation_law_eq_of_unique hUnique hβ le_rfl hS hP)

/-- A reference spectral coupling suffices for the factorial local limit of
any phase model governed by the same count-law uniqueness statement. -/
theorem sineBetaFactorialLocalLimit_of_referenceSpectralCoupling
    (hUnique : phaseCountLawUnique) {β : ℝ} (hβ : 0 < β) {P S : PhaseModel}
    (C : SineSpectralCoupling β P) (hP : IsPhaseModel P β 0)
    (hS : IsPhaseModel S β 0) (m : ℕ) : Nonempty (SineBetaFactorialLocalLimit β m S) := by
  obtain ⟨L⟩ := sineBetaFactorialLocalLimit_of_phaseModel_spectralCoupling C hP m
  exact sineBetaFactorialLocalLimit_of_phaseCountLawUnique hUnique hβ L hP hS

end SineBetaMom

end
