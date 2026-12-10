module

public import SineBetaTailTriviality.TerminalAngleStability
public import SineBetaTailTriviality.PhaseFourier
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology BoundedContinuousFunction

namespace SineBetaTailTriviality
noncomputable section

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

abbrev PhaseEndpointVectorSpace (p : ℕ) := Fin p × Fin 2 → ℝ
abbrev PhaseEndpointWindowSpace (p q : ℕ) :=
  AddCircle (2 * Real.pi) × (PhaseEndpointVectorSpace p × PhaseEndpointVectorSpace q)

/-- Both endpoint phases are retained, without a floor or count approximation. -/
def phaseEndpointVector (P : SineBetaMom.PhaseModel) {p : ℕ}
    (a b : Fin p → ℝ) (ω : P.Sample) : PhaseEndpointVectorSpace p :=
  fun i => if i.2 = 0 then P.phase (a i.1) 0 ω else P.phase (b i.1) 0 ω

/-- The right endpoint phases relative to the distant anchor phase. -/
def relativePhaseEndpointVector (P : SineBetaMom.PhaseModel) {q : ℕ}
    (r : ℝ) (c d : Fin q → ℝ) (ω : P.Sample) : PhaseEndpointVectorSpace q :=
  fun i => (if i.2 = 0 then P.phase (r + c i.1) 0 ω else P.phase (r + d i.1) 0 ω) -
    P.phase r 0 ω

/-- The exact circle anchor and the two finite endpoint vectors. -/
def phaseEndpointWindowCoordinates (P : SineBetaMom.PhaseModel) {p q : ℕ}
    (a b : Fin p → ℝ) (c d : Fin q → ℝ) (r : ℝ) (ω : P.Sample) : PhaseEndpointWindowSpace p q :=
  ((P.phase r 0 ω : AddCircle (2 * Real.pi)), phaseEndpointVector P a b ω,
    relativePhaseEndpointVector P r c d ω)

/-- Normalized Haar measure on the terminal-angle circle. -/
def terminalCircleHaar : Measure (AddCircle (2 * Real.pi)) :=
  ENNReal.ofReal ((2 * Real.pi)⁻¹) • volume

theorem terminalCircleHaar_eq_map_uniform :
    terminalCircleHaar = (uniformTerminalAngle 0 (2 * Real.pi)).map
      (fun θ : ℝ => (θ : AddCircle (2 * Real.pi))) := by
  unfold terminalCircleHaar uniformTerminalAngle
  rw [Measure.map_smul _ AddCircle.measurable_mk'.aemeasurable]
  congr 1
  exact ((AddCircle.measurePreserving_mk (2 * Real.pi) 0).map_eq).symm

/-- The precise independent endpoint-law limit, with no terminal angle included yet. -/
def phaseEndpointWindowLimitLaw (P : SineBetaMom.PhaseModel) {p q : ℕ}
    (a b : Fin p → ℝ) (c d : Fin q → ℝ) : Measure (PhaseEndpointWindowSpace p q) :=
  terminalCircleHaar.prod ((P.law.map (phaseEndpointVector P a b)).prod
    (P.law.map (phaseEndpointVector P c d)))

/-- Exact endpoint decoupling hypothesis. Weak convergence is expressed by
all bounded continuous real tests; under `IsPhaseModel` these are probability laws. -/
def PhaseEndpointWindowDecoupling (P : SineBetaMom.PhaseModel) : Prop :=
  ∀ (p q : ℕ) (a b : Fin p → ℝ) (c d : Fin q → ℝ),
    (∀ i, a i ≤ b i) → (∀ j, c j ≤ d j) →
    ∀ F : PhaseEndpointWindowSpace p q →ᵇ ℝ,
      Tendsto (fun r : ℝ => ∫ ω, F (phaseEndpointWindowCoordinates P a b c d r ω) ∂P.law)
        atTop (𝓝 (∫ z, F z ∂phaseEndpointWindowLimitLaw P a b c d))

/-- Integer count vector recovered from exact endpoint phases and a terminal angle. -/
def endpointFloorCounts {p : ℕ} (v : PhaseEndpointVectorSpace p) (θ : ℝ) : Fin p → ℕ :=
  fun i => (terminalLatticeIndex (2 * Real.pi) (v (i, 1)) θ -
    terminalLatticeIndex (2 * Real.pi) (v (i, 0)) θ).toNat

/-- The raw count atom uses the native point-count observation on half-open intervals. -/
def rawPhaseCountAtom (P : SineBetaMom.PhaseModel) {p : ℕ}
    (a b : Fin p → ℝ) (k : Fin p → ℕ) : Set P.Sample :=
  {ω | ∀ i, SineBetaMom.pointCount P (Ioc (a i) (b i)) ω = (k i : ℝ≥0∞)}

/-- The desired raw joint count-atom limit, with the translated right window at r+c,r+d. -/
def RawJointCountAtomConvergence (P : SineBetaMom.PhaseModel) : Prop :=
  ∀ (p q : ℕ) (a b : Fin p → ℝ) (c d : Fin q → ℝ),
    (∀ i, a i ≤ b i) → (∀ j, c j ≤ d j) → ∀ (k : Fin p → ℕ) (l : Fin q → ℕ),
      Tendsto (fun r : ℝ => P.law
        (rawPhaseCountAtom P a b k ∩ rawPhaseCountAtom P (fun j => r + c j) (fun j => r + d j) l))
        atTop (𝓝 (P.law (rawPhaseCountAtom P a b k) * P.law (rawPhaseCountAtom P c d l)))

/-- Exact native count-atom realization; this bridge introduces no endpoint-null exception. -/
theorem rawPhaseCountAtom_ae_eq_floor_atom
    {P : SineBetaMom.PhaseModel} {β δ : ℝ} (hP : SineBetaMom.IsPhaseModel P β δ)
    (hβ : 0 < β) (hδ : 0 ≤ δ) {p : ℕ} (a b : Fin p → ℝ)
    (hab : ∀ i, a i ≤ b i) (k : Fin p → ℕ) :
    rawPhaseCountAtom P a b k =ᵐ[P.law]
      {ω | endpointFloorCounts (phaseEndpointVector P a b ω) (P.terminal ω) = k} := by
  filter_upwards [ae_pointCount_Ioc_vector_eq_terminalLatticeIndex hP hβ hδ a b hab] with ω hω
  apply propext
  change (∀ i, SineBetaMom.pointCount P (Ioc (a i) (b i)) ω = (k i : ℝ≥0∞)) ↔ _
  simp only [hω, Nat.cast_inj, funext_iff]
  rfl

/-- The canonical real representative of a terminal-angle circle point. -/
def terminalCircleReal (θ : AddCircle (2 * Real.pi)) : ℝ :=
  (AddCircle.equivIco (2 * Real.pi) 0 θ).val

theorem measurable_terminalCircleReal : Measurable terminalCircleReal :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco (2 * Real.pi) 0).measurable

theorem terminalCircleReal_coe (θ : ℝ) :
    terminalCircleReal (θ : AddCircle (2 * Real.pi)) = terminalAngleMod (2 * Real.pi) θ := by
  change (AddCircle.equivIco (2 * Real.pi) 0 (θ : AddCircle (2 * Real.pi))).val = _
  rw [AddCircle.coe_equivIco_mk_apply]
  exact mul_comm _ _

theorem terminalCircleHaar_map_real :
    terminalCircleHaar.map terminalCircleReal = uniformTerminalAngle 0 (2 * Real.pi) := by
  rw [terminalCircleHaar_eq_map_uniform,
    Measure.map_map measurable_terminalCircleReal AddCircle.measurable_mk']
  have he : terminalCircleReal ∘ (fun θ : ℝ => (θ : AddCircle (2 * Real.pi))) =
      fun θ => terminalAngleMod (2 * Real.pi) (θ - 0) := by
    funext θ
    simp only [Function.comp_apply, sub_zero, terminalCircleReal_coe]
  rw [he]
  exact uniformTerminalAngle_map_mod_sub 0 0 (by positivity)

/-- The finite count observation is jointly continuous in all endpoint phases and
its real terminal angle outside a uniform-angle null discontinuity set. -/
theorem ae_continuousAt_endpointFloorCounts {p : ℕ}
    (ν : Measure (PhaseEndpointVectorSpace p)) :
    ∀ᵐ z ∂ν.prod (uniformTerminalAngle 0 (2 * Real.pi)),
      ContinuousAt (fun w : PhaseEndpointVectorSpace p × ℝ => endpointFloorCounts w.1 w.2) z := by
  let : IsProbabilityMeasure (uniformTerminalAngle 0 (2 * Real.pi)) :=
    uniformTerminalAngle_probability 0 (by positivity)
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_of_continuousAt _)).mpr
  apply ae_of_all
  intro v
  have hOff : ∀ᵐ θ ∂uniformTerminalAngle 0 (2 * Real.pi),
      ∀ i : Fin p × Fin 2, ∀ j : ℤ, v i ≠ θ + (2 * Real.pi) * (j : ℝ) :=
    ae_all_iff.mpr fun i => uniformTerminalAngle_ae_off_lattice 0 _ (v i)
  filter_upwards [hOff] with θ hθ
  apply continuousAt_pi.mpr
  intro i
  have hUpper := (continuousAt_terminalLatticeIndex (by positivity) (hθ (i, 1))).comp
    (x := (v, θ)) (((continuous_apply (i, 1)).comp continuous_fst).prodMk continuous_snd).continuousAt
  have hLower := (continuousAt_terminalLatticeIndex (by positivity) (hθ (i, 0))).comp
    (x := (v, θ)) (((continuous_apply (i, 0)).comp continuous_fst).prodMk continuous_snd).continuousAt
  exact (continuous_of_discreteTopology : Continuous Int.toNat).continuousAt.comp
    (hUpper.sub hLower)

/-- The same count observation on the angle circle. -/
def circleEndpointFloorCounts {p : ℕ} (v : PhaseEndpointVectorSpace p)
    (θ : AddCircle (2 * Real.pi)) : Fin p → ℕ := endpointFloorCounts v (terminalCircleReal θ)

theorem terminalCircleHaar_eq_phaseHaar :
    terminalCircleHaar = (phaseHaarProbability (T := 2 * Real.pi) : Measure (AddCircle (2 * Real.pi))) := by
  unfold terminalCircleHaar
  rw [AddCircle.volume_eq_smul_haarAddCircle, smul_smul]
  have h : ENNReal.ofReal ((2 * Real.pi)⁻¹) * ENNReal.ofReal (2 * Real.pi) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]
  rw [h, one_smul]
  rfl

instance terminalCircleHaar_probability : IsProbabilityMeasure terminalCircleHaar := by
  rw [terminalCircleHaar_eq_phaseHaar]
  infer_instance

theorem terminalCircleHaar_singleton_zero :
    terminalCircleHaar {(0 : AddCircle (2 * Real.pi))} = 0 := by
  have h0 : (volume : Measure (AddCircle (2 * Real.pi))) {0} = 0 := by
    rw [← (Metric.closedBall_zero (x := (0 : AddCircle (2 * Real.pi)))), AddCircle.volume_closedBall]
    norm_num
  simp only [terminalCircleHaar, Measure.smul_apply, h0, smul_zero]

theorem continuousAt_terminalCircleReal {θ : AddCircle (2 * Real.pi)} (hθ : θ ≠ 0) :
    ContinuousAt terminalCircleReal θ :=
  continuous_subtype_val.continuousAt.comp (AddCircle.continuousAt_equivIco (2 * Real.pi) 0 hθ)

/-- Circle endpoint counts are continuous at almost every joint endpoint/angle input. -/
theorem ae_continuousAt_circleEndpointFloorCounts {p : ℕ}
    (ν : Measure (PhaseEndpointVectorSpace p)) :
    ∀ᵐ z ∂ν.prod terminalCircleHaar,
      ContinuousAt (fun w : PhaseEndpointVectorSpace p × AddCircle (2 * Real.pi) =>
        circleEndpointFloorCounts w.1 w.2) z := by
  have hm : Measurable (Prod.map (id : PhaseEndpointVectorSpace p → PhaseEndpointVectorSpace p)
      terminalCircleReal) := measurable_id.prodMap measurable_terminalCircleReal
  have hReal : ∀ᵐ z ∂ν.prod terminalCircleHaar,
      ContinuousAt (fun w : PhaseEndpointVectorSpace p × ℝ => endpointFloorCounts w.1 w.2)
        (z.1, terminalCircleReal z.2) := by
    apply ae_of_ae_map hm.aemeasurable
    rw [← Measure.map_prod_map ν terminalCircleHaar measurable_id measurable_terminalCircleReal,
      Measure.map_id, terminalCircleHaar_map_real]
    exact ae_continuousAt_endpointFloorCounts ν
  have hNot : ∀ᵐ z ∂ν.prod terminalCircleHaar, z.2 ≠ 0 := by
    apply (Measure.ae_prod_iff_ae_ae ((measurable_snd (measurableSet_singleton 0)).compl)).mpr
    exact ae_of_all _ fun _ => ae_iff.mpr (by simpa using terminalCircleHaar_singleton_zero)
  filter_upwards [hReal, hNot] with z hz hθ
  have hMapCont : ContinuousAt (fun w : PhaseEndpointVectorSpace p × AddCircle (2 * Real.pi) =>
      (w.1, terminalCircleReal w.2)) z :=
    continuousAt_fst.prodMk ((continuousAt_terminalCircleReal hθ).comp continuousAt_snd)
  have hComp := ContinuousAt.comp (x := z) hz hMapCont
  simpa only [circleEndpointFloorCounts, Function.comp_def] using hComp

/-- A discrete observation has no atom boundary at any point of continuity. -/
theorem not_mem_frontier_fiber_of_continuousAt
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [DiscreteTopology Y]
    {f : X → Y} {x : X} (hf : ContinuousAt f x) (y : Y) :
    x ∉ frontier {z | f z = y} := by
  have he : ∀ᶠ z in 𝓝 x, f z = f x :=
    hf.preimage_mem_nhds ((isOpen_discrete {f x}).mem_nhds (mem_singleton _))
  change x ∈ (frontier {z | f z = y})ᶜ
  rw [compl_frontier_eq_union_interior]
  by_cases hx : f x = y
  · exact Or.inl (mem_interior_iff_mem_nhds.mpr (he.mono fun z hz => hz.trans hx))
  · exact Or.inr (mem_interior_iff_mem_nhds.mpr (he.mono fun z hz => fun h => hx (hz.symm.trans h)))

/-- The atom form of the almost-everywhere continuous mapping theorem. -/
theorem tendsto_discrete_atom_of_ae_continuousAt
    {X Y ι : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [HasOuterApproxClosed X] [TopologicalSpace Y] [DiscreteTopology Y]
    {l : Filter ι} {μ : ι → ProbabilityMeasure X} {ν : ProbabilityMeasure X}
    (hμ : Tendsto μ l (𝓝 ν)) (f : X → Y)
    (hf : ∀ᵐ x ∂(ν : Measure X), ContinuousAt f x) (y : Y) :
    Tendsto (fun i => (μ i : Measure X) {x | f x = y}) l
      (𝓝 ((ν : Measure X) {x | f x = y})) := by
  apply ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hμ
  apply measure_mono_null (t := {x | ¬ ContinuousAt f x})
  · intro x hx hfx
    exact not_mem_frontier_fiber_of_continuousAt hfx y hx
  · exact ae_iff.mp hf

theorem measurable_phaseEndpointVector_past
    {P : SineBetaMom.PhaseModel} {β δ : ℝ} (hSDE : SineBetaMom.SolvesPhaseSDE P β δ)
    {p : ℕ} (a b : Fin p → ℝ) :
    @Measurable P.Sample (PhaseEndpointVectorSpace p) (SineBetaMom.noisePast P 0) _
      (phaseEndpointVector P a b) := by
  let : MeasurableSpace P.Sample := SineBetaMom.noisePast P 0
  apply measurable_pi_iff.mpr
  intro i
  by_cases hi : i.2 = 0
  · simpa only [phaseEndpointVector, hi, ite_true] using (hSDE (a i.1)).1 0
  · simpa only [phaseEndpointVector, hi, ite_false] using (hSDE (b i.1)).1 0

theorem measurable_relativePhaseEndpointVector_past
    {P : SineBetaMom.PhaseModel} {β δ : ℝ} (hSDE : SineBetaMom.SolvesPhaseSDE P β δ)
    {q : ℕ} (r : ℝ) (c d : Fin q → ℝ) :
    @Measurable P.Sample (PhaseEndpointVectorSpace q) (SineBetaMom.noisePast P 0) _
      (relativePhaseEndpointVector P r c d) := by
  let : MeasurableSpace P.Sample := SineBetaMom.noisePast P 0
  apply measurable_pi_iff.mpr
  intro i
  by_cases hi : i.2 = 0
  · have hm := ((hSDE (r + c i.1)).1 0).sub ((hSDE r).1 0)
    change Measurable (fun ω => P.phase (r + c i.1) 0 ω - P.phase r 0 ω) at hm
    simpa only [relativePhaseEndpointVector, hi, ite_true] using hm
  · have hm := ((hSDE (r + d i.1)).1 0).sub ((hSDE r).1 0)
    change Measurable (fun ω => P.phase (r + d i.1) 0 ω - P.phase r 0 ω) at hm
    simpa only [relativePhaseEndpointVector, hi, ite_false] using hm

theorem measurable_phaseEndpointWindowCoordinates_past
    {P : SineBetaMom.PhaseModel} {β δ : ℝ} (hSDE : SineBetaMom.SolvesPhaseSDE P β δ)
    {p q : ℕ} (a b : Fin p → ℝ) (c d : Fin q → ℝ) (r : ℝ) :
    @Measurable P.Sample (PhaseEndpointWindowSpace p q) (SineBetaMom.noisePast P 0) _
      (phaseEndpointWindowCoordinates P a b c d r) :=
  (AddCircle.measurable_mk'.comp ((hSDE r).1 0)).prodMk
    ((measurable_phaseEndpointVector_past hSDE a b).prodMk
      (measurable_relativePhaseEndpointVector_past hSDE r c d))

theorem measurable_phaseEndpointVector
    {P : SineBetaMom.PhaseModel} {β δ : ℝ} (hP : SineBetaMom.IsPhaseModel P β δ)
    {p : ℕ} (a b : Fin p → ℝ) : Measurable (phaseEndpointVector P a b) :=
  (measurable_phaseEndpointVector_past hP.2.2.1 a b).mono
    (SineBetaMom.noisePast_le_space hP.2.1 0) le_rfl

theorem measurable_phaseEndpointWindowCoordinates
    {P : SineBetaMom.PhaseModel} {β δ : ℝ} (hP : SineBetaMom.IsPhaseModel P β δ)
    {p q : ℕ} (a b : Fin p → ℝ) (c d : Fin q → ℝ) (r : ℝ) :
    Measurable (phaseEndpointWindowCoordinates P a b c d r) :=
  (measurable_phaseEndpointWindowCoordinates_past hP.2.2.1 a b c d r).mono
    (SineBetaMom.noisePast_le_space hP.2.1 0) le_rfl

/-- The entire anchor/endpoint record is independent of the native terminal angle. -/
theorem indepFun_phaseEndpointWindowCoordinates_terminal
    {P : SineBetaMom.PhaseModel} {β δ : ℝ} (hP : SineBetaMom.IsPhaseModel P β δ)
    {p q : ℕ} (a b : Fin p → ℝ) (c d : Fin q → ℝ) (r : ℝ) :
    ProbabilityTheory.IndepFun (phaseEndpointWindowCoordinates P a b c d r) P.terminal P.law := by
  obtain ⟨_, _, hSDE, _, _, hIndep, _, _⟩ := hP
  rw [ProbabilityTheory.IndepFun_iff_Indep]
  exact ProbabilityTheory.indep_of_indep_of_le_left hIndep.symm
    ((measurable_phaseEndpointWindowCoordinates_past hSDE a b c d r).comap_le.trans
      (le_iSup (fun t => SineBetaMom.noisePast P t) 0))

/-- Probability-law wrapper for an unshifted endpoint vector. -/
def phaseEndpointProbability
    {P : SineBetaMom.PhaseModel} {β δ : ℝ} (hP : SineBetaMom.IsPhaseModel P β δ)
    {p : ℕ} (a b : Fin p → ℝ) : ProbabilityMeasure (PhaseEndpointVectorSpace p) := by
  let : IsProbabilityMeasure P.law := hP.1
  exact ⟨P.law.map (phaseEndpointVector P a b),
    (Measure.isProbabilityMeasure_map_iff (measurable_phaseEndpointVector hP a b).aemeasurable).mpr inferInstance⟩

/-- Probability-law wrapper for the exact anchored endpoint record. -/
def phaseEndpointWindowProbability
    {P : SineBetaMom.PhaseModel} {β δ : ℝ} (hP : SineBetaMom.IsPhaseModel P β δ)
    {p q : ℕ} (a b : Fin p → ℝ) (c d : Fin q → ℝ) (r : ℝ) :
    ProbabilityMeasure (PhaseEndpointWindowSpace p q) := by
  let : IsProbabilityMeasure P.law := hP.1
  exact ⟨P.law.map (phaseEndpointWindowCoordinates P a b c d r),
    (Measure.isProbabilityMeasure_map_iff
      (measurable_phaseEndpointWindowCoordinates hP a b c d r).aemeasurable).mpr inferInstance⟩

/-- The named endpoint input is precisely weak convergence of the corresponding
probability laws, ready for the independent two-angle Haar bridge. -/
theorem PhaseEndpointWindowDecoupling.tendsto_probability
    {P : SineBetaMom.PhaseModel} {β δ : ℝ} (hDec : PhaseEndpointWindowDecoupling P)
    (hP : SineBetaMom.IsPhaseModel P β δ) {p q : ℕ}
    (a b : Fin p → ℝ) (c d : Fin q → ℝ) (hab : ∀ i, a i ≤ b i) (hcd : ∀ j, c j ≤ d j) :
    Tendsto (phaseEndpointWindowProbability hP a b c d) atTop
      (𝓝 ((phaseHaarProbability (T := 2 * Real.pi)).prod
        ((phaseEndpointProbability hP a b).prod (phaseEndpointProbability hP c d)))) := by
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℝ).mpr
  intro F
  have hI (r : ℝ) :
      (∫ z, F z ∂(phaseEndpointWindowProbability hP a b c d r : Measure (PhaseEndpointWindowSpace p q))) =
        ∫ ω, F (phaseEndpointWindowCoordinates P a b c d r ω) ∂P.law := by
    change (∫ z, F z ∂P.law.map (phaseEndpointWindowCoordinates P a b c d r)) = _
    exact integral_map (measurable_phaseEndpointWindowCoordinates hP a b c d r).aemeasurable
      F.continuous.measurable.aestronglyMeasurable
  have hLim :
      (((phaseHaarProbability (T := 2 * Real.pi)).prod
        ((phaseEndpointProbability hP a b).prod (phaseEndpointProbability hP c d))) :
          Measure (PhaseEndpointWindowSpace p q)) = phaseEndpointWindowLimitLaw P a b c d := by
    simp only [ProbabilityMeasure.toMeasure_prod, phaseEndpointWindowLimitLaw,
      terminalCircleHaar_eq_phaseHaar]
    rfl
  simpa only [hI, hLim] using hDec p q a b c d hab hcd F

abbrev TwoAngleEndpointSpace (p q : ℕ) :=
  (AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)) ×
    (PhaseEndpointVectorSpace p × PhaseEndpointVectorSpace q)

def twoAngleEndpointCounts {p q : ℕ} (z : TwoAngleEndpointSpace p q) :
    (Fin p → ℕ) × (Fin q → ℕ) :=
  (circleEndpointFloorCounts z.2.1 z.1.1, circleEndpointFloorCounts z.2.2 z.1.2)

private theorem ae_continuousAt_swappedCircleCounts {p : ℕ}
    (ν : ProbabilityMeasure (PhaseEndpointVectorSpace p)) :
    ∀ᵐ z ∂terminalCircleHaar.prod (ν : Measure (PhaseEndpointVectorSpace p)),
      ContinuousAt (fun w : AddCircle (2 * Real.pi) × PhaseEndpointVectorSpace p =>
        circleEndpointFloorCounts w.2 w.1) z := by
  have h : ∀ᵐ z ∂terminalCircleHaar.prod (ν : Measure (PhaseEndpointVectorSpace p)),
      ContinuousAt (fun w : PhaseEndpointVectorSpace p × AddCircle (2 * Real.pi) =>
        circleEndpointFloorCounts w.1 w.2) z.swap := by
    apply ae_of_ae_map measurable_swap.aemeasurable
    rw [Measure.prod_swap]
    exact ae_continuousAt_circleEndpointFloorCounts (ν : Measure (PhaseEndpointVectorSpace p))
  filter_upwards [h] with z hz
  exact hz.comp continuous_swap.continuousAt

/-- The limit observation has null atom boundaries, even when its endpoint laws have atoms. -/
theorem ae_continuousAt_twoAngleEndpointCounts {p q : ℕ}
    (ν : ProbabilityMeasure (PhaseEndpointVectorSpace p))
    (ρ : ProbabilityMeasure (PhaseEndpointVectorSpace q)) :
    ∀ᵐ z ∂((((phaseHaarProbability (T := 2 * Real.pi)).prod (phaseHaarProbability (T := 2 * Real.pi))).prod
      (ν.prod ρ)) : Measure (TwoAngleEndpointSpace p q)), ContinuousAt twoAngleEndpointCounts z := by
  let H := phaseHaarProbability (T := 2 * Real.pi)
  let f (z : TwoAngleEndpointSpace p q) := ((z.1.1, z.2.1), (z.1.2, z.2.2))
  let g (z : (AddCircle (2 * Real.pi) × PhaseEndpointVectorSpace p) ×
      (AddCircle (2 * Real.pi) × PhaseEndpointVectorSpace q)) :=
    (circleEndpointFloorCounts z.1.2 z.1.1, circleEndpointFloorCounts z.2.2 z.2.1)
  have hl : ∀ᵐ z ∂(H.prod ν : Measure (AddCircle (2 * Real.pi) × PhaseEndpointVectorSpace p)),
      ContinuousAt (fun w : AddCircle (2 * Real.pi) × PhaseEndpointVectorSpace p =>
        circleEndpointFloorCounts w.2 w.1) z := by
    simpa only [H, ProbabilityMeasure.toMeasure_prod, ← terminalCircleHaar_eq_phaseHaar] using
      ae_continuousAt_swappedCircleCounts ν
  have hr : ∀ᵐ z ∂(H.prod ρ : Measure (AddCircle (2 * Real.pi) × PhaseEndpointVectorSpace q)),
      ContinuousAt (fun w : AddCircle (2 * Real.pi) × PhaseEndpointVectorSpace q =>
        circleEndpointFloorCounts w.2 w.1) z := by
    simpa only [H, ProbabilityMeasure.toMeasure_prod, ← terminalCircleHaar_eq_phaseHaar] using
      ae_continuousAt_swappedCircleCounts ρ
  have hBoth : ∀ᵐ z ∂((H.prod ν).prod (H.prod ρ) : Measure _), ContinuousAt g z := by
    rw [ProbabilityMeasure.toMeasure_prod]
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_of_continuousAt g)).mpr
    filter_upwards [hl] with u hu
    filter_upwards [hr] with v hv
    exact (hu.comp (x := (u, v)) continuousAt_fst).prodMk
      (hv.comp (x := (u, v)) continuousAt_snd)
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hMap : (((H.prod H).prod (ν.prod ρ) : Measure _).map f) =
      ((H.prod ν).prod (H.prod ρ) : Measure _) := by
    have h := congrArg ProbabilityMeasure.toMeasure (probabilityMeasure_map_prod_regroup H H ν ρ)
    simpa only [ProbabilityMeasure.toMeasure_map, f] using h
  have hPull : ∀ᵐ z ∂((H.prod H).prod (ν.prod ρ) : Measure _), ContinuousAt g (f z) := by
    apply ae_of_ae_map hf.measurable.aemeasurable
    rwa [hMap]
  filter_upwards [hPull] with z hz
  have hc := hz.comp hf.continuousAt
  change ContinuousAt (g ∘ f) z
  exact hc

/-- The endpoint weak law plus an independent terminal angle already gives a
checked two-angle count-atom limit. Raw phase realization is a separate exact bridge. -/
theorem PhaseEndpointWindowDecoupling.tendsto_twoAngle_count_atoms
    {P : SineBetaMom.PhaseModel} {β δ : ℝ} (hDec : PhaseEndpointWindowDecoupling P)
    (hP : SineBetaMom.IsPhaseModel P β δ) {p q : ℕ}
    (a b : Fin p → ℝ) (c d : Fin q → ℝ) (hab : ∀ i, a i ≤ b i) (hcd : ∀ j, c j ≤ d j)
    (k : Fin p → ℕ) (l : Fin q → ℕ) :
    Tendsto (fun r : ℝ =>
      ((((phaseHaarProbability (T := 2 * Real.pi)).prod (phaseEndpointWindowProbability hP a b c d r)).map
        (fun z => ((z.1, z.1 - z.2.1), z.2.2))) : Measure (TwoAngleEndpointSpace p q))
          {z | twoAngleEndpointCounts z = (k, l)}) atTop
      (𝓝 (((((phaseHaarProbability (T := 2 * Real.pi)).prod (phaseHaarProbability (T := 2 * Real.pi))).prod
        ((phaseEndpointProbability hP a b).prod (phaseEndpointProbability hP c d))) :
          Measure (TwoAngleEndpointSpace p q)) {z | twoAngleEndpointCounts z = (k, l)})) := by
  have hWeak := tendsto_independent_haar_angles_of_tendsto_phase_driver
    (hDec.tendsto_probability hP a b c d hab hcd)
  exact tendsto_discrete_atom_of_ae_continuousAt hWeak twoAngleEndpointCounts
    (ae_continuousAt_twoAngleEndpointCounts _ _) (k, l)

theorem endpointFloorCounts_eq_circle_coe {p : ℕ} (v : PhaseEndpointVectorSpace p) (θ : ℝ) :
    endpointFloorCounts v θ = circleEndpointFloorCounts v (θ : AddCircle (2 * Real.pi)) := by
  funext i
  simp only [endpointFloorCounts, circleEndpointFloorCounts, terminalCircleReal_coe]
  have h := terminalLatticeIndex_sub_modAngle_shift (L := 2 * Real.pi) (by positivity)
    0 (v (i, 0)) (v (i, 1)) θ
  simpa only [sub_zero] using congrArg Int.toNat h

theorem shifted_endpointFloorCounts_eq_relative_circle
    (P : SineBetaMom.PhaseModel) {q : ℕ} (c d : Fin q → ℝ) (r : ℝ) (ω : P.Sample) :
    endpointFloorCounts (phaseEndpointVector P (fun j => r + c j) (fun j => r + d j) ω) (P.terminal ω) =
      circleEndpointFloorCounts (relativePhaseEndpointVector P r c d ω)
        ((P.terminal ω : AddCircle (2 * Real.pi)) - (P.phase r 0 ω : AddCircle (2 * Real.pi))) := by
  funext i
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [endpointFloorCounts, circleEndpointFloorCounts, phaseEndpointVector,
    relativePhaseEndpointVector, h10, ite_false, ite_true, ← AddCircle.coe_sub,
    terminalCircleReal_coe]
  exact congrArg Int.toNat (terminalLatticeIndex_sub_modAngle_shift (L := 2 * Real.pi)
    (by positivity) (P.phase r 0 ω) (P.phase (r + c i) 0 ω) (P.phase (r + d i) 0 ω) (P.terminal ω))

theorem measurable_endpointFloorCounts {p : ℕ} :
    Measurable (fun z : PhaseEndpointVectorSpace p × ℝ => endpointFloorCounts z.1 z.2) := by
  apply measurable_pi_iff.mpr
  intro i
  have hm (j : Fin p × Fin 2) : Measurable (fun z : PhaseEndpointVectorSpace p × ℝ => z.1 j) :=
    (measurable_pi_apply j).comp measurable_fst
  exact (measurable_of_countable Int.toNat).comp
    ((((hm (i, 1)).sub measurable_snd).div_const (2 * Real.pi)).floor.sub
      (((hm (i, 0)).sub measurable_snd).div_const (2 * Real.pi)).floor)

theorem measurable_circleEndpointFloorCounts {p : ℕ} :
    Measurable (fun z : AddCircle (2 * Real.pi) × PhaseEndpointVectorSpace p =>
      circleEndpointFloorCounts z.2 z.1) :=
  measurable_endpointFloorCounts.comp (measurable_snd.prodMk (measurable_terminalCircleReal.comp measurable_fst))

theorem measurable_twoAngleEndpointCounts {p q : ℕ} :
    Measurable (twoAngleEndpointCounts : TwoAngleEndpointSpace p q → _) := by
  have hLeft : Measurable (fun z : TwoAngleEndpointSpace p q => (z.1.1, z.2.1)) :=
    measurable_fst.fst.prodMk measurable_snd.fst
  have hRight : Measurable (fun z : TwoAngleEndpointSpace p q => (z.1.2, z.2.2)) :=
    measurable_fst.snd.prodMk measurable_snd.snd
  have hLeftCounts := (measurable_circleEndpointFloorCounts (p := p)).comp hLeft
  have hRightCounts := (measurable_circleEndpointFloorCounts (p := q)).comp hRight
  exact hLeftCounts.prodMk hRightCounts

theorem native_terminalCircle_law
    {P : SineBetaMom.PhaseModel} {β : ℝ} (hP : SineBetaMom.IsPhaseModel P β 0) :
    P.law.map (fun ω => (P.terminal ω : AddCircle (2 * Real.pi))) = terminalCircleHaar := by
  obtain ⟨_, _, _, hT, hLaw, _, _, _⟩ := hP
  calc
    _ = (P.law.map P.terminal).map (fun θ : ℝ => (θ : AddCircle (2 * Real.pi))) :=
      (Measure.map_map AddCircle.measurable_mk' hT).symm
    _ = _ := by rw [hLaw, terminalLaw_zero_eq_uniformTerminalAngle, ← terminalCircleHaar_eq_map_uniform]

private theorem native_terminalCircle_endpoint_law
    {P : SineBetaMom.PhaseModel} {β : ℝ} (hP : SineBetaMom.IsPhaseModel P β 0)
    {p : ℕ} (a b : Fin p → ℝ) :
    terminalCircleHaar.prod (P.law.map (phaseEndpointVector P a b)) =
      P.law.map (fun ω => ((P.terminal ω : AddCircle (2 * Real.pi)), phaseEndpointVector P a b ω)) := by
  let : IsProbabilityMeasure P.law := hP.1
  have hSave := hP
  obtain ⟨_, _, hSDE, hT, _, hIndep, _, _⟩ := hSave
  have hI : ProbabilityTheory.IndepFun (phaseEndpointVector P a b) P.terminal P.law := by
    rw [ProbabilityTheory.IndepFun_iff_Indep]
    exact ProbabilityTheory.indep_of_indep_of_le_left hIndep.symm
      ((measurable_phaseEndpointVector_past hSDE a b).comap_le.trans
        (le_iSup (fun t => SineBetaMom.noisePast P t) 0))
  have hIC : ProbabilityTheory.IndepFun
      (fun ω => (P.terminal ω : AddCircle (2 * Real.pi))) (phaseEndpointVector P a b) P.law := by
    simpa only [Function.comp_def, id_eq] using
      hI.symm.comp AddCircle.measurable_mk' measurable_id
  have he : P.law.map (fun ω => ((P.terminal ω : AddCircle (2 * Real.pi)), phaseEndpointVector P a b ω)) =
      (P.law.map (fun ω => (P.terminal ω : AddCircle (2 * Real.pi)))).prod
        (P.law.map (phaseEndpointVector P a b)) :=
    hIC.map_prod_eq_prod_map_map (AddCircle.measurable_mk'.comp hT).aemeasurable
      (measurable_phaseEndpointVector hP a b).aemeasurable
  rw [native_terminalCircle_law hP] at he
  exact he.symm

private theorem native_terminalCircle_window_law
    {P : SineBetaMom.PhaseModel} {β : ℝ} (hP : SineBetaMom.IsPhaseModel P β 0)
    {p q : ℕ} (a b : Fin p → ℝ) (c d : Fin q → ℝ) (r : ℝ) :
    terminalCircleHaar.prod (P.law.map (phaseEndpointWindowCoordinates P a b c d r)) =
      P.law.map (fun ω => ((P.terminal ω : AddCircle (2 * Real.pi)),
        phaseEndpointWindowCoordinates P a b c d r ω)) := by
  let : IsProbabilityMeasure P.law := hP.1
  have hT := hP.2.2.2.1
  have hI := (indepFun_phaseEndpointWindowCoordinates_terminal hP a b c d r).symm
  have hIC : ProbabilityTheory.IndepFun
      (fun ω => (P.terminal ω : AddCircle (2 * Real.pi)))
      (phaseEndpointWindowCoordinates P a b c d r) P.law := by
    simpa only [Function.comp_def, id_eq] using
      hI.comp AddCircle.measurable_mk' measurable_id
  have he : P.law.map (fun ω => ((P.terminal ω : AddCircle (2 * Real.pi)),
      phaseEndpointWindowCoordinates P a b c d r ω)) =
      (P.law.map (fun ω => (P.terminal ω : AddCircle (2 * Real.pi)))).prod
        (P.law.map (phaseEndpointWindowCoordinates P a b c d r)) :=
    hIC.map_prod_eq_prod_map_map (AddCircle.measurable_mk'.comp hT).aemeasurable
      (measurable_phaseEndpointWindowCoordinates hP a b c d r).aemeasurable
  rw [native_terminalCircle_law hP] at he
  exact he.symm

/-- The one-window count atom under its independent angle/endpoint law is
exactly the original raw phase-count atom. -/
theorem native_circle_count_atom_probability
    {P : SineBetaMom.PhaseModel} {β : ℝ} (hP : SineBetaMom.IsPhaseModel P β 0)
    (hβ : 0 < β) {p : ℕ} (a b : Fin p → ℝ) (hab : ∀ i, a i ≤ b i) (k : Fin p → ℕ) :
    (((phaseHaarProbability (T := 2 * Real.pi)).prod (phaseEndpointProbability hP a b)) :
      Measure (AddCircle (2 * Real.pi) × PhaseEndpointVectorSpace p))
        {z | circleEndpointFloorCounts z.2 z.1 = k} = P.law (rawPhaseCountAtom P a b k) := by
  have hA : MeasurableSet {z : AddCircle (2 * Real.pi) × PhaseEndpointVectorSpace p |
      circleEndpointFloorCounts z.2 z.1 = k} :=
    measurableSet_eq_fun measurable_circleEndpointFloorCounts measurable_const
  have hT := hP.2.2.2.1
  rw [ProbabilityMeasure.toMeasure_prod]
  change (phaseHaarProbability (T := 2 * Real.pi)).toMeasure.prod
    (P.law.map (phaseEndpointVector P a b)) _ = _
  have hmPair : Measurable (fun ω => ((P.terminal ω : AddCircle (2 * Real.pi)),
      phaseEndpointVector P a b ω)) :=
    (AddCircle.measurable_mk'.comp hT).prodMk (measurable_phaseEndpointVector hP a b)
  rw [← terminalCircleHaar_eq_phaseHaar, native_terminalCircle_endpoint_law hP a b,
    Measure.map_apply hmPair hA]
  apply measure_congr
  filter_upwards [rawPhaseCountAtom_ae_eq_floor_atom hP hβ le_rfl a b hab k] with ω hω
  change (circleEndpointFloorCounts (phaseEndpointVector P a b ω)
    (P.terminal ω : AddCircle (2 * Real.pi)) = k) = (ω ∈ rawPhaseCountAtom P a b k)
  rw [← endpointFloorCounts_eq_circle_coe]
  exact hω.symm

/-- Actual two-angle inputs formed from the native process and its own independent terminal angle. -/
def nativeTwoAngleEndpointCoordinates (P : SineBetaMom.PhaseModel) {p q : ℕ}
    (a b : Fin p → ℝ) (c d : Fin q → ℝ) (r : ℝ) (ω : P.Sample) : TwoAngleEndpointSpace p q :=
  (((P.terminal ω : AddCircle (2 * Real.pi)),
    (P.terminal ω : AddCircle (2 * Real.pi)) - (P.phase r 0 ω : AddCircle (2 * Real.pi))),
    phaseEndpointVector P a b ω, relativePhaseEndpointVector P r c d ω)

theorem native_twoAngle_counts_eq (P : SineBetaMom.PhaseModel) {p q : ℕ}
    (a b : Fin p → ℝ) (c d : Fin q → ℝ) (r : ℝ) (ω : P.Sample) :
    twoAngleEndpointCounts (nativeTwoAngleEndpointCoordinates P a b c d r ω) =
      (endpointFloorCounts (phaseEndpointVector P a b ω) (P.terminal ω),
        endpointFloorCounts (phaseEndpointVector P (fun j => r + c j) (fun j => r + d j) ω) (P.terminal ω)) := by
  change (circleEndpointFloorCounts (phaseEndpointVector P a b ω) (P.terminal ω : AddCircle (2 * Real.pi)),
    circleEndpointFloorCounts (relativePhaseEndpointVector P r c d ω)
      ((P.terminal ω : AddCircle (2 * Real.pi)) - (P.phase r 0 ω : AddCircle (2 * Real.pi)))) = _
  rw [← endpointFloorCounts_eq_circle_coe, ← shifted_endpointFloorCounts_eq_relative_circle]

private theorem native_twoAngle_input_law
    {P : SineBetaMom.PhaseModel} {β : ℝ} (hP : SineBetaMom.IsPhaseModel P β 0)
    {p q : ℕ} (a b : Fin p → ℝ) (c d : Fin q → ℝ) (r : ℝ) :
    ((((phaseHaarProbability (T := 2 * Real.pi)).prod (phaseEndpointWindowProbability hP a b c d r)).map
      (fun z => ((z.1, z.1 - z.2.1), z.2.2))) : Measure (TwoAngleEndpointSpace p q)) =
      P.law.map (nativeTwoAngleEndpointCoordinates P a b c d r) := by
  have hT := hP.2.2.2.1
  have hm : Measurable (fun z : AddCircle (2 * Real.pi) × PhaseEndpointWindowSpace p q =>
      ((z.1, z.1 - z.2.1), z.2.2)) := by fun_prop
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
  change (Measure.map _ ((phaseHaarProbability (T := 2 * Real.pi)).toMeasure.prod
    (P.law.map (phaseEndpointWindowCoordinates P a b c d r)))) = _
  have hmPair : Measurable (fun ω => ((P.terminal ω : AddCircle (2 * Real.pi)),
      phaseEndpointWindowCoordinates P a b c d r ω)) :=
    (AddCircle.measurable_mk'.comp hT).prodMk (measurable_phaseEndpointWindowCoordinates hP a b c d r)
  rw [← terminalCircleHaar_eq_phaseHaar, native_terminalCircle_window_law hP a b c d r,
    Measure.map_map hm hmPair]
  rfl

/-- The CMT source atom is the exact raw joint count atom at every displacement. -/
theorem native_twoAngle_count_atom_probability
    {P : SineBetaMom.PhaseModel} {β : ℝ} (hP : SineBetaMom.IsPhaseModel P β 0)
    (hβ : 0 < β) {p q : ℕ} (a b : Fin p → ℝ) (c d : Fin q → ℝ)
    (hab : ∀ i, a i ≤ b i) (hcd : ∀ j, c j ≤ d j)
    (k : Fin p → ℕ) (l : Fin q → ℕ) (r : ℝ) :
    ((((phaseHaarProbability (T := 2 * Real.pi)).prod (phaseEndpointWindowProbability hP a b c d r)).map
      (fun z => ((z.1, z.1 - z.2.1), z.2.2))) : Measure (TwoAngleEndpointSpace p q))
        {z | twoAngleEndpointCounts z = (k, l)} =
      P.law (rawPhaseCountAtom P a b k ∩
        rawPhaseCountAtom P (fun j => r + c j) (fun j => r + d j) l) := by
  have hT := hP.2.2.2.1
  have hm : Measurable (nativeTwoAngleEndpointCoordinates P a b c d r) := by
    exact ((AddCircle.measurable_mk'.comp hT).prodMk
      ((AddCircle.measurable_mk'.comp hT).sub
        (AddCircle.measurable_mk'.comp
          (((hP.2.2.1 r).1 0).mono (SineBetaMom.noisePast_le_space hP.2.1 0) le_rfl)))).prodMk
      ((measurable_phaseEndpointVector hP a b).prodMk
        ((measurable_relativePhaseEndpointVector_past hP.2.2.1 r c d).mono
          (SineBetaMom.noisePast_le_space hP.2.1 0) le_rfl))
  have hA : MeasurableSet {z : TwoAngleEndpointSpace p q | twoAngleEndpointCounts z = (k, l)} :=
    measurableSet_eq_fun measurable_twoAngleEndpointCounts measurable_const
  rw [native_twoAngle_input_law hP a b c d r, Measure.map_apply hm hA]
  apply measure_congr
  filter_upwards [rawPhaseCountAtom_ae_eq_floor_atom hP hβ le_rfl a b hab k,
    rawPhaseCountAtom_ae_eq_floor_atom hP hβ le_rfl
      (fun j => r + c j) (fun j => r + d j) (fun j => add_le_add_right (hcd j) r) l] with ω hL hR
  change (twoAngleEndpointCounts (nativeTwoAngleEndpointCoordinates P a b c d r ω) = (k, l)) = _
  rw [native_twoAngle_counts_eq, Prod.mk.injEq]
  exact congrArg₂ And hL.symm hR.symm

/-- The independent two-angle endpoint limit factors into the two original native count laws. -/
theorem native_twoAngle_limit_count_atom_probability
    {P : SineBetaMom.PhaseModel} {β : ℝ} (hP : SineBetaMom.IsPhaseModel P β 0)
    (hβ : 0 < β) {p q : ℕ} (a b : Fin p → ℝ) (c d : Fin q → ℝ)
    (hab : ∀ i, a i ≤ b i) (hcd : ∀ j, c j ≤ d j)
    (k : Fin p → ℕ) (l : Fin q → ℕ) :
    (((((phaseHaarProbability (T := 2 * Real.pi)).prod (phaseHaarProbability (T := 2 * Real.pi))).prod
      ((phaseEndpointProbability hP a b).prod (phaseEndpointProbability hP c d)))) :
        Measure (TwoAngleEndpointSpace p q)) {z | twoAngleEndpointCounts z = (k, l)} =
      P.law (rawPhaseCountAtom P a b k) * P.law (rawPhaseCountAtom P c d l) := by
  let H := phaseHaarProbability (T := 2 * Real.pi)
  let ν := phaseEndpointProbability hP a b
  let ρ := phaseEndpointProbability hP c d
  let A := {z : AddCircle (2 * Real.pi) × PhaseEndpointVectorSpace p | circleEndpointFloorCounts z.2 z.1 = k}
  let B := {z : AddCircle (2 * Real.pi) × PhaseEndpointVectorSpace q | circleEndpointFloorCounts z.2 z.1 = l}
  have hA : MeasurableSet A := measurableSet_eq_fun measurable_circleEndpointFloorCounts measurable_const
  have hB : MeasurableSet B := measurableSet_eq_fun measurable_circleEndpointFloorCounts measurable_const
  let f (z : TwoAngleEndpointSpace p q) := ((z.1.1, z.2.1), (z.1.2, z.2.2))
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hMap : (((H.prod H).prod (ν.prod ρ) : Measure _).map f) =
      ((H.prod ν).prod (H.prod ρ) : Measure _) := by
    have h := congrArg ProbabilityMeasure.toMeasure (probabilityMeasure_map_prod_regroup H H ν ρ)
    simpa only [ProbabilityMeasure.toMeasure_map, f] using h
  have hSet : {z : TwoAngleEndpointSpace p q | twoAngleEndpointCounts z = (k, l)} = f ⁻¹' (A ×ˢ B) := by
    ext z
    simp only [twoAngleEndpointCounts, mem_ofPred_eq, Prod.mk.injEq, mem_preimage, mem_prod, f, A, B]
  change ((H.prod H).prod (ν.prod ρ)).toMeasure _ = _
  rw [hSet, ← Measure.map_apply hf (hA.prod hB), hMap, ProbabilityMeasure.toMeasure_prod,
    Measure.prod_prod]
  exact congrArg₂ (fun x y : ℝ≥0∞ => x * y)
    (native_circle_count_atom_probability hP hβ a b hab k)
    (native_circle_count_atom_probability hP hβ c d hcd l)

/-- The precise finite endpoint weak-decoupling input implies the raw joint
count-atom factorization. Every angle, count, and independence bridge is discharged. -/
theorem rawJointCountAtomConvergence_of_phaseEndpointWindowDecoupling
    {P : SineBetaMom.PhaseModel} {β : ℝ} (hP : SineBetaMom.IsPhaseModel P β 0)
    (hβ : 0 < β) (hDec : PhaseEndpointWindowDecoupling P) : RawJointCountAtomConvergence P := by
  intro p q a b c d hab hcd k l
  have h := hDec.tendsto_twoAngle_count_atoms hP a b c d hab hcd k l
  simpa only [native_twoAngle_count_atom_probability hP hβ a b c d hab hcd k l,
    native_twoAngle_limit_count_atom_probability hP hβ a b c d hab hcd k l] using h

end
end SineBetaTailTriviality
end
