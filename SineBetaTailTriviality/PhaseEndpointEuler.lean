module

public import SineBetaTailTriviality.PhaseEndpointDecoupling
public import SineBetaTailTriviality.PhaseEulerL1
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory
open scoped BoundedContinuousFunction Topology

namespace SineBetaTailTriviality

open SineBetaMom

/-- The circle anchor and two finite planar driver arrays, with the product
topology in the same order as the endpoint observations. -/
abbrev PhaseEndpointEulerDriverSpace (n : ℕ) :=
  AddCircle (2 * Real.pi) × ((Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ))

/-- Apply the zero-start uniform Euler scheme to each marked endpoint. -/
noncomputable def phaseEndpointEulerVector (β start stop : ℝ) {p n : ℕ}
    (a b : Fin p → ℝ) (z : Fin n → ℝ × ℝ) : PhaseEndpointVectorSpace p :=
  fun i => phaseEulerDeterministicUniformTerminal β
    (if i.2 = 0 then a i.1 else b i.1) start stop z

theorem continuous_phaseEndpointEulerVector (β start stop : ℝ) {p : ℕ}
    (n : ℕ) (a b : Fin p → ℝ) :
    Continuous (phaseEndpointEulerVector β start stop (n := n) a b) := by
  apply continuous_pi
  intro i
  exact continuous_phaseEulerDeterministicUniformTerminal β _ start stop n

/-- Keep the anchor and take the Euler endpoint vectors of the two arrays. -/
noncomputable def phaseEndpointEulerWindowMap (β start stop : ℝ) {p q n : ℕ}
    (a b : Fin p → ℝ) (c d : Fin q → ℝ) (z : PhaseEndpointEulerDriverSpace n) :
    PhaseEndpointWindowSpace p q :=
  (z.1, phaseEndpointEulerVector β start stop a b z.2.1, phaseEndpointEulerVector β start stop c d z.2.2)

theorem continuous_phaseEndpointEulerWindowMap (β start stop : ℝ) {p q : ℕ}
    (n : ℕ) (a b : Fin p → ℝ) (c d : Fin q → ℝ) :
    Continuous (phaseEndpointEulerWindowMap β start stop (n := n) a b c d) :=
  continuous_fst.prodMk
    (((continuous_phaseEndpointEulerVector β start stop n a b).comp continuous_snd.fst).prodMk
      ((continuous_phaseEndpointEulerVector β start stop n c d).comp continuous_snd.snd))

/-- The original Brownian increments over the chosen uniform grid. -/
noncomputable def phaseEndpointEulerDriverArray (P : PhaseModel) (start stop : ℝ)
    (n : ℕ) (ω : P.Sample) (i : Fin n) : ℝ × ℝ :=
  noiseIncrement P (phaseEulerUniformGrid start stop n i.val)
    (phaseEulerUniformGrid start stop n (i.val + 1)) ω

theorem measurable_phaseEndpointEulerDriverArray {P : PhaseModel} (hNoise : IsBrownianNoise P)
    (start stop : ℝ) (n : ℕ) : Measurable (phaseEndpointEulerDriverArray P start stop n) :=
  Measurable.of_eval fun i => (hNoise.1 (phaseEulerUniformGrid start stop n (i.val+1))).sub
    (hNoise.1 (phaseEulerUniformGrid start stop n i.val))

/-- The endpoint vector on one native Brownian copy. -/
noncomputable def phaseEndpointEulerCopyVector (P : PhaseModel) (β start stop : ℝ)
    (n : ℕ) {p : ℕ} (a b : Fin p → ℝ) (ω : P.Sample) : PhaseEndpointVectorSpace p :=
  fun i => phaseEulerUniform P β 0 (if i.2 = 0 then a i.1 else b i.1)
    start stop n (fun _ => 0) stop ω

theorem phaseEndpointEulerVector_comp_driverArray (P : PhaseModel) (β : ℝ) {start stop : ℝ}
    (hTime : start ≤ stop) {n : ℕ} (hn : 0 < n) {p : ℕ} (a b : Fin p → ℝ) :
    phaseEndpointEulerVector β start stop a b ∘ phaseEndpointEulerDriverArray P start stop n =
      phaseEndpointEulerCopyVector P β start stop n a b := by
  funext ω i
  exact phaseEulerDeterministicUniformTerminal_eq_phaseEulerUniform P β _ hTime hn ω

/-- Independent native drivers, also independent of the circle anchor. -/
noncomputable def phaseEndpointEulerProductDriverLaw (L R : PhaseModel) (start stop : ℝ) (n : ℕ) :
    Measure (PhaseEndpointEulerDriverSpace n) :=
  terminalCircleHaar.prod
    ((L.law.map (phaseEndpointEulerDriverArray L start stop n)).prod
      (R.law.map (phaseEndpointEulerDriverArray R start stop n)))

/-- The pushforward to endpoints written as independent Euler vectors on the
two original Brownian copies, with a Haar anchor. -/
noncomputable def phaseEndpointEulerLimitLaw (L R : PhaseModel) (β start stop : ℝ)
    (n : ℕ) {p q : ℕ} (a b : Fin p → ℝ) (c d : Fin q → ℝ) :
    Measure (PhaseEndpointWindowSpace p q) :=
  terminalCircleHaar.prod
    ((L.law.map (phaseEndpointEulerCopyVector L β start stop n a b)).prod
      (R.law.map (phaseEndpointEulerCopyVector R β start stop n c d)))

/-- A separate deterministic fold of each array preserves the product law. -/
theorem map_phaseEndpointEulerWindowMap_prod (β start stop : ℝ) {p q n : ℕ}
    (a b : Fin p → ℝ) (c d : Fin q → ℝ) (ν : Measure (AddCircle (2 * Real.pi)))
    (νL νR : Measure (Fin n → ℝ × ℝ)) [SFinite νL] [SFinite νR] :
    (ν.prod (νL.prod νR)).map (phaseEndpointEulerWindowMap β start stop a b c d) =
      ν.prod ((νL.map (phaseEndpointEulerVector β start stop a b)).prod
        (νR.map (phaseEndpointEulerVector β start stop c d))) := by
  have hL := (continuous_phaseEndpointEulerVector β start stop n a b).measurable
  have hR := (continuous_phaseEndpointEulerVector β start stop n c d).measurable
  let V := Prod.map (phaseEndpointEulerVector β start stop (n := n) a b)
    (phaseEndpointEulerVector β start stop (n := n) c d)
  have hV : Measurable V := hL.prodMap hR
  change (ν.prod (νL.prod νR)).map (Prod.map id V) = _
  rw [← Measure.map_prod_map ν (νL.prod νR) measurable_id hV, Measure.map_id,
    ← Measure.map_prod_map νL νR hL hR]

/-- Exact pushforward identity for the product driver target. -/
theorem map_phaseEndpointEulerProductDriverLaw (L R : PhaseModel)
    [IsProbabilityMeasure L.law] [IsProbabilityMeasure R.law]
    (hL : IsBrownianNoise L) (hR : IsBrownianNoise R)
    (β : ℝ) {start stop : ℝ} (hTime : start ≤ stop) {n : ℕ} (hn : 0 < n) {p q : ℕ}
    (a b : Fin p → ℝ) (c d : Fin q → ℝ) :
    (phaseEndpointEulerProductDriverLaw L R start stop n).map
      (phaseEndpointEulerWindowMap β start stop a b c d) =
      phaseEndpointEulerLimitLaw L R β start stop n a b c d := by
  unfold phaseEndpointEulerProductDriverLaw phaseEndpointEulerLimitLaw
  rw [map_phaseEndpointEulerWindowMap_prod,
    Measure.map_map (continuous_phaseEndpointEulerVector β start stop n a b).measurable
      (measurable_phaseEndpointEulerDriverArray hL start stop n),
    Measure.map_map (continuous_phaseEndpointEulerVector β start stop n c d).measurable
      (measurable_phaseEndpointEulerDriverArray hR start stop n),
    phaseEndpointEulerVector_comp_driverArray L β hTime hn a b,
    phaseEndpointEulerVector_comp_driverArray R β hTime hn c d]

/-- Weak convergence tested by bounded continuous functions passes through the
fixed deterministic Euler endpoint map. The observations may be given directly
on the sample space. -/
theorem tendsto_integral_phaseEndpointEulerWindowMap_of_driverTests {I Ω : Type*}
    [MeasurableSpace Ω] {l : Filter I} {n p q : ℕ} (β start stop : ℝ)
    (a b : Fin p → ℝ) (c d : Fin q → ℝ) (μ : I → Measure Ω)
    (Z : I → Ω → PhaseEndpointEulerDriverSpace n) (ν : Measure (PhaseEndpointEulerDriverSpace n))
    (hDriver : ∀ G : PhaseEndpointEulerDriverSpace n →ᵇ ℝ,
      Tendsto (fun i => ∫ ω, G (Z i ω) ∂μ i) l (𝓝 (∫ z, G z ∂ν)))
    (F : PhaseEndpointWindowSpace p q →ᵇ ℝ) :
    Tendsto (fun i => ∫ ω, F (phaseEndpointEulerWindowMap β start stop a b c d (Z i ω)) ∂μ i)
      l (𝓝 (∫ z, F z ∂ν.map (phaseEndpointEulerWindowMap β start stop a b c d))) := by
  let M : C(PhaseEndpointEulerDriverSpace n, PhaseEndpointWindowSpace p q) :=
    ⟨phaseEndpointEulerWindowMap β start stop a b c d,
      continuous_phaseEndpointEulerWindowMap β start stop n a b c d⟩
  change Tendsto (fun i => ∫ ω, F (M (Z i ω)) ∂μ i) l (𝓝 (∫ z, F z ∂ν.map M))
  rw [integral_map M.continuous.measurable.aemeasurable F.continuous.aestronglyMeasurable]
  exact hDriver (F.compContinuous M)

/-- The product driver limit gives the exact Euler endpoint-law limit on
the two original Brownian copies. -/
theorem tendsto_integral_phaseEndpointEulerWindow_of_driver_convergence {I Ω : Type*}
    [MeasurableSpace Ω] {l : Filter I} {n p q : ℕ} (L R : PhaseModel)
    [IsProbabilityMeasure L.law] [IsProbabilityMeasure R.law]
    (hL : IsBrownianNoise L) (hR : IsBrownianNoise R)
    (β : ℝ) {start stop : ℝ} (hTime : start ≤ stop) (hn : 0 < n)
    (a b : Fin p → ℝ) (c d : Fin q → ℝ) (μ : I → Measure Ω)
    (Z : I → Ω → PhaseEndpointEulerDriverSpace n)
    (hDriver : ∀ G : PhaseEndpointEulerDriverSpace n →ᵇ ℝ,
      Tendsto (fun i => ∫ ω, G (Z i ω) ∂μ i) l
        (𝓝 (∫ z, G z ∂phaseEndpointEulerProductDriverLaw L R start stop n)))
    (F : PhaseEndpointWindowSpace p q →ᵇ ℝ) :
    Tendsto (fun i => ∫ ω, F (phaseEndpointEulerWindowMap β start stop a b c d (Z i ω)) ∂μ i)
      l (𝓝 (∫ z, F z ∂phaseEndpointEulerLimitLaw L R β start stop n a b c d)) := by
  rw [← map_phaseEndpointEulerProductDriverLaw L R hL hR β hTime hn]
  exact tendsto_integral_phaseEndpointEulerWindowMap_of_driverTests β start stop a b c d μ Z
    (phaseEndpointEulerProductDriverLaw L R start stop n) hDriver F

end SineBetaTailTriviality

end
