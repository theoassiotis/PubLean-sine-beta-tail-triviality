module

public import SineBetaTailTriviality.PhaseEndpointEuler
public import SineBetaTailTriviality.PhaseEndpointDistance
public import SineBetaTailTriviality.PhaseRelativeEuler
public import SineBetaTailTriviality.PhaseWeakApproximation
public import SineBetaTailTriviality.PhaseZeroAnchor
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set ProbabilityTheory
open scoped BigOperators ENNReal Topology BoundedContinuousFunction

namespace SineBetaTailTriviality

open SineBetaMom

noncomputable section

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Original and rotated finite driver increments with the same terminal anchor. -/
def nativePhaseEulerDriverCoordinates {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hN : IsBrownianNoise P) {β : ℝ}
    (hS : SolvesPhaseSDE P β 0) {a : ℝ} (ha : a ≤ 0) (n : ℕ) (r : ℝ) (ω : P.Sample) :
    PhaseEndpointEulerDriverSpace n :=
  ((P.phase r 0 ω : AddCircle (2 * Real.pi)),
    phaseEndpointEulerDriverArray P a 0 n ω, fun i =>
      sinePhaseRotatedIncrement hN hS r
        (monotone_phaseEulerUniformGrid ha n (Nat.le_succ i.val)) ω)

theorem measurable_nativePhaseEulerDriverCoordinates {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hN : IsBrownianNoise P) {β : ℝ}
    (hS : SolvesPhaseSDE P β 0) {a : ℝ} (ha : a ≤ 0) (n : ℕ) (r : ℝ) :
    Measurable (nativePhaseEulerDriverCoordinates hN hS ha n r) := by
  have hAnchor : Measurable (fun ω => (P.phase r 0 ω : AddCircle (2 * Real.pi))) :=
    AddCircle.measurable_mk'.comp (((hS r).1 0).mono (noisePast_le_space hN 0) le_rfl)
  have hRight : Measurable (fun ω : P.Sample => fun i : Fin n =>
      sinePhaseRotatedIncrement hN hS r
        (monotone_phaseEulerUniformGrid ha n (Nat.le_succ i.val)) ω) := by
    apply Measurable.of_eval
    intro i
    exact (measurable_sinePhaseRotatedIncrement_past hN hS r
      (monotone_phaseEulerUniformGrid ha n (Nat.le_succ i.val))).mono (noisePast_le_space hN _) le_rfl
  exact hAnchor.prodMk ((measurable_phaseEndpointEulerDriverArray hN a 0 n).prodMk hRight)

private theorem lintegral_originalPhase_fold_error_le {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hN : IsBrownianNoise P) {β : ℝ}
    (hS : SolvesPhaseSDE P β 0) {a : ℝ} (ha : a ≤ 0) (n : ℕ) (y ε : ℝ)
    (hE : (∫⁻ ω, ENNReal.ofReal |sinePhaseRelative P 0 y 0 ω -
      sinePhaseRelativeEuler hN hS 0 y ha n (fun _ => 0) n ω| ∂P.law) ≤ ENNReal.ofReal ε) :
    (∫⁻ ω, ENNReal.ofReal |P.phase y 0 ω - phaseEulerDeterministicUniformTerminal β y a 0
      (phaseEndpointEulerDriverArray P a 0 n ω)| ∂P.law) ≤ ENNReal.ofReal ε := by
  have hInc : ∀ᵐ ω ∂P.law, ∀ i : Fin n,
      sinePhaseRotatedIncrement hN hS 0 (monotone_phaseEulerUniformGrid ha n (Nat.le_succ i.val)) ω =
        phaseEndpointEulerDriverArray P a 0 n ω i :=
    ae_all_iff.mpr fun i => ae_sinePhaseRotatedIncrement_zero_eq hN hS
      (monotone_phaseEulerUniformGrid ha n (Nat.le_succ i.val))
  apply le_trans ?_ hE
  apply le_of_eq
  apply lintegral_congr_ae
  filter_upwards [hInc, ae_sinePhase_zero hN hS] with ω hω h0
  rw [sinePhaseRelativeEuler_zero_eq_fold, funext hω]
  simp [sinePhaseRelative, h0 0]

private theorem lintegral_comp_probPreserving {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {A : Ω' → Ω} (hA : MeasurePreserving A ν μ)
    {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω, f (A ω) ∂ν) = ∫⁻ ω, f ω ∂μ := by
  rw [← lintegral_map hf hA.measurable, hA.map_eq]

private theorem map_product_windows {P : PhaseModel} [IsProbabilityMeasure P.law]
    {p q : ℕ} {F : P.Sample → PhaseEndpointVectorSpace p} {G : P.Sample → PhaseEndpointVectorSpace q}
    (hF : Measurable F) (hG : Measurable G) :
    (terminalCircleHaar.prod (P.law.prod P.law)).map
      (fun z => (z.1, F z.2.1, G z.2.2)) = terminalCircleHaar.prod ((P.law.map F).prod (P.law.map G)) := by
  change (terminalCircleHaar.prod (P.law.prod P.law)).map (Prod.map id (Prod.map F G)) = _
  rw [← Measure.map_prod_map terminalCircleHaar (P.law.prod P.law) measurable_id (hF.prodMap hG),
    Measure.map_id, ← Measure.map_prod_map P.law P.law hF hG]

/-- Finite-grid driver convergence passes to the true entrance endpoint
vectors by the uniform expected-error estimate. -/
theorem phaseEndpointWindowDecoupling_of_driverTests {P : PhaseModel} {β : ℝ}
    (hβ : 0 < β) (hP : IsPhaseModel P β 0) :
    letI : IsProbabilityMeasure P.law := hP.1
    (∀ {a : ℝ} (ha : a ≤ 0) {n : ℕ}, 0 < n →
      ∀ G : PhaseEndpointEulerDriverSpace n →ᵇ ℝ,
        Tendsto (fun r : ℝ => ∫ ω, G (nativePhaseEulerDriverCoordinates hP.2.1 hP.2.2.1 ha n r ω) ∂P.law)
          atTop (𝓝 (∫ z, G z ∂phaseEndpointEulerProductDriverLaw P P a 0 n))) →
      PhaseEndpointWindowDecoupling P := by
  let : IsProbabilityMeasure P.law := hP.1
  intro hDriver p q a b c d _ _
  let Ω₀ := AddCircle (2 * Real.pi) × (P.Sample × P.Sample)
  let μ₀ : Measure Ω₀ := terminalCircleHaar.prod (P.law.prod P.law)
  let : IsProbabilityMeasure μ₀ := inferInstanceAs (IsProbabilityMeasure (terminalCircleHaar.prod (P.law.prod P.law)))
  let F := phaseEndpointWindowCoordinates P a b c d
  let F₀ (z : Ω₀) : PhaseEndpointWindowSpace p q :=
    (z.1, phaseEndpointVector P a b z.2.1, phaseEndpointVector P c d z.2.2)
  have hF (r : ℝ) : Measurable (F r) := measurable_phaseEndpointWindowCoordinates hP a b c d r
  have hF₀ : Measurable F₀ :=
    measurable_fst.prodMk (((measurable_phaseEndpointVector hP a b).comp measurable_snd.fst).prodMk
      ((measurable_phaseEndpointVector hP c d).comp measurable_snd.snd))
  have hF₀law : μ₀.map F₀ = phaseEndpointWindowLimitLaw P a b c d :=
    map_product_windows (measurable_phaseEndpointVector hP a b) (measurable_phaseEndpointVector hP c d)
  have hFull : TendstoInDistribution F atTop F₀ (fun _ : ℝ => P.law) μ₀ := by
    apply tendstoInDistribution_of_expected_distance_approximants (fun r => (hF r).aemeasurable)
      hF₀.aemeasurable
    intro δ hδ
    let A (i : Fin p × Fin 2) := if i.2 = 0 then a i.1 else b i.1
    let B (i : Fin q × Fin 2) := if i.2 = 0 then c i.1 else d i.1
    let ε := δ/((Fintype.card (Fin p × Fin 2) : ℝ) + Fintype.card (Fin q × Fin 2) + 1)
    have hε : 0 < ε := by dsimp [ε]; positivity
    obtain ⟨s, hs, n, hn, hApprox⟩ := exists_relativeEuler_zero_grid_error_le hP.2.1 hβ hP.2.2.1
      (Sum.elim A B) hε
    let Z := nativePhaseEulerDriverCoordinates hP.2.1 hP.2.2.1 hs n
    let G (r : ℝ) (ω : P.Sample) := phaseEndpointEulerWindowMap β s 0 a b c d (Z r ω)
    let G₀ (z : Ω₀) : PhaseEndpointWindowSpace p q :=
      (z.1, phaseEndpointEulerCopyVector P β s 0 n a b z.2.1, phaseEndpointEulerCopyVector P β s 0 n c d z.2.2)
    have hG (r : ℝ) : Measurable (G r) :=
      (continuous_phaseEndpointEulerWindowMap β s 0 n a b c d).measurable.comp
        (measurable_nativePhaseEulerDriverCoordinates hP.2.1 hP.2.2.1 hs n r)
    have hCopy (k : ℕ) (u v : Fin k → ℝ) : Measurable (phaseEndpointEulerCopyVector P β s 0 n u v) := by
      rw [← phaseEndpointEulerVector_comp_driverArray P β hs hn u v]
      exact (continuous_phaseEndpointEulerVector β s 0 n u v).measurable.comp
        (measurable_phaseEndpointEulerDriverArray hP.2.1 s 0 n)
    have hG₀ : Measurable G₀ :=
      measurable_fst.prodMk (((hCopy p a b).comp measurable_snd.fst).prodMk
        ((hCopy q c d).comp measurable_snd.snd))
    have hG₀law : μ₀.map G₀ = phaseEndpointEulerLimitLaw P P β s 0 n a b c d :=
      map_product_windows (hCopy p a b) (hCopy q c d)
    have hWeak : TendstoInDistribution G atTop G₀ (fun _ : ℝ => P.law) μ₀ := by
      refine ⟨fun r => (hG r).aemeasurable, hG₀.aemeasurable, ?_⟩
      apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
      intro f
      change Tendsto (fun r => ∫ z, f z ∂P.law.map (G r)) atTop
        (𝓝 (∫ z, f z ∂μ₀.map G₀))
      simp_rw [integral_map (hG _).aemeasurable f.continuous.aestronglyMeasurable]
      rw [hG₀law]
      exact tendsto_integral_phaseEndpointEulerWindow_of_driver_convergence P P hP.2.1 hP.2.1
        β hs hn a b c d (fun _ => P.law) Z (hDriver hs hn) f
    have hOriginal (k : ℕ) (u v : Fin k → ℝ)
        (hFamily : ∀ i : Fin k × Fin 2,
          let y := if i.2 = 0 then u i.1 else v i.1
          (∫⁻ ω, ENNReal.ofReal |sinePhaseRelative P 0 y 0 ω -
            sinePhaseRelativeEuler hP.2.1 hP.2.2.1 0 y hs n (fun _ => 0) n ω| ∂P.law) ≤ ENNReal.ofReal ε)
        (i : Fin k × Fin 2) :
        (∫⁻ ω, ENNReal.ofReal |phaseEndpointVector P u v ω i -
          phaseEndpointEulerVector β s 0 u v (phaseEndpointEulerDriverArray P s 0 n ω) i| ∂P.law) ≤
          ENNReal.ofReal ε := by
      by_cases hi : i.2 = 0 <;> simpa [phaseEndpointVector, phaseEndpointEulerVector, hi] using
        lintegral_originalPhase_fold_error_le hP.2.1 hP.2.2.1 hs n _ ε (hFamily i)
    have hLeftOriginal := hOriginal p a b (fun i => hApprox 0 (.inl i))
    have hRightOriginal := hOriginal q c d (fun i => hApprox 0 (.inr i))
    have hRight (r : ℝ) (i : Fin q × Fin 2) :
        (∫⁻ ω, ENNReal.ofReal |(F r ω).2.2 i - (G r ω).2.2 i| ∂P.law) ≤ ENNReal.ofReal ε := by
      apply le_trans ?_ (hApprox r (.inr i))
      apply le_of_eq
      apply lintegral_congr
      intro ω
      rw [sinePhaseRelativeEuler_zero_eq_fold]
      by_cases hi : i.2 = 0 <;> simp [F, G, Z, phaseEndpointWindowCoordinates,
        relativePhaseEndpointVector, nativePhaseEulerDriverCoordinates, phaseEndpointEulerWindowMap,
        phaseEndpointEulerVector, sinePhaseRelative, B, hi]
    have hTarget (k : ℕ) (u v : Fin k → ℝ) (I : Ω₀ → P.Sample)
        (hI : MeasurePreserving I μ₀ P.law) (i : Fin k × Fin 2)
        (hEst : (∫⁻ ω, ENNReal.ofReal |phaseEndpointVector P u v ω i -
          phaseEndpointEulerVector β s 0 u v (phaseEndpointEulerDriverArray P s 0 n ω) i| ∂P.law) ≤
          ENNReal.ofReal ε) :
        (∫⁻ ω, ENNReal.ofReal |phaseEndpointVector P u v (I ω) i -
          phaseEndpointEulerCopyVector P β s 0 n u v (I ω) i| ∂μ₀) ≤ ENNReal.ofReal ε := by
      have hTmp : Measurable (fun ω => ENNReal.ofReal |phaseEndpointVector P u v ω i -
          phaseEndpointEulerCopyVector P β s 0 n u v ω i|) :=
        (continuous_abs.measurable.comp
          (((measurable_pi_apply i).comp (measurable_phaseEndpointVector hP u v)).sub
            ((measurable_pi_apply i).comp (hCopy k u v)))).ennreal_ofReal
      rw [lintegral_comp_probPreserving hI hTmp]
      exact le_trans (le_of_eq (lintegral_congr fun ω => by
        rw [← phaseEndpointEulerVector_comp_driverArray P β hs hn u v]; rfl)) hEst
    have hProjL : MeasurePreserving (fun ω : Ω₀ => ω.2.1) μ₀ P.law :=
      (measurePreserving_fst (μ := P.law) (ν := P.law)).comp
        (measurePreserving_snd (μ := terminalCircleHaar) (ν := P.law.prod P.law))
    have hProjR : MeasurePreserving (fun ω : Ω₀ => ω.2.2) μ₀ P.law :=
      (measurePreserving_snd (μ := P.law) (ν := P.law)).comp
        (measurePreserving_snd (μ := terminalCircleHaar) (ν := P.law.prod P.law))
    have hεdelta : ((Fintype.card (Fin p × Fin 2) : ℝ)+Fintype.card (Fin q × Fin 2))*ε ≤ δ := by
      dsimp [ε]
      have hD : (0:ℝ) < (Fintype.card (Fin p × Fin 2) : ℝ)+Fintype.card (Fin q × Fin 2)+1 := by positivity
      rw [← mul_div_assoc, div_le_iff₀ hD]
      nlinarith
    have hSource (r : ℝ) := integrable_anchored_endpoint_distance_and_integral_le
      (fun ω => (F r ω).1) (fun ω i => (F r ω).2.1 i) (fun ω i => (G r ω).2.1 i)
      (fun ω i => (F r ω).2.2 i) (fun ω i => (G r ω).2.2 i)
      (fun i => (measurable_pi_apply i).comp (hF r).snd.fst)
      (fun i => (measurable_pi_apply i).comp (hG r).snd.fst)
      (fun i => (measurable_pi_apply i).comp (hF r).snd.snd)
      (fun i => (measurable_pi_apply i).comp (hG r).snd.snd)
      hε.le hLeftOriginal (hRight r)
    have hTargetBoth := integrable_anchored_endpoint_distance_and_integral_le
      (fun ω => (F₀ ω).1) (fun ω i => (F₀ ω).2.1 i) (fun ω i => (G₀ ω).2.1 i)
      (fun ω i => (F₀ ω).2.2 i) (fun ω i => (G₀ ω).2.2 i)
      (fun i => (measurable_pi_apply i).comp hF₀.snd.fst)
      (fun i => (measurable_pi_apply i).comp hG₀.snd.fst)
      (fun i => (measurable_pi_apply i).comp hF₀.snd.snd)
      (fun i => (measurable_pi_apply i).comp hG₀.snd.snd)
      hε.le (fun i => hTarget p a b _ hProjL i (hLeftOriginal i))
      (fun i => hTarget q c d _ hProjR i (hRightOriginal i))
    exact ⟨G, G₀, hWeak, fun r => (hSource r).1, hTargetBoth.1,
      Eventually.of_forall fun r => (hSource r).2.trans hεdelta,
      hTargetBoth.2.trans hεdelta⟩
  intro f
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hFull.tendsto) f
  change Tendsto (fun r => ∫ z, f z ∂P.law.map (F r)) atTop (𝓝 (∫ z, f z ∂μ₀.map F₀)) at h
  simp_rw [integral_map (hF _).aemeasurable f.continuous.aestronglyMeasurable] at h
  rwa [hF₀law] at h

end

end SineBetaTailTriviality

end
