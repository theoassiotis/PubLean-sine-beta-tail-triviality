module

public import SineBetaMom.PhaseEntranceStopped
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

/-- Both phases are in the sine monotonicity band at every rational time
up to the cut. On continuous paths this is equivalent to all such times. -/
def phaseEntrancePastNear (P : PhaseModel) (phase : ℝ → ℝ → P.Sample → ℝ)
    (spectral b : ℝ) : Set P.Sample :=
  ⋂ q : {q : ℚ // (q : ℝ) ≤ b}, phaseEntranceNear P phase spectral (q.val : ℝ)

theorem measurableSet_phaseEntrancePastNear {P : PhaseModel} (hNoise : IsBrownianNoise P)
    {β δ spectral b : ℝ} {phase : ℝ → ℝ → P.Sample → ℝ} (hP : SolvesPhaseSDE P β δ)
    (hQ : SolvesPhaseSDE (phaseWithSameNoise P phase) β δ) :
    MeasurableSet (phaseEntrancePastNear P phase spectral b) :=
  MeasurableSet.iInter fun q => noisePast_le_space hNoise (q.val : ℝ) _
    (measurableSet_phaseEntranceNear hP hQ)

private theorem near_of_pastNear {P : PhaseModel} {phase : ℝ → ℝ → P.Sample → ℝ}
    {spectral b t : ℝ} {ω : P.Sample} (hp : Continuous (fun s => P.phase spectral s ω))
    (hq : Continuous (fun s => phase spectral s ω))
    (hω : ω ∈ phaseEntrancePastNear P phase spectral b) (ht : t ≤ b) :
    ω ∈ phaseEntranceNear P phase spectral t := by
  obtain ⟨u, _, hLt, hConv⟩ := Real.exists_seq_rat_strictMono_tendsto t
  have hBand : IsClosed phaseEntranceBand := isClosed_Icc
  have hAll (n : ℕ) : ω ∈ phaseEntranceNear P phase spectral (u n : ℝ) :=
    mem_iInter.mp hω ⟨u n, (hLt n).le.trans ht⟩
  exact ⟨hBand.mem_of_tendsto (hp.continuousAt.tendsto.comp hConv)
      (Eventually.of_forall fun n => (hAll n).1),
    hBand.mem_of_tendsto (hq.continuousAt.tendsto.comp hConv)
      (Eventually.of_forall fun n => (hAll n).2)⟩

/-- The two values at a cut agree almost surely on the event that both
phases already lie in the monotonicity band all the way to the entrance.
The bounded initial events eventually occur almost surely along a
sequence tending to negative infinity. -/
theorem ae_phaseDifference_eq_zero_of_pastNear {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P) {β δ spectral b : ℝ} (hδ : 0 ≤ δ)
    {phase : ℝ → ℝ → P.Sample → ℝ} (hP : SolvesPhaseSDE P β δ)
    (hQ : SolvesPhaseSDE (phaseWithSameNoise P phase) β δ) :
    ∀ᵐ ω ∂P.law, ω ∈ phaseEntrancePastNear P phase spectral b →
      phaseDifference P phase spectral b ω = 0 := by
  classical
  let D := phaseDifference P phase spectral
  let G := phaseEntrancePastNear P phase spectral b
  have hG : MeasurableSet G := measurableSet_phaseEntrancePastNear hNoise hP hQ
  have hMeasD : Measurable (D b) :=
    (measurable_phaseDifference hP hQ).mono (noisePast_le_space hNoise b) le_rfl
  let T := G.indicator (fun ω => ENNReal.ofReal |D b ω|)
  have hT : Measurable T := ((continuous_abs.measurable.comp hMeasD).ennreal_ofReal).indicator hG
  have hBound (η : ℝ) (hη : 0 < η) : (∫⁻ ω, T ω ∂P.law) ≤ ENNReal.ofReal η := by
    let a (n : ℕ) : ℝ := b - (n : ℝ)
    have hAb (n : ℕ) : a n ≤ b := sub_le_self _ (Nat.cast_nonneg _)
    have hAentrance : Tendsto a atTop atBot := by
      apply tendsto_atBot.mpr
      intro z
      have h := (tendsto_atTop.mp (tendsto_natCast_atTop_atTop (R := ℝ))) (b-z)
      exact h.mono fun n hn => by dsimp [a]; linarith
    let A (n : ℕ) := {ω | |D (a n) ω| ≤ η}
    have hA (n : ℕ) : @MeasurableSet _ (noisePast P (a n)) (A n) :=
      measurableSet_le (continuous_abs.measurable.comp (measurable_phaseDifference hP hQ)) measurable_const
    have hAm (n : ℕ) : MeasurableSet (A n) := noisePast_le_space hNoise (a n) _ (hA n)
    let U (n : ℕ) := (A n ∩ G).indicator (fun ω => ENNReal.ofReal |D b ω|)
    have hU (n : ℕ) : Measurable (U n) :=
      ((continuous_abs.measurable.comp hMeasD).ennreal_ofReal).indicator ((hAm n).inter hG)
    have hFinite (n : ℕ) : (∫⁻ ω, U n ω ∂P.law) ≤ ENNReal.ofReal η := by
      obtain ⟨hInt, hLe⟩ := integral_phaseDifference_abs_le_of_near hNoise hδ (hAb n) hη.le hP hQ
        (hA n) hG (fun _ h => h) (by
          filter_upwards [(hP spectral).2.1, (hQ spectral).2.1] with ω hp hq hω t ht
          exact near_of_pastNear hp.1 hq.1 hω ht.2)
      rw [show (∫⁻ ω, U n ω ∂P.law) =
          ∫⁻ ω in A n ∩ G, ENNReal.ofReal |D b ω| ∂P.law from
            lintegral_indicator ((hAm n).inter hG) (fun ω => ENNReal.ofReal |D b ω|),
        ← ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun _ => abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hLe
    have hAE : ∀ᵐ ω ∂P.law, liminf (fun n => U n ω) atTop = T ω := by
      filter_upwards [(hP spectral).2.1, (hQ spectral).2.1] with ω hp hq
      have hDlim : Tendsto (fun t => D t ω) atBot (𝓝 0) := by
        simpa only [D, phaseDifference, phaseWithSameNoise, sub_zero] using hp.2.sub hq.2
      have he := (continuous_abs.continuousAt.tendsto.comp (hDlim.comp hAentrance)).eventually_lt_const
        (show |(0:ℝ)| < η by simpa only [abs_zero])
      have heq : (fun n => U n ω) =ᶠ[atTop] fun _ => T ω := by
        filter_upwards [he] with n hn
        have hMem : ω ∈ A n := hn.le
        by_cases hω : ω ∈ G <;> simp [U, T, hω, hMem]
      rw [liminf_congr heq, liminf_const]
    calc
      _ = ∫⁻ ω, liminf (fun n => U n ω) atTop ∂P.law := lintegral_congr_ae (hAE.mono fun _ h => h.symm)
      _ ≤ liminf (fun n => ∫⁻ ω, U n ω ∂P.law) atTop := lintegral_liminf_le hU
      _ ≤ ENNReal.ofReal η := by
        refine liminf_le_of_le (by isBoundedDefault) ?_
        intro x hx
        obtain ⟨n,hn⟩ := hx.exists
        exact hn.trans (hFinite n)
  have hZero : (∫⁻ ω, T ω ∂P.law) = 0 := by
    apply nonpos_iff_eq_zero.mp
    apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    simpa only [zero_add, ENNReal.ofReal_coe_nnreal] using hBound (ε : ℝ) hε
  have hAE := (lintegral_eq_zero_iff hT).mp hZero
  filter_upwards [hAE] with ω hω hGω
  have hg : ω ∈ G := hGω
  have hw : ENNReal.ofReal |D b ω| = 0 := by
    change G.indicator (fun ξ => ENNReal.ofReal |D b ξ|) ω = 0 at hω
    rw [Set.indicator_of_mem hg] at hω
    exact hω
  exact abs_nonpos_iff.mp (ENNReal.ofReal_eq_zero.mp hw)

/-- Same-driver uniqueness at a fixed time for two solutions satisfying the
raw left-sum contract and the almost-sure entrance at negative infinity.
The comparison covers zero tilt and every positive inverse temperature. -/
theorem ae_phaseDifference_eq_zero_at_time {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P) {β δ spectral b : ℝ} (hδ : 0 ≤ δ)
    {phase : ℝ → ℝ → P.Sample → ℝ} (hP : SolvesPhaseSDE P β δ)
    (hQ : SolvesPhaseSDE (phaseWithSameNoise P phase) β δ) :
    ∀ᵐ ω ∂P.law, phaseDifference P phase spectral b ω = 0 := by
  let a (n : ℕ) : ℝ := b - (n : ℝ)
  have hLe (n : ℕ) : a n ≤ b := sub_le_self _ (Nat.cast_nonneg _)
  have hSteps : ∀ᵐ ω ∂P.law, ∀ n : ℕ, ω ∈ phaseEntrancePastNear P phase spectral (a n) →
      phaseDifference P phase spectral b ω = 0 := by
    apply ae_all_iff.mpr
    intro n
    filter_upwards [ae_phaseDifference_eq_zero_of_pastNear (spectral := spectral) (b := a n)
      hNoise hδ hP hQ, ae_phaseDifference_eq_zero_on_start_eq_zero (spectral := spectral) hNoise
      (hLe n) hP hQ] with ω hCut hAbsorb hω
    exact hAbsorb (hCut hω)
  filter_upwards [(hP spectral).2.1, (hQ spectral).2.1, hSteps] with ω hp hq hStep
  have hπ : 0 < Real.pi / 2 := by positivity
  have hNbhd : Icc (-(Real.pi/2)) (Real.pi/2) ∈ 𝓝 (0:ℝ) :=
    mem_of_superset (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hπ,hπ⟩) Ioo_subset_Icc_self
  have hPnear : ∀ᶠ t in atBot, P.phase spectral t ω ∈ phaseEntranceBand := hp.2 hNbhd
  have hQnear : ∀ᶠ t in atBot, phase spectral t ω ∈ phaseEntranceBand := hq.2 hNbhd
  obtain ⟨c,hc⟩ := eventually_atBot.mp (hPnear.and hQnear)
  obtain ⟨n,hn⟩ := exists_nat_gt (b-c)
  have hA : a n ≤ c := by dsimp [a]; linarith
  apply hStep n
  apply mem_iInter.mpr
  intro q
  exact hc _ (q.property.trans hA)

/-- For each fixed spectral parameter the two continuous phase paths agree
simultaneously for all times. -/
theorem ae_phase_eq_of_same_noise_entrance {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P) {β δ : ℝ} (hδ : 0 ≤ δ)
    {phase : ℝ → ℝ → P.Sample → ℝ} (hP : SolvesPhaseSDE P β δ)
    (hQ : SolvesPhaseSDE (phaseWithSameNoise P phase) β δ) (spectral : ℝ) :
    ∀ᵐ ω ∂P.law, ∀ t : ℝ, P.phase spectral t ω = phase spectral t ω := by
  have hRational : ∀ᵐ ω ∂P.law, ∀ q : ℚ, P.phase spectral (q : ℝ) ω = phase spectral (q : ℝ) ω :=
    ae_all_iff.mpr fun q => (ae_phaseDifference_eq_zero_at_time (spectral := spectral) (b := (q : ℝ))
      hNoise hδ hP hQ).mono fun _ h => sub_eq_zero.mp h
  filter_upwards [(hP spectral).2.1, (hQ spectral).2.1, hRational] with ω hp hq hRat t
  exact Rat.denseRange_cast.induction_on t (isClosed_eq hp.1 hq.1) hRat

end SineBetaMom

end
