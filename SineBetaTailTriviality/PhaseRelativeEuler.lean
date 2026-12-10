module

public import SineBetaTailTriviality.PhaseRelativeStep
public import SineBetaTailTriviality.PhaseEntranceMoment
public import SineBetaTailTriviality.PhaseEulerApproximation
public import SineBetaTailTriviality.PhaseEulerL1
public import SineBetaTailTriviality.PhaseRotationLaw
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace SineBetaTailTriviality

open SineBetaMom

noncomputable section

/-- The relative phase Euler grid with exact clock increments and the actual
rotated Brownian increments. The initial value may be any past-measurable mark. -/
def sinePhaseRelativeEuler {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hN : IsBrownianNoise P) {β : ℝ} (hS : SolvesPhaseSDE P β 0)
    (r y : ℝ) {a b : ℝ} (hab : a ≤ b) (n : ℕ)
    (U : P.Sample → ℝ) : ℕ → P.Sample → ℝ
  | 0 => U
  | i+1 =>
    let t := phaseEulerUniformGrid a b n
    let hStep : t i ≤ t (i+1) := monotone_phaseEulerUniformGrid hab n (Nat.le_succ i)
    let d := y*(Real.exp (β*t (i+1)/4)-Real.exp (β*t i/4))
    fun ω => phaseEulerL1Step d (sinePhaseRelativeEuler hN hS r y hab n U i ω)
      (sinePhaseRotatedIncrement hN hS r hStep ω)

theorem measurable_sinePhaseRelativeEuler_past {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hN : IsBrownianNoise P)
    {β : ℝ} (hS : SolvesPhaseSDE P β 0) (r y : ℝ) {a b : ℝ} (hab : a ≤ b)
    (n : ℕ) {U : P.Sample → ℝ} (hU : @Measurable _ _ (noisePast P a) _ U) (i : ℕ) :
    @Measurable _ _ (noisePast P (phaseEulerUniformGrid a b n i)) _
      (sinePhaseRelativeEuler hN hS r y hab n U i) := by
  induction i with
  | zero => rw [phaseEulerUniformGrid_zero]; exact hU
  | succ i ih =>
    let t := phaseEulerUniformGrid a b n
    have hi : t i ≤ t (i+1) := monotone_phaseEulerUniformGrid hab n (Nat.le_succ i)
    have hPast := ih.mono (monotone_noisePast P hi) le_rfl
    have hQ := measurable_sinePhaseRotatedIncrement_past hN hS r hi
    change @Measurable P.Sample ℝ (noisePast P (t (i+1))) _ (fun ω =>
      phaseEulerL1Step (y*(Real.exp (β*t (i+1)/4)-Real.exp (β*t i/4)))
        (sinePhaseRelativeEuler hN hS r y hab n U i ω) (sinePhaseRotatedIncrement hN hS r hi ω))
    unfold phaseEulerL1Step
    exact ((hPast.add_const _).add (((Real.continuous_cos.measurable.comp hPast).sub_const 1).mul
      hQ.fst)).add ((Real.continuous_sin.measurable.comp hPast).mul hQ.snd)

private theorem relativeEuler_error_succ {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hN : IsBrownianNoise P) {β : ℝ} (hS : SolvesPhaseSDE P β 0) (r y : ℝ)
    {a b : ℝ} (hab : a ≤ b) (n : ℕ) (U : P.Sample → ℝ) (i : ℕ) :
    let t := phaseEulerUniformGrid a b n
    let E := sinePhaseRelativeEuler hN hS r y hab n U
    let X := sinePhaseRelative P r y
    let ht : t i ≤ t (i+1) := monotone_phaseEulerUniformGrid hab n (Nat.le_succ i)
    X (t (i+1)) - E (i+1) =
      (X (t i) - E i) + sinePhaseRelativeFrozenError hN hS r y ht (E i) := by
  intro t E X ht
  funext ω
  simp only [Pi.add_apply, Pi.sub_apply, E, sinePhaseRelativeEuler,
    sinePhaseRelativeFrozenError, sinePhaseCenteredIncrement, X, sinePhaseRelative,
    phaseEulerL1Step]
  ring

/-- The actual phase and a grid started from its own value approach one
another in L², with a deterministic bound uniform in the anchor. -/
theorem sinePhaseRelativeEuler_error_sq_le_envelope {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hN : IsBrownianNoise P) {β : ℝ} (hβ : 0 < β) (hS : SolvesPhaseSDE P β 0) (r y : ℝ)
    {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 0) {n : ℕ} (hn : 0 < n)
    (hShort : (b-a)/(n:ℝ) ≤ 1) :
    let E := sinePhaseRelativeEuler hN hS r y hab n (sinePhaseRelative P r y a) n
    let G := sinePhaseRelative P r y b - E
    let C := 32 + 2*(|y| * (β/4))^2
    MemLp G 2 P.law ∧ (∫ ω, (G ω)^2 ∂P.law) ≤ eulerVarianceEnvelope C (b-a) n := by
  intro E G C
  let t := phaseEulerUniformGrid a b n
  let Z := sinePhaseRelativeEuler hN hS r y hab n (sinePhaseRelative P r y a)
  let err (i : ℕ) := sinePhaseRelative P r y (t i) - Z i
  let σ (i : ℕ) := ∫ ω, (err i ω)^2 ∂P.law
  have hZ (i : ℕ) : @Measurable _ _ (noisePast P (t i)) _ (Z i) :=
    measurable_sinePhaseRelativeEuler_past hN hS r y hab n
      (measurable_sinePhaseRelative_past hS r y a) i
  have hErr (i : ℕ) : @Measurable _ _ (noisePast P (t i)) _ (err i) :=
    (measurable_sinePhaseRelative_past hS r y (t i)).sub (hZ i)
  have h0 : err 0 = 0 := by
    funext ω
    simp [err, t, Z, sinePhaseRelativeEuler]
  have hLocal (i : ℕ) (hi : i < n) (hOld : MemLp (err i) 2 P.law) :
      MemLp (err (i+1)) 2 P.law ∧
      σ (i+1) ≤ (1+4*(t (i+1)-t i))*σ i + 4*C*(t (i+1)-t i)^2 := by
    have ht : t i ≤ t (i+1) := monotone_phaseEulerUniformGrid hab n (Nat.le_succ i)
    have htb : t (i+1) ≤ 0 :=
      (phaseEulerUniformGrid_mem_Icc hab hn hi).2.trans hb
    have hts : t (i+1)-t i ≤ 1 := by simpa only [t, phaseEulerUniformGrid_step] using hShort
    let R := sinePhaseRelativeFrozenError hN hS r y ht (Z i)
    obtain ⟨hR, hRSq, hCenter⟩ := sinePhaseRelativeFrozenError_control hN hβ hS ht htb hts (hZ i) hOld
    have hRec : err (i+1) = err i + R :=
      relativeEuler_error_succ hN hS r y hab n (sinePhaseRelative P r y a) i
    refine ⟨hRec ▸ hOld.add hR, ?_⟩
    have hExpand : (fun ω => (err (i+1) ω)^2) =
        fun ω => ((err i ω)^2 + 2*(err i ω * R ω)) + (R ω)^2 := by
      funext ω
      rw [hRec, Pi.add_apply]
      ring
    have hInt : Integrable (fun ω => 2*(err i ω * R ω)) P.law := (hOld.integrable_mul hR).const_mul 2
    have hSum : Integrable (fun ω => (err i ω)^2 + 2*(err i ω * R ω)) P.law :=
      hOld.integrable_sq.add hInt
    have hCenter' : (∫ ω, err i ω * R ω ∂P.law) = 0 := hCenter (err i) (hErr i) hOld
    change (∫ ω, (err (i+1) ω)^2 ∂P.law) ≤ _
    rw [hExpand, integral_add hSum hR.integrable_sq, integral_add hOld.integrable_sq hInt,
      integral_const_mul, hCenter', mul_zero, add_zero]
    change σ i + (∫ ω, (R ω)^2 ∂P.law) ≤ _
    calc
      _ ≤ σ i + (4*(t (i+1)-t i)*σ i + 4*C*(t (i+1)-t i)^2) := add_le_add_right hRSq _
      _ = _ := by ring
  have hAll (i : ℕ) (hi : i ≤ n) : MemLp (err i) 2 P.law := by
    induction i with
    | zero => rw [h0]; exact MemLp.zero
    | succ i ih => exact (hLocal i hi (ih (Nat.le_of_succ_le hi))).1
  have hσ0 : σ 0 ≤ 0 := by simp [σ, h0]
  have hBound := eulerVariance_terminal_le_envelope_of_grid_steps
    (show 0 ≤ C by dsimp [C]; positivity) hab hσ0 n
    (fun i hi => (hLocal i hi (hAll i hi.le)).2)
  have hErrEnd : err n = G := by
    simp only [err, t, phaseEulerUniformGrid_last a b hn, G, E, Z]
  rw [← hErrEnd]
  exact ⟨hAll n le_rfl, hBound⟩

private theorem lintegral_abs_le_of_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : MemLp f 2 μ)
    {C : ℝ} (hSq : (∫ ω, (f ω)^2 ∂μ) ≤ C) :
    (∫⁻ ω, ENNReal.ofReal |f ω| ∂μ) ≤ ENNReal.ofReal (Real.sqrt C) := by
  have hI : Integrable (fun ω => |f ω|) μ := (hf.integrable (by norm_num)).abs
  have hISq : Integrable (fun ω => |f ω|^2) μ := by simpa only [sq_abs] using hf.integrable_sq
  have hCS := sq_integral_le_mass_mul_integral_sq hI hISq
  simp only [probReal_univ, one_mul, sq_abs] at hCS
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ => abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  apply (Real.le_sqrt (integral_nonneg fun _ => abs_nonneg _)
    ((integral_nonneg fun _ => sq_nonneg _).trans hSq)).mpr
  exact hCS.trans hSq

/-- The approximation starting at zero: a same-start L² error plus the
uniform L¹ entrance error propagated by the fresh Gaussian grid. -/
theorem lintegral_sinePhaseRelative_euler_zero_error_le {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hN : IsBrownianNoise P) {β : ℝ}
    (hβ : 0 < β) (hS : SolvesPhaseSDE P β 0) (r y : ℝ)
    {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 0) {n : ℕ} (hn : 0 < n)
    (hShort : (b-a)/(n:ℝ) ≤ 1) :
    let Z := sinePhaseRelativeEuler hN hS r y hab n (fun _ => 0) n
    let C := 32 + 2*(|y| * (β/4))^2
    let h := (b-a)/(n:ℝ)
    (∫⁻ ω, ENNReal.ofReal |sinePhaseRelative P r y b ω-Z ω| ∂P.law) ≤
      ENNReal.ofReal (Real.sqrt (eulerVarianceEnvelope C (b-a) n)) +
        ENNReal.ofReal ((1+6*h^2)^n) * ENNReal.ofReal (|y| * Real.exp (β*a/4)) := by
  intro Z C h
  let t := phaseEulerUniformGrid a b n
  let U := sinePhaseRelative P r y a
  let X := sinePhaseRelativeEuler hN hS r y hab n U
  let Y := sinePhaseRelativeEuler hN hS r y hab n (fun _ => 0)
  let Pairs (i : ℕ) (ω : P.Sample) := (X i ω,Y i ω)
  let hStep (i : ℕ) : t i ≤ t (i+1) := monotone_phaseEulerUniformGrid hab n (Nat.le_succ i)
  let D (i : ℕ) := sinePhaseRotatedIncrement hN hS r (hStep i)
  let d (i : ℕ) := y*(Real.exp (β*t (i+1)/4)-Real.exp (β*t i/4))
  have hXm (i : ℕ) : @Measurable _ _ (noisePast P (t i)) _ (X i) :=
    measurable_sinePhaseRelativeEuler_past hN hS r y hab n
      (measurable_sinePhaseRelative_past hS r y a) i
  have hYm (i : ℕ) : @Measurable _ _ (noisePast P (t i)) _ (Y i) :=
    measurable_sinePhaseRelativeEuler_past hN hS r y hab n measurable_const i
  have hPairs (i : ℕ) : @Measurable _ _ (noisePast P (t i)) _ (Pairs i) :=
    (hXm i).prodMk (hYm i)
  have hD (i : ℕ) : @Measurable _ _ (noisePast P (t (i+1))) _ (D i) :=
    measurable_sinePhaseRotatedIncrement_past hN hS r (hStep i)
  have hFresh (i : ℕ) : P.law.map (fun ω => (Pairs i ω,D i ω)) = (P.law.map (Pairs i)).prod
      (phaseEulerGaussianLaw (Real.toNNReal h)) := by
    have hLaw := (hasLaw_sinePhaseRotatedIncrement_marked hN hS r (hStep i) (hPairs i)).map_eq
    simpa only [D, phaseEulerGaussianLaw, h, t, phaseEulerUniformGrid_step] using hLaw
  have hPairStep (i : ℕ) : Pairs (i+1) =ᵐ[P.law]
      (fun ω => phaseEulerL1PairStep (d i) (Pairs i ω, D i ω)) := ae_of_all _ fun _ => rfl
  have hIter := lintegral_phaseEulerL1_iterate P.law (fun _ => Real.toNNReal h) d Pairs D
      (fun i => (hPairs i).mono (noisePast_le_space hN _) le_rfl)
      (fun i => (hD i).mono (noisePast_le_space hN _) le_rfl) hFresh hPairStep n
  have hh : 0 ≤ h := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg _)
  have hInit := lintegral_sinePhaseRelative_abs_le hN hβ hS r y a
  have hIter' : (∫⁻ ω, ENNReal.ofReal |X n ω-Y n ω| ∂P.law) ≤
      ENNReal.ofReal ((1+6*h^2)^n) * ENNReal.ofReal (|y| * Real.exp (β*a/4)) := by
    simp only [Real.coe_toNNReal _ hh, Finset.prod_const, Finset.card_range,
      ← ENNReal.ofReal_pow (show 0 ≤ 1+6*h^2 by positivity), Pairs] at hIter
    refine hIter.trans (mul_le_mul_of_nonneg_left ?_ bot_le)
    simpa only [X, Y, U, sinePhaseRelativeEuler, sinePhaseRelative, sub_zero] using hInit
  obtain ⟨hSError, hSErrorSq⟩ := sinePhaseRelativeEuler_error_sq_le_envelope hN hβ hS r y hab hb hn hShort
  have hSame := lintegral_abs_le_of_integral_sq hSError hSErrorSq
  have hM' : AEMeasurable (fun ω => ENNReal.ofReal |sinePhaseRelative P r y b ω-X n ω|) P.law :=
    (hSError.aestronglyMeasurable.norm.aemeasurable.ennreal_ofReal)
  refine (lintegral_mono (g := fun ω => ENNReal.ofReal |sinePhaseRelative P r y b ω-X n ω| +
    ENNReal.ofReal |X n ω-Y n ω|) (fun ω => ?_)).trans ?_
  · change ENNReal.ofReal |sinePhaseRelative P r y b ω-Y n ω| ≤
      ENNReal.ofReal |sinePhaseRelative P r y b ω-X n ω| + ENNReal.ofReal |X n ω-Y n ω|
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    exact abs_sub_le _ _ _
  · rw [lintegral_add_left' (f := fun ω => ENNReal.ofReal |sinePhaseRelative P r y b ω-X n ω|) hM']
    exact add_le_add hSame hIter'

/-- Zero-start grids are uniformly close in expected absolute endpoint error
for any finite family of spectral offsets. The same start and rank work for
all anchors. -/
theorem exists_relativeEuler_zero_grid_error_le {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hN : IsBrownianNoise P) {β : ℝ} (hβ : 0 < β) (hS : SolvesPhaseSDE P β 0)
    {ι : Type*} [Finite ι] (offset : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (a : ℝ) (ha : a ≤ 0) (n : ℕ), 0 < n ∧ ∀ (r : ℝ) (i : ι),
      (∫⁻ ω, ENNReal.ofReal |sinePhaseRelative P r (offset i) 0 ω -
        sinePhaseRelativeEuler hN hS r (offset i) ha n (fun _ => 0) n ω| ∂P.law) ≤ ENNReal.ofReal ε := by
  let C (i : ι) := 32 + 2*(|offset i| * (β/4))^2
  have hExp : Tendsto (fun a : ℝ => Real.exp (β*a/4)) atBot (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    apply ((tendsto_div_const_atBot_of_pos (show 0 < (4:ℝ) by norm_num)).2 _)
    exact (tendsto_const_mul_atBot_of_pos hβ).2 tendsto_id
  have hEntrance : ∀ᶠ a : ℝ in atBot, ∀ i : ι, |offset i| * Real.exp (β*a/4) ≤ ε/4 := by
    apply eventually_all.mpr
    intro i
    have hL : Tendsto (fun a => |offset i| * Real.exp (β*a/4)) atBot (𝓝 0) := by
      simpa only [mul_zero] using hExp.const_mul |offset i|
    exact hL.eventually_le_const (by positivity)
  obtain ⟨a, ha, hA⟩ := ((eventually_le_atBot 0).and hEntrance).exists
  let T := 0-a
  have hWidth : Tendsto (fun n : ℕ => T/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hMesh : ∀ᶠ n : ℕ in atTop, ∀ i : ι, Real.sqrt (eulerVarianceEnvelope (C i) T n) ≤ ε/2 := by
    apply eventually_all.mpr
    intro i
    have hT : Tendsto (fun n => Real.sqrt (eulerVarianceEnvelope (C i) T n)) atTop (𝓝 0) := by
      simpa only [Real.sqrt_zero, Function.comp_def, T] using Real.continuous_sqrt.continuousAt.tendsto.comp
        (tendsto_eulerVarianceEnvelope (show 0 ≤ C i by dsimp [C]; positivity)
          (sub_nonneg.mpr ha))
    exact hT.eventually_le_const (by positivity)
  have hFactor := (tendsto_phaseEulerL1Factor T).eventually_le_const (by norm_num : (1:ℝ) < 2)
  obtain ⟨n, hn, hnWidth, hnMesh, hnFactor⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((hWidth.eventually_le_const (by norm_num : (0:ℝ) < 1)).and (hMesh.and hFactor))).exists
  refine ⟨a, ha, n, hn, ?_⟩
  intro r i
  have hBound := lintegral_sinePhaseRelative_euler_zero_error_le hN hβ hS r (offset i) ha le_rfl hn hnWidth
  refine hBound.trans ?_
  change ENNReal.ofReal (Real.sqrt (eulerVarianceEnvelope (C i) T n)) +
    ENNReal.ofReal ((1+6*(T/(n:ℝ))^2)^n) * ENNReal.ofReal (|offset i| * Real.exp (β*a/4)) ≤ _
  have hNonneg : 0 ≤ (1+6*(T/(n:ℝ))^2)^n := by positivity
  rw [← ENNReal.ofReal_mul hNonneg, ← ENNReal.ofReal_add (Real.sqrt_nonneg _)
    (mul_nonneg hNonneg (by positivity))]
  apply ENNReal.ofReal_le_ofReal
  have hProd : (1+6*(T/(n:ℝ))^2)^n * (|offset i| * Real.exp (β*a/4)) ≤ 2*(ε/4) :=
    mul_le_mul hnFactor (hA i) (by positivity) (by norm_num)
  linarith [hnMesh i]

/-- Evaluating the deterministic fold on exact rotated driver increments
gives the native zero-start grid. -/
theorem sinePhaseRelativeEuler_zero_eq_fold {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hN : IsBrownianNoise P) {β : ℝ} (hS : SolvesPhaseSDE P β 0) (r y : ℝ)
    {a b : ℝ} (hab : a ≤ b) (n : ℕ) (ω : P.Sample) :
    sinePhaseRelativeEuler hN hS r y hab n (fun _ => 0) n ω =
      phaseEulerDeterministicUniformTerminal β y a b (fun i : Fin n =>
        sinePhaseRotatedIncrement hN hS r
          (monotone_phaseEulerUniformGrid hab n (Nat.le_succ i.val)) ω) := by
  unfold phaseEulerDeterministicUniformTerminal phaseEulerDeterministicTerminal
  symm
  refine phaseEulerDeterministicFold_eq_of_steps 0 _ _
    (X := fun i => sinePhaseRelativeEuler hN hS r y hab n (fun _ => 0) i ω) rfl ?_
  intro i
  simp only [sinePhaseRelativeEuler, phaseEulerSpectral]
  congr 2
  ring


end

end SineBetaTailTriviality

end
