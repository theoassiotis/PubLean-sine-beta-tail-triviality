module

public import SineBetaMom.PhaseEntranceOrder
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

private theorem integral_weighted_phaseDifference_increment_le {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P) {β δ spectral u v ε : ℝ}
    (hδ : 0 ≤ δ) (huv : u ≤ v)
    {phase : ℝ → ℝ → P.Sample → ℝ} (hP : SolvesPhaseSDE P β δ)
    (hQ : SolvesPhaseSDE (phaseWithSameNoise P phase) β δ)
    {W : P.Sample → ℝ} (hW : @Measurable _ _ (noisePast P u) _ W)
    (hWbound : ∀ ω, |W ω| ≤ 1)
    (hSign : ∀ᵐ ω ∂P.law, 0 ≤ W ω * phaseSineDifference P phase spectral u ω)
    (hUniform : ∀ t ∈ Icc u v,
      (∫ ω, |phaseSineDifference P phase spectral t ω -
        phaseSineDifference P phase spectral u ω| ∂P.law) ≤ ε) :
    (∫ ω, W ω * (phaseDifference P phase spectral v ω -
      phaseDifference P phase spectral u ω) ∂P.law) ≤ δ * (v-u) * ε := by
  let S := phaseSineDifference P phase spectral
  have hMeasW := hW.mono (noisePast_le_space hNoise u) le_rfl
  have hMeasS (t : ℝ) : Measurable (S t) :=
    (measurable_phaseSineDifference hP hQ).mono (noisePast_le_space hNoise t) le_rfl
  let g (t : ℝ) (ω : P.Sample) := W ω * S t ω
  have hBound (t : ℝ) (ω : P.Sample) : ‖g t ω‖ ≤ 2 := by
    change |W ω * S t ω| ≤ 2
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hWbound ω)).trans
      (abs_phaseSineDifference_le P phase spectral t ω)
  have hInt (t : ℝ) : Integrable (g t) P.law :=
    Integrable.of_bound (hMeasW.mul (hMeasS t)).aestronglyMeasurable 2 (Eventually.of_forall (hBound t))
  have hCont : Continuous fun t => ∫ ω, g t ω ∂P.law := by
    apply continuous_of_dominated (bound := fun _ => 2)
    · exact fun t => (hInt t).aestronglyMeasurable
    · exact fun t => Eventually.of_forall (hBound t)
    · exact integrable_const _
    · filter_upwards [(hP spectral).2.1, (hQ spectral).2.1] with ω p q
      exact continuous_const.mul ((Real.continuous_sin.comp p.1).sub (Real.continuous_sin.comp q.1))
  have hAtLeft : 0 ≤ ∫ ω, g u ω ∂P.law := integral_nonneg_of_ae hSign
  have hLower (t : ℝ) (ht : t ∈ Icc u v) : -ε ≤ ∫ ω, g t ω ∂P.law := by
    let E (ω : P.Sample) := |S t ω - S u ω|
    have hE : Integrable E P.law := by
      apply Integrable.of_bound (continuous_abs.measurable.comp ((hMeasS t).sub (hMeasS u))).aestronglyMeasurable 4
      exact Eventually.of_forall fun ω => by
        change |E ω| ≤ 4
        dsimp [E]
        rw [abs_abs]
        have hT : |S t ω| ≤ 2 := abs_phaseSineDifference_le P phase spectral t ω
        have hU : |S u ω| ≤ 2 := abs_phaseSineDifference_le P phase spectral u ω
        exact (abs_sub _ _).trans (by linarith only [hT, hU])
    have hPoint (ω : P.Sample) : g u ω - E ω ≤ g t ω := by
      have he : |W ω * (S t ω - S u ω)| ≤ E ω := by
        dsimp [E]
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (hWbound ω)
      dsimp [g]
      linarith only [he, neg_abs_le (W ω * (S t ω - S u ω)),
        mul_sub (W ω) (S t ω) (S u ω)]
    calc
      -ε ≤ (∫ ω, g u ω ∂P.law) - ∫ ω, E ω ∂P.law := by
        linarith only [hAtLeft, hUniform t ht]
      _ = (∫ ω, g u ω - E ω ∂P.law) := (integral_sub (hInt u) hE).symm
      _ ≤ _ := integral_mono ((hInt u).sub hE) (hInt t) hPoint
  have hIntTime := hCont.continuousOn.integrableOn_compact (μ := volume) (K := Icc u v) isCompact_Icc
  have hConst : IntegrableOn (fun _ : ℝ => -ε) (Icc u v) := integrableOn_const isCompact_Icc.measure_lt_top.ne
  have hTime := setIntegral_mono_on hConst hIntTime measurableSet_Icc hLower
  rw [setIntegral_const, measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr huv),
    smul_eq_mul] at hTime
  rw [integral_weighted_phaseDifference_increment_eq hNoise huv hP hQ hW hWbound]
  change -δ * (∫ t in Icc u v, ∫ ω, g t ω ∂P.law) ≤ _
  calc
    _ ≤ -δ * ((v-u) * -ε) := mul_le_mul_of_nonpos_left hTime (neg_nonpos.mpr hδ)
    _ = _ := by ring

private theorem nonneg_stopped_telescope (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i)
    (A : ℕ → Prop) [DecidablePred A] (hA : ∀ i j, i ≤ j → A j → A i) (n : ℕ) :
    0 ≤ f 0 + ∑ i ∈ Finset.range n, if A i then f (i+1) - f i else 0 := by
  induction n with
  | zero => simpa using hf 0
  | succ n ih =>
    rw [Finset.sum_range_succ]
    by_cases hn : A n
    · have hEq : (∑ i ∈ Finset.range n, if A i then f (i+1) - f i else 0) =
          ∑ i ∈ Finset.range n, (f (i+1) - f i) :=
        Finset.sum_congr rfl fun i hi => ite_eq_left (hA i n (Finset.mem_range.mp hi).le hn)
      rw [hEq, Finset.sum_range_sub, ite_eq_left hn]
      linarith only [hf (n+1)]
    · simpa only [ite_eq_right hn, add_zero] using ih

private noncomputable def entranceGrid (a b : ℝ) (n i : ℕ) : ℝ :=
  a + (i:ℝ) * ((b-a)/(n:ℝ))

private theorem monotone_entranceGrid {a b : ℝ} (hab : a ≤ b) (n : ℕ) :
    Monotone (entranceGrid a b n) := by
  intro i j hij
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij)
    (div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg n)))

private theorem entranceGrid_zero (a b : ℝ) (n : ℕ) : entranceGrid a b n 0 = a := by
  simp [entranceGrid]

private theorem entranceGrid_end (a b : ℝ) {n : ℕ} (hn : n ≠ 0) : entranceGrid a b n n = b := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  unfold entranceGrid
  rw [mul_div_cancel₀ _ hn']
  ring

private theorem entranceGrid_increment (a b : ℝ) (n i : ℕ) :
    entranceGrid a b n (i+1) - entranceGrid a b n i = (b-a)/(n:ℝ) := by
  unfold entranceGrid
  push_cast
  ring

/-- The interval on which the sine drift is order-preserving. -/
noncomputable def phaseEntranceBand : Set ℝ := Icc (-(Real.pi / 2)) (Real.pi / 2)

theorem measurableSet_phaseEntranceBand : MeasurableSet phaseEntranceBand := measurableSet_Icc

def phaseEntranceNear (P : PhaseModel) (phase : ℝ → ℝ → P.Sample → ℝ)
    (spectral t : ℝ) : Set P.Sample :=
  {ω | P.phase spectral t ω ∈ phaseEntranceBand ∧ phase spectral t ω ∈ phaseEntranceBand}

theorem measurableSet_phaseEntranceNear {P : PhaseModel} {β δ spectral t : ℝ}
    {phase : ℝ → ℝ → P.Sample → ℝ} (hP : SolvesPhaseSDE P β δ)
    (hQ : SolvesPhaseSDE (phaseWithSameNoise P phase) β δ) :
    @MeasurableSet _ (noisePast P t) (phaseEntranceNear P phase spectral t) :=
  (((hP spectral).1 t) measurableSet_phaseEntranceBand).inter
    (((hQ spectral).1 t) measurableSet_phaseEntranceBand)

/-- Before either phase leaves the monotonicity band, the expected absolute
difference is bounded by its bounded initial separation. The proof stops the
signed difference on deterministic grids and removes the mesh error in mean. -/
theorem integral_phaseDifference_abs_le_of_near {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P) {β δ spectral a b η : ℝ}
    (hδ : 0 ≤ δ) (hab : a ≤ b) (hη : 0 ≤ η)
    {phase : ℝ → ℝ → P.Sample → ℝ} (hP : SolvesPhaseSDE P β δ)
    (hQ : SolvesPhaseSDE (phaseWithSameNoise P phase) β δ)
    {A G : Set P.Sample} (hA : @MeasurableSet _ (noisePast P a) A) (hG : MeasurableSet G)
    (hStart : ∀ ω ∈ A, |phaseDifference P phase spectral a ω| ≤ η)
    (hNear : ∀ᵐ ω ∂P.law, ω ∈ G → ∀ t ∈ Icc a b, ω ∈ phaseEntranceNear P phase spectral t) :
    IntegrableOn (fun ω => |phaseDifference P phase spectral b ω|) (A ∩ G) P.law ∧
      (∫ ω in A ∩ G, |phaseDifference P phase spectral b ω| ∂P.law) ≤ η := by
  classical
  let D := phaseDifference P phase spectral
  let J := phaseInitialSign P phase spectral a
  let Near := phaseEntranceNear P phase spectral
  have hAm := noisePast_le_space hNoise a _ hA
  have hD (t : ℝ) : Measurable (D t) :=
    (measurable_phaseDifference hP hQ).mono (noisePast_le_space hNoise t) le_rfl
  have hDInt : Integrable (A.indicator (D a)) P.law := by
    apply Integrable.of_bound ((hD a).indicator hAm).aestronglyMeasurable η
    exact Eventually.of_forall fun ω => by
      by_cases h : ω ∈ A
      · simpa only [Set.indicator_of_mem h, Real.norm_eq_abs] using hStart ω h
      · simp [Set.indicator_of_notMem h, hη]
  have hStartInt : Integrable (A.indicator fun ω => |D a ω|) P.law :=
    hDInt.norm.congr <| Eventually.of_forall fun ω => by
      by_cases h : ω ∈ A <;> simp [h, Real.norm_eq_abs, Set.indicator]
  have hDIntB : Integrable (A.indicator (D b)) P.law := by
    have hi := (integrable_phaseDifference_increment (spectral := spectral) hNoise hab hP hQ).indicator hAm
    apply (hDInt.add hi).congr
    exact Eventually.of_forall fun ω => by
      by_cases h : ω ∈ A <;> simp [h, Set.indicator, D]
  have hEndInt : Integrable ((A ∩ G).indicator fun ω => |D b ω|) P.law :=
    (hDIntB.indicator hG).norm.congr <| Eventually.of_forall fun ω => by
      by_cases h : ω ∈ A <;> by_cases hg : ω ∈ G <;> simp [h, hg, Real.norm_eq_abs, Set.indicator]
  have hInitial : (∫ ω, A.indicator (fun ω => |D a ω|) ω ∂P.law) ≤ η := by
    calc
      _ ≤ ∫ _ : P.Sample, η ∂P.law :=
        integral_mono hStartInt (integrable_const _) fun ω => by
          by_cases hw : ω ∈ A
          · simpa only [Set.indicator_of_mem hw] using hStart ω hw
          · simpa only [Set.indicator_of_notMem hw] using hη
      _ = η := by simp
  refine ⟨(integrable_indicator_iff (hAm.inter hG)).mp hEndInt, ?_⟩
  rw [← integral_indicator (hAm.inter hG)]
  refine le_of_forall_pos_le_add fun r hr => ?_
  let ε := r / (1 + δ * (b-a))
  have hPos : 0 < 1 + δ * (b-a) := by positivity
  have hε : 0 < ε := div_pos hr hPos
  obtain ⟨κ, hκ, hmod⟩ := phaseSineDifference_mean_uniform (a := a) (b := b)
    (spectral := spectral) hNoise hP hQ hε
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 ((b-a)/κ))
  have hn' : (0:ℝ) < n := (le_max_left ..).trans_lt hn
  have hne : n ≠ 0 := by exact_mod_cast hn'.ne'
  have hMesh : (b-a)/(n:ℝ) < κ := by
    apply (div_lt_iff₀ hn').mpr
    have h := (div_lt_iff₀ hκ).mp ((le_max_right ..).trans_lt hn)
    simpa only [mul_comm] using h
  let τ := entranceGrid a b n
  have hτ : Monotone τ := monotone_entranceGrid hab n
  have hτ0 : τ 0 = a := entranceGrid_zero a b n
  have hτn : τ n = b := entranceGrid_end a b hne
  have hτin (i : ℕ) (hi : i ≤ n) : τ i ∈ Icc a b :=
    ⟨hτ0 ▸ hτ (Nat.zero_le i), hτn ▸ hτ hi⟩
  let B (i : ℕ) : Set P.Sample := {ω | ω ∈ A ∧ ∀ j ≤ i, ω ∈ Near (τ j)}
  have hBm (i : ℕ) : @MeasurableSet _ (noisePast P (τ i)) (B i) := by
    have hEq : B i = A ∩ ⋂ j : Fin (i+1), Near (τ j.val) := by
      ext ω
      simp only [B, mem_ofPred_eq, mem_inter_iff, mem_iInter]
      constructor
      · exact fun h => ⟨h.1, fun j => h.2 j.val (Nat.lt_succ_iff.mp j.isLt)⟩
      · exact fun h => ⟨h.1, fun j hj => h.2 ⟨j, Nat.lt_succ_of_le hj⟩⟩
    rw [hEq]
    have hac : a ≤ τ i := hτ0 ▸ hτ (Nat.zero_le i)
    apply (monotone_noisePast P hac _ hA).inter
    apply MeasurableSet.iInter
    intro j
    exact monotone_noisePast P (hτ (Nat.lt_succ_iff.mp j.isLt)) _
      (measurableSet_phaseEntranceNear hP hQ)
  let W (i : ℕ) := (B i).indicator J
  have hW (i : ℕ) : @Measurable _ _ (noisePast P (τ i)) _ (W i) := by
    have hac : a ≤ τ i := hτ0 ▸ hτ (Nat.zero_le i)
    exact ((measurable_phaseInitialSign hP hQ).mono (monotone_noisePast P hac) le_rfl).indicator (hBm i)
  have hWbound (i : ℕ) (ω : P.Sample) : |W i ω| ≤ 1 := by
    by_cases hw : ω ∈ B i
    · rw [show W i ω = J ω from Set.indicator_of_mem hw _]
      rcases phaseInitialSign_eq_one_or_neg_one P phase spectral a ω with h | h <;>
        simp [show J ω = _ from h]
    · simp [W, Set.indicator_of_notMem hw]
  let I (i : ℕ) (ω : P.Sample) := W i ω * (D (τ (i+1)) ω - D (τ i) ω)
  have hIntI (i : ℕ) : Integrable (I i) P.law :=
    (integrable_phaseDifference_increment hNoise (hτ (Nat.le_succ i)) hP hQ).bdd_mul
      (((hW i).mono (noisePast_le_space hNoise (τ i)) le_rfl).aestronglyMeasurable)
      (Eventually.of_forall (hWbound i))
  have hSign : ∀ᵐ ω ∂P.law, ∀ i : ℕ, i ≤ n → J ω * D (τ i) ω = |D (τ i) ω| := by
    apply ae_all_iff.mpr
    intro i
    by_cases hi : i ≤ n
    · exact (ae_phaseInitialSign_mul_difference_eq_abs hNoise (hτin i hi).1 hP hQ).mono
        fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hi h).elim
  have hIntBound (i : ℕ) (hi : i ∈ Finset.range n) :
      (∫ ω, I i ω ∂P.law) ≤ δ * (τ (i+1) - τ i) * ε := by
    have hi' := Finset.mem_range.mp hi
    have hi'' := Nat.succ_le_of_lt hi'
    refine integral_weighted_phaseDifference_increment_le hNoise hδ (hτ (Nat.le_succ i))
      hP hQ (hW i) (hWbound i) ?_ ?_
    · filter_upwards [hSign] with ω hs
      by_cases hw : ω ∈ B i
      · have hNearI : ω ∈ Near (τ i) := hw.2 i le_rfl
        rw [show W i ω = J ω from Set.indicator_of_mem hw _]
        have hJD := hs i hi'.le
        exact sign_mul_sineDifference_nonneg hNearI.1 hNearI.2
          (phaseInitialSign_eq_one_or_neg_one P phase spectral a ω)
          (hJD ▸ abs_nonneg _)
      · simp [W, Set.indicator_of_notMem hw]
    · intro t ht
      have ht' : t ∈ Icc a b := ⟨(hτin i hi'.le).1.trans ht.1, ht.2.trans (hτin (i+1) hi'').2⟩
      apply hmod _ (hτin i hi'.le) t ht'
      rw [abs_of_nonpos (sub_nonpos.mpr ht.1), neg_sub]
      exact (sub_le_sub_right ht.2 _).trans_lt (by rw [entranceGrid_increment]; exact hMesh)
  have hSumUpper : (∫ ω, ∑ i ∈ Finset.range n, I i ω ∂P.law) ≤ δ * (b-a) * ε := by
    rw [integral_finsetSum _ (fun i _ => hIntI i)]
    calc
      _ ≤ ∑ i ∈ Finset.range n, δ * (τ (i+1) - τ i) * ε :=
        Finset.sum_le_sum hIntBound
      _ = δ * (∑ i ∈ Finset.range n, (τ (i+1) - τ i)) * ε := by
        rw [Finset.mul_sum, Finset.sum_mul]
      _ = _ := by rw [Finset.sum_range_sub, hτn, hτ0]
  have hAE : ∀ᵐ ω ∂P.law,
      (A ∩ G).indicator (fun ω => |D b ω|) ω ≤
        A.indicator (fun ω => |D a ω|) ω + ∑ i ∈ Finset.range n, I i ω := by
    filter_upwards [hSign, hNear] with ω hs hGood
    let f (i : ℕ) := |D (τ i) ω|
    have hI (i : ℕ) (hi : i ∈ Finset.range n) :
        I i ω = if ω ∈ B i then f (i+1) - f i else 0 := by
      have hi' := Finset.mem_range.mp hi
      by_cases hw : ω ∈ B i
      · rw [ite_eq_left hw]
        change W i ω * (D (τ (i+1)) ω - D (τ i) ω) = _
        rw [show W i ω = J ω from Set.indicator_of_mem hw _, mul_sub,
          hs _ (Nat.succ_le_of_lt hi'), hs _ hi'.le]
      · simp [I, W, hw]
    have hFirst : f 0 = |D a ω| := by simp [f, hτ0]
    have hLast : f n = |D b ω| := by simp [f, hτn]
    by_cases hAω : ω ∈ A
    · rw [Set.indicator_of_mem hAω, Finset.sum_congr rfl hI, ← hFirst]
      by_cases hGω : ω ∈ G
      · rw [Set.indicator_of_mem (show ω ∈ A ∩ G from ⟨hAω,hGω⟩), ← hLast]
        have hFull : ∀ i ∈ Finset.range n, ω ∈ B i := by
          intro i hi
          refine ⟨hAω, fun j hj => hGood hGω _ (hτin j (hj.trans (Finset.mem_range.mp hi).le))⟩
        have hTel : (∑ i ∈ Finset.range n, if ω ∈ B i then f (i+1) - f i else 0) = f n - f 0 := by
          rw [Finset.sum_congr rfl (fun i hi => ite_eq_left (hFull i hi)), Finset.sum_range_sub]
        rw [hTel]
        linarith
      · rw [Set.indicator_of_notMem (show ω ∉ A ∩ G from fun h => hGω h.2)]
        exact nonneg_stopped_telescope f (fun _ => abs_nonneg _) (fun i => ω ∈ B i)
          (fun i j hij hj => ⟨hj.1, fun k hk => hj.2 k (hk.trans hij)⟩) n
    · have hNone (i : ℕ) : ω ∉ B i := fun h => hAω h.1
      rw [Set.indicator_of_notMem (show ω ∉ A ∩ G from fun h => hAω h.1),
        Set.indicator_of_notMem hAω, Finset.sum_congr rfl hI]
      simp [hNone]
  have hIntLower := integral_mono_ae hEndInt
    (hStartInt.add (integrable_finsetSum _ fun i _ => hIntI i)) hAE
  change (∫ ω, (A ∩ G).indicator (fun ω => |D b ω|) ω ∂P.law) ≤
    (∫ ω, A.indicator (fun ω => |D a ω|) ω + ∑ i ∈ Finset.range n, I i ω ∂P.law) at hIntLower
  rw [integral_add hStartInt (integrable_finsetSum _ fun i _ => hIntI i)] at hIntLower
  have hSlack : δ * (b-a) * ε ≤ r := by
    dsimp [ε]
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hPos).mpr (by nlinarith)
  exact hIntLower.trans (add_le_add hInitial (hSumUpper.trans hSlack))

end SineBetaMom

end
