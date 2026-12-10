module

public import SineBetaMom.PhaseEulerOrderUniqueness

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

namespace SineBetaMom

/-- The strong phase equation on every compact interval ending at a fixed
time, with the same entrance at negative infinity as the full equation. -/
def SolvesPhaseSDEOnPast (P : PhaseModel) (β δ cutoff : ℝ) : Prop :=
  ∀ x : ℝ, (∀ a ≤ cutoff, SolvesLocalPhaseSDE P β δ x (P.phase x) a cutoff) ∧
    ∀ᵐ ω ∂P.law, Tendsto (fun t => P.phase x t ω) atBot (𝓝 0)

theorem SolvesLocalPhaseSDE.congr_path {P : PhaseModel} {β δ x a b : ℝ}
    {X Y : ℝ → P.Sample → ℝ} (hX : SolvesLocalPhaseSDE P β δ x X a b)
    (hY : ∀ t ∈ Icc a b, @Measurable P.Sample ℝ (noisePast P t) inferInstance (Y t))
    (hEq : ∀ᵐ ω ∂P.law, ∀ t ∈ Icc a b, X t ω = Y t ω) :
    SolvesLocalPhaseSDE P β δ x Y a b := by
  refine ⟨hY, ?_, ?_⟩
  · filter_upwards [hEq, hX.2.1] with ω he hc
    exact hc.congr fun t ht => (he t ht).symm
  · intro c d hac hdb hcd
    have hSub : Icc c d ⊆ Icc a b := Icc_subset_Icc hac hdb
    apply (hX.2.2 c d hac hdb hcd).congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : 0 < n := Nat.zero_lt_of_lt hn
    apply lintegral_congr_ae
    filter_upwards [hEq] with ω he
    have hDrift : (∫ t in Icc c d, phaseDrift β δ x t (X t ω)) =
        ∫ t in Icc c d, phaseDrift β δ x t (Y t ω) :=
      setIntegral_congr_fun measurableSet_Icc fun t ht => by rw [he t (hSub ht)]
    have hGrid := monotone_phaseEulerUniformGrid hcd n
    have hSum : phaseNoiseSum (phaseWithSameNoise P (fun _ t => X t)) x c d n ω =
        phaseNoiseSum (phaseWithSameNoise P (fun _ t => Y t)) x c d n ω := by
      unfold phaseNoiseSum
      apply Finset.sum_congr rfl
      intro i hi
      have hGridMem : phaseEulerUniformGrid c d n i ∈ Icc c d := by
        exact ⟨(phaseEulerUniformGrid_zero c d n).ge.trans (hGrid (Nat.zero_le _)),
          (hGrid (Finset.mem_range.mp hi).le).trans_eq (phaseEulerUniformGrid_last c d hn')⟩
      have he' := he _ (hSub hGridMem)
      change X (c + (i : ℝ) * ((d-c) / (n : ℝ))) ω = Y (c + (i : ℝ) * ((d-c) / (n : ℝ))) ω at he'
      simp only [phaseWithSameNoise, noiseIncrement, he']
    rw [hDrift, hSum, he d (hSub ⟨hcd, le_rfl⟩), he c (hSub ⟨le_rfl, hcd⟩)]

/-- Extend an exact past phase to the full real-time contract by restarting
on successive finite intervals. The original phase is retained at every
time at or before the cutoff, including the terminal time when it is zero. -/
theorem exists_phase_extension_of_solvesPhaseSDEOnPast {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {β δ cutoff : ℝ} (hPast : SolvesPhaseSDEOnPast P β δ cutoff) :
    ∃ X : ℝ → ℝ → P.Sample → ℝ, (∀ x t, t ≤ cutoff → X x t = P.phase x t) ∧
      SolvesPhaseSDE (phaseWithSameNoise P X) β δ := by
  classical
  let stopTime (n : ℕ) : ℝ := cutoff + n
  let future (x : ℝ) (n : ℕ) := phaseEulerUniformLimit P β δ x cutoff (stopTime n) (P.phase x cutoff)
  have hT (n : ℕ) : cutoff ≤ stopTime n := le_add_of_nonneg_right (Nat.cast_nonneg n)
  have hM (x t : ℝ) (ht : t ≤ cutoff) : @Measurable P.Sample ℝ (noisePast P t) inferInstance (P.phase x t) :=
    ((hPast x).1 t ht).1 t ⟨le_rfl, ht⟩
  have hF (x : ℝ) (n : ℕ) : SolvesLocalPhaseSDE P β δ x (future x n) cutoff (stopTime n) :=
    solvesLocalPhaseSDE_phaseEulerUniformLimit hNoise β δ x (hT n) (hM x cutoff le_rfl)
  have hFstart (x : ℝ) (n : ℕ) : future x n cutoff = P.phase x cutoff :=
    funext (phaseEulerUniformLimit_start (hT n) _)
  have hFagree (x : ℝ) : ∀ᵐ ω ∂P.law, ∀ n m : ℕ, ∀ t ∈ Icc cutoff (min (stopTime n) (stopTime m)),
      future x n t ω = future x m t ω := by
    apply ae_all_iff.mpr; intro n
    apply ae_all_iff.mpr; intro m
    exact ae_solvesLocalPhaseSDE_eq_on_overlap hNoise (hF x n) (hF x m) le_rfl (min_le_left _ _)
      le_rfl (min_le_right _ _) (Eventually.of_forall fun ω =>
        (congrFun (hFstart x n) ω).trans (congrFun (hFstart x m) ω).symm)
  let X (x t : ℝ) := if t ≤ cutoff then P.phase x t else future x ⌈t-cutoff⌉₊ t
  have hXt (t : ℝ) : t ≤ stopTime ⌈t-cutoff⌉₊ := by
    exact (sub_le_iff_le_add').mp (Nat.le_ceil (t-cutoff))
  have hAdapt (x t : ℝ) : @Measurable P.Sample ℝ (noisePast P t) inferInstance (X x t) := by
    by_cases ht : t ≤ cutoff
    · simpa only [X, ite_eq_left ht] using hM x t ht
    · simpa only [X, ite_eq_right ht] using (hF x ⌈t-cutoff⌉₊).1 t ⟨(lt_of_not_ge ht).le,hXt t⟩
  have hLocal (x a b : ℝ) (hab : a ≤ b) : SolvesLocalPhaseSDE P β δ x (X x) a b := by
    let c := min a cutoff
    let n := ⌈b-cutoff⌉₊
    let Z := phaseEulerUniformLimit P β δ x c (stopTime n) (P.phase x c)
    have hc : c ≤ cutoff := min_le_right _ _
    have hcz : c ≤ stopTime n := hc.trans (hT n)
    have hZ : SolvesLocalPhaseSDE P β δ x Z c (stopTime n) :=
      solvesLocalPhaseSDE_phaseEulerUniformLimit hNoise β δ x hcz (hM x c hc)
    have hLeft : ∀ᵐ ω ∂P.law, ∀ t ∈ Icc c cutoff, Z t ω = P.phase x t ω :=
      ae_solvesLocalPhaseSDE_eq_on_overlap hNoise hZ ((hPast x).1 c hc) le_rfl (hT n) le_rfl le_rfl
        (Eventually.of_forall (phaseEulerUniformLimit_start hcz _))
    have hRight : ∀ᵐ ω ∂P.law, ∀ t ∈ Icc cutoff (stopTime n), Z t ω = future x n t ω :=
      ae_solvesLocalPhaseSDE_eq_on_overlap hNoise hZ (hF x n) hc le_rfl le_rfl le_rfl
        (hLeft.mono fun ω h => (h cutoff ⟨hc,le_rfl⟩).trans (congrFun (hFstart x n) ω).symm)
    apply (hZ.restrict (min_le_left _ _) (hXt b)).congr_path (fun t _ => hAdapt x t)
    filter_upwards [hLeft, hRight, hFagree x] with ω hL hR hA t ht
    by_cases htc : t ≤ cutoff
    · exact (hL t ⟨(min_le_left _ _).trans ht.1,htc⟩).trans (by simp [X, htc])
    · have htc' := (lt_of_not_ge htc).le
      have htn : t ≤ stopTime n := ht.2.trans (hXt b)
      rw [hR t ⟨htc',htn⟩]
      exact (hA n ⌈t-cutoff⌉₊ t ⟨htc',le_min htn (hXt t)⟩).trans (by simp [X, htc])
  refine ⟨X, fun x t ht => ite_eq_left ht, ?_⟩
  intro x
  refine ⟨hAdapt x, ?_, fun a b hab => (hLocal x a b hab).2.2 a b le_rfl le_rfl hab⟩
  have hc : ∀ᵐ ω ∂P.law, ∀ n : ℕ, ContinuousOn (fun t => X x t ω) (Icc (-(n : ℝ)) n) :=
    ae_all_iff.mpr fun n => (hLocal x (-(n : ℝ)) n (neg_le_self (Nat.cast_nonneg n))).2.1
  filter_upwards [hc, (hPast x).2] with ω hω he
  constructor
  · apply continuous_iff_continuousAt.mpr
    intro t
    obtain ⟨n, hn⟩ := exists_nat_gt |t|
    have hin : t ∈ Ioo (-(n : ℝ)) n := abs_lt.mp hn
    exact (hω n t (Ioo_subset_Icc_self hin)).continuousAt
      (mem_of_superset (isOpen_Ioo.mem_nhds hin) Ioo_subset_Icc_self)
  · apply he.congr'
    filter_upwards [eventually_le_atBot cutoff] with t ht
    change P.phase x t ω = X x t ω
    simp only [X, ite_eq_left ht]

end SineBetaMom

end
