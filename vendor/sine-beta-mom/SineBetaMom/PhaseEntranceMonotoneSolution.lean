module

public import SineBetaMom.PhaseEntranceMonotoneUniform
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

/-- The literal entrance limit agrees with the finite solution obtained by
restarting from its raw-adapted value on each compact window. -/
theorem ae_phaseEntranceLimit_eq_restarts {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {β δ spectral : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    (hSpectral : 0 ≤ spectral) :
    ∀ᵐ ω ∂P.law, ∀ R : ℕ, 0 < R → ∀ t ∈ Icc (-(R : ℝ)) (R : ℝ),
      phaseEntranceLimit P β δ spectral t ω =
        phaseEulerUniformLimit P β δ spectral (-(R : ℝ)) R
          (phaseEntranceLimit P β δ spectral (-(R : ℝ))) t ω := by
  let X := phaseEntranceZeroStart P β δ spectral
  let Y := phaseEntranceLimit P β δ spectral
  let f (R n : ℕ) := X (n+R) (-(R : ℝ))
  let g (R : ℕ) := Y (-(R : ℝ))
  let clip (M : ℕ) (u : ℝ) := min (M : ℝ) (max 0 u)
  have hClip (M : ℕ) : Continuous (clip M) := continuous_const.min (continuous_const.max continuous_id)
  have hClipMono (M : ℕ) : Monotone (clip M) := fun _ _ h =>
    min_le_min_left _ (max_le_max_left _ h)
  have hBox (M : ℕ) (u : ℝ) : clip M u ∈ Icc 0 (M : ℝ) :=
    ⟨le_min (Nat.cast_nonneg _) (le_max_left _ _),min_le_left _ _⟩
  have hT := ae_phaseEntranceLimit_tendsto hNoise hβ hδ hSpectral
  have hMono := ae_phaseEntranceZeroStart_mono hNoise hβ.le hSpectral (δ := δ)
  have hNonneg := ae_phaseEntranceZeroStart_nonneg hNoise hβ.le hSpectral (δ := δ)
  have hRMem (R n : ℕ) : -(R : ℝ) ∈ Icc (-((n+R : ℕ) : ℝ)) ((n+R : ℕ) : ℝ) := by
    have hRn : (R : ℝ) ≤ ((n+R : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_add_left R n)
    exact ⟨neg_le_neg hRn, (neg_nonpos.mpr (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _)⟩
  have hRest : ∀ᵐ ω ∂P.law, ∀ R n : ℕ, ∀ t ∈ Icc (-(R : ℝ)) (R : ℝ),
      X (n+R) t ω = phaseEulerUniformLimit P β δ spectral (-(R : ℝ)) R (f R n) t ω := by
    apply ae_all_iff.mpr
    intro R
    apply ae_all_iff.mpr
    intro n
    have hRn : (R : ℝ) ≤ ((n+R : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_add_left R n)
    have hnn : -((n+R : ℕ) : ℝ) ≤ ((n+R : ℕ) : ℝ) :=
      (neg_nonpos.mpr (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _)
    have hRR : -(R : ℝ) ≤ (R : ℝ) := by simp
    exact ae_phaseEulerUniformLimit_restart hNoise β δ spectral hnn
      (neg_le_neg hRn) hRn hRR (x₀ := fun _ => 0) measurable_const
  have hUniform : ∀ᵐ ω ∂P.law, ∀ R M : ℕ, 0 < R → TendstoUniformlyOn
      (fun n t => phaseEulerUniformLimit P β δ spectral (-(R : ℝ)) R (clip M ∘ f R n) t ω)
      (fun t => phaseEulerUniformLimit P β δ spectral (-(R : ℝ)) R (clip M ∘ g R) t ω)
      atTop (Icc (-(R : ℝ)) (R : ℝ)) := by
    apply ae_all_iff.mpr
    intro R
    apply ae_all_iff.mpr
    intro M
    by_cases hR : 0 < R
    · have hRL : -(R : ℝ) < (R : ℝ) := by
        have hRP : (0 : ℝ) < R := Nat.cast_pos.mpr hR
        linarith
      have hf (n : ℕ) : @Measurable P.Sample ℝ (noisePast P (-(R : ℝ))) _ (clip M ∘ f R n) :=
        (hClip M).measurable.comp (measurable_phaseEntranceZeroStart_past β δ spectral _ _)
      have hg : @Measurable P.Sample ℝ (noisePast P (-(R : ℝ))) _ (clip M ∘ g R) :=
        (hClip M).measurable.comp (measurable_phaseEntranceLimit_past β δ spectral _)
      have hfMono : ∀ᵐ ω ∂P.law, Monotone (fun n => (clip M ∘ f R n) ω) := by
        filter_upwards [hMono] with ω hω
        intro n m hnm
        apply hClipMono
        exact hω (n+R) (m+R) (Nat.add_le_add_right hnm R) _ (hRMem R n)
      have hfT : ∀ᵐ ω ∂P.law, Tendsto (fun n => (clip M ∘ f R n) ω) atTop (𝓝 ((clip M ∘ g R) ω)) := by
        filter_upwards [hT] with ω hω
        have h : Tendsto (fun n => f R n ω) atTop (𝓝 (g R ω)) :=
          (tendsto_add_atTop_iff_nat R).mpr (hω (-(R : ℝ)))
        exact ((hClip M).tendsto _).comp h
      exact (ae_phaseEulerUniformLimit_tendstoUniformlyOn_of_monotone_initial hNoise hβ.le hRL hf hg
        (fun _ _ => hBox M _) (fun _ => hBox M _) hfMono hfT (δ := δ) (spectral := spectral)).mono
        fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hR h).elim
  filter_upwards [hT,hMono,hNonneg,hRest,hUniform] with ω hTω hMω hNω hRestω hUω R hR t ht
  have hfT : Tendsto (fun n => f R n ω) atTop (𝓝 (g R ω)) :=
    (tendsto_add_atTop_iff_nat R).mpr (hTω (-(R : ℝ)))
  have hf0 (n : ℕ) : 0 ≤ f R n ω := hNω _ _ (hRMem R n)
  have hfup (n : ℕ) : f R n ω ≤ g R ω :=
    ge_of_tendsto hfT ((eventually_ge_atTop n).mono fun m hnm =>
      hMω (n+R) (m+R) (Nat.add_le_add_right hnm R) _ (hRMem R n))
  have hg0 : 0 ≤ g R ω := (hf0 0).trans (hfup 0)
  obtain ⟨M,hM⟩ := exists_nat_ge (g R ω)
  have hClipF (n : ℕ) : (clip M ∘ f R n) ω = f R n ω := by
    exact (congrArg (min (M : ℝ)) (max_eq_right (hf0 n))).trans
      (min_eq_right ((hfup n).trans hM))
  have hClipG : (clip M ∘ g R) ω = g R ω := by
    exact (congrArg (min (M : ℝ)) (max_eq_right hg0)).trans (min_eq_right hM)
  have hU := (hUω R M hR).tendsto_at ht
  have hEq (n : ℕ) :
      phaseEulerUniformLimit P β δ spectral (-(R : ℝ)) R (clip M ∘ f R n) t ω = X (n+R) t ω :=
    (phaseEulerUniformLimit_eq_of_initial_eq (t := t) (β := β) (δ := δ) (spectral := spectral)
      (a := -(R : ℝ)) (b := (R : ℝ)) (hClipF n)).trans (hRestω R n t ht).symm
  have hTarget : phaseEulerUniformLimit P β δ spectral (-(R : ℝ)) R (clip M ∘ g R) t ω =
      phaseEulerUniformLimit P β δ spectral (-(R : ℝ)) R (g R) t ω :=
    phaseEulerUniformLimit_eq_of_initial_eq (t := t) hClipG
  rw [hTarget] at hU
  have hLimit := hU.congr hEq
  have hY : Tendsto (fun n => X (n+R) t ω) atTop (𝓝 (Y t ω)) :=
    (tendsto_add_atTop_iff_nat R).mpr (hTω t)
  exact tendsto_nhds_unique hY hLimit

private theorem SolvesLocalPhaseSDE.congr_ae_paths {P : PhaseModel}
    {β δ spectral a b : ℝ} {X Y : ℝ → P.Sample → ℝ}
    (hX : SolvesLocalPhaseSDE P β δ spectral X a b)
    (hY : ∀ t ∈ Icc a b, @Measurable P.Sample ℝ (noisePast P t) _ (Y t))
    (hEq : ∀ᵐ ω ∂P.law, ∀ t ∈ Icc a b, X t ω = Y t ω) :
    SolvesLocalPhaseSDE P β δ spectral Y a b := by
  refine ⟨hY, ?_, ?_⟩
  · filter_upwards [hX.2.1,hEq] with ω hc he
    exact hc.congr fun t ht => (he t ht).symm
  · intro c d hc hd hcd
    have hsub : Icc c d ⊆ Icc a b := Icc_subset_Icc hc hd
    let E (Z : ℝ → P.Sample → ℝ) (n : ℕ) (ω : P.Sample) :=
      (Z d ω-Z c ω-(∫ t in Icc c d,phaseDrift β δ spectral t (Z t ω)) -
        phaseNoiseSum (phaseWithSameNoise P (fun _ t => Z t)) spectral c d n ω)^2
    have hE (n : ℕ) : (∫⁻ ω, ENNReal.ofReal (E Y n ω) ∂P.law) =
        ∫⁻ ω, ENNReal.ofReal (E X n ω) ∂P.law := by
      apply lintegral_congr_ae
      filter_upwards [hEq] with ω hω
      have hDrift : (∫ t in Icc c d,phaseDrift β δ spectral t (Y t ω)) =
          ∫ t in Icc c d,phaseDrift β δ spectral t (X t ω) :=
        setIntegral_congr_fun measurableSet_Icc fun t ht => by rw [hω t (hsub ht)]
      have hS : phaseNoiseSum (phaseWithSameNoise P (fun _ t => Y t)) spectral c d n ω =
          phaseNoiseSum (phaseWithSameNoise P (fun _ t => X t)) spectral c d n ω := by
        unfold phaseNoiseSum
        apply Finset.sum_congr rfl
        intro i hi
        have hn : 0 < n := (Nat.zero_le _).trans_lt (Finset.mem_range.mp hi)
        let τ := phaseEulerUniformGrid c d n
        have hτ : Monotone τ := monotone_phaseEulerUniformGrid hcd n
        have hτi : τ i ∈ Icc c d :=
          ⟨(phaseEulerUniformGrid_zero c d n).ge.trans (hτ (Nat.zero_le _)),
            (hτ (Finset.mem_range.mp hi).le).trans (phaseEulerUniformGrid_last c d hn).le⟩
        simp only [phaseWithSameNoise, noiseIncrement]
        have h := hω (τ i) (hsub hτi)
        simp only [τ, phaseEulerUniformGrid] at h
        rw [h]
      unfold E
      rw [hω d (hsub ⟨hcd,le_rfl⟩),hω c (hsub ⟨le_rfl,hcd⟩),hDrift,hS]
    change Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (E Y n ω) ∂P.law) atTop (𝓝 0)
    simp_rw [hE]
    exact hX.2.2 c d hc hd hcd

/-- The pointwise finite-start limit solves the exact local phase contract
on every deterministic compact window. -/
theorem solvesLocalPhaseSDE_phaseEntranceLimit {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {β δ spectral a b : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    (hSpectral : 0 ≤ spectral) :
    SolvesLocalPhaseSDE P β δ spectral (phaseEntranceLimit P β δ spectral) a b := by
  obtain ⟨R,hR⟩ := exists_nat_gt (max |a| |b|)
  let N := R+1
  have hN : 0 < N := Nat.zero_lt_succ _
  have hRN : (R : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.le_succ _)
  have ha : -(N : ℝ) ≤ a := (neg_le_neg
    (((le_max_left |a| |b|).trans hR.le).trans hRN)).trans (neg_abs_le _)
  have hb : b ≤ (N : ℝ) := ((le_abs_self _).trans ((le_max_right |a| |b|).trans hR.le)).trans hRN
  let Y := phaseEntranceLimit P β δ spectral
  let Z := phaseEulerUniformLimit P β δ spectral (-(N : ℝ)) N (Y (-(N : ℝ)))
  have hZ : SolvesLocalPhaseSDE P β δ spectral Z (-(N : ℝ)) N :=
    solvesLocalPhaseSDE_phaseEulerUniformLimit hNoise β δ spectral (by simp)
      (measurable_phaseEntranceLimit_past β δ spectral _)
  refine ((hZ.restrict ha hb).congr_ae_paths
    (fun t _ => measurable_phaseEntranceLimit_past β δ spectral t) ?_)
  filter_upwards [ae_phaseEntranceLimit_eq_restarts hNoise hβ hδ hSpectral] with ω hω t ht
  exact (hω N hN t (Icc_subset_Icc ha hb ht)).symm


theorem ae_continuous_phaseEntranceLimit {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {β δ spectral : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    (hSpectral : 0 ≤ spectral) :
    ∀ᵐ ω ∂P.law, Continuous (fun t => phaseEntranceLimit P β δ spectral t ω) := by
  have h : ∀ᵐ ω ∂P.law, ∀ R : ℕ, ContinuousOn
      (fun t => phaseEntranceLimit P β δ spectral t ω) (Icc (-(R : ℝ)) (R : ℝ)) :=
    ae_all_iff.mpr fun R =>
      (solvesLocalPhaseSDE_phaseEntranceLimit hNoise hβ hδ hSpectral
        (a := -(R : ℝ)) (b := (R : ℝ))).2.1
  filter_upwards [h] with ω hω
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨R,hR⟩ := exists_nat_gt |t|
  have h₁ : -(R : ℝ) < t := (neg_lt_neg hR).trans_le (neg_abs_le _)
  have h₂ : t < (R : ℝ) := (le_abs_self _).trans_lt hR
  exact (hω R t ⟨h₁.le,h₂.le⟩).continuousAt (Icc_mem_nhds h₁ h₂)

/-- The entrance limit satisfies every part of the strong solution
contract at any fixed nonnegative spectral parameter. -/
theorem phaseEntranceLimit_nonneg_spectral_contract {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {β δ spectral : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    (hSpectral : 0 ≤ spectral) :
    let X := phaseEntranceLimit P β δ spectral
    (∀ t, @Measurable P.Sample ℝ (noisePast P t) _ (X t)) ∧
      (∀ᵐ ω ∂P.law, Continuous (fun t => X t ω) ∧
        Tendsto (fun t => X t ω) atBot (𝓝 0)) ∧
      ∀ a b : ℝ, a ≤ b →
        Tendsto (fun n : ℕ => ∫⁻ ω, ENNReal.ofReal
          ((X b ω-X a ω-
            (∫ t in Icc a b, phaseDrift β δ spectral t (X t ω))-
            phaseNoiseSum (phaseWithSameNoise P (fun _ t => X t)) spectral a b n ω)^2)
          ∂P.law) atTop (𝓝 0) := by
  refine ⟨measurable_phaseEntranceLimit_past β δ spectral,
    (ae_continuous_phaseEntranceLimit hNoise hβ hδ hSpectral).and
      (ae_phaseEntranceLimit_tendsto_zero hNoise hβ hδ hSpectral), ?_⟩
  intro a b hab
  exact (solvesLocalPhaseSDE_phaseEntranceLimit hNoise hβ hδ hSpectral
    (a := a) (b := b)).2.2 a b le_rfl le_rfl hab

end SineBetaMom

end
