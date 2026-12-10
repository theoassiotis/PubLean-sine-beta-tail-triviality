module

public import SineBetaMom.PhaseEntranceFiniteBound
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

/-- The finite solution started at phase zero at time −n and run through n. -/
noncomputable def phaseEntranceZeroStart (P : PhaseModel) (β δ spectral : ℝ)
    (n : ℕ) : ℝ → P.Sample → ℝ :=
  phaseEulerUniformLimit P β δ spectral (-(n : ℝ)) n (fun _ => 0)

theorem solvesLocalPhaseSDE_phaseEntranceZeroStart {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) (β δ spectral : ℝ) (n : ℕ) :
    SolvesLocalPhaseSDE P β δ spectral (phaseEntranceZeroStart P β δ spectral n) (-(n : ℝ)) n :=
  solvesLocalPhaseSDE_phaseEulerUniformLimit hNoise β δ spectral (by simp) measurable_const

@[simp] theorem phaseEntranceZeroStart_start {P : PhaseModel} (β δ spectral : ℝ)
    (n : ℕ) (ω : P.Sample) :
    phaseEntranceZeroStart P β δ spectral n (-(n : ℝ)) ω = 0 :=
  phaseEulerUniformLimit_start (by simp) (fun _ => 0) ω

/-- All finite zero-start paths at nonnegative forcing are nonnegative, on
one full-measure event simultaneously in the start index and time. -/
theorem ae_phaseEntranceZeroStart_nonneg {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {β δ spectral : ℝ} (hβ : 0 ≤ β) (hSpectral : 0 ≤ spectral) :
    ∀ᵐ ω ∂P.law, ∀ n : ℕ, ∀ t ∈ Icc (-(n : ℝ)) (n : ℝ),
      0 ≤ phaseEntranceZeroStart P β δ spectral n t ω := by
  apply ae_all_iff.mpr
  intro n
  exact ae_phaseEulerUniformLimit_nonneg hNoise hβ hSpectral
    (by simp) (δ := δ)

/-- Earlier finite starts yield larger phases throughout the common
window. The exceptional event is independent of the two start indices. -/
theorem ae_phaseEntranceZeroStart_mono {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {β δ spectral : ℝ} (hβ : 0 ≤ β) (hSpectral : 0 ≤ spectral) :
    ∀ᵐ ω ∂P.law, ∀ n m : ℕ, n ≤ m → ∀ t ∈ Icc (-(n : ℝ)) (n : ℝ),
      phaseEntranceZeroStart P β δ spectral n t ω ≤ phaseEntranceZeroStart P β δ spectral m t ω := by
  apply ae_all_iff.mpr
  intro n
  apply ae_all_iff.mpr
  intro m
  by_cases hnm : n ≤ m
  · have hnm' : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hnm
    have hn : -(n : ℝ) ≤ (n : ℝ) := by simp
    have hStart : ∀ᵐ ω ∂P.law, phaseEntranceZeroStart P β δ spectral n (-(n : ℝ)) ω ≤
        phaseEntranceZeroStart P β δ spectral m (-(n : ℝ)) ω := by
      filter_upwards [ae_phaseEntranceZeroStart_nonneg hNoise hβ hSpectral (δ := δ)] with ω hω
      rw [phaseEntranceZeroStart_start]
      exact hω m _ ⟨neg_le_neg hnm', hn.trans hnm'⟩
    exact (ae_solvesLocalPhaseSDE_le_on_overlap hNoise hβ le_rfl hn
      (solvesLocalPhaseSDE_phaseEntranceZeroStart hNoise β δ spectral n)
      (solvesLocalPhaseSDE_phaseEntranceZeroStart hNoise β δ spectral m)
      le_rfl le_rfl (neg_le_neg hnm') hnm' hStart).mono fun _ h _ => h
  · exact Eventually.of_forall fun _ h => (hnm h).elim

/-- A simultaneous threshold over all admissible finite starts and all
times up to −k inherits the single-start bound by monotonicity. -/
theorem measure_phaseEntranceZeroStart_pastHit_le {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {β δ spectral : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    (hSpectral : 0 ≤ spectral) (k : ℕ) {e : ℝ} (he : 0 < e) (hπ : e ≤ Real.pi) :
    P.law {ω | ∃ n : ℕ, k ≤ n ∧ ∃ t ∈ Icc (-(n : ℝ)) (-(k : ℝ)),
      e ≤ phaseEntranceZeroStart P β δ spectral n t ω} ≤
      ENNReal.ofReal (spectral * Real.exp (β * -(k : ℝ)/4) / e) := by
  let X := phaseEntranceZeroStart P β δ spectral
  let H := {ω | ∀ n m : ℕ, n ≤ m → ∀ t ∈ Icc (-(n : ℝ)) (n : ℝ), X n t ω ≤ X m t ω}
  have hH : ∀ᵐ ω ∂P.law, ω ∈ H := ae_phaseEntranceZeroStart_mono hNoise hβ hSpectral
  let T (n : ℕ) := {ω | ∃ t ∈ Icc (-((k+n : ℕ) : ℝ)) (-(k : ℝ)), e ≤ X (k+n) t ω}
  let U (n : ℕ) := H ∩ T n
  have hU : Monotone U := by
    intro n m hnm ω hω
    have hnm' := Nat.add_le_add_left hnm k
    have hnmR : ((k+n : ℕ) : ℝ) ≤ ((k+m : ℕ) : ℝ) := Nat.cast_le.mpr hnm'
    obtain ⟨t,ht,hEt⟩ := hω.2
    have htN : t ∈ Icc (-((k+n : ℕ) : ℝ)) ((k+n : ℕ) : ℝ) := by
      exact ⟨ht.1, ht.2.trans
        ((neg_nonpos.mpr (Nat.cast_nonneg k)).trans (Nat.cast_nonneg _))⟩
    exact ⟨hω.1,t,⟨(neg_le_neg hnmR).trans ht.1,ht.2⟩,
      hEt.trans (hω.1 (k+n) (k+m) hnm' t htN)⟩
  have hIncl : {ω | ∃ n : ℕ, k ≤ n ∧ ∃ t ∈ Icc (-(n : ℝ)) (-(k : ℝ)), e ≤ X n t ω}
      ≤ᵐ[P.law] ⋃ n, U n := by
    filter_upwards [hH] with ω hω h
    obtain ⟨n,hkn,hHit⟩ := h
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hkn
    exact mem_iUnion.mpr ⟨j,hω,hHit⟩
  refine (measure_mono_ae hIncl).trans ?_
  rw [hU.measure_iUnion]
  apply iSup_le
  intro n
  let j := k+n
  have hkj : (k : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (Nat.le_add_right k n)
  have hj₁ : -(j : ℝ) ≤ -(k : ℝ) := neg_le_neg hkj
  have hj₂ : -(k : ℝ) ≤ (j : ℝ) := (neg_nonpos.mpr (Nat.cast_nonneg k)).trans (Nat.cast_nonneg _)
  have hX := (solvesLocalPhaseSDE_phaseEntranceZeroStart hNoise β δ spectral j).restrict
    (le_refl (-(j : ℝ))) hj₂
  exact (measure_mono (inter_subset_right : U n ⊆ T n)).trans
    (measure_localPhase_hit_le_of_zero_start hNoise hβ hδ hSpectral hj₁ hX
      (Eventually.of_forall fun ω => phaseEntranceZeroStart_start β δ spectral j ω) he hπ)

/-- All finite solutions on the remote past window are eventually below a
prescribed positive threshold, almost surely. -/
theorem ae_phaseEntranceZeroStart_eventually_below_on_past {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {β δ spectral : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    (hSpectral : 0 ≤ spectral) {e : ℝ} (he : 0 < e) (hπ : e ≤ Real.pi) :
    ∀ᵐ ω ∂P.law, ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, k ≤ n → ∀ t ∈ Icc (-(n : ℝ)) (-(k : ℝ)),
      phaseEntranceZeroStart P β δ spectral n t ω < e := by
  let X := phaseEntranceZeroStart P β δ spectral
  let A (k : ℕ) := {ω | ∃ n : ℕ, k ≤ n ∧
    ∃ t ∈ Icc (-(n : ℝ)) (-(k : ℝ)), e ≤ X n t ω}
  let r := Real.exp (-β / 4)
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by
    unfold r
    rw [Real.exp_lt_one_iff]
    linarith
  have hB (k : ℕ) : P.law (A k) ≤ ENNReal.ofReal (spectral/e) * ENNReal.ofReal r ^ k := by
    refine (measure_phaseEntranceZeroStart_pastHit_le hNoise hβ.le hδ hSpectral k he hπ).trans_eq ?_
    have hExp : Real.exp (β * -(k : ℝ)/4) = r^k := by
      rw [show β * -(k : ℝ) / 4 = (k : ℝ) * (-β/4) by ring, Real.exp_nat_mul]
    rw [hExp, show spectral * r^k / e = spectral/e * r^k by ring,
      ENNReal.ofReal_mul (div_nonneg hSpectral he.le), ENNReal.ofReal_pow hr0.le]
  have hG : (∑' k : ℕ, ENNReal.ofReal r ^ k) < ∞ := (tsum_geometric_lt_top (r := ENNReal.ofReal r)).mpr
    (by rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hr1)
  have hBorel : (∑' k : ℕ, P.law (A k)) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hB)
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hG.ne
  exact (ae_eventually_notMem hBorel).mono fun _ h => h.mono fun _ hk n hn t ht =>
    lt_of_not_ge fun h => hk ⟨n,hn,t,ht,h⟩

theorem ae_phaseEntranceZeroStart_eventually_below {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {β δ spectral : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    (hSpectral : 0 ≤ spectral) {e : ℝ} (he : 0 < e) (hπ : e ≤ Real.pi) :
    ∀ᵐ ω ∂P.law, ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, k ≤ n →
      phaseEntranceZeroStart P β δ spectral n (-(k : ℝ)) ω < e :=
  (ae_phaseEntranceZeroStart_eventually_below_on_past hNoise hβ hδ hSpectral he hπ).mono fun _ h =>
    h.mono fun k hk n hn => hk n hn (-(k : ℝ)) ⟨neg_le_neg (Nat.cast_le.mpr hn), le_rfl⟩

/-- The remote-past convergence of the finite starts holds simultaneously
for every positive tolerance and all times in the corresponding windows. -/
theorem ae_phaseEntranceZeroStart_uniformly_small_in_past {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {β δ spectral : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    (hSpectral : 0 ≤ spectral) :
    ∀ᵐ ω ∂P.law, ∀ e : ℝ, 0 < e → ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, k ≤ n →
      ∀ t ∈ Icc (-(n : ℝ)) (-(k : ℝ)), phaseEntranceZeroStart P β δ spectral n t ω < e := by
  let a (j : ℕ) : ℝ := 1 / ((j : ℝ)+1)
  have h : ∀ᵐ ω ∂P.law, ∀ j : ℕ, ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, k ≤ n →
      ∀ t ∈ Icc (-(n : ℝ)) (-(k : ℝ)), phaseEntranceZeroStart P β δ spectral n t ω < a j := by
    apply ae_all_iff.mpr
    intro j
    have hOne : a j ≤ 1 := div_le_one_of_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg j)) (by positivity)
    exact ae_phaseEntranceZeroStart_eventually_below_on_past hNoise hβ hδ hSpectral
      (by unfold a; positivity) (hOne.trans (by linarith [Real.one_le_pi_div_two]))
  filter_upwards [h] with ω hω e he
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt he
  exact (hω j).mono fun _ hk n hn t ht => (hk n hn t ht).trans hj

end SineBetaMom

end
