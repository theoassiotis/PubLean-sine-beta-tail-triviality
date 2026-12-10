module

public import SineBetaMom.PhaseEntranceMonotone
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace SineBetaMom

theorem phaseEulerUniformLimit_eq_of_initial_eq {P : PhaseModel} {β δ spectral a b t : ℝ}
    {x y : P.Sample → ℝ} {ω : P.Sample} (hEq : x ω = y ω) :
    phaseEulerUniformLimit P β δ spectral a b x t ω =
      phaseEulerUniformLimit P β δ spectral a b y t ω := by
  have hGrid (τ : ℕ → ℝ) (i : ℕ) :
      phaseEulerGrid P β δ spectral τ x i ω = phaseEulerGrid P β δ spectral τ y i ω := by
    induction i with
    | zero => exact hEq
    | succ i ih => simp only [phaseEulerGrid, ih]
  unfold phaseEulerUniformLimit
  apply congrArg (fun f : ℕ → ℝ => limUnder atTop f)
  funext k
  simp only [phaseEulerUniform, phaseEulerInterpolated, hEq, hGrid]

/-- Starting the finite comparison solution at a deterministic value gives
an upper envelope on the event where the earlier zero-start phase is below it. -/
theorem ae_phaseEntranceZeroStart_le_from {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {β δ spectral : ℝ} (hβ : 0 ≤ β) (c : ℝ) :
    ∀ᵐ ω ∂P.law, ∀ k n : ℕ, k ≤ n →
      phaseEntranceZeroStart P β δ spectral n (-(k : ℝ)) ω ≤ c →
      ∀ t ∈ Icc (-(k : ℝ)) (k : ℝ), phaseEntranceZeroStart P β δ spectral n t ω ≤
        phaseEulerUniformLimit P β δ spectral (-(k : ℝ)) k (fun _ => c) t ω := by
  apply ae_all_iff.mpr
  intro k
  apply ae_all_iff.mpr
  intro n
  by_cases hkn : k ≤ n
  · have hkn' : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hkn
    have hnn : -(n : ℝ) ≤ (n : ℝ) := by simp
    have hkk : -(k : ℝ) ≤ (k : ℝ) := by simp
    have hkN : -(k : ℝ) ∈ Icc (-(n : ℝ)) (n : ℝ) := ⟨neg_le_neg hkn',hkk.trans hkn'⟩
    let u := phaseEntranceZeroStart P β δ spectral n (-(k : ℝ))
    let v (ω : P.Sample) := min (u ω) c
    have hu : @Measurable P.Sample ℝ (noisePast P (-(k : ℝ))) _ u :=
      (solvesLocalPhaseSDE_phaseEntranceZeroStart hNoise β δ spectral n).1 _ hkN
    have hv : @Measurable P.Sample ℝ (noisePast P (-(k : ℝ))) _ v := hu.min measurable_const
    have hC : @Measurable P.Sample ℝ (noisePast P (-(k : ℝ))) _ (fun _ => c) := measurable_const
    have hOrder := ae_phaseEulerUniformLimit_le_of_le hNoise hβ (le_refl spectral) hkk hv hC
      (Eventually.of_forall fun _ => min_le_right _ _) (δ := δ)
    have hRestart := ae_phaseEulerUniformLimit_restart hNoise β δ spectral hnn
      (neg_le_neg hkn') hkn' hkk (x₀ := fun _ => 0) measurable_const
    filter_upwards [hOrder,hRestart] with ω hO hR _ hω t ht
    change phaseEntranceZeroStart P β δ spectral n (-(k : ℝ)) ω ≤ c at hω
    have heq : u ω = v ω := (min_eq_left hω).symm
    change (∀ t ∈ Icc (-(k : ℝ)) (k : ℝ), phaseEntranceZeroStart P β δ spectral n t ω =
      phaseEulerUniformLimit P β δ spectral (-(k : ℝ)) k u t ω) at hR
    rw [hR t ht, phaseEulerUniformLimit_eq_of_initial_eq (t := t) heq]
    exact hO t ht
  · exact Eventually.of_forall fun _ h => (hkn h).elim

/-- On one full-measure event, the cofinal sequence of finite zero-start
phases is bounded uniformly in time on each compact window. -/
theorem ae_phaseEntranceZeroStart_bounded_on_compacts {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {β δ spectral : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    (hSpectral : 0 ≤ spectral) :
    ∀ᵐ ω ∂P.law, ∀ R : ℕ, ∃ C : ℝ, ∀ n : ℕ, R ≤ n → ∀ t ∈ Icc (-(R : ℝ)) (R : ℝ),
      phaseEntranceZeroStart P β δ spectral n t ω ∈ Icc 0 C := by
  let X := phaseEntranceZeroStart P β δ spectral
  let U (k : ℕ) := phaseEulerUniformLimit P β δ spectral (-(k : ℝ)) k (fun _ => 1)
  have hU : ∀ᵐ ω ∂P.law, ∀ k : ℕ, ContinuousOn (fun t => U k t ω) (Icc (-(k : ℝ)) (k : ℝ)) := by
    apply ae_all_iff.mpr
    intro k
    have hS : SolvesLocalPhaseSDE P β δ spectral (U k) (-(k : ℝ)) k :=
      solvesLocalPhaseSDE_phaseEulerUniformLimit hNoise β δ spectral (by simp) measurable_const
    exact hS.2.1
  have hπ : 1 ≤ Real.pi := by linarith [Real.one_le_pi_div_two]
  filter_upwards [hU, ae_phaseEntranceZeroStart_mono hNoise hβ.le hSpectral (δ := δ),
    ae_phaseEntranceZeroStart_nonneg hNoise hβ.le hSpectral (δ := δ),
    ae_phaseEntranceZeroStart_eventually_below hNoise hβ hδ hSpectral (by norm_num : (0 : ℝ) < 1) hπ,
    ae_phaseEntranceZeroStart_le_from hNoise (δ := δ) (spectral := spectral) hβ.le 1]
    with ω hUω hMono hNonneg hEventually hCompare R
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.mp hEventually
  let k := max k₀ R
  have hRk : R ≤ k := le_max_right _ _
  have hk : k₀ ≤ k := le_max_left _ _
  have hUpper (n : ℕ) (hn : k ≤ n) (t : ℝ) (ht : t ∈ Icc (-(k : ℝ)) (k : ℝ)) :
      X n t ω ≤ U k t ω :=
    hCompare k n hn (hk₀ k hk n hn).le t ht
  obtain ⟨C,hC⟩ := (isCompact_Icc.image_of_continuousOn (hUω k)).bddAbove
  refine ⟨C,fun n hn t ht => ⟨?_,?_⟩⟩
  · refine hNonneg n t ?_
    have hRn : (R : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    exact ⟨(neg_le_neg hRn).trans ht.1,ht.2.trans hRn⟩
  · have hRk' : (R : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hRk
    have htk : t ∈ Icc (-(k : ℝ)) (k : ℝ) := ⟨(neg_le_neg hRk').trans ht.1,ht.2.trans hRk'⟩
    have hCu : U k t ω ≤ C := hC (mem_image_of_mem _ htk)
    rcases le_total n k with hnk | hkn
    · have hRn : (R : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      have htn : t ∈ Icc (-(n : ℝ)) (n : ℝ) := ⟨(neg_le_neg hRn).trans ht.1,ht.2.trans hRn⟩
      exact (hMono n k hnk t htn).trans ((hUpper k le_rfl t htk).trans hCu)
    · exact (hUpper n hkn t htk).trans hCu

end SineBetaMom

end
