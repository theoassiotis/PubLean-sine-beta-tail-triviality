module

public import SineBetaMom.ReversedCanonicalLogFrameData
public import SineBetaMom.ReversedCanonicalLogFrameDataMesh
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set unitInterval
open scoped Interval Matrix NNReal Topology

namespace SineBetaMom

/-- The actual frozen-right finite-variation summand of the source mesh. -/
noncomputable def reversedCanonicalUpwardLogFiniteVariation {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    {X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath} (hX : Measurable X)
    (endpoint : (OneSidedRealPath × OneSidedRealPath) → ℝ) (z a b : ℝ) (n j : ℕ)
    (p : OneSidedRealPath × OneSidedRealPath) : ℝ × ℝ :=
  let τ := phaseEulerUniformGrid a b n
  reversedCanonicalLogFrameRightIncrement
    (fun t => reversedCanonicalUpwardLogX X t p) (fun t => reversedCanonicalUpwardLogY δ t p)
    (fun t => reversedCanonicalUpwardLogSolution hβ hδ hX endpoint z t p) (τ j) (τ (j+1))

theorem measurable_reversedCanonicalUpwardLogFiniteVariation {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    {X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath} (hX : Measurable X)
    (endpoint : (OneSidedRealPath × OneSidedRealPath) → ℝ) (z a b : ℝ) (n j : ℕ) :
    Measurable (reversedCanonicalUpwardLogFiniteVariation hβ hδ hX endpoint z a b n j) := by
  let τ := phaseEulerUniformGrid a b n
  have hH (t : ℝ) (i : Fin 2) : Measurable
      (fun p => reversedCanonicalUpwardLogSolution hβ hδ hX endpoint z t p i) :=
    (measurable_pi_apply i).comp (measurable_reversedCanonicalUpwardLogSolution hβ hδ hX endpoint z t)
  have h₀ := (hH (τ (j+1)) 0).sub (hH (τ j) 0)
  have h₁ := (hH (τ (j+1)) 1).sub (hH (τ j) 1)
  exact (h₀.sub ((measurable_reversedCanonicalUpwardLogX hX (τ (j+1))).mul h₁)).prodMk
    ((measurable_reversedCanonicalUpwardLogY δ (τ (j+1))).mul h₁)

/-- Exact moving-frame step with the signed source driver. Horizontal
variation has coefficient `−J` and height follows the exponential increment. -/
theorem reversedCanonicalUpwardLogFrame_eq_step
    {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    {X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath} (hX : Measurable X)
    (endpoint : (OneSidedRealPath × OneSidedRealPath) → ℝ)
    (z s t : ℝ) (p : OneSidedRealPath × OneSidedRealPath) :
    let x (u : ℝ) := reversedCanonicalUpwardLogX X u p
    let y (u : ℝ) := reversedCanonicalUpwardLogY δ u p
    let H (u : ℝ) := reversedCanonicalUpwardLogSolution hβ hδ hX endpoint z u p
    let F (u : ℝ) := reversedCanonicalUpwardLogFrame hβ hδ hX endpoint z u p
    let N (u : ℝ) := reversedCanonicalSignedSwap (negativeBrownianDriver p u)
    F t = ((F s).1 - reversedCanonicalUpwardLogJ X δ s t p*(F s).2,
      Real.exp ((N t).2-(N s).2-(δ+1/2)*(t-s))*(F s).2) +
        reversedCanonicalLogFrameRightIncrement x y H s t := by
  intro x y H F N
  have hF (u : ℝ) : F u = (H u 0 - x u*H u 1, y u*H u 1) := rfl
  have hJ : reversedCanonicalUpwardLogJ X δ s t p = (x t-x s)/y s := rfl
  have hs : y s ≠ 0 := (reversedCanonicalUpwardLogY_pos δ s p).ne'
  have hy : y t = y s*Real.exp ((N t).2-(N s).2-(δ+1/2)*(t-s)) :=
    reversedCanonicalUpwardLogY_step δ s t p
  rw [hF t, hF s, hJ]
  apply Prod.ext
  · change H t 0-x t*H t 1 =
      H s 0-x s*H s 1-(x t-x s)/y s*(y s*H s 1) +
        (H t 0-H s 0-x t*(H t 1-H s 1))
    field_simp [hs]
    ring
  · change y t*H t 1 =
      Real.exp ((N t).2-(N s).2-(δ+1/2)*(t-s))*(y s*H s 1) +
        y t*(H t 1-H s 1)
    rw [hy]
    ring

theorem reversedCanonicalUpwardLogFrame_regular {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    {X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath} (hX : Measurable X)
    (endpoint : (OneSidedRealPath × OneSidedRealPath) → ℝ)
    {p : OneSidedRealPath × OneSidedRealPath}
    (hp : ReversedCanonicalPowerBounds (reversedCanonicalUpwardDiracPath β δ X endpoint p)
      (hyperbolicDecayRate β δ) (1/8)) (z : ℝ) :
    let F (t : ℝ) := reversedCanonicalUpwardLogFrame hβ hδ hX endpoint z t p
    ContinuousOn F (Iic 0) ∧ ∀ t ≤ 0, F t ≠ 0 ∧
      ∃ k : ℤ, reversedCanonicalUpwardLogPhase hβ hδ hX endpoint p (z,t) =
        canonicalPhasePrincipalAngle (F t) + 4*Real.pi*(k : ℝ) := by
  intro F
  let P := reversedCanonicalUpwardDiracPath β δ X endpoint p
  let ha := hyperbolicDecayRate_nonneg_of_realTilt hβ hδ
  let hA := reversedCanonicalUpwardLog_integrable hX endpoint hp
  let hx := continuousOn_reversedCanonicalUpwardDiracPath_x β δ X endpoint p
  let hy := continuousOn_reversedCanonicalUpwardDiracPath_y β δ X endpoint p
  have hF : F = reversedCanonicalLogFrameVector ha hA β z :=
    reversedCanonicalUpwardLogFrame_eq hβ hδ hX endpoint hp z
  rw [hF]
  refine ⟨continuousOn_reversedCanonicalLogFrameVector hβ ha hx hy hA z, ?_⟩
  intro t ht
  have hPos : ∀ u ∈ Ioc (0:ℝ) 1, 0 < P.y u := fun _ hu => hp.height_pos hu
  refine ⟨reversedCanonicalLogFrameVector_ne_zero hβ ha ht hx hy hPos hA z, ?_⟩
  let hxM := measurable_reversedCanonicalUpwardDiracPath_x β δ hX endpoint
  let hyM := measurable_reversedCanonicalUpwardDiracPath_y β δ X endpoint
  let clk := reversedCanonicalRawPastClock hβ ht
  rw [reversedCanonicalUpwardLogPhase_apply_of_nonpos hβ hδ hX endpoint p z ht]
  unfold reversedCanonicalUpwardPhase
  rw [reversedCanonicalPhaseFamily_eq _ ha (by norm_num : 0 ≤ (1/8:ℝ)) (by norm_num)
    hxM hyM (continuousOn_reversedCanonicalUpwardDiracPath_x β δ X endpoint)
    (continuousOn_reversedCanonicalUpwardDiracPath_y β δ X endpoint) hp]
  exact reversedCanonicalPowerBoundedPhase_lifts ha (by norm_num : 0 ≤ (1/8:ℝ)) (by norm_num)
    (hxM.comp (measurable_const.prodMk measurable_id))
    (hyM.comp (measurable_const.prodMk measurable_id)) hx hy hp hA z clk

/-- On every regular source path, all finite-variation cells have a common
length bound and their tested residuals tend to zero. -/
theorem reversedCanonicalUpwardLogFiniteVariation_regular {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    {X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath} (hX : Measurable X)
    (endpoint : (OneSidedRealPath × OneSidedRealPath) → ℝ)
    {p : OneSidedRealPath × OneSidedRealPath}
    (hp : ReversedCanonicalPowerBounds (reversedCanonicalUpwardDiracPath β δ X endpoint p)
      (hyperbolicDecayRate β δ) (1/8)) (z : ℝ) {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 0) :
    let τ := phaseEulerUniformGrid a b
    let F (t : ℝ) := reversedCanonicalUpwardLogFrame hβ hδ hX endpoint z t p
    let f (n j : ℕ) := reversedCanonicalUpwardLogFiniteVariation hβ hδ hX endpoint z a b n j p
    (∃ C ≥ (0:ℝ), ∀ n j, j < n → ‖f n j‖ ≤ C*(τ n (j+1)-τ n j)) ∧
      Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n,
        canonicalPhaseAngleDifferential (F (τ n j))
          (f n j - (τ n (j+1)-τ n j) • canonicalPhaseReversedDrift β 0 z (τ n j) (F (τ n j))))
        atTop (𝓝 0) := by
  intro τ F f
  let P := reversedCanonicalUpwardDiracPath β δ X endpoint p
  let ha := hyperbolicDecayRate_nonneg_of_realTilt hβ hδ
  let hA := reversedCanonicalUpwardLog_integrable hX endpoint hp
  let H (t : ℝ) := reversedCanonicalUpwardLogSolution hβ hδ hX endpoint z t p
  let x (t : ℝ) := reversedCanonicalUpwardLogX X t p
  let y (t : ℝ) := reversedCanonicalUpwardLogY δ t p
  let g := reversedCanonicalLogFrameDerivative ha hA β z
  have hx₀ := continuousOn_reversedCanonicalUpwardDiracPath_x β δ X endpoint p
  have hy₀ := continuousOn_reversedCanonicalUpwardDiracPath_y β δ X endpoint p
  have hPos : ∀ u ∈ Ioc (0:ℝ) 1, 0 < P.y u := fun _ hu => hp.height_pos hu
  have hSub : Icc a b ⊆ Iic 0 := fun _ ht => ht.2.trans hb
  have hH : H = reversedCanonicalLogFrameSolution ha hA β z :=
    reversedCanonicalUpwardLogSolution_eq hβ hδ hX endpoint hp z
  have hF : F = reversedCanonicalLogFrameVector ha hA β z :=
    reversedCanonicalUpwardLogFrame_eq hβ hδ hX endpoint hp z
  have hInc (s : ℝ) (_hs : s ∈ Icc a b) (t : ℝ) (ht : t ∈ Icc a b) (hst : s ≤ t) :
      H t 0-H s 0 = (∫ u in s..t, (g u).1) ∧ H t 1-H s 1 = (∫ u in s..t, (g u).2) := by
    rw [hH]
    exact ⟨by simpa only [Matrix.cons_val_zero] using
        reversedCanonicalLogFrameSolution_sub_eq_integral hβ ha hx₀ hy₀ hPos hA z hst (hSub ht) 0,
      by simpa only [Matrix.cons_val_one, Matrix.cons_val_zero] using
        reversedCanonicalLogFrameSolution_sub_eq_integral hβ ha hx₀ hy₀ hPos hA z hst (hSub ht) 1⟩
  have hx : ContinuousOn x (Icc a b) := (continuous_reversedCanonicalUpwardLogX X p).continuousOn
  have hy : ContinuousOn y (Icc a b) := (continuous_reversedCanonicalUpwardLogY δ p).continuousOn
  have hg : ContinuousOn g (Icc a b) :=
    (continuousOn_reversedCanonicalLogFrameDerivative hβ ha hx₀ hy₀ hPos hA z).mono hSub
  have hpF : ContinuousOn F (Icc a b) :=
    (reversedCanonicalUpwardLogFrame_regular hβ hδ hX endpoint hp z).1.mono hSub
  have hne : ∀ t ∈ Icc a b, F t ≠ 0 := fun t ht =>
    ((reversedCanonicalUpwardLogFrame_regular hβ hδ hX endpoint hp z).2 t (hSub ht)).1
  have hFrame (t : ℝ) (ht : t ∈ Icc a b) :
      ((g t).1-x t*(g t).2, y t*(g t).2) = canonicalPhaseReversedDrift β 0 z t (F t) := by
    have he := reversedCanonicalLogFrameDerivative_in_frame ha hA z
      (hPos _ (reversedCanonicalLogFrameClock_mem hβ (hSub ht)))
    dsimp only at he
    rw [reversedCanonicalUpwardDiracPath_logFrameClock_x hβ δ X endpoint p t,
      reversedCanonicalUpwardDiracPath_logFrameClock_y hβ δ X endpoint p t] at he
    rw [hF]
    exact he
  constructor
  · obtain ⟨C,hC,hB⟩ := exists_reversedCanonicalLogFrameRightIncrement_bound hg hx hy hInc
    refine ⟨C,hC,fun n j hj => hB _ ?_ _ ?_ (monotone_phaseEulerUniformGrid hab n (Nat.le_succ _))⟩
    · exact phaseEulerUniformGrid_mem_Icc hab (Nat.zero_lt_of_lt hj) hj.le
    · exact phaseEulerUniformGrid_mem_Icc hab (Nat.zero_lt_of_lt hj) (Nat.succ_le_of_lt hj)
  · exact tendsto_reversedCanonicalLogFrameRightIncrement_residual hab hpF hg hx hy hne hInc β z hFrame

end SineBetaMom

end
