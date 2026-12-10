module

public import SineBetaMom.PhaseEulerPathConvergence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace SineBetaMom

private theorem neg_abs_mul_le_of_abs_le {c x d : ℝ} (hd : |x| ≤ d) :
    -(|c| * d) ≤ c*x := by
  have h := mul_le_mul_of_nonneg_left hd (abs_nonneg c)
  rw [← abs_mul] at h
  exact (neg_le_neg h).trans (neg_abs_le _)

/-- One Euler step preserves the order of the phases and the spectral
forcing when the elapsed time and the two noise increments are small. -/
theorem phaseEulerStep_preserves_order {P : PhaseModel} {β δ spectral₁ spectral₂ a b x y : ℝ}
    (hβ : 0 ≤ β) (hab : a ≤ b) (hSpectral : spectral₁ ≤ spectral₂) (hxy : x ≤ y)
    (ω : P.Sample)
    (hSmall : |δ| * (b-a) + |(noiseIncrement P a b ω).1| + |(noiseIncrement P a b ω).2| ≤ 1) :
    x + phaseEulerStep P β δ spectral₁ a b x ω ≤
      y + phaseEulerStep P β δ spectral₂ a b y ω := by
  let Δ := noiseIncrement P a b ω
  let t := b-a
  let d := y-x
  have ht : 0 ≤ t := sub_nonneg.mpr hab
  have hd : 0 ≤ d := sub_nonneg.mpr hxy
  have hs : |Real.sin y - Real.sin x| ≤ d := (Real.abs_sin_sub_sin_le y x).trans_eq (abs_of_nonneg hd)
  have hc : |Real.cos y - Real.cos x| ≤ d := (Real.abs_cos_sub_cos_le y x).trans_eq (abs_of_nonneg hd)
  have h₀ := neg_abs_mul_le_of_abs_le (c := -δ*t) hs
  rw [abs_mul, abs_neg, abs_of_nonneg ht] at h₀
  have h₁ := neg_abs_mul_le_of_abs_le (c := Δ.1) hc
  have h₂ := neg_abs_mul_le_of_abs_le (c := Δ.2) hs
  have hP : 0 ≤ (1-(|δ| * t+|Δ.1|+|Δ.2|))*d :=
    mul_nonneg (sub_nonneg.mpr hSmall) hd
  have hExp : Real.exp (β*a/4) ≤ Real.exp (β*b/4) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hab hβ) (by norm_num))
  have hS : 0 ≤ (spectral₂-spectral₁)*(Real.exp (β*b/4)-Real.exp (β*a/4)) :=
    mul_nonneg (sub_nonneg.mpr hSpectral) (sub_nonneg.mpr hExp)
  unfold phaseEulerStep phaseEulerSpectral
  change x + (spectral₁ * Real.exp (β*b/4) - spectral₁ * Real.exp (β*a/4) -
      δ * Real.sin x * t + ((Real.cos x - 1) * Δ.1 + Real.sin x * Δ.2)) ≤
    y + (spectral₂ * Real.exp (β*b/4) - spectral₂ * Real.exp (β*a/4) -
      δ * Real.sin y * t + ((Real.cos y - 1) * Δ.1 + Real.sin y * Δ.2))
  dsimp only [d, t, Δ] at h₀ h₁ h₂ hP ⊢
  nlinarith only [h₀,h₁,h₂,hP,hS]

private theorem exists_phaseEulerGrid_cell {τ : ℕ → ℝ} (hτ : Monotone τ) {n : ℕ} (hn : 0 < n)
    {t : ℝ} (hLeft : τ 0 ≤ t) (hRight : t ≤ τ n) :
    ∃ i < n, τ i ≤ t ∧ t ≤ τ (i+1) := by
  classical
  rcases hLeft.eq_or_lt with h₀ | h₀
  · exact ⟨0,hn,h₀.le,h₀.ge.trans (hτ (Nat.zero_le 1))⟩
  · let p (i : ℕ) := t ≤ τ i
    have hp : ∃ i, p i := ⟨n,hRight⟩
    let j := Nat.find hp
    have hj : t ≤ τ j := Nat.find_spec hp
    have hjn : j ≤ n := Nat.find_min' hp hRight
    have hj0 : j ≠ 0 := by
      intro he
      rw [he] at hj
      exact (not_le_of_gt h₀) hj
    let i := j-1
    have hij : i+1 = j := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hj0)
    have hi : i < j := by omega
    refine ⟨i,hi.trans_le hjn,(lt_of_not_ge (Nat.find_min hp hi)).le,?_⟩
    rw [hij]
    exact hj

private theorem phaseEulerUniform_order_on_path {P : PhaseModel}
    {β δ spectral₁ spectral₂ a b : ℝ} (hβ : 0 ≤ β) (hSpectral : spectral₁ ≤ spectral₂)
    (hab : a ≤ b) (x₀ y₀ : P.Sample → ℝ) (ω : P.Sample) (hStart : x₀ ω ≤ y₀ ω)
    (hω : Continuous (fun t => P.noise t ω)) :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc a b,
      phaseEulerUniform P β δ spectral₁ a b n x₀ t ω ≤
        phaseEulerUniform P β δ spectral₂ a b n y₀ t ω := by
  let L := b-a
  have hU := isCompact_Icc.uniformContinuousOn_of_continuous (hω.continuousOn (s := Icc a b))
  obtain ⟨κ,hκ,hMod⟩ := Metric.uniformContinuousOn_iff.mp hU (1 / 4) (by norm_num)
  have hInv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hMesh : Tendsto (fun n : ℕ => L/(n : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hInv.const_mul L
  have hDrift : Tendsto (fun n : ℕ => |δ| * (L/(n : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hMesh.const_mul |δ|
  filter_upwards [eventually_gt_atTop (0 : ℕ), hMesh.eventually_lt_const hκ,
    hDrift.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4)] with n hn hSmall hD
  let τ := phaseEulerUniformGrid a b n
  let X := phaseEulerGrid P β δ spectral₁ τ x₀
  let Y := phaseEulerGrid P β δ spectral₂ τ y₀
  have hτ : Monotone τ := monotone_phaseEulerUniformGrid hab n
  have hτ0 : τ 0 = a := phaseEulerUniformGrid_zero a b n
  have hτn : τ n = b := phaseEulerUniformGrid_last a b hn
  have hτm (i : ℕ) (hi : i ≤ n) : τ i ∈ Icc a b :=
    ⟨hτ0.ge.trans (hτ (Nat.zero_le _)), (hτ hi).trans hτn.le⟩
  have hStep {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
      (hLen : t-s ≤ L/(n : ℝ)) :
      |δ| * (t-s) + |(noiseIncrement P s t ω).1| + |(noiseIncrement P s t ω).2| ≤ 1 := by
    have htDist : dist t s < κ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst)]
      exact hLen.trans_lt hSmall
    have h := hMod t ht s hs htDist
    rw [Prod.dist_eq] at h
    have hx := (le_max_left (dist (P.noise t ω).1 (P.noise s ω).1) _).trans_lt h
    have hy := (le_max_right _ (dist (P.noise t ω).2 (P.noise s ω).2)).trans_lt h
    rw [Real.dist_eq] at hx hy
    have hz := (mul_le_mul_of_nonneg_left hLen (abs_nonneg δ)).trans_lt hD
    simp only [noiseIncrement, Prod.fst_sub, Prod.snd_sub]
    linarith
  have hGrid (i : ℕ) (hi : i ≤ n) : X i ω ≤ Y i ω := by
    induction i with
    | zero => exact hStart
    | succ i ih =>
      have hL := hτ (Nat.le_succ i)
      have hi' := (Nat.le_succ i).trans hi
      have ht : τ (i+1) - τ i ≤ L/(n : ℝ) := (phaseEulerUniformGrid_step a b n i).le
      have hs := hStep (hτm i hi') (hτm (i+1) hi) hL ht
      exact phaseEulerStep_preserves_order hβ hL hSpectral (ih hi') ω hs
  intro t ht
  obtain ⟨i,hi,hiL,hiR⟩ := exists_phaseEulerGrid_cell hτ hn
    (hτ0.trans_le ht.1) (ht.2.trans_eq hτn.symm)
  have htLen : t-τ i ≤ L/(n : ℝ) :=
    (sub_le_sub_right hiR _).trans_eq (phaseEulerUniformGrid_step a b n i)
  have hS := hStep (hτm i hi.le) ht hiL htLen
  change phaseEulerInterpolated P β δ spectral₁ τ n x₀ t ω ≤
    phaseEulerInterpolated P β δ spectral₂ τ n y₀ t ω
  rw [phaseEulerInterpolated_in_cell hτ x₀ hi hiL hiR, phaseEulerInterpolated_in_cell hτ y₀ hi hiL hiR]
  exact phaseEulerStep_preserves_order hβ hiL hSpectral (hGrid i hi.le) ω hS

/-- With the same Brownian driver, the finite-start limits preserve the
order of both starting phases and spectral parameters on the entire
finite interval. -/
theorem ae_phaseEulerUniformLimit_le_of_le {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {β δ spectral₁ spectral₂ a b : ℝ}
    (hβ : 0 ≤ β) (hSpectral : spectral₁ ≤ spectral₂) (hab : a ≤ b)
    {x₀ y₀ : P.Sample → ℝ}
    (hx₀ : @Measurable P.Sample ℝ (noisePast P a) _ x₀)
    (hy₀ : @Measurable P.Sample ℝ (noisePast P a) _ y₀)
    (hStart : ∀ᵐ ω ∂P.law, x₀ ω ≤ y₀ ω) :
    ∀ᵐ ω ∂P.law, ∀ t ∈ Icc a b,
      phaseEulerUniformLimit P β δ spectral₁ a b x₀ t ω ≤
        phaseEulerUniformLimit P β δ spectral₂ a b y₀ t ω := by
  rcases hab.eq_or_lt with rfl | hab
  · filter_upwards [hStart] with ω hω t ht
    obtain rfl : t = a := le_antisymm ht.2 ht.1
    simpa only [phaseEulerUniformLimit_start le_rfl] using hω
  · filter_upwards [hStart, hNoise.2.1,
      ae_phaseEulerUniformLimit_uniformly hNoise β δ spectral₁ hab hx₀,
      ae_phaseEulerUniformLimit_uniformly hNoise β δ spectral₂ hab hy₀]
        with ω h₀ hω hX hY t ht
    have h := phaseEulerUniform_order_on_path hβ hSpectral hab.le x₀ y₀ ω h₀ hω.1 (δ := δ)
    have hPow : Tendsto (fun n : ℕ => (32 : ℕ)^n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    have hO : ∀ᶠ n : ℕ in atTop,
        phaseEulerUniform P β δ spectral₁ a b (32^n) x₀ t ω ≤
          phaseEulerUniform P β δ spectral₂ a b (32^n) y₀ t ω :=
      (hPow.eventually h).mono fun _ h => h t ht
    exact le_of_tendsto_of_tendsto (hX.tendsto_at ht) (hY.tendsto_at ht) hO

end SineBetaMom

end
