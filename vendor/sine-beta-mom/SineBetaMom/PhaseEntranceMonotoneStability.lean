module

public import SineBetaMom.PhaseEntranceMonotoneStabilityGrid
public import SineBetaMom.PhaseEntranceMonotoneLimit
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

/-- Compact-window stability under perturbation of the initial phase.
Only the initial difference needs a finite second moment. -/
theorem measure_phaseEulerUniformLimit_initial_maximal_le {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hNoise : IsBrownianNoise P)
    {β δ spectral a b : ℝ} (hab : a < b) {x y : P.Sample → ℝ}
    (hx : @Measurable P.Sample ℝ (noisePast P a) _ x)
    (hy : @Measurable P.Sample ℝ (noisePast P a) _ y)
    (hXY : MemLp (fun ω => x ω-y ω) 2 P.law) {ε : ℝ} (hε : 0 < ε) :
    let X := phaseEulerUniformLimit P β δ spectral a b x
    let Y := phaseEulerUniformLimit P β δ spectral a b y
    let L := b-a
    let Q := ∫ ω, (x ω-y ω)^2 ∂P.law
    let C := 2 * (δ^2*L+2) * L * Real.exp (4*(δ^2*L+2)*L)
    P.law {ω | ∃ t ∈ Icc a b, ε < |X t ω-Y t ω|} ≤
      ENNReal.ofReal Q / ENNReal.ofReal ((ε/4)^2) +
        ENNReal.ofReal (C*Q) / ENNReal.ofReal ((ε/8)^2) := by
  intro X Y L Q C
  let τ (k : ℕ) := phaseEulerUniformGrid a b (32^k)
  let U (k : ℕ) := phaseEulerGrid P β δ spectral (τ k) x
  let V (k : ℕ) := phaseEulerGrid P β δ spectral (τ k) y
  let H (k : ℕ) := {ω | ∃ i ≤ 32^k, ε/2 ≤ |U k i ω-V k i ω|}
  let R := ENNReal.ofReal Q / ENNReal.ofReal ((ε/4)^2) +
    ENNReal.ofReal (C*Q) / ENNReal.ofReal ((ε/8)^2)
  have hτ (k : ℕ) : Monotone (τ k) := monotone_phaseEulerUniformGrid hab.le _
  have h0 (k : ℕ) : τ k 0 = a := phaseEulerUniformGrid_zero _ _ _
  have h1 (k : ℕ) : τ k (32^k) = b := phaseEulerUniformGrid_last _ _ (by positivity)
  have hBound (k : ℕ) : P.law (H k) ≤ R := by
    have hx' : @Measurable P.Sample ℝ (noisePast P (τ k 0)) _ x := (h0 k).symm ▸ hx
    have hy' : @Measurable P.Sample ℝ (noisePast P (τ k 0)) _ y := (h0 k).symm ▸ hy
    have h := measure_phaseEulerGrid_initial_maximal_le hNoise (hτ k) (32^k) hx' hy' hXY
      (half_pos hε) (β := β) (δ := δ) (spectral := spectral)
    simpa only [H, R, C, Q, L, h0, h1, show (ε/2)/2 = ε/4 by ring,
      show (ε/2)/4 = ε/8 by ring] using h
  let W (k : ℕ) := ⋂ j : Ici k, H j.val
  have hW : Monotone W := by
    intro k l hkl ω hω
    simp only [W, mem_iInter] at hω ⊢
    intro i
    exact hω ⟨i.val,hkl.trans i.property⟩
  have hAE : {ω | ∃ t ∈ Icc a b, ε < |X t ω-Y t ω|} ≤ᵐ[P.law] ⋃ k, W k := by
    filter_upwards [ae_phaseEulerUniformLimit_uniformly hNoise β δ spectral hab hx,
      ae_phaseEulerUniformLimit_uniformly hNoise β δ spectral hab hy,
      ae_continuousOn_phaseEulerUniformLimit hNoise β δ spectral hab hx,
      ae_continuousOn_phaseEulerUniformLimit hNoise β δ spectral hab hy]
      with ω hxU hyU hxC hyC hω
    obtain ⟨t,ht,hεt⟩ := hω
    obtain ⟨j,hj,hjT⟩ := exists_phaseEulerUniformGrid_tendsto hab ht
    have hxt := hxU.tendsto_comp (hxC t ht) hjT
    have hyt := hyU.tendsto_comp (hyC t ht) hjT
    have hT := (hxt.sub hyt).abs
    have hEvent := hT.eventually_const_lt ((half_lt_self hε).trans hεt)
    have hEv : ∀ᶠ k in atTop, ω ∈ H k := by
      filter_upwards [hEvent] with k hk
      refine ⟨j k,hj k,?_⟩
      have hEqX : phaseEulerUniform P β δ spectral a b (32^k) x (τ k (j k)) ω = U k (j k) ω :=
        phaseEulerInterpolated_at_grid (hτ k) x (hj k) ω
      have hEqY : phaseEulerUniform P β δ spectral a b (32^k) y (τ k (j k)) ω = V k (j k) ω :=
        phaseEulerInterpolated_at_grid (hτ k) y (hj k) ω
      exact (by rwa [hEqX,hEqY] at hk : ε/2 < |U k (j k) ω-V k (j k) ω|).le
    obtain ⟨k,hk⟩ := eventually_atTop.mp hEv
    exact mem_iUnion.mpr ⟨k,mem_iInter.mpr fun l => hk l.val l.property⟩
  refine (measure_mono_ae hAE).trans ?_
  rw [hW.measure_iUnion]
  exact iSup_le fun k => (measure_mono (show W k ⊆ H k from fun _ h =>
    mem_iInter.mp h (⟨k,mem_Ici.mpr le_rfl⟩ : Ici k))).trans (hBound k)

end SineBetaMom

end
