module

public import SineBetaMom.ReversedCanonicalRawPastAdapted
public import SineBetaMom.ReversedCanonicalSpectrum

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open unitInterval
open scoped Matrix.Norms.Frobenius Topology

namespace SineBetaMom

/-- The terminal set of the upward logarithmic-time phase with an arbitrary
real terminal boundary is exactly the real reciprocal Green spectrum.
The phase itself may be constructed with any boundary, including zero. -/
theorem reversedCanonicalUpwardLogPhase_terminalLevelSet_eq_spectrum
    {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    {X : (OneSidedRealPath × OneSidedRealPath) → OneSidedRealPath} (hX : Measurable X)
    (p : OneSidedRealPath × OneSidedRealPath) (q : ℝ)
    (hX₀ : X p 0 = 0) (hB₀ : p.1 0 = 0)
    (hp : ReversedCanonicalPowerBounds
      (reversedCanonicalUpwardDiracPath β δ X (fun _ => q) p) (hyperbolicDecayRate β δ) (1/8)) :
    let P := reversedCanonicalUpwardDiracPath β δ X (fun _ => q) p
    let pts : Set ℝ := {z | ∃ j : ℤ,
      reversedCanonicalUpwardLogPhase hβ hδ hX (fun _ => 0) p (z,0) = cjTerminalPhase q + 2*Real.pi*(j : ℝ)}
    ∃ (hK : Integrable (fun v => ‖diracResolventKernel P v‖^2) (diracTimeVolume.prod diracTimeVolume))
      (hxM : Measurable P.x) (hyM : Measurable P.y),
      pts = reciprocalSpectralPoints (diracResolventSpectrum P hxM hyM hK).intValue ∧
      ∀ R : ℝ, (pts ∩ Icc (-R) R).Finite := by
  intro P pts
  have ha := hyperbolicDecayRate_nonneg_of_realTilt hβ hδ
  have hη : 0 ≤ (1/8 : ℝ) := by norm_num
  have hη₄ : 4*(1/8 : ℝ) < 1 := by norm_num
  have hxM : Measurable P.x := (measurable_reversedCanonicalUpwardDiracPath_x β δ hX _).comp
    (measurable_const.prodMk measurable_id)
  have hyM : Measurable P.y := (measurable_reversedCanonicalUpwardDiracPath_y β δ X _).comp
    (measurable_const.prodMk measurable_id)
  have hx := continuousOn_reversedCanonicalUpwardDiracPath_x β δ X (fun _ => q) p
  have hy := continuousOn_reversedCanonicalUpwardDiracPath_y β δ X (fun _ => q) p
  obtain ⟨C,hC,hL,hU,hH,hA,hPhase⟩ := reversedCanonicalUpwardPhase_eq_globalPhase hβ hδ hX (fun _ => q) p hp
  have hK := integrable_diracResolventKernel_sq_of_leftPower hC ha hη hη₄ hxM hyM
    (fun u hu => hL u (Ioo_subset_Ioc_self hu)) (fun u hu => hU u (Ioo_subset_Ioc_self hu))
    (fun u hu => hH u (Ioo_subset_Ioc_self hu))
  have hAt := reversedCanonicalUpwardDiracPath_at_one β δ X (fun _ => q) p
  have hx₁ : P.x 1 = 0 := hAt.1.trans hX₀
  have hy₁ : P.y 1 = 1 := hAt.2.trans (by rw [hB₀, Real.exp_zero])
  have hLevel := reversedCanonicalGlobalPhase_levelSet_eq_spectrum ha hC hη hη₄ hxM hyM hx hy
    hL hU hH hA hx₁ hy₁
  dsimp only at hLevel
  refine ⟨hK, hxM, hyM, ?_⟩
  have hObs (z : ℝ) : reversedCanonicalUpwardLogPhase hβ hδ hX (fun _ => 0) p (z,0) =
      reversedCanonicalGlobalPhase ha hC hη (by norm_num) hx hy hL hU hH hA (z,1) := by
    rw [reversedCanonicalUpwardLogPhase_zero_time hβ hδ hX (fun _ => 0) p z,
      reversedCanonicalUpwardPhase_endpoint_eq hβ hδ hX (fun _ => 0) (fun _ => q) p, hPhase]
  simp only [pts, hObs]
  exact hLevel

end SineBetaMom

end
