module

public import SineBetaMom.CJGaussianPrefixControls
public import SineBetaMom.CJGaussianReferenceDriver
public import SineBetaMom.DiracResolventProbabilityJacobi
public import SineBetaMom.DiracResolventRecoupling

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace SineBetaMom

private theorem standardBorel_cjGaussianArraySample : StandardBorelSpace CJGaussianArraySample := by
  let (n : ℕ) : StandardBorelSpace (SpectralGammaSource n) := inferInstance
  let : StandardBorelSpace ((n : ℕ) → SpectralGammaSource n) := StandardBorelSpace.pi_countable
  let : StandardBorelSpace ((n : ℕ) → CJGaussianRowAux n) := StandardBorelSpace.pi_countable
  let : StandardBorelSpace (OneSidedRealPath × OneSidedRealPath) := StandardBorelSpace.prod
  let : StandardBorelSpace ((OneSidedRealPath × OneSidedRealPath) × ((n : ℕ) → CJGaussianRowAux n)) :=
    StandardBorelSpace.prod
  exact StandardBorelSpace.prod

private theorem cjGaussianHeightPath_eq {β δ t : ℝ} (hβ : 0 < β) (ht : t ∈ Ico (0 : ℝ) 1)
    (p : OneSidedRealPath) :
    cjGaussianHeightPath δ p (hyperbolicPhysicalTime β t).toNNReal =
      hyperbolicHeight (δ+1/2) (extendOneSidedPath p) (hyperbolicPhysicalTime β t) := by
  let u := hyperbolicPhysicalTime β t
  change Real.exp (p u.toNNReal - (δ+1/2) * (u.toNNReal : ℝ)) =
    Real.exp (p u.toNNReal - (δ+1/2) * u)
  rw [Real.coe_toNNReal _ (hyperbolicPhysicalTime_nonneg hβ ht)]

set_option maxHeartbeats 800000 in
/-- Couple the exact circular Jacobi spectral rows and the canonical Brownian
driver. The squared Hilbert–Schmidt kernel distance and the integral trace
converge almost surely along the full sequence, including at zero tilt. -/
theorem exists_jacobiBrownianArrayCoupling_checked {β δ : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μB)
    (hW : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μW) :
    ∃ C : JacobiBrownianArrayCoupling β δ μB μW, C.TraceConverges := by
  obtain ⟨C⟩ := exists_cjGaussianArrayLaw hβ hδ hB hW
  let : IsProbabilityMeasure C.law := C.probability
  obtain ⟨X, hX, hX0, hI, _, ν, hProb, hFirst, hDriver, hAgree⟩ :=
    exists_cjGaussianReferenceDriver hB hW C.driverLaw δ
  let : IsProbabilityMeasure ν := hProb
  let time (j : ℕ) : ℝ := 1 - 1 / (j + 1 : ℝ)
  have ht0 (j : ℕ) : 0 ≤ time j := by
    have hle : (1 : ℝ) ≤ (j : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg j)
    exact sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by simpa only [one_mul] using hle))
  have ht1 (j : ℕ) : time j < 1 := sub_lt_self _ (by positivity)
  choose error hError hBounds using fun j : ℕ =>
    exists_cjGaussianCompactControl hβ hδ (ht0 j) (ht1 j) hB hW C
      (tendstoInMeasure_cjGaussianVerticalPrefixError hβ hδ (ht0 j) (ht1 j) C)
      (tendstoInMeasure_cjGaussianHorizontalPrefixError hβ hδ (ht0 j) (ht1 j) C) hX hX0 hI
  let Ω := CJGaussianArraySample × (OneSidedRealPath × OneSidedRealPath)
  let row (n : ℕ) (z : Ω) : SpectralGammaSource n := z.1.2 n
  have hRow (n : ℕ) : MeasurePreserving (row n) ν (jacobiGammaRawSourceLaw β δ n) :=
    (C.rawLaw n).comp hFirst
  let err (j n : ℕ) (z : Ω) : ℝ := error j n z.1
  have hConv (j : ℕ) : TendstoInMeasure ν (err j) atTop (fun _ => 0) :=
    tendstoInMeasure_measurePreserving_pullback hFirst (hError j)
  have hBoth : ∀ᵐ z ∂ν, ∀ j, ∀ n t, t ∈ Icc (0 : ℝ) (time j) →
      |(cjGaussianFinitePath n z.1).x t - X z.1.1.1 (hyperbolicPhysicalTime β t).toNNReal| ≤ |err j n z| ∧
      |(cjGaussianFinitePath n z.1).y t - cjGaussianHeightPath δ z.1.1.1.1
        (hyperbolicPhysicalTime β t).toNNReal| ≤ |err j n z| :=
    ae_all_iff.mpr fun j => hFirst.quasiMeasurePreserving.ae (hBounds j)
  have hControl : ∀ᵐ z ∂ν, ∀ j n t, t ∈ Icc (0 : ℝ) (time j) →
      |(cjGaussianFinitePath n z.1).x t - (hyperbolicBrownianDiracPath β δ z.2).x t| ≤ |err j n z| ∧
      |(cjGaussianFinitePath n z.1).y t - (hyperbolicBrownianDiracPath β δ z.2).y t| ≤ |err j n z| := by
    filter_upwards [hBoth, hAgree] with z hz ha
    intro j n t ht
    have htIco : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_lt (ht1 j)⟩
    obtain ⟨hx, hy⟩ := ha.2 β hβ t htIco
    simpa only [hx, hy, ← cjGaussianHeightPath_eq hβ htIco z.1.1.1.1] using hz j n t ht
  obtain ⟨hKernel, hTrace⟩ := jacobiDiracKernel_integralTrace_tendstoInMeasure
    hβ hδ hB hW hRow hDriver hConv hControl
  let : StandardBorelSpace CJGaussianArraySample := standardBorel_cjGaussianArraySample
  let : StandardBorelSpace (OneSidedRealPath × OneSidedRealPath) := StandardBorelSpace.prod
  let : StandardBorelSpace Ω := StandardBorelSpace.prod
  exact exists_jacobiBrownianArrayCoupling_of_tendstoInMeasure hβ hδ ν row hRow hB hW
    Prod.snd hDriver hKernel hTrace

/-- The only remaining source input in Theorems 1.7 and 1.8 is the Brownian
operator's phase-count identification. -/
theorem mainTheorems_of_BrownianPhaseCountReference
    {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μB)
    (hW : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μW)
    (hPhase : BrownianPhaseCountReference μB μW) :
    theorem1_7_integer ∧ theorem1_7_real ∧ theorem1_8 := by
  apply mainTheorems_of_BrownianDiracCouplings hB hW _ hPhase
  intro β δ hβ hδ
  obtain ⟨C, hC⟩ := exists_jacobiBrownianArrayCoupling_checked hβ hδ hB hW
  exact ⟨C, fun _ => hC⟩

end SineBetaMom

end
