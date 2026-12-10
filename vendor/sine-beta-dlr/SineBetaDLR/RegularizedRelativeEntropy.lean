module

public import SineBetaDLR.GibbsEntropy
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

open Filter InformationTheory MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaDLR

noncomputable section

variable {X : Type*} [MeasurableSpace X]

/-- Entropy controls expectation by the exponential moment of the reference law. -/
theorem integral_le_relativeEntropy_add_log_exp
    {ρ ν : Measure X} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    (hKL : klDiv ρ ν ≠ ⊤) {g : X → ℝ}
    (hg : Integrable g ρ) (hExp : Integrable (fun x => Real.exp (g x)) ν) :
    (∫ x, g x ∂ρ) ≤ (klDiv ρ ν).toReal + Real.log (∫ x, Real.exp (g x) ∂ν) := by
  obtain ⟨hAC, hLLR⟩ := klDiv_ne_top_iff.mp hKL
  let _ := isProbabilityMeasure_tilted hExp
  have hACTilt : ρ ≪ ν.tilted g :=
    hAC.trans (absolutelyContinuous_tilted hExp)
  have hNonneg : 0 ≤ ∫ x, llr ρ (ν.tilted g) x ∂ρ := by
    rw [← toReal_klDiv_of_measure_eq hACTilt (by simp)]
    exact ENNReal.toReal_nonneg
  rw [integral_llr_tilted_right hAC hg hExp hLLR,
    ← toReal_klDiv_of_measure_eq hAC (by simp)] at hNonneg
  linarith

/-- The exponential-moment estimate applies before integrability under the candidate
law is known. Truncation gives the moment input for (73). -/
theorem integrable_of_finite_relativeEntropy_of_exp
    {ρ ν : Measure X} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    (hKL : klDiv ρ ν ≠ ⊤) {g : X → ℝ} (hg : Measurable g) (hg₀ : ∀ x, 0 ≤ g x)
    (hExp : Integrable (fun x => Real.exp (g x)) ν) : Integrable g ρ := by
  let gN (n : ℕ) (x : X) := min (g x) (n : ℝ)
  have hN₀ (n : ℕ) (x : X) : 0 ≤ gN n x := le_min (hg₀ x) (by positivity)
  have hNm (n : ℕ) : Measurable (gN n) := hg.min measurable_const
  have hN (n : ℕ) : Integrable (gN n) ρ :=
    (integrable_const (n : ℝ)).mono' (hNm n).aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hN₀ n x)]; exact min_le_right _ _)
  have hExpN (n : ℕ) : Integrable (fun x => Real.exp (gN n x)) ν :=
    hExp.mono' (hNm n).exp.aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_exp.mpr (min_le_left _ _))
  let c := (klDiv ρ ν).toReal + Real.log (∫ x, Real.exp (g x) ∂ν)
  have hBound (n : ℕ) : (∫ x, gN n x ∂ρ) ≤ c := by
    apply (integral_le_relativeEntropy_add_log_exp hKL (hN n) (hExpN n)).trans
    apply add_le_add_right
    apply Real.log_le_log (integral_exp_pos (hExpN n))
    exact integral_mono (hExpN n) hExp fun x => Real.exp_le_exp.mpr (min_le_left _ _)
  refine ⟨hg.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have hEq : (fun x => ‖g x‖ₑ) = fun x => ⨆ n : ℕ, ENNReal.ofReal (gN n x) := by
    funext x
    rw [Real.enorm_eq_ofReal (hg₀ x)]
    refine le_antisymm ?_ (iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _))
    obtain ⟨n, hn⟩ := exists_nat_ge (g x)
    exact le_iSup_of_le n (by rw [show gN n x = g x from min_eq_left hn])
  rw [hEq, lintegral_iSup (fun n => (hNm n).ennreal_ofReal) (fun n m hnm x =>
    ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hnm)))]
  refine lt_of_le_of_lt (b := ENNReal.ofReal c) (iSup_le fun n => ?_) ENNReal.ofReal_lt_top
  rw [← ofReal_integral_eq_lintegral_ofReal (hN n) (Eventually.of_forall (hN₀ n))]
  exact ENNReal.ofReal_le_ofReal (hBound n)

/-- A finite-entropy comparison after changing the reference by an integrable tilt.
The identity keeps the sign of the logarithm of the normalizer in (73). -/
theorem toReal_relativeEntropy_tilted_reference
    {ρ ν : Measure X} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    (hKL : klDiv ρ ν ≠ ⊤) {g : X → ℝ}
    (hg : Integrable g ρ) (hExp : Integrable (fun x => Real.exp (g x)) ν) :
    klDiv ρ (ν.tilted g) ≠ ⊤ ∧
      (klDiv ρ (ν.tilted g)).toReal =
        (klDiv ρ ν).toReal - (∫ x, g x ∂ρ) + Real.log (∫ x, Real.exp (g x) ∂ν) := by
  obtain ⟨hAC, hLLR⟩ := klDiv_ne_top_iff.mp hKL
  let _ := isProbabilityMeasure_tilted hExp
  have hACTilt : ρ ≪ ν.tilted g := hAC.trans (absolutelyContinuous_tilted hExp)
  have hInt := integrable_llr_tilted_right hAC hg hLLR hExp
  refine ⟨klDiv_ne_top_iff.mpr ⟨hACTilt, hInt⟩, ?_⟩
  rw [toReal_klDiv_of_measure_eq hACTilt (by simp), integral_llr_tilted_right hAC hg hExp hLLR,
    toReal_klDiv_of_measure_eq hAC (by simp)]


/-- The likelihood-ratio chain rule holds on the candidate law, where both
factors are finite and positive. -/
theorem ae_llr_reference_chain
    {ρ μ ν : Measure X} [IsFiniteMeasure ρ] [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hρμ : ρ ≪ μ) (hμν : μ ≪ ν) :
    llr ρ ν =ᵐ[ρ] fun x => llr ρ μ x + llr μ ν x := by
  filter_upwards [(hρμ.trans hμν).ae_le (Measure.rnDeriv_mul_rnDeriv hρμ),
    Measure.rnDeriv_pos hρμ, hρμ.ae_le (Measure.rnDeriv_lt_top ρ μ),
    hρμ.ae_le (Measure.rnDeriv_pos hμν),
    (hρμ.trans hμν).ae_le (Measure.rnDeriv_lt_top μ ν)] with x hMul h₁ h₂ h₃ h₄
  simp only [Pi.mul_apply] at hMul
  rw [llr, ← hMul, ENNReal.toReal_mul, Real.log_mul, llr, llr]
  · exact (ENNReal.toReal_pos h₁.ne' h₂.ne).ne'
  · exact (ENNReal.toReal_pos h₃.ne' h₄.ne).ne'

/-- Changing the reference is valid even when the new law puts mass outside
the support of the original law. The log ratio only needs to be integrable
under the candidate. -/
theorem toReal_relativeEntropy_change_reference
    {ρ μ ν : Measure X} [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hKL : klDiv ρ μ ≠ ⊤) (hμν : μ ≪ ν)
    {g : X → ℝ} (hRatio : llr μ ν =ᵐ[ρ] g) (hg : Integrable g ρ) :
    klDiv ρ ν ≠ ⊤ ∧
      (klDiv ρ ν).toReal = (klDiv ρ μ).toReal + ∫ x, g x ∂ρ := by
  obtain ⟨hρμ, hLLR⟩ := klDiv_ne_top_iff.mp hKL
  have hChain : llr ρ ν =ᵐ[ρ] fun x => llr ρ μ x + g x :=
    (ae_llr_reference_chain hρμ hμν).trans (hRatio.mono fun x hx => congrArg (llr ρ μ x + ·) hx)
  have hInt : Integrable (llr ρ ν) ρ := (hLLR.add hg).congr hChain.symm
  have hρν := hρμ.trans hμν
  refine ⟨klDiv_ne_top_iff.mpr ⟨hρν, hInt⟩, ?_⟩
  rw [toReal_klDiv_of_measure_eq hρν (by simp), integral_congr_ae hChain,
    integral_add hLLR hg, toReal_klDiv_of_measure_eq hρμ (by simp)]

/-- The Gibbs log-density ratio on the support of the limiting law. The
regularized law lives on the full ambient space. -/
theorem ae_llr_restrictedGibbs_regularized {base : Measure X} {Ω : Set X}
    (hΩ : MeasurableSet Ω) [NeZero (base.restrict Ω)] {V W : X → ℝ}
    (hV : Measurable V) (hW : Measurable W)
    (hZ : Integrable (fun x => Real.exp (-V x)) (base.restrict Ω))
    (hZW : Integrable (fun x => Real.exp (-W x)) base) :
    let μ := (base.restrict Ω).tilted (fun x => -V x)
    let ν := base.tilted (fun x => -W x)
    let Z := ∫ x in Ω, Real.exp (-V x) ∂base
    let ZW := ∫ x, Real.exp (-W x) ∂base
    μ ≪ ν ∧ llr μ ν =ᵐ[μ] fun x => W x - V x + Real.log (ZW / Z) := by
  let μ := (base.restrict Ω).tilted (fun x => -V x)
  let ν := base.tilted (fun x => -W x)
  let Z := ∫ x in Ω, Real.exp (-V x) ∂base
  let ZW := ∫ x, Real.exp (-W x) ∂base
  have hZ₀ : 0 < Z := integral_exp_pos hZ
  let _ : NeZero base := ⟨fun h => NeZero.ne (base.restrict Ω) (by simp [h])⟩
  have hZW₀ : 0 < ZW := integral_exp_pos hZW
  let f (x : X) := ENNReal.ofReal (Real.exp (-W x) / ZW)
  let d (x : X) := Ω.indicator
    (fun y => ENNReal.ofReal (Real.exp (W y - V y) * (ZW / Z))) x
  have hf : Measurable f := (hW.neg.exp.div_const _).ennreal_ofReal
  have hd : Measurable d :=
    (((hW.sub hV).exp.mul_const _).ennreal_ofReal).indicator hΩ
  have hD : ν.withDensity d = μ := by
    change (base.withDensity f).withDensity d =
      (base.restrict Ω).withDensity (fun x => ENNReal.ofReal (Real.exp (-V x) / Z))
    rw [← withDensity_mul base hf hd, ← withDensity_indicator hΩ]
    congr 1
    funext x
    by_cases hx : x ∈ Ω
    · simp only [Pi.mul_apply, d, indicator_of_mem hx, f]
      rw [← ENNReal.ofReal_mul (div_nonneg (Real.exp_nonneg _) hZW₀.le)]
      congr 1
      calc
        _ = (Real.exp (-W x) * Real.exp (W x - V x)) / Z := by field_simp
        _ = _ := by rw [← Real.exp_add]; congr 2; ring
    · simp [f, d, hx]
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_tilted hZW
  have hAC : μ ≪ ν := hD ▸ withDensity_absolutelyContinuous ν d
  refine ⟨hAC, ?_⟩
  have hRN : μ.rnDeriv ν =ᵐ[ν] d := by
    rw [← hD]
    exact Measure.rnDeriv_withDensity ν hd
  have hMem := (tilted_absolutelyContinuous (base.restrict Ω) (fun x => -V x)).ae_le
    (ae_restrict_mem hΩ)
  filter_upwards [hAC.ae_le hRN, hMem] with x hx hxΩ
  rw [llr, hx]
  dsimp only [d]
  rw [indicator_of_mem hxΩ, ENNReal.toReal_ofReal (by positivity),
    Real.log_mul (Real.exp_pos _).ne' (div_pos hZW₀ hZ₀).ne', Real.log_exp]


/-- A lower-bounded Gibbs potential on a finite-volume region is integrable
under any candidate with finite entropy relative to that Gibbs law. -/
theorem integrable_potential_of_restrictedGibbs_entropy
    {base ρ : Measure X} [IsProbabilityMeasure ρ] {Ω : Set X} (hΩ : MeasurableSet Ω)
    [IsFiniteMeasure (base.restrict Ω)] [NeZero (base.restrict Ω)]
    {V : X → ℝ} (hV : Measurable V) {M : ℝ} (hM : ∀ x ∈ Ω, M ≤ V x)
    (hZ : Integrable (fun x => Real.exp (-V x)) (base.restrict Ω))
    (hKL : klDiv ρ ((base.restrict Ω).tilted (fun x => -V x)) ≠ ⊤) :
    Integrable V ρ := by
  let μ := (base.restrict Ω).tilted (fun x => -V x)
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_tilted hZ
  have hρμ : ρ ≪ μ := (klDiv_ne_top_iff.mp hKL).1
  have hρΩ := (hρμ.trans (tilted_absolutelyContinuous (base.restrict Ω) _)).ae_le
    (ae_restrict_mem hΩ)
  let g (x : X) := max 0 ((V x - M) / 2)
  have hg : Measurable g := measurable_const.max ((hV.sub_const M).div_const 2)
  have hExp : Integrable (fun x => Real.exp (g x)) μ := by
    apply (integrable_tilted_iff hZ _).mpr
    refine (integrable_const (Real.exp (-M))).mono'
      ((hV.neg.exp).mul hg.exp).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hΩ] with x hx
    rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)),
      ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp only [g]
    rw [max_eq_right (by linarith [hM x hx] : 0 ≤ (V x - M) / 2)]
    linarith [hM x hx]
  have hGI := integrable_of_finite_relativeEntropy_of_exp hKL hg (fun x => le_max_left _ _) hExp
  have hInt : Integrable (fun x => 2 * g x + M) ρ :=
    (hGI.const_mul 2).add (integrable_const _)
  refine hInt.congr ?_
  filter_upwards [hρΩ] with x hx
  change 2 * max 0 ((V x - M) / 2) + M = V x
  rw [max_eq_right (by linarith [hM x hx] : 0 ≤ (V x - M) / 2)]
  ring

/-- Exact regularized relative entropy and its limit in (73). The candidate
law lives on the open finite-potential region throughout the passage. -/
theorem regularizedGibbs_relativeEntropy_tendsto
    {base ρ : Measure X} [IsProbabilityMeasure ρ] {Ω : Set X} (hΩ : MeasurableSet Ω)
    [IsFiniteMeasure (base.restrict Ω)] [NeZero (base.restrict Ω)]
    {V : X → ℝ} {W : ℕ → X → ℝ} (hV : Measurable V) (hW : ∀ n, Measurable (W n))
    {M : ℝ} (hB : ∀ n x, x ∈ Ω → M ≤ W n x ∧ W n x ≤ V x)
    (hpt : ∀ x ∈ Ω, Tendsto (fun n => W n x) atTop (𝓝 (V x)))
    (hZ : Integrable (fun x => Real.exp (-V x)) (base.restrict Ω))
    (hZW : ∀ n, Integrable (fun x => Real.exp (-W n x)) base)
    (hZLim : Tendsto (fun n => ∫ x, Real.exp (-W n x) ∂base) atTop
      (𝓝 (∫ x in Ω, Real.exp (-V x) ∂base)))
    (hKL : klDiv ρ ((base.restrict Ω).tilted (fun x => -V x)) ≠ ⊤) :
    let μ := (base.restrict Ω).tilted (fun x => -V x)
    let ν (n : ℕ) := base.tilted (fun x => -W n x)
    let Z := ∫ x in Ω, Real.exp (-V x) ∂base
    let ZW (n : ℕ) := ∫ x, Real.exp (-W n x) ∂base
    (∀ n, klDiv ρ (ν n) ≠ ⊤ ∧
      (klDiv ρ (ν n)).toReal = (klDiv ρ μ).toReal + Real.log (ZW n / Z) +
        ∫ x, (W n x - V x) ∂ρ) ∧
      Tendsto (fun n => (klDiv ρ (ν n)).toReal) atTop (𝓝 (klDiv ρ μ).toReal) := by
  let μ := (base.restrict Ω).tilted (fun x => -V x)
  let ν (n : ℕ) := base.tilted (fun x => -W n x)
  let Z := ∫ x in Ω, Real.exp (-V x) ∂base
  let ZW (n : ℕ) := ∫ x, Real.exp (-W n x) ∂base
  change (∀ n, klDiv ρ (ν n) ≠ ⊤ ∧
    (klDiv ρ (ν n)).toReal = (klDiv ρ μ).toReal + Real.log (ZW n / Z) +
      ∫ x, (W n x - V x) ∂ρ) ∧
    Tendsto (fun n => (klDiv ρ (ν n)).toReal) atTop (𝓝 (klDiv ρ μ).toReal)
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_tilted hZ
  let _ : NeZero base := ⟨fun h => NeZero.ne (base.restrict Ω) (by simp [h])⟩
  have hρμ : ρ ≪ μ := (klDiv_ne_top_iff.mp hKL).1
  have hρΩ := (hρμ.trans (tilted_absolutelyContinuous (base.restrict Ω) _)).ae_le
    (ae_restrict_mem hΩ)
  have hVI := integrable_potential_of_restrictedGibbs_entropy hΩ hV
    (fun x hx => (hB 0 x hx).1.trans (hB 0 x hx).2) hZ hKL
  have hBd (n : ℕ) : ∀ᵐ x ∂ρ, ‖W n x - V x‖ ≤ V x - M := by
    filter_upwards [hρΩ] with x hx
    obtain ⟨h₁, h₂⟩ := hB n x hx
    rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr h₂)]
    linarith
  have hMeas (n : ℕ) : AEStronglyMeasurable (fun x => W n x - V x) ρ :=
    ((hW n).sub hV).aestronglyMeasurable
  have hDom : Integrable (fun x => V x - M) ρ := hVI.sub (integrable_const _)
  have hDiff (n : ℕ) : Integrable (fun x => W n x - V x) ρ :=
    hDom.mono' (hMeas n) (hBd n)
  have hEq (n : ℕ) : klDiv ρ (ν n) ≠ ⊤ ∧
      (klDiv ρ (ν n)).toReal = (klDiv ρ μ).toReal + Real.log (ZW n / Z) +
        ∫ x, (W n x - V x) ∂ρ := by
    let _ : IsProbabilityMeasure (ν n) := isProbabilityMeasure_tilted (hZW n)
    obtain ⟨hμν, hRatio⟩ := ae_llr_restrictedGibbs_regularized hΩ hV (hW n) hZ (hZW n)
    obtain ⟨hFin, hIdentity⟩ := toReal_relativeEntropy_change_reference hKL hμν
      (hρμ.ae_le hRatio) ((hDiff n).add (integrable_const _))
    refine ⟨hFin, ?_⟩
    rw [hIdentity, integral_add (hDiff n) (integrable_const _)]
    simp only [integral_const, probReal_univ, one_smul]
    ring
  refine ⟨hEq, ?_⟩
  simp_rw [(hEq _).2]
  have hConv : ∀ᵐ x ∂ρ, Tendsto (fun n => W n x - V x) atTop (𝓝 ((fun _ : X => (0 : ℝ)) x)) := by
    filter_upwards [hρΩ] with x hx
    simpa using (hpt x hx).sub_const (V x)
  have hI := tendsto_integral_of_dominated_convergence _ hMeas hDom hBd hConv
  have hZ₀ : 0 < Z := integral_exp_pos hZ
  have hQuot := hZLim.div_const Z
  have hLog : Tendsto (fun n => Real.log (ZW n / Z)) atTop (𝓝 0) := by
    change Tendsto (fun n => ZW n / Z) atTop (𝓝 (Z / Z)) at hQuot
    rw [div_self hZ₀.ne'] at hQuot
    simpa only [Real.log_one] using hQuot.log one_ne_zero
  simpa only [integral_zero, add_zero] using (hLog.const_add (klDiv ρ μ).toReal).add hI

end
end SineBetaDLR
end
