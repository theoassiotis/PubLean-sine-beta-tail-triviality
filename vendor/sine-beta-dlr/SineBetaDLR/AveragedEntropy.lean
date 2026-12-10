module

public import SineBetaDLR.FibreEntropy
public import SineBetaDLR.DilationMoments

@[expose] public section

open InformationTheory MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal Topology

namespace SineBetaDLR
noncomputable section

/-- The periodic error in a fixed sector, with the zero-sector convention
from Proposition 7.3. -/
def neutralFibrePeriodicError (L : ℝ) (hL : 0 < L) (N : ℕ) (η : Configuration) : ℝ :=
  if hN : 0 < N then
    periodicConfigurationError (N : ℝ)
      (η.dilate ((N : ℝ) / L) (div_pos (Nat.cast_pos.mpr hN) hL))
  else 0

/-- The affine term in (24) on the original-length window. -/
def neutralFibreWeightedStatistic (L : ℝ) (hL : 0 < L) (N : ℕ) (η : Configuration) : ℝ :=
  if hN : 0 < N then
    (((N : ℝ) - L) / (N : ℝ)) * dilationStatistic (N : ℝ)
      (η.dilate ((N : ℝ) / L) (div_pos (Nat.cast_pos.mpr hN) hL))
  else 0

theorem measurable_neutralFibrePeriodicError {L : ℝ} (hL : 0 < L) (N : ℕ) :
    Measurable (neutralFibrePeriodicError L hL N) := by
  by_cases hN : 0 < N
  · have he : neutralFibrePeriodicError L hL N =
        periodicConfigurationError (N : ℝ) ∘ Configuration.dilate ((N : ℝ)/L)
          (div_pos (Nat.cast_pos.mpr hN) hL) := by
      funext η
      simp only [neutralFibrePeriodicError,dite_eq_left hN,Function.comp_apply]
    rw [he]
    exact (measurable_periodicConfigurationError (N : ℝ)).comp (Configuration.measurable_dilate _)
  · have he : neutralFibrePeriodicError L hL N = fun _ : Configuration => (0 : ℝ) := by
      funext η
      simp only [neutralFibrePeriodicError,dite_eq_right hN]
    rw [he]
    exact measurable_const

theorem measurable_neutralFibreWeightedStatistic {L : ℝ} (hL : 0 < L) (N : ℕ) :
    Measurable (neutralFibreWeightedStatistic L hL N) := by
  by_cases hN : 0 < N
  · have he : neutralFibreWeightedStatistic L hL N = fun η : Configuration =>
        (((N : ℝ)-L)/(N : ℝ))*dilationStatistic (N : ℝ)
          (η.dilate ((N : ℝ)/L) (div_pos (Nat.cast_pos.mpr hN) hL)) := by
      funext η
      simp only [neutralFibreWeightedStatistic,dite_eq_left hN]
    rw [he]
    exact ((measurable_dilationStatistic (Nat.cast_pos.mpr hN)).comp
      (Configuration.measurable_dilate _)).const_mul _
  · have he : neutralFibreWeightedStatistic L hL N = fun _ : Configuration => (0 : ℝ) := by
      funext η
      simp only [neutralFibreWeightedStatistic,dite_eq_right hN]
    rw [he]
    exact measurable_const

private theorem measurable_on_count_sector {α : Type*} [MeasurableSpace α]
    {n : α → ℕ} {x : α → Configuration} (hn : Measurable n) (hx : Measurable x)
    {f : ℕ → Configuration → ℝ} (hf : ∀ N, Measurable (f N)) :
    Measurable (fun a => f (n a) (x a)) := by
  intro U hU
  have hPre : (fun a => f (n a) (x a)) ⁻¹' U =
      ⋃ N : ℕ, n ⁻¹' {N} ∩ (f N ∘ x) ⁻¹' U := by
    ext a
    constructor
    · intro ha
      exact mem_iUnion.mpr ⟨n a, rfl, ha⟩
    · intro ha
      obtain ⟨N, hN, hF⟩ := mem_iUnion.mp ha
      change n a = N at hN
      simpa only [mem_preimage, Function.comp_apply, hN] using hF
  rw [hPre]
  exact MeasurableSet.iUnion (fun N => (hn (measurableSet_singleton N)).inter ((hf N).comp hx hU))

def circularConditionalEntropy (P : PointProcess) (β : ℝ) {L : ℝ} (hL : 0 < L)
    (r : ℕ → Configuration) (n : Configuration → ℕ) : ℝ≥0∞ :=
  ∫⁻ ξ, klDiv (exteriorGibbsMeasure β (intervalWindow L hL) r n ξ)
    (circularReplacement β L hL (n ξ)) ∂exteriorMarginal P (intervalWindow L hL)

/-- The four nonnegative terms bounding the signed fibre comparison. -/
def circularEntropyEnvelope (β L : ℝ) (hL : 0 < L) (r : ℕ → Configuration)
    (n : Configuration → ℕ) (p : Configuration × Configuration × Configuration) : ℝ≥0∞ :=
  ENNReal.ofReal (β / 2) *
      ENNReal.ofReal |neutralFibrePeriodicError L hL (n p.1) p.2.1| +
    ENNReal.ofReal (β / 2) *
      ENNReal.ofReal |neutralFibrePeriodicError L hL (n p.1) p.2.2| +
    ENNReal.ofReal β * ENNReal.ofReal |neutralFibreWeightedStatistic L hL (n p.1) p.2.1| +
    ENNReal.ofReal β * ENNReal.ofReal |boundaryPotential L hL r n p|

theorem measurable_circularEntropyEnvelope (β L : ℝ) (hL : 0 < L) (r : ℕ → Configuration)
    {n : Configuration → ℕ} (hn : Measurable n) :
    Measurable (circularEntropyEnvelope β L hL r n) := by
  have hC := hn.comp (measurable_fst : Measurable (Prod.fst :
    Configuration × Configuration × Configuration → Configuration))
  have hX := measurable_on_count_sector hC measurable_snd.fst (measurable_neutralFibrePeriodicError hL)
  have hY := measurable_on_count_sector hC measurable_snd.snd (measurable_neutralFibrePeriodicError hL)
  have hW := measurable_on_count_sector hC measurable_snd.fst (measurable_neutralFibreWeightedStatistic hL)
  have hB := measurable_boundaryPotential L hL r hn
  unfold circularEntropyEnvelope
  simpa only [Real.norm_eq_abs, Pi.add_def, Function.comp_def] using
    (((hX.norm.ennreal_ofReal.const_mul _).add (hY.norm.ennreal_ofReal.const_mul _)).add
      (hW.norm.ennreal_ofReal.const_mul _)).add (hB.norm.ennreal_ofReal.const_mul _)

private theorem ofReal_integral_le_absolute {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ) :
    ENNReal.ofReal (∫ a, f a ∂μ) ≤ ∫⁻ a, ENNReal.ofReal |f a| ∂μ := by
  calc
    _ ≤ ‖∫ a, f a ∂μ‖ₑ := Real.ofReal_le_enorm _
    _ ≤ _ := by simpa only [Real.enorm_eq_ofReal_abs] using
      (enorm_integral_le_lintegral_enorm (μ := μ) f)

private theorem ofReal_integral_integral_le_absolute {α θ : Type*}
    [MeasurableSpace α] [MeasurableSpace θ] (μ : Measure α) (ν : Measure θ)
    (F : α → θ → ℝ) :
    ENNReal.ofReal (∫ x, ∫ y, F x y ∂ν ∂μ) ≤
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal |F x y| ∂ν ∂μ := by
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal |∫ y, F x y ∂ν| ∂μ :=
      ofReal_integral_le_absolute μ _
    _ ≤ _ := lintegral_mono fun x => by
      rw [← Real.enorm_eq_ofReal_abs]
      simpa only [Real.enorm_eq_ofReal_abs] using
        (enorm_integral_le_lintegral_enorm (μ := ν) (F x))

theorem klDiv_exteriorGibbs_le_four_terms {β L : ℝ} (hβ : 0 < β) (hL : 0 < L)
    (r : ℕ → Configuration) {n : Configuration → ℕ} (hn : Measurable n) (ξ : Configuration)
    (hr : r (n ξ) ∈ Configuration.fibre (box L) (n ξ))
    (hξ : ξ ∈ exteriorUniformSet (intervalWindow L hL) r n) :
    let K := exteriorGibbsMeasure β (intervalWindow L hL) r n ξ
    let R := circularReplacement β L hL (n ξ)
    let E := neutralFibrePeriodicError L hL (n ξ)
    let W := neutralFibreWeightedStatistic L hL (n ξ)
    klDiv K R ≤
      ENNReal.ofReal (β / 2) * (∫⁻ X, ENNReal.ofReal |E X| ∂K) +
      ENNReal.ofReal (β / 2) * (∫⁻ Y, ENNReal.ofReal |E Y| ∂R) +
      ENNReal.ofReal β * (∫⁻ X, ENNReal.ofReal |W X| ∂K) +
      ENNReal.ofReal β * (∫⁻ X, ∫⁻ Y, ENNReal.ofReal |boundaryPotential L hL r n (ξ, X, Y)| ∂R ∂K) := by
  let K := exteriorGibbsMeasure β (intervalWindow L hL) r n ξ
  let R := circularReplacement β L hL (n ξ)
  let E := neutralFibrePeriodicError L hL (n ξ)
  let W := neutralFibreWeightedStatistic L hL (n ξ)
  let B := fun X Y => boundaryPotential L hL r n (ξ, X, Y)
  let b := β / 2
  have hb : 0 ≤ b := by positivity
  change klDiv K R ≤ _
  by_cases hN : 0 < n ξ
  · have hc := (klDiv_exteriorGibbs_le_circularReplacement hβ hL r hn ξ hr hξ hN).2
    have hE : E = periodicConfigurationError (n ξ : ℝ) ∘
        Configuration.dilate ((n ξ : ℝ) / L) (div_pos (Nat.cast_pos.mpr hN) hL) := by
      funext X
      simp only [E, neutralFibrePeriodicError, dite_eq_left hN, Function.comp_apply]
    have hW :
        (∫ X, W X ∂K) = (((n ξ : ℝ) - L) / (n ξ : ℝ)) *
          ∫ X, dilationStatistic (n ξ : ℝ)
            (X.dilate ((n ξ : ℝ) / L) (div_pos (Nat.cast_pos.mpr hN) hL)) ∂K := by
      simp only [W, neutralFibreWeightedStatistic, dite_eq_left hN, integral_const_mul]
    let x := -(∫ X, E X ∂K)
    let y := ∫ Y, E Y ∂R
    let w := -(∫ X, W X ∂K)
    let z := ∫ X, ∫ Y, B X Y ∂R ∂K
    have hEq :
        (β / 2) * (-(∫ X, E X ∂K) + (∫ Y, E Y ∂R) -
          (2 * ((n ξ : ℝ) - L) / (n ξ : ℝ)) * (∫ X, dilationStatistic (n ξ : ℝ)
            (X.dilate ((n ξ : ℝ) / L) (div_pos (Nat.cast_pos.mpr hN) hL)) ∂K)) +
          β * z = b * x + b * y + β * w + β * z := by
      dsimp only [b, x, y, w]
      rw [hW, mul_div_assoc]
      ring
    have hc' : klDiv K R ≤ ENNReal.ofReal (b * x + b * y + β * w + β * z) := by
      rw [← hEq, hE]
      exact hc
    have hx : ENNReal.ofReal x ≤ ∫⁻ X, ENNReal.ofReal |E X| ∂K := by
      dsimp only [x]
      rw [← integral_neg]
      simpa only [Pi.neg_apply,abs_neg] using ofReal_integral_le_absolute K (-E)
    have hw : ENNReal.ofReal w ≤ ∫⁻ X, ENNReal.ofReal |W X| ∂K := by
      dsimp only [w]
      rw [← integral_neg]
      simpa only [Pi.neg_apply,abs_neg] using ofReal_integral_le_absolute K (-W)
    have hParts : ENNReal.ofReal (b * x + b * y + β * w + β * z) ≤
        ENNReal.ofReal (b * x) + ENNReal.ofReal (b * y) +
        ENNReal.ofReal (β * w) + ENNReal.ofReal (β * z) :=
      ENNReal.ofReal_add_le.trans (add_le_add_left
        (ENNReal.ofReal_add_le.trans (add_le_add_left ENNReal.ofReal_add_le _)) _)
    apply hc'.trans (hParts.trans _)
    simp only [ENNReal.ofReal_mul hb, ENNReal.ofReal_mul hβ.le]
    exact add_le_add (add_le_add (add_le_add (by gcongr) (by
      gcongr
      exact ofReal_integral_le_absolute R E)) (by gcongr)) (by
      gcongr
      exact ofReal_integral_integral_le_absolute K R B)
  · rw [klDiv_exteriorGibbs_circularReplacement_zero hβ hL r hn ξ hr hξ (Nat.eq_zero_of_not_pos hN)]
    exact zero_le

theorem lintegral_circularEntropyEnvelope_sector {β L : ℝ}
    (hβ : 0 < β) (hL : 0 < L) (r : ℕ → Configuration)
    {n : Configuration → ℕ} (hn : Measurable n) (ξ : Configuration) :
    let K := exteriorGibbsMeasure β (intervalWindow L hL) r n ξ
    let R := circularReplacement β L hL (n ξ)
    let E := neutralFibrePeriodicError L hL (n ξ)
    let W := neutralFibreWeightedStatistic L hL (n ξ)
    (∫⁻ p, circularEntropyEnvelope β L hL r n (ξ, p) ∂K.prod R) =
      ENNReal.ofReal (β / 2) * (∫⁻ X, ENNReal.ofReal |E X| ∂K) +
      ENNReal.ofReal (β / 2) * (∫⁻ Y, ENNReal.ofReal |E Y| ∂R) +
      ENNReal.ofReal β * (∫⁻ X, ENNReal.ofReal |W X| ∂K) +
      ENNReal.ofReal β * (∫⁻ X, ∫⁻ Y, ENNReal.ofReal |boundaryPotential L hL r n (ξ, X, Y)| ∂R ∂K) := by
  dsimp only
  let K := exteriorGibbsMeasure β (intervalWindow L hL) r n ξ
  let R := circularReplacement β L hL (n ξ)
  let _ : IsProbabilityMeasure K := (exteriorGibbsKernel_markov β (intervalWindow L hL) r hn).isProbabilityMeasure ξ
  let _ : IsProbabilityMeasure R := circularReplacement_probability hβ hL (n ξ)
  let E := fun X => ENNReal.ofReal |neutralFibrePeriodicError L hL (n ξ) X|
  let W := fun X => ENNReal.ofReal |neutralFibreWeightedStatistic L hL (n ξ) X|
  let B := fun p : Configuration × Configuration => ENNReal.ofReal |boundaryPotential L hL r n (ξ,p)|
  let b := ENNReal.ofReal (β / 2)
  let c := ENNReal.ofReal β
  have hE : Measurable E := by simpa only [E, Real.norm_eq_abs] using
    (measurable_neutralFibrePeriodicError hL (n ξ)).norm.ennreal_ofReal
  have hW : Measurable W := by simpa only [W, Real.norm_eq_abs] using
    (measurable_neutralFibreWeightedStatistic hL (n ξ)).norm.ennreal_ofReal
  have hB : Measurable B := by simpa only [B, Real.norm_eq_abs, Function.comp_apply, id_eq] using
    ((measurable_boundaryPotential L hL r hn).comp
      (measurable_const.prodMk measurable_id)).norm.ennreal_ofReal
  change (∫⁻ p : Configuration × Configuration, b * E p.1 + b * E p.2 + c * W p.1 + c * B p
      ∂K.prod R) =
    b * (∫⁻ X, E X ∂K) + b * (∫⁻ Y, E Y ∂R) + c * (∫⁻ X, W X ∂K) +
      c * (∫⁻ X, ∫⁻ Y, B (X,Y) ∂R ∂K)
  have hEX : Measurable (fun p : Configuration × Configuration => E p.1) := hE.comp measurable_fst
  have hEY : Measurable (fun p : Configuration × Configuration => E p.2) := hE.comp measurable_snd
  have hWX : Measurable (fun p : Configuration × Configuration => W p.1) := hW.comp measurable_fst
  have h₁ : Measurable (fun p : Configuration × Configuration => b*E p.1) := (hE.comp measurable_fst).const_mul b
  have h₂ : Measurable (fun p : Configuration × Configuration => b*E p.2) := (hE.comp measurable_snd).const_mul b
  have h₃ : Measurable (fun p : Configuration × Configuration => c*W p.1) := (hW.comp measurable_fst).const_mul c
  have hAdd₃ := lintegral_add_left (μ := K.prod R) ((h₁.add h₂).add h₃) (fun p => c * B p)
  have hAdd₂ := lintegral_add_left (μ := K.prod R) (h₁.add h₂) (fun p => c * W p.1)
  have hAdd₁ := lintegral_add_left (μ := K.prod R) h₁ (fun p => b * E p.2)
  simp only [Pi.add_apply] at hAdd₃ hAdd₂
  rw [hAdd₃, hAdd₂, hAdd₁, lintegral_const_mul _ hEX,
    lintegral_const_mul _ hEY, lintegral_const_mul _ hWX,
    lintegral_const_mul _ hB, lintegral_prod _ hB.aemeasurable,
    lintegral_prod _ hEX.aemeasurable,
    lintegral_prod _ hEY.aemeasurable,
    lintegral_prod _ hWX.aemeasurable]
  simp

/-- Average (56) over the good exterior law. The four observables are
integrated against the conditionally independent triple law. -/
theorem CanonicalDLR.circularConditionalEntropy_le_envelope {β L : ℝ} {P : PointProcess}
    (hP : CanonicalDLR β P) (hL : 0 < L) (r : ℕ → Configuration)
    (hr : ∀ j, r j ∈ Configuration.fibre (box L) j)
    {n : Configuration → ℕ} (hn : Measurable n)
    (hCount : ∀ᵐ γ ∂(P : Measure Configuration),
      n (γ.restrict (box L)ᶜ (intervalWindow L hL).measurable.compl) = γ.count (box L)) :
    circularConditionalEntropy P β hL r n ≤
      ∫⁻ p, circularEntropyEnvelope β L hL r n p ∂circularReplacementTriple P β hL r hn := by
  let Λ := intervalWindow L hL
  let K := exteriorGibbsKernel β Λ r hn
  let R := circularReplacementKernel β hL n hn
  let _ : IsMarkovKernel K := exteriorGibbsKernel_markov β Λ r hn
  let _ : IsMarkovKernel R := circularReplacementKernel_markov hP.1 hL n hn
  have hB := measurable_circularEntropyEnvelope β L hL r hn
  unfold circularConditionalEntropy circularReplacementTriple
  rw [Measure.lintegral_compProd hB]
  apply lintegral_mono_ae
  filter_upwards [hP.ae_mem_exteriorUniformSet Λ (isCompact_box L) hr hn hCount] with ξ hξ
  change klDiv (K ξ) (R ξ) ≤
    ∫⁻ p, circularEntropyEnvelope β L hL r n (ξ,p) ∂(K ×ₖ R) ξ
  rw [Kernel.prod_apply]
  change klDiv (exteriorGibbsMeasure β (intervalWindow L hL) r n ξ) (circularReplacement β L hL (n ξ)) ≤
    ∫⁻ p, circularEntropyEnvelope β L hL r n (ξ,p)
      ∂(exteriorGibbsMeasure β (intervalWindow L hL) r n ξ).prod (circularReplacement β L hL (n ξ))
  rw [lintegral_circularEntropyEnvelope_sector hP.1 hL r hn ξ]
  exact klDiv_exteriorGibbs_le_four_terms hP.1 hL r hn ξ (hr _) hξ


/-- The exact four-term expectation, valid without finiteness assumptions
because every term is nonnegative. -/
theorem lintegral_circularEntropyEnvelope (β L : ℝ) (hL : 0 < L) (r : ℕ → Configuration)
    {n : Configuration → ℕ} (hn : Measurable n)
    (μ : Measure (Configuration × Configuration × Configuration)) :
    (∫⁻ p, circularEntropyEnvelope β L hL r n p ∂μ) =
      ENNReal.ofReal (β/2)*(∫⁻ p, ENNReal.ofReal |neutralFibrePeriodicError L hL (n p.1) p.2.1| ∂μ) +
      ENNReal.ofReal (β/2)*(∫⁻ p, ENNReal.ofReal |neutralFibrePeriodicError L hL (n p.1) p.2.2| ∂μ) +
      ENNReal.ofReal β*(∫⁻ p, ENNReal.ofReal |neutralFibreWeightedStatistic L hL (n p.1) p.2.1| ∂μ) +
      ENNReal.ofReal β*(∫⁻ p, ENNReal.ofReal |boundaryPotential L hL r n p| ∂μ) := by
  let T := Configuration × Configuration × Configuration
  let f₁ := fun p : T => ENNReal.ofReal |neutralFibrePeriodicError L hL (n p.1) p.2.1|
  let f₂ := fun p : T => ENNReal.ofReal |neutralFibrePeriodicError L hL (n p.1) p.2.2|
  let f₃ := fun p : T => ENNReal.ofReal |neutralFibreWeightedStatistic L hL (n p.1) p.2.1|
  let f₄ := fun p : T => ENNReal.ofReal |boundaryPotential L hL r n p|
  let b := ENNReal.ofReal (β/2)
  let c := ENNReal.ofReal β
  have hC : Measurable (fun p : T => n p.1) := hn.comp measurable_fst
  have hX := measurable_on_count_sector hC measurable_snd.fst (measurable_neutralFibrePeriodicError hL)
  have hY := measurable_on_count_sector hC measurable_snd.snd (measurable_neutralFibrePeriodicError hL)
  have hW := measurable_on_count_sector hC measurable_snd.fst (measurable_neutralFibreWeightedStatistic hL)
  have hm₁ : Measurable f₁ := by simpa only [f₁,Real.norm_eq_abs] using hX.norm.ennreal_ofReal
  have hm₂ : Measurable f₂ := by simpa only [f₂,Real.norm_eq_abs] using hY.norm.ennreal_ofReal
  have hm₃ : Measurable f₃ := by simpa only [f₃,Real.norm_eq_abs] using hW.norm.ennreal_ofReal
  have hm₄ : Measurable f₄ := by simpa only [f₄,Real.norm_eq_abs] using (measurable_boundaryPotential L hL r hn).norm.ennreal_ofReal
  have h₁ : Measurable (fun p : T => b*f₁ p) := hm₁.const_mul b
  have h₂ : Measurable (fun p : T => b*f₂ p) := hm₂.const_mul b
  have h₃ : Measurable (fun p : T => c*f₃ p) := hm₃.const_mul c
  have h₁₂ : Measurable (fun p : T => b*f₁ p+b*f₂ p) := h₁.add h₂
  have h₁₂₃ : Measurable (fun p : T => b*f₁ p+b*f₂ p+c*f₃ p) := h₁₂.add h₃
  change (∫⁻ p : T, b*f₁ p+b*f₂ p+c*f₃ p+c*f₄ p ∂μ) = _
  rw [lintegral_add_left h₁₂₃,lintegral_add_left h₁₂,lintegral_add_left h₁,
    lintegral_const_mul _ hm₁,lintegral_const_mul _ hm₂,lintegral_const_mul _ hm₃,lintegral_const_mul _ hm₄]

/-- Expected four-term form of the exact (56) comparison. No stochastic
estimate on any of the four terms is silently inserted. -/
theorem CanonicalDLR.circularConditionalEntropy_le_four_moments {β L : ℝ} {P : PointProcess}
    (hP : CanonicalDLR β P) (hL : 0 < L) (r : ℕ → Configuration)
    (hr : ∀ j, r j ∈ Configuration.fibre (box L) j)
    {n : Configuration → ℕ} (hn : Measurable n)
    (hCount : ∀ᵐ γ ∂(P : Measure Configuration),
      n (γ.restrict (box L)ᶜ (intervalWindow L hL).measurable.compl) = γ.count (box L)) :
    let μ := circularReplacementTriple P β hL r hn
    circularConditionalEntropy P β hL r n ≤
      ENNReal.ofReal (β/2)*(∫⁻ p, ENNReal.ofReal |neutralFibrePeriodicError L hL (n p.1) p.2.1| ∂μ) +
      ENNReal.ofReal (β/2)*(∫⁻ p, ENNReal.ofReal |neutralFibrePeriodicError L hL (n p.1) p.2.2| ∂μ) +
      ENNReal.ofReal β*(∫⁻ p, ENNReal.ofReal |neutralFibreWeightedStatistic L hL (n p.1) p.2.1| ∂μ) +
      ENNReal.ofReal β*(∫⁻ p, ENNReal.ofReal |boundaryPotential L hL r n p| ∂μ) := by
  have h := hP.circularConditionalEntropy_le_envelope hL r hr hn hCount
  rw [lintegral_circularEntropyEnvelope β L hL r hn] at h
  exact h

/-- A finite real adapter for Proposition 7.3. Each supplied bound is on the
actual observable under the actual replacement triple law. -/
theorem CanonicalDLR.circularConditionalEntropy_le_of_four_bounds {β L : ℝ} {P : PointProcess}
    (hP : CanonicalDLR β P) (hL : 0 < L) (r : ℕ → Configuration)
    (hr : ∀ j, r j ∈ Configuration.fibre (box L) j)
    {n : Configuration → ℕ} (hn : Measurable n)
    (hCount : ∀ᵐ γ ∂(P : Measure Configuration),
      n (γ.restrict (box L)ᶜ (intervalWindow L hL).measurable.compl) = γ.count (box L))
    (M₁ M₂ M₃ M₄ : ℝ) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hM₄ : 0 ≤ M₄)
    (h₁ : (∫⁻ p, ENNReal.ofReal |neutralFibrePeriodicError L hL (n p.1) p.2.1|
      ∂circularReplacementTriple P β hL r hn) ≤ ENNReal.ofReal M₁)
    (h₂ : (∫⁻ p, ENNReal.ofReal |neutralFibrePeriodicError L hL (n p.1) p.2.2|
      ∂circularReplacementTriple P β hL r hn) ≤ ENNReal.ofReal M₂)
    (h₃ : (∫⁻ p, ENNReal.ofReal |neutralFibreWeightedStatistic L hL (n p.1) p.2.1|
      ∂circularReplacementTriple P β hL r hn) ≤ ENNReal.ofReal M₃)
    (h₄ : (∫⁻ p, ENNReal.ofReal |boundaryPotential L hL r n p|
      ∂circularReplacementTriple P β hL r hn) ≤ ENNReal.ofReal M₄) :
    circularConditionalEntropy P β hL r n ≤ ENNReal.ofReal
      ((β/2)*M₁+(β/2)*M₂+β*M₃+β*M₄) ∧
      circularConditionalEntropy P β hL r n < ⊤ ∧
      (circularConditionalEntropy P β hL r n).toReal ≤
        (β/2)*M₁+(β/2)*M₂+β*M₃+β*M₄ := by
  have hβ := hP.1
  have hbound := hP.circularConditionalEntropy_le_four_moments hL r hr hn hCount
  have hh : circularConditionalEntropy P β hL r n ≤
      ENNReal.ofReal (β/2)*ENNReal.ofReal M₁+ENNReal.ofReal (β/2)*ENNReal.ofReal M₂+
      ENNReal.ofReal β*ENNReal.ofReal M₃+ENNReal.ofReal β*ENNReal.ofReal M₄ := by
    apply hbound.trans
    gcongr
  have he : ENNReal.ofReal ((β/2)*M₁+(β/2)*M₂+β*M₃+β*M₄) =
      ENNReal.ofReal (β/2)*ENNReal.ofReal M₁+ENNReal.ofReal (β/2)*ENNReal.ofReal M₂+
      ENNReal.ofReal β*ENNReal.ofReal M₃+ENNReal.ofReal β*ENNReal.ofReal M₄ := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
    simp only [ENNReal.ofReal_mul (show 0 ≤ β/2 by positivity),ENNReal.ofReal_mul hβ.le]
  rw [← he] at hh
  refine ⟨hh,hh.trans_lt ENNReal.ofReal_lt_top,?_⟩
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hh

end
end SineBetaDLR
end
