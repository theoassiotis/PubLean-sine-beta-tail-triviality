module

public import SineBetaDLR.CircularGibbs
public import SineBetaDLR.CircularLift
public import SineBetaDLR.DilationLaws
public import Mathlib.Probability.Kernel.Composition.Prod

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal

namespace SineBetaDLR

noncomputable section

theorem binomial_uncenteredCircularWindow_eq (N : ℕ) (hN : 0 < N) (n : ℕ) :
    binomial (uncenteredCircularWindow N hN) n =
      binomial (intervalWindow (N : ℝ) (Nat.cast_pos.mpr hN)) n := by
  change (independentCoordinates n (uniformOn (Ico 0 (N : ℝ)))).map Configuration.ofTuple =
    (independentCoordinates n (uniformOn (box N))).map Configuration.ofTuple
  rw [box_of_pos (Nat.cast_pos.mpr hN)]
  have h := Ico_ae_eq_Icc (μ := (volume : Measure ℝ)) (a := (0 : ℝ)) (b := (N : ℝ))
  have hU : uniformOn (Ico 0 (N : ℝ)) = uniformOn (Icc 0 (N : ℝ)) := by
    rw [uniformOn, uniformOn, measure_congr h, Measure.restrict_congr_set h]
  rw [hU]

/-- Rescaled circular replacement of Section 6, with a separate zero sector. -/
def circularReplacement (β L : ℝ) (hL : 0 < L) (N : ℕ) : Measure Configuration :=
  if hN : 0 < N then
    (periodicGibbsConfigurationLaw β N).map
      (Configuration.dilate (L / N) (div_pos hL (Nat.cast_pos.mpr hN)))
  else Measure.dirac Configuration.empty

@[simp] theorem circularReplacement_zero (β L : ℝ) (hL : 0 < L) :
    circularReplacement β L hL 0 = Measure.dirac Configuration.empty := by
  simp [circularReplacement]

theorem circularReplacement_probability {β L : ℝ} (hβ : 0 < β) (hL : 0 < L) (N : ℕ) :
    IsProbabilityMeasure (circularReplacement β L hL N) := by
  unfold circularReplacement
  split
  · have := periodicGibbsConfigurationLaw_probability hβ N
    exact (Measure.isProbabilityMeasure_map_iff
      (Configuration.measurable_dilate (div_pos hL (Nat.cast_pos.mpr (by assumption)))).aemeasurable).mpr
      inferInstance
  · infer_instance

theorem circularReplacement_mutuallyAbsolutelyContinuous {β L : ℝ}
    (hβ : 0 < β) (hL : 0 < L) (N : ℕ) :
    circularReplacement β L hL N ≪ binomial (intervalWindow L hL) N ∧
      binomial (intervalWindow L hL) N ≪ circularReplacement β L hL N := by
  by_cases hN : 0 < N
  · have ha : 0 < L / (N : ℝ) := div_pos hL (Nat.cast_pos.mpr hN)
    have hMap := binomial_intervalWindow_map_dilate ha (Nat.cast_pos.mpr hN) N
    have hProd : L / (N : ℝ) * N = L := div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')
    rw [show binomial (intervalWindow (L / (N : ℝ) * N) (mul_pos ha (Nat.cast_pos.mpr hN))) N =
      binomial (intervalWindow L hL) N from by simp only [hProd]] at hMap
    rw [← hMap, ← binomial_uncenteredCircularWindow_eq N hN N,
      circularReplacement, dite_eq_left hN]
    exact ⟨(periodicGibbsConfigurationLaw_absolutelyContinuous_binomial β N hN).map
        (Configuration.measurable_dilate ha),
      (binomial_absolutelyContinuous_periodicGibbsConfigurationLaw hβ N hN).map
        (Configuration.measurable_dilate ha)⟩
  · have : N = 0 := by omega
    subst N
    rw [circularReplacement_zero, binomial_zero]
    exact ⟨Measure.AbsolutelyContinuous.rfl, Measure.AbsolutelyContinuous.rfl⟩

theorem ae_circularReplacement_mem_fibre {β L : ℝ} (hβ : 0 < β) (hL : 0 < L) (N : ℕ) :
    ∀ᵐ η ∂circularReplacement β L hL N, η ∈ Configuration.fibre (box L) N :=
  (circularReplacement_mutuallyAbsolutelyContinuous hβ hL N).1.ae_le
    (ae_binomial_mem_fibre (intervalWindow L hL) N)

theorem circularReplacement_map_dilate {β L : ℝ} (hL : 0 < L) (N : ℕ) (hN : 0 < N) :
    (circularReplacement β L hL N).map
      (Configuration.dilate ((N : ℝ) / L) (div_pos (Nat.cast_pos.mpr hN) hL)) =
      periodicGibbsConfigurationLaw β N := by
  have ha : 0 < L / (N : ℝ) := div_pos hL (Nat.cast_pos.mpr hN)
  rw [circularReplacement, dite_eq_left hN,
    Measure.map_map (Configuration.measurable_dilate (div_pos (Nat.cast_pos.mpr hN) hL))
      (Configuration.measurable_dilate ha)]
  have hId : Configuration.dilate ((N : ℝ) / L) (div_pos (Nat.cast_pos.mpr hN) hL) ∘
      Configuration.dilate (L / N) ha = id := by
    funext γ
    simpa only [Function.comp_apply, inv_div, id_eq] using Configuration.dilate_inverse ha γ
  rw [hId, Measure.map_id]

/-- Resample with the fixed-count circular law in the observed count sector. -/
def circularReplacementKernel (β : ℝ) {L : ℝ} (hL : 0 < L)
    (n : Configuration → ℕ) (hn : Measurable n) : Kernel Configuration Configuration where
  toFun ξ := circularReplacement β L hL (n ξ)
  measurable' := (measurable_of_countable (circularReplacement β L hL)).comp hn

theorem circularReplacementKernel_markov {β L : ℝ} (hβ : 0 < β) (hL : 0 < L)
    (n : Configuration → ℕ) (hn : Measurable n) :
    IsMarkovKernel (circularReplacementKernel β hL n hn) :=
  ⟨fun ξ => circularReplacement_probability hβ hL (n ξ)⟩

/-- Definition 6.1 on the full configuration and its independent
fixed-count replacement. -/
def circularReplacementJoint (P : PointProcess) (β : ℝ) {L : ℝ} (hL : 0 < L) :
    Measure (Configuration × Configuration) :=
  (P : Measure Configuration) ⊗ₘ
    circularReplacementKernel β hL (fun γ => γ.count (box L))
      (Configuration.measurable_count (intervalWindow L hL).measurable)

/-- The three-coordinate form of the replacement law. Its two interior laws
are conditionally independent given the exterior. -/
def circularReplacementTriple (P : PointProcess) (β : ℝ) {L : ℝ} (hL : 0 < L)
    (r : ℕ → Configuration) {n : Configuration → ℕ} (hn : Measurable n) :
    Measure (Configuration × Configuration × Configuration) :=
  (exteriorMarginal P (intervalWindow L hL)) ⊗ₘ
    (exteriorGibbsKernel β (intervalWindow L hL) r hn ×ₖ circularReplacementKernel β hL n hn)

theorem CanonicalDLR.circularReplacementJoint_map {β L : ℝ} {P : PointProcess}
    (hP : CanonicalDLR β P) (hL : 0 < L)
    {r : ℕ → Configuration} (hr : ∀ j, r j ∈ Configuration.fibre (box L) j)
    {n : Configuration → ℕ} (hn : Measurable n)
    (hCount : ∀ᵐ γ ∂(P : Measure Configuration),
      n (γ.restrict (box L)ᶜ (intervalWindow L hL).measurable.compl) = γ.count (box L)) :
    (circularReplacementJoint P β hL).map (fun p =>
      (p.1.restrict (box L)ᶜ (intervalWindow L hL).measurable.compl,
        p.1.restrict (box L) (intervalWindow L hL).measurable, p.2)) =
      circularReplacementTriple P β hL r hn := by
  let Λ := intervalWindow L hL
  let j := fun γ : Configuration =>
    (γ.restrict Λ.carrierᶜ Λ.measurable.compl, γ.restrict Λ.carrier Λ.measurable)
  have hj : Measurable j := (Configuration.measurable_restrict Λ.measurable.compl).prodMk
    (Configuration.measurable_restrict Λ.measurable)
  let H : Configuration × Configuration → Configuration × Configuration × Configuration :=
    fun p => ((j p.1).1, (j p.1).2, p.2)
  have hH : Measurable H := (hj.fst.comp measurable_fst).prodMk
    ((hj.snd.comp measurable_fst).prodMk measurable_snd)
  let R := circularReplacementKernel β hL n hn
  let K := exteriorGibbsKernel β Λ r hn
  have hR : IsMarkovKernel R := circularReplacementKernel_markov hP.1 hL n hn
  let R₀ := circularReplacementKernel β hL (fun γ => γ.count Λ.carrier)
    (Configuration.measurable_count Λ.measurable)
  have hR₀ : IsMarkovKernel R₀ :=
    circularReplacementKernel_markov hP.1 hL _ (Configuration.measurable_count Λ.measurable)
  change ((P : Measure Configuration) ⊗ₘ R₀).map H =
    exteriorMarginal P Λ ⊗ₘ (K ×ₖ R)
  ext T hT
  let U : Set ((Configuration × Configuration) × Configuration) :=
    (fun p : (Configuration × Configuration) × Configuration => (p.1.1, p.1.2, p.2)) ⁻¹' T
  have hU : MeasurableSet U := hT.preimage
    (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  let G := fun p : Configuration × Configuration => R p.1 (Prod.mk p ⁻¹' U)
  have hG : Measurable G :=
    (R.comap Prod.fst measurable_fst).measurable_kernel_prodMk_left hU
  rw [Measure.map_apply hH hT, Measure.compProd_apply (hT.preimage hH),
    Measure.compProd_apply hT]
  calc
    _ = ∫⁻ γ, G (j γ) ∂(P : Measure Configuration) := by
      apply lintegral_congr_ae
      filter_upwards [hCount] with γ hc
      have hRval : R₀ γ = R (j γ).1 := by
        change circularReplacement β L hL (γ.count (box L)) =
          circularReplacement β L hL (n (γ.restrict (box L)ᶜ Λ.measurable.compl))
        rw [hc]
      rw [hRval]
      rfl
    _ = ∫⁻ p, G p ∂exteriorInteriorLaw P Λ := (lintegral_map hG hj).symm
    _ = ∫⁻ ξ, ∫⁻ X, G (ξ, X) ∂K ξ ∂exteriorMarginal P Λ := by
      rw [hP.exteriorInteriorLaw_eq_compProd Λ hr hn hCount]
      exact Measure.lintegral_compProd hG
    _ = _ := by
      apply lintegral_congr
      intro ξ
      rw [Kernel.prod_apply' K R ξ (hT.preimage measurable_prodMk_left)]
      rfl

/-- The first intensity of the interval representative is Lebesgue measure
on the fundamental cell, with the length normalization of Section 5.1. -/
theorem periodicGibbsConfigurationLaw_intensity {β : ℝ} (hβ : 0 < β)
    (N : ℕ) (hN : 0 < N) {B : Set ℝ} (hB : MeasurableSet B) :
    (∫⁻ γ, γ.measure B ∂periodicGibbsConfigurationLaw β N) =
      volume (B ∩ box (N : ℝ)) := by
  let P := periodicCircularProcess β hβ N hN
  let s := circularCell N
  let t := -(N : ℝ) / 2
  let f := fun x : ℝ => x - t
  have hC : MeasurableSet s := measurableSet_Ico
  have hf : Measurable f := measurable_id.sub_const _
  have hS : f ⁻¹' Ico 0 (N : ℝ) = s := by
    ext x
    change (0 ≤ x - (-(N : ℝ) / 2) ∧ x - (-(N : ℝ) / 2) < N) ↔
      -(N : ℝ) / 2 ≤ x ∧ x < N / 2
    constructor
    · exact fun ⟨h₁, h₂⟩ => ⟨by linarith, by linarith⟩
    · exact fun ⟨h₁, h₂⟩ => ⟨by linarith, by linarith⟩
  have hShift : volume (f ⁻¹' (B ∩ Ico 0 (N : ℝ))) =
      volume (B ∩ Ico 0 (N : ℝ)) := by
    simpa only [f, sub_eq_add_neg] using
      measure_preimage_add_right (volume : Measure ℝ) (-t) (B ∩ Ico 0 (N : ℝ))
  have hMap : periodicGibbsConfigurationLaw β N =
      (P : Measure Configuration).map (fun γ => (γ.restrict s hC).translate t) := by
    rw [periodicGibbsConfigurationLaw_eq_translated_circular β N hN,
      ← periodicCircularLaw_restrict_cell β N hN]
    exact Measure.map_map (Configuration.measurable_translate t)
      (Configuration.measurable_restrict hC)
  have hEval (γ : Configuration) :
      ((γ.restrict s hC).translate t).measure B =
        γ.measure (f ⁻¹' (B ∩ Ico 0 (N : ℝ))) := by
    change ((γ.measure.restrict s).map f) B = _
    rw [Measure.map_apply hf hB, Measure.restrict_apply (hf hB), preimage_inter, hS]
  have hFunc : Measurable (fun γ : Configuration => (γ.restrict s hC).translate t) :=
    (Configuration.measurable_translate t).comp (Configuration.measurable_restrict hC)
  rw [hMap, lintegral_map (Configuration.measurable_apply hB) hFunc]
  simp only [hEval]
  rw [← intensityMeasure_apply P (hf (hB.inter measurableSet_Ico)),
    periodicCircularProcess_intensity_eq_volume β hβ N hN, hShift,
    box_of_pos (Nat.cast_pos.mpr hN)]
  exact measure_congr (EventuallyEqSet.inter EventuallyEq.rfl Ico_ae_eq_Icc)

theorem circularReplacement_intensity {β L : ℝ} (hβ : 0 < β) (hL : 0 < L) (N : ℕ)
    {B : Set ℝ} (hB : MeasurableSet B) :
    (∫⁻ γ, γ.measure B ∂circularReplacement β L hL N) =
      ENNReal.ofReal ((N : ℝ) / L) * volume (B ∩ box L) := by
  by_cases hN : 0 < N
  · let a := L / (N : ℝ)
    have ha : 0 < a := div_pos hL (Nat.cast_pos.mpr hN)
    let f := fun x : ℝ => a * x
    have hf : Measurable f := measurable_id.const_mul _
    rw [circularReplacement, dite_eq_left hN, lintegral_map
      (Configuration.measurable_apply hB) (Configuration.measurable_dilate ha)]
    have hEval (γ : Configuration) : (γ.dilate a ha).measure B = γ.measure (f ⁻¹' B) :=
      Measure.map_apply hf hB
    simp_rw [hEval]
    rw [periodicGibbsConfigurationLaw_intensity hβ N hN (hf hB)]
    have hPre : f ⁻¹' box L = box (N : ℝ) := by
      rw [box_of_pos hL, box_of_pos (Nat.cast_pos.mpr hN)]
      ext x
      change (0 ≤ a * x ∧ a * x ≤ L) ↔ (0 ≤ x ∧ x ≤ (N : ℝ))
      have hProd : a * (N : ℝ) = L := div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')
      rw [← hProd, mul_nonneg_iff_of_pos_left ha, mul_le_mul_iff_right₀ ha]
    rw [← hPre, ← preimage_inter, Real.volume_preimage_mul_left ha.ne',
      abs_of_pos (inv_pos.mpr ha)]
    simp [a, inv_div]
  · have : N = 0 := by omega
    subst N
    rw [circularReplacement_zero, lintegral_dirac' _ (Configuration.measurable_apply hB)]
    simp [Configuration.empty, Configuration.ofTuple]

end

end SineBetaDLR

end
