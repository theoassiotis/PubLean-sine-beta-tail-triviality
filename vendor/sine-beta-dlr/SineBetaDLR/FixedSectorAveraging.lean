module

public import SineBetaDLR.BoundaryIdentification
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Kernel.Composition.RadonNikodym

@[expose] public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal Function ProbabilityTheory

namespace SineBetaDLR

noncomputable section

/-- The conditional KL identity for two Markov kernels over the same finite
base, in the absolutely continuous case needed in (64). -/
theorem klDiv_compProd_eq_lintegral_of_ae_ac {A B : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace.CountableOrCountablyGenerated A B]
    (μ : Measure A) [IsFiniteMeasure μ]
    (K R : Kernel A B) [IsMarkovKernel K] [IsMarkovKernel R]
    (hAC : ∀ᵐ a ∂μ, K a ≪ R a) :
    klDiv (μ ⊗ₘ K) (μ ⊗ₘ R) = ∫⁻ a, klDiv (K a) (R a) ∂μ := by
  rw [klDiv_eq_lintegral_klFun_of_ac (Measure.AbsolutelyContinuous.compProd_right hAC)]
  have hRN := rnDeriv_measure_compProd_right μ K R
  let f : A × B → ℝ≥0∞ := fun p => ENNReal.ofReal (klFun ((K.rnDeriv R p.1 p.2).toReal))
  have hf : Measurable f := by
    unfold f
    fun_prop
  calc
    _ = ∫⁻ p, f p ∂(μ ⊗ₘ R) := by
      apply lintegral_congr_ae
      filter_upwards [hRN] with p hp
      simp only [f, hp]
    _ = _ := by
      rw [Measure.lintegral_compProd hf]
      apply lintegral_congr_ae
      filter_upwards [hAC] with a ha
      rw [klDiv_eq_lintegral_klFun_of_ac ha]
      apply lintegral_congr_ae
      filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := K) (η := R) (a := a)] with b hb
      simp only [f, hb]

/-- Convexity of relative entropy for an averaged kernel and a common
reference. This is the form used on each fixed exterior count sector. -/
theorem klDiv_average_kernel_le {A B : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace.CountableOrCountablyGenerated A B]
    (μ : Measure A) [IsProbabilityMeasure μ] (K : Kernel A B) [IsMarkovKernel K]
    (Q : Measure B) [IsProbabilityMeasure Q] (hAC : ∀ᵐ a ∂μ, K a ≪ Q) :
    klDiv (μ ⊗ₘ K).snd Q ≤ ∫⁻ a, klDiv (K a) Q ∂μ := by
  let R := Kernel.const A Q
  have hProd : (μ ⊗ₘ R).snd = Q := by
    rw [Measure.compProd_const]
    ext b hb
    rw [Measure.snd_apply hb]
    rw [show (Prod.snd ⁻¹' b : Set (A × B)) = univ ×ˢ b by ext x; simp]
    simp
  calc
    _ = klDiv ((μ ⊗ₘ K).map Prod.snd) ((μ ⊗ₘ R).map Prod.snd) := by
      change klDiv (μ ⊗ₘ K).snd Q = klDiv (μ ⊗ₘ K).snd (μ ⊗ₘ R).snd
      rw [hProd]
    _ ≤ klDiv (μ ⊗ₘ K) (μ ⊗ₘ R) := klDiv_map_le _ _ measurable_snd
    _ = _ := klDiv_compProd_eq_lintegral_of_ae_ac μ K R hAC

theorem compProd_restrict_fst {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) [IsFiniteMeasure μ] (K : Kernel A B) [IsMarkovKernel K]
    {s : Set A} (hs : MeasurableSet s) :
    (μ.restrict s) ⊗ₘ K = (μ ⊗ₘ K).restrict (Prod.fst ⁻¹' s) := by
  ext t ht
  rw [Measure.compProd_apply ht, Measure.restrict_apply ht,
    Measure.compProd_apply (ht.inter (measurable_fst hs)), ← lintegral_indicator hs]
  apply lintegral_congr
  intro a
  by_cases ha : a ∈ s
  · rw [indicator_of_mem ha, show Prod.mk a ⁻¹' (t ∩ Prod.fst ⁻¹' s) = Prod.mk a ⁻¹' t by
      ext b; simp [ha]]
  · rw [indicator_of_notMem ha, show Prod.mk a ⁻¹' (t ∩ Prod.fst ⁻¹' s) = ∅ by
      ext b; simp [ha], measure_empty]

/-- The process count event for (63), before any exterior disintegration. -/
def countWindowSector (L : ℝ) (j : ℕ) : Set Configuration :=
  {γ | γ.count (box L) = j}

theorem measurableSet_countWindowSector (L : ℝ) (j : ℕ) :
    MeasurableSet (countWindowSector L j) :=
  measurableSet_eq_fun (Configuration.measurable_count (measurableSet_box L)) measurable_const

/-- Averages over the count law are exactly the sum of the source's
sector weights, including the zero-count sector. -/
theorem tsum_countWindowSector_mul (P : PointProcess) (L : ℝ) (f : ℕ → ℝ≥0∞) :
    (∑' j : ℕ, (P : Measure Configuration) (countWindowSector L j) * f j) =
      ∫⁻ γ, f (γ.count (box L)) ∂(P : Measure Configuration) := by
  let N := fun γ : Configuration => γ.count (box L)
  have hN : Measurable N := Configuration.measurable_count (measurableSet_box L)
  have hMass (j : ℕ) : ((P : Measure Configuration).map N) {j} =
      (P : Measure Configuration) (countWindowSector L j) :=
    Measure.map_apply hN (measurableSet_singleton j)
  change _ = ∫⁻ γ, f (N γ) ∂(P : Measure Configuration)
  rw [← lintegral_map (measurable_of_countable f) hN, lintegral_countable']
  exact tsum_congr fun j => by rw [hMass, mul_comm]

theorem tsum_countWindowSector (P : PointProcess) (L : ℝ) :
    (∑' j : ℕ, (P : Measure Configuration) (countWindowSector L j)) = 1 := by
  simpa using tsum_countWindowSector_mul P L (fun _ => 1)

theorem CanonicalDLR.ae_exteriorGibbs_ac_circularReplacement {β L : ℝ} {P : PointProcess}
    (hD : CanonicalDLR β P) (hL : 0 < L) {r : ℕ → Configuration}
    (hr : ∀ j, r j ∈ Configuration.fibre (box L) j)
    {n : Configuration → ℕ} (hn : Measurable n)
    (hCount : ∀ᵐ γ ∂(P : Measure Configuration),
      n (γ.restrict (box L)ᶜ (intervalWindow L hL).measurable.compl) = γ.count (box L)) :
    ∀ᵐ ξ ∂exteriorMarginal P (intervalWindow L hL),
      exteriorGibbsKernel β (intervalWindow L hL) r hn ξ ≪ circularReplacement β L hL (n ξ) := by
  let Λ := intervalWindow L hL
  filter_upwards [hD.ae_mem_exteriorUniformSet Λ (isCompact_box L) hr hn hCount] with ξ hξ
  obtain ⟨_, hGibbs⟩ := exteriorGibbsMeasure_eq_tilted hD.1 Λ (isCompact_box L) r hn ξ (hr _) hξ
  change exteriorGibbsMeasure β Λ r n ξ ≪ _
  rw [hGibbs]
  exact (tilted_absolutelyContinuous _ _).trans
    (circularReplacement_mutuallyAbsolutelyContinuous hD.1 hL (n ξ)).2

theorem exteriorMarginal_countSector_eq {L : ℝ} {P : PointProcess} (hL : 0 < L)
    {n : Configuration → ℕ} (hn : Measurable n)
    (hCount : ∀ᵐ γ ∂(P : Measure Configuration),
      n (γ.restrict (box L)ᶜ (intervalWindow L hL).measurable.compl) = γ.count (box L)) (j : ℕ) :
    (exteriorMarginal P (intervalWindow L hL)) {ξ | n ξ = j} =
      (P : Measure Configuration) (countWindowSector L j) := by
  rw [exteriorMarginal, Measure.map_apply
    (Configuration.measurable_restrict (intervalWindow L hL).measurable.compl)
    (measurableSet_eq_fun hn measurable_const)]
  apply measure_congr
  filter_upwards [hCount] with γ hγ
  change (n (γ.restrict (box L)ᶜ (intervalWindow L hL).measurable.compl) = j) =
    (γ.count (box L) = j)
  rw [hγ]

/-- The unconditioned sector law, constructed directly from the original
configuration on its count event, with the source's zero-weight convention. -/
def averagedNeutralSectorLaw (P : PointProcess) (β : ℝ) {L : ℝ} (hL : 0 < L) (j : ℕ) :
    Measure Configuration :=
  if (P : Measure Configuration) (countWindowSector L j) = 0 then
    periodicGibbsConfigurationLaw β j
  else ((P : Measure Configuration)[|countWindowSector L j]).map (candidateNeutralConfiguration L hL)

theorem averagedNeutralSectorLaw_probability (P : PointProcess) {β L : ℝ} (hβ : 0 < β)
    (hL : 0 < L) (j : ℕ) : IsProbabilityMeasure (averagedNeutralSectorLaw P β hL j) := by
  unfold averagedNeutralSectorLaw
  split
  · exact periodicGibbsConfigurationLaw_probability hβ j
  · rename_i hMass
    have : IsProbabilityMeasure ((P : Measure Configuration)[|countWindowSector L j]) :=
      cond_isProbabilityMeasure hMass
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_candidateNeutralConfiguration hL).aemeasurable).mpr inferInstance

/-- The normalized Gibbs mixture over a fixed exterior sector is the law
of the actual interior conditioned on the corresponding process count. -/
theorem CanonicalDLR.sectorGibbsAverage_eq {β L : ℝ} {P : PointProcess}
    (hD : CanonicalDLR β P) (hL : 0 < L) {r : ℕ → Configuration}
    (hr : ∀ j, r j ∈ Configuration.fibre (box L) j)
    {n : Configuration → ℕ} (hn : Measurable n)
    (hCount : ∀ᵐ γ ∂(P : Measure Configuration),
      n (γ.restrict (box L)ᶜ (intervalWindow L hL).measurable.compl) = γ.count (box L)) (j : ℕ) :
    (((exteriorMarginal P (intervalWindow L hL))[|{ξ | n ξ = j}]) ⊗ₘ
      exteriorGibbsKernel β (intervalWindow L hL) r hn).snd =
      ((P : Measure Configuration)[|countWindowSector L j]).map
        (fun γ => γ.restrict (box L) (measurableSet_box L)) := by
  let Λ := intervalWindow L hL
  let α := exteriorMarginal P Λ
  let K := exteriorGibbsKernel β Λ r hn
  let : IsMarkovKernel K := exteriorGibbsKernel_markov β Λ r hn
  let E : Set Configuration := {ξ | n ξ = j}
  let Z := fun γ : Configuration => (γ.restrict Λ.carrierᶜ Λ.measurable.compl,
    γ.restrict Λ.carrier Λ.measurable)
  have hE : MeasurableSet E := measurableSet_eq_fun hn measurable_const
  have hZ : Measurable Z := (Configuration.measurable_restrict Λ.measurable.compl).prodMk
    (Configuration.measurable_restrict Λ.measurable)
  have hProj : Z ⁻¹' (Prod.fst ⁻¹' E) =ᵐ[(P : Measure Configuration)] countWindowSector L j := by
    filter_upwards [hCount] with γ hγ
    change (n (γ.restrict Λ.carrierᶜ Λ.measurable.compl) = j) = (γ.count (box L) = j)
    exact congrArg (fun m => m = j) hγ
  have hMass : α E = (P : Measure Configuration) (countWindowSector L j) :=
    exteriorMarginal_countSector_eq hL hn hCount j
  have hJ : (P : Measure Configuration).map Z = α ⊗ₘ K :=
    hD.exteriorInteriorLaw_eq_compProd Λ hr hn hCount
  change ((α[|E]) ⊗ₘ K).map Prod.snd =
    ((P : Measure Configuration)[|countWindowSector L j]).map (Prod.snd ∘ Z)
  rw [ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.compProd_smul_left,
    compProd_restrict_fst α K hE, ← hJ, Measure.restrict_map hZ (measurable_fst hE),
    Measure.restrict_congr_set hProj, Measure.map_smul _ measurable_snd.aemeasurable,
    Measure.map_smul _ (measurable_snd.comp hZ).aemeasurable,
    Measure.map_map measurable_snd hZ, hMass]

/-- The fixed-count neutral dilation acts on the interior and is constant
at the empty configuration in the zero sector. -/
def neutralSectorDilation (L : ℝ) (hL : 0 < L) (j : ℕ) (η : Configuration) : Configuration :=
  if hj : 0 < j then η.dilate ((j : ℝ) / L) (div_pos (Nat.cast_pos.mpr hj) hL)
  else Configuration.empty

theorem measurable_neutralSectorDilation {L : ℝ} (hL : 0 < L) (j : ℕ) :
    Measurable (neutralSectorDilation L hL j) := by
  by_cases hj : 0 < j
  · rw [show neutralSectorDilation L hL j = _ from funext fun η => dite_eq_left hj]
    exact Configuration.measurable_dilate (div_pos (Nat.cast_pos.mpr hj) hL)
  · rw [show neutralSectorDilation L hL j = _ from funext fun η => dite_eq_right hj]
    exact measurable_const

theorem circularReplacement_map_neutralSectorDilation {β L : ℝ} (hL : 0 < L) (j : ℕ) :
    (circularReplacement β L hL j).map (neutralSectorDilation L hL j) =
      periodicGibbsConfigurationLaw β j := by
  by_cases hj : 0 < j
  · rw [show neutralSectorDilation L hL j = _ from funext fun η => dite_eq_left hj]
    exact circularReplacement_map_dilate hL j hj
  · rw [Nat.eq_zero_of_not_pos hj, circularReplacement_zero, periodicGibbsConfigurationLaw_zero,
      Measure.map_dirac' (measurable_neutralSectorDilation hL 0)]
    rfl

/-- Equation (63) on every positive-weight sector, using the checked
exterior Gibbs disintegration and the literal neutral dilation. -/
theorem CanonicalDLR.averagedNeutralSectorLaw_eq_exteriorAverage {β L : ℝ} {P : PointProcess}
    (hD : CanonicalDLR β P) (hL : 0 < L) {r : ℕ → Configuration}
    (hr : ∀ j, r j ∈ Configuration.fibre (box L) j)
    {n : Configuration → ℕ} (hn : Measurable n)
    (hCount : ∀ᵐ γ ∂(P : Measure Configuration),
      n (γ.restrict (box L)ᶜ (intervalWindow L hL).measurable.compl) = γ.count (box L))
    (j : ℕ) (hMass : (P : Measure Configuration) (countWindowSector L j) ≠ 0) :
    averagedNeutralSectorLaw P β hL j =
      ((((exteriorMarginal P (intervalWindow L hL))[|{ξ | n ξ = j}]) ⊗ₘ
        exteriorGibbsKernel β (intervalWindow L hL) r hn).snd).map (neutralSectorDilation L hL j) := by
  rw [hD.sectorGibbsAverage_eq hL hr hn hCount, averagedNeutralSectorLaw, ite_eq_right hMass,
    Measure.map_map (measurable_neutralSectorDilation hL j)
      (Configuration.measurable_restrict (measurableSet_box L))]
  apply Measure.map_congr
  filter_upwards [ae_cond_mem (measurableSet_countWindowSector L j) (μ := (P : Measure Configuration))]
    with γ hγ
  change γ.count (box L) = j at hγ
  simp only [candidateNeutralConfiguration, Function.comp_apply, neutralSectorDilation, hγ]

/-- The single-sector inequality whose sum is equation (64). -/
theorem CanonicalDLR.weighted_klDiv_averagedNeutralSectorLaw_le {β L : ℝ} {P : PointProcess}
    (hD : CanonicalDLR β P) (hL : 0 < L) {r : ℕ → Configuration}
    (hr : ∀ j, r j ∈ Configuration.fibre (box L) j)
    {n : Configuration → ℕ} (hn : Measurable n)
    (hCount : ∀ᵐ γ ∂(P : Measure Configuration),
      n (γ.restrict (box L)ᶜ (intervalWindow L hL).measurable.compl) = γ.count (box L)) (j : ℕ) :
    (P : Measure Configuration) (countWindowSector L j) *
      klDiv (averagedNeutralSectorLaw P β hL j) (periodicGibbsConfigurationLaw β j) ≤
      ∫⁻ ξ in {ξ | n ξ = j}, klDiv (exteriorGibbsMeasure β (intervalWindow L hL) r n ξ)
        (circularReplacement β L hL (n ξ)) ∂exteriorMarginal P (intervalWindow L hL) := by
  let p := (P : Measure Configuration) (countWindowSector L j)
  by_cases hp : p = 0
  · change p * _ ≤ _
    rw [hp, zero_mul]
    exact zero_le
  let α := exteriorMarginal P (intervalWindow L hL)
  let E : Set Configuration := {ξ | n ξ = j}
  let K := exteriorGibbsKernel β (intervalWindow L hL) r hn
  let R := circularReplacement β L hL j
  let μ := α[|E]
  have hE : MeasurableSet E := measurableSet_eq_fun hn measurable_const
  have hMass : α E = p := exteriorMarginal_countSector_eq hL hn hCount j
  have : IsProbabilityMeasure μ := cond_isProbabilityMeasure (by simpa only [hMass] using hp)
  have : IsMarkovKernel K := exteriorGibbsKernel_markov β (intervalWindow L hL) r hn
  have : IsProbabilityMeasure R := circularReplacement_probability hD.1 hL j
  have hAC : ∀ᵐ ξ ∂μ, K ξ ≪ R := by
    filter_upwards [ae_cond_mem hE (μ := α),
      (cond_absolutelyContinuous (μ := α) (s := E)).ae_le
        (hD.ae_exteriorGibbs_ac_circularReplacement hL hr hn hCount)] with ξ hξ ha
    change n ξ = j at hξ
    simpa only [R, hξ] using ha
  have hG (ξ : Configuration) : K ξ = exteriorGibbsMeasure β (intervalWindow L hL) r n ξ := rfl
  have hBound : klDiv (averagedNeutralSectorLaw P β hL j) (periodicGibbsConfigurationLaw β j) ≤
      ∫⁻ ξ, klDiv (K ξ) R ∂μ := by
    rw [hD.averagedNeutralSectorLaw_eq_exteriorAverage hL hr hn hCount j hp,
      ← circularReplacement_map_neutralSectorDilation hL j]
    exact (klDiv_map_le _ _ (measurable_neutralSectorDilation hL j)).trans
      (klDiv_average_kernel_le μ K R hAC)
  change p * _ ≤ ∫⁻ ξ in E, _ ∂α
  refine (mul_le_mul' (le_refl p) hBound).trans_eq ?_
  have hInt : (∫⁻ ξ, klDiv (K ξ) R ∂μ) =
      ∫⁻ ξ, klDiv (K ξ) (circularReplacement β L hL (n ξ)) ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [ae_cond_mem hE (μ := α)] with ξ hξ
    change n ξ = j at hξ
    simp only [R, hξ]
  rw [hInt]
  dsimp only [μ, ProbabilityTheory.cond]
  rw [lintegral_smul_measure, smul_eq_mul, hMass, ← mul_assoc,
    ENNReal.mul_inv_cancel hp (measure_ne_top _ _), one_mul]
  rfl

/-- Equation (64), including the exact weights of null and non-null sectors. -/
theorem CanonicalDLR.tsum_weighted_klDiv_averagedNeutralSectorLaw_le {β L : ℝ} {P : PointProcess}
    (hD : CanonicalDLR β P) (hL : 0 < L) {r : ℕ → Configuration}
    (hr : ∀ j, r j ∈ Configuration.fibre (box L) j)
    {n : Configuration → ℕ} (hn : Measurable n)
    (hCount : ∀ᵐ γ ∂(P : Measure Configuration),
      n (γ.restrict (box L)ᶜ (intervalWindow L hL).measurable.compl) = γ.count (box L)) :
    (∑' j : ℕ, (P : Measure Configuration) (countWindowSector L j) *
      klDiv (averagedNeutralSectorLaw P β hL j) (periodicGibbsConfigurationLaw β j)) ≤
      circularConditionalEntropy P β hL r n := by
  let E := fun j : ℕ => {ξ : Configuration | n ξ = j}
  let f := fun ξ => klDiv (exteriorGibbsMeasure β (intervalWindow L hL) r n ξ)
    (circularReplacement β L hL (n ξ))
  have hE (j : ℕ) : MeasurableSet (E j) := measurableSet_eq_fun hn measurable_const
  have hUnion : (⋃ j : ℕ, E j) = univ := by
    ext ξ
    simp [E]
  have hDis : Pairwise (Disjoint on E) := by
    intro a b hab
    apply Set.disjoint_left.mpr
    intro ξ ha hb
    exact hab (ha.symm.trans hb)
  calc
    _ ≤ ∑' j, ∫⁻ ξ in E j, f ξ ∂exteriorMarginal P (intervalWindow L hL) :=
      ENNReal.tsum_le_tsum fun j => hD.weighted_klDiv_averagedNeutralSectorLaw_le hL hr hn hCount j
    _ = _ := by
      rw [← lintegral_iUnion hE hDis, hUnion, Measure.restrict_univ]
      rfl

end
end SineBetaDLR
end
