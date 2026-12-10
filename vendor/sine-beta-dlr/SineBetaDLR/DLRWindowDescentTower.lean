module

public import SineBetaDLR.DLRWindowDescentBinomial
public import SineBetaDLR.DLRWindowDescentGeometry
public import SineBetaDLR.DLRWindowDescentNormalization
public import SineBetaDLR.ExteriorCountConditional

/-! # Nested-window invariance of a canonical Gibbs update -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal BigOperators ProbabilityTheory

namespace SineBetaDLR
noncomputable section

/-- The interior Gibbs kernel conditions on the original exterior and the
original count. The selected move function of the base point is not needed. -/
def windowDescentInteriorKernel (β : ℝ) (Λ : Window) (r : ℕ → Configuration) :
    Kernel Configuration Configuration :=
  (exteriorCountGibbsKernel β Λ r).comap (exteriorCountDatum Λ) (measurable_exteriorCountDatum Λ)

instance windowDescentInteriorKernel_markov (β : ℝ) (Λ : Window) (r : ℕ → Configuration) :
    IsMarkovKernel (windowDescentInteriorKernel β Λ r) := by
  unfold windowDescentInteriorKernel
  infer_instance

/-- Recombine the sampled interior with the original exterior. -/
def windowDescentGlue (Λ : Window) (p : Configuration × Configuration) : Configuration :=
  p.2.add (p.1.restrict Λ.carrierᶜ Λ.measurable.compl)

private theorem measurable_windowDescentGlue (Λ : Window) : Measurable (windowDescentGlue Λ) :=
  Configuration.measurable_add.comp (measurable_snd.prodMk
    ((Configuration.measurable_restrict Λ.measurable.compl).comp measurable_fst))

/-- The full update glues the sampled interior back to the same exterior. -/
def windowDescentFullKernel (β : ℝ) (Λ : Window) (r : ℕ → Configuration) :
    Kernel Configuration Configuration :=
  (Kernel.id ×ₖ windowDescentInteriorKernel β Λ r).map (windowDescentGlue Λ)

instance windowDescentFullKernel_markov (β : ℝ) (Λ : Window) (r : ℕ → Configuration) :
    IsMarkovKernel (windowDescentFullKernel β Λ r) :=
  Kernel.IsMarkovKernel.map _ (measurable_windowDescentGlue Λ)

theorem windowDescentFullKernel_apply (β : ℝ) (Λ : Window) (r : ℕ → Configuration)
    (γ : Configuration) : windowDescentFullKernel β Λ r γ =
      (windowDescentInteriorKernel β Λ r γ).map
        (fun η => η.add (γ.restrict Λ.carrierᶜ Λ.measurable.compl)) := by
  ext s hs
  have hAdd : Measurable (fun η : Configuration => η.add (γ.restrict Λ.carrierᶜ Λ.measurable.compl)) :=
    Configuration.measurable_add.comp (measurable_id.prodMk measurable_const)
  rw [windowDescentFullKernel, Kernel.map_apply' _ (measurable_windowDescentGlue Λ) _ hs,
    Kernel.id_prod_apply' _ _ ((measurable_windowDescentGlue Λ) hs), Measure.map_apply hAdd hs]
  rfl

/-- Every interior kernel value lives on the observed count fibre. -/
theorem ae_windowDescentInteriorKernel_fibre (β : ℝ) (Λ : Window)
    {r : ℕ → Configuration} (hr : ∀ j, r j ∈ Configuration.fibre Λ.carrier j) (γ : Configuration) :
    ∀ᵐ η ∂windowDescentInteriorKernel β Λ r γ,
      η ∈ Configuration.fibre Λ.carrier (γ.count Λ.carrier) := by
  let ξ := γ.restrict Λ.carrierᶜ Λ.measurable.compl
  let j := γ.count Λ.carrier
  let Z := exteriorPartition β Λ r (fun _ => j) ξ
  change ∀ᵐ η ∂exteriorGibbsMeasure β Λ r (fun _ => j) ξ, η ∈ Configuration.fibre Λ.carrier j
  by_cases hZ : 0 < Z ∧ Z < ⊤
  · unfold exteriorGibbsMeasure
    dsimp only
    rw [ite_eq_left hZ]
    exact ((withDensity_absolutelyContinuous _ _).smul_left _).ae_le (ae_binomial_mem_fibre Λ j)
  · unfold exteriorGibbsMeasure
    dsimp only
    rw [ite_eq_right hZ]
    exact (ae_dirac_iff (Configuration.measurableSet_fibre Λ.measurable j)).mpr (hr j)

theorem IsMoveLimit.windowDescentInteriorKernel_eq {β : ℝ} {Λ : Window} {γ : Configuration}
    {M : Configuration → ℝ} (hM : IsMoveLimit Λ γ M)
    (hZ₀ : 0 < partition β Λ γ M) (hZTop : partition β Λ γ M < ⊤)
    {r : ℕ → Configuration} (hr : ∀ j, r j ∈ Configuration.fibre Λ.carrier j) :
    windowDescentInteriorKernel β Λ r γ = canonicalGibbs β Λ γ M :=
  hM.exteriorGibbsMeasure_eq (n := fun _ => γ.count Λ.carrier) hZ₀ hZTop hr rfl

private theorem measurable_windowDescentMove (U : Window) {M : Configuration → ℝ}
    (hM : Measurable M) (X B : Configuration) : Measurable (windowDescentMove U M X B) := by
  have hAdd : Measurable (fun η : Configuration => η.add B) :=
    Configuration.measurable_add.comp (measurable_id.prodMk measurable_const)
  have hInt : Measurable (fun η => insertionInteraction U U.carrier η B) :=
    (measurable_restricted_logInteraction U.carrier U.carrier U.measurable U.measurable U.bounded
      U.bounded).comp (measurable_id.prodMk measurable_const)
  exact ((hM.comp hAdd).sub_const _).add (hInt.sub_const _)

private theorem windowDescent_configuration_add_assoc (A B C : Configuration) :
    (A.add B).add C = A.add (B.add C) :=
  Configuration.ext_measure (add_assoc A.measure B.measure C.measure)

private theorem windowDescent_fixed_middle {β : ℝ} (hβ : 0 < β) {S U : Window}
    (hSU : S.carrier ⊆ U.carrier) {γ B : Configuration} {M : Configuration → ℝ}
    (hM : IsMoveLimit U γ M) (hMm : Measurable M)
    {j k : ℕ} (hB : B ∈ Configuration.fibre (U.carrier \ S.carrier) k) (hBs : B.Simple)
    (hn : j + k = γ.count U.carrier) {r : ℕ → Configuration}
    (hr : ∀ i, r i ∈ Configuration.fibre S.carrier i)
    {F : Configuration → ℝ≥0∞} (hF : Measurable F) :
    let ζ := B.add (γ.restrict U.carrierᶜ U.measurable.compl)
    (∫⁻ η, gibbsWeight β U M (η.add B) *
      (∫⁻ y, F y ∂windowDescentFullKernel β S r (η.add ζ)) ∂binomial S j) =
    ∫⁻ η, gibbsWeight β U M (η.add B) * F (η.add ζ) ∂binomial S j := by
  let ξ := γ.restrict U.carrierᶜ U.measurable.compl
  let ζ := B.add ξ
  let X := r j
  let a := windowDescentWeightFactor β U M X B
  let G := windowDescentMove U M X B
  let w := gibbsWeight β S G
  let Z := ∫⁻ η, w η ∂binomial S j
  have hw : Measurable w := measurable_windowDescentGibbsWeight β S
    (measurable_windowDescentMove U hMm X B)
  have hζ : ζ ∈ Configuration.Inside S.carrierᶜ :=
    windowDescent_middle_add_exterior_inside hSU hB.1 (γ.restrict_inside U.measurable.compl)
  have hDatum (A : Configuration) (hA : A ∈ Configuration.fibre S.carrier j) :
      exteriorCountDatum S (A.add ζ) = (ζ, j) :=
    Prod.ext (windowDescent_restrict_add_outside S.measurable hA.1 hζ)
      (count_glue_of_exterior hA hζ)
  have hCount : (X.add ζ).count S.carrier = j := (congrArg Prod.snd (hDatum X (hr j)))
  have hMove : IsMoveLimit S (X.add ζ) G := hM.windowDescent hSU (hr j) hB hn
  have hPartition : partition β S (X.add ζ) G = Z := by rw [partition, hCount]
  have hNorm := hMove.windowDescent_partition_pos_lt_top hβ
  rw [hPartition] at hNorm
  have hEqLaw (A : Configuration) (hA : A ∈ Configuration.fibre S.carrier j) :
      windowDescentInteriorKernel β S r (A.add ζ) = Z⁻¹ • (binomial S j).withDensity w := by
    have hEq : windowDescentInteriorKernel β S r (A.add ζ) =
        windowDescentInteriorKernel β S r (X.add ζ) := by
      change exteriorCountGibbsKernel β S r (exteriorCountDatum S (A.add ζ)) =
        exteriorCountGibbsKernel β S r (exteriorCountDatum S (X.add ζ))
      rw [hDatum A hA, hDatum X (hr j)]
    have hMoveNorm := hNorm
    rw [← hPartition] at hMoveNorm
    rw [hEq, hMove.windowDescentInteriorKernel_eq hMoveNorm.1 hMoveNorm.2 hr,
      canonicalGibbs, hPartition, hCount]
  let f : Configuration → ℝ≥0∞ := fun η => F (η.add ζ)
  have hAddζ : Measurable (fun η : Configuration => η.add ζ) :=
    Configuration.measurable_add.comp (measurable_id.prodMk measurable_const)
  have hf : Measurable f := hF.comp hAddζ
  let T := ∫⁻ η, w η * f η ∂binomial S j
  have hT (A : Configuration) (hA : A ∈ Configuration.fibre S.carrier j) :
      ∫⁻ y, F y ∂windowDescentFullKernel β S r (A.add ζ) = Z⁻¹ * T := by
    rw [windowDescentFullKernel_apply, windowDescent_restrict_add_outside S.measurable hA.1 hζ,
      lintegral_map hF hAddζ,
      hEqLaw A hA, lintegral_smul_measure, smul_eq_mul,
      lintegral_withDensity_eq_lintegral_mul _ hw hf]
    rfl
  change (∫⁻ η, gibbsWeight β U M (η.add B) *
      (∫⁻ y, F y ∂windowDescentFullKernel β S r (η.add ζ)) ∂binomial S j) =
    ∫⁻ η, gibbsWeight β U M (η.add B) * f η ∂binomial S j
  have hFactor (A : Configuration) (hA : A ∈ Configuration.fibre S.carrier j) (hAs : A.Simple) :
      gibbsWeight β U M (A.add B) = a * w A :=
    windowDescent_gibbsWeight β hSU M X hA.1 hAs hB.1 hBs
  calc
    _ = ∫⁻ η, a * (w η * (Z⁻¹ * T)) ∂binomial S j := by
      apply lintegral_congr_ae
      filter_upwards [ae_binomial_mem_fibre S j, ae_binomial_simple S j] with η hη hs
      rw [hT η hη, hFactor η hη hs, mul_assoc]
    _ = a * T := by
      rw [lintegral_const_mul' _ _ (windowDescentWeightFactor_ne_top β U M X B),
        lintegral_mul_const _ hw]
      change a * (Z * (Z⁻¹ * T)) = a * T
      rw [← mul_assoc Z, ENNReal.mul_inv_cancel hNorm.1.ne' hNorm.2.ne, one_mul]
    _ = _ := by
      rw [show a * T = ∫⁻ η, a * (w η * f η) ∂binomial S j from
        (lintegral_const_mul' _ _ (windowDescentWeightFactor_ne_top β U M X B)).symm]
      apply lintegral_congr_ae
      filter_upwards [ae_binomial_mem_fibre S j, ae_binomial_simple S j] with η hη hs
      rw [hFactor η hη hs, mul_assoc]

private theorem windowDescent_weighted_tower {β : ℝ} (hβ : 0 < β) {S U : Window}
    (hSU : S.carrier ⊆ U.carrier) {γ : Configuration} {M : Configuration → ℝ}
    (hM : IsMoveLimit U γ M) (hMm : Measurable M)
    {r : ℕ → Configuration} (hr : ∀ i, r i ∈ Configuration.fibre S.carrier i)
    {F : Configuration → ℝ≥0∞} (hF : Measurable F) :
    let ξ := γ.restrict U.carrierᶜ U.measurable.compl
    (∫⁻ η, gibbsWeight β U M η *
      (∫⁻ y, F y ∂windowDescentFullKernel β S r (η.add ξ)) ∂binomial U (γ.count U.carrier)) =
    ∫⁻ η, gibbsWeight β U M η * F (η.add ξ) ∂binomial U (γ.count U.carrier) := by
  let ξ := γ.restrict U.carrierᶜ U.measurable.compl
  let w := gibbsWeight β U M
  let G : Configuration → ℝ≥0∞ := fun γ => ∫⁻ y, F y ∂windowDescentFullKernel β S r γ
  let addξ : Configuration → Configuration := fun η => η.add ξ
  let g : Configuration → ℝ≥0∞ := fun η => w η * G (addξ η)
  let f : Configuration → ℝ≥0∞ := fun η => w η * F (addξ η)
  have hw := measurable_windowDescentGibbsWeight β U hMm
  have haddξ : Measurable addξ := Configuration.measurable_add.comp (measurable_id.prodMk measurable_const)
  have hg : Measurable g := hw.mul (hF.lintegral_kernel.comp haddξ)
  have hf : Measurable f := hw.mul (hF.comp haddξ)
  change ∫⁻ η, g η ∂binomial U (γ.count U.carrier) = ∫⁻ η, f η ∂binomial U (γ.count U.carrier)
  rw [binomial_windowDescent_split hSU]
  simp only [lintegral_finsetSum_measure, lintegral_smul_measure, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  have hgp : Measurable (fun p : Configuration × Configuration => g (p.1.add p.2)) :=
    hg.comp Configuration.measurable_add
  have hfp : Measurable (fun p : Configuration × Configuration => f (p.1.add p.2)) :=
    hf.comp Configuration.measurable_add
  rw [lintegral_map hg Configuration.measurable_add, lintegral_map hf Configuration.measurable_add,
    lintegral_prod_symm _ hgp.aemeasurable, lintegral_prod_symm _ hfp.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_windowDescentMiddleReference_fibre U S (windowDescentMiddleCount a),
    ae_windowDescentMiddleReference_simple U S (windowDescentMiddleCount a)] with B hB hs
  simp only [g, f, w, G, addξ, windowDescent_configuration_add_assoc]
  exact windowDescent_fixed_middle hβ hSU hM hMm hB hs (windowDescent_count_labels a) hr hF

/-- An enclosing canonical Gibbs update already has the inner canonical
conditional law. Composing it with the inner update therefore changes nothing. -/
theorem windowDescent_nestedKernel_apply {β : ℝ} (hβ : 0 < β) {S U : Window}
    (hSU : S.carrier ⊆ U.carrier) {γ : Configuration} {M : Configuration → ℝ}
    (hM : IsMoveLimit U γ M) {rS rU : ℕ → Configuration}
    (hrS : ∀ i, rS i ∈ Configuration.fibre S.carrier i)
    (hrU : ∀ i, rU i ∈ Configuration.fibre U.carrier i) :
    (windowDescentFullKernel β S rS ∘ₖ windowDescentFullKernel β U rU) γ =
      windowDescentFullKernel β U rU γ := by
  let M' := windowDescentBorelMove U γ
  have hM' : IsMoveLimit U γ M' := hM.windowDescentBorelMove_isMoveLimit
  have hMm' : Measurable M' := measurable_windowDescentBorelMove U γ
  have hNorm := hM'.windowDescent_partition_pos_lt_top hβ
  have hG := hM'.windowDescentInteriorKernel_eq hNorm.1 hNorm.2 hrU
  apply Measure.ext_of_lintegral
  intro F hF
  have hg : Measurable (fun x => ∫⁻ y, F y ∂windowDescentFullKernel β S rS x) := hF.lintegral_kernel
  have hFull (f : Configuration → ℝ≥0∞) (hf : Measurable f) :
      ∫⁻ y, f y ∂windowDescentFullKernel β U rU γ =
        (partition β U γ M')⁻¹ * ∫⁻ η, gibbsWeight β U M' η *
          f (η.add (γ.restrict U.carrierᶜ U.measurable.compl)) ∂binomial U (γ.count U.carrier) := by
    have hadd : Measurable (fun η : Configuration => η.add (γ.restrict U.carrierᶜ U.measurable.compl)) :=
      Configuration.measurable_add.comp (measurable_id.prodMk measurable_const)
    have hTest : Measurable (fun η : Configuration => f (η.add (γ.restrict U.carrierᶜ U.measurable.compl))) :=
      hf.comp hadd
    rw [windowDescentFullKernel_apply, lintegral_map hf hadd, hG, canonicalGibbs,
      lintegral_smul_measure, smul_eq_mul,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_windowDescentGibbsWeight β U hMm') hTest]
    rfl
  rw [Kernel.lintegral_comp _ _ _ hF, hFull _ hg, hFull _ hF,
    windowDescent_weighted_tower hβ hSU hM' hMm' hrS hF]

end
end SineBetaDLR
end
