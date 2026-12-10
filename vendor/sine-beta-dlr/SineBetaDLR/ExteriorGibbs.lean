module

public import SineBetaDLR.ExteriorPotential
public import SineBetaDLR.Conditioning

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal

namespace SineBetaDLR

noncomputable section

theorem measurable_interiorHamiltonian (Λ : Window) : Measurable (interiorHamiltonian Λ) := by
  have h := measurable_restricted_logInteraction Λ.carrier Λ.carrier
    Λ.measurable Λ.measurable Λ.bounded Λ.bounded
  have hdiag := h.comp (measurable_id.prodMk measurable_id)
  exact Measurable.ite Configuration.measurableSet_simple
    (hdiag.const_mul (1 / 2 : ℝ)).coe_real_ereal measurable_const

private theorem gibbsWeight_add_constant (β : ℝ) (Λ : Window) (M G : Configuration → ℝ)
    (η : Configuration) (c : ℝ) (h : G η = M η + c) :
    gibbsWeight β Λ G η = ENNReal.ofReal (Real.exp (-β * c)) * gibbsWeight β Λ M η := by
  by_cases ht : interiorHamiltonian Λ η = ⊤
  · simp [gibbsWeight, ht]
  simp only [gibbsWeight, ht, ite_false, h]
  rw [show -β * ((interiorHamiltonian Λ η).toReal + (M η + c)) =
        -β * c + -β * ((interiorHamiltonian Λ η).toReal + M η) by ring,
    Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]

/-- The normalized Gibbs law is unchanged by a constant shift on
the fibre that carries its binomial reference. -/
theorem canonicalGibbs_gauge (β : ℝ) (Λ : Window) (γ : Configuration)
    (M G : Configuration → ℝ) (c : ℝ)
    (h : ∀ η ∈ Configuration.fibre Λ.carrier (γ.count Λ.carrier), G η = M η + c) :
    canonicalGibbs β Λ γ G = canonicalGibbs β Λ γ M ∧
      partition β Λ γ G = ENNReal.ofReal (Real.exp (-β * c)) * partition β Λ γ M := by
  let k := ENNReal.ofReal (Real.exp (-β * c))
  have hk₀ : k ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hkTop : k ≠ ⊤ := ENNReal.ofReal_ne_top
  have heq : gibbsWeight β Λ G =ᵐ[binomial Λ (γ.count Λ.carrier)]
      (fun η => k * gibbsWeight β Λ M η) :=
    (ae_binomial_mem_fibre Λ _).mono
      (fun η hη => gibbsWeight_add_constant β Λ M G η c (h η hη))
  have hz : partition β Λ γ G = k * partition β Λ γ M := by
    unfold partition
    rw [lintegral_congr_ae heq, lintegral_const_mul' k _ hkTop]
  refine ⟨?_, hz⟩
  unfold canonicalGibbs
  rw [hz, withDensity_congr_ae heq]
  change _ • (binomial Λ (γ.count Λ.carrier)).withDensity (k • gibbsWeight β Λ M) = _
  rw [withDensity_smul' k _ hkTop, smul_smul,
    ENNReal.mul_inv (Or.inl hk₀) (Or.inl hkTop), mul_comm k⁻¹, mul_assoc,
    ENNReal.inv_mul_cancel hk₀ hkTop, mul_one]

private def exteriorReference (Λ : Window) {n : Configuration → ℕ}
    (hn : Measurable n) : Kernel Configuration Configuration where
  toFun ξ := binomial Λ (n ξ)
  measurable' := (measurable_of_countable (binomial Λ)).comp hn

private instance exteriorReference_markov (Λ : Window) {n : Configuration → ℕ}
    (hn : Measurable n) : IsMarkovKernel (exteriorReference Λ hn) :=
  ⟨fun ξ => binomial_probability Λ (n ξ)⟩

def exteriorWeight (β : ℝ) (Λ : Window) (r : ℕ → Configuration)
    (n : Configuration → ℕ) (ξ η : Configuration) : ℝ≥0∞ :=
  gibbsWeight β Λ (fun x => (exteriorPotential Λ r n ξ x).toReal) η

theorem measurable_exteriorWeight (β : ℝ) (Λ : Window) (r : ℕ → Configuration)
    {n : Configuration → ℕ} (hn : Measurable n) :
    Measurable (Function.uncurry (exteriorWeight β Λ r n)) := by
  have hH : Measurable (fun p : Configuration × Configuration => interiorHamiltonian Λ p.2) :=
    (measurable_interiorHamiltonian Λ).comp measurable_snd
  have hA := measurable_exteriorPotential Λ r hn
  exact Measurable.ite (measurableSet_eq_fun hH measurable_const)
    measurable_const (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((hH.ereal_toReal.add hA.ereal_toReal).const_mul (-β))))

def exteriorPartition (β : ℝ) (Λ : Window) (r : ℕ → Configuration)
    (n : Configuration → ℕ) (ξ : Configuration) : ℝ≥0∞ :=
  ∫⁻ η, exteriorWeight β Λ r n ξ η ∂binomial Λ (n ξ)

theorem measurable_exteriorPartition (β : ℝ) (Λ : Window) (r : ℕ → Configuration)
    {n : Configuration → ℕ} (hn : Measurable n) :
    Measurable (exteriorPartition β Λ r n) :=
  Measurable.lintegral_kernel_prod_right (κ := exteriorReference Λ hn)
    (measurable_exteriorWeight β Λ r hn)

/-- Exterior-Borel normalized Gibbs measures. The fallback is used on
exteriors without a positive finite partition function. -/
def exteriorGibbsMeasure (β : ℝ) (Λ : Window) (r : ℕ → Configuration)
    (n : Configuration → ℕ) (ξ : Configuration) : Measure Configuration :=
  let Z := exteriorPartition β Λ r n ξ
  if 0 < Z ∧ Z < ⊤ then
    Z⁻¹ • (binomial Λ (n ξ)).withDensity (exteriorWeight β Λ r n ξ)
  else Measure.dirac (r (n ξ))

theorem measurable_exteriorGibbsMeasure (β : ℝ) (Λ : Window) (r : ℕ → Configuration)
    {n : Configuration → ℕ} (hn : Measurable n) :
    Measurable (exteriorGibbsMeasure β Λ r n) := by
  apply Measure.measurable_of_measurable_coe
  intro B hB
  have hZ := measurable_exteriorPartition β Λ r hn
  have hIntegral := Measurable.setLIntegral_kernel_prod_right
    (κ := exteriorReference Λ hn) (measurable_exteriorWeight β Λ r hn) hB
  have hgood : MeasurableSet {ξ : Configuration |
      0 < exteriorPartition β Λ r n ξ ∧ exteriorPartition β Λ r n ξ < ⊤} :=
    (measurableSet_lt measurable_const hZ).inter (measurableSet_lt hZ measurable_const)
  have hEval : (fun ξ => exteriorGibbsMeasure β Λ r n ξ B) =
      (fun ξ => if ξ ∈ {ξ : Configuration |
          0 < exteriorPartition β Λ r n ξ ∧ exteriorPartition β Λ r n ξ < ⊤} then
        (exteriorPartition β Λ r n ξ)⁻¹ *
          (∫⁻ η in B, exteriorWeight β Λ r n ξ η ∂exteriorReference Λ hn ξ)
        else Measure.dirac (r (n ξ)) B) := by
    funext ξ
    unfold exteriorGibbsMeasure
    dsimp only
    split <;> simp [Measure.smul_apply, smul_eq_mul, withDensity_apply, exteriorReference, *]
  rw [hEval]
  have hFallback : Measurable (fun ξ => Measure.dirac (r (n ξ)) B) :=
    (Measure.measurable_coe hB).comp
      (Measure.measurable_dirac.comp ((measurable_of_countable r).comp hn))
  exact Measurable.ite hgood ((continuous_inv.measurable.comp hZ).mul hIntegral) hFallback

def exteriorGibbsKernel (β : ℝ) (Λ : Window) (r : ℕ → Configuration)
    {n : Configuration → ℕ} (hn : Measurable n) : Kernel Configuration Configuration where
  toFun := exteriorGibbsMeasure β Λ r n
  measurable' := measurable_exteriorGibbsMeasure β Λ r hn

instance exteriorGibbsKernel_markov (β : ℝ) (Λ : Window) (r : ℕ → Configuration)
    {n : Configuration → ℕ} (hn : Measurable n) : IsMarkovKernel (exteriorGibbsKernel β Λ r hn) := by
  refine ⟨fun ξ => ?_⟩
  change IsProbabilityMeasure (exteriorGibbsMeasure β Λ r n ξ)
  unfold exteriorGibbsMeasure
  dsimp only
  split
  · rename_i hZ
    constructor
    rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    exact ENNReal.inv_mul_cancel hZ.1.ne' hZ.2.ne
  · infer_instance

theorem IsMoveLimit.exteriorGibbsMeasure_eq {β : ℝ} {Λ : Window}
    {γ : Configuration} {M : Configuration → ℝ} (hM : IsMoveLimit Λ γ M)
    (hZ₀ : 0 < partition β Λ γ M) (hZTop : partition β Λ γ M < ⊤)
    {r : ℕ → Configuration} {n : Configuration → ℕ}
    (hr : ∀ j, r j ∈ Configuration.fibre Λ.carrier j)
    (hn : n (γ.restrict Λ.carrierᶜ Λ.measurable.compl) = γ.count Λ.carrier) :
    exteriorGibbsMeasure β Λ r n (γ.restrict Λ.carrierᶜ Λ.measurable.compl) =
      canonicalGibbs β Λ γ M := by
  let ξ := γ.restrict Λ.carrierᶜ Λ.measurable.compl
  let G (η : Configuration) := (exteriorPotential Λ r n ξ η).toReal
  let c := -M (r (γ.count Λ.carrier))
  have hShift : ∀ η ∈ Configuration.fibre Λ.carrier (γ.count Λ.carrier),
      G η = M η + c := by
    intro η hη
    dsimp only [G, ξ, c]
    rw [hM.exteriorPotential_eq hr hn hη, EReal.toReal_coe, sub_eq_add_neg]
  obtain ⟨hGauge, hZ⟩ := canonicalGibbs_gauge β Λ γ M G c hShift
  have hExtZ : exteriorPartition β Λ r n ξ = partition β Λ γ G := by
    unfold exteriorPartition partition
    rw [hn]
    rfl
  have hGood : 0 < exteriorPartition β Λ r n ξ ∧ exteriorPartition β Λ r n ξ < ⊤ := by
    rw [hExtZ, hZ]
    exact ⟨ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' hZ₀.ne',
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hZTop⟩
  change exteriorGibbsMeasure β Λ r n ξ = _
  unfold exteriorGibbsMeasure
  dsimp only
  rw [ite_eq_left hGood, hExtZ, hn]
  exact hGauge

end

end SineBetaDLR

end
