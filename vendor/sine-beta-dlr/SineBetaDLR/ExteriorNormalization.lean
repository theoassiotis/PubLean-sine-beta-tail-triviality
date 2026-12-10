module

public import SineBetaDLR.ExteriorUniform
public import SineBetaDLR.ConfigurationMeasurable
public import Mathlib.Probability.Kernel.CompProdEqIff

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Classical ENNReal BigOperators

namespace SineBetaDLR

noncomputable section

local instance : TopologicalSpace Configuration := Configuration.vagueTopology

private theorem compactSpace_fibre (Λ : Window) (hΛ : IsCompact Λ.carrier) (j : ℕ) :
    CompactSpace (Configuration.fibre Λ.carrier j) := by
  let _ : CompactSpace Λ.carrier := isCompact_iff_compactSpace.mp hΛ
  exact (Configuration.surjective_fibreTuple Λ.measurable j).compactSpace
    (Configuration.continuous_fibreTuple Λ.carrier j)

theorem exteriorPotential_bounded_of_mem (Λ : Window) (hΛ : IsCompact Λ.carrier)
    (r : ℕ → Configuration) (n : Configuration → ℕ) (ξ : Configuration)
    (hr : r (n ξ) ∈ Configuration.fibre Λ.carrier (n ξ))
    (hξ : ξ ∈ exteriorUniformSet Λ r n) :
    ∃ C : ℝ, ∀ η ∈ Configuration.fibre Λ.carrier (n ξ),
      |(exteriorPotential Λ r n ξ η).toReal| ≤ C := by
  let _ := compactSpace_fibre Λ hΛ (n ξ)
  have hC := (exteriorPotential_uniform_of_mem Λ hΛ r n ξ hr hξ).2.2
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (isCompact_range hC).isBounded
  refine ⟨C, fun η hη => ?_⟩
  simpa only [Real.norm_eq_abs] using hC _ (mem_range_self ⟨η, hη⟩)

theorem interiorHamiltonian_bounded_below (Λ : Window) (j : ℕ) :
    ∃ c : ℝ, ∀ η ∈ Configuration.fibre Λ.carrier j, η.Simple →
      c ≤ (interiorHamiltonian Λ η).toReal := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp Λ.bounded
  let D := 1 + 2 * |R|
  have hlog : ∀ x ∈ Λ.carrier, ∀ y ∈ Λ.carrier, -Real.log D ≤ logKernel (x - y) := by
    intro x hx y hy
    have hbound : |x - y| ≤ D := by
      have hx' : |x| ≤ R := by simpa [Real.norm_eq_abs] using hR x hx
      have hy' : |y| ≤ R := by simpa [Real.norm_eq_abs] using hR y hy
      have hle := abs_sub_le x 0 y
      rw [sub_zero, abs_sub_comm 0, sub_zero] at hle
      linarith [le_abs_self R]
    by_cases hzero : |x - y| = 0
    · simp only [logKernel, hzero, Real.log_zero, neg_zero, neg_nonpos]
      apply Real.log_nonneg
      dsimp [D]
      exact le_add_of_nonneg_right (by positivity)
    · exact neg_le_neg (Real.log_le_log (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hzero)) hbound)
  refine ⟨(1 / 2 : ℝ) * ((j : ℝ) * ((j : ℝ) * -Real.log D)), ?_⟩
  intro η hη hSimple
  rw [interiorHamiltonian, ite_eq_left hSimple, EReal.toReal_coe,
    Measure.restrict_eq_self_of_ae_mem hη.1]
  obtain ⟨x, hEq⟩ := Configuration.exists_tuple_of_mem_fibre Λ.measurable hη
  rw [← hEq]
  simp_rw [Configuration.integral_ofTuple]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hs (i : Fin j) : (j : ℝ) * -Real.log D ≤ ∑ k, logKernel ((x i : ℝ) - x k) := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      (Finset.sum_le_sum fun k (_ : k ∈ (Finset.univ : Finset (Fin j))) =>
        hlog (x i) (x i).property (x k) (x k).property)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    (Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin j))) => hs i)

theorem gibbsWeight_pos_of_simple {β : ℝ} {Λ : Window}
    {G : Configuration → ℝ} {η : Configuration} (hη : η.Simple) :
    0 < gibbsWeight β Λ G η := by
  have hfin : interiorHamiltonian Λ η ≠ ⊤ := by
    rw [interiorHamiltonian, ite_eq_left hη]
    exact EReal.coe_ne_top _
  simp only [gibbsWeight, hfin, ite_false]
  exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)

/-- The normalising constant is positive and finite on the full
good exterior set, without restricting to exteriors obtained from a witness. -/
theorem exteriorPartition_pos_lt_top_of_mem {β : ℝ} (hβ : 0 < β)
    (Λ : Window) (hΛ : IsCompact Λ.carrier) (r : ℕ → Configuration)
    {n : Configuration → ℕ} (hn : Measurable n) (ξ : Configuration)
    (hr : r (n ξ) ∈ Configuration.fibre Λ.carrier (n ξ))
    (hξ : ξ ∈ exteriorUniformSet Λ r n) :
    0 < exteriorPartition β Λ r n ξ ∧ exteriorPartition β Λ r n ξ < ⊤ := by
  obtain ⟨C, hC⟩ := exteriorPotential_bounded_of_mem Λ hΛ r n ξ hr hξ
  obtain ⟨c, hc⟩ := interiorHamiltonian_bounded_below Λ (n ξ)
  let μ := binomial Λ (n ξ)
  let _ : IsProbabilityMeasure μ := binomial_probability Λ (n ξ)
  have hWeight : Measurable (exteriorWeight β Λ r n ξ) :=
    (measurable_exteriorWeight β Λ r hn).comp measurable_prodMk_left
  constructor
  · apply pos_iff_ne_zero.mpr
    intro hz
    have hZero := (lintegral_eq_zero_iff hWeight).mp hz
    obtain ⟨η, hη, hZ⟩ := ((ae_binomial_simple Λ (n ξ)).and hZero).exists
    exact (gibbsWeight_pos_of_simple (β := β) (Λ := Λ)
      (G := fun η => (exteriorPotential Λ r n ξ η).toReal) hη).ne' hZ
  · have hLE : ∀ᵐ η ∂μ, exteriorWeight β Λ r n ξ η ≤
        ENNReal.ofReal (Real.exp (-β * (c - C))) := by
      filter_upwards [ae_binomial_mem_fibre Λ (n ξ), ae_binomial_simple Λ (n ξ)] with η hη hS
      simp only [exteriorWeight, gibbsWeight]
      have hE := hc η hη hS
      have hA := (abs_le.mp (hC η hη)).1
      split
      · exact bot_le
      · apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonpos_left _ (by linarith)
        linarith
    exact (lintegral_mono_ae hLE).trans_lt (by simp)

theorem CanonicalDLR.ae_eq_exteriorGibbsKernel {β : ℝ} {P : PointProcess}
    (hP : CanonicalDLR β P) (Λ : Window) {r : ℕ → Configuration}
    (hr : ∀ j, r j ∈ Configuration.fibre Λ.carrier j)
    {n : Configuration → ℕ} (hn : Measurable n)
    (hCount : ∀ᵐ γ ∂(P : Measure Configuration),
      n (γ.restrict Λ.carrierᶜ Λ.measurable.compl) = γ.count Λ.carrier)
    (K : Kernel Configuration Configuration) [IsMarkovKernel K]
    (hK : exteriorInteriorLaw P Λ = (exteriorMarginal P Λ) ⊗ₘ K) :
    K =ᵐ[exteriorMarginal P Λ] exteriorGibbsKernel β Λ r hn :=
  Kernel.ae_eq_of_compProd_eq
    (hK.symm.trans (hP.exteriorInteriorLaw_eq_compProd Λ hr hn hCount))

/-- Every interior configuration on the good exterior fibre is admissible,
with the cocycle difference as its move function. -/
theorem exteriorPotential_admissible {β : ℝ} (hβ : 0 < β)
    (Λ : Window) (hΛ : IsCompact Λ.carrier) (r : ℕ → Configuration)
    {n : Configuration → ℕ} (hn : Measurable n) (ξ X : Configuration)
    (hr : r (n ξ) ∈ Configuration.fibre Λ.carrier (n ξ))
    (hξ : ξ ∈ exteriorUniformSet Λ r n)
    (hX : X ∈ Configuration.fibre Λ.carrier (n ξ)) :
    let A := fun η => (exteriorPotential Λ r n ξ η).toReal
    let M := fun η => A η - A X
    IsMoveLimit Λ (X.add ξ) M ∧ 0 < partition β Λ (X.add ξ) M ∧
      partition β Λ (X.add ξ) M < ⊤ := by
  let A := fun η => (exteriorPotential Λ r n ξ η).toReal
  let M := fun η => A η - A X
  change IsMoveLimit Λ (X.add ξ) M ∧ 0 < partition β Λ (X.add ξ) M ∧
    partition β Λ (X.add ξ) M < ⊤
  have hout := ((mem_exteriorUniformSet_iff Λ hΛ r n ξ hr).mp hξ).1
  have hcount := count_glue_of_exterior hX hout
  have hZ : partition β Λ (X.add ξ) A = exteriorPartition β Λ r n ξ := by
    unfold partition exteriorPartition
    rw [hcount]
    rfl
  let k := ENNReal.ofReal (Real.exp (-β * A X))
  have hScale : partition β Λ (X.add ξ) A = k * partition β Λ (X.add ξ) M :=
    (canonicalGibbs_gauge β Λ (X.add ξ) M A (A X)
      (fun η _ => (sub_add_cancel (A η) (A X)).symm)).2
  have hNorm := exteriorPartition_pos_lt_top_of_mem hβ Λ hΛ r hn ξ hr hξ
  rw [← hZ, hScale] at hNorm
  have hk : k ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  refine ⟨exteriorPotential_isMoveLimit Λ hΛ r n ξ X hr hξ hX, ?_, ?_⟩
  · by_contra! hzero
    have heq : partition β Λ (X.add ξ) M = 0 := le_antisymm hzero bot_le
    simpa [heq] using hNorm.1
  · by_contra! htop
    have heq : partition β Λ (X.add ξ) M = ⊤ := top_le_iff.mp htop
    simpa [heq, ENNReal.mul_top hk] using hNorm.2

theorem abs_mul_exp_neg_mul_le_of_le {β a u : ℝ} (hβ : 0 < β) (ha : a ≤ u) :
    |u| * Real.exp (-β * u) ≤
      Real.exp (-β * a) * (Real.exp (-1) / β + |a|) := by
  let t := u - a
  have ht : 0 ≤ t := sub_nonneg.mpr ha
  have hAbs : |u| ≤ t + |a| := by
    rw [show u = t + a by dsimp [t]; ring]
    calc
      |t + a| ≤ |t| + |a| := abs_add_le _ _
      _ = t + |a| := by rw [abs_of_nonneg ht]
  have hExp : Real.exp (-β * u) = Real.exp (-β * a) * Real.exp (-β * t) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [t]
    ring
  have hExpLE : Real.exp (-β * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.le) ht)
  have hT : t * Real.exp (-β * t) ≤ Real.exp (-1) / β := by
    apply (le_div_iff₀ hβ).mpr
    calc
      (t * Real.exp (-β * t)) * β = (β * t) * Real.exp (-(β * t)) := by rw [neg_mul]; ring
      _ ≤ Real.exp (-1) := Real.mul_exp_neg_le_exp_neg_one _
  rw [hExp]
  calc
    _ ≤ (t + |a|) * (Real.exp (-β * a) * Real.exp (-β * t)) :=
      mul_le_mul_of_nonneg_right hAbs (by positivity)
    _ = Real.exp (-β * a) * (t * Real.exp (-β * t) + |a| * Real.exp (-β * t)) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      exact add_le_add hT (by simpa using mul_le_mul_of_nonneg_left hExpLE (abs_nonneg a))

theorem integrable_conditionalHamiltonian {β : ℝ} (hβ : 0 < β)
    (Λ : Window) (hΛ : IsCompact Λ.carrier) (r : ℕ → Configuration)
    {n : Configuration → ℕ} (hn : Measurable n) (ξ : Configuration)
    (hr : r (n ξ) ∈ Configuration.fibre Λ.carrier (n ξ))
    (hξ : ξ ∈ exteriorUniformSet Λ r n) :
    Integrable (fun η => (interiorHamiltonian Λ η).toReal +
      (exteriorPotential Λ r n ξ η).toReal) (exteriorGibbsMeasure β Λ r n ξ) := by
  obtain ⟨C, hC⟩ := exteriorPotential_bounded_of_mem Λ hΛ r n ξ hr hξ
  obtain ⟨c, hc⟩ := interiorHamiltonian_bounded_below Λ (n ξ)
  let a := c - C
  let μ := binomial Λ (n ξ)
  let _ : IsProbabilityMeasure μ := binomial_probability Λ (n ξ)
  let F := fun η => (interiorHamiltonian Λ η).toReal + (exteriorPotential Λ r n ξ η).toReal
  let w := exteriorWeight β Λ r n ξ
  have hF : Measurable F := (measurable_interiorHamiltonian Λ).ereal_toReal.add
    ((measurable_exteriorPotential Λ r hn).comp measurable_prodMk_left).ereal_toReal
  have hw : Measurable w := (measurable_exteriorWeight β Λ r hn).comp measurable_prodMk_left
  have hwt : ∀ᵐ x ∂μ, w x < ⊤ := ae_of_all _ (fun η => by
    unfold w exteriorWeight gibbsWeight
    split <;> simp)
  have hZ := exteriorPartition_pos_lt_top_of_mem hβ Λ hΛ r hn ξ hr hξ
  change Integrable F (exteriorGibbsMeasure β Λ r n ξ)
  unfold exteriorGibbsMeasure
  dsimp only
  rw [ite_eq_left hZ]
  apply Integrable.smul_measure _ (ENNReal.inv_ne_top.mpr hZ.1.ne')
  apply (integrable_withDensity_iff_integrable_smul' hw hwt).mpr
  let B : ℝ := Real.exp (-β * a) * (Real.exp (-1) / β + |a|)
  have hB : Integrable (fun _ : Configuration => B) μ := integrable_const _
  apply hB.mono' (hw.ennreal_toReal.smul hF).aestronglyMeasurable
  filter_upwards [ae_binomial_mem_fibre Λ (n ξ), ae_binomial_simple Λ (n ξ)] with η hη hSimple
  have hLower : a ≤ F η := by
    have hA := (abs_le.mp (hC η hη)).1
    have hH := hc η hη hSimple
    dsimp [a, F]
    linarith
  have hFin : interiorHamiltonian Λ η ≠ ⊤ := by
    rw [interiorHamiltonian, ite_eq_left hSimple]
    exact EReal.coe_ne_top _
  change ‖(w η).toReal • F η‖ ≤ B
  simp only [w, exteriorWeight, gibbsWeight, hFin, ite_false,
    ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul, Real.norm_eq_abs,
    abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
  change Real.exp (-β * F η) * |F η| ≤ B
  rw [mul_comm (Real.exp _)]
  exact abs_mul_exp_neg_mul_le_of_le hβ hLower

/-- The version used in the paper, with the reference Dirac off the good set. -/
def exteriorGoodGibbsKernel (β : ℝ) (Λ : Window) (r : ℕ → Configuration)
    {n : Configuration → ℕ} (hn : Measurable n) : Kernel Configuration Configuration :=
  Kernel.piecewise (measurableSet_exteriorUniformSet Λ r hn)
    (exteriorGibbsKernel β Λ r hn)
    (Kernel.deterministic (r ∘ n) ((measurable_of_countable r).comp hn))

instance exteriorGoodGibbsKernel_markov (β : ℝ) (Λ : Window) (r : ℕ → Configuration)
    {n : Configuration → ℕ} (hn : Measurable n) :
    IsMarkovKernel (exteriorGoodGibbsKernel β Λ r hn) := by
  unfold exteriorGoodGibbsKernel
  infer_instance

theorem CanonicalDLR.exteriorInteriorLaw_eq_goodKernel {β : ℝ} {P : PointProcess}
    (hP : CanonicalDLR β P) (Λ : Window) (hΛ : IsCompact Λ.carrier)
    {r : ℕ → Configuration} (hr : ∀ j, r j ∈ Configuration.fibre Λ.carrier j)
    {n : Configuration → ℕ} (hn : Measurable n)
    (hCount : ∀ᵐ γ ∂(P : Measure Configuration),
      n (γ.restrict Λ.carrierᶜ Λ.measurable.compl) = γ.count Λ.carrier) :
    exteriorInteriorLaw P Λ = (exteriorMarginal P Λ) ⊗ₘ exteriorGoodGibbsKernel β Λ r hn := by
  rw [hP.exteriorInteriorLaw_eq_compProd Λ hr hn hCount]
  apply Measure.compProd_congr
  filter_upwards [hP.ae_mem_exteriorUniformSet Λ hΛ hr hn hCount] with ξ hξ
  rw [exteriorGoodGibbsKernel, Kernel.piecewise_apply, ite_eq_left hξ]

theorem CanonicalDLR.exists_goodConditionalSet {β : ℝ} {P : PointProcess}
    (hP : CanonicalDLR β P) (Λ : Window) (hΛ : IsCompact Λ.carrier)
    {r : ℕ → Configuration} (hr : ∀ j, r j ∈ Configuration.fibre Λ.carrier j)
    {n : Configuration → ℕ} (hn : Measurable n)
    (hCount : ∀ᵐ γ ∂(P : Measure Configuration),
      n (γ.restrict Λ.carrierᶜ Λ.measurable.compl) = γ.count Λ.carrier)
    (K : Kernel Configuration Configuration) [IsMarkovKernel K]
    (hK : exteriorInteriorLaw P Λ = (exteriorMarginal P Λ) ⊗ₘ K) :
    ∃ X : Set Configuration, MeasurableSet X ∧ (∀ᵐ ξ ∂exteriorMarginal P Λ, ξ ∈ X) ∧
      X ⊆ exteriorUniformSet Λ r n ∧ ∀ ξ ∈ X, K ξ = exteriorGibbsKernel β Λ r hn ξ := by
  have hAE := hP.ae_eq_exteriorGibbsKernel Λ hr hn hCount K hK
  obtain ⟨T, hSub, hT, hZero⟩ := exists_measurable_superset_of_null (ae_iff.mp hAE)
  refine ⟨exteriorUniformSet Λ r n ∩ Tᶜ, (measurableSet_exteriorUniformSet Λ r hn).inter hT.compl,
    ?_, inter_subset_left, ?_⟩
  · have hTae : ∀ᵐ ξ ∂exteriorMarginal P Λ, ξ ∈ Tᶜ := by
      rw [ae_iff]
      simpa only [mem_compl_iff, not_not, ofPred_mem_eq] using hZero
    exact (hP.ae_mem_exteriorUniformSet Λ hΛ hr hn hCount).and hTae
  · intro ξ hξ
    by_contra hne
    exact hξ.2 (hSub hne)

end

end SineBetaDLR

end
