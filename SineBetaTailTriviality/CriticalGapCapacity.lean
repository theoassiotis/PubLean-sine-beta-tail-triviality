module

public import SineBetaTailTriviality.ClosedParticleGradient
public import SineBetaTailTriviality.CollisionConsequences
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaTailTriviality

open SineBetaDLR

noncomputable local instance criticalGapVagueTopology : TopologicalSpace Configuration := Configuration.vagueTopology

/-- The constant approximating sequence puts every core test in the closure. -/
theorem CoreFunction.closedEnergyGraph_self {P : PointProcess} (F : CoreFunction P) :
    ClosedEnergyGraph P (F.memL2.toLp F.toFun) (preEnergy P F.toFun).toReal := by
  refine ⟨fun _ => F, tendsto_const_nhds, ?_, tendsto_const_nhds⟩
  intro ε hε
  refine ⟨0, fun _ _ _ _ => ?_⟩
  change preEnergy P (fun γ => F.toFun γ - F.toFun γ) < ε
  simpa only [sub_self, preEnergy_const] using hε

/-- Core upper bound for the variational open-set 1-capacity. -/
theorem openCapacity_le_of_core_test {P : PointProcess} {O : Set Configuration}
    (F : CoreFunction P) (hAdmiss : ∀ᵐ γ ∂((P : Measure Configuration).restrict O),
      1 ≤ F.toFun γ) :
    openCapacity P O ≤ ENNReal.ofReal ((preEnergy P F.toFun).toReal +
      ‖F.memL2.toLp F.toFun‖ ^ 2) := by
  have hAdmiss' : ∀ᵐ γ ∂((P : Measure Configuration).restrict O),
      1 ≤ F.memL2.toLp F.toFun γ := by
    filter_upwards [hAdmiss, ae_restrict_of_ae F.memL2.coeFn_toLp] with γ hγ hF
    simpa only [hF] using hγ
  unfold openCapacity
  exact iInf_le_of_le (F.memL2.toLp F.toFun) <|
    iInf_le_of_le (preEnergy P F.toFun).toReal <|
    iInf_le_of_le F.closedEnergyGraph_self <| iInf_le _ hAdmiss'

/-- Core upper bound for outer 1-capacity using an open neighborhood. -/
theorem capacity_le_of_core_test {P : PointProcess} {A O : Set Configuration}
    (F : CoreFunction P) (hOpen : IsOpen O) (hCover : A ⊆ O)
    (hAdmiss : ∀ᵐ γ ∂((P : Measure Configuration).restrict O), 1 ≤ F.toFun γ) :
    capacity P A ≤ ENNReal.ofReal ((preEnergy P F.toFun).toReal +
      ‖F.memL2.toLp F.toFun‖ ^ 2) :=
  iInf_le_of_le O <| iInf_le_of_le hOpen <| iInf_le_of_le hCover <|
    openCapacity_le_of_core_test F hAdmiss

/-- The half-superlevel comparison in Assiotis–Suzuki, arXiv:2607.22333v1,
Proposition 2.3, equation (2.14). The admissible test on this open set is `2 * F`. -/
theorem capacity_le_four_core_of_half_superlevel {P : PointProcess} {A : Set Configuration}
    (F : CoreFunction P) (hOpen : IsOpen {γ | (1 / 2 : ℝ) < F.toFun γ})
    (hCover : A ⊆ {γ | (1 / 2 : ℝ) < F.toFun γ}) :
    capacity P A ≤ ENNReal.ofReal (4 * ((preEnergy P F.toFun).toReal +
      ‖F.memL2.toLp F.toFun‖ ^ 2)) := by
  let G := F.const_mul 2
  have hG : ∀ᵐ γ ∂((P : Measure Configuration).restrict {γ | (1 / 2 : ℝ) < F.toFun γ}),
      1 ≤ G.toFun γ := by
    have hMem := ae_restrict_mem (μ := (P : Measure Configuration)) hOpen.measurableSet
    filter_upwards [hMem] with γ hγ
    change (1 / 2 : ℝ) < F.toFun γ at hγ
    change 1 ≤ 2 * F.toFun γ
    linarith
  have hBound := capacity_le_of_core_test G hOpen hCover hG
  have hEnergy : (preEnergy P G.toFun).toReal = 4 * (preEnergy P F.toFun).toReal := by
    change (preEnergy P (fun γ => 2 * F.toFun γ)).toReal = _
    rw [preEnergy_const_mul_of_smoothLocal F.smoothLocal, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sq_nonneg (2 : ℝ))]
    norm_num
  have hLp : G.memL2.toLp G.toFun = (2 : ℝ) • F.memL2.toLp F.toFun :=
    F.memL2.toLp_const_smul (2 : ℝ)
  rw [hEnergy, hLp, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hBound
  convert hBound using 2
  ring

/-- Vanishing core-test norms and energies force zero capacity by the exact
half-superlevel comparison. Each test supplies its own open neighborhood. -/
theorem capacity_eq_zero_of_vanishing_core_superlevels {P : PointProcess}
    {A : Set Configuration} (F : ℕ → CoreFunction P)
    (hOpen : ∀ n, IsOpen {γ | (1 / 2 : ℝ) < (F n).toFun γ})
    (hCover : ∀ n, A ⊆ {γ | (1 / 2 : ℝ) < (F n).toFun γ})
    (hEnergy : Tendsto (fun n => (preEnergy P (F n).toFun).toReal) atTop (𝓝 0))
    (hNorm : Tendsto (fun n => ‖(F n).memL2.toLp (F n).toFun‖ ^ 2) atTop (𝓝 0)) :
    capacity P A = 0 := by
  have hLimit : Tendsto (fun n => ENNReal.ofReal (4 * ((preEnergy P (F n).toFun).toReal +
      ‖(F n).memL2.toLp (F n).toFun‖ ^ 2))) atTop (𝓝 0) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul (hEnergy.add hNorm) :
        Tendsto (fun n => (4 : ℝ) * ((preEnergy P (F n).toFun).toReal +
          ‖(F n).memL2.toLp (F n).toFun‖ ^ 2)) atTop (𝓝 (4 * (0 + 0))))
    simpa [Function.comp_def] using h
  exact le_antisymm (ge_of_tendsto' hLimit fun n =>
    capacity_le_four_core_of_half_superlevel (F n) (hOpen n) (hCover n)) bot_le

/-- Integral formulation of the source criterion, with the half-factor in `preEnergy`. -/
theorem capacity_eq_zero_of_vanishing_integral_core_superlevels {P : PointProcess}
    {A : Set Configuration} (F : ℕ → CoreFunction P)
    (hOpen : ∀ n, IsOpen {γ | (1 / 2 : ℝ) < (F n).toFun γ})
    (hCover : ∀ n, A ⊆ {γ | (1 / 2 : ℝ) < (F n).toFun γ})
    (hEnergy : Tendsto (fun n => ∫⁻ γ, ∫⁻ x,
      ENNReal.ofReal (|particleGradient (F n).toFun γ x| ^ 2) ∂γ.measure
        ∂(P : Measure Configuration)) atTop (𝓝 0))
    (hMass : Tendsto (fun n => ∫⁻ γ, ENNReal.ofReal ((F n).toFun γ ^ 2)
      ∂(P : Measure Configuration)) atTop (𝓝 0)) :
    capacity P A = 0 := by
  have hReal := ENNReal.continuousAt_toReal ENNReal.zero_ne_top
  apply capacity_eq_zero_of_vanishing_core_superlevels F hOpen hCover
  · simp_rw [particleEnergy_integral_eq_two_preEnergy] at hEnergy
    have h : Tendsto (fun n => (2 : ℝ) * (preEnergy P (F n).toFun).toReal) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_zero]
        using hReal.tendsto.comp hEnergy
    have h := h.const_mul (2 : ℝ)⁻¹
    simpa [← mul_assoc] using h
  · simp_rw [CoreFunction.lintegral_sq_eq_ofReal_norm_sq] at hMass
    simpa [Function.comp_def, ENNReal.toReal_ofReal (sq_nonneg _)] using hReal.tendsto.comp hMass

/-- Conversion between the marked counting integral and its corresponding L² norm. -/
theorem CoreFunction.lintegral_particleEnergy_eq_ofReal_markedGradient_norm_sq
    {P : PointProcess} (F : CoreFunction P) :
    (∫⁻ γ, ∫⁻ x, ENNReal.ofReal (|particleGradient F.toFun γ x| ^ 2) ∂γ.measure
      ∂(P : Measure Configuration)) = ENNReal.ofReal (‖F.markedGradient‖ ^ 2) := by
  calc
    _ = 2 * preEnergy P F.toFun := particleEnergy_integral_eq_two_preEnergy P F.toFun
    _ = ENNReal.ofReal (2 * (preEnergy P F.toFun).toReal) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_toReal F.finiteEnergy.ne]
      norm_num
    _ = _ := by
      rw [F.preEnergy_toReal_eq_markedGradient_norm_sq]
      congr 1
      ring

private noncomputable def corePartialSums {P : PointProcess} (F : ℕ → CoreFunction P) :
    ℕ → CoreFunction P
  | 0 => CoreFunction.const P 0
  | n + 1 => (corePartialSums F n).add (F n)

private theorem corePartialSums_toLp {P : PointProcess} (F : ℕ → CoreFunction P) (n : ℕ) :
    (corePartialSums F n).memL2.toLp (corePartialSums F n).toFun =
      ∑ i ∈ Finset.range n, (F i).memL2.toLp (F i).toFun := by
  induction n with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty]
    exact (corePartialSums F 0).memL2.toLp_zero
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    exact (corePartialSums F n).memL2.toLp_add (F n).memL2

private theorem corePartialSums_markedGradient {P : PointProcess} (F : ℕ → CoreFunction P)
    (n : ℕ) : (corePartialSums F n).markedGradient =
      ∑ i ∈ Finset.range n, (F i).markedGradient := by
  induction n with
  | zero => simpa [corePartialSums] using CoreFunction.markedGradient_const_zero P
  | succ n ih => simpa [corePartialSums, CoreFunction.markedGradient_add, Finset.sum_range_succ]
      using congrArg (fun v => v + (F n).markedGradient) ih

/-- Add countably many nonnegative tests in the closed form. Their separately
summable ordinary and marked L² norms control the capacity of the union. -/
theorem openCapacity_le_of_summable_nonnegative_core_tests {P : PointProcess}
    (O : ℕ → Set Configuration) (hOpen : ∀ n, IsOpen (O n))
    (F : ℕ → CoreFunction P) (hNonneg : ∀ n γ, 0 ≤ (F n).toFun γ)
    (hAdmiss : ∀ n, ∀ᵐ γ ∂((P : Measure Configuration).restrict (O n)), 1 ≤ (F n).toFun γ)
    {b : ℕ → ℝ} (hb : Summable b)
    (hL2 : ∀ n, ‖(F n).memL2.toLp (F n).toFun‖ ≤ b n)
    (hGradient : ∀ n, ‖(F n).markedGradient‖ ≤ b n) :
    openCapacity P (⋃ n, O n) ≤ ENNReal.ofReal ((∑' n, b n) ^ 2 / 2 + (∑' n, b n) ^ 2) := by
  let f := fun n => (F n).memL2.toLp (F n).toFun
  let v := fun n => (F n).markedGradient
  have hf : Summable f := hb.of_norm_bounded hL2
  have hv : Summable v := hb.of_norm_bounded hGradient
  let f₀ := ∑' n, f n
  let v₀ := ∑' n, v n
  have hf₀ : Tendsto (fun n => (corePartialSums F n).memL2.toLp (corePartialSums F n).toFun)
      atTop (𝓝 f₀) := by
    simpa only [corePartialSums_toLp] using hf.hasSum.tendsto_sum_nat
  have hv₀ : Tendsto (fun n => (corePartialSums F n).markedGradient) atTop (𝓝 v₀) := by
    simpa only [corePartialSums_markedGradient] using hv.hasSum.tendsto_sum_nat
  have hClosed : ClosedEnergyGraph P f₀ (‖v₀‖ ^ 2 / 2) :=
    (closedEnergyGraph_iff_closedParticleGradient _ _).2
      ⟨v₀, mem_closedParticleGradientGraph_iff.2 ⟨corePartialSums F, hf₀, hv₀⟩, rfl⟩
  have hPos (n : ℕ) : 0 ≤ f n := by
    apply (Lp.coeFn_nonneg (f n)).mp
    filter_upwards [(F n).memL2.coeFn_toLp] with γ hγ
    change f n γ = (F n).toFun γ at hγ
    rw [hγ]
    exact hNonneg n γ
  have hLe (n : ℕ) : f n ≤ f₀ := by
    apply ge_of_tendsto hf.hasSum.tendsto_sum_nat
    filter_upwards [eventually_ge_atTop (n + 1)] with k hk
    exact Finset.single_le_sum (fun j _ => hPos j) (Finset.mem_range.mpr hk)
  have hAt (n : ℕ) : ∀ᵐ γ ∂(P : Measure Configuration), γ ∈ O n → 1 ≤ f₀ γ := by
    have h := (ae_restrict_iff' (hOpen n).measurableSet).1 (hAdmiss n)
    filter_upwards [h, (Lp.coeFn_le (f n) f₀).2 (hLe n), (F n).memL2.coeFn_toLp] with γ hγ hff hFn
    change f n γ = (F n).toFun γ at hFn
    exact fun hO => (hγ hO).trans (hFn ▸ hff)
  have hUnion : ∀ᵐ γ ∂((P : Measure Configuration).restrict (⋃ n, O n)), 1 ≤ f₀ γ := by
    rw [ae_restrict_iff' (MeasurableSet.iUnion fun n => (hOpen n).measurableSet)]
    filter_upwards [ae_all_iff.2 hAt] with γ hγ hMem
    obtain ⟨n, hn⟩ := mem_iUnion.mp hMem
    exact hγ n hn
  have hMass : ‖f₀‖ ≤ ∑' n, b n := hf.hasSum.norm_le_of_bounded hb.hasSum hL2
  have hGrad : ‖v₀‖ ≤ ∑' n, b n := hv.hasSum.norm_le_of_bounded hb.hasSum hGradient
  refine iInf_le_of_le f₀ <| iInf_le_of_le (‖v₀‖ ^ 2 / 2) <|
    iInf_le_of_le hClosed <| iInf_le_of_le hUnion <| ENNReal.ofReal_le_ofReal ?_
  exact add_le_add (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hGrad 2) (by norm_num))
    (pow_le_pow_left₀ (norm_nonneg _) hMass 2)

/-- A countable union of sets with arbitrarily small nonnegative core tests has
zero capacity. Summable tests in the closure supply one open neighborhood of the union. -/
theorem capacity_iUnion_eq_zero_of_arbitrarily_small_nonnegative_core_tests {P : PointProcess}
    (A : ℕ → Set Configuration)
    (hTests : ∀ n (δ : ℝ), 0 < δ → ∃ (O : Set Configuration) (F : CoreFunction P),
      IsOpen O ∧ A n ⊆ O ∧ (∀ γ, 0 ≤ F.toFun γ) ∧
        (∀ᵐ γ ∂((P : Measure Configuration).restrict O), 1 ≤ F.toFun γ) ∧
        ‖F.memL2.toLp F.toFun‖ ≤ δ ∧ ‖F.markedGradient‖ ≤ δ) :
    capacity P (⋃ n, A n) = 0 := by
  have hLimit : Tendsto (fun δ : ℝ => ENNReal.ofReal (δ ^ 2 / 2 + δ ^ 2))
      (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have h' : Tendsto (fun δ : ℝ => δ ^ 2 / 2 + δ ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((h.pow 2).div_const 2).add (h.pow 2)
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h'
  apply le_antisymm _ bot_le
  apply ge_of_tendsto hLimit
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with δ hδ
  let b := fun n : ℕ => δ / 2 / (2 : ℝ) ^ n
  have hb (n : ℕ) : 0 < b n := by
    change 0 < δ at hδ
    exact div_pos (div_pos hδ (by norm_num)) (pow_pos (by norm_num) _)
  choose O F hOpen hCover hNonneg hAdmiss hMass hGradient using fun n => hTests n (b n) (hb n)
  have hSum : HasSum b δ := hasSum_geometric_two' δ
  have hUnion : capacity P (⋃ n, A n) ≤ openCapacity P (⋃ n, O n) :=
    iInf_le_of_le _ <| iInf_le_of_le (isOpen_iUnion hOpen) <| iInf_le _ (iUnion_mono hCover)
  simpa only [hSum.tsum_eq] using hUnion.trans
    (openCapacity_le_of_summable_nonnegative_core_tests O hOpen F hNonneg hAdmiss
      hSum.summable hMass hGradient)

/-- Windowwise form of the critical gap capacity criterion. The input estimates
are the two raw marked and unmarked integrals used in the collision calculation. -/
theorem capacity_iUnion_eq_zero_of_vanishing_integral_core_superlevels {P : PointProcess}
    (A : ℕ → Set Configuration) (F : ℕ → ℕ → CoreFunction P)
    (hNonneg : ∀ m n γ, 0 ≤ (F m n).toFun γ)
    (hOpen : ∀ m n, IsOpen {γ | (1 / 2 : ℝ) < (F m n).toFun γ})
    (hCover : ∀ m n, A m ⊆ {γ | (1 / 2 : ℝ) < (F m n).toFun γ})
    (hEnergy : ∀ m, Tendsto (fun n => ∫⁻ γ, ∫⁻ x,
      ENNReal.ofReal (|particleGradient (F m n).toFun γ x| ^ 2) ∂γ.measure
        ∂(P : Measure Configuration)) atTop (𝓝 0))
    (hMass : ∀ m, Tendsto (fun n => ∫⁻ γ, ENNReal.ofReal ((F m n).toFun γ ^ 2)
      ∂(P : Measure Configuration)) atTop (𝓝 0)) :
    capacity P (⋃ m, A m) = 0 := by
  apply capacity_iUnion_eq_zero_of_arbitrarily_small_nonnegative_core_tests A
  intro m δ hδ
  have hNorm : Tendsto (fun n => ‖(F m n).memL2.toLp (F m n).toFun‖) atTop (𝓝 0) := by
    have h := hMass m
    simp_rw [CoreFunction.lintegral_sq_eq_ofReal_norm_sq] at h
    have hs := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h
    simpa [Function.comp_def, ENNReal.toReal_ofReal (sq_nonneg _),
      Real.sqrt_sq (norm_nonneg _)] using Real.continuous_sqrt.continuousAt.tendsto.comp hs
  have hGrad : Tendsto (fun n => ‖(F m n).markedGradient‖) atTop (𝓝 0) := by
    have h := hEnergy m
    simp_rw [CoreFunction.lintegral_particleEnergy_eq_ofReal_markedGradient_norm_sq] at h
    have hs := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h
    simpa [Function.comp_def, ENNReal.toReal_ofReal (sq_nonneg _),
      Real.sqrt_sq (norm_nonneg _)] using Real.continuous_sqrt.continuousAt.tendsto.comp hs
  have hδ₂ : 0 < δ / 2 := half_pos hδ
  obtain ⟨n, hn, hg⟩ := ((hNorm.eventually (gt_mem_nhds hδ₂)).and
    (hGrad.eventually (gt_mem_nhds hδ₂))).exists
  let G := (F m n).const_mul 2
  refine ⟨{γ | (1 / 2 : ℝ) < (F m n).toFun γ}, G, hOpen m n, hCover m n, ?_, ?_, ?_, ?_⟩
  · exact fun γ => mul_nonneg (by norm_num) (hNonneg m n γ)
  · filter_upwards [ae_restrict_mem (μ := (P : Measure Configuration)) (hOpen m n).measurableSet]
      with γ hγ
    change (1 / 2 : ℝ) < (F m n).toFun γ at hγ
    change 1 ≤ 2 * (F m n).toFun γ
    linarith
  · have hLp : G.memL2.toLp G.toFun = (2 : ℝ) • (F m n).memL2.toLp (F m n).toFun :=
      (F m n).memL2.toLp_const_smul (2 : ℝ)
    rw [hLp, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    change ‖(F m n).memL2.toLp (F m n).toFun‖ < δ / 2 at hn
    linarith
  · rw [show G.markedGradient = (2 : ℝ) • (F m n).markedGradient from
      (F m n).markedGradient_const_mul 2, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    change ‖(F m n).markedGradient‖ < δ / 2 at hg
    linarith

end SineBetaTailTriviality

end
