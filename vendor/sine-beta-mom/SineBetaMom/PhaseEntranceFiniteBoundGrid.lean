module

public import SineBetaMom.PhaseEulerDifference
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace SineBetaMom

private theorem integral_weighted_phaseEulerStep {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {β δ spectral a b : ℝ} (hab : a ≤ b)
    {W x : P.Sample → ℝ} (hW : @Measurable P.Sample ℝ (noisePast P a) _ W)
    (hx : @Measurable P.Sample ℝ (noisePast P a) _ x) (hBound : ∀ ω, |W ω| ≤ 1) :
    (∫ ω, W ω * phaseEulerStep P β δ spectral a b (x ω) ω ∂P.law) =
      (phaseEulerSpectral β spectral b - phaseEulerSpectral β spectral a) * (∫ ω, W ω ∂P.law) -
        δ * (b-a) * (∫ ω, W ω * Real.sin (x ω) ∂P.law) := by
  let C (ω : P.Sample) := W ω * (Real.cos (x ω)-1)
  let S (ω : P.Sample) := W ω * Real.sin (x ω)
  let D := phaseEulerSpectral β spectral b - phaseEulerSpectral β spectral a
  have hA := noisePast_le_space hNoise a
  have hWm := hW.mono hA le_rfl
  have hxm := hx.mono hA le_rfl
  have hWI : Integrable W P.law :=
    Integrable.of_bound hWm.aestronglyMeasurable 1 (Eventually.of_forall hBound)
  have hc : @Measurable P.Sample ℝ (noisePast P a) _ C :=
    hW.mul ((Real.continuous_cos.measurable.comp hx).sub_const 1)
  have hs : @Measurable P.Sample ℝ (noisePast P a) _ S :=
    hW.mul (Real.continuous_sin.measurable.comp hx)
  have hL (f : P.Sample → ℝ) (hf : Integrable f P.law) :
      Integrable (fun ω => W ω * f ω) P.law :=
    hf.bdd_mul hWm.aestronglyMeasurable (Eventually.of_forall hBound)
  have hCI : Integrable C P.law := hL _ (((memLp_bounded_cos hxm).integrable (by norm_num)).sub
    (integrable_const (1 : ℝ)))
  have hSI : Integrable S P.law := hL _ ((memLp_bounded_sin hxm).integrable (by norm_num))
  obtain ⟨⟨hC,hIC⟩,⟨hS,hIS⟩⟩ := (adapted_mul_noiseIncrement hNoise hab hc hCI).1,
    (adapted_mul_noiseIncrement hNoise hab hs hSI).2
  have hEq (ω : P.Sample) : W ω * phaseEulerStep P β δ spectral a b (x ω) ω =
      D * W ω - (δ * (b-a)) * S ω +
        (C ω * (noiseIncrement P a b ω).1 + S ω * (noiseIncrement P a b ω).2) := by
    unfold D C S phaseEulerStep
    ring
  simp_rw [hEq]
  have hIW : Integrable (fun ω => D * W ω) P.law := hWI.const_mul D
  have hID : Integrable (fun ω => δ * (b-a) * S ω) P.law := hSI.const_mul _
  have hB : Integrable (fun ω => D * W ω - δ * (b-a) * S ω) P.law := hIW.sub hID
  have hN : Integrable (fun ω => C ω * (noiseIncrement P a b ω).1 +
      S ω * (noiseIncrement P a b ω).2) P.law := hC.add hS
  rw [integral_add hB hN, integral_add hC hS, hIC, hIS, add_zero, add_zero,
    integral_sub hIW hID, integral_const_mul, integral_const_mul]

private theorem neg_sin_le_abs_sub_of_le_pi {x y : ℝ} (hx : x ≤ Real.pi) (hy : 0 ≤ y) :
    -Real.sin x ≤ |x-y| := by
  by_cases hx0 : 0 ≤ x
  · exact (neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi hx0 hx)).trans (abs_nonneg _)
  · have h := Real.abs_sin_sub_sin_le x 0
    rw [Real.sin_zero, sub_zero, sub_zero] at h
    have hxy : x-y ≤ 0 := by linarith
    rw [abs_of_nonpos hxy]
    have hx' : x ≤ 0 := (lt_of_not_ge hx0).le
    rw [abs_of_nonpos hx'] at h
    linarith [neg_le_abs (Real.sin x)]

/-- A stopped Euler grid obeys the finite hitting estimate up to the explicit
L¹ error at each grid point of a nonnegative comparison path. -/
theorem measure_phaseEulerGrid_hit_le {P : PhaseModel} [IsProbabilityMeasure P.law]
    (hNoise : IsBrownianNoise P) {β δ spectral : ℝ}
    (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hSpectral : 0 ≤ spectral)
    {τ : ℕ → ℝ} (hτ : Monotone τ) (n : ℕ)
    {X : ℕ → P.Sample → ℝ} (hX : ∀ᵐ ω ∂P.law, ∀ i ≤ n, 0 ≤ X i ω)
    {e η : ℝ} (he : 0 < e) (hπ : e ≤ Real.pi) :
    let E := phaseEulerGrid P β δ spectral τ (fun _ => 0)
    (∀ i ≤ n, Integrable (fun ω => |E i ω-X i ω|) P.law ∧
      (∫ ω, |E i ω-X i ω| ∂P.law) ≤ η) →
    P.law {ω | ∃ i ≤ n, e ≤ E i ω} ≤ ENNReal.ofReal
      ((phaseEulerSpectral β spectral (τ n) - phaseEulerSpectral β spectral (τ 0) +
        (δ * (τ n-τ 0) + 1) * η) / e) := by
  classical
  intro E hErr
  let A (i : ℕ) := {ω | ∀ j ≤ i, E j ω < e}
  let H := {ω | ∃ i ≤ n, e ≤ E i ω}
  have hE (i : ℕ) : @Measurable P.Sample ℝ (noisePast P (τ i)) _ (E i) :=
    measurable_phaseEulerGrid_past hτ measurable_const i
  have hA (i : ℕ) : @MeasurableSet P.Sample (noisePast P (τ i)) (A i) := by
    have hEq : A i = ⋂ j : Iic i, {ω | E j.val ω < e} := by
      ext ω
      simp only [A, mem_ofPred_eq, mem_iInter]
      exact ⟨fun h j => h j.val j.property, fun h j hj => h ⟨j,hj⟩⟩
    rw [hEq]
    let : MeasurableSpace P.Sample := noisePast P (τ i)
    exact MeasurableSet.iInter fun j => measurableSet_lt
      ((hE j.val).mono (monotone_noisePast P (hτ j.property)) le_rfl) measurable_const
  have hHm : MeasurableSet H := by
    have hEq : H = (A n)ᶜ := by
      ext ω
      simp [H,A,not_lt]
    rw [hEq]
    exact (noisePast_le_space hNoise _ _ (hA n)).compl
  let W (i : ℕ) := (A i).indicator (fun _ : P.Sample => (1 : ℝ))
  let J (i : ℕ) (ω : P.Sample) := W i ω * (E (i+1) ω-E i ω)
  have hW (i : ℕ) : @Measurable P.Sample ℝ (noisePast P (τ i)) _ (W i) :=
    measurable_const.indicator (hA i)
  have hWb (i : ℕ) (ω : P.Sample) : 0 ≤ W i ω ∧ |W i ω| ≤ 1 := by
    by_cases h : ω ∈ A i <;> simp [W,h]
  have hWm (i : ℕ) : Measurable (W i) := (hW i).mono (noisePast_le_space hNoise _) le_rfl
  have hWI (i : ℕ) : Integrable (W i) P.law :=
    Integrable.of_bound (hWm i).aestronglyMeasurable 1 (Eventually.of_forall fun ω => (hWb i ω).2)
  have hWmean (i : ℕ) : (∫ ω, W i ω ∂P.law) ≤ 1 := by
    simpa using integral_mono (hWI i) (integrable_const (1 : ℝ))
      (fun ω => (le_abs_self (W i ω)).trans (hWb i ω).2)
  have hJStep (i : ℕ) (ω : P.Sample) :
      J i ω = W i ω * phaseEulerStep P β δ spectral (τ i) (τ (i+1)) (E i ω) ω := by
    change W i ω * (E i ω + phaseEulerStep P β δ spectral (τ i) (τ (i+1)) (E i ω) ω - E i ω) = _
    ring
  have hJ (i : ℕ) : Integrable (J i) P.law := by
    rw [show J i = fun ω => W i ω * phaseEulerStep P β δ spectral (τ i) (τ (i+1)) (E i ω) ω
      from funext (hJStep i)]
    exact ((phaseEulerStep_memLp hNoise (hτ (Nat.le_succ i)) (hE i)).integrable (by norm_num)).bdd_mul
      (hWm i).aestronglyMeasurable (Eventually.of_forall fun ω => (hWb i ω).2)
  let D (i : ℕ) := phaseEulerSpectral β spectral (τ (i+1))-phaseEulerSpectral β spectral (τ i)
  have hD (i : ℕ) : 0 ≤ D i := by
    apply sub_nonneg.mpr
    unfold phaseEulerSpectral
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hSpectral
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hτ (Nat.le_succ i)) hβ) (by norm_num)
  have hUpper (i : ℕ) (hi : i < n) : (∫ ω, J i ω ∂P.law) ≤
      D i + δ*(τ (i+1)-τ i)*η := by
    have hSI : Integrable (fun ω => W i ω * Real.sin (E i ω)) P.law :=
      ((memLp_bounded_sin ((hE i).mono (noisePast_le_space hNoise _) le_rfl)).integrable (by norm_num)).bdd_mul
        (hWm i).aestronglyMeasurable (Eventually.of_forall fun ω => (hWb i ω).2)
    have hBound : (∫ ω, -(W i ω * Real.sin (E i ω)) ∂P.law) ≤ η := by
      refine (integral_mono_ae hSI.neg (hErr i hi.le).1 ?_).trans (hErr i hi.le).2
      filter_upwards [hX] with ω hXω
      change -(W i ω * Real.sin (E i ω)) ≤ |E i ω-X i ω|
      by_cases hω : ω ∈ A i
      · have hEi : E i ω ≤ Real.pi := (hω i le_rfl).le.trans hπ
        simpa only [W, indicator_of_mem hω, one_mul] using neg_sin_le_abs_sub_of_le_pi hEi (hXω i hi.le)
      · simp only [W, indicator_of_notMem hω, zero_mul, neg_zero, abs_nonneg]
    rw [integral_neg] at hBound
    simp_rw [hJStep]
    rw [integral_weighted_phaseEulerStep hNoise (hτ (Nat.le_succ i)) (hW i) (hE i)
      (fun ω => (hWb i ω).2)]
    have hFactor : 0 ≤ δ*(τ (i+1)-τ i) := mul_nonneg hδ (sub_nonneg.mpr (hτ (Nat.le_succ i)))
    change D i * _ - _ ≤ _
    rw [sub_eq_add_neg, ← mul_neg]
    exact add_le_add ((mul_le_mul_of_nonneg_left (hWmean i) (hD i)).trans_eq (mul_one _))
      (mul_le_mul_of_nonneg_left hBound hFactor)
  have hSum : (∫ ω, ∑ i ∈ Finset.range n, J i ω ∂P.law) ≤
      phaseEulerSpectral β spectral (τ n) - phaseEulerSpectral β spectral (τ 0) +
        δ*(τ n-τ 0)*η := by
    rw [integral_finsetSum _ (fun i _ => hJ i)]
    refine (Finset.sum_le_sum fun i hi => hUpper i (Finset.mem_range.mp hi)).trans_eq ?_
    rw [Finset.sum_add_distrib]
    have hDsum : ∑ i ∈ Finset.range n, D i =
        phaseEulerSpectral β spectral (τ n) - phaseEulerSpectral β spectral (τ 0) :=
      Finset.sum_range_sub (fun i => phaseEulerSpectral β spectral (τ i)) n
    rw [hDsum, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_range_sub]
  have hLower : ∀ᵐ ω ∂P.law, H.indicator (fun _ => e) ω ≤
      (∑ i ∈ Finset.range n, J i ω) + |E n ω-X n ω| := by
    filter_upwards [hX] with ω hω
    have hE0 : E 0 ω = 0 := rfl
    by_cases hHit : ω ∈ H
    · have hHit' := hHit
      obtain ⟨i,hi,hEi⟩ := hHit'
      let p (j : ℕ) := e ≤ E j ω
      have hP : ∃ j, p j := ⟨i,hEi⟩
      let j := Nat.find hP
      have hEj : e ≤ E j ω := Nat.find_spec hP
      have hjn : j ≤ n := (Nat.find_min' hP (show p i from hEi)).trans hi
      have hpre (k : ℕ) (hk : k < j) : ω ∈ A k := fun l hl =>
        lt_of_not_ge (Nat.find_min hP (hl.trans_lt hk))
      have hpost (k : ℕ) (hk : j ≤ k) : ω ∉ A k := fun hh => (not_lt_of_ge hEj) (hh j hk)
      have hEq : (∑ k ∈ Finset.range n, J k ω) = E j ω := by
        calc
          _ = ∑ k ∈ Finset.range j, J k ω := by
            symm
            apply Finset.sum_subset (Finset.range_mono hjn)
            intro k _ hk
            have hk' := hpost k (le_of_not_gt fun h => hk (Finset.mem_range.mpr h))
            simp [J,W,hk']
          _ = ∑ k ∈ Finset.range j, (E (k+1) ω-E k ω) := by
            apply Finset.sum_congr rfl
            intro k hk
            simp only [J,W,indicator_of_mem (hpre k (Finset.mem_range.mp hk)),one_mul]
          _ = _ := by
            simpa only [hE0,sub_zero] using Finset.sum_range_sub (fun k => E k ω) j
      rw [indicator_of_mem hHit,hEq]
      exact hEj.trans (le_add_of_nonneg_right (abs_nonneg _))
    · have hAω : ∀ k ≤ n, ω ∈ A k := fun _ hk j hj => lt_of_not_ge fun h => hHit ⟨j,hj.trans hk,h⟩
      have hEq : (∑ k ∈ Finset.range n, J k ω) = E n ω := by
        calc
          _ = ∑ k ∈ Finset.range n, (E (k+1) ω-E k ω) := by
            apply Finset.sum_congr rfl
            intro k hk
            simp only [J,W,indicator_of_mem (hAω k (Finset.mem_range.mp hk).le),one_mul]
          _ = _ := by
            simpa only [hE0,sub_zero] using Finset.sum_range_sub (fun k => E k ω) n
      rw [indicator_of_notMem hHit,hEq]
      linarith [neg_le_abs (E n ω-X n ω), hω n le_rfl]
  have hIntLower := integral_mono_ae ((integrable_const e).indicator hHm)
    ((integrable_finsetSum _ fun i _ => hJ i).add (hErr n le_rfl).1) hLower
  change (∫ ω, H.indicator (fun _ => e) ω ∂P.law) ≤
    (∫ ω, (∑ i ∈ Finset.range n, J i ω) + |E n ω-X n ω| ∂P.law) at hIntLower
  rw [integral_indicator_const e hHm, smul_eq_mul, mul_comm,
    integral_add (integrable_finsetSum _ fun i _ => hJ i) (hErr n le_rfl).1] at hIntLower
  have hR : P.law.real H ≤
      (phaseEulerSpectral β spectral (τ n) - phaseEulerSpectral β spectral (τ 0) +
        (δ*(τ n-τ 0)+1)*η)/e := (le_div_iff₀ he).mpr (by linarith [hSum, (hErr n le_rfl).2])
  calc
    P.law H = ENNReal.ofReal (P.law.real H) := (ENNReal.ofReal_toReal (measure_ne_top P.law H)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hR

end SineBetaMom

end
