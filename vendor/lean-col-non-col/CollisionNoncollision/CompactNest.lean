module

public import CollisionNoncollision.ClosedEnergyLowerSemicontinuity
public import CollisionNoncollision.ConfigurationCompactness
public import CollisionNoncollision.ContinuousCore
public import CollisionNoncollision.CoreCalculus
public import CollisionNoncollision.CountCutoffs
public import Mathlib.Analysis.Calculus.MeanValue

/-! A compact nest for the configuration form. Increasing compact sets
control the count in every bounded window. Smooth tests for large counts
localize each core function with arbitrarily small cost in form norm. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory Set Finset
open scoped Classical ContDiff ENNReal Topology

noncomputable section

private def smoothCutoff (x : ℝ) : ℝ := Real.smoothTransition (2 * x)

private theorem contDiff_smoothCutoff : ContDiff ℝ ∞ smoothCutoff :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)

private theorem smoothCutoff_deriv_bound :
    ∃ D : ℝ, 0 < D ∧ ∀ x, |deriv smoothCutoff x| ≤ D := by
  obtain ⟨D, hD, hb⟩ := exists_smoothTransition_deriv_bound
  refine ⟨2 * D, by positivity, fun x => ?_⟩
  have hx : HasDerivAt (fun t : ℝ => 2 * t) 2 x := by
    simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
  have hs : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (2 * x)) (2 * x) :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable (by decide) (2 * x) |>.hasDerivAt
  change |deriv (Real.smoothTransition ∘ fun t : ℝ => 2 * t) x| ≤ _
  rw [(hs.comp x hx).deriv, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
  exact mul_le_mul_of_nonneg_left (hb _) (by norm_num)

private theorem sq_smoothCutoff_le {D : ℝ} (hD : ∀ x, |deriv smoothCutoff x| ≤ D) (x : ℝ) :
    ENNReal.ofReal (smoothCutoff x ^ 2) ≤ ENNReal.ofReal (D ^ 2) * ENNReal.ofReal (x ^ 2) := by
  have hL := Convex.norm_image_sub_le_of_norm_deriv_le (f := smoothCutoff) (s := univ)
    (fun t _ => contDiff_smoothCutoff.differentiable (by simp) t)
    (fun t _ => by simpa only [Real.norm_eq_abs] using hD t) (convex_univ : Convex ℝ (univ : Set ℝ))
    (mem_univ 0) (mem_univ x)
  have hzero : smoothCutoff 0 = 0 := by simp [smoothCutoff]
  rw [hzero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hL
  rw [← ENNReal.ofReal_mul (sq_nonneg D)]
  apply ENNReal.ofReal_le_ofReal
  simpa only [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hL 2

def highEnergyPart (F : Configuration → ℝ≥0∞) (R : ℕ) (θ : Configuration) : ℝ≥0∞ :=
  if F θ ≤ R then 0 else F θ

theorem exists_lintegral_highEnergyPart_lt {μ : Law} {F : Configuration → ℝ≥0∞}
    (hF : Measurable F) (hfin : (∫⁻ θ, F θ ∂(μ : Measure Configuration)) < ⊤)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ R : ℕ, (∫⁻ θ, highEnergyPart F R θ ∂(μ : Measure Configuration)) < ε := by
  have hm (R : ℕ) : Measurable (highEnergyPart F R) :=
    measurable_const.piecewise (measurableSet_le hF measurable_const) hF
  have hT := tendsto_lintegral_of_dominated_convergence (μ := (μ : Measure Configuration))
    (F := highEnergyPart F) (f := fun _ => 0) F hm
    (fun R => Eventually.of_forall fun θ => by unfold highEnergyPart; split <;> simp)
    hfin.ne
  have hT' := hT (by
    filter_upwards [ae_lt_top hF hfin.ne] with θ hθ
    obtain ⟨R, hR⟩ := exists_nat_ge (F θ).toReal
    have hR' : F θ ≤ (R : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_toReal hθ.ne, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hR
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop R] with k hk
    exact (ite_eq_left (hR'.trans (by exact_mod_cast hk))).symm)
  simp only [lintegral_zero] at hT'
  exact (hT'.eventually (gt_mem_nhds hε)).exists

theorem weighted_lintegral_le_of_l2 {μ : Law} (F : Configuration → ℝ≥0∞)
    {v : Configuration → ℝ} (hv : Measurable v) (hV : ∀ θ, v θ ∈ Icc (0 : ℝ) 1) (R : ℕ) :
    (∫⁻ θ, ENNReal.ofReal (v θ ^ 2) * F θ ∂(μ : Measure Configuration)) ≤
      (R : ℝ≥0∞) * l2DistanceSq μ v 0 +
      (∫⁻ θ, highEnergyPart F R θ ∂(μ : Measure Configuration)) := by
  have hR : Measurable (fun θ => (R : ℝ≥0∞) * ‖v θ‖ₑ ^ (2 : ℕ)) :=
    measurable_const.mul (hv.enorm.pow_const 2)
  rw [l2DistanceSq_zero_eq_lintegral μ hv.aestronglyMeasurable,
    ← lintegral_const_mul _ (hv.enorm.pow_const 2), ← lintegral_add_left hR]
  apply lintegral_mono
  intro θ
  have hv' : ‖v θ‖ₑ ^ (2 : ℕ) = ENNReal.ofReal (v θ ^ 2) := by
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  change ENNReal.ofReal (v θ ^ 2) * F θ ≤
    (R : ℝ≥0∞) * ‖v θ‖ₑ ^ (2 : ℕ) + highEnergyPart F R θ
  rw [hv']
  by_cases h : F θ ≤ (R : ℝ≥0∞)
  · rw [highEnergyPart, ite_eq_left h, add_zero, mul_comm (R : ℝ≥0∞)]
    exact mul_le_mul' le_rfl h
  · rw [highEnergyPart, ite_eq_right h]
    have hz : ENNReal.ofReal (v θ ^ 2) ≤ 1 := ENNReal.ofReal_le_one.mpr
      (by simpa using pow_le_pow_left₀ (hV θ).1 (hV θ).2 2)
    exact ((mul_le_mul' hz (le_rfl : F θ ≤ F θ)).trans_eq (one_mul _)).trans le_add_self

private theorem l2DistanceSq_comp_smoothCutoff_le {μ : Law} {f : Configuration → ℝ}
    (hf : Measurable f) {D : ℝ} (hD : ∀ x, |deriv smoothCutoff x| ≤ D) :
    l2DistanceSq μ (smoothCutoff ∘ f) 0 ≤ ENNReal.ofReal (D ^ 2) * l2DistanceSq μ f 0 := by
  rw [l2DistanceSq_zero_eq_lintegral μ (contDiff_smoothCutoff.continuous.measurable.comp hf).aestronglyMeasurable,
    l2DistanceSq_zero_eq_lintegral μ hf.aestronglyMeasurable,
    ← lintegral_const_mul _ (hf.enorm.pow_const 2)]
  apply lintegral_mono
  intro θ
  simp only [Function.comp_apply, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  exact sq_smoothCutoff_le hD (f θ)

private theorem l2DistanceSq_mul_le {μ : Law} {f g : Configuration → ℝ}
    (hf : Measurable f) (hg : Measurable g) {M : ℝ} (hM : ∀ θ, |f θ| ≤ M) :
    l2DistanceSq μ (f * g) 0 ≤ ENNReal.ofReal (M ^ 2) * l2DistanceSq μ g 0 := by
  rw [l2DistanceSq_zero_eq_lintegral μ (hf.mul hg).aestronglyMeasurable,
    l2DistanceSq_zero_eq_lintegral μ hg.aestronglyMeasurable,
    ← lintegral_const_mul _ (hg.enorm.pow_const 2)]
  apply lintegral_mono
  intro θ
  simp only [Pi.mul_apply, Real.enorm_eq_ofReal_abs, abs_mul,
    ENNReal.ofReal_mul (abs_nonneg (f θ)), mul_pow]
  apply mul_le_mul' _ le_rfl
  rw [← ENNReal.ofReal_pow (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) (hM θ) 2)

private theorem corePartialSum_cost_le {μ : Law} (u : ℕ → Core μ) (n : ℕ) :
    preEnergy μ (corePartialSum μ u n).val + l2DistanceSq μ (corePartialSum μ u n).val 0 ≤
      ∑' j, weightedCoreCost μ u j := by
  refine (add_le_add (preEnergy_corePartialSum_le μ u n) (l2DistanceSq_corePartialSum_le μ u n)).trans ?_
  rw [← Finset.sum_add_distrib]
  simpa only [weightedCoreCost, mul_add] using ENNReal.sum_le_tsum (range n) (f := weightedCoreCost μ u)

private def countCompactSet {μ : Law} (u : ℕ → Core μ) : Set Configuration :=
  ⋂ j, {θ | (u j).val θ ≤ 1 / 2}

private theorem isCompact_countCompactSet {μ : Law} (u : ℕ → Core μ)
    (N : ℕ → ℕ)
    (hcount : ∀ j θ, N j ≤ θ.count (Icc (-((j : ℝ) + 2)) ((j : ℝ) + 2)) → (u j).val θ = 1) :
    IsCompact (countCompactSet u) := by
  have hclosed : IsClosed (countCompactSet u) :=
    isClosed_iInter fun j => isClosed_le (u j).property.1.continuous continuous_const
  apply isCompact_of_isClosed_of_uniform_local_count_bound hclosed
  refine fun j => ⟨N j, fun θ hθ => ?_⟩
  have hc : θ.count (window ((j : ℝ) + 2)) ≤ θ.count (Icc (-((j : ℝ) + 2)) ((j : ℝ) + 2)) := by
    unfold SineBetaDLR.Configuration.count
    exact Nat.floor_mono (ENNReal.toReal_mono isCompact_Icc.measure_lt_top.ne
      (measure_mono Ioo_subset_Icc_self))
  apply hc.trans
  apply le_of_not_ge
  intro hj
  have h := mem_iInter.mp hθ j
  change (u j).val θ ≤ 1 / 2 at h
  rw [hcount j θ hj] at h
  norm_num at h

private theorem tendsToL2_of_uniform_bound {μ : Law} (u : ℕ → Core μ) {g : Configuration → ℝ}
    {M : ℝ} (hM : ∀ j θ, |(u j).val θ| ≤ M)
    (hpt : ∀ θ, Tendsto (fun j => (u j).val θ) atTop (𝓝 (g θ))) :
    MemLp g 2 (μ : Measure Configuration) ∧ ApproximatesL2 μ u g ∧
    Tendsto (fun j => l2DistanceSq μ (u j).val 0) atTop (𝓝 (l2DistanceSq μ g 0)) := by
  have hum (j : ℕ) : Measurable (u j).val := measurable_of_isLocal (u j).property.1.1
  have hgm : Measurable g := measurable_of_tendsto_metrizable hum (tendsto_pi_nhds.2 hpt)
  have hgM (θ : Configuration) : |g θ| ≤ M := by
    have h := le_of_tendsto ((hpt θ).norm) (Eventually.of_forall fun j => by
      simpa only [Real.norm_eq_abs] using hM j θ)
    simpa only [Real.norm_eq_abs] using h
  have hgLp : MemLp g 2 (μ : Measure Configuration) :=
    MemLp.of_bound hgm.aestronglyMeasurable M (ae_of_all _ fun θ => by
      simpa only [Real.norm_eq_abs] using hgM θ)
  refine ⟨hgLp, ?_, ?_⟩
  · have he (j : ℕ) : l2DistanceSq μ (u j).val g =
        ∫⁻ θ, ‖(u j).val θ - g θ‖ₑ ^ (2 : ℕ) ∂(μ : Measure Configuration) := by
      simpa only [l2DistanceSq, Pi.zero_apply, Pi.sub_apply, sub_zero] using
        l2DistanceSq_zero_eq_lintegral μ ((hum j).sub hgm).aestronglyMeasurable
    have hm (j : ℕ) : Measurable (fun θ => ‖(u j).val θ - g θ‖ₑ ^ (2 : ℕ)) :=
      ((hum j).sub hgm).enorm.pow_const 2
    have hbound (j : ℕ) : ∀ᵐ θ ∂(μ : Measure Configuration),
        ‖(u j).val θ - g θ‖ₑ ^ (2 : ℕ) ≤ ENNReal.ofReal ((2 * M) ^ 2) := by
      apply Eventually.of_forall
      intro θ
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      apply pow_le_pow_left₀ (abs_nonneg _)
      refine (abs_sub _ _).trans ?_
      linarith [hM j θ, hgM θ]
    have hlim := tendsto_lintegral_of_dominated_convergence (μ := (μ : Measure Configuration))
      (F := fun j θ => ‖(u j).val θ - g θ‖ₑ ^ (2 : ℕ)) (f := fun _ => 0)
      (fun _ => ENNReal.ofReal ((2 * M) ^ 2)) hm hbound (by simp) (Eventually.of_forall fun θ => by
        have hh := ENNReal.Tendsto.pow (n := 2) (((hpt θ).sub (tendsto_const_nhds (x := g θ))).enorm)
        simpa only [sub_self, enorm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hh)
    simpa only [ApproximatesL2, he, lintegral_zero] using hlim
  · have hm (j : ℕ) : Measurable (fun θ => ‖(u j).val θ‖ₑ ^ (2 : ℕ)) := (hum j).enorm.pow_const 2
    have hbound (j : ℕ) : ∀ᵐ θ ∂(μ : Measure Configuration),
        ‖(u j).val θ‖ₑ ^ (2 : ℕ) ≤ ENNReal.ofReal (M ^ 2) := by
      apply Eventually.of_forall
      intro θ
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) (hM j θ) 2)
    have hlim := tendsto_lintegral_of_dominated_convergence (μ := (μ : Measure Configuration))
      (F := fun j θ => ‖(u j).val θ‖ₑ ^ (2 : ℕ)) (f := fun θ => ‖g θ‖ₑ ^ (2 : ℕ))
      (fun _ => ENNReal.ofReal (M ^ 2)) hm hbound (by simp)
      (Eventually.of_forall fun θ => ENNReal.Tendsto.pow (n := 2) ((hpt θ).enorm))
    simpa only [l2DistanceSq_zero_eq_lintegral μ (hum _).aestronglyMeasurable,
      l2DistanceSq_zero_eq_lintegral μ hgm.aestronglyMeasurable] using hlim

private theorem finite_localization_cost {μ : Law} {f : Configuration → ℝ} (hf : IsCore μ f)
    (u : ℕ → Core μ) (n R : ℕ) {M D : ℝ} (hM : ∀ θ, |f θ| ≤ M)
    (hD : ∀ x, |deriv smoothCutoff x| ≤ D) {δ : ℝ≥0∞}
    (hcost : (∑' j, weightedCoreCost μ u j) ≤ δ) :
    let p := smoothCutoff ∘ (corePartialSum μ u n).val
    let A := ENNReal.ofReal (M ^ 2)
    let B := ENNReal.ofReal (D ^ 2)
    preEnergy μ (f * p) ≤ 2 * ((A + R) * B * δ +
      ∫⁻ θ, highEnergyPart (squareField f) R θ ∂(μ : Measure Configuration)) ∧
    l2DistanceSq μ (f * p) 0 ≤ A * B * δ := by
  let s := (corePartialSum μ u n).val
  let p := smoothCutoff ∘ s
  let A := ENNReal.ofReal (M ^ 2)
  let B := ENNReal.ofReal (D ^ 2)
  have hs : IsCore μ s := (corePartialSum μ u n).property
  have hp := hs.comp contDiff_smoothCutoff hD
  have hpm := measurable_of_isLocal hp.1.1
  have hp01 (θ : Configuration) : p θ ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hc := (corePartialSum_cost_le u n).trans hcost
  have hE : preEnergy μ p ≤ B * δ :=
    (preEnergy_comp_le hs.1 contDiff_smoothCutoff hD).trans
      (mul_le_mul' le_rfl (le_self_add.trans hc))
  have hL : l2DistanceSq μ p 0 ≤ B * δ :=
    (l2DistanceSq_comp_smoothCutoff_le (measurable_of_isLocal hs.1.1) hD).trans
      (mul_le_mul' le_rfl (le_add_self.trans hc))
  have hA : (∫⁻ θ, ENNReal.ofReal (f θ ^ 2) * squareField p θ ∂(μ : Measure Configuration)) ≤ A * (B * δ) := by
    refine (lintegral_mono (g := fun θ => A * squareField p θ) fun θ => ?_).trans ?_
    · refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hM θ) 2
    · rw [lintegral_const_mul _ (measurable_squareField hp.1)]
      exact mul_le_mul' le_rfl hE
  have hB := (weighted_lintegral_le_of_l2 (squareField f) hpm hp01 R).trans
    (add_le_add (mul_le_mul' (le_rfl : (R : ℝ≥0∞) ≤ R) hL) le_rfl)
  refine ⟨(preEnergy_mul_le_weighted hf.1 hp.1).trans ?_, ?_⟩
  · refine (mul_le_mul' le_rfl (add_le_add hA hB)).trans_eq ?_
    rw [← add_assoc, ← add_mul, ← mul_assoc]
  · exact (l2DistanceSq_mul_le (measurable_of_isLocal hf.1.1) hpm hM).trans
      (by rw [mul_assoc]; exact mul_le_mul' le_rfl hL)

private theorem exists_compact_localization {μ : Law} (hcl : Closable μ)
    {f : Configuration → ℝ} (hf : IsCore μ f) (u : ℕ → Core μ)
    (hu : ∀ j θ, 0 ≤ (u j).val θ) (R : ℕ) {M D : ℝ} (hM : ∀ θ, |f θ| ≤ M)
    (hD : ∀ x, |deriv smoothCutoff x| ≤ D) {δ : ℝ≥0∞}
    (hcost : (∑' j, weightedCoreCost μ u j) ≤ δ)
    (hfin : 2 * ((ENNReal.ofReal (M ^ 2) + R) * ENNReal.ofReal (D ^ 2) * δ +
      ∫⁻ θ, highEnergyPart (squareField f) R θ ∂(μ : Measure Configuration)) < ⊤) :
    ∃ g : Configuration → ℝ, ClosedDomain μ g ∧
      (∀ θ, θ ∉ countCompactSet u → g θ = 0) ∧
      formNormSq μ (f - g) ≤
        2 * ((ENNReal.ofReal (M ^ 2) + R) * ENNReal.ofReal (D ^ 2) * δ +
          ∫⁻ θ, highEnergyPart (squareField f) R θ ∂(μ : Measure Configuration)) +
        ENNReal.ofReal (M ^ 2) * ENNReal.ofReal (D ^ 2) * δ := by
  let p (n : ℕ) := smoothCutoff ∘ (corePartialSum μ u n).val
  let q (θ : Configuration) := ⨆ n, p n θ
  let z : ℕ → Core μ := fun n => ⟨f * p n, hf.mul ((corePartialSum μ u n).property.comp contDiff_smoothCutoff hD)⟩
  have hp (n : ℕ) (θ : Configuration) : p n θ ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hmono (θ : Configuration) : Monotone (fun n => p n θ) := by
    apply monotone_nat_of_le_succ
    intro n
    apply Real.smoothTransition.monotone
    have hS : (corePartialSum μ u n).val θ ≤ (corePartialSum μ u (n + 1)).val θ := by
      simp only [corePartialSum, sum_range_succ, Pi.add_apply, Finset.sum_apply]
      exact le_add_of_nonneg_right (hu n θ)
    exact mul_le_mul_of_nonneg_left hS (by norm_num)
  have hpBound (θ : Configuration) : BddAbove (range (fun n => p n θ)) :=
    ⟨1, fun _ ⟨n, hn⟩ => hn ▸ (hp n θ).2⟩
  have hpt (θ : Configuration) : Tendsto (fun j => (z j).val θ) atTop (𝓝 (f θ * q θ)) :=
    tendsto_const_nhds.mul (tendsto_atTop_ciSup (hmono θ) (hpBound θ))
  have hzM (j : ℕ) (θ : Configuration) : |(z j).val θ| ≤ M := by
    change |f θ * p j θ| ≤ M
    rw [abs_mul, abs_of_nonneg (hp j θ).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hp j θ).2).trans (hM θ)
  obtain ⟨hLp, hap, hL⟩ := tendsToL2_of_uniform_bound z hzM hpt
  obtain ⟨e, he, hE⟩ := HasClosedEnergy.of_tendsto_of_bound hLp z hap hfin.ne
    (fun n => (finite_localization_cost hf u n R hM hD hcost).1)
  let v := fun θ => f θ * q θ
  let g := f - v
  have hdom : ClosedDomain μ f := ⟨_, hasClosedEnergy_of_isCore hf⟩
  have hvd : ClosedDomain μ v := ⟨_, hE⟩
  refine ⟨g, hdom.sub hvd, ?_, ?_⟩
  · intro θ hθ
    have hN : ∃ j, 1 / 2 < (u j).val θ := by
      simpa only [countCompactSet, mem_iInter, not_forall, mem_ofPred_eq, not_le] using hθ
    obtain ⟨j, hj⟩ := hN
    have hsum : (u j).val θ ≤ (corePartialSum μ u (j + 1)).val θ := by
      simp only [corePartialSum, Finset.sum_apply]
      exact single_le_sum (fun i _ => hu i θ) (mem_range.mpr (Nat.lt_succ_self _))
    have hOne : p (j + 1) θ = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    have hq : q θ = 1 := le_antisymm (ciSup_le (fun i => (hp i θ).2))
      (hOne ▸ le_ciSup (hpBound θ) (j + 1))
    change f θ - f θ * q θ = 0
    rw [hq, mul_one, sub_self]
  · have heq : f - g = v := by funext θ; simp [g]
    rw [heq, formNormSq, closedEnergy_eq_of_hasClosedEnergy hcl hE]
    exact add_le_add he (le_of_tendsto hL (Eventually.of_forall fun n =>
      (finite_localization_cost hf u n R hM hD hcost).2))

/-- The actual closed form of any probability law with a closable pre-form
has a compact nest in the vague configuration topology. -/
theorem exists_compact_nest_of_closable {μ : Law} (hcl : Closable μ) :
    ∃ F : ℕ → Set Configuration, IsNest μ F ∧ ∀ n, IsCompact (F n) := by
  let ε (n : ℕ) := (1 / 2 : ℝ) ^ (n + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  let δ (n j : ℕ) := (ε n / 2) * (1 / 4 : ℝ) ^ (j + 1)
  have hδ (n j : ℕ) : 0 < δ n j := mul_pos (half_pos (hε n)) (pow_pos (by norm_num) _)
  choose N u _ _ h01 hCount hΓ hMass using fun (n j : ℕ) =>
    exists_smooth_count_cutoff μ ((j : ℝ) + 2) (hδ n j)
  have hcost (n : ℕ) : (∑' j, weightedCoreCost μ (u n) j) ≤ ENNReal.ofReal (ε n) := by
    apply weightedCoreCost_tsum_le_of_geometric (u n) (hε n).le
    intro j
    have hE : preEnergy μ (u n j).val ≤ ENNReal.ofReal (δ n j) := by
      refine (lintegral_mono (g := fun _ => ENNReal.ofReal (δ n j)) (hΓ n j)).trans_eq ?_
      simp
    refine (add_le_add hE (hMass n j)).trans_eq ?_
    rw [← ENNReal.ofReal_add (hδ n j).le (hδ n j).le]
    congr 1
    dsimp [δ]
    ring
  have hεt : Tendsto (fun n => ENNReal.ofReal (ε n)) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (by norm_num)).comp (tendsto_add_atTop_nat 1)
    simpa only [ENNReal.ofReal_zero, Function.comp_def, ε] using ENNReal.tendsto_ofReal h
  let K (n : ℕ) := countCompactSet (u n)
  let F := accumulate K
  have hK (n : ℕ) : IsCompact (K n) := isCompact_countCompactSet (u n) (N n) (hCount n)
  have hF (n : ℕ) : IsCompact (F n) := isCompact_accumulate hK n
  refine ⟨F, ⟨monotone_accumulate, fun n => (hF n).isClosed, ?_⟩, hF⟩
  intro f hf c hc
  have hc4 : 0 < c / 4 := ENNReal.div_pos_iff.mpr ⟨hc.ne', by norm_num⟩
  have hc16 : 0 < c / 16 := ENNReal.div_pos_iff.mpr ⟨hc.ne', by norm_num⟩
  obtain ⟨f₀, hf₀, hf₀D, hf₀E⟩ := formDense_core hcl f hf (c / 4) hc4
  obtain ⟨M, hM⟩ := hf₀.1.2.1
  obtain ⟨D, _, hD⟩ := smoothCutoff_deriv_bound
  obtain ⟨R, hR⟩ := exists_lintegral_highEnergyPart_lt (measurable_squareField hf₀.1) hf₀.2.2 hc16
  let T := ∫⁻ θ, highEnergyPart (squareField f₀) R θ ∂(μ : Measure Configuration)
  let A := ENNReal.ofReal (M ^ 2)
  let B := ENNReal.ofReal (D ^ 2)
  let b (n : ℕ) := 2 * ((A + R) * B * ENNReal.ofReal (ε n) + T) + A * B * ENNReal.ofReal (ε n)
  have hAb : A * B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hBb : (A + R) * B ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.natCast_ne_top R⟩) ENNReal.ofReal_ne_top
  have h₁ := ENNReal.Tendsto.const_mul (a := (A + R) * B) hεt (Or.inr hBb)
  have h₂ := ENNReal.Tendsto.const_mul (a := A * B) hεt (Or.inr hAb)
  have hbt : Tendsto b atTop (𝓝 (2 * T)) := by
    have h₀ := ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞))
      (h₁.add (tendsto_const_nhds (x := T))) (Or.inr (by norm_num))
    simpa only [b, mul_zero, zero_add, add_zero] using h₀.add h₂
  have hT : 2 * T < c / 4 := by
    calc
      _ < 2 * (c / 16) := ENNReal.mul_lt_mul_right (a := 2) (by norm_num) (by norm_num) hR
      _ ≤ 4 * (c / 16) := mul_le_mul' (by norm_num) le_rfl
      _ = c / 4 := by
        apply (ENNReal.mul_left_inj (c := 4) (by norm_num) (by norm_num)).mp
        rw [ mul_comm (4 : ℝ≥0∞) (c / 16), mul_assoc,
          show (4 : ℝ≥0∞) * 4 = 16 by norm_num,
          ENNReal.div_mul_cancel (by norm_num) (by norm_num),
          ENNReal.div_mul_cancel (by norm_num) (by norm_num)]
  obtain ⟨n, hn⟩ := (hbt.eventually (gt_mem_nhds hT)).exists
  have hfin : 2 * ((A + R) * B * ENNReal.ofReal (ε n) + T) < ⊤ :=
    lt_of_le_of_lt le_self_add (hn.trans_le le_top)
  obtain ⟨g, hg, hsup, hgcost⟩ := exists_compact_localization hcl hf₀ (u n)
    (fun j θ => (h01 n j θ).1) R hM hD (hcost n) hfin
  refine ⟨g, ⟨n, Eventually.of_forall fun θ hθ => hsup θ (fun h => hθ (subset_accumulate h))⟩, hg, ?_⟩
  have heq : f - g = (f - f₀) + (f₀ - g) := by funext θ; simp only [Pi.add_apply, Pi.sub_apply]; ring
  rw [heq]
  refine (formNormSq_add_le hcl (hf.sub hf₀D) (hf₀D.sub hg)).trans_lt ?_
  have hr (x : ℝ≥0∞) (hx : x < c / 4) : 2 * x < 2 * (c / 4) :=
    ENNReal.mul_lt_mul_right (a := 2) (by norm_num) (by norm_num) hx
  calc
    _ < 2 * (c / 4) + 2 * (c / 4) := ENNReal.add_lt_add (hr _ hf₀E) (hr _ (hgcost.trans_lt hn))
    _ = c := by
      rw [← add_mul, show (2 : ℝ≥0∞) + 2 = 4 by norm_num, mul_comm,
        ENNReal.div_mul_cancel (by norm_num) (by norm_num)]

end

end CollisionNoncollision

end
