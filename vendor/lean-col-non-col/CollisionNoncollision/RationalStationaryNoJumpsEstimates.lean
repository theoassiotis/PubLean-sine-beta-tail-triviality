module

public import CollisionNoncollision.RationalStationaryNoJumps
public import CollisionNoncollision.RationalStationaryNoJumpsPlateaus
public import CollisionNoncollision.RationalCrossingEstimate

/-! Stationary dyadic crossing probabilities tend to zero by exact first-order locality. -/

@[expose] public section
namespace CollisionNoncollision
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal NNRat RealInnerProductSpace
noncomputable section

theorem dyadicGridTime_succ (n k : ℕ) :
    dyadicGridTime n (k + 1) = dyadicGridTime n k + dyadicGridTime n 1 := by
  simp only [dyadicGridTime, Nat.cast_add, Nat.cast_one]
  ring

theorem rationalNNReal_dyadicGridTime_one (n : ℕ) :
    rationalNNReal (dyadicGridTime n 1) = (((2 : ℝ) ^ n)⁻¹).toNNReal := by
  apply NNReal.coe_injective
  rw [Real.coe_toNNReal _ (by positivity)]
  change (dyadicGridTime n 1 : ℝ) = ((2 : ℝ) ^ n)⁻¹
  rw [dyadicGridTime_coe]
  simp only [Nat.cast_one, one_div]

theorem mixed_dyadicScalarCrossing_le {μ : Law} (hcl : Closable μ)
    {K : ℚ≥0 → Kernel Configuration Configuration} [∀ q, IsMarkovKernel (K q)]
    (hCK : ∀ r s : ℚ≥0, K (r + s) = K s ∘ₖ K r)
    (hK : ∀ q : ℚ≥0, K q =ᵐ[(μ : Measure Configuration)] properFormTransitionKernel hcl (rationalNNReal q))
    {p : Configuration → ℝ} (hp : Continuous p) {a b : ℝ}
    {f g : Configuration → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf01 : ∀ θ, f θ ∈ Icc (0 : ℝ) 1) (hg01 : ∀ θ, g θ ∈ Icc (0 : ℝ) 1)
    (hfLp : MemLp f 2 (μ : Measure Configuration)) (hgLp : MemLp g 2 (μ : Measure Configuration))
    (hfU : ∀ θ, p θ < a → f θ = 1) (hgV : ∀ θ, b < p θ → g θ = 1)
    (N n : ℕ) :
    ((μ : Measure Configuration).bind (rationalMarkovKernel K hCK))
        (dyadicScalarCrossing p a b N n) ≤
      ENNReal.ofReal ((2 * (N : ℝ)) *
        (⟪hfLp.toLp f, formSemigroup μ (((2 : ℝ) ^ n)⁻¹).toNNReal (hgLp.toLp g)⟫ /
          ((2 : ℝ) ^ n)⁻¹)) := by
  let M := (μ : Measure Configuration).bind (rationalMarkovKernel K hCK)
  let H := ⟪hfLp.toLp f, formSemigroup μ (((2 : ℝ) ^ n)⁻¹).toNNReal (hgLp.toLp g)⟫
  let B := ENNReal.ofReal H
  let E (k : ℕ) : Set (ℚ≥0 → Configuration) := {ω |
    (p (ω (dyadicGridTime n k)) < a ∧ b < p (ω (dyadicGridTime n (k + 1)))) ∨
      (p (ω (dyadicGridTime n (k + 1))) < a ∧ b < p (ω (dyadicGridTime n k)))}
  have hs : 0 < dyadicGridTime n 1 := by unfold dyadicGridTime; positivity
  have hEdge (k : ℕ) : M (E k) ≤ B + B := by
    have hd := mixed_rational_crossing_le hcl hCK hK (dyadicGridTime n k) hs
      (isOpen_lt hp continuous_const).measurableSet (isOpen_lt continuous_const hp).measurableSet
      hf hg hf01 hg01 hfLp hgLp hfU hgV
    have hr := mixed_rational_crossing_le hcl hCK hK (dyadicGridTime n k) hs
      (isOpen_lt continuous_const hp).measurableSet (isOpen_lt hp continuous_const).measurableSet
      hg hf hg01 hf01 hgLp hfLp hgV hfU
    rw [rationalNNReal_dyadicGridTime_one] at hd hr
    have hsym : ⟪hgLp.toLp g, formSemigroup μ (((2 : ℝ) ^ n)⁻¹).toNNReal (hfLp.toLp f)⟫ = H := by
      exact (formSemigroup_isSymmetric μ _ (hgLp.toLp g) (hfLp.toLp f)).symm.trans
        (real_inner_comm _ _)
    rw [hsym] at hr
    have hu := measure_union_le (μ := M)
      {ω | p (ω (dyadicGridTime n k)) < a ∧ b < p (ω (dyadicGridTime n (k + 1)))}
      {ω | p (ω (dyadicGridTime n (k + 1))) < a ∧ b < p (ω (dyadicGridTime n k))}
    apply hu.trans (add_le_add ?_ ?_)
    · simpa only [← dyadicGridTime_succ, mem_ofPred_eq, M, B, H] using hd
    · simpa only [← dyadicGridTime_succ, mem_ofPred_eq, M, B, and_comm] using hr
  have hSet : dyadicScalarCrossing p a b N n = ⋃ k ∈ Finset.range (N * 2 ^ n), E k := by
    ext ω
    simp only [dyadicScalarCrossing, mem_ofPred_eq, mem_iUnion, Finset.mem_range, E]
    aesop
  have hBound : M (dyadicScalarCrossing p a b N n) ≤ (N * 2 ^ n : ℕ) * (B + B) := by
    rw [hSet]
    apply (measure_biUnion_finset_le _ _).trans
    calc
      (∑ k ∈ Finset.range (N * 2 ^ n), M (E k)) ≤ ∑ k ∈ Finset.range (N * 2 ^ n), (B + B) :=
        Finset.sum_le_sum fun k _ => hEdge k
      _ = _ := by simp; ring
  apply hBound.trans_eq
  calc
    ((N * 2 ^ n : ℕ) : ℝ≥0∞) * (B + B) =
        (ENNReal.ofReal ((N * 2 ^ n : ℕ) : ℝ) * ENNReal.ofReal 2) * ENNReal.ofReal H := by
      simp only [B, ← two_mul, ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
      ring
    _ = ENNReal.ofReal ((((N * 2 ^ n : ℕ) : ℝ) * 2) * H) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    _ = _ := by
      congr 1
      dsimp only [H]
      push_cast
      field_simp

theorem tendsto_mixed_dyadicScalarCrossing_zero {μ : Law} (hcl : Closable μ)
    {K : ℚ≥0 → Kernel Configuration Configuration} [∀ q, IsMarkovKernel (K q)]
    (hCK : ∀ r s : ℚ≥0, K (r + s) = K s ∘ₖ K r)
    (hK : ∀ q : ℚ≥0, K q =ᵐ[(μ : Measure Configuration)] properFormTransitionKernel hcl (rationalNNReal q))
    (p : Core μ) (hp : Continuous p.val) {a b : ℝ} (hab : a < b) (N : ℕ) :
    Tendsto (fun n => ((μ : Measure Configuration).bind (rationalMarkovKernel K hCK))
      (dyadicScalarCrossing p.val a b N n)) atTop (𝓝 0) := by
  obtain ⟨f, g, hf, hg, hf01, hg01, hfU, hgV, U, hU, hfzero, hgSupp⟩ :=
    exists_separated_core_crossing_plateaus p hp hab
  have hFD : ClosedDomain μ f.val := ⟨_, hasClosedEnergy_of_isCore f.property⟩
  have hGD : ClosedDomain μ g.val := ⟨_, hasClosedEnergy_of_isCore g.property⟩
  have hmesh : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)),
      Eventually.of_forall fun n => (show (0 : ℝ) < ((2 : ℝ) ^ n)⁻¹ from by positivity)⟩
  have hlim := ((formSemigroup_off_diagonal_tendsto hcl f.property.2.1 g.property.2.1
    hFD hGD hU hfzero hgSupp).comp hmesh).const_mul (2 * (N : ℝ))
  simp only [mul_zero] at hlim
  have hENN := ENNReal.tendsto_ofReal hlim
  simp only [ENNReal.ofReal_zero] at hENN
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hENN
    (fun _ => bot_le) (fun n => mixed_dyadicScalarCrossing_le hcl hCK hK hp hf.measurable hg.measurable
      hf01 hg01 f.property.2.1 g.property.2.1 hfU hgV N n)

                                                                          
                                                                           
                                                                            
theorem ae_mixed_rational_oneSided_limits_eq {μ : Law} (hcl : Closable μ)
    {K : ℚ≥0 → Kernel Configuration Configuration} [∀ q, IsMarkovKernel (K q)]
    (hCK : ∀ r s : ℚ≥0, K (r + s) = K s ∘ₖ K r)
    (hK : ∀ q : ℚ≥0, K q =ᵐ[(μ : Measure Configuration)] properFormTransitionKernel hcl (rationalNNReal q)) :
    ∀ᵐ ω ∂((μ : Measure Configuration).bind (rationalMarkovKernel K hCK)),
      ∀ t : ℝ, 0 < t → ∀ l r : Configuration,
        Tendsto ω (comap (fun q : ℚ≥0 => (q : ℝ)) (𝓝[<] t)) (𝓝 l) →
        Tendsto ω (comap (fun q : ℚ≥0 => (q : ℝ)) (𝓝[>] t)) (𝓝 r) →
        (∀ q : ℚ≥0, (q : ℝ) = t → ω q = r) → l = r := by
  obtain ⟨p, hp, hsep⟩ := exists_countable_continuous_core_separating μ
  apply ae_oneSided_limits_eq_of_dyadic_crossing_null
    ((μ : Measure Configuration).bind (rationalMarkovKernel K hCK)) (fun i => (p i).val) hp hsep
  intro i a b N hab
  exact measure_eventually_eq_zero_of_tendsto_measure _ _
    (tendsto_mixed_dyadicScalarCrossing_zero hcl hCK hK (p i) (hp i) (by exact_mod_cast hab) N)

end
end CollisionNoncollision
