module

public import SineBetaMom.ReferenceMainResults
public import SineBetaMom.CorrelationPrefactor
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

@[expose] public section

open Filter Set
open scoped Topology BigOperators

namespace SineBetaTailTriviality

open SineBetaMom

/-- Gamma factors at the Morris lattice of spacing theta. -/
noncomputable def countGamma (θ : ℝ) (j : ℕ) : ℝ := Real.Gamma (1+θ*(j : ℝ))

noncomputable def morrisCountConstant (θ : ℝ) (m : ℕ) : ℝ :=
  (countGamma θ 1 / (2*Real.pi))^m *
    ∏ j ∈ Finset.range m, countGamma θ j / countGamma θ (m+j)

noncomputable def morrisCountTail (θ : ℝ) (m N : ℕ) : ℝ :=
  ∏ j ∈ Finset.Ico 1 m, countGamma θ (N+j) / countGamma θ (N-m+j)

theorem countGamma_pos {θ : ℝ} (hθ : 0 ≤ θ) (j : ℕ) : 0 < countGamma θ j :=
  Real.Gamma_pos_of_pos (by have := Nat.cast_nonneg (α := ℝ) j; positivity)

/-- A uniform lower bound follows just from recurrence and monotonicity. -/
theorem gamma_half_le_of_one_le {x : ℝ} (hx : 1 ≤ x) : 1/2 ≤ Real.Gamma x := by
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hG : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hxpos
  by_cases hx2 : x ≤ 2
  · have h := Real.Gamma_strictMonoOn_Ici.monotoneOn (show (2 : ℝ) ∈ Ici 2 from le_rfl)
      (show x+1 ∈ Ici 2 from (show 2 ≤ x+1 by linarith)) (by linarith : (2 : ℝ) ≤ x+1)
    rw [Real.Gamma_two, Real.Gamma_add_one hxpos.ne'] at h
    nlinarith
  · have h := Real.Gamma_strictMonoOn_Ici.monotoneOn (show (2 : ℝ) ∈ Ici 2 from le_rfl)
      (show x ∈ Ici 2 from (lt_of_not_ge hx2).le) (lt_of_not_ge hx2).le
    rw [Real.Gamma_two] at h
    linarith

theorem gamma_le_one_on_Icc {x : ℝ} (hx : x ∈ Icc (1 : ℝ) 2) : Real.Gamma x ≤ 1 := by
  have h := Real.convexOn_Gamma.le_max_of_mem_Icc
    (by norm_num : (1 : ℝ) ∈ Ioi 0) (by norm_num : (2 : ℝ) ∈ Ioi 0) hx
  simpa only [Real.Gamma_one, Real.Gamma_two, max_self] using h

/-- The Gamma ratio needed in the Morris coefficient is uniformly at most two. -/
theorem gamma_ratio_le_two {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.Gamma a / Real.Gamma b ≤ 2 := by
  have hb : 1 ≤ b := ha.trans hab
  have hGb : 0 < Real.Gamma b := Real.Gamma_pos_of_pos (lt_of_lt_of_le zero_lt_one hb)
  apply (div_le_iff₀ hGb).mpr
  by_cases ha2 : a ≤ 2
  · have hA := gamma_le_one_on_Icc ⟨ha, ha2⟩
    have hB := gamma_half_le_of_one_le hb
    linarith
  · have h := Real.Gamma_strictMonoOn_Ici.monotoneOn (show a ∈ Ici 2 from (lt_of_not_ge ha2).le)
      (show b ∈ Ici 2 from (lt_of_not_ge ha2).le.trans hab) hab
    linarith

theorem countGamma_ratio_le_two {θ : ℝ} (hθ : 0 ≤ θ) (m j : ℕ) :
    countGamma θ j / countGamma θ (m+j) ≤ 2 := by
  change Real.Gamma (1+θ*(j : ℝ)) / Real.Gamma (1+θ*((m+j : ℕ) : ℝ)) ≤ 2
  apply gamma_ratio_le_two
  · linarith [mul_nonneg hθ (Nat.cast_nonneg (α := ℝ) j)]
  · push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) m]

theorem morrisCountConstant_nonneg {θ : ℝ} (hθ : 0 ≤ θ) (m : ℕ) :
    0 ≤ morrisCountConstant θ m := by
  unfold morrisCountConstant
  exact mul_nonneg (pow_nonneg (div_nonneg (countGamma_pos hθ 1).le (by positivity)) _)
    (Finset.prod_nonneg fun j _ => div_nonneg (countGamma_pos hθ j).le (countGamma_pos hθ _).le)

/-- An exponential-in-order bound on the finite Gamma-product constant. -/
theorem morrisCountConstant_le {θ : ℝ} (hθ : 0 ≤ θ) (m : ℕ) :
    morrisCountConstant θ m ≤ (countGamma θ 1 / Real.pi)^m := by
  have hProd : (∏ j ∈ Finset.range m, countGamma θ j / countGamma θ (m+j)) ≤ (2 : ℝ)^m := by
    calc
      _ ≤ ∏ _j ∈ Finset.range m, (2 : ℝ) := Finset.prod_le_prod₀
        (fun j _ => div_nonneg (countGamma_pos hθ _).le (countGamma_pos hθ _).le)
        (fun j _ => countGamma_ratio_le_two hθ m j)
      _ = _ := by simp
  have hPref : 0 ≤ (countGamma θ 1/(2*Real.pi))^m := by
    apply pow_nonneg; exact div_nonneg (countGamma_pos hθ _).le (by positivity)
  unfold morrisCountConstant
  calc
    _ ≤ (countGamma θ 1/(2*Real.pi))^m * (2 : ℝ)^m := mul_le_mul_of_nonneg_left hProd hPref
    _ = (countGamma θ 1/Real.pi)^m := by rw [← mul_pow]; congr 1; field_simp

/-- A finite product of shifted quotients telescopes without ordering the two
block lengths. Only the finitely used denominator factors need be nonzero. -/
theorem prod_range_shift_div (f : ℕ → ℝ) (hf : ∀ j, f j ≠ 0) (m n : ℕ) :
    (∏ j ∈ Finset.range n, f j / f (m+j)) =
      (∏ j ∈ Finset.range m, f j) / (∏ j ∈ Finset.range m, f (n+j)) := by
  rw [Finset.prod_div_distrib]
  have h₁ := Finset.prod_range_add f n m
  have h₂ := Finset.prod_range_add f m n
  rw [Nat.add_comm m n] at h₂
  apply (div_eq_div_iff
    (Finset.prod_ne_zero_iff.mpr fun j _ => hf _) (Finset.prod_ne_zero_iff.mpr fun j _ => hf _)).mpr
  exact h₁.symm.trans h₂

/-- Morris's product at an integer multiple of the lattice spacing has a
fixed-length Gamma-product representation. -/
theorem morrisProduct_integer_lattice {θ : ℝ} (hθ : 0 ≤ θ) (m n : ℕ) :
    morrisProduct (2*θ) ((m : ℝ)*θ) n =
      (∏ j ∈ Finset.range m, countGamma θ j / countGamma θ (m+j)) *
        ∏ j ∈ Finset.range m, countGamma θ (n+m+j) / countGamma θ (n+j) := by
  let f (j : ℕ) := countGamma θ j / countGamma θ (m+j)
  have hf (j : ℕ) : f j ≠ 0 := div_ne_zero (countGamma_pos hθ _).ne' (countGamma_pos hθ _).ne'
  have hProd : morrisProduct (2*θ) ((m : ℝ)*θ) n =
      ∏ j ∈ Finset.range n, f j / f (m+j) := by
    unfold morrisProduct
    apply Finset.prod_congr rfl
    intro j _
    dsimp [f, countGamma]
    have hCast : ((m+(m+j) : ℕ) : ℝ) = 2*(m : ℝ)+(j : ℝ) := by push_cast; ring
    rw [hCast]
    have h₁ : (2:ℝ)*θ/2=θ := by ring
    rw [h₁]
    have hArg : 1+θ*((m+j : ℕ) : ℝ) = 1+(m : ℝ)*θ+θ*(j : ℝ) := by push_cast; ring
    have hArg₂ : 1+2*((m : ℝ)*θ)+θ*(j : ℝ) = 1+θ*(2*(m : ℝ)+(j : ℝ)) := by ring
    rw [hArg, hArg₂]
    field_simp
  rw [hProd, prod_range_shift_div f hf m n, div_eq_mul_inv, ← Finset.prod_inv_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  simp only [f, inv_div]
  congr 2
  omega

/-- The exact ratio of Dyson normalizers in the integer lattice notation. -/
theorem circularZ_integer_lattice_rank_ratio {θ : ℝ} (hθ : 0 < θ) {N m : ℕ} (hN : m ≤ N) :
    circularZ (2*θ) (N-m) / circularZ (2*θ) N =
      (countGamma θ 1/(2*Real.pi))^m * (countGamma θ (N-m)/countGamma θ N) := by
  rw [circularZ_eq_dysonCircularZ (N-m) (by positivity),
    circularZ_eq_dysonCircularZ N (by positivity)]
  unfold dysonCircularZ
  have hArgs (k : ℕ) : 1+(2*θ)*(k : ℝ)/2 = 1+θ*(k : ℝ) := by ring
  simp only [hArgs]
  have hOne : Real.Gamma (1+(2*θ)/2) = countGamma θ 1 := by congr 1; simp
  rw [hOne]
  change ((2*Real.pi)^(N-m)*countGamma θ (N-m)/(countGamma θ 1)^(N-m)) /
    ((2*Real.pi)^N*countGamma θ N/(countGamma θ 1)^N) = _
  rw [show (2*Real.pi)^N = (2*Real.pi)^(N-m)*(2*Real.pi)^m by rw [← pow_add, Nat.sub_add_cancel hN],
    show (countGamma θ 1)^N = (countGamma θ 1)^(N-m)*(countGamma θ 1)^m by rw [← pow_add, Nat.sub_add_cancel hN],
    div_pow]
  field_simp [(countGamma_pos hθ.le 1).ne', (countGamma_pos hθ.le N).ne']

/-- The exact finite coefficient after cancellation of the leading tail ratio. -/
theorem circularCountCoefficient_eq_morrisCountTail {θ : ℝ} (hθ : 0 < θ)
    {m N : ℕ} (hm : 0 < m) (hN : m ≤ N) :
    (circularZ (2*θ) (N-m) / circularZ (2*θ) N) *
      onePointMoment (2*θ) ((m : ℝ)*θ) (N-m) =
        morrisCountConstant θ m * morrisCountTail θ m N := by
  have hMorris := circularMorrisIntegral_of_killipNenciu_mixedTransform
    (killipNenciuFiniteEvaluations_of_monic killipNenciuMonicFiniteEvaluations) verblunskyMixedTransform
  rw [circularZ_integer_lattice_rank_ratio hθ hN,
    hMorris (2*θ) ((m : ℝ)*θ) (by positivity) (by positivity) (N-m),
    morrisProduct_integer_lattice hθ.le]
  rw [show N-m+m=N by omega]
  have hSplit := Finset.prod_Ico_consecutive
    (fun j => countGamma θ (N+j)/countGamma θ (N-m+j))
    (show (0 : ℕ) ≤ 1 by omega) (show 1 ≤ m by omega)
  have hP : (∏ j ∈ Finset.range m, countGamma θ (N+j)/countGamma θ (N-m+j)) =
      (countGamma θ N/countGamma θ (N-m)) * morrisCountTail θ m N := by
    simpa [morrisCountTail, Nat.Ico_zero_eq_range] using hSplit.symm
  rw [hP]
  unfold morrisCountConstant
  field_simp [(countGamma_pos hθ.le N).ne', (countGamma_pos hθ.le (N-m)).ne']

/-- Each fixed tail Gamma ratio has its elementary power asymptotic. -/
theorem tendsto_countGamma_tail_ratio {θ : ℝ} (hθ : 0 < θ) (m j : ℕ) :
    Tendsto (fun N : ℕ =>
      (countGamma θ (N+j) / countGamma θ (N-m+j)) /
        (N : ℝ)^(θ*(m : ℝ))) atTop (𝓝 (θ^(θ*(m : ℝ)))) := by
  have hBase : Tendsto (fun N : ℕ => θ*(N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hθ
  have h := (tendsto_gamma_ratio_real (1+θ*(j : ℝ)) (1+θ*((j : ℝ)-(m : ℝ)))).comp hBase
  rw [show (1+θ*(j : ℝ))-(1+θ*((j : ℝ)-(m : ℝ))) = θ*(m : ℝ) by ring] at h
  have hScaled := h.const_mul (θ^(θ*(m : ℝ)))
  rw [mul_one] at hScaled
  refine hScaled.congr' ?_
  filter_upwards [eventually_ge_atTop m] with N hN
  dsimp [countGamma]
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hN]
  have hArg₁ : 1+θ*((N : ℝ)+(j : ℝ)) = θ*(N : ℝ)+(1+θ*(j : ℝ)) := by ring
  have hArg₂ : 1+θ*((N : ℝ)-(m : ℝ)+(j : ℝ)) = θ*(N : ℝ)+(1+θ*((j : ℝ)-(m : ℝ))) := by ring
  rw [hArg₁, hArg₂, Real.mul_rpow hθ.le (Nat.cast_nonneg _)]
  have hPow : θ^(θ*(m : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hθ _).ne'
  field_simp [hPow]

/-- The fixed-order Morris tail asymptotic with its explicit theta power. -/
theorem tendsto_morrisCountTail {θ : ℝ} (hθ : 0 < θ) (m : ℕ) :
    Tendsto (fun N : ℕ => morrisCountTail θ m N /
      (N : ℝ)^(θ*(m : ℝ)*((m-1 : ℕ) : ℝ))) atTop
        (𝓝 (θ^(θ*(m : ℝ)*((m-1 : ℕ) : ℝ)))) := by
  have h := tendsto_finsetProd (Finset.Ico 1 m) fun j _ => tendsto_countGamma_tail_ratio hθ m j
  simp only [Finset.prod_const, Nat.card_Ico] at h
  have hPower (x : ℝ) (hx : 0 ≤ x) : (x^(θ*(m : ℝ)))^(m-1) =
      x^(θ*(m : ℝ)*((m-1 : ℕ) : ℝ)) := by
    rw [Real.rpow_mul hx (θ*(m : ℝ)) ((m-1 : ℕ) : ℝ), Real.rpow_natCast]
  rw [hPower θ hθ.le] at h
  refine h.congr' (Eventually.of_forall fun N => ?_)
  rw [Finset.prod_div_distrib]
  simp only [Finset.prod_const, Nat.card_Ico]
  rw [hPower (N : ℝ) (Nat.cast_nonneg _)]
  rfl

/-- The finite coefficient asymptotic obtained directly from the exact Morris
product. The limiting constant remains an elementary finite Gamma product. -/
theorem tendsto_circularCountCoefficient {θ : ℝ} (hθ : 0 < θ) {m : ℕ} (hm : 0 < m) :
    Tendsto (fun N : ℕ =>
      ((circularZ (2*θ) (N-m)/circularZ (2*θ) N) *
        onePointMoment (2*θ) ((m : ℝ)*θ) (N-m)) /
          (N : ℝ)^(θ*(m : ℝ)*((m : ℝ)-1))) atTop
      (𝓝 (morrisCountConstant θ m * θ^(θ*(m : ℝ)*((m : ℝ)-1)))) := by
  have h := (tendsto_morrisCountTail hθ m).const_mul (morrisCountConstant θ m)
  have hm1 : ((m-1 : ℕ) : ℝ) = (m : ℝ)-1 := by rw [Nat.cast_sub hm, Nat.cast_one]
  rw [hm1] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop m] with N hN
  rw [circularCountCoefficient_eq_morrisCountTail hθ hm hN]
  ring

/-- The existing corrected correlation constant has an elementary finite
Gamma-product evaluation; equality follows from the two checked limits. -/
theorem correlationConstantDysonProposal_eq_morrisCountConstant {θ : ℝ}
    (hθ : 0 < θ) {m : ℕ} (hm : 0 < m) :
    correlationConstantDysonProposal (2*θ) m =
      morrisCountConstant θ m * θ^(θ*(m : ℝ)*((m : ℝ)-1)) := by
  have hOld := tendsto_correlationPrefactor_of_onePoint (show 0 < 2*θ by positivity) m
    (prove_lemma2_6 (2*θ) ((m : ℝ)*(2*θ)/2) (by positivity) (by positivity))
  have hNew := (tendsto_correlationCombinatorialFactor m).mul
    (tendsto_circularCountCoefficient hθ hm)
  rw [one_mul] at hNew
  have hNew' : Tendsto (fun N : ℕ =>
      (correlationCombinatorialFactor N m * (circularZ (2*θ) (N-m)/circularZ (2*θ) N) *
        onePointMoment (2*θ) ((m : ℝ)*(2*θ)/2) (N-m)) /
        (N : ℝ)^((2*θ)*(m : ℝ)/2*((m : ℝ)-1)+(m : ℝ))) atTop
      (𝓝 (morrisCountConstant θ m * θ^(θ*(m : ℝ)*((m : ℝ)-1)))) := by
    refine hNew.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    rw [div_mul_div_comm, ← Real.rpow_add (Nat.cast_pos.mpr hN)]
    have hExp : (m : ℝ)+θ*(m : ℝ)*((m : ℝ)-1) =
        (2*θ)*(m : ℝ)/2*((m : ℝ)-1)+(m : ℝ) := by ring
    have hParam : (m : ℝ)*(2*θ)/2 = (m : ℝ)*θ := by ring
    rw [hExp, hParam]
    ring
  exact tendsto_nhds_unique hOld hNew'

/-- The normalized existing correlation coefficient grows at most exponentially
in the factorial order. The bound is stronger than the requested exp(2m) estimate. -/
theorem correlationConstantDysonProposal_normalized_le {θ : ℝ} (hθ : 0 < θ)
    {m : ℕ} (hm : 0 < m) :
    correlationConstantDysonProposal (2*θ) m / θ^(θ*(m : ℝ)*((m : ℝ)-1)) ≤
      (countGamma θ 1/Real.pi)^m := by
  rw [correlationConstantDysonProposal_eq_morrisCountConstant hθ hm,
    mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hθ _).ne']
  exact morrisCountConstant_le hθ.le m

/-- The exact finite identity in the paper's beta parameter. -/
theorem circularCountCoefficient_eq_morrisCountTail_beta {β : ℝ} (hβ : 0 < β)
    {m N : ℕ} (hm : 0 < m) (hN : m ≤ N) :
    (circularZ β (N-m)/circularZ β N) * onePointMoment β ((m : ℝ)*β/2) (N-m) =
      morrisCountConstant (β/2) m * morrisCountTail (β/2) m N := by
  simpa only [show 2*(β/2)=β by ring, mul_div_assoc] using
    circularCountCoefficient_eq_morrisCountTail (show 0 < β/2 by positivity) hm hN

/-- The elementary coefficient limit in the paper's beta parameter. -/
theorem tendsto_circularCountCoefficient_beta {β : ℝ} (hβ : 0 < β)
    {m : ℕ} (hm : 0 < m) :
    Tendsto (fun N : ℕ =>
      ((circularZ β (N-m)/circularZ β N) * onePointMoment β ((m : ℝ)*β/2) (N-m)) /
        (N : ℝ)^(β/2*(m : ℝ)*((m : ℝ)-1))) atTop
      (𝓝 (morrisCountConstant (β/2) m * (β/2)^(β/2*(m : ℝ)*((m : ℝ)-1)))) := by
  simpa only [show 2*(β/2)=β by ring, mul_div_assoc] using
    tendsto_circularCountCoefficient (show 0 < β/2 by positivity) hm

/-- The requested exp(2) ratio bound follows from the stronger uniform bound two. -/
theorem gamma_ratio_le_exp_two {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.Gamma a / Real.Gamma b ≤ Real.exp 2 := by
  have hExp := Real.add_one_le_exp (2 : ℝ)
  exact (gamma_ratio_le_two ha hab).trans (by linarith)

@[simp] theorem correlationConstantDysonProposal_zero (β : ℝ) :
    correlationConstantDysonProposal β 0 = 1 := by
  unfold correlationConstantDysonProposal correlationConstant
  norm_num only [Nat.cast_zero, zero_mul, mul_zero, pow_zero, Real.rpow_zero, one_mul, one_div]
  have h₁ : 1+β*(-(1/2 : ℝ)) = 1-β/2 := by ring
  have h₂ : 1+β/2*(-(1 : ℝ)) = 1-β/2 := by ring
  rw [h₁, h₂]
  ring_nf
  simp

                                                                                    
theorem correlationConstantDysonProposal_beta_normalized_le {β : ℝ} (hβ : 0 < β) (m : ℕ) :
    correlationConstantDysonProposal β m / (β/2)^(β*(m.choose 2 : ℝ)) ≤
      (Real.Gamma (1+β/2)/Real.pi)^m := by
  by_cases hm : 0 < m
  · have h := correlationConstantDysonProposal_normalized_le (show 0 < β/2 by positivity) hm
    have hExp : β/2*(m : ℝ)*((m : ℝ)-1) = β*(m.choose 2 : ℝ) := by
      rw [Nat.cast_choose_two]
      ring
    simpa only [show 2*(β/2)=β by ring, hExp, countGamma, Nat.cast_one, mul_one] using h
  · have hm0 : m=0 := Nat.eq_zero_of_not_pos hm
    subst m
    simp

/-- A convenient multiplicative version of the uniform coefficient estimate. -/
theorem correlationConstantDysonProposal_beta_le {β : ℝ} (hβ : 0 < β) (m : ℕ) :
    correlationConstantDysonProposal β m ≤
      (Real.Gamma (1+β/2)/Real.pi)^m * (β/2)^(β*(m.choose 2 : ℝ)) := by
  exact (div_le_iff₀ (Real.rpow_pos_of_pos (show 0 < β/2 by positivity) _)).mp
    (correlationConstantDysonProposal_beta_normalized_le hβ m)

end SineBetaTailTriviality

end
