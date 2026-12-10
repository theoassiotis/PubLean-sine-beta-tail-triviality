module

public import SineBetaMom.FiniteCorrelationBound
public import SineBetaMom.SpatialLimit
import SineBetaMom.ZetaPositivity
import SineBetaMom.ChordGeometry
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Topology ENNReal

namespace SineBetaMom

/-- The expectation factor in Proposition 2.14 before the limit. It is
the periodic factor evaluated at differences of the rescaled marks. -/
noncomputable def finiteCorrelationJacobiFactor {m : ℕ} (hm : 0 < m)
    (β : ℝ) (N : ℕ) (x : Angles m) : ℝ :=
  ∫ θ, (∏ i ∈ Finset.univ.erase (anchor hm),
    ‖q θ (unitPoint ((x i - x (anchor hm)) / (N : ℝ)))‖ ^ β)
    ∂jacobiLaw β ((m : ℝ) * β / 2) (N - m)

/-- The normalized product in Proposition 2.14 converges once its Jacobi
expectation factor converges. This formulation includes coincident marks. -/
theorem tendsto_correlationVandermonde_of_factor {m : ℕ} (hm : 0 < m)
    {β : ℝ} (hβ : 0 < β) {P : PhaseModel} {ζ : P.Sample → ℂ → ℂ} (x : Angles m)
    (hFactor : Tendsto (fun N : ℕ => finiteCorrelationJacobiFactor hm β N x)
      atTop (𝓝 (correlationFactor hm P ζ β x))) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ (β * (m.choose 2 : ℝ)) *
      (finiteCorrelationJacobiFactor hm β N x * circularWeight β (fun i => x i / (N : ℝ))))
      atTop (𝓝 (correlationFactor hm P ζ β x * pairProduct (fun i j => |x i - x j| ^ β))) := by
  have h := hFactor.mul (tendsto_pairProduct_scaledChord β hβ.le x)
  apply h.congr
  intro N
  rw [← circularWeight_rescale β x]
  ac_rfl

private theorem eventually_in_correlationChart {m : ℕ} (x : Angles m) :
    ∀ᶠ N : ℕ in atTop, x ∈ Set.pi Set.univ (fun _ : Fin m => spatialInterval N) := by
  have h : Tendsto (fun N : ℕ => Real.pi * (N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop Real.pi_pos
  filter_upwards [eventually_all.mpr fun i => h.eventually_gt_atTop (|x i|)] with N hx
  refine mem_univ_pi.mpr fun i => ⟨?_, (le_abs_self _).trans_lt (hx i)⟩
  rw [neg_mul]
  exact (neg_le_neg (hx i).le).trans (neg_abs_le _)

/-- Combining Proposition 2.5, the corrected Lemma 2.13, and Proposition 2.14's
expectation limit gives pointwise convergence of the chart densities. -/
theorem tendsto_finiteScaledCorrelation_of_factor {m : ℕ} (hm : 0 < m)
    {β : ℝ} (hβ : 0 < β) {P : PhaseModel} {ζ : P.Sample → ℂ → ℂ} (x : Angles m)
    (hOnePoint : lemma2_6)
    (hFactor : Tendsto (fun N : ℕ => finiteCorrelationJacobiFactor hm β N x)
      atTop (𝓝 (correlationFactor hm P ζ β x))) :
    Tendsto (fun N : ℕ => finiteScaledCorrelation β N m x) atTop
      (𝓝 (correlationFormula hm P ζ β (correlationConstantDysonProposal β m) x)) := by
  let e := β * (m.choose 2 : ℝ)
  let p (N : ℕ) := correlationCombinatorialFactor N m *
    (circularZ β (N - m) / circularZ β N) * onePointMoment β ((m : ℝ) * β / 2) (N - m)
  have he : e = β * (m : ℝ) / 2 * ((m : ℝ) - 1) := by
    dsimp [e]
    rw [Nat.cast_choose_two]
    ring
  have hPref : Tendsto (fun N : ℕ => p N / (N : ℝ) ^ (e + (m : ℝ))) atTop
      (𝓝 (correlationConstantDysonProposal β m)) := by
    rw [he]
    exact tendsto_correlationPrefactor_of_onePoint hβ m
      (hOnePoint β ((m : ℝ) * β / 2) hβ (by positivity))
  have h := hPref.mul (tendsto_correlationVandermonde_of_factor hm hβ x hFactor)
  have hLimit :
      correlationConstantDysonProposal β m *
          (correlationFactor hm P ζ β x * pairProduct (fun i j => |x i - x j| ^ β)) =
        correlationFormula hm P ζ β (correlationConstantDysonProposal β m) x := by
    unfold correlationFormula
    ac_rfl
  rw [hLimit] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop m, eventually_in_correlationChart x] with N hN hx
  unfold finiteScaledCorrelation
  rw [indicator_of_mem hx, prove_proposition2_5 β N m hm hβ hN]
  simp_rw [← sub_div]
  have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr (hm.trans hN)
  change (p N / (N : ℝ) ^ (e + (m : ℝ))) * ((N : ℝ) ^ e *
      (finiteCorrelationJacobiFactor hm β N x * circularWeight β (fun i => x i / (N : ℝ)))) =
    (N : ℝ) ^ (-(m : ℝ)) *
      (correlationCombinatorialFactor N m * (circularZ β (N - m) / circularZ β N) *
        circularWeight β (fun i => x i / (N : ℝ)) * onePointMoment β ((m : ℝ) * β / 2) (N - m) *
        finiteCorrelationJacobiFactor hm β N x)
  rw [Real.rpow_add hN', Real.rpow_neg hN'.le]
  have hPow : (N : ℝ) ^ e ≠ 0 := (Real.rpow_pos_of_pos hN' _).ne'
  have hPow' : (N : ℝ) ^ (m : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hN' _).ne'
  dsimp [p]
  field_simp [hPow, hPow']

private theorem prod_erase_zero_eq_succ {m : ℕ} {M : Type*} [CommMonoid M]
    (f : Fin (m + 1) → M) :
    (∏ i ∈ Finset.univ.erase (0 : Fin (m + 1)), f i) = ∏ i : Fin m, f i.succ := by
  classical
  let g (i : Fin (m + 1)) := if i = 0 then 1 else f i
  have h₁ : (∏ i ∈ Finset.univ.erase (0 : Fin (m + 1)), f i) = ∏ i, g i := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (0 : Fin (m + 1)))]
    simp only [g, ite_true, mul_one]
    exact Finset.prod_congr rfl (fun i hi => by rw [ite_eq_right (Finset.ne_of_mem_erase hi)])
  rw [h₁, Fin.prod_univ_succ]
  simp [g]

private def correlationTailArgs {m : ℕ} (x : Angles (m + 1)) : Angles m :=
  fun j => x j.succ - x 0

private theorem continuous_correlationTailArgs {m : ℕ} :
    Continuous (correlationTailArgs : Angles (m + 1) → Angles m) :=
  continuous_pi fun j => (continuous_apply j.succ).sub (continuous_apply 0)

private theorem correlationWeight_eq_tail {m : ℕ} (hm : 0 < m + 1)
    {β : ℝ} {P : PhaseModel} {ζ : P.Sample → ℂ → ℂ} (x : Angles (m + 1)) (ω : P.Sample) :
    correlationWeight hm P ζ β x ω =
      ∏ i : Fin m, ‖ζ ω (correlationTailArgs x i : ℂ)‖ ^ β := by
  unfold correlationWeight anchor
  exact prod_erase_zero_eq_succ _

private noncomputable def shiftedCorrelationArgs {m : ℕ} (x : Angles (m + 1)) (n : ℕ) : Angles m :=
  fun i => ((n : ℝ) / (n + (m + 1) : ℕ)) * correlationTailArgs x i

private theorem tendsto_shiftedCorrelationArgs {m : ℕ} (x : Angles (m + 1)) :
    Tendsto (shiftedCorrelationArgs x) atTop (𝓝 (correlationTailArgs x)) := by
  have h : Tendsto (fun n : ℕ => ((n : ℝ) / (n + (m + 1) : ℕ))) atTop (𝓝 1) := by
    simpa only [Nat.cast_add] using tendsto_natCast_div_add_atTop ((m + 1 : ℕ) : ℝ)
  exact tendsto_pi_nhds.mpr (fun i => by
    simpa only [one_mul, shiftedCorrelationArgs] using h.mul_const (correlationTailArgs x i))

private theorem finiteCorrelationJacobiFactor_eq_shifted {m n : ℕ} (hm : 0 < m + 1) (hn : 0 < n)
    (β : ℝ) (x : Angles (m + 1)) :
    finiteCorrelationJacobiFactor hm β (n + (m + 1)) x =
      ∫ θ, (∏ i : Fin m, ‖scaledQ θ (shiftedCorrelationArgs x n i : ℂ)‖ ^ β)
        ∂jacobiLaw β ((↑(m + 1) : ℝ) * β / 2) n := by
  unfold finiteCorrelationJacobiFactor anchor
  rw [show n + (m + 1) - (m + 1) = n by omega]
  apply integral_congr_ae
  filter_upwards with θ
  rw [show (⟨0, hm⟩ : Fin (m + 1)) = 0 by rfl, prod_erase_zero_eq_succ]
  apply Finset.prod_congr rfl
  intro i _
  have hArg : shiftedCorrelationArgs x n i / (n : ℝ) =
      (x i.succ - x 0) / ((n + (m + 1) : ℕ) : ℝ) := by
    dsimp [shiftedCorrelationArgs, correlationTailArgs]
    have hN : ((n + (m + 1) : ℕ) : ℝ) ≠ 0 := by positivity
    have hn' : (n : ℝ) ≠ 0 := by positivity
    field_simp
  unfold scaledQ unitPoint
  rw [mul_div_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_div, hArg]

private noncomputable def zetaNormProduct {m : ℕ} {P : PhaseModel}
    (ζ : P.Sample → ℂ → ℂ) (y : Angles m) (ω : P.Sample) : ℝ :=
  ∏ i, ‖ζ ω (y i : ℂ)‖

private theorem measurable_zetaNormProduct {m : ℕ} {P : PhaseModel}
    {ζ : P.Sample → ℂ → ℂ} (hzeta : IsZeta P ζ) (y : Angles m) :
    Measurable (zetaNormProduct ζ y) :=
  Finset.measurable_prod _ fun i _ => (hzeta.1.comp
    (measurable_id.prodMk (measurable_const (a := (y i : ℂ))))).norm

private theorem zetaNormProduct_nonneg {m : ℕ} {P : PhaseModel}
    (ζ : P.Sample → ℂ → ℂ) (y : Angles m) (ω : P.Sample) : 0 ≤ zetaNormProduct ζ y ω :=
  Finset.prod_nonneg fun _ _ => norm_nonneg _

private theorem zetaNormProduct_rpow {m : ℕ} {P : PhaseModel}
    (ζ : P.Sample → ℂ → ℂ) (y : Angles m) (ω : P.Sample) (q : ℝ) :
    (∏ i, ‖ζ ω (y i : ℂ)‖ ^ q) = zetaNormProduct ζ y ω ^ q :=
  Real.finsetProd_rpow _ _ (fun _ _ => norm_nonneg _) _

private theorem continuous_integral_zetaNormProduct_rpow {m : ℕ} {P : PhaseModel}
    [IsProbabilityMeasure P.law] {ζ : P.Sample → ℂ → ℂ} (hzeta : IsZeta P ζ)
    {p q D : ℝ} (hp : 0 ≤ p) (hpq : p < q)
    (hHigher : ∀ y : Angles m, Integrable (fun ω => zetaNormProduct ζ y ω ^ q) P.law ∧
      (∫ ω, zetaNormProduct ζ y ω ^ q ∂P.law) ≤ D) :
    Continuous (fun y : Angles m => ∫ ω, zetaNormProduct ζ y ω ^ p ∂P.law) := by
  apply continuous_iff_seqContinuous.mpr
  intro u y hu
  have hAE : ∀ᵐ ω ∂P.law,
      Tendsto (fun N : ℕ => zetaNormProduct ζ (u N) ω) atTop (𝓝 (zetaNormProduct ζ y ω)) := by
    filter_upwards [hzeta.2] with ω hω
    refine tendsto_finsetProd Finset.univ (fun i _ => ?_)
    have hEval := ((continuous_apply i).tendsto y).comp hu
    have hCast := (Complex.continuous_ofReal.tendsto (y i)).comp hEval
    exact ((hω.2.1.continuous.tendsto (y i : ℂ)).comp hCast).norm
  have hInMeasure := tendstoInMeasure_of_tendsto_ae
    (fun N => (measurable_zetaNormProduct hzeta (u N)).aestronglyMeasurable (μ := P.law)) hAE
  have hm (N : ℕ) := (measurable_zetaNormProduct hzeta (u N)).aemeasurable (μ := P.law)
  have hmY := (measurable_zetaNormProduct hzeta y).aemeasurable (μ := P.law)
  have hDist := hInMeasure.tendstoInDistribution hm
  have hLaw := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hm hmY).mp hDist
  exact tendsto_integral_rpow_of_bounded_higherMoment hm hmY
    (fun N => zetaNormProduct_nonneg ζ (u N)) (zetaNormProduct_nonneg ζ y)
    hLaw hp hpq (Eventually.of_forall fun N => (hHigher (u N)).1) (hHigher y).1
    (Eventually.of_forall fun N => (hHigher (u N)).2) (hHigher y).2

private theorem exists_correlationHigherPower {β : ℝ} (hβ : 0 < β) (m : ℕ) :
    ∃ q : ℝ, β < q ∧ (m : ℝ) * (q / 2) < (↑(m + 1) : ℝ) * β / 2 := by
  let a := (m : ℝ) + 1
  have ha : 0 < a := by dsimp [a]; positivity
  let q := β + β / a
  have hq : β < q := lt_add_of_pos_right _ (div_pos hβ ha)
  refine ⟨q, hq, ?_⟩
  have h : (m : ℝ) * (β / a) < β := by
    calc
      _ < a * (β / a) :=
        mul_lt_mul_of_pos_right (by dsimp [a]; linarith) (div_pos hβ ha)
      _ = _ := by field_simp [ha.ne']
  dsimp [q]
  push_cast
  nlinarith

private theorem correlationFactor_regular_of_higherMoment {m : ℕ} (hm : 0 < m + 1)
    {β : ℝ} (hβ : 0 ≤ β) {P : PhaseModel} [IsProbabilityMeasure P.law]
    {ζ : P.Sample → ℂ → ℂ} (hzeta : IsZeta P ζ) {q D : ℝ} (hq : β < q)
    (hHigher : ∀ y : Angles m, Integrable (fun ω => zetaNormProduct ζ y ω ^ q) P.law ∧
      (∫ ω, zetaNormProduct ζ y ω ^ q ∂P.law) ≤ D) :
    (∀ x, Integrable (correlationWeight hm P ζ β x) P.law) ∧
      Continuous (correlationFactor hm P ζ β) := by
  have hEq (x : Angles (m + 1)) :
      correlationWeight hm P ζ β x = fun ω => zetaNormProduct ζ (correlationTailArgs x) ω ^ β :=
    funext (fun ω => (correlationWeight_eq_tail hm x ω).trans
      (zetaNormProduct_rpow ζ (correlationTailArgs x) ω β))
  constructor
  · intro x
    rw [hEq]
    exact integrable_rpow_of_higherMoment (measurable_zetaNormProduct hzeta _).aemeasurable
      (zetaNormProduct_nonneg ζ _) hβ hq.le (hHigher _).1
  · have hFactor : correlationFactor hm P ζ β =
        (fun y : Angles m => ∫ ω, zetaNormProduct ζ y ω ^ β ∂P.law) ∘ correlationTailArgs := by
      funext x
      unfold correlationFactor
      rw [hEq]
      rfl
    rw [hFactor]
    exact (continuous_integral_zetaNormProduct_rpow hzeta hβ hq hHigher).comp
      continuous_correlationTailArgs

private theorem zetaNormProduct_higherMoment_of_zetaJointMoment_bound {m : ℕ} {P : PhaseModel}
    {ζ : P.Sample → ℂ → ℂ} (hzeta : IsZeta P ζ) {q D : ℝ} (hD : 0 ≤ D)
    (hBound : ∀ y : Angles m, zetaJointMoment P ζ (q / 2) y ≤ ENNReal.ofReal D)
    (y : Angles m) :
    Integrable (fun ω => zetaNormProduct ζ y ω ^ q) P.law ∧
      (∫ ω, zetaNormProduct ζ y ω ^ q ∂P.law) ≤ D := by
  have hL := hBound y
  unfold zetaJointMoment at hL
  simp_rw [show 2 * (q / 2) = q by ring, zetaNormProduct_rpow] at hL
  have hMeas := (measurable_zetaNormProduct hzeta y).pow_const q
  have hPos (ω : P.Sample) : 0 ≤ zetaNormProduct ζ y ω ^ q :=
    Real.rpow_nonneg (zetaNormProduct_nonneg ζ y ω) _
  have hInt := (lintegral_ofReal_ne_top_iff_integrable hMeas.aestronglyMeasurable
    (Eventually.of_forall hPos)).mp ((hL.trans_lt ENNReal.ofReal_lt_top).ne)
  refine ⟨hInt, (ENNReal.ofReal_le_ofReal_iff hD).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall hPos)]
  exact hL

/-- The expectation convergence in Proposition 2.14. The degree is shifted
by the number of marked points, so the coupling sees a moving argument. -/
theorem tendsto_finiteCorrelationJacobiFactor_of_coupling {m : ℕ} (hm : 0 < m)
    {β : ℝ} (hβ : 0 < β) {P : PhaseModel} {ζ : P.Sample → ℂ → ℂ}
    (C : JacobiZetaCoupling β ((m : ℝ) * β / 2) P ζ)
    (hsharp : theorem2_11) (hP : IsPhaseModel P β ((m : ℝ) * β / 2))
    (hzeta : IsZeta P ζ) (x : Angles m) :
    Tendsto (fun N : ℕ => finiteCorrelationJacobiFactor hm β N x)
      atTop (𝓝 (correlationFactor hm P ζ β x)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hcap : (m : ℝ) * (β / 2) < (↑(m + 1) : ℝ) * β / 2 := by
    push_cast
    nlinarith
  have hMove := tendsto_pi_nhds.mp (tendsto_shiftedCorrelationArgs x)
  have h := (tendsto_jointMoment_integral_of_coupling C hsharp hβ (half_pos hβ) hcap hP hzeta
    hMove).2.2
  simp_rw [show 2 * (β / 2) = β by ring] at h
  have hEq : correlationFactor hm P ζ β x =
      ∫ ω, (∏ i : Fin m, ‖ζ ω (correlationTailArgs x i : ℂ)‖ ^ β) ∂P.law := by
    unfold correlationFactor
    simp_rw [correlationWeight_eq_tail]
  rw [← hEq] at h
  apply (tendsto_add_atTop_iff_nat (m + 1)).mp
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact (finiteCorrelationJacobiFactor_eq_shifted hm hn β x).symm

/-- Proposition 2.14 in normalized product form, valid at every tuple. -/
theorem proposition2_14_of_coupling {m : ℕ} (hm : 0 < m) {β : ℝ} (hβ : 0 < β)
    {P : PhaseModel} {ζ : P.Sample → ℂ → ℂ}
    (C : JacobiZetaCoupling β ((m : ℝ) * β / 2) P ζ)
    (hsharp : theorem2_11) (hP : IsPhaseModel P β ((m : ℝ) * β / 2))
    (hzeta : IsZeta P ζ) (x : Angles m) :
    Tendsto (fun N : ℕ => (N : ℝ) ^ (β * (m.choose 2 : ℝ)) *
      (finiteCorrelationJacobiFactor hm β N x * circularWeight β (fun i => x i / (N : ℝ))))
      atTop (𝓝 (correlationFactor hm P ζ β x * pairProduct (fun i j => |x i - x j| ^ β))) :=
  tendsto_correlationVandermonde_of_factor hm hβ x
    (tendsto_finiteCorrelationJacobiFactor_of_coupling hm hβ C hsharp hP hzeta x)

                                                                        
                                         
theorem tendsto_finiteScaledCorrelation_of_coupling {m : ℕ} (hm : 0 < m)
    {β : ℝ} (hβ : 0 < β) {P : PhaseModel} {ζ : P.Sample → ℂ → ℂ}
    (C : JacobiZetaCoupling β ((m : ℝ) * β / 2) P ζ)
    (hsharp : theorem2_11) (hOnePoint : lemma2_6)
    (hP : IsPhaseModel P β ((m : ℝ) * β / 2)) (hzeta : IsZeta P ζ) (x : Angles m) :
    Tendsto (fun N : ℕ => finiteScaledCorrelation β N m x) atTop
      (𝓝 (correlationFormula hm P ζ β (correlationConstantDysonProposal β m) x)) :=
  tendsto_finiteScaledCorrelation_of_factor hm hβ x hOnePoint
    (tendsto_finiteCorrelationJacobiFactor_of_coupling hm hβ C hsharp hP hzeta x)

/-- The higher-power bound also yields integrability and continuity of the
expectation factor in Theorem 1.8. The phase model gives strict positivity. -/
theorem correlationFactor_regular_of_coupling {m : ℕ} (hm : 0 < m)
    {β : ℝ} (hβ : 0 < β) {P : PhaseModel} {ζ : P.Sample → ℂ → ℂ}
    (C : JacobiZetaCoupling β ((m : ℝ) * β / 2) P ζ)
    (hsharp : theorem2_11) (hP : IsPhaseModel P β ((m : ℝ) * β / 2)) (hzeta : IsZeta P ζ) :
    (∀ x, Integrable (correlationWeight hm P ζ β x) P.law) ∧
      Continuous (correlationFactor hm P ζ β) ∧ ∀ x, 0 < correlationFactor hm P ζ β x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have := hP.1
  let δ := (↑(m + 1) : ℝ) * β / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨q, hq, hcap⟩ := exists_correlationHigherPower hβ m
  have hq₀ : 0 < q := hβ.trans hq
  have hsum : (∑ _ : Fin m, q) ≤ 2 * δ := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change (m : ℝ) * (q / 2) < δ at hcap
    linarith
  obtain ⟨D, hD, hfinite⟩ := hsharp β δ hβ hδ m (fun _ => q) (fun _ => hq₀.le) hsum
  have hPoint := pointwiseZetaJointMomentLimit_of_coupling C hsharp hβ (half_pos hq₀) hcap hP hzeta
  have hBound (y : Angles m) : zetaJointMoment P ζ (q / 2) y ≤ ENNReal.ofReal D := by
    have hlim := hPoint y
    change Tendsto (fun N : ℕ => multipointMoment β δ N (fun _ => 2 * (q / 2)) y)
      atTop (𝓝 (zetaJointMoment P ζ (q / 2) y)) at hlim
    simp only [show 2 * (q / 2) = q by ring] at hlim
    apply le_of_tendsto hlim
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    exact (hfinite N hN y).trans (ENNReal.ofReal_le_ofReal
      (mul_le_of_le_one_right hD.le (multipointBound_le_one (scaledChord_nonneg N) β δ _ _)))
  obtain ⟨hInt, hCont⟩ := correlationFactor_regular_of_higherMoment hm hβ.le hzeta hq
    (zetaNormProduct_higherMoment_of_zetaJointMoment_bound hzeta hD.le hBound)
  exact ⟨hInt, hCont, fun x => correlationFactor_pos_of_integrable hP hzeta hm x (hInt x)⟩

/-- The limiting formula inherits the bound on the entire finite-density chart. -/
theorem correlationFormula_bounded_of_coupling {m : ℕ} (hm : 0 < m)
    {β : ℝ} (hβ : 0 < β) {P : PhaseModel} {ζ : P.Sample → ℂ → ℂ}
    (C : JacobiZetaCoupling β ((m : ℝ) * β / 2) P ζ)
    (hsharp : theorem2_11) (hOnePoint : lemma2_6)
    (hP : IsPhaseModel P β ((m : ℝ) * β / 2)) (hzeta : IsZeta P ζ) :
    ∃ D : ℝ, 0 < D ∧ ∀ x, correlationFormula hm P ζ β (correlationConstantDysonProposal β m) x ≤ D := by
  obtain ⟨D, hD, hbound⟩ := finiteScaledCorrelationUniform_of_lemma2_6_theorem2_11
    hOnePoint hsharp β m hβ hm
  refine ⟨D, hD, fun x => ?_⟩
  exact le_of_tendsto (tendsto_finiteScaledCorrelation_of_coupling hm hβ C hsharp hOnePoint hP hzeta x)
    ((eventually_gt_atTop m).mono fun N hN => hbound N hN x)

end SineBetaMom

end
