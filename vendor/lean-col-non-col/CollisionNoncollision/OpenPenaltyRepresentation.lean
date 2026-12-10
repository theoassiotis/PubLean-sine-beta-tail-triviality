module

public import CollisionNoncollision.OpenSurvivalResponse
public import CollisionNoncollision.OpenPenaltyConvergence

/-! Identification of finite occupation penalties with the actual form resolvent. -/
@[expose] public section
namespace CollisionNoncollision
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace
noncomputable section

                                                                                      
theorem ae_openPenalty_eq_one_sub_openSurvivalResponse {μ : Law} (hcl : Closable μ)
    (X : ProperlyAssociatedDiffusion μ) {O : Set Configuration} (hO : MeasurableSet O)
    {n : ℝ} (hn : 0 < n) :
    (openPenalty μ hO hn : Configuration → ℝ) =ᵐ[(μ : Measure Configuration)]
      (fun θ => 1 - openSurvivalResponse X O n θ) := by
  let W := openSurvivalResponse X O n
  have hWm : Measurable W := measurable_openSurvivalResponse X hO n
  have hW01 (θ : Configuration) : W θ ∈ Icc (0 : ℝ) 1 :=
    openSurvivalResponse_mem_Icc X hO hn.le θ
  have hWLp : MemLp W 2 (μ : Measure Configuration) :=
    MemLp.of_bound hWm.aestronglyMeasurable 1 (Eventually.of_forall fun θ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hW01 θ).1]
      exact (hW01 θ).2)
  let w := hWLp.toLp W
  let g := Oᶜ.indicator W
  have hgm : Measurable g := hWm.indicator hO.compl
  have hgLp : MemLp g 2 (μ : Measure Configuration) := hWLp.indicator hO.compl.nullMeasurableSet
  let a := n + 1
  have ha : 0 < a := by dsimp [a]; linarith
  let U := fun θ => ∫ s in Ici (0 : ℝ), Real.exp (-a * s) * transition X.laws s.toNNReal g θ
  have hReal := X.realizesForm a ha g hgm hgLp
  change ClosedDomain μ U ∧ _ at hReal
  have hULp := hReal.1.choose_spec.1
  have hClass := toLp_eq_formResolvent_of_variational hcl ha hgLp hULp hReal.1 hReal.2
  have hGclass : hgLp.toLp g = indicatorL2 hO.compl w := by
    apply Lp.ext
    filter_upwards [hgLp.coeFn_toLp, indicatorL2_apply_ae hO.compl w, hWLp.coeFn_toLp] with θ hgθ hiθ hwθ
    rw [hgθ, hiθ]
    by_cases hθ : θ ∈ Oᶜ
    · simpa only [g, indicator_of_mem hθ] using hwθ.symm
    · simp only [g, indicator_of_notMem hθ]
  have hRrep : (formResolvent μ ha (indicatorL2 hO.compl w) : Configuration → ℝ) =ᵐ[
      (μ : Measure Configuration)] U := by
    rw [← hGclass, ← hClass]
    exact hULp.coeFn_toLp
  let c := constantL2 μ 1
  have hc : (c : Configuration → ℝ) =ᵐ[(μ : Measure Configuration)] (fun _ => 1) :=
    (memLp_const (1 : ℝ)).coeFn_toLp
  have hwclass : w = a⁻¹ • c + n • formResolvent μ ha (indicatorL2 hO.compl w) := by
    apply Lp.ext
    filter_upwards [hWLp.coeFn_toLp, hc, hRrep,
      ae_openSurvivalResponse_renewal hcl X hO hn.le,
      Lp.coeFn_add (a⁻¹ • c) (n • formResolvent μ ha (indicatorL2 hO.compl w)),
      Lp.coeFn_smul a⁻¹ c, Lp.coeFn_smul n (formResolvent μ ha (indicatorL2 hO.compl w))]
      with θ hwθ hcθ hRθ hRenew hadd hsm1 hsm2
    rw [hadd, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply, hwθ, hcθ, hRθ]
    simpa only [smul_eq_mul, mul_one, one_div, W, U, a] using hRenew
  have hRc : formResolvent μ ha c = a⁻¹ • c := by
    have hh := congrArg (fun z : ConfigurationL2 μ => a⁻¹ • z) (normalized_formResolvent_constant μ ha 1)
    simpa only [smul_smul, inv_mul_cancel₀ ha.ne', one_smul, c] using hh
  have hStep : openPenaltyStep hO hn (c - w) = c - w := by
    have hI : indicatorL2 hO c + indicatorL2 hO.compl (c - w) = c - indicatorL2 hO.compl w := by
      rw [map_sub, ← add_sub_assoc, indicatorL2_add_compl hO c]
    change formResolvent μ ha (n • (indicatorL2 hO c + indicatorL2 hO.compl (c - w))) = c - w
    rw [hI, map_smul, map_sub, hRc, smul_sub, smul_smul]
    conv_rhs => rw [hwclass]
    have halg : n * a⁻¹ = 1 - a⁻¹ := by
      dsimp [a]
      field_simp
      ring
    rw [halg, sub_smul, one_smul]
    abel
  have hSame : c - w = openPenalty μ hO hn :=
    (contracting_openPenaltyStep hO hn).fixedPoint_unique' hStep (openPenalty_fixedPoint μ hO hn)
  rw [← hSame]
  filter_upwards [Lp.coeFn_sub c w, hc, hWLp.coeFn_toLp] with θ hsub hcθ hwθ
  rw [hsub, Pi.sub_apply, hcθ, hwθ]

end
end CollisionNoncollision
