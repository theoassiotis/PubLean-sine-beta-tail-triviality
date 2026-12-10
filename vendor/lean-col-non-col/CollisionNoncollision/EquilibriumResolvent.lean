module

public import CollisionNoncollision.EquilibriumPotential
public import CollisionNoncollision.MarkovResolvent

                                                                           
                                                                                       

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology RealInnerProductSpace

noncomputable section

private theorem inner_nonneg_of_norm_min_ray {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p q : E)
    (hmin : ∀ t : ℝ, 0 < t → ‖p‖ ≤ ‖p + t • q‖) : 0 ≤ inner ℝ p q := by
  have hbound (t : ℝ) (ht : 0 < t) : 0 ≤ 2 * inner ℝ p q + t * ‖q‖ ^ 2 := by
    have hs := pow_le_pow_left₀ (norm_nonneg p) (hmin t ht) 2
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs] at hs
    have hh : 0 ≤ t * (2 * inner ℝ p q + t * ‖q‖ ^ 2) := by nlinarith only [hs]
    exact nonneg_of_mul_nonneg_right hh ht
  have ht : Tendsto (fun n : ℕ => 2 * inner ℝ p q + (1 / ((n : ℝ) + 1)) * ‖q‖ ^ 2)
      atTop (𝓝 (2 * inner ℝ p q)) := by
    simpa using (tendsto_const_nhds (x := 2 * inner ℝ p q)).add
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (‖q‖ ^ 2))
  have hh := le_of_tendsto_of_tendsto tendsto_const_nhds ht
    (Eventually.of_forall fun n => hbound _ (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
  linarith

private theorem formNormSq_graph {μ : Law} (hclos : Closable μ)
    {f : Configuration → ℝ} (hf : MemLp f 2 (μ : Measure Configuration))
    {w : EnergyHilbert μ} (hG : (hf.toLp f, w) ∈ closedEnergyHilbertGraph μ) :
    formNormSq μ f = ENNReal.ofReal
      (‖WithLp.toLp 2 (hf.toLp f, w)‖ ^ 2) := by
  have hmass : l2DistanceSq μ f 0 = ENNReal.ofReal (‖hf.toLp f‖ ^ 2) := by
    simp only [l2DistanceSq, Pi.zero_apply, sub_zero]
    rw [← Lp.edist_toLp_zero f hf, edist_dist, dist_zero_right,
      ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [formNormSq, closedEnergy_eq_energyHilbert_norm hclos hf hG, hmass,
    WithLp.prod_norm_sq_eq_of_L2, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  exact add_comm _ _

/-- An actual equilibrium minimizer has nonnegative original `E₁` pairing
with every nonnegative closed-domain direction. -/
theorem equilibrium_minimizer_nonnegative_variation {μ : Law} (hclos : Closable μ)
    {O : Set Configuration} {e v : Configuration → ℝ} (he : ClosedDomain μ e)
    (hea : ∀ᵐ θ ∂(μ : Measure Configuration).restrict O, 1 ≤ e θ)
    (hemin : formNormSq μ e = openCapacity μ O) (hv : ClosedDomain μ v)
    (hv0 : ∀ᵐ θ ∂(μ : Measure Configuration), 0 ≤ v θ) :
    0 ≤ energyBilinear μ e v + ∫ θ, e θ * v θ ∂(μ : Measure Configuration) := by
  obtain ⟨ee, hee⟩ := he
  obtain ⟨ev, hev⟩ := hv
  obtain ⟨de, hGe, _⟩ := (hasClosedEnergy_iff_closedEnergyHilbertGraph hee.1).mp hee
  obtain ⟨dv, hGv, _⟩ := (hasClosedEnergy_iff_closedEnergyHilbertGraph hev.1).mp hev
  let p := WithLp.toLp 2 (hee.1.toLp e, de)
  let q := WithLp.toLp 2 (hev.1.toLp v, dv)
  have hline (t : ℝ) (ht : 0 < t) : ‖p‖ ≤ ‖p + t • q‖ := by
    have hLp := hee.1.add (hev.1.const_smul t)
    have hG : (hLp.toLp (e + t • v), de + t • dv) ∈ closedEnergyHilbertGraph μ := by
      rw [hee.1.toLp_add (hev.1.const_smul t), hev.1.toLp_const_smul t]
      exact (closedEnergyHilbertGraph μ).add_mem hGe ((closedEnergyHilbertGraph μ).smul_mem t hGv)
    have hD : ClosedDomain μ (e + t • v) :=
      ⟨_, (hasClosedEnergy_iff_closedEnergyHilbertGraph hLp).mpr ⟨_, hG, rfl⟩⟩
    have hA : ∀ᵐ θ ∂(μ : Measure Configuration).restrict O, 1 ≤ (e + t • v) θ := by
      filter_upwards [hea, ae_restrict_of_ae hv0] with θ hθe hθv
      change 1 ≤ e θ + t * v θ
      exact hθe.trans (le_add_of_nonneg_right (mul_nonneg ht.le hθv))
    have hcost : formNormSq μ e ≤ formNormSq μ (e + t • v) := by
      rw [hemin]
      exact iInf_le_of_le (e + t • v) (iInf_le_of_le ⟨hD, hA⟩ le_rfl)
    rw [formNormSq_graph hclos hee.1 hGe, formNormSq_graph hclos hLp hG] at hcost
    have hcoord : WithLp.toLp 2 (hLp.toLp (e + t • v), de + t • dv) = p + t • q := by
      rw [hee.1.toLp_add (hev.1.const_smul t), hev.1.toLp_const_smul t]
      rfl
    rw [hcoord] at hcost
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcost
    rw [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal (sq_nonneg _)] at hh
    exact (sq_le_sq₀ (norm_nonneg p) (norm_nonneg _)).mp hh
  have hinner := inner_nonneg_of_norm_min_ray p q hline
  rw [WithLp.prod_inner_apply] at hinner
  rw [energyBilinear_eq_energyHilbert_inner hclos hee.1 hev.1 hGe hGv,
    ← inner_toLp_eq_integral_mul hee.1 hev.1, add_comm]
  exact hinner


/-- Disjoint nonnegative closed functions have nonpositive energy cross term.
Only the first function needs to be unit bounded. -/
theorem energyBilinear_nonpos_of_unit_disjoint {μ : Law} (hclos : Closable μ)
    {u v : Configuration → ℝ} (hu : ClosedDomain μ u) (hv : ClosedDomain μ v)
    (hu01 : ∀ᵐ θ ∂(μ : Measure Configuration), u θ ∈ Icc (0 : ℝ) 1)
    (hv0 : ∀ᵐ θ ∂(μ : Measure Configuration), 0 ≤ v θ)
    (huv : ∀ᵐ θ ∂(μ : Measure Configuration), u θ = 0 ∨ v θ = 0) :
    energyBilinear μ u v ≤ 0 := by
  have huLp := hu.choose_spec.1
  have hvLp := hv.choose_spec.1
  obtain ⟨du, hGu, _⟩ := (hasClosedEnergy_iff_closedEnergyHilbertGraph huLp).mp hu.choose_spec
  obtain ⟨dv, hGv, _⟩ := (hasClosedEnergy_iff_closedEnergyHilbertGraph hvLp).mp hv.choose_spec
  have hmin (t : ℝ) (ht : 0 < t) : ‖du‖ ≤ ‖du + t • (-dv)‖ := by
    let f := u - t • v
    have hfLp := huLp.sub (hvLp.const_smul t)
    have hGf : (hfLp.toLp f, du - t • dv) ∈ closedEnergyHilbertGraph μ := by
      rw [huLp.toLp_sub (hvLp.const_smul t), hvLp.toLp_const_smul t]
      exact (closedEnergyHilbertGraph μ).sub_mem hGu ((closedEnergyHilbertGraph μ).smul_mem t hGv)
    have hfd : ClosedDomain μ f :=
      ⟨_, (hasClosedEnergy_iff_closedEnergyHilbertGraph hfLp).mpr ⟨_, hGf, rfl⟩⟩
    have hcLp := lipschitzWith_unitClip.comp_memLp unitClip_zero hfLp
    have hclip : unitClip ∘ f =ᵐ[(μ : Measure Configuration)] u := by
      filter_upwards [hu01, hv0, huv] with θ hθu hθv hθuv
      rcases hθuv with hzero | hzero
      · have hnonpos : f θ ≤ 0 := by change u θ - t * v θ ≤ 0; rw [hzero]; nlinarith
        simp [Function.comp_apply, unitClip, max_eq_left hnonpos, hzero]
      · change unitClip (u θ - t * v θ) = u θ
        rw [hzero, mul_zero, sub_zero, unitClip_of_mem_Icc hθu]
    have hGc : (hcLp.toLp (unitClip ∘ f), du) ∈ closedEnergyHilbertGraph μ := by
      rw [hcLp.toLp_congr huLp hclip]
      exact hGu
    have hE := closedEnergy_unitClip_le hclos hfd
    rw [closedEnergy_eq_energyHilbert_norm hclos hcLp hGc,
      closedEnergy_eq_energyHilbert_norm hclos hfLp hGf] at hE
    have hh := (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hE
    have hh' : ‖du‖ ^ 2 ≤ ‖du + t • (-dv)‖ ^ 2 := by simpa only [smul_neg, sub_eq_add_neg] using hh
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hh'
  have hinner := inner_nonneg_of_norm_min_ray du (-dv) hmin
  rw [inner_neg_right] at hinner
  rw [energyBilinear_eq_energyHilbert_inner hclos huLp hvLp hGu hGv]
  linarith

private theorem unitClip_parts {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    x = unitClip x - unitClip (-x) := by
  rcases le_total x 0 with h | h
  · have hpos : -x ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hx.1]⟩
    rw [unitClip_of_mem_Icc hpos]
    have hz : unitClip x = 0 := by simp [unitClip, max_eq_left h]
    rw [hz]; ring
  · have hpos : x ∈ Icc (0 : ℝ) 1 := ⟨h, hx.2⟩
    rw [unitClip_of_mem_Icc hpos]
    have hz : unitClip (-x) = 0 := by simp [unitClip, max_eq_left (by linarith : -x ≤ 0)]
    rw [hz, sub_zero]

private theorem unitClip_disjoint (x : ℝ) : unitClip x = 0 ∨ unitClip (-x) = 0 := by
  rcases le_total x 0 with h | h
  · exact Or.inl (by simp [unitClip, max_eq_left h])
  · exact Or.inr (by simp [unitClip, max_eq_left (by linarith : -x ≤ 0)])


/-- The normalized resolvent at parameter `a+1` is dominated by an actual
unit equilibrium potential, almost everywhere under the reference law. -/
theorem equilibrium_normalized_formResolvent_le {μ : Law} (hclos : Closable μ)
    {O : Set Configuration} {e : Configuration → ℝ} (he : ClosedDomain μ e)
    (hea : ∀ᵐ θ ∂(μ : Measure Configuration).restrict O, 1 ≤ e θ)
    (hemin : formNormSq μ e = openCapacity μ O)
    (he01 : ∀ᵐ θ ∂(μ : Measure Configuration), e θ ∈ Icc (0 : ℝ) 1)
    {a : ℝ} (ha : 0 < a) :
    ∀ᵐ θ ∂(μ : Measure Configuration),
      ((a • formResolvent μ (add_pos ha zero_lt_one) (he.choose_spec.1.toLp e) : ConfigurationL2 μ) :
        Configuration → ℝ) θ ≤ e θ := by
  have heLp := he.choose_spec.1
  obtain ⟨de, hGe, _⟩ := (hasClosedEnergy_iff_closedEnergyHilbertGraph heLp).mp he.choose_spec
  let b := a + 1
  have hb : 0 < b := add_pos ha zero_lt_one
  let R := formResolvent μ hb (heLp.toLp e)
  obtain ⟨dR, hR, hReq⟩ := formResolvent_variational μ hb (heLp.toLp e)
  let W := a • R
  let gw := a • dR
  have hwLp := Lp.memLp W
  have hGW : (hwLp.toLp (W : Configuration → ℝ), gw) ∈ closedEnergyHilbertGraph μ := by
    rw [Lp.toLp_coeFn]
    exact (closedEnergyHilbertGraph μ).smul_mem a hR
  have hwD : ClosedDomain μ (W : Configuration → ℝ) :=
    ⟨_, (hasClosedEnergy_iff_closedEnergyHilbertGraph hwLp).mpr ⟨gw, hGW, rfl⟩⟩
  have heClass01 : ∀ᵐ θ ∂(μ : Measure Configuration),
      (heLp.toLp e : Configuration → ℝ) θ ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [heLp.coeFn_toLp, he01] with θ hθ hθe
    rwa [hθ]
  have hMarkov := ae_normalized_formResolvent_mem_Icc hclos hb (heLp.toLp e) heClass01
  have hW01 : ∀ᵐ θ ∂(μ : Measure Configuration), (W : Configuration → ℝ) θ ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [hMarkov, Lp.coeFn_smul b R, Lp.coeFn_smul a R] with θ hθ hθb hθa
    simp only [Pi.smul_apply, smul_eq_mul] at hθb hθa
    rw [hθb] at hθ
    rw [show (W : Configuration → ℝ) θ = a * (R : Configuration → ℝ) θ from hθa]
    have hx : 0 ≤ (R : Configuration → ℝ) θ := by nlinarith [hθ.1, hb]
    constructor <;> dsimp [b] at * <;> nlinarith [hθ.1, hθ.2]
  let d := (W : Configuration → ℝ) - e
  have hdLp := hwLp.sub heLp
  have hGD : (hdLp.toLp d, gw - de) ∈ closedEnergyHilbertGraph μ := by
    rw [hwLp.toLp_sub heLp]
    exact (closedEnergyHilbertGraph μ).sub_mem hGW hGe
  have hdD : ClosedDomain μ d := hwD.sub he
  have hnLp := hdLp.neg
  have hGn : (hnLp.toLp (-d), -(gw - de)) ∈ closedEnergyHilbertGraph μ := by
    rw [hdLp.toLp_neg]
    exact (closedEnergyHilbertGraph μ).neg_mem hGD
  have hnD : ClosedDomain μ (-d) :=
    ⟨_, (hasClosedEnergy_iff_closedEnergyHilbertGraph hnLp).mpr ⟨_, hGn, rfl⟩⟩
  let u := unitClip ∘ d
  let v := unitClip ∘ (-d)
  have huD : ClosedDomain μ u := hdD.unitClip
  have hvD : ClosedDomain μ v := hnD.unitClip
  have huLp := huD.choose_spec.1
  have hvLp := hvD.choose_spec.1
  obtain ⟨du, hGu, _⟩ := (hasClosedEnergy_iff_closedEnergyHilbertGraph huLp).mp huD.choose_spec
  obtain ⟨dv, hGv, _⟩ := (hasClosedEnergy_iff_closedEnergyHilbertGraph hvLp).mp hvD.choose_spec
  have hu01 : ∀ᵐ θ ∂(μ : Measure Configuration), u θ ∈ Icc (0 : ℝ) 1 :=
    Eventually.of_forall fun θ => ⟨unitClip_nonneg _, unitClip_le_one _⟩
  have hv0 : ∀ᵐ θ ∂(μ : Measure Configuration), 0 ≤ v θ :=
    Eventually.of_forall fun θ => unitClip_nonneg _
  have huv : ∀ᵐ θ ∂(μ : Measure Configuration), u θ = 0 ∨ v θ = 0 :=
    Eventually.of_forall fun θ => unitClip_disjoint (d θ)
  have hCross := energyBilinear_nonpos_of_unit_disjoint hclos huD hvD hu01 hv0 huv
  rw [energyBilinear_eq_energyHilbert_inner hclos huLp hvLp hGu hGv] at hCross
  have hParts : d =ᵐ[(μ : Measure Configuration)] u - v := by
    filter_upwards [hW01, he01] with θ hθw hθe
    exact unitClip_parts ⟨by change -1 ≤ (W : Configuration → ℝ) θ - e θ; linarith [hθw.1, hθe.2],
      by change (W : Configuration → ℝ) θ - e θ ≤ 1; linarith [hθw.2, hθe.1]⟩
  have hDclass : hdLp.toLp d = huLp.toLp u - hvLp.toLp v := by
    rw [← huLp.toLp_sub hvLp]
    exact hdLp.toLp_congr (huLp.sub hvLp) hParts
  have hGD' : (hdLp.toLp d, du - dv) ∈ closedEnergyHilbertGraph μ := by
    rw [hDclass]
    exact (closedEnergyHilbertGraph μ).sub_mem hGu hGv
  have hPair1 := energyBilinear_eq_energyHilbert_inner hclos hdLp huLp hGD hGu
  have hPair2 := energyBilinear_eq_energyHilbert_inner hclos hdLp huLp hGD' hGu
  have hMass : ⟪huLp.toLp u, hvLp.toLp v⟫ = 0 := by
    rw [inner_toLp_eq_integral_mul huLp hvLp]
    calc
      _ = ∫ _θ : Configuration, (0 : ℝ) ∂(μ : Measure Configuration) := by
        apply integral_congr_ae
        filter_upwards [huv] with θ hθ
        rcases hθ with hθ | hθ <;> simp [hθ]
      _ = 0 := by simp
  have hVar := equilibrium_minimizer_nonnegative_variation hclos he hea hemin huD
    (Eventually.of_forall fun θ => unitClip_nonneg (d θ))
  rw [energyBilinear_eq_energyHilbert_inner hclos heLp huLp hGe hGu,
    ← inner_toLp_eq_integral_mul heLp huLp] at hVar
  have hwEq : b * ⟪W, huLp.toLp u⟫ + ⟪gw, du⟫ = a * ⟪heLp.toLp e, huLp.toLp u⟫ := by
    have hh := hReq (huLp.toLp u) du hGu
    change b * ⟪a • R, huLp.toLp u⟫ + ⟪a • dR, du⟫ = _
    rw [real_inner_smul_left, real_inner_smul_left (F := EnergyHilbert μ)]
    linear_combination a * hh
  have hIneq : ⟪gw - de, du⟫ + b * ⟪hdLp.toLp d, huLp.toLp u⟫ ≤ 0 := by
    rw [hwLp.toLp_sub heLp, Lp.toLp_coeFn, inner_sub_left, inner_sub_left]
    dsimp only [b] at hwEq ⊢
    nlinarith only [hwEq, hVar]
  rw [hPair1.symm.trans hPair2, hDclass, inner_sub_left, inner_sub_left,
    real_inner_self_eq_norm_sq (F := EnergyHilbert μ), real_inner_self_eq_norm_sq,
    real_inner_comm (F := EnergyHilbert μ) du dv, real_inner_comm (huLp.toLp u) (hvLp.toLp v), hMass] at hIneq
  have hUNorm : ‖huLp.toLp u‖ ^ 2 = 0 := by
    nlinarith only [hIneq, hCross, sq_nonneg ‖du‖, sq_nonneg ‖huLp.toLp u‖, hb]
  rw [sq_eq_zero_iff] at hUNorm
  have hUZero : huLp.toLp u = 0 := norm_eq_zero.mp hUNorm
  have huZero : u =ᵐ[(μ : Measure Configuration)] 0 :=
    huLp.coeFn_toLp.symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp hUZero)
  filter_upwards [huZero] with θ hθ
  have hdle : d θ ≤ 0 := by
    by_contra hh
    have hpos : 0 < unitClip (d θ) :=
      lt_min zero_lt_one ((lt_of_not_ge hh).trans_le (le_max_right _ _))
    change 0 < u θ at hpos
    rw [hθ] at hpos
    exact (lt_irrefl 0) hpos
  exact sub_nonpos.mp hdle

end
end CollisionNoncollision
