module

public import CollisionNoncollision.FormResolvent
public import CollisionNoncollision.ClosedMarkovProperty

/-! The unit Markov property of the normalized actual form resolvent.
The proof compares its Hilbert-graph variational minimum with exact unit clipping. -/

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal Topology RealInnerProductSpace

noncomputable section

theorem abs_unitClip_sub_le {x y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    |unitClip x - y| ≤ |x - y| := by
  have hy0 := hy.1
  have hy1 := hy.2
  rcases le_total x 0 with hx | hx
  · have hclip : unitClip x = 0 := by simp [unitClip, max_eq_left hx]
    rw [hclip, abs_of_nonpos (by linarith : 0 - y ≤ 0), abs_of_nonpos (by linarith : x - y ≤ 0)]
    linarith [hy.1]
  · rcases le_total x 1 with hx1 | hx1
    · rw [unitClip_of_mem_Icc ⟨hx, hx1⟩]
    · rw [unitClip_of_one_le hx1, abs_of_nonneg (by linarith : 0 ≤ 1 - y),
        abs_of_nonneg (by linarith : 0 ≤ x - y)]
      linarith [hy.2]

private theorem graph_minimizer_identity {μ : Law} {a : ℝ}
    {g u v : ConfigurationL2 μ} {w z : EnergyHilbert μ}
    (hp : (u, w) ∈ closedEnergyHilbertGraph μ) (hq : (v, z) ∈ closedEnergyHilbertGraph μ)
    (heq : ∀ x y, (x, y) ∈ closedEnergyHilbertGraph μ →
      a * ⟪u, x⟫ + ⟪w, y⟫ = a * ⟪g, x⟫) :
    a * ‖v - g‖ ^ 2 + ‖z‖ ^ 2 =
      a * ‖u - g‖ ^ 2 + ‖w‖ ^ 2 + a * ‖v - u‖ ^ 2 + ‖z - w‖ ^ 2 := by
  have hself := heq u w hp
  have htest := heq v z hq
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq (F := EnergyHilbert μ)] at hself
  simp_rw [norm_sub_sq_real]
  rw [real_inner_comm g v, real_inner_comm g u, real_inner_comm u v,
    real_inner_comm (F := EnergyHilbert μ) w z]
  linear_combination 2 * htest - 2 * hself

/-- The normalized actual resolvent preserves the unit interval almost everywhere. -/
theorem ae_normalized_formResolvent_mem_Icc {μ : Law} (hclos : Closable μ)
    {a : ℝ} (ha : 0 < a) (g : ConfigurationL2 μ)
    (hg : ∀ᵐ θ ∂(μ : Measure Configuration), (g : Configuration → ℝ) θ ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ θ ∂(μ : Measure Configuration),
      ((a • formResolvent μ ha g : ConfigurationL2 μ) : Configuration → ℝ) θ ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨d, hR, hReq⟩ := formResolvent_variational μ ha g
  let u := a • formResolvent μ ha g
  let w := a • d
  have hp : (u, w) ∈ closedEnergyHilbertGraph μ := (closedEnergyHilbertGraph μ).smul_mem a hR
  have hpEq : ∀ x y, (x, y) ∈ closedEnergyHilbertGraph μ →
      a * ⟪u, x⟫ + ⟪w, y⟫ = a * ⟪g, x⟫ := by
    intro x y hxy
    have hh := hReq x y hxy
    change a * ⟪a • formResolvent μ ha g, x⟫ + ⟪a • d, y⟫ = a * ⟪g, x⟫
    rw [real_inner_smul_left, real_inner_smul_left (F := EnergyHilbert μ)]
    linear_combination a * hh
  have hu := Lp.memLp u
  have hp' : (hu.toLp (u : Configuration → ℝ), w) ∈ closedEnergyHilbertGraph μ := by
    rwa [Lp.toLp_coeFn]
  have hud : ClosedDomain μ (u : Configuration → ℝ) :=
    ⟨_, (hasClosedEnergy_iff_closedEnergyHilbertGraph hu).mpr ⟨w, hp', rfl⟩⟩
  let c := unitClip ∘ (u : Configuration → ℝ)
  have hc := lipschitzWith_unitClip.comp_memLp unitClip_zero hu
  obtain ⟨e, he⟩ := hud.unitClip
  obtain ⟨z, hq, hez⟩ := (hasClosedEnergy_iff_closedEnergyHilbertGraph hc).mp he
  have hEnergy : ‖z‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp
    rw [← closedEnergy_eq_energyHilbert_norm hclos hc hq,
      ← closedEnergy_eq_energyHilbert_norm hclos hu hp']
    exact closedEnergy_unitClip_le hclos hud
  have hDistance : ‖hc.toLp c - g‖ ≤ ‖u - g‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_sub (hc.toLp c) g, Lp.coeFn_sub u g, hc.coeFn_toLp, hg] with θ hθc hθu hθclip hθg
    rw [hθc, hθu, Pi.sub_apply, Pi.sub_apply, hθclip]
    exact abs_unitClip_sub_le hθg
  have hmin := graph_minimizer_identity hp hq hpEq
  have hdistSq := pow_le_pow_left₀ (norm_nonneg _) hDistance 2
  have hle : a * ‖hc.toLp c - g‖ ^ 2 + ‖z‖ ^ 2 ≤ a * ‖u - g‖ ^ 2 + ‖w‖ ^ 2 :=
    add_le_add (mul_le_mul_of_nonneg_left hdistSq ha.le) hEnergy
  have hzero : ‖hc.toLp c - u‖ ^ 2 = 0 := by
    nlinarith only [hmin, hle, sq_nonneg ‖hc.toLp c - u‖, sq_nonneg ‖z - w‖, ha]
  rw [pow_two, mul_eq_zero, or_self] at hzero
  have hclass : hc.toLp c = u := sub_eq_zero.mp (norm_eq_zero.mp hzero)
  filter_upwards [hc.coeFn_toLp] with θ hθ
  rw [hclass] at hθ
  rw [hθ]
  exact ⟨unitClip_nonneg _, unitClip_le_one _⟩


/-- Constant reference-law classes used by the conservative normalized resolvent. -/
def constantL2 (μ : Law) (c : ℝ) : ConfigurationL2 μ :=
  (memLp_const c).toLp (fun _ : Configuration => c)

/-- Constants and their zero abstract energy vectors lie in the exact graph. -/
theorem constantL2_mem_closedEnergyHilbertGraph (μ : Law) (c : ℝ) :
    (constantL2 μ c, (0 : EnergyHilbert μ)) ∈ closedEnergyHilbertGraph μ := by
  let k : EnergyCore μ := EnergyCore.ofCore ⟨fun _ => c, isCore_const μ c⟩
  have hk : (coreToL2 μ k, coreToEnergyHilbert μ k) ∈ closedEnergyHilbertGraph μ :=
    (coreEnergyHilbertGraph μ).le_topologicalClosure ⟨k, rfl⟩
  have hz : coreToEnergyHilbert μ k = 0 := by
    apply norm_eq_zero.mp
    have hh := norm_coreToEnergyHilbert_sq μ k
    change ‖coreToEnergyHilbert μ k‖ ^ 2 = (preEnergy μ (fun _ => c)).toReal at hh
    rw [preEnergy_const, ENNReal.toReal_zero, sq_eq_zero_iff] at hh
    exact hh
  have hclass : coreToL2 μ k = constantL2 μ c := rfl
  simpa only [hclass, hz] using hk

/-- The normalized actual resolvent fixes every constant, including one.
This follows directly from the exact graph and does not require closability. -/
theorem normalized_formResolvent_constant (μ : Law) {a : ℝ} (ha : 0 < a) (c : ℝ) :
    a • formResolvent μ ha (constantL2 μ c) = constantL2 μ c := by
  obtain ⟨d, hR, hReq⟩ := formResolvent_variational μ ha (constantL2 μ c)
  have hconst : (a⁻¹ • constantL2 μ c, (0 : EnergyHilbert μ)) ∈ closedEnergyHilbertGraph μ := by
    simpa only [Prod.smul_mk, smul_zero] using (closedEnergyHilbertGraph μ).smul_mem a⁻¹
      (constantL2_mem_closedEnergyHilbertGraph μ c)
  have hEq : ∀ u v, (u, v) ∈ closedEnergyHilbertGraph μ →
      a * ⟪a⁻¹ • constantL2 μ c, u⟫ + (1 : ℝ) * ⟪(0 : EnergyHilbert μ), v⟫ =
        ⟪constantL2 μ c, u⟫ := by
    intro u v _
    rw [inner_zero_left, mul_zero, add_zero, real_inner_smul_left,
      ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  have hpair := closedGraph_variational_unique (closedEnergyHilbertGraph μ) ha zero_lt_one hconst hR hEq
    (fun u v huv => by simpa only [one_mul] using hReq u v huv)
  have hfst := congrArg Prod.fst hpair
  change a⁻¹ • constantL2 μ c = formResolvent μ ha (constantL2 μ c) at hfst
  rw [← hfst, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]

/-- The symmetric injective actual resolvent has dense range in the reference `L²` space. -/
theorem formResolvent_denseRange (μ : Law) {a : ℝ} (ha : 0 < a) :
    DenseRange (formResolvent μ ha) := by
  let R := (formResolvent μ ha).toLinearMap
  have hSym : R.IsSymmetric := formResolvent_isSymmetric μ ha
  have hOrth : R.rangeᗮ = ⊥ := hSym.orthogonal_range.trans
    (LinearMap.ker_eq_bot.mpr (formResolvent_injective μ ha))
  have hClosure : R.range.topologicalClosure = ⊤ := Submodule.topologicalClosure_eq_top_iff.mpr hOrth
  change Dense (Set.range (formResolvent μ ha))
  apply dense_iff_closure_eq.mpr
  exact congrArg (fun K : Submodule ℝ (ConfigurationL2 μ) => (K : Set (ConfigurationL2 μ))) hClosure

end
end CollisionNoncollision
