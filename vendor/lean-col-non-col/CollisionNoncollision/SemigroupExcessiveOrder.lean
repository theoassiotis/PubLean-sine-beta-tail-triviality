module

public import CollisionNoncollision.FormSemigroup

/-! Almost-everywhere order for the actual normalized configuration resolvent. -/
@[expose] public section
namespace CollisionNoncollision
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section

/-- Normalized resolvents preserve every bounded nonnegative interval. -/
theorem ae_normalized_formResolvent_mem_Icc_of_pos_bound {μ : Law} (hcl : Closable μ)
    {a C : ℝ} (ha : 0 < a) (hC : 0 < C) (f : ConfigurationL2 μ)
    (hf : ∀ᵐ θ ∂(μ : Measure Configuration), f θ ∈ Icc (0 : ℝ) C) :
    ∀ᵐ θ ∂(μ : Measure Configuration),
      (a • formResolvent μ ha f : ConfigurationL2 μ) θ ∈ Icc (0 : ℝ) C := by
  have hscaled : ∀ᵐ θ ∂(μ : Measure Configuration),
      (C⁻¹ • f : ConfigurationL2 μ) θ ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [hf, Lp.coeFn_smul C⁻¹ f] with θ hθ hs
    rw [hs, Pi.smul_apply, smul_eq_mul]
    refine ⟨mul_nonneg (inv_nonneg.mpr hC.le) hθ.1, ?_⟩
    calc
      _ ≤ C⁻¹ * C := mul_le_mul_of_nonneg_left hθ.2 (inv_nonneg.mpr hC.le)
      _ = 1 := inv_mul_cancel₀ hC.ne'
  have hunit := ae_normalized_formResolvent_mem_Icc hcl ha (C⁻¹ • f) hscaled
  have hEq : a • formResolvent μ ha f = C • (a • formResolvent μ ha (C⁻¹ • f)) := by
    rw [map_smul, smul_smul, smul_smul]
    congr 1
    field_simp
  rw [hEq]
  filter_upwards [hunit, Lp.coeFn_smul C (a • formResolvent μ ha (C⁻¹ • f))] with θ hθ hs
  rw [hs, Pi.smul_apply, smul_eq_mul]
  refine ⟨mul_nonneg hC.le hθ.1, ?_⟩
  exact (mul_le_mul_of_nonneg_left hθ.2 hC.le).trans_eq (mul_one _)

/-- The normalized actual resolvent preserves order whenever the nonnegative
difference has an explicit finite upper bound. -/
theorem ae_normalized_formResolvent_le_of_bounded_sub {μ : Law} (hcl : Closable μ)
    {a C : ℝ} (ha : 0 < a) (hC : 0 < C) (f g : ConfigurationL2 μ)
    (hfg : ∀ᵐ θ ∂(μ : Measure Configuration), g θ - f θ ∈ Icc (0 : ℝ) C) :
    ∀ᵐ θ ∂(μ : Measure Configuration),
      (a • formResolvent μ ha f : ConfigurationL2 μ) θ ≤
        (a • formResolvent μ ha g : ConfigurationL2 μ) θ := by
  have hdiff : ∀ᵐ θ ∂(μ : Measure Configuration),
      (g - f : ConfigurationL2 μ) θ ∈ Icc (0 : ℝ) C := by
    filter_upwards [hfg, Lp.coeFn_sub g f] with θ hθ hs
    simpa only [hs, Pi.sub_apply] using hθ
  have h := ae_normalized_formResolvent_mem_Icc_of_pos_bound hcl ha hC (g - f) hdiff
  rw [map_sub, smul_sub] at h
  filter_upwards [h, Lp.coeFn_sub (a • formResolvent μ ha g) (a • formResolvent μ ha f)] with θ hθ hs
  rw [hs, Pi.sub_apply] at hθ
  exact sub_nonneg.mp hθ.1

/-- Almost-everywhere upper bounds survive strong convergence in the exact `L²`. -/
theorem ae_le_of_L2_tendsto {μ : Law} {u : ℕ → ConfigurationL2 μ} {v : ConfigurationL2 μ}
    {b : Configuration → ℝ} (hu : Tendsto u atTop (𝓝 v))
    (hb : ∀ n, ∀ᵐ θ ∂(μ : Measure Configuration), u n θ ≤ b θ) :
    ∀ᵐ θ ∂(μ : Measure Configuration), v θ ≤ b θ := by
  obtain ⟨ns, _, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  filter_upwards [ae_all_iff.mpr hb, hns] with θ hθ hlim
  exact le_of_tendsto hlim (Eventually.of_forall fun n => hθ (ns n))

end
end CollisionNoncollision
