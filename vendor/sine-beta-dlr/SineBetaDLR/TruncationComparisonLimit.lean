module

public import SineBetaDLR.EnergyStrip
public import SineBetaDLR.FieldDensity

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaDLR
noncomputable section

/-- The finite raw strip comparison supplied by the compact annular test.
This is an explicit premise, not an assertion of the field comparison. -/
def RawTruncationComparison (γ : Configuration) (E : Plane → Plane) (α η : ℝ) : Prop :=
  ∀ r : ℝ, η < r →
    vacuumStripNorm (truncatedField γ E η) (r - η) < ⊤ ∧
    vacuumStripNorm (truncatedField γ E α) (r + η) < ⊤ ∧
    (vacuumStripNorm (truncatedField γ E η) (r - η)).toReal ≤
      (vacuumStripNorm (truncatedField γ E α) (r + η)).toReal +
        2 * Real.pi * (-Real.log (η / α) + 4 * η) * (γ.count (Icc (-r) r) : ℝ)

                                                                               
theorem stripEnergy_eq_coe_raw_toReal {γ : Configuration} {E : Plane → Plane} {ε R : ℝ}
    (hR : 0 < R) (hraw : vacuumStripNorm (truncatedField γ E ε) R < ⊤) :
    stripEnergy γ E ε R =
      (((2 * R)⁻¹ * (2 * Real.pi)⁻¹ *
          (vacuumStripNorm (truncatedField γ E ε) R).toReal + Real.log ε : ℝ) : EReal) := by
  let I := vacuumStripNorm (truncatedField γ E ε) R
  have hI : I ≠ ⊤ := hraw.ne
  have hprod : ENNReal.ofReal ((2 * R)⁻¹ * (2 * Real.pi)⁻¹) * I ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI
  unfold stripEnergy
  change ((ENNReal.ofReal ((2 * R)⁻¹ * (2 * Real.pi)⁻¹) * I : ℝ≥0∞) : EReal) +
    (Real.log ε : EReal) = _
  rw [← EReal.coe_ennreal_toReal hprod, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), ← EReal.coe_add]

private theorem tendsto_shift_ratio (d : ℝ) :
    Tendsto (fun R : ℝ => (R + d) / R) atTop (𝓝 1) := by
  have hd : Tendsto (fun R : ℝ => d / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop)
  have h : Tendsto (fun R : ℝ => 1 + d / R) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hd
  apply h.congr'
  filter_upwards [eventually_ne_atTop (0 : ℝ)] with R hR
  field_simp

private theorem tendsto_shifted_count_density {γ : Configuration}
    (hγ : Tendsto (symmetricCountDensity γ) atTop (𝓝 1)) (d : ℝ) :
    Tendsto (fun R : ℝ => (γ.count (Icc (-(R + d)) (R + d)) : ℝ) / (2 * R))
      atTop (𝓝 1) := by
  have harg : Tendsto (fun R : ℝ => R + d) atTop atTop :=
    tendsto_atTop_add_const_right _ d tendsto_id
  have hm := (hγ.comp harg).mul (tendsto_shift_ratio d)
  have hm' : Tendsto (fun R : ℝ => symmetricCountDensity γ (R + d) * ((R + d) / R))
      atTop (𝓝 1) := by simpa using hm
  apply hm'.congr'
  filter_upwards [harg.eventually (eventually_ne_atTop (0 : ℝ))] with R hR
  dsimp [symmetricCountDensity]
  field_simp

private theorem raw_comparison_normalized_le {γ : Configuration} {E : Plane → Plane}
    {α η R B : ℝ} (hR : 0 < R) (hη : 0 < η)
    (hraw : RawTruncationComparison γ E α η)
    (hαB : stripEnergy γ E α (R + 2 * η) < (B : EReal)) :
    stripEnergy γ E η R ≤
      (((B - Real.log α) * ((R + 2 * η) / R) +
        (-Real.log (η / α) + 4 * η) *
          ((γ.count (Icc (-(R + η)) (R + η)) : ℝ) / (2 * R)) + Real.log η : ℝ) : EReal) := by
  have hr : η < R + η := by linarith
  obtain ⟨hηfinite, hαfinite, hcmp⟩ := hraw (R + η) hr
  have heq1 : R + η - η = R := by ring
  have heq2 : R + η + η = R + 2 * η := by ring
  rw [heq1] at hηfinite hcmp
  rw [heq2] at hαfinite hcmp
  have hS : 0 < R + 2 * η := by positivity
  rw [stripEnergy_eq_coe_raw_toReal hS hαfinite, EReal.coe_lt_coe_iff] at hαB
  rw [stripEnergy_eq_coe_raw_toReal hR hηfinite, EReal.coe_le_coe_iff]
  have hp : 0 < Real.pi := Real.pi_pos
  have hscale : 0 < (2 * R)⁻¹ * (2 * Real.pi)⁻¹ := by positivity
  have hc := mul_le_mul_of_nonneg_left hcmp hscale.le
  have hb := (mul_lt_mul_of_pos_left hαB (show 0 < (R + 2 * η) / R by positivity)).le
  have hRR : R ≠ 0 := hR.ne'
  have hSS : R + 2 * η ≠ 0 := hS.ne'
  have hπ : Real.pi ≠ 0 := hp.ne'
  field_simp [hRR, hSS, hπ] at hc hb ⊢
  nlinarith

private theorem cutoffEnergy_le_real_add_of_raw_comparison {γ : Configuration} {E : Plane → Plane}
    {α η B : ℝ} (hα : 0 < α) (hαη : α < η)
    (hγ : Tendsto (symmetricCountDensity γ) atTop (𝓝 1))
    (hraw : RawTruncationComparison γ E α η) (hB : cutoffEnergy γ E α < (B : EReal)) :
    cutoffEnergy γ E η ≤ ((B + 4 * η : ℝ) : EReal) := by
  have hη : 0 < η := hα.trans hαη
  let g : ℝ → ℝ := fun R => (B - Real.log α) * ((R + 2 * η) / R) +
    (-Real.log (η / α) + 4 * η) *
      ((γ.count (Icc (-(R + η)) (R + η)) : ℝ) / (2 * R)) + Real.log η
  have hg : Tendsto g atTop (𝓝 (B + 4 * η)) := by
    have ht := (((tendsto_shift_ratio (2 * η)).const_mul (B - Real.log α)).add
      ((tendsto_shifted_count_density hγ η).const_mul (-Real.log (η / α) + 4 * η))).add_const
        (Real.log η)
    convert ht using 1
    rw [Real.log_div hη.ne' hα.ne']
    congr 1
    ring
  have hshift : Tendsto (fun R : ℝ => R + 2 * η) atTop atTop :=
    tendsto_atTop_add_const_right _ (2 * η) tendsto_id
  have hmajor : ∀ᶠ R : ℝ in atTop, stripEnergy γ E η R ≤ (g R : EReal) := by
    filter_upwards [hshift.eventually (eventually_lt_of_limsup_lt hB),
      eventually_gt_atTop (0 : ℝ)] with R hRB hR
    exact raw_comparison_normalized_le hR hη hraw hRB
  have hcoe : Tendsto (fun R => (g R : EReal)) atTop (𝓝 ((B + 4 * η : ℝ) : EReal)) :=
    EReal.tendsto_coe.mpr hg
  exact (limsup_le_limsup hmajor).trans_eq hcoe.limsup_eq

/-- The finite raw strip estimate, density one, and the exact strip normalization
give the fixed-cutoff comparison with error `4η`. -/
theorem cutoffEnergy_le_add_of_raw_truncation_comparison {γ : Configuration} {E : Plane → Plane}
    {α η : ℝ} (hα : 0 < α) (hαη : α < η)
    (hA : cutoffEnergy γ E α < ⊤)
    (hγ : Tendsto (symmetricCountDensity γ) atTop (𝓝 1))
    (hraw : RawTruncationComparison γ E α η) :
    cutoffEnergy γ E η ≤ cutoffEnergy γ E α + ((4 * η : ℝ) : EReal) := by
  have hbot : cutoffEnergy γ E α ≠ ⊥ :=
    ne_of_gt ((EReal.bot_lt_coe (Real.log α)).trans_le (log_le_cutoffEnergy γ E α))
  have hcoe : (((cutoffEnergy γ E α).toReal : ℝ) : EReal) = cutoffEnergy γ E α :=
    EReal.coe_toReal hA.ne hbot
  apply EReal.le_of_forall_lt_iff_le.mp
  intro z hz
  have hz' : (cutoffEnergy γ E α).toReal + 4 * η < z := by
    rw [← hcoe, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hz
    exact hz
  have hB : cutoffEnergy γ E α < ((z - 4 * η : ℝ) : EReal) := by
    rw [← hcoe, EReal.coe_lt_coe_iff]
    linarith
  have hbound := cutoffEnergy_le_real_add_of_raw_comparison hα hαη hγ hraw hB
  simpa only [sub_add_cancel] using hbound

/-- On the source cutoff range, the stronger linear error implies the requested
square-root error with the same universal coefficient. -/
theorem cutoffEnergy_le_sqrt_add_of_raw_truncation_comparison
    {γ : Configuration} {E : Plane → Plane} {α η : ℝ}
    (hα : 0 < α) (hαη : α < η) (hη1 : η < 1)
    (hA : cutoffEnergy γ E α < ⊤)
    (hγ : Tendsto (symmetricCountDensity γ) atTop (𝓝 1))
    (hraw : RawTruncationComparison γ E α η) :
    cutoffEnergy γ E η ≤ cutoffEnergy γ E α + ((4 * Real.sqrt η : ℝ) : EReal) := by
  have hη : 0 < η := hα.trans hαη
  have hsqrt : η ≤ Real.sqrt η := by
    have hs := Real.sq_sqrt hη.le
    have hp := Real.sqrt_nonneg η
    nlinarith
  apply (cutoffEnergy_le_add_of_raw_truncation_comparison hα hαη hA hγ hraw).trans
  exact add_le_add le_rfl (EReal.coe_le_coe_iff.mpr (by linarith))

end
end SineBetaDLR

end
