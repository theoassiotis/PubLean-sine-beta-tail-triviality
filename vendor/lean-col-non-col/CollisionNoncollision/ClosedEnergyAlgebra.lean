module

public import CollisionNoncollision.CoreEnergyAlgebra

/-! Uniqueness of finite closed-energy witnesses under the explicitly supplied
closability assumption. No external sector closability result is asserted. -/

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory Filter Set Finset
open scoped Classical ENNReal Topology

noncomputable section

private theorem real_young_sq (a b t : ℝ) (ht : 0 < t) :
    (a + b) ^ 2 ≤ (1 + t) * a ^ 2 + (1 + 1 / t) * b ^ 2 := by
  have heq : t * ((1 + t) * a ^ 2 + (1 + 1 / t) * b ^ 2 - (a + b) ^ 2) = (t * a - b) ^ 2 := by
    field_simp
    ring
  nlinarith [sq_nonneg (t * a - b)]

/-- Weighted Young estimate on the actual finite-window derivatives. -/
theorem windowSquare_add_young {f g : Configuration → ℝ} (hf : IsLocalSmooth f)
    (hg : IsLocalSmooth g) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (θ : Configuration) :
    windowSquare r (f + g) θ ≤ ENNReal.ofReal (1 + t) * windowSquare r f θ +
      ENNReal.ofReal (1 + 1 / t) * windowSquare r g θ := by
  let x := windowCoordinates r θ
  let D := fun (h : Configuration → ℝ) (i : Fin (θ.count (window r))) =>
    fderiv ℝ (sectorRep r θ h) x (Pi.single i 1)
  have hx := (windowCoordinates_spec r θ).2
  have hd (i) : D (f + g) i = D f i + D g i := by
    dsimp only [D]
    rw [sectorRep_add, fderiv_add (differentiableAt_sectorRep hf hr θ hx)
      (differentiableAt_sectorRep hg hr θ hx), add_apply]
  change ENNReal.ofReal (1 / 2 * ∑ i, (D (f + g) i) ^ 2) ≤
    ENNReal.ofReal (1 + t) * ENNReal.ofReal (1 / 2 * ∑ i, (D f i) ^ 2) +
      ENNReal.ofReal (1 + 1 / t) * ENNReal.ofReal (1 / 2 * ∑ i, (D g i) ^ 2)
  simp_rw [hd]
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 + t),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 + 1 / t),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hs : (∑ i, (D f i + D g i) ^ 2) ≤
      (1 + t) * (∑ i, (D f i) ^ 2) + (1 + 1 / t) * ∑ i, (D g i) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => real_young_sq (D f i) (D g i) t ht
  nlinarith only [hs]

/-- Young estimate for the intrinsic square field. -/
theorem squareField_add_young {f g : Configuration → ℝ} (hf : IsLocalSmooth f)
    (hg : IsLocalSmooth g) {t : ℝ} (ht : 0 < t) (θ : Configuration) :
    squareField (f + g) θ ≤ ENNReal.ofReal (1 + t) * squareField f θ +
      ENNReal.ofReal (1 + 1 / t) * squareField g θ := by
  apply iSup_le
  intro n
  exact (windowSquare_add_young hf hg (by positivity : 0 < (n : ℝ) + 1) ht θ).trans
    (add_le_add (mul_le_mul' le_rfl (le_iSup (fun m : ℕ => windowSquare ((m : ℝ) + 1) f θ) n))
      (mul_le_mul' le_rfl (le_iSup (fun m : ℕ => windowSquare ((m : ℝ) + 1) g θ) n)))

/-- The weighted estimate that makes finite energy limits unique. -/
theorem preEnergy_add_young (μ : Law) {f g : Configuration → ℝ} (hf : IsLocalSmooth f)
    (hg : IsLocalSmooth g) {t : ℝ} (ht : 0 < t) :
    preEnergy μ (f + g) ≤ ENNReal.ofReal (1 + t) * preEnergy μ f +
      ENNReal.ofReal (1 + 1 / t) * preEnergy μ g := by
  calc
    _ ≤ ∫⁻ θ, ENNReal.ofReal (1 + t) * squareField f θ +
        ENNReal.ofReal (1 + 1 / t) * squareField g θ ∂(μ : Measure Configuration) :=
      lintegral_mono (squareField_add_young hf hg ht)
    _ = _ := by
      rw [lintegral_add_left
        (show Measurable (fun θ => ENNReal.ofReal (1 + t) * squareField f θ) from
          measurable_const.mul (measurable_squareField hf)),
        lintegral_const_mul _ (measurable_squareField hf),
        lintegral_const_mul _ (measurable_squareField hg)]
      rfl

private theorem eLpNorm_two_sq {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {f : X → ℝ} (hf : AEStronglyMeasurable f ν) :
    (eLpNorm f 2 ν) ^ (2 : ℕ) = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℕ) ∂ν := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal)) (by norm_num) hf
  convert h using 1 <;> norm_num

private theorem enorm_sub_sq_le (a b c : ℝ) :
    ‖a - b‖ₑ ^ (2 : ℕ) ≤ 2 * ‖a - c‖ₑ ^ (2 : ℕ) + 2 * ‖b - c‖ₑ ^ (2 : ℕ) := by
  simp only [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [← ENNReal.ofReal_ofNat (n := 2),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [sq_nonneg (a + b - 2 * c)]

/-- Squared `L²` differences from a common limit control the difference sequence. -/
theorem l2DistanceSq_sub_zero_le (μ : Law) {f g h : Configuration → ℝ}
    (hf : AEStronglyMeasurable f (μ : Measure Configuration))
    (hg : AEStronglyMeasurable g (μ : Measure Configuration))
    (hh : AEStronglyMeasurable h (μ : Measure Configuration)) :
    l2DistanceSq μ (f - g) 0 ≤ 2 * l2DistanceSq μ f h + 2 * l2DistanceSq μ g h := by
  have hfhm := hf.sub hh
  have hghm := hg.sub hh
  have hfgm := hf.sub hg
  change (eLpNorm (fun θ => (f θ - g θ) - 0) 2 (μ : Measure Configuration)) ^ (2 : ℕ) ≤ _
  simp only [sub_zero]
  rw [eLpNorm_two_sq (f := fun θ => f θ - g θ) hfgm]
  have hfg : (∫⁻ θ, ‖f θ - g θ‖ₑ ^ (2 : ℕ) ∂(μ : Measure Configuration)) ≤
      ∫⁻ θ, 2 * ‖f θ - h θ‖ₑ ^ (2 : ℕ) + 2 * ‖g θ - h θ‖ₑ ^ (2 : ℕ) ∂(μ : Measure Configuration) :=
    lintegral_mono (fun θ => enorm_sub_sq_le (f θ) (g θ) (h θ))
  refine hfg.trans_eq ?_
  rw [lintegral_add_left'
      (show AEMeasurable (fun θ => (2 : ℝ≥0∞) * ‖f θ - h θ‖ₑ ^ (2 : ℕ)) (μ : Measure Configuration) from
        aemeasurable_const.mul (hfhm.aemeasurable.enorm.pow_const 2)),
    lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤),
    lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)]
  rw [l2DistanceSq, l2DistanceSq, eLpNorm_two_sq (f := fun θ => f θ - h θ) hfhm,
    eLpNorm_two_sq (f := fun θ => g θ - h θ) hghm]

/-- Difference of two core sequences, with the actual core closure proof. -/
def coreDifference (μ : Law) (u v : ℕ → Core μ) : ℕ → Core μ :=
  fun n => ⟨(u n).val - (v n).val, (u n).property.sub (v n).property⟩

/-- Energy-Cauchy sequences are closed under taking their pointwise difference. -/
theorem EnergyCauchy.sub {μ : Law} {u v : ℕ → Core μ}
    (hu : EnergyCauchy μ u) (hv : EnergyCauchy μ v) : EnergyCauchy μ (coreDifference μ u v) := by
  intro ε hε
  have hδ : 0 < ε / 4 := ENNReal.div_pos_iff.mpr ⟨hε.ne', by norm_num⟩
  obtain ⟨Nu, hNu⟩ := hu (ε / 4) hδ
  obtain ⟨Nv, hNv⟩ := hv (ε / 4) hδ
  refine ⟨max Nu Nv, fun m n hm hn => ?_⟩
  have hum := hNu m n ((le_max_left _ _).trans hm) ((le_max_left _ _).trans hn)
  have hvm := hNv m n ((le_max_right _ _).trans hm) ((le_max_right _ _).trans hn)
  have h1 := ENNReal.mul_lt_mul_left (a := (2 : ℝ≥0∞)) (by norm_num) (by norm_num) hum
  have h2 := ENNReal.mul_lt_mul_left (a := (2 : ℝ≥0∞)) (by norm_num) (by norm_num) hvm
  have heq : ((coreDifference μ u v m).val - (coreDifference μ u v n).val) =
      ((u m).val - (u n).val) - ((v m).val - (v n).val) := by funext θ; dsimp [coreDifference]; ring
  change preEnergy μ ((coreDifference μ u v m).val - (coreDifference μ u v n).val) < ε
  rw [heq]
  refine (preEnergy_sub_le μ ((u m).property.1.sub (u n).property.1)
    ((v m).property.1.sub (v n).property.1)).trans_lt ?_
  have hh := ENNReal.add_lt_add h1 h2
  have halg : (ε / 4) * 2 + (ε / 4) * 2 = ε := by
    rw [← mul_add]
    norm_num only [show (2 : ℝ≥0∞) + 2 = 4 by norm_num]
    rw [mul_comm, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  rw [halg] at hh
  have hhu : (fun θ => (u m).val θ - (u n).val θ) = ((u m).val - (u n).val) := rfl
  have hhv : (fun θ => (v m).val θ - (v n).val θ) = ((v m).val - (v n).val) := rfl
  rw [hhu, hhv] at hh
  simpa only [mul_comm] using hh

/-- Two approximants of the same `L²` function have an `L²`-null difference. -/
theorem ApproximatesL2.coreDifference_zero {μ : Law} {u v : ℕ → Core μ}
    {f : Configuration → ℝ} (hf : MemLp f 2 (μ : Measure Configuration))
    (hu : ApproximatesL2 μ u f) (hv : ApproximatesL2 μ v f) :
    ApproximatesL2 μ (coreDifference μ u v) 0 := by
  have h1 := ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞)) hu (Or.inr (by norm_num))
  have h2 := ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞)) hv (Or.inr (by norm_num))
  have ht : Tendsto (fun j => 2 * l2DistanceSq μ (u j).val f + 2 * l2DistanceSq μ (v j).val f)
      atTop (𝓝 0) := by simpa only [mul_zero, zero_add] using h1.add h2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun _ => bot_le
  · apply Eventually.of_forall
    intro j
    exact l2DistanceSq_sub_zero_le μ
      (measurable_of_isLocal (u j).property.1.1).aestronglyMeasurable
      (measurable_of_isLocal (v j).property.1.1).aestronglyMeasurable hf.aestronglyMeasurable

/-- A difference of two energy approximants for the same function is
energy-null under the explicitly supplied closability hypothesis. -/
theorem preEnergy_coreDifference_tendsto_zero {μ : Law} (hclos : Closable μ)
    {u v : ℕ → Core μ} {f : Configuration → ℝ} (hf : MemLp f 2 (μ : Measure Configuration))
    (hu : ApproximatesL2 μ u f) (hv : ApproximatesL2 μ v f)
    (huc : EnergyCauchy μ u) (hvc : EnergyCauchy μ v) :
    Tendsto (fun j => preEnergy μ ((u j).val - (v j).val)) atTop (𝓝 0) := by
  exact hclos (coreDifference μ u v) (hu.coreDifference_zero hf hv) (huc.sub hvc)

private theorem energy_limit_le {μ : Law} {u v : ℕ → Core μ} {e₁ e₂ : ℝ≥0∞}
    (hu : Tendsto (fun j => preEnergy μ (u j).val) atTop (𝓝 e₁))
    (hv : Tendsto (fun j => preEnergy μ (v j).val) atTop (𝓝 e₂))
    (hd : Tendsto (fun j => preEnergy μ ((u j).val - (v j).val)) atTop (𝓝 0)) : e₁ ≤ e₂ := by
  have hbound (t : ℝ) (ht : 0 < t) : e₁ ≤ ENNReal.ofReal (1 + t) * e₂ := by
    have h1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (1 + t)) hv
      (Or.inr ENNReal.ofReal_ne_top)
    have h2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (1 + 1 / t)) hd
      (Or.inr ENNReal.ofReal_ne_top)
    have hlim : Tendsto (fun j => ENNReal.ofReal (1 + t) * preEnergy μ (v j).val +
        ENNReal.ofReal (1 + 1 / t) * preEnergy μ ((u j).val - (v j).val))
        atTop (𝓝 (ENNReal.ofReal (1 + t) * e₂)) := by
      simpa only [mul_zero, add_zero] using h1.add h2
    apply le_of_tendsto_of_tendsto hu hlim
    apply Eventually.of_forall
    intro j
    have hh := preEnergy_add_young μ (v j).property.1 ((u j).property.1.sub (v j).property.1) ht
    have heq : (v j).val + ((u j).val - (v j).val) = (u j).val := by funext θ; simp
    rwa [heq] at hh
  have ht : Tendsto (fun t : ℝ => ENNReal.ofReal (1 + t)) (𝓝[>] 0) (𝓝 1) := by
    have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hc : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 1) := tendsto_const_nhds
    simpa using ENNReal.tendsto_ofReal (hc.add hi)
  have hm := ENNReal.Tendsto.mul_const (b := e₂) ht (Or.inl (by norm_num : (1 : ℝ≥0∞) ≠ 0))
  simp only [one_mul] at hm
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hm
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact hbound t ht

/-- The finite energy assigned by an approximating core sequence is unique
when the actual pre-form is closable. -/
theorem HasClosedEnergy.unique {μ : Law} (hclos : Closable μ)
    {f : Configuration → ℝ} {e₁ e₂ : ℝ≥0∞}
    (h₁ : HasClosedEnergy μ f e₁) (h₂ : HasClosedEnergy μ f e₂) : e₁ = e₂ := by
  obtain ⟨u, hu, huc, hue⟩ := h₁.2.2
  obtain ⟨v, hv, hvc, hve⟩ := h₂.2.2
  have hd := preEnergy_coreDifference_tendsto_zero hclos h₁.1 hu hv huc hvc
  have hds : Tendsto (fun j => preEnergy μ ((v j).val - (u j).val)) atTop (𝓝 0) := by
    have heq : (fun j => preEnergy μ ((v j).val - (u j).val)) =
        (fun j => preEnergy μ ((u j).val - (v j).val)) := by
      funext j
      rw [show (v j).val - (u j).val = -((u j).val - (v j).val) by funext θ; simp, preEnergy_neg]
    rw [heq]
    exact hd
  exact le_antisymm (energy_limit_le hue hve hd) (energy_limit_le hve hue hds)

/-- The infimum definition of `closedEnergy` recovers any supplied witness
once closability supplies uniqueness. -/
theorem closedEnergy_eq_of_hasClosedEnergy {μ : Law} (hclos : Closable μ)
    {f : Configuration → ℝ} {e : ℝ≥0∞} (he : HasClosedEnergy μ f e) : closedEnergy μ f = e := by
  apply le_antisymm
  · exact iInf_le_of_le ⟨e, he⟩ le_rfl
  · apply le_iInf
    intro e'
    exact (he.unique hclos e'.property).le

end
end CollisionNoncollision
