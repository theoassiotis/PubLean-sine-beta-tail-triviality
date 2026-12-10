module

public import SineBetaMom.DiracResolventKernel

@[expose] public section

open Filter MeasureTheory Set
open scoped Matrix.Norms.Frobenius

namespace SineBetaMom

noncomputable def staircaseDiracEnvelope (a b : ℝ) : ℝ × ℝ → ℝ :=
  diracPowerEnvelope (min 0 (a+max 0 b)) (min 0 b)

/-- An integrable majorant for the square of the inverse Dirac kernel. -/
noncomputable def diracResolventKernelSquareBound (c₁ c₂ c₃ κ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (κ ^ 4 * staircaseDiracEnvelope (-c₂) (2*c₃-c₂) p +
    κ ^ 2 * staircaseDiracEnvelope (-c₂) c₁ p) / 4

/-- An integrable majorant for the integral trace integrand. -/
noncomputable def diracTraceAbsBound (c₂ c₃ κ t : ℝ) : ℝ :=
  (κ^2/2) * (1-t) ^ min 0 (c₃-c₂)

theorem integrable_diracResolventKernelSquareBound {c₁ c₂ c₃ κ : ℝ}
    (hc₁ : -1 < c₁) (hc₃ : 0 < c₃) (h13 : c₁ > c₂ - 2) (h23 : c₃ > c₂ - 1) :
    Integrable (diracResolventKernelSquareBound c₁ c₂ c₃ κ) (diracTimeVolume.prod diracTimeVolume) := by
  have h₁ : Integrable (staircaseDiracEnvelope (-c₂) (2*c₃-c₂)) (diracTimeVolume.prod diracTimeVolume) := by
    apply integrable_diracPowerEnvelope_clipped
    · rcases le_total c₂ 1 with h | h <;> linarith
    · linarith
  have h₂ : Integrable (staircaseDiracEnvelope (-c₂) c₁) (diracTimeVolume.prod diracTimeVolume) :=
    integrable_diracPowerEnvelope_clipped hc₁ (by linarith)
  change Integrable (fun p => (κ^4 * staircaseDiracEnvelope (-c₂) (2*c₃-c₂) p +
    κ^2 * staircaseDiracEnvelope (-c₂) c₁ p) / 4) _
  exact ((h₁.const_mul (κ^4)).add (h₂.const_mul (κ^2))).div_const 4

theorem integrable_diracTraceAbsBound {c₂ c₃ κ : ℝ} (h23 : c₃ > c₂ - 1) :
    Integrable (diracTraceAbsBound c₂ c₃ κ) diracTimeVolume :=
  (integrableOn_one_sub_rpow (b := min 0 (c₃-c₂)) (s := 0)
    (lt_min (by norm_num) (by linarith)) zero_le_one).const_mul (κ^2/2)

private theorem DiracPathBounds.inv_height_le {P : DiracPath} {N : ℕ} {c₁ c₂ c₃ κ t : ℝ}
    (h : DiracPathBounds P N c₁ c₂ c₃ κ) (hκ : 0 < κ) (ht : t ∈ Ico (0 : ℝ) 1) :
    (P.y t)⁻¹ ≤ κ * diracStepRadius N t ^ (-c₂) := by
  have hR := (diracStepRadius_bounds N ht).1.trans_le (diracStepRadius_bounds N ht).2.1
  have hL : 0 < κ⁻¹ * diracStepRadius N t ^ c₂ := mul_pos (inv_pos.mpr hκ) (Real.rpow_pos_of_pos hR _)
  have hI := inv_anti₀ hL (h.lower t ht)
  simpa only [mul_inv_rev, inv_inv, Real.rpow_neg hR.le, mul_comm] using hI

private theorem diracStep_exp_transfer {N : ℕ} {t e : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    diracStepRadius N t ^ e ≤ (1-t) ^ min 0 e := by
  obtain ⟨htPos, hRLower, hRUpper⟩ := diracStepRadius_bounds N ht
  rcases le_total e 0 with he | he
  · rw [min_eq_right he]
    exact Real.rpow_le_rpow_of_nonpos htPos hRLower he
  · rw [min_eq_left he, Real.rpow_zero]
    exact Real.rpow_le_one (htPos.le.trans hRLower) hRUpper he

theorem abs_diracTraceIntegrand_le {P : DiracPath} {N : ℕ} {c₁ c₂ c₃ κ t : ℝ}
    (h : DiracPathBounds P N c₁ c₂ c₃ κ) (hκ : 0 < κ) (ht : t ∈ Ico (0 : ℝ) 1) :
    |diracTraceIntegrand P t| ≤ diracTraceAbsBound c₂ c₃ κ t := by
  let R := diracStepRadius N t
  have hR : 0 < R := (diracStepRadius_bounds N ht).1.trans_le (diracStepRadius_bounds N ht).2.1
  have hY := h.height_pos hκ ht
  rw [diracTraceIntegrand, abs_div, abs_sub_comm, abs_of_pos (by positivity : 0 < 2 * P.y t)]
  calc
    _ = |P.endpoint - P.x t| * (P.y t)⁻¹ / 2 := by ring
    _ ≤ (κ * R ^ c₃) * (κ * R ^ (-c₂)) / 2 := by
      gcongr
      · exact h.right t ht
      · exact h.inv_height_le hκ ht
    _ = (κ^2/2) * R ^ (c₃-c₂) := by
      rw [sub_eq_add_neg, Real.rpow_add hR]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (diracStep_exp_transfer ht) (by positivity)

private theorem norm_diracResolventKernel_sq_le_of_le
    {P : DiracPath} {N : ℕ} {c₁ c₂ c₃ κ s t : ℝ}
    (h : DiracPathBounds P N c₁ c₂ c₃ κ) (hκ : 0 < κ)
    (hs : s ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1) (hst : s ≤ t) :
    ‖diracResolventKernel P (s,t)‖^2 ≤ diracResolventKernelSquareBound c₁ c₂ c₃ κ (s,t) := by
  let A := diracStepRadius N s
  let B := diracStepRadius N t
  obtain ⟨hsPos, hsR, hA₁⟩ := diracStepRadius_bounds N hs
  obtain ⟨htPos, htR, _⟩ := diracStepRadius_bounds N ht
  have hA : 0 < A := hsPos.trans_le hsR
  have hB : 0 < B := htPos.trans_le htR
  have hOrd : B ≤ A := antitone_diracStepRadius N hst
  have hYS := h.height_pos hκ hs
  have hYT := h.height_pos hκ ht
  have hXSq : |P.endpoint - P.x t|^2 ≤ κ^2 * B ^ (2*c₃) := by
    have hP := pow_le_pow_left₀ (abs_nonneg _) (h.right t ht) 2
    rw [mul_pow, ← Real.rpow_mul_natCast hB.le, Nat.cast_ofNat, mul_comm c₃ (2:ℝ)] at hP
    exact hP
  have hOne :
      |P.endpoint - P.x t|^2 / (P.y s * P.y t) ≤
        κ^4 * (A ^ (-c₂) * B ^ (2*c₃-c₂)) := by
    rw [div_eq_mul_inv, mul_inv_rev, mul_comm (P.y t)⁻¹ (P.y s)⁻¹]
    calc
      _ ≤ (κ^2 * B ^ (2*c₃)) * ((κ * A ^ (-c₂)) * (κ * B ^ (-c₂))) := by
        gcongr
        · exact h.inv_height_le hκ hs
        · exact h.inv_height_le hκ ht
      _ = _ := by
        rw [sub_eq_add_neg, Real.rpow_add hB]
        ring
  have hTwo : P.y t / P.y s ≤ κ^2 * (A ^ (-c₂) * B ^ c₁) := by
    rw [div_eq_mul_inv]
    calc
      _ ≤ (κ * B ^ c₁) * (κ * A ^ (-c₂)) :=
        mul_le_mul (h.upper t ht) (h.inv_height_le hκ hs) (inv_nonneg.mpr hYS.le)
          (mul_nonneg hκ.le (Real.rpow_nonneg hB.le _))
      _ = _ := by ring
  rw [norm_diracResolventKernel_sq P (s,t) hYS hYT, diracResolventKernelSquareBound]
  simp only [min_eq_left hst, max_eq_right hst]
  gcongr
  · exact hOne.trans (mul_le_mul_of_nonneg_left
      (staircasePower_le_diracPowerEnvelope hs ht hst hsR htR hA₁ hOrd) (by positivity))
  · exact hTwo.trans (mul_le_mul_of_nonneg_left
      (staircasePower_le_diracPowerEnvelope hs ht hst hsR htR hA₁ hOrd) (by positivity))

theorem norm_diracResolventKernel_sq_le {P : DiracPath} {N : ℕ} {c₁ c₂ c₃ κ : ℝ}
    (h : DiracPathBounds P N c₁ c₂ c₃ κ) (hκ : 0 < κ) {p : ℝ × ℝ}
    (hs : p.1 ∈ Ico (0 : ℝ) 1) (ht : p.2 ∈ Ico (0 : ℝ) 1) :
    ‖diracResolventKernel P p‖^2 ≤ diracResolventKernelSquareBound c₁ c₂ c₃ κ p := by
  rcases p with ⟨s,t⟩
  rcases le_total s t with hst | hts
  · exact norm_diracResolventKernel_sq_le_of_le h hκ hs ht hst
  · have hOther := norm_diracResolventKernel_sq_le_of_le h hκ ht hs hts
    rw [norm_diracResolventKernel_sq P (s,t) (h.height_pos hκ hs) (h.height_pos hκ ht)]
    rw [norm_diracResolventKernel_sq P (t,s) (h.height_pos hκ ht) (h.height_pos hκ hs)] at hOther
    simpa only [diracResolventKernelSquareBound, staircaseDiracEnvelope, diracPowerEnvelope,
      min_comm t s, max_comm t s] using hOther

end SineBetaMom

end
