module

public import SineBetaMom.DiracPowerEnvelope
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Algebra.Order.Field

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace SineBetaMom

/-- Remaining time at the left endpoint of the finite mesh cell. Rank zero
denotes the identity time chart in the deterministic estimates. -/
noncomputable def diracStepRadius (N : ℕ) (t : ℝ) : ℝ :=
  if N = 0 then 1 - t else 1 - (⌊(N : ℝ) * t⌋ : ℤ) / (N : ℝ)

theorem diracStepRadius_bounds (N : ℕ) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    0 < 1 - t ∧ 1 - t ≤ diracStepRadius N t ∧ diracStepRadius N t ≤ 1 := by
  refine ⟨sub_pos.mpr ht.2, ?_⟩
  by_cases hN : N = 0
  · simp [diracStepRadius, hN, ht.1]
  · have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have hFloor₁ : (⌊(N : ℝ) * t⌋ : ℝ) ≤ (N : ℝ) * t := Int.floor_le _
    have hFloor₂ : (0 : ℤ) ≤ ⌊(N : ℝ) * t⌋ := Int.floor_nonneg.mpr (mul_nonneg hN'.le ht.1)
    have hh₁ : ((⌊(N : ℝ) * t⌋ : ℤ) : ℝ) / N ≤ t := by
      exact (div_le_iff₀ hN').mpr (by simpa only [mul_comm t (N : ℝ)] using hFloor₁)
    have hh₂ : (0 : ℝ) ≤ ((⌊(N : ℝ) * t⌋ : ℤ) : ℝ) / N :=
      div_nonneg (by exact_mod_cast hFloor₂) hN'.le
    simp only [diracStepRadius, ite_eq_right hN]
    exact ⟨by linarith, by linarith⟩

theorem antitone_diracStepRadius (N : ℕ) : Antitone (diracStepRadius N) := by
  intro s t hst
  by_cases hN : N = 0
  · simp only [diracStepRadius, ite_eq_left hN]
    linarith
  · have hi : ⌊(N : ℝ) * s⌋ ≤ ⌊(N : ℝ) * t⌋ :=
      Int.floor_mono (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg N))
    have hd : ((⌊(N : ℝ) * s⌋ : ℤ) : ℝ) / N ≤ ((⌊(N : ℝ) * t⌋ : ℤ) : ℝ) / N :=
      div_le_div_of_nonneg_right (by exact_mod_cast hi) (Nat.cast_nonneg N)
    simp only [diracStepRadius, ite_eq_right hN]
    linarith

theorem tendsto_diracStepRadius {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    Tendsto (fun N => diracStepRadius N t) atTop (𝓝 (1-t)) := by
  have hA : ∀ N : ℕ, 1 - t ≤ diracStepRadius N t := fun N => (diracStepRadius_bounds N ht).2.1
  have hB : ∀ᶠ N : ℕ in atTop, diracStepRadius N t ≤ (1-t) + 1/(N : ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hFloor : (N : ℝ) * t < (⌊(N : ℝ) * t⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hi : t < ((⌊(N : ℝ) * t⌋ : ℤ) : ℝ) / N + 1/N := by
      rw [← add_div]
      exact (lt_div_iff₀ hN').mpr (by rwa [mul_comm])
    simp only [diracStepRadius, ite_eq_right hN.ne']
    linarith
  have hInv : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hC : Tendsto (fun N : ℕ => (1 - t) + 1 / (N : ℝ)) atTop (𝓝 (1-t)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hInv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC
    (Filter.Eventually.of_forall hA) hB

private theorem clippedStepPower {r R : ℝ} (hr : 0 < r) (hle : r ≤ R) (hR : R ≤ 1)
    (p : ℝ) : R ^ p ≤ r ^ min 0 p := by
  rcases le_total p 0 with hp | hp
  · rw [min_eq_right hp]
    exact Real.rpow_le_rpow_of_nonpos hr hle hp
  · rw [min_eq_left hp, Real.rpow_zero]
    exact Real.rpow_le_one (hr.le.trans hle) hR hp

/-- Transfer a triangular product in decreasing staircase radii to a continuous
power envelope. A positive exponent at the later time can be combined with
the earlier factor using the ordering of the two radii. -/
theorem staircasePower_le_diracPowerEnvelope {a b s t Rₛ Rₜ : ℝ}
    (hs : s ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1) (hst : s ≤ t)
    (hsR : 1-s ≤ Rₛ) (htR : 1-t ≤ Rₜ) (hSR : Rₛ ≤ 1)
    (hOrd : Rₜ ≤ Rₛ) :
    Rₛ^a * Rₜ^b ≤ diracPowerEnvelope (min 0 (a + max 0 b)) (min 0 b) (s,t) := by
  have hs' : 0 < 1-s := sub_pos.mpr hs.2
  have ht' : 0 < 1-t := sub_pos.mpr ht.2
  have hSp : 0 < Rₛ := hs'.trans_le hsR
  have hTp : 0 < Rₜ := ht'.trans_le htR
  unfold diracPowerEnvelope
  simp only [min_eq_left hst, max_eq_right hst]
  rcases le_total 0 b with h | h
  · rw [max_eq_right h, min_eq_left h, Real.rpow_zero, mul_one]
    calc
      _ ≤ Rₛ^a * Rₛ^b := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hTp.le hOrd h) (Real.rpow_nonneg hSp.le _)
      _ = Rₛ ^ (a+b) := (Real.rpow_add hSp a b).symm
      _ ≤ _ := clippedStepPower hs' hsR hSR (a+b)
  · rw [max_eq_left h, add_zero, min_eq_right h]
    exact mul_le_mul (clippedStepPower hs' hsR hSR a)
      (Real.rpow_le_rpow_of_nonpos ht' htR h) (Real.rpow_nonneg hTp.le _)
      (Real.rpow_nonneg hs'.le _)

/-- Strong enough for both terms of the squared resolvent majorant. -/
theorem integrable_diracPowerEnvelope_clipped {a b : ℝ}
    (hb : -1 < b) (hab : -2 < a+b) :
    Integrable (diracPowerEnvelope (min 0 (a+max 0 b)) (min 0 b))
      (diracTimeVolume.prod diracTimeVolume) := by
  apply integrable_diracPowerEnvelope
  · exact lt_min (by norm_num) hb
  · rcases le_total 0 b with h | h
    · rw [max_eq_right h, min_eq_left h, add_zero]
      exact lt_min (by norm_num) hab
    · rw [max_eq_left h, add_zero, min_eq_right h]
      rcases le_total 0 a with ha | ha
      · rw [min_eq_left ha, zero_add]
        linarith
      · rwa [min_eq_right ha]

end SineBetaMom

end
