module

public import SineBetaDLR.HuaPickrellCayleyFinite
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open Filter Set Topology
open scoped BigOperators

namespace SineBetaDLR

noncomputable section

/-- The scaled inverse Cayley image of an already normalized rank-`N` row
coordinate. A raw zero receives the left endpoint of the angular cut. -/
def huaPickrellScaledCayley (N : ℕ) (u : ℝ) : ℝ :=
  if u = 0 then -(N : ℝ) / 2 else (N : ℝ) / Real.pi * Real.arctan (((N : ℝ) * u)⁻¹)

theorem huaPickrellScaledCayley_div_eq {N : ℕ} (hN : 0 < N) {x : ℝ} (hx : x ≠ 0) :
    huaPickrellScaledCayley N (x / (N : ℝ)) =
      (N : ℝ) / (2 * Real.pi) * (2 * Real.arctan x⁻¹) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [huaPickrellScaledCayley, ite_eq_right (div_ne_zero hx hN'),
    show (N : ℝ) * (x / (N : ℝ)) = x by field_simp]
  ring

theorem huaPickrellScaledCayley_div_eq_principal {N : ℕ} (hN : 0 < N) (x : ℝ) :
    huaPickrellScaledCayley N (x / (N : ℝ)) =
      (N : ℝ) / (2 * Real.pi) * huaPickrellPrincipalCayleyAngle x := by
  by_cases hx : x = 0
  · subst x
    simp only [zero_div, huaPickrellScaledCayley, huaPickrellPrincipalCayleyAngle, ite_true]
    field_simp [Real.pi_ne_zero]
  rw [huaPickrellScaledCayley_div_eq hN hx, huaPickrellPrincipalCayleyAngle, ite_eq_right hx,
    huaPickrellCayleyAngle]

/-- Pull back a compact test from the circular scaling to the O–V boundary.
The test vanishes around the deleted point zero. -/
def huaPickrellReciprocalTest (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  if u = 0 then 0 else f ((Real.pi * u)⁻¹)

private theorem arctan_dslope_zero : dslope Real.arctan 0 0 = 1 := by
  rw [dslope_same, (Real.hasDerivAt_arctan 0).deriv]
  norm_num

private theorem arctan_eq_mul_dslope (x : ℝ) :
    Real.arctan x = x * dslope Real.arctan 0 x := by
  simpa using (sub_smul_dslope Real.arctan 0 x).symm

private theorem huaPickrellScaledCayley_eq_dslope {N : ℕ} (hN : 0 < N) {u : ℝ} (hu : u ≠ 0) :
    huaPickrellScaledCayley N u =
      (Real.pi * u)⁻¹ * dslope Real.arctan 0 (((N : ℝ) * u)⁻¹) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [huaPickrellScaledCayley, ite_eq_right hu, arctan_eq_mul_dslope (((N : ℝ) * u)⁻¹)]
  field_simp [Real.pi_ne_zero, hu, hN']

private theorem eventually_scaledCayley_close {ε : ℝ} (hε : 0 < ε) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ N : ℕ in atTop, ∀ u : ℝ, ε ≤ |u| →
      |huaPickrellScaledCayley N u - (Real.pi * u)⁻¹| < d := by
  have hpε : 0 < Real.pi * ε := mul_pos Real.pi_pos hε
  have hcont : ContinuousAt (dslope Real.arctan 0) 0 :=
    continuousAt_dslope_same.mpr (Real.hasDerivAt_arctan 0).differentiableAt
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hcont (d * (Real.pi * ε)) (mul_pos hd hpε)
  obtain ⟨n, hn⟩ := exists_nat_gt (δ⁻¹ / ε)
  filter_upwards [eventually_ge_atTop (max n 1)] with N hN u hu
  have hN₀ : 0 < N := (le_max_right n 1).trans hN
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN₀
  have hu₀ : 0 < |u| := hε.trans_le hu
  have hne : u ≠ 0 := abs_pos.mp hu₀
  have hlarge : δ⁻¹ < (N : ℝ) * |u| := calc
    _ < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn
    _ ≤ _ := mul_le_mul (Nat.cast_le.mpr ((le_max_left n 1).trans hN)) hu hε.le hN'.le
  have ht : |((N : ℝ) * u)⁻¹| < δ := by
    rw [abs_inv, abs_mul, abs_of_pos hN']
    exact (inv_lt_comm₀ (mul_pos hN' hu₀) hδ).mpr hlarge
  have hsmall : |dslope Real.arctan 0 (((N : ℝ) * u)⁻¹) - 1| < d * (Real.pi * ε) := by
    have h := hclose (show dist (((N : ℝ) * u)⁻¹) 0 < δ by simpa [Real.dist_eq] using ht)
    simpa [Real.dist_eq, arctan_dslope_zero] using h
  have hbound : |(Real.pi * u)⁻¹| ≤ (Real.pi * ε)⁻¹ := by
    rw [abs_inv, abs_mul, abs_of_pos Real.pi_pos]
    exact inv_anti₀ hpε (mul_le_mul_of_nonneg_left hu Real.pi_pos.le)
  rw [huaPickrellScaledCayley_eq_dslope hN₀ hne,
    show (Real.pi * u)⁻¹ * dslope Real.arctan 0 (((N : ℝ) * u)⁻¹) - (Real.pi * u)⁻¹ =
      (Real.pi * u)⁻¹ * (dslope Real.arctan 0 (((N : ℝ) * u)⁻¹) - 1) by
        rw [mul_sub, mul_one], abs_mul]
  calc
    _ ≤ (Real.pi * ε)⁻¹ * |dslope Real.arctan 0 (((N : ℝ) * u)⁻¹) - 1| :=
      mul_le_mul_of_nonneg_right hbound (abs_nonneg _)
    _ < (Real.pi * ε)⁻¹ * (d * (Real.pi * ε)) :=
      mul_lt_mul_of_pos_left hsmall (inv_pos.mpr hpε)
    _ = d := by field_simp

private theorem abs_arctan (x : ℝ) : |Real.arctan x| = Real.arctan |x| := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (Real.arctan_nonneg.mpr hx)]
  · rw [abs_of_neg hx, Real.arctan_neg, abs_of_neg (Real.arctan_lt_zero.mpr hx)]

private theorem abs_scaledCayley_anti {N : ℕ} (hN : 0 < N) {u δ : ℝ}
    (hu : u ≠ 0) (hδ : 0 < δ) (h : |u| ≤ δ) :
    |huaPickrellScaledCayley N δ| ≤ |huaPickrellScaledCayley N u| := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  simp only [huaPickrellScaledCayley, ite_eq_right hu, ite_eq_right hδ.ne', abs_mul, abs_arctan,
    abs_inv, abs_of_pos (div_pos hN' Real.pi_pos), abs_of_pos (mul_pos hN' hδ),
    abs_of_pos hN']
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hN'.le Real.pi_pos.le)
  apply Real.arctan_strictMono.monotone
  exact inv_anti₀ (mul_pos hN' (abs_pos.mpr hu)) (mul_le_mul_of_nonneg_left h hN'.le)

private theorem test_zero_outside {f : ℝ → ℝ} (hf : HasCompactSupport f) :
    ∃ R : ℝ, 0 < R ∧ ∀ x, R < |x| → f x = 0 := by
  obtain ⟨r, hr⟩ := isBounded_iff_forall_norm_le.mp hf.isBounded
  refine ⟨|r| + 1, by positivity, fun x hx => ?_⟩
  by_contra h
  have hh := hr x (subset_tsupport f h)
  rw [Real.norm_eq_abs] at hh
  linarith [le_abs_self r]

private theorem reciprocalTest_truncate {f : ℝ → ℝ} (hf : HasCompactSupport f) :
    ∃ ε > 0, (∀ u, |u| < ε → huaPickrellReciprocalTest f u = 0) ∧
      (∀ᶠ N : ℕ in atTop, ∀ u, |u| < ε → f (huaPickrellScaledCayley N u) = 0) := by
  obtain ⟨R, hR, hsupp⟩ := test_zero_outside hf
  let ε := (Real.pi * (R + 1))⁻¹
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hinv : (Real.pi * ε)⁻¹ = R + 1 := by
    dsimp [ε]
    field_simp [Real.pi_ne_zero]
  refine ⟨ε, hε, ?_, ?_⟩
  · intro u hu
    by_cases h : u = 0
    · simp [huaPickrellReciprocalTest, h]
    rw [huaPickrellReciprocalTest, ite_eq_right h]
    apply hsupp
    rw [abs_inv, abs_mul, abs_of_pos Real.pi_pos]
    exact (show R < (Real.pi * ε)⁻¹ by rw [hinv]; linarith).trans_le
      (inv_anti₀ (mul_pos Real.pi_pos (abs_pos.mpr h))
        (mul_le_mul_of_nonneg_left hu.le Real.pi_pos.le))
  · obtain ⟨n, hn⟩ := exists_nat_gt (2 * R)
    filter_upwards [eventually_scaledCayley_close hε (show (0 : ℝ) < 1 by norm_num),
      eventually_ge_atTop (max n 1)] with N hclose hN u hu
    have hN₀ : 0 < N := (le_max_right n 1).trans hN
    apply hsupp
    by_cases h : u = 0
    · simp only [huaPickrellScaledCayley, h, ite_true, abs_div, abs_neg,
        abs_of_nonneg (show (0 : ℝ) ≤ N by positivity),
        abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
      have hlarge : (n : ℝ) ≤ N := Nat.cast_le.mpr ((le_max_left n 1).trans hN)
      linarith
    have hclose' := hclose ε (by rw [abs_of_pos hε])
    rw [hinv, abs_lt] at hclose'
    exact (show R < huaPickrellScaledCayley N ε by linarith).trans_le
      ((le_abs_self _).trans (abs_scaledCayley_anti hN₀ h hε hu.le))

/-- The pulled-back compact test meets the continuity and common zero-neighborhood
hypotheses of normalized Hua–Pickrell row-point convergence. -/
theorem continuous_huaPickrellReciprocalTest {f : ℝ → ℝ} (hf : Continuous f)
    (hs : HasCompactSupport f) : Continuous (huaPickrellReciprocalTest f) := by
  rw [continuous_iff_continuousAt]
  intro u
  by_cases hu : u = 0
  · subst u
    obtain ⟨ε, hε, hz, _⟩ := reciprocalTest_truncate hs
    apply (continuousAt_const (y := (0 : ℝ))).congr
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with x hx
    exact (hz x (by simpa [Metric.mem_ball, Real.dist_eq] using hx)).symm
  · have hc : ContinuousAt (fun x : ℝ => f ((Real.pi * x)⁻¹)) u :=
      hf.continuousAt.comp ((continuousAt_const.mul continuousAt_id).inv₀
        (mul_ne_zero Real.pi_ne_zero hu))
    apply hc.congr
    filter_upwards [isOpen_ne.mem_nhds hu] with x hx
    simp [huaPickrellReciprocalTest, hx]

theorem huaPickrellReciprocalTest_vanishes_near_zero {f : ℝ → ℝ} (hf : HasCompactSupport f) :
    ∃ ε > 0, ∀ u, |u| < ε → huaPickrellReciprocalTest f u = 0 := by
  obtain ⟨ε, hε, hz, _⟩ := reciprocalTest_truncate hf
  exact ⟨ε, hε, hz⟩


private theorem row_cutoff_card_le {N : ℕ} (u : Fin N → ℝ) {ε B : ℝ} (hε : 0 < ε)
    (hB : ∑ j, (u j) ^ 2 ≤ B) :
    ((Finset.univ.filter fun j => ε ≤ |u j|).card : ℝ) ≤ B / ε ^ 2 := by
  let s := Finset.univ.filter fun j => ε ≤ |u j|
  apply (le_div_iff₀ (by positivity : 0 < ε ^ 2)).mpr
  calc
    (s.card : ℝ) * ε ^ 2 = ∑ _j ∈ s, ε ^ 2 := by simp [nsmul_eq_mul]
    _ ≤ ∑ j ∈ s, (u j) ^ 2 := by
      apply Finset.sum_le_sum
      intro j hj
      have h := (Finset.mem_filter.mp hj).2
      rw [← sq_abs (u j)]
      exact pow_le_pow_left₀ hε.le h 2
    _ ≤ ∑ j, (u j) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ ≤ B := hB

/-- A bounded normalized sum of squares controls all particles that may
contribute to a compact scaled Cayley test. On these particles the scaled angle
approximates the reciprocal coordinate uniformly. -/
theorem tendsto_sum_huaPickrellScaledCayley_sub_reciprocalTest
    (u : (N : ℕ) → Fin N → ℝ) (hB : ∃ B : ℝ, ∀ᶠ N in atTop, ∑ j, (u N j) ^ 2 ≤ B)
    {f : ℝ → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) :
    Tendsto (fun N : ℕ => (∑ j, f (huaPickrellScaledCayley N (u N j))) -
      ∑ j, huaPickrellReciprocalTest f (u N j)) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := hB
  obtain ⟨ε, hε, hzero, hzero'⟩ := reciprocalTest_truncate hs
  let C := max B 0 / ε ^ 2
  have hC : 0 ≤ C := div_nonneg (le_max_right _ _) (sq_nonneg _)
  apply Metric.tendsto_nhds.mpr
  intro η hη
  let e := η / (C + 1)
  have he : 0 < e := div_pos hη (by linarith)
  have hCe : C * e < η := by
    dsimp [e]
    rw [← mul_div_assoc, div_lt_iff₀ (by linarith : 0 < C + 1)]
    nlinarith
  obtain ⟨d, hd, hsmall⟩ :=
    Metric.uniformContinuous_iff.mp (hs.uniformContinuous_of_continuous hf) e he
  filter_upwards [eventually_scaledCayley_close hε hd, hzero', hB] with N hclose hz hBN
  let s := Finset.univ.filter fun j : Fin N => ε ≤ |u N j|
  let g (j : Fin N) := f (huaPickrellScaledCayley N (u N j)) - huaPickrellReciprocalTest f (u N j)
  have hg : ∑ j ∈ s, g j = ∑ j, g j := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have h : |u N j| < ε := lt_of_not_ge (fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    dsimp [g]
    rw [hz _ h, hzero _ h, sub_self]
  rw [Real.dist_eq, sub_zero, ← Finset.sum_sub_distrib]
  change |∑ j, g j| < η
  rw [← hg]
  have hcard : (s.card : ℝ) ≤ C :=
    row_cutoff_card_le (u N) hε (hBN.trans (le_max_left _ _))
  calc
    _ ≤ ∑ j ∈ s, |g j| := Finset.abs_sum_le_sum_abs g s
    _ ≤ ∑ _j ∈ s, e := by
      apply Finset.sum_le_sum
      intro j hj
      have h := (Finset.mem_filter.mp hj).2
      have hj₀ : u N j ≠ 0 := abs_pos.mp (hε.trans_le h)
      have hdist := hsmall (show dist (huaPickrellScaledCayley N (u N j))
        ((Real.pi * u N j)⁻¹) < d by simpa [Real.dist_eq] using hclose _ h)
      simpa [Real.dist_eq, g, huaPickrellReciprocalTest, hj₀] using hdist.le
    _ = (s.card : ℝ) * e := by simp [nsmul_eq_mul]
    _ ≤ C * e := mul_le_mul_of_nonneg_right hcard he.le
    _ < η := hCe

/-- Transfer any fixed reciprocal-test limit to the corresponding compact
scaled Cayley test. The limit value may retain multiplicities. -/
theorem tendsto_sum_huaPickrellScaledCayley (u : (N : ℕ) → Fin N → ℝ)
    (hB : ∃ B : ℝ, ∀ᶠ N in atTop, ∑ j, (u N j) ^ 2 ≤ B)
    {f : ℝ → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) {L : ℝ}
    (hL : Tendsto (fun N : ℕ => ∑ j, huaPickrellReciprocalTest f (u N j)) atTop (𝓝 L)) :
    Tendsto (fun N : ℕ => ∑ j, f (huaPickrellScaledCayley N (u N j))) atTop (𝓝 L) := by
  have h := (tendsto_sum_huaPickrellScaledCayley_sub_reciprocalTest u hB hf hs).add hL
  simpa only [sub_add_cancel, zero_add] using h

end
end SineBetaDLR
