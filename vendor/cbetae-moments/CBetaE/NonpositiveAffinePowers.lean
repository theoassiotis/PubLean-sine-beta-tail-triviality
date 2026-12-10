/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.AffinePowerLocalIntegral
public import CBetaE.VanishingBallMass

/-! # A necessary integrability condition at a polyhedral face -/

@[expose] public section

open MeasureTheory Finset Filter Set
open scoped ENNReal Topology Classical

namespace CBetaE.Continuous

/-- The zero gaps determine the regularisation's singular degree. Other gaps
contribute a fixed positive lower constant, without any integrability premise. -/
theorem regularised_nonpositive_lower {I K : Type*} [Fintype I] [Fintype K]
    (f : K → ((I → ℝ) →ᵃ[ℝ] ℝ)) (p : K → ℝ) (x : I → ℝ)
    (hx : ∀ i, 0 ≤ f i x) (hp : ∀ i, p i ≤ 0) :
    ∃ M : ℝ, 0 < M ∧ ∀ eps : ℝ, 0 < eps → eps ≤ 1 / 2 →
      M * eps ^ (∑ i, if f i x = 0 then p i else 0) ≤ regularisedAffinePowerProduct f p eps x := by
  let B : ℝ := 2 + ∑ i, |f i x|
  have hB : 1 ≤ B := by
    have hsum : 0 ≤ ∑ i, |f i x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp only [B]
    linarith
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  have hbound (i : K) : f i x + 1 ≤ B := by
    have hi := Finset.single_le_sum (f := fun j => |f j x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    dsimp [B]
    linarith [le_abs_self (f i x)]
  let M : ℝ := ∏ i, B ^ p i
  have hM : 0 < M := Finset.prod_pos fun _ _ => Real.rpow_pos_of_pos hBpos _
  refine ⟨M, hM, ?_⟩
  intro eps he he'
  rw [Real.rpow_sum_of_pos he]
  change (∏ i, B ^ p i) * (∏ i, eps ^ (if f i x = 0 then p i else 0)) ≤ _
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀
  · intro i _
    exact mul_nonneg (Real.rpow_pos_of_pos hBpos _).le (Real.rpow_pos_of_pos he _).le
  · intro i _
    by_cases hz : f i x = 0
    · have hBp : B ^ p i ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hB (hp i)
      simp only [hz, zero_add]
      exact mul_le_of_le_one_left (Real.rpow_pos_of_pos he _).le hBp
    · simp only [ite_eq_right hz, Real.rpow_zero, mul_one]
      exact Real.rpow_le_rpow_of_nonpos (add_pos_of_nonneg_of_pos (hx i) he)
        (by linarith [hbound i]) (hp i)

/-- A nonpositive affine-power product cannot be integrable when its singular
degree plus the transverse dimension is nonpositive. Compression balls have
non-vanishing mass, contradicting finite atomless mass near the face point. -/
theorem nonpositive_affine_integral_eq_top {I K : Type*} [Fintype I] [Nonempty I] [Fintype K]
    (f : K → ((I → ℝ) →ᵃ[ℝ] ℝ)) (p : K → ℝ) (c x : I → ℝ)
    (hc : ∀ i, 0 < f i c) (hx : ∀ i, 0 ≤ f i x) (hp : ∀ i, p i ≤ 0)
    (hdegree : (∑ i, if f i x = 0 then p i else 0) + Fintype.card I ≤ 0) :
    (∫⁻ u in {u | ∀ i, 0 < f i u}, ENNReal.ofReal (affinePowerProduct f p u)) = ⊤ := by
  by_contra hne
  have hfin : (∫⁻ u in {u | ∀ i, 0 < f i u}, ENNReal.ofReal (affinePowerProduct f p u)) < ⊤ := lt_top_iff_ne_top.mpr hne
  let S : Set (I → ℝ) := {u | ∀ i, 0 < f i u}
  let F : (I → ℝ) → ℝ≥0∞ := fun u => ENNReal.ofReal (affinePowerProduct f p u)
  have hS : MeasurableSet S := by
    change MeasurableSet {u : I → ℝ | ∀ i : K, 0 < f i u}
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (f i).continuous_of_finiteDimensional.measurable
  let nu := (volume.restrict S).withDensity F
  have hnu : nu Set.univ < ⊤ := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact hfin
  let : IsFiniteMeasure nu := ⟨hnu⟩
  have hpoint : nu {x} = 0 := by
    apply withDensity_absolutelyContinuous _ _
    exact le_antisymm ((Measure.restrict_apply_le S {x}).trans_eq (measure_singleton x)) bot_le
  obtain ⟨r, hr, _hr', C, hC, hball⟩ := affine_power_local_integral f p c hc
  obtain ⟨M, hM, hreg⟩ := regularised_nonpositive_lower f p x hx hp
  let R := dist x c + r
  have hR : 0 < R := add_pos_of_nonneg_of_pos dist_nonneg hr
  have ht := CBetaE.tendsto_mass_closedBall nu x hpoint hR.le
  have hlower (n : ℕ) : ENNReal.ofReal (C * M) ≤ nu (Metric.closedBall x (R / ((n : ℝ) + 2))) := by
    let eps : ℝ := 1 / ((n : ℝ) + 2)
    have he : 0 < eps := by dsimp [eps]; positivity
    have he' : eps ≤ 1 / 2 := by
      dsimp only [eps]
      apply one_div_le_one_div_of_le (by norm_num)
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hmass := hball eps he he' x hx
    have hpow : 1 ≤ eps ^ ((∑ i, if f i x = 0 then p i else 0) + Fintype.card I) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos he (he'.trans (by norm_num)) hdegree
    have hsc : M ≤ regularisedAffinePowerProduct f p eps x * eps ^ Fintype.card I := by
      calc
        M ≤ M * eps ^ ((∑ i, if f i x = 0 then p i else 0) + Fintype.card I) := le_mul_of_one_le_right hM.le hpow
        _ = (M * eps ^ (∑ i, if f i x = 0 then p i else 0)) * eps ^ Fintype.card I := by
          rw [Real.rpow_add he, Real.rpow_natCast]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hreg eps he he') (pow_pos he _).le
    have hsub : Metric.closedBall (AffineMap.lineMap x c eps) (r * eps) ⊆ Metric.closedBall x (R / ((n : ℝ) + 2)) := by
      intro u hu
      apply Metric.mem_closedBall.mpr
      have hd := dist_triangle u (AffineMap.lineMap x c eps) x
      have hc' := dist_lineMap_left x c eps
      rw [Real.norm_eq_abs, abs_of_pos he] at hc'
      have hb := Metric.mem_closedBall.mp hu
      have heq : R / ((n : ℝ) + 2) = R * eps := by dsimp only [eps]; ring
      rw [heq]
      dsimp only [R]
      nlinarith only [hd, hc', hb]
    have hinside : Metric.closedBall (AffineMap.lineMap x c eps) (r * eps) ⊆ S := hmass.2
    have hident : nu (Metric.closedBall (AffineMap.lineMap x c eps) (r * eps)) =
        ∫⁻ u in Metric.closedBall (AffineMap.lineMap x c eps) (r * eps), ENNReal.ofReal (affinePowerProduct f p u) := by
      rw [withDensity_apply _ measurableSet_closedBall, Measure.restrict_restrict measurableSet_closedBall,
        Set.inter_eq_left.mpr hinside]
    calc
      _ ≤ ENNReal.ofReal (C * regularisedAffinePowerProduct f p eps x * eps ^ Fintype.card I) :=
        ENNReal.ofReal_le_ofReal (by nlinarith only [hsc, hC])
      _ ≤ nu (Metric.closedBall (AffineMap.lineMap x c eps) (r * eps)) := by rw [hident]; exact hmass.1
      _ ≤ _ := measure_mono hsub
  have hzero : ENNReal.ofReal (C * M) ≤ 0 := ge_of_tendsto' ht hlower
  exact (not_le_of_gt (ENNReal.ofReal_pos.mpr (mul_pos hC hM))) hzero

end CBetaE.Continuous

end
