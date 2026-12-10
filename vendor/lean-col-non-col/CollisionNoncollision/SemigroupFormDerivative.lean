module

public import CollisionNoncollision.SemigroupFormDerivativeRange
public import CollisionNoncollision.SemigroupFormDerivativeBound

/-! The exact weak derivative at zero of the constructed semigroup. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

noncomputable section

theorem formSemigroup_weak_quotient_normalizedResolvent_tendsto (μ : Law) (n : ℕ)
    {u v : ConfigurationL2 μ} {du : EnergyHilbert μ}
    (hu : (u, du) ∈ closedEnergyHilbertGraph μ) :
    Tendsto (fun t : ℝ =>
      ⟪u, normalizedResolventSequence μ n v -
        formSemigroup μ t.toNNReal (normalizedResolventSequence μ n v)⟫ / t)
      (𝓝[>] 0) (𝓝 ⟪du, normalizedResolventGradient μ n v⟫) := by
  let a := (n : ℝ) + 1
  have ha : 0 < a := by dsimp [a]; positivity
  let p := normalizedResolventSequence μ n v
  have hD : HasDerivWithinAt (fun t : ℝ => formSemigroup μ t.toNNReal p)
      (yosidaGenerator μ n v) (Ici 0) 0 := by
    have h := (hasDerivWithinAt_formSemigroup_resolvent_zero μ ha v).const_smul a
    change HasDerivWithinAt (fun t : ℝ => formSemigroup μ t.toNNReal
      (a • formResolvent μ ha v)) (a • (a • formResolvent μ ha v - v)) (Ici 0) 0
    convert h using 1
    funext t
    exact map_smul (formSemigroup μ t.toNNReal) a (formResolvent μ ha v)
  have hScalar : HasDerivWithinAt (fun t : ℝ => ⟪u, p - formSemigroup μ t.toNNReal p⟫)
      ⟪du, normalizedResolventGradient μ n v⟫ (Ici 0) 0 := by
    have h := (hasDerivWithinAt_const (0 : ℝ) (Ici 0) u).inner ℝ
      ((hasDerivWithinAt_const (0 : ℝ) (Ici 0) p).sub hD)
    have hPair := neg_inner_yosidaGenerator_eq_gradient μ n hu v
    convert h using 1
    simp only [zero_sub, inner_neg_right, inner_zero_left, add_zero, hPair]
  have hSlope := (hasDerivWithinAt_iff_tendsto_slope' (show (0 : ℝ) ∉ Ioi 0 by simp)).mp
    (hScalar.mono Ioi_subset_Ici_self)
  have hFun : slope (fun t : ℝ => ⟪u, p - formSemigroup μ t.toNNReal p⟫) 0 =
      (fun t : ℝ => ⟪u, p - formSemigroup μ t.toNNReal p⟫ / t) := by
    funext t
    rw [slope_def_field]
    simp only [Real.toNNReal_zero, formSemigroup_zero, one_apply_eq_self,
      sub_self, inner_zero_right, sub_zero]
  rw [hFun] at hSlope
  exact hSlope

                                                                           
                                                                            
theorem formSemigroup_weak_quotient_tendsto {μ : Law} (hcl : Closable μ)
    {u v : ConfigurationL2 μ} {du dv : EnergyHilbert μ}
    (hu : (u, du) ∈ closedEnergyHilbertGraph μ)
    (hv : (v, dv) ∈ closedEnergyHilbertGraph μ) :
    Tendsto (fun t : ℝ => ⟪u, v - formSemigroup μ t.toNNReal v⟫ / t)
      (𝓝[>] 0) (𝓝 ⟪du, dv⟫) := by
  let Q (v' : ConfigurationL2 μ) (t : ℝ) := ⟪u, v' - formSemigroup μ t.toNNReal v'⟫ / t
  have hG := normalizedResolventGradient_tendsto hcl hv
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε / (3 * (‖du‖ + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hG η hη
  let p := normalizedResolventSequence μ N v
  let dp := normalizedResolventGradient μ N v
  have hNear : ‖dv - dp‖ < η := by
    simpa only [dist_eq_norm, norm_sub_rev] using hN N le_rfl
  have hSmall : ‖du‖ * ‖dv - dp‖ < ε / 3 := by
    have hle := mul_le_mul_of_nonneg_left hNear.le (norm_nonneg du)
    have hηE : (‖du‖ + 1) * η = ε / 3 := by dsimp [η]; field_simp
    have hStrict : ‖du‖ * η < (‖du‖ + 1) * η := by nlinarith
    exact hle.trans_lt (hStrict.trans_eq hηE)
  have hApprox := Metric.tendsto_nhds.mp
    (formSemigroup_weak_quotient_normalizedResolvent_tendsto μ N (v := v) hu) (ε / 3) (by positivity)
  filter_upwards [hApprox, self_mem_nhdsWithin] with t ht hpos
  have ht0 : 0 < t := hpos
  have hError : ‖Q v t - Q p t‖ ≤ ‖du‖ * ‖dv - dp‖ := by
    have hDiff : Q v t - Q p t = Q (v - p) t := by
      dsimp [Q]
      rw [← sub_div, ← inner_sub_right, map_sub]
      congr 2
      abel
    rw [hDiff]
    exact norm_formSemigroup_weak_quotient_le hcl ht0 hu
      ((closedEnergyHilbertGraph μ).sub_mem hv (normalizedResolventGradient_mem μ N v))
  have hPair : ‖⟪du, dv⟫ - ⟪du, dp⟫‖ ≤ ‖du‖ * ‖dv - dp‖ := by
    rw [← inner_sub_right (𝕜 := ℝ) (E := EnergyHilbert μ)]
    exact norm_inner_le_norm _ _
  have hTri := dist_triangle (Q v t) (Q p t) ⟪du, dv⟫
  have hTri' := dist_triangle (Q p t) ⟪du, dp⟫ ⟪du, dv⟫
  simp only [dist_eq_norm] at hTri
  rw [dist_eq_norm, dist_eq_norm, dist_comm, dist_eq_norm] at hTri'
  change dist (Q v t) ⟪du, dv⟫ < ε
  rw [dist_eq_norm]
  have ht' : ‖Q p t - ⟪du, dp⟫‖ < ε / 3 := by
    simpa only [dist_eq_norm, Q, p, dp] using ht
  nlinarith only [hTri, hTri', hError, hPair, hSmall, ht']

end

end CollisionNoncollision

end
