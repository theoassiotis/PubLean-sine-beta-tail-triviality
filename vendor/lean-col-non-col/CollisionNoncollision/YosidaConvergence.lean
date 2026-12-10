module

public import CollisionNoncollision.YosidaMarkov
public import Mathlib.Analysis.Calculus.MeanValue

/-! Strong convergence on the common resolvent range and its dense extension. -/

@[expose] public section

namespace CollisionNoncollision

open Filter Set
open scoped Topology

noncomputable section

private theorem commute_smul_operator {μ : Law} {A B : ConfigurationL2 μ →L[ℝ] ConfigurationL2 μ}
    (h : Commute A B) (a : ℝ) : Commute (a • A) B := by
  apply ContinuousLinearMap.ext
  intro f
  change a • A (B f) = B (a • A f)
  rw [map_smul]
  exact congrArg (a • ·) (congrArg (fun T : ConfigurationL2 μ →L[ℝ] ConfigurationL2 μ => T f) h.eq)

theorem formResolvent_commute (μ : Law) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Commute (formResolvent μ ha) (formResolvent μ hb) := by
  by_cases he : a = b
  · subst b
    exact Commute.refl _
  apply ContinuousLinearMap.ext
  intro f
  apply smul_right_injective (ConfigurationL2 μ) (sub_ne_zero.mpr (Ne.symm he))
  change (b - a) • formResolvent μ ha (formResolvent μ hb f) =
    (b - a) • formResolvent μ hb (formResolvent μ ha f)
  have h₁ := formResolvent_sub_apply μ ha hb f
  have h₂ := formResolvent_sub_apply μ hb ha f
  calc
    _ = formResolvent μ ha f - formResolvent μ hb f := h₁.symm
    _ = -(formResolvent μ hb f - formResolvent μ ha f) := (neg_sub _ _).symm
    _ = _ := by rw [h₂, ← neg_smul, neg_sub]

theorem yosidaGenerator_commute (μ : Law) (n m : ℕ) :
    Commute (yosidaGenerator μ n) (yosidaGenerator μ m) := by
  have h : Commute (normalizedResolventSequence μ n) (normalizedResolventSequence μ m) :=
    (commute_smul_operator
      (commute_smul_operator (formResolvent_commute μ (by positivity : 0 < (m : ℝ) + 1)
        (by positivity : 0 < (n : ℝ) + 1)) (m + 1)).symm (n + 1))
  have h' := (h.sub_right (Commute.one_right _)).sub_left (Commute.one_left _)
  have h'' := commute_smul_operator h' (n + 1)
  exact (commute_smul_operator h''.symm (m + 1)).symm

theorem yosidaGenerator_commute_yosidaSemigroup (μ : Law) (n m : ℕ) (t : ℝ) :
    Commute (yosidaGenerator μ n) (yosidaSemigroup μ m t) := by
  let : NormedAlgebra ℚ (ConfigurationL2 μ →L[ℝ] ConfigurationL2 μ) :=
    NormedAlgebra.restrictScalars ℚ ℝ _
  unfold yosidaSemigroup
  exact (commute_smul_operator (yosidaGenerator_commute μ m n) t).symm.exp_right

private theorem hasDerivAt_yosidaSemigroup (μ : Law) (n : ℕ) (t : ℝ) :
    HasDerivAt (yosidaSemigroup μ n) (yosidaSemigroup μ n t * yosidaGenerator μ n) t := by
  exact hasDerivAt_exp_smul_const (yosidaGenerator μ n) t

theorem hasDerivAt_yosidaSemigroup_apply (μ : Law) (n : ℕ) (t : ℝ) (f : ConfigurationL2 μ) :
    HasDerivAt (fun s => yosidaSemigroup μ n s f) (yosidaSemigroup μ n t (yosidaGenerator μ n f)) t := by
  simpa using (hasDerivAt_yosidaSemigroup μ n t).clm_apply (hasDerivAt_const t f)

/-- The Duhamel estimate using the commuting bounded approximants.
The estimate holds in L², with coefficient exactly the time horizon. -/
theorem norm_yosidaSemigroup_sub_le (μ : Law) (n m : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (f : ConfigurationL2 μ) :
    ‖yosidaSemigroup μ m t f - yosidaSemigroup μ n t f‖ ≤
      ‖yosidaGenerator μ m f - yosidaGenerator μ n f‖ * t := by
  let v (s : ℝ) := yosidaSemigroup μ n (t - s) (yosidaSemigroup μ m s f)
  let g := yosidaGenerator μ m f - yosidaGenerator μ n f
  have dv (s : ℝ) :
      HasDerivAt v (yosidaSemigroup μ n (t - s) (yosidaSemigroup μ m s g)) s := by
    have hshift : HasDerivAt (fun r : ℝ => t - r) (-1) s := by
      have haux := (hasDerivAt_const (𝕜 := ℝ) s t).sub (hasDerivAt_id s)
      rw [zero_sub] at haux
      exact haux
    have h₁ : HasDerivAt (fun r => yosidaSemigroup μ n (t - r))
        (-(yosidaSemigroup μ n (t - s) * yosidaGenerator μ n)) s := by
      have hh := (hasDerivAt_yosidaSemigroup μ n (t - s)).scomp s hshift
      change HasDerivAt (fun r => yosidaSemigroup μ n (t - r))
        ((-1 : ℝ) • (yosidaSemigroup μ n (t - s) * yosidaGenerator μ n)) s at hh
      have he : (-1 : ℝ) • (yosidaSemigroup μ n (t - s) * yosidaGenerator μ n) =
          -(yosidaSemigroup μ n (t - s) * yosidaGenerator μ n) := by
        apply ContinuousLinearMap.ext
        intro f
        simp
      rwa [he] at hh
    have h₂ := hasDerivAt_yosidaSemigroup_apply μ m s f
    have h := h₁.clm_apply h₂
    have hc := congrArg
      (fun A : ConfigurationL2 μ →L[ℝ] ConfigurationL2 μ => A f)
      (yosidaGenerator_commute_yosidaSemigroup μ n m s).eq
    change yosidaGenerator μ n (yosidaSemigroup μ m s f) =
      yosidaSemigroup μ m s (yosidaGenerator μ n f) at hc
    have hder : (-(yosidaSemigroup μ n (t - s) * yosidaGenerator μ n)) (yosidaSemigroup μ m s f) +
        yosidaSemigroup μ n (t - s) (yosidaSemigroup μ m s (yosidaGenerator μ m f)) =
          yosidaSemigroup μ n (t - s) (yosidaSemigroup μ m s g) := by
      change -yosidaSemigroup μ n (t - s) (yosidaGenerator μ n (yosidaSemigroup μ m s f)) +
        yosidaSemigroup μ n (t - s) (yosidaSemigroup μ m s (yosidaGenerator μ m f)) = _
      rw [hc, show g = yosidaGenerator μ m f - yosidaGenerator μ n f from rfl, map_sub, map_sub]
      abel
    rw [hder] at h
    exact h
  have hb (s : ℝ) (hs : s ∈ Ico 0 t) :
      ‖yosidaSemigroup μ n (t - s) (yosidaSemigroup μ m s g)‖ ≤ ‖g‖ :=
    (norm_yosidaSemigroup_apply_le μ n (sub_nonneg.mpr hs.2.le) _).trans
      (norm_yosidaSemigroup_apply_le μ m hs.1 _)
  have hv := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s _ => (dv s).hasDerivWithinAt) hb t (right_mem_Icc.mpr ht)
  simpa only [v, sub_self, sub_zero, yosidaSemigroup_zero, one_apply_eq_self] using hv

/-- On the range of any one resolvent, the bounded generators converge to
the negative form generator. -/
theorem yosidaGenerator_tendsto_formResolvent (μ : Law) {a : ℝ} (ha : 0 < a)
    (f : ConfigurationL2 μ) :
    Tendsto (fun n => yosidaGenerator μ n (formResolvent μ ha f)) atTop
      (𝓝 (a • formResolvent μ ha f - f)) := by
  let u := formResolvent μ ha f
  let g := a • u - f
  have he (n : ℕ) : yosidaGenerator μ n u = normalizedResolventSequence μ n g := by
    let b := (n : ℝ) + 1
    have hb : 0 < b := by dsimp [b]; positivity
    let R := formResolvent μ hb
    have hh : R f - u = (a - b) • R u := formResolvent_sub_apply μ hb ha f
    change b • (b • R u - u) = b • R (a • u - f)
    congr 1
    rw [map_sub, map_smul]
    calc
      _ = a • R u - ((a - b) • R u + u) := by module
      _ = _ := by rw [← hh]; abel
  change Tendsto (fun n => yosidaGenerator μ n u) atTop (𝓝 g)
  simp_rw [he]
  exact normalizedResolventSequence_tendsto_apply μ g

end

end CollisionNoncollision

end
