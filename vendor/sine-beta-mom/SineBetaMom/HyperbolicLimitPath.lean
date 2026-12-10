module

public import SineBetaMom.HyperbolicLimitClock
public import SineBetaMom.DiracResolventKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace SineBetaMom

/-- The time used by the limiting hyperbolic diffusion in Li–Valkó v1 (27). -/
noncomputable def hyperbolicPhysicalTime (β t : ℝ) : ℝ :=
  -(4/β) * Real.log (1-t)

/-- Brownian time change of the horizontal coordinate and geometric Brownian
height, evaluated on the interval of the canonical system. -/
noncomputable def hyperbolicLimitPath (β δ : ℝ) (B W : ℝ → ℝ) : DiracPath where
  x t := W (hyperbolicClock (δ+1/2) B (hyperbolicPhysicalTime β t))
  y t := hyperbolicHeight (δ+1/2) B (hyperbolicPhysicalTime β t)
  endpoint := W (hyperbolicTotalClock (δ+1/2) B)

noncomputable def hyperbolicDecayRate (β δ : ℝ) : ℝ := 4*(δ+1/2)/β

theorem hyperbolicPhysicalTime_nonneg {β t : ℝ} (hβ : 0 < β) (ht : t ∈ Ico (0 : ℝ) 1) :
    0 ≤ hyperbolicPhysicalTime β t := by
  have h := Real.log_nonpos (sub_pos.mpr ht.2).le (by linarith [ht.1] : 1-t ≤ 1)
  exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (by positivity)) h

theorem exp_neg_hyperbolicPhysicalTime {β t : ℝ} (ht : t < 1) (r : ℝ) :
    Real.exp (-r * hyperbolicPhysicalTime β t) = (1-t)^(4*r/β) := by
  rw [Real.rpow_def_of_pos (sub_pos.mpr ht)]
  congr 1
  unfold hyperbolicPhysicalTime
  ring

theorem measurable_hyperbolicLimitPath {β δ : ℝ} {B W : ℝ → ℝ}
    (hB : Continuous B) (hW : Continuous W) :
    Measurable (hyperbolicLimitPath β δ B W).x ∧ Measurable (hyperbolicLimitPath β δ B W).y := by
  have hu : Measurable (hyperbolicPhysicalTime β) := by
    unfold hyperbolicPhysicalTime
    exact (Real.measurable_log.comp (measurable_const.sub measurable_id)).const_mul _
  exact ⟨(hW.comp (continuous_hyperbolicClock hB _)).measurable.comp hu,
    (continuous_hyperbolicHeight hB _).measurable.comp hu⟩

/-- The path bounds for the limit in Li–Valkó v1 Proposition 9 and (29). Sublinear
vertical noise and compact-interval Hölder horizontal noise suffice. -/
theorem exists_diracPathBounds_hyperbolicLimit {β δ η : ℝ} {B W : ℝ → ℝ}
    (hβ : 0 < β) (hδ : 0 ≤ δ) (hη : 0 < η) (hηR : η < hyperbolicDecayRate β δ)
    (hB : Continuous B) (hGrowth : Tendsto (fun u => B u / u) atTop (𝓝 0))
    (hHolder : ∀ ρ : ℝ, 0 < ρ → ρ < 1/2 → ∀ L ≥ 0,
      ∃ C ≥ 0, ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L,
        |W s-W t| ≤ C * |s-t|^ρ) :
    ∃ κ ≥ 1, DiracPathBounds (hyperbolicLimitPath β δ B W) 0
      (hyperbolicDecayRate β δ-η) (hyperbolicDecayRate β δ+η)
      (hyperbolicDecayRate β δ-η) κ := by
  let c := δ+1/2
  let a := hyperbolicDecayRate β δ
  let ε := β*η/16
  let ρ := (1-η/(2*a))/2
  have hc : 0 < c := by dsimp [c]; linarith
  have ha : 0 < a := hη.trans hηR
  have hε : 0 < ε := by dsimp [ε]; positivity
  have haeq : a = 4*c/β := rfl
  have hηβ : η*β < 4*c := (lt_div_iff₀ hβ).mp (haeq ▸ hηR)
  have hGap : ε < c := by dsimp [ε]; nlinarith
  have hρ : 0 < ρ := by
    dsimp [ρ]
    have : η/(2*a) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    linarith
  have hρ₂ : ρ < 1/2 := by
    dsimp [ρ]
    have : 0 < η/(2*a) := by positivity
    linarith
  have hslow : 4*(c-ε)/β = a-η/4 := by
    rw [haeq]
    dsimp [ε]
    field_simp
    ring
  have hfast : 4*(c+ε)/β = a+η/4 := by
    rw [haeq]
    dsimp [ε]
    field_simp
    ring
  have hρrate : a-η ≤ (4*(2*(c-ε))/β)*ρ := by
    rw [show 4*(2*(c-ε))/β = 2*(4*(c-ε)/β) by ring, hslow]
    dsimp only [ρ]
    have hp : 0 ≤ η^2/(8*a) := by positivity
    have he : 2*(a-η/4)*((1-η/(2*a))/2) = a-3*η/4+η^2/(8*a) := by
      field_simp
      ring
    rw [he]
    linarith
  obtain ⟨M, hM, hBM⟩ := eventually_bounded_by_linear_of_sublinear hB hGrowth ε hε
  let L := hyperbolicTotalClock c B
  have hL : 0 ≤ L := integral_nonneg fun _ => sq_nonneg _
  obtain ⟨C, hC, hW⟩ := hHolder ρ hρ hρ₂ L hL
  let D := Real.exp (2*M)/(2*(c-ε))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let κ := max 1 (max (Real.exp M) (C*D^ρ))
  have hκ₁ : 1 ≤ κ := le_max_left _ _
  have hκ : 0 < κ := zero_lt_one.trans_le hκ₁
  have hκM : Real.exp M ≤ κ := (le_max_left _ _).trans (le_max_right _ _)
  have hκC : C*D^ρ ≤ κ := (le_max_right _ _).trans (le_max_right _ _)
  have hκInv : κ⁻¹ ≤ Real.exp (-M) := by
    rw [Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) hκM
  have hR : ∀ t ∈ Ico (0 : ℝ) 1, 0 < 1-t ∧ 1-t ≤ 1 := fun t ht =>
    ⟨sub_pos.mpr ht.2, by linarith [ht.1]⟩
  refine ⟨κ, hκ₁, ⟨?_, ?_, ?_⟩⟩
  · intro t ht
    have hu := hyperbolicPhysicalTime_nonneg hβ ht
    have hy := (hyperbolicHeight_bounds (c := c) (hBM _ hu)).1
    rw [exp_neg_hyperbolicPhysicalTime ht.2, hfast] at hy
    calc
      κ⁻¹ * diracStepRadius 0 t ^ (a+η) = κ⁻¹ * (1-t)^(a+η) := by simp [diracStepRadius]
      _ ≤ Real.exp (-M)*(1-t)^(a+η/4) := by
        exact mul_le_mul hκInv (Real.rpow_le_rpow_of_exponent_ge (hR t ht).1 (hR t ht).2 (by linarith))
          (Real.rpow_nonneg (hR t ht).1.le _) (Real.exp_pos _).le
      _ ≤ _ := hy
  · intro t ht
    have hu := hyperbolicPhysicalTime_nonneg hβ ht
    have hy := (hyperbolicHeight_bounds (c := c) (hBM _ hu)).2
    rw [exp_neg_hyperbolicPhysicalTime ht.2, hslow] at hy
    calc
      _ ≤ Real.exp M * (1-t)^(a-η/4) := hy
      _ ≤ κ * (1-t)^(a-η) := by
        exact mul_le_mul hκM (Real.rpow_le_rpow_of_exponent_ge (hR t ht).1 (hR t ht).2 (by linarith))
          (Real.rpow_nonneg (hR t ht).1.le _) hκ.le
      _ = _ := by simp [diracStepRadius, a]
  · intro t ht
    let u := hyperbolicPhysicalTime β t
    let A := hyperbolicClock c B u
    have hu : 0 ≤ u := hyperbolicPhysicalTime_nonneg hβ ht
    have hTail := hyperbolicTotalClock_sub_clock_le hB hGap hBM hu
    change 0 ≤ L-A ∧ L-A ≤ D * Real.exp (-(2*(c-ε))*hyperbolicPhysicalTime β t) at hTail
    rw [exp_neg_hyperbolicPhysicalTime ht.2] at hTail
    have hA : A ∈ Icc 0 L := ⟨hyperbolicClock_nonneg c u hu, sub_nonneg.mp hTail.1⟩
    have hW' := hW L ⟨hL, le_rfl⟩ A hA
    rw [abs_of_nonneg hTail.1] at hW'
    calc
      _ ≤ C * (L-A)^ρ := hW'
      _ ≤ C * (D * (1-t)^(4*(2*(c-ε))/β))^ρ :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hTail.1 hTail.2 hρ.le) hC
      _ = (C*D^ρ) * (1-t)^((4*(2*(c-ε))/β)*ρ) := by
        rw [Real.mul_rpow hD (Real.rpow_nonneg (hR t ht).1.le _), ← Real.rpow_mul (hR t ht).1.le]
        ring
      _ ≤ κ * (1-t)^(a-η) := by
        exact mul_le_mul hκC (Real.rpow_le_rpow_of_exponent_ge (hR t ht).1 (hR t ht).2 hρrate)
          (Real.rpow_nonneg (hR t ht).1.le _) hκ.le
      _ = _ := by simp [diracStepRadius, a]

end SineBetaMom

end
