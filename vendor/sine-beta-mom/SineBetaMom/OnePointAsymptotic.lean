module

public import SineBetaMom.FiniteTargets
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter
open scoped BigOperators Topology

namespace SineBetaMom

/-- The real nonnegative-tilt Morris product for the anchored circular moment. -/
noncomputable def morrisProduct (β r : ℝ) (N : ℕ) : ℝ :=
  ∏ j ∈ Finset.range N,
    Real.Gamma (1 + β/2*(j : ℝ)) * Real.Gamma (1+2*r+β/2*(j : ℝ)) /
      Real.Gamma (1+r+β/2*(j : ℝ))^2

/-- Morris's circular integral at real nonnegative symmetric tilt. -/
def CircularMorrisIntegral : Prop :=
  ∀ (β r : ℝ), 0 < β → 0 ≤ r → ∀ N : ℕ,
    onePointMoment β r N = morrisProduct β r N

noncomputable def gammaShiftLinearTerm (β : ℝ) (N : ℕ) : ℝ :=
  (1/2 - 1/β) * Real.log (N : ℝ) + (N : ℝ)*Real.log (β/2*(N : ℝ)) - (N : ℝ)

noncomputable def gammaShiftLogRatio (β z : ℝ) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range N,
    (Real.log (Real.Gamma (β/2*((j : ℝ)+1)+z)) -
      Real.log (Real.Gamma (β/2*((j : ℝ)+1))))

noncomputable def gammaShiftRemainder (β z : ℝ) (N : ℕ) : ℝ :=
  gammaShiftLogRatio β z N - z*gammaShiftLinearTerm β N - z^2/β*Real.log (N : ℝ)

/-- The fixed real shift case of Dal Borgo–Hovhannisyan–Rouault, Theorem 5.1,
using the same Barnes and Binet expression as the pinned paper. -/
def GammaShiftProductAsymptotic : Prop :=
  ∀ (β z : ℝ), 0 < β → -β/2 < z →
    Tendsto (gammaShiftRemainder β z) atTop (𝓝 (specialY β z))

theorem morrisProduct_pos {β r : ℝ} (hβ : 0 < β) (hr : 0 ≤ r) (N : ℕ) :
    0 < morrisProduct β r N := by
  unfold morrisProduct
  exact Finset.prod_pos fun j _ => div_pos
    (mul_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos (by positivity)))
    (pow_pos (Real.Gamma_pos_of_pos (by positivity)) _)

private theorem log_morrisProduct_eq_shift_differences {β r : ℝ} (hβ : 0 < β) (hr : 0 ≤ r)
    (N : ℕ) : Real.log (morrisProduct β r N) =
      gammaShiftLogRatio β (1+2*r-β/2) N - 2*gammaShiftLogRatio β (1+r-β/2) N +
        gammaShiftLogRatio β (1-β/2) N := by
  let g (u : ℝ) (j : ℕ) := Real.Gamma (1+u+β/2*(j : ℝ))
  have hg0 (j : ℕ) : 0 < g 0 j := Real.Gamma_pos_of_pos (by positivity)
  have hg1 (j : ℕ) : 0 < g r j := Real.Gamma_pos_of_pos (by positivity)
  have hg2 (j : ℕ) : 0 < g (2*r) j := Real.Gamma_pos_of_pos (by positivity)
  have hpos (j : ℕ) : 0 < g 0 j*g (2*r) j / (g r j)^2 :=
    div_pos (mul_pos (hg0 _) (hg2 _)) (pow_pos (hg1 _) _)
  have hShift (u : ℝ) (j : ℕ) : β/2*((j : ℝ)+1)+(1+u-β/2) = 1+u+β/2*j := by ring
  have hProd : morrisProduct β r N = ∏ j ∈ Finset.range N, g 0 j*g (2*r) j / (g r j)^2 := by
    simp only [morrisProduct, g, add_zero]
  rw [hProd]
  rw [Real.log_prod (fun j _ => (hpos j).ne')]
  unfold gammaShiftLogRatio
  simp_rw [hShift, Real.log_div (mul_pos (hg0 _) (hg2 _)).ne' (pow_pos (hg1 _) _).ne',
    Real.log_mul (hg0 _).ne' (hg2 _).ne', Real.log_pow]
  simp only [show (1 : ℝ) - β/2 = 1+0-β/2 by ring, hShift, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, Nat.cast_ofNat]
  ring

/-- The logarithmic Morris asymptotic at the exact shifts used in Lemma 2.6. -/
theorem tendsto_log_morrisProduct_of_gammaShiftAsymptotic (hAsym : GammaShiftProductAsymptotic)
    {β r : ℝ} (hβ : 0 < β) (hr : 0 ≤ r) :
    Tendsto (fun N : ℕ => Real.log (morrisProduct β r N) - 2*r^2/β * Real.log (N : ℝ))
      atTop (𝓝 (specialY β (1+2*r-β/2) - 2*specialY β (1+r-β/2) + specialY β (1-β/2))) := by
  let z₀ := 1-β/2
  let z₁ := 1+r-β/2
  let z₂ := 1+2*r-β/2
  have h₀ := hAsym β z₀ hβ (by dsimp [z₀]; linarith)
  have h₁ := hAsym β z₁ hβ (by dsimp [z₁]; linarith)
  have h₂ := hAsym β z₂ hβ (by dsimp [z₂]; linarith)
  refine ((h₂.sub (h₁.const_mul 2)).add h₀).congr' (Eventually.of_forall fun N => ?_)
  change gammaShiftRemainder β z₂ N - 2*gammaShiftRemainder β z₁ N +
    gammaShiftRemainder β z₀ N =
    Real.log (morrisProduct β r N) - 2*r^2/β*Real.log (N : ℝ)
  unfold gammaShiftRemainder
  rw [log_morrisProduct_eq_shift_differences hβ hr]
  dsimp [z₀,z₁,z₂]
  ring

/-- Lemma 2.6 with the two exact cited inputs isolated. The second difference
cancels every term of the linear normalization. -/
theorem lemma2_6_of_morris_and_gammaShiftAsymptotic (hMorris : CircularMorrisIntegral)
    (hAsym : GammaShiftProductAsymptotic) : lemma2_6 := by
  intro β r hβ hr
  have h := tendsto_log_morrisProduct_of_gammaShiftAsymptotic hAsym hβ hr
  have he := Real.continuous_exp.continuousAt.tendsto.comp h
  change Tendsto _ atTop (𝓝 (onePointConstant β r)) at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hp := Real.rpow_pos_of_pos hNr (2*r^2/β)
  have hm := morrisProduct_pos hβ hr N
  change Real.exp (Real.log (morrisProduct β r N) - 2*r^2/β * Real.log (N : ℝ)) = _
  rw [← Real.log_rpow hNr, ← Real.log_div hm.ne' hp.ne', Real.exp_log (div_pos hm hp),
    hMorris β r hβ hr N]

end SineBetaMom

end
