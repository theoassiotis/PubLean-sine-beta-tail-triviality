module

public import SineBetaDLR.CumulativeIntegration
public import Mathlib.Analysis.SpecialFunctions.Integrability.Log
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section

open Filter MeasureTheory Set
open scoped Classical BigOperators Topology

namespace SineBetaDLR

noncomputable section

private def logPrimitive (u : ℝ) : ℝ := u - u * Real.log u

private theorem hasDerivAt_logPrimitive {u : ℝ} (hu : 0 < u) :
    HasDerivAt logPrimitive (-Real.log u) u := by
  convert (hasDerivAt_id u).sub (Real.hasDerivAt_mul_log hu.ne') using 1
  · rfl
  · ring

private theorem integral_neg_log_add {s T : ℝ} (hs : 0 < s) (hT : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, -Real.log (s + t)) =
      logPrimitive (s + T) - logPrimitive s := by
  have hPos (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < s + t := add_pos_of_pos_of_nonneg hs ht.1
  have hCont : ContinuousOn (fun t => logPrimitive (s + t)) (Icc 0 T) :=
    ((continuous_id.sub Real.continuous_mul_log).comp (continuous_const.add continuous_id)).continuousOn
  have hI : ContinuousOn (fun t => -Real.log (s + t)) (Icc 0 T) :=
    (Real.continuousOn_log.comp (continuous_const.add continuous_id).continuousOn
      (fun t ht => (hPos t ht).ne')).neg
  have hD : ∀ t ∈ Ioo (0 : ℝ) T,
      HasDerivAt (fun t => logPrimitive (s + t)) (-Real.log (s + t)) t := by
    intro t ht
    have h := (hasDerivAt_logPrimitive (hPos t (Ioo_subset_Icc_self ht))).comp t
      ((hasDerivAt_id t).const_add s)
    rw [mul_one] at h
    exact h
  simpa only [add_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hCont hD
    (ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hT] using hI))

/-- Finite logarithmic potential from one exterior side, after subtracting
its uniform background up to the same cutoff. -/
def finiteCenteredExteriorPotential {m : ℕ} (z : Fin m → ℝ) (T s : ℝ) : ℝ :=
  (∑ i, -Real.log (s + z i)) - ∫ t in (0 : ℝ)..T, -Real.log (s + t)

private def finiteCenteredExteriorDerivative {m : ℕ} (z : Fin m → ℝ) (T s : ℝ) : ℝ :=
  -(∑ i, (s + z i)⁻¹) + Real.log (s + T) - Real.log s

private theorem hasDerivAt_finiteCenteredExterior {m : ℕ} (z : Fin m → ℝ)
    {s T : ℝ} (hs : 0 < s) (hT : 0 ≤ T) (hz : ∀ i, 0 ≤ z i) :
    HasDerivAt (finiteCenteredExteriorPotential z T) (finiteCenteredExteriorDerivative z T s) s := by
  let F := fun u : ℝ => (∑ i, -Real.log (u + z i)) -
    (logPrimitive (u + T) - logPrimitive u)
  have hPrim := (hasDerivAt_logPrimitive (add_pos_of_pos_of_nonneg hs hT)).comp s
    ((hasDerivAt_id s).add_const T)
  have hPrim₀ := hasDerivAt_logPrimitive hs
  have hD : HasDerivAt (fun u => ∑ i, -Real.log (u + z i))
      (∑ i, -((s + z i)⁻¹)) s := by
    apply HasDerivAt.fun_sum
    intro i _
    have h := ((Real.hasDerivAt_log (add_pos_of_pos_of_nonneg hs (hz i)).ne').comp s
      ((hasDerivAt_id s).add_const (z i))).neg
    simp only [mul_one] at h
    exact h
  have hDF : HasDerivAt F (finiteCenteredExteriorDerivative z T s) s := by
    have h := hD.sub (hPrim.sub hPrim₀)
    convert h using 1
    · rfl
    · simp only [finiteCenteredExteriorDerivative, mul_one, Finset.sum_neg_distrib]
      ring
  apply hDF.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hs] with u hu
  simp only [finiteCenteredExteriorPotential, F, integral_neg_log_add hu hT]

private theorem integral_inv_add {s T : ℝ} (hs : 0 < s) (hT : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, (s + t)⁻¹) = Real.log (s + T) - Real.log s := by
  have hpos (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < s + t := add_pos_of_pos_of_nonneg hs ht.1
  have hC : ContinuousOn (fun t => Real.log (s + t)) (Icc 0 T) :=
    Real.continuousOn_log.comp (continuous_const.add continuous_id).continuousOn
      (fun t ht => (hpos t ht).ne')
  have hInv : ContinuousOn (fun t => (s + t)⁻¹) (Icc 0 T) :=
    (continuous_const.add continuous_id).continuousOn.inv₀ (fun t ht => (hpos t ht).ne')
  simpa only [add_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hC
    (fun t ht => by
      have h := (Real.hasDerivAt_log (hpos t (Ioo_subset_Icc_self ht)).ne').comp t
        ((hasDerivAt_id t).const_add s)
      rw [mul_one] at h
      exact h)
    (ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hT] using hInv))

private theorem neg_finiteCenteredExteriorDerivative_eq {m : ℕ}
    (z : Fin m → ℝ) {s T : ℝ} (hs : 0 < s) (hT : 0 ≤ T)
    (hz : ∀ i, z i ∈ Icc 0 T) :
    -finiteCenteredExteriorDerivative z T s =
      ((m : ℝ) - T) / (s + T) +
        ∫ t in (0 : ℝ)..T, (tupleCumulative z t - t) / (s + t) ^ 2 := by
  have hp (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < s + t := add_pos_of_pos_of_nonneg hs ht.1
  have hF : ContinuousOn (fun t => (s + t)⁻¹) (Icc 0 T) :=
    (continuous_const.add continuous_id).continuousOn.inv₀ (fun t ht => (hp t ht).ne')
  have hDf : ContinuousOn (fun t => -(1 : ℝ) / (s + t) ^ 2) (Icc 0 T) :=
    continuousOn_const.div ((continuous_const.add continuous_id).pow 2).continuousOn
      (fun t ht => pow_ne_zero _ (hp t ht).ne')
  have hDer : ∀ t ∈ Ioo (0 : ℝ) T,
      HasDerivAt (fun t => (s + t)⁻¹) (-(1 : ℝ) / (s + t) ^ 2) t := by
    intro t ht
    exact ((hasDerivAt_id t).const_add s).inv
      (hp t (Ioo_subset_Icc_self ht)).ne'
  have h := sum_sub_background_eq_cumulative (c := 1) z hT hz hF hDf hDer
  have hEq (t : ℝ) : (tupleCumulative z t - 1 * (t - 0)) * (-(1 : ℝ) / (s + t) ^ 2) =
      -((tupleCumulative z t - t) / (s + t) ^ 2) := by simp; ring
  simp_rw [hEq, intervalIntegral.integral_neg, one_mul, sub_neg_eq_add,
    ← div_eq_inv_mul, integral_inv_add hs hT, sub_zero] at h
  unfold finiteCenteredExteriorDerivative
  linarith

/-- Finite-cutoff one-side Stieltjes identity. The replacement charge
has total mass zero. The exterior boundary term keeps the signed centered
count at the finite cutoff. Interior points are at distance at least a
from the exterior endpoint. -/
theorem finiteCenteredExterior_sum_replacement {m n : ℕ} (z : Fin m → ℝ)
    (x y : Fin n → ℝ) {a L T : ℝ} (ha : 0 < a) (haL : a ≤ L) (hT : 0 ≤ T)
    (hz : ∀ i, z i ∈ Icc 0 T) (hx : ∀ i, x i ∈ Icc a L) (hy : ∀ i, y i ∈ Icc a L) :
    (∑ i, finiteCenteredExteriorPotential z T (y i)) -
        (∑ i, finiteCenteredExteriorPotential z T (x i)) =
      ∫ s in a..L, (tupleCumulative y s - tupleCumulative x s) *
        (((m : ℝ) - T) / (s + T) +
          ∫ t in (0 : ℝ)..T, (tupleCumulative z t - t) / (s + t) ^ 2) := by
  let F := finiteCenteredExteriorPotential z T
  let df := finiteCenteredExteriorDerivative z T
  have hz₀ (i : Fin m) : 0 ≤ z i := (hz i).1
  have hD (s : ℝ) (hs : s ∈ Icc a L) : HasDerivAt F (df s) s :=
    hasDerivAt_finiteCenteredExterior z (ha.trans_le hs.1) hT hz₀
  have hF : ContinuousOn F (Icc a L) := fun s hs => (hD s hs).continuousAt.continuousWithinAt
  have hPos (u : ℝ) (hu : 0 ≤ u) (s : ℝ) (hs : s ∈ Icc a L) : 0 < s + u :=
    add_pos_of_pos_of_nonneg (ha.trans_le hs.1) hu
  have hC (u : ℝ) (hu : 0 ≤ u) : ContinuousOn (fun s => Real.log (s + u)) (Icc a L) :=
    Real.continuousOn_log.comp (continuous_id.add continuous_const).continuousOn
      (fun s hs => (hPos u hu s hs).ne')
  have hC₀ : ContinuousOn Real.log (Icc a L) := by
    simpa only [add_zero] using hC 0 le_rfl
  have hInv (i : Fin m) : ContinuousOn (fun s => (s + z i)⁻¹) (Icc a L) :=
    (continuous_id.add continuous_const).continuousOn.inv₀ (fun s hs => (hPos _ (hz₀ i) s hs).ne')
  have hDf : ContinuousOn df (Icc a L) := by
    exact ((continuousOn_finsetSum Finset.univ (fun i _ => hInv i)).neg.add (hC T hT)).sub hC₀
  have hG (s : ℝ) (hs : s ∈ Ioo a L) : HasDerivAt F (df s) s := hD s (Ioo_subset_Icc_self hs)
  have hX := sum_sub_background_eq_cumulative (c := 0) x haL hx hF hDf hG
  have hY := sum_sub_background_eq_cumulative (c := 0) y haL hy hF hDf hG
  simp only [zero_mul, sub_zero] at hX hY
  have hInt : IntervalIntegrable df volume a L :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le haL] using hDf)
  calc
    _ = ∫ s in a..L, (tupleCumulative y s - tupleCumulative x s) * (-df s) := by
      rw [show (fun s => (tupleCumulative y s - tupleCumulative x s) * (-df s)) =
        (fun s => tupleCumulative x s * df s - tupleCumulative y s * df s) from by
          funext s; ring,
        intervalIntegral.integral_sub (intervalIntegrable_tupleCumulative_mul x hInt)
          (intervalIntegrable_tupleCumulative_mul y hInt), hY, hX]
      ring
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le haL] at hs
      dsimp only [df]
      rw [neg_finiteCenteredExteriorDerivative_eq z (ha.trans_le hs.1) hT hz]

end

end SineBetaDLR

end
