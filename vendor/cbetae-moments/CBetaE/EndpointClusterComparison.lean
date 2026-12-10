/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.VandermondeBlocks
public import CBetaE.OrderedConeIntegral
public import CBetaE.Lemma35

/-! # Comparing the source kernel with its two endpoint-cluster factors -/

@[expose] public section

open Finset
open scoped ENNReal

namespace CBetaE

noncomputable def endpointComplementProduct {q : ℕ} (delta : ℝ) (u : Fin q → ℝ) : ℝ :=
  ∏ i, (1 - u i) ^ (delta - 1)

noncomputable def endpointCrossProduct {q : ℕ} (u v : Fin q → ℝ) : ℝ :=
  ∏ i, ∏ j, |(1 - u i) - v j|

theorem selbergKernel_endpoint_factorisation {q : ℕ} (delta : ℝ) (u v : Fin q → ℝ)
    (hu : ∀ i, 0 < u i ∧ u i < 1) (hv : ∀ i, 0 < v i ∧ v i < 1) :
    selbergKernel delta delta delta (Fin.append (fun i => 1 - u i) v) =
      (clusterPowerKernel delta u * clusterPowerKernel delta v) * ENNReal.ofReal
        ((endpointCrossProduct u v) ^ (2 * delta) *
          (endpointComplementProduct delta u * endpointComplementProduct delta v)) := by
  have hU := absoluteVandermonde_nonneg u
  have hV := absoluteVandermonde_nonneg v
  have hX : 0 ≤ endpointCrossProduct u v := Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => abs_nonneg _
  have hpU : 0 ≤ (absoluteVandermonde u) ^ (2 * delta) * ∏ i, (u i) ^ (delta - 1) :=
    mul_nonneg (Real.rpow_nonneg hU _) (Finset.prod_nonneg fun i _ => (Real.rpow_pos_of_pos (hu i).1 _).le)
  have hpV : 0 ≤ (absoluteVandermonde v) ^ (2 * delta) * ∏ i, (v i) ^ (delta - 1) :=
    mul_nonneg (Real.rpow_nonneg hV _) (Finset.prod_nonneg fun i _ => (Real.rpow_pos_of_pos (hv i).1 _).le)
  rw [selbergKernel, clusterPowerKernel, clusterPowerKernel,
    ← ENNReal.ofReal_mul hpU, ← ENNReal.ofReal_mul (mul_nonneg hpU hpV)]
  apply congrArg ENNReal.ofReal
  rw [absoluteVandermonde_append, absoluteVandermonde_const_sub]
  change (absoluteVandermonde u * absoluteVandermonde v * endpointCrossProduct u v) ^ (2 * delta) *
    selbergEndpointProduct delta delta (Fin.append (fun i => 1 - u i) v) = _
  rw [Real.mul_rpow (mul_nonneg hU hV) hX, Real.mul_rpow hU hV]
  have he : selbergEndpointProduct delta delta (Fin.append (fun i => 1 - u i) v) =
      (∏ i, (u i) ^ (delta - 1)) * (∏ i, (v i) ^ (delta - 1)) *
        (endpointComplementProduct delta u * endpointComplementProduct delta v) := by
    unfold selbergEndpointProduct endpointComplementProduct
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right, sub_sub_cancel]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    ring
  rw [he]
  ring

theorem endpointComplementProduct_bounds {q : ℕ} {delta eps : ℝ} (hd : delta ≤ 1)
    (_he : 0 ≤ eps) (he' : eps < 1) (u : Fin q → ℝ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ eps) :
    1 ≤ endpointComplementProduct delta u ∧
      endpointComplementProduct delta u ≤ ((1 - eps) ^ (delta - 1)) ^ q := by
  have hbase : 0 < 1 - eps := sub_pos.mpr he'
  have hterm (i : Fin q) : 1 ≤ (1 - u i) ^ (delta - 1) ∧
      (1 - u i) ^ (delta - 1) ≤ (1 - eps) ^ (delta - 1) := by
    have hi : 0 < 1 - u i := by linarith [(hu i).2]
    exact ⟨Real.one_le_rpow_of_pos_of_le_one_of_nonpos hi (by linarith [(hu i).1]) (by linarith),
      Real.rpow_le_rpow_of_nonpos hbase (by linarith [(hu i).2]) (by linarith)⟩
  constructor
  · exact Finset.one_le_prod₀ (fun i _ => (hterm i).1)
  · calc
      _ ≤ ∏ _i : Fin q, (1 - eps) ^ (delta - 1) := by
        exact Finset.prod_le_prod₀ (fun i _ => (hterm i).1.trans' zero_le_one) (fun i _ => (hterm i).2)
      _ = _ := by simp

/-- Uniform comparison on a corner neighbourhood. The constants remain
strictly positive at every positive delta and do not depend on the point. -/
theorem selbergKernel_endpoint_bounds {q : ℕ} {delta eps : ℝ} (hd : 0 < delta) (hd' : delta ≤ 1)
    (he : 0 ≤ eps) (he' : eps < 1 / 2) (u v : Fin q → ℝ)
    (hu : ∀ i, 0 < u i ∧ u i ≤ eps) (hv : ∀ i, 0 < v i ∧ v i ≤ eps) :
    ENNReal.ofReal (((1 - 2 * eps) ^ (q * q)) ^ (2 * delta)) *
        (clusterPowerKernel delta u * clusterPowerKernel delta v) ≤
      selbergKernel delta delta delta (Fin.append (fun i => 1 - u i) v) ∧
    selbergKernel delta delta delta (Fin.append (fun i => 1 - u i) v) ≤
      ENNReal.ofReal ((((1 - eps) ^ (delta - 1)) ^ q) ^ 2) *
        (clusterPowerKernel delta u * clusterPowerKernel delta v) := by
  have hu' : ∀ i, 0 < u i ∧ u i < 1 := fun i => ⟨(hu i).1, (hu i).2.trans_lt (by linarith)⟩
  have hv' : ∀ i, 0 < v i ∧ v i < 1 := fun i => ⟨(hv i).1, (hv i).2.trans_lt (by linarith)⟩
  have hC := endpoint_cross_bounds he he' (fun i => ⟨(hu i).1.le, (hu i).2⟩) (fun i => ⟨(hv i).1.le, (hv i).2⟩)
  have hU := endpointComplementProduct_bounds hd' he (by linarith) u (fun i => ⟨(hu i).1.le, (hu i).2⟩)
  have hV := endpointComplementProduct_bounds hd' he (by linarith) v (fun i => ⟨(hv i).1.le, (hv i).2⟩)
  have hX : 0 ≤ endpointCrossProduct u v := Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => abs_nonneg _
  have hR : 0 ≤ (endpointCrossProduct u v) ^ (2 * delta) := Real.rpow_nonneg hX _
  have hlow : ((1 - 2 * eps) ^ (q * q)) ^ (2 * delta) ≤
      (endpointCrossProduct u v) ^ (2 * delta) * (endpointComplementProduct delta u * endpointComplementProduct delta v) := by
    have hcross := Real.rpow_le_rpow (pow_nonneg (by linarith) _) hC.1 (by positivity : 0 ≤ 2 * delta)
    exact hcross.trans (le_mul_of_one_le_right hR (one_le_mul_of_one_le_of_one_le hU.1 hV.1))
  have hupp : (endpointCrossProduct u v) ^ (2 * delta) *
      (endpointComplementProduct delta u * endpointComplementProduct delta v) ≤ (((1 - eps) ^ (delta - 1)) ^ q) ^ 2 := by
    have hcross : (endpointCrossProduct u v) ^ (2 * delta) ≤ 1 := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow hX hC.2 (by positivity : 0 ≤ 2 * delta)
    have hcomp := mul_le_mul hU.2 hV.2 (zero_le_one.trans hV.1)
      (pow_nonneg (Real.rpow_nonneg (by linarith) _) _)
    exact (mul_le_mul hcross hcomp (mul_nonneg (zero_le_one.trans hU.1) (zero_le_one.trans hV.1)) zero_le_one).trans_eq
      (by rw [one_mul, pow_two])
  rw [selbergKernel_endpoint_factorisation delta u v hu' hv', mul_comm (clusterPowerKernel delta u * clusterPowerKernel delta v)]
  exact ⟨mul_le_mul_left (ENNReal.ofReal_le_ofReal hlow) _, mul_le_mul_left (ENNReal.ofReal_le_ofReal hupp) _⟩

end CBetaE

end
