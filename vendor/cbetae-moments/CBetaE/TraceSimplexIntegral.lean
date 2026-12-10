/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.TraceSimplexShape
public import CBetaE.DirichletIntegral
public import CBetaE.PiDilationIntegral

/-! # Finite positive angular integrals and their exact radial homogeneity -/

@[expose] public section

open MeasureTheory Finset Set
open scoped ENNReal Classical

namespace CBetaE

noncomputable def traceSimplexKernel {n : ℕ} (delta s : ℝ) (t : Fin n → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((absoluteVandermonde (traceRow s t)) ^ (2 * delta) *
    ∏ i : Fin (n + 1), (traceRow s t i) ^ (delta - 1))

noncomputable def traceSimplexIntegral (ascending : Bool) (n : ℕ) (delta s : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in orderedTraceRegion ascending n s, traceSimplexKernel delta s t

theorem measurable_traceSimplexKernel (n : ℕ) (delta s : ℝ) :
    Measurable (@traceSimplexKernel n delta s) := by
  unfold traceSimplexKernel absoluteVandermonde traceRow
  fun_prop

theorem traceSimplexKernel_pos {n : ℕ} {delta s : ℝ} (_hd : 0 < delta) {ascending : Bool}
    {t : Fin n → ℝ} (ht : t ∈ orderedTraceRegion ascending n s) : 0 < traceSimplexKernel delta s t := by
  have hi : Function.Injective (traceRow s t) := by
    cases ascending
    · exact ht.2.injective
    · exact ht.2.injective
  apply ENNReal.ofReal_pos.mpr
  exact mul_pos (Real.rpow_pos_of_pos (absoluteVandermonde_pos hi) _)
    (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (ht.1 i) _)

theorem traceSimplexIntegral_pos (ascending : Bool) (n : ℕ) {delta : ℝ} (hd : 0 < delta) :
    0 < traceSimplexIntegral ascending n delta 1 := by
  rw [traceSimplexIntegral, setLIntegral_pos_iff (measurable_traceSimplexKernel n delta 1)]
  have he : Function.support (traceSimplexKernel delta 1) ∩ orderedTraceRegion ascending n 1 =
      orderedTraceRegion ascending n 1 := by
    apply Set.inter_eq_right.mpr
    intro t ht
    exact (traceSimplexKernel_pos hd ht).ne'
  rw [he]
  exact (isOpen_orderedTraceRegion ascending n 1).measure_pos volume
    (orderedTraceRegion_one_nonempty ascending n)

theorem traceSimplexKernel_le_dirichlet {n : ℕ} {delta : ℝ} (hd : 0 < delta)
    {t : Fin n → ℝ} (ht : t ∈ positiveSimplex n 1) :
    traceSimplexKernel delta 1 t ≤ simplexPowerKernel (fun _ => delta) delta 1 t := by
  have hp := (traceRow_positive_iff 1 t).mpr ht
  have hv := absoluteVandermonde_rpow_le_sum (traceRow 1 t) (fun i => (hp i).le) hd.le
  rw [sum_traceRow, Real.one_rpow] at hv
  have hprod : 0 ≤ ∏ i : Fin (n + 1), (traceRow 1 t i) ^ (delta - 1) :=
    (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hp i) _).le
  apply ENNReal.ofReal_le_ofReal
  change (absoluteVandermonde (traceRow 1 t)) ^ (2 * delta) *
    (∏ i : Fin (n + 1), (traceRow 1 t i) ^ (delta - 1)) ≤
      (∏ i : Fin n, (t i) ^ (delta - 1)) * (1 - ∑ i, t i) ^ (delta - 1)
  have he : (∏ i : Fin (n + 1), (traceRow 1 t i) ^ (delta - 1)) =
      (∏ i : Fin n, (t i) ^ (delta - 1)) * (1 - ∑ i, t i) ^ (delta - 1) := by
    rw [Fin.prod_univ_succ]
    simp only [traceRow_zero, traceRow_succ, mul_comm]
  exact (mul_le_mul_of_nonneg_right hv hprod).trans_eq (by rw [one_mul, he])

theorem traceSimplexIntegral_lt_top (ascending : Bool) (n : ℕ) {delta : ℝ} (hd : 0 < delta) :
    traceSimplexIntegral ascending n delta 1 < ⊤ := by
  calc
    _ ≤ ∫⁻ t in positiveSimplex n 1, simplexPowerKernel (fun _ => delta) delta 1 t := by
      exact lintegral_mono_set (orderedTraceRegion_subset_simplex ascending n 1) |>.trans
        (setLIntegral_mono' (isOpen_positiveSimplex n 1).measurableSet fun t ht => traceSimplexKernel_le_dirichlet hd ht)
    _ < ⊤ := by
      rw [lintegral_dirichlet_simplex n (fun _ => delta) (fun _ => hd) delta hd 1 zero_lt_one]
      exact ENNReal.ofReal_lt_top

@[simp] theorem traceRow_smul {n : ℕ} (s : ℝ) (t : Fin n → ℝ) :
    traceRow s (s • t) = s • traceRow 1 t := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [traceRow_zero, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    ring
  · simp only [traceRow_succ, Pi.smul_apply, smul_eq_mul]

theorem smul_mem_orderedTraceRegion_iff {n : ℕ} (ascending : Bool) {s : ℝ} (hs : 0 < s) (t : Fin n → ℝ) :
    s • t ∈ orderedTraceRegion ascending n s ↔ t ∈ orderedTraceRegion ascending n 1 := by
  simp only [orderedTraceRegion, mem_ofPred_eq, traceRow_smul, Pi.smul_apply, smul_eq_mul]
  have hp : (∀ i, 0 < s * traceRow 1 t i) ↔ ∀ i, 0 < traceRow 1 t i :=
    forall_congr' fun i => mul_pos_iff_of_pos_left hs
  rw [hp]
  apply and_congr_right
  intro _
  cases ascending <;> simp only [traceOrder, Bool.false_eq_true, ite_false, ite_true, StrictMono, StrictAnti,
    Pi.smul_apply, smul_eq_mul, mul_lt_mul_iff_right₀ hs]

/-- Exact homogeneity of the angular kernel before including the n-coordinate Jacobian. -/
theorem traceSimplexKernel_smul {n : ℕ} {delta s : ℝ} (hs : 0 < s)
    {t : Fin n → ℝ} (ht : t ∈ positiveSimplex n 1) :
    traceSimplexKernel delta s (s • t) =
      ENNReal.ofReal (s ^ (((n + 1 : ℕ) : ℝ) ^ 2 * delta - (n + 1 : ℕ))) * traceSimplexKernel delta 1 t := by
  have hp := (traceRow_positive_iff 1 t).mpr ht
  unfold traceSimplexKernel
  rw [traceRow_smul, absoluteVandermonde_rpow_smul _ hs.le]
  have he : (∏ i : Fin (n + 1), ((s • traceRow 1 t) i) ^ (delta - 1)) =
      s ^ (((n + 1 : ℕ) : ℝ) * (delta - 1)) * ∏ i : Fin (n + 1), (traceRow 1 t i) ^ (delta - 1) := by
    have hi (i : Fin (n + 1)) : ((s • traceRow 1 t) i) ^ (delta - 1) =
        s ^ (delta - 1) * (traceRow 1 t i) ^ (delta - 1) := Real.mul_rpow hs.le (hp i).le
    simp_rw [hi]
    rw [Finset.prod_mul_distrib]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← Real.rpow_mul_natCast hs.le]
    congr 2
    ring
  rw [he, ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hs _).le]
  apply congrArg ENNReal.ofReal
  have hexp : ((n + 1) * ((n + 1) - 1) : ℕ) = (n + 1) * n := by simp only [Nat.add_sub_cancel]
  rw [hexp]
  have hpow : s ^ (((n + 1) * n : ℕ) * delta) * s ^ (((n + 1 : ℕ) : ℝ) * (delta - 1)) =
      s ^ (((n + 1 : ℕ) : ℝ) ^ 2 * delta - (n + 1 : ℕ)) := by
    rw [← Real.rpow_add hs]
    congr 1
    push_cast
    ring
  calc
    _ = (s ^ (((n + 1) * n : ℕ) * delta) * s ^ (((n + 1 : ℕ) : ℝ) * (delta - 1))) *
        ((absoluteVandermonde (traceRow 1 t)) ^ (2 * delta) * ∏ i, (traceRow 1 t i) ^ (delta - 1)) := by ring
    _ = _ := by rw [hpow]

end CBetaE

end
