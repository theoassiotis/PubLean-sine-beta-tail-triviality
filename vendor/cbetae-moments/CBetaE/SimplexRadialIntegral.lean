/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.TraceCoordinates
public import CBetaE.DirichletIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! # Exact radial integration in a positive simplex -/

@[expose] public section

open MeasureTheory Finset Set
open scoped ENNReal Classical

namespace CBetaE

theorem traceRow_mem_positiveSimplex {n : ℕ} (L s : ℝ) (t : Fin n → ℝ) :
    traceRow s t ∈ positiveSimplex (n + 1) L ↔ s ∈ Ioo 0 L ∧ t ∈ positiveSimplex n s := by
  simp only [positiveSimplex, mem_ofPred_eq, Fin.forall_fin_succ, traceRow_zero, traceRow_succ, sum_traceRow]
  constructor
  · rintro ⟨⟨h₀, ht⟩, hL⟩
    have hsum : 0 ≤ ∑ i, t i := Finset.sum_nonneg fun i _ => (ht i).le
    exact ⟨⟨by linarith, hL⟩, ht, by linarith⟩
  · rintro ⟨⟨_, hL⟩, ht, hs⟩
    exact ⟨⟨sub_pos.mpr hs, ht⟩, hL⟩

/-- The radial density is a one-variable power with exponent sum(a)+p-1.
Angular integrability is supplied by the proved Dirichlet theorem. -/
theorem lintegral_simplex_radial (n : ℕ) (a : Fin (n + 1) → ℝ) (ha : ∀ i, 0 < a i)
    (L : ℝ) (p : ℝ) :
    (∫⁻ v in positiveSimplex (n + 1) L,
      ENNReal.ofReal ((∏ i, (v i) ^ (a i - 1)) * (∑ i, v i) ^ p)) =
      ENNReal.ofReal ((∏ i, Real.Gamma (a i)) / Real.Gamma (∑ i, a i)) *
        ∫⁻ s : ℝ in Ioo 0 L, ENNReal.ofReal (s ^ ((∑ i, a i) + p - 1)) := by
  let C : ℝ := (∏ i, Real.Gamma (a i)) / Real.Gamma (∑ i, a i)
  have hA : 0 < ∑ i, a i := Finset.sum_pos (fun i _ => ha i) Finset.univ_nonempty
  have hC : 0 < C := div_pos (Finset.prod_pos fun i _ => Real.Gamma_pos_of_pos (ha i)) (Real.Gamma_pos_of_pos hA)
  have hf : Measurable (fun v : Fin (n + 1) → ℝ =>
      ENNReal.ofReal ((∏ i, (v i) ^ (a i - 1)) * (∑ i, v i) ^ p)) := by fun_prop
  rw [← lintegral_indicator (isOpen_positiveSimplex (n + 1) L).measurableSet,
    lintegral_traceRow _ (hf.indicator (isOpen_positiveSimplex (n + 1) L).measurableSet),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr
  intro s
  by_cases hs : s ∈ Ioo 0 L
  · rw [indicator_of_mem hs]
    have he : (fun t : Fin n → ℝ =>
        (positiveSimplex (n + 1) L).indicator
          (fun v => ENNReal.ofReal ((∏ i, (v i) ^ (a i - 1)) * (∑ i, v i) ^ p)) (traceRow s t)) =
        fun t => ENNReal.ofReal (s ^ p) *
          (positiveSimplex n s).indicator (simplexPowerKernel (fun i => a i.succ) (a 0) s) t := by
      funext t
      by_cases ht : t ∈ positiveSimplex n s
      · rw [indicator_of_mem ((traceRow_mem_positiveSimplex L s t).mpr ⟨hs, ht⟩), indicator_of_mem ht, simplexPowerKernel,
          ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hs.1 _).le]
        apply congrArg ENNReal.ofReal
        simp only [Fin.prod_univ_succ, traceRow_zero, traceRow_succ, sum_traceRow]
        ring
      · rw [indicator_of_notMem (by intro h; exact ht ((traceRow_mem_positiveSimplex L s t).mp h).2),
          indicator_of_notMem ht, mul_zero]
    rw [he, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_indicator (isOpen_positiveSimplex n s).measurableSet,
      lintegral_dirichlet_simplex n (fun i => a i.succ) (fun i => ha i.succ) (a 0) (ha 0) s hs.1]
    have hsum : (∑ i : Fin n, a i.succ) + a 0 = ∑ i, a i := by rw [Fin.sum_univ_succ]; ring
    have hprod : (∏ i : Fin n, Real.Gamma (a i.succ)) * Real.Gamma (a 0) = ∏ i, Real.Gamma (a i) := by
      rw [Fin.prod_univ_succ]; ring
    rw [hsum, hprod, ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hs.1 _).le,
      ← ENNReal.ofReal_mul hC.le]
    apply congrArg ENNReal.ofReal
    change s ^ p * (s ^ ((∑ i, a i) - 1) * C) = C * s ^ ((∑ i, a i) + p - 1)
    rw [← mul_assoc, ← Real.rpow_add hs.1,
      show p + ((∑ i, a i) - 1) = (∑ i, a i) + p - 1 by ring]
    ring
  · rw [indicator_of_notMem hs]
    have he : (fun t : Fin n → ℝ =>
        (positiveSimplex (n + 1) L).indicator
          (fun v => ENNReal.ofReal ((∏ i, (v i) ^ (a i - 1)) * (∑ i, v i) ^ p)) (traceRow s t)) = 0 := by
      funext t
      exact indicator_of_notMem (by intro h; exact hs ((traceRow_mem_positiveSimplex L s t).mp h).1) _
    rw [he]
    exact lintegral_zero

/-- The one-dimensional radial criterion, including logarithmic divergence at -1. -/
theorem lintegral_rpow_lt_top_iff {L p : ℝ} (hL : 0 < L) :
    (∫⁻ s : ℝ in Ioo 0 L, ENNReal.ofReal (s ^ p)) < ⊤ ↔ -1 < p := by
  have hm : AEStronglyMeasurable (fun s : ℝ => s ^ p) (volume.restrict (Ioo 0 L)) := by
    apply Measurable.aestronglyMeasurable
    fun_prop
  have hn : 0 ≤ᵐ[volume.restrict (Ioo 0 L)] (fun s : ℝ => s ^ p) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact (Real.rpow_pos_of_pos hs.1 _).le
  have hi : ((∫⁻ s : ℝ in Ioo 0 L, ENNReal.ofReal (s ^ p)) < ⊤) ↔
      IntegrableOn (fun s : ℝ => s ^ p) (Ioo 0 L) := by
    constructor
    · intro h
      exact ⟨hm, (hasFiniteIntegral_iff_ofReal hn).mpr h⟩
    · intro h
      exact (hasFiniteIntegral_iff_ofReal hn).mp h.hasFiniteIntegral
  exact hi.trans (intervalIntegral.integrableOn_Ioo_rpow_iff hL)

theorem lintegral_simplex_radial_lt_top_iff (n : ℕ) (a : Fin (n + 1) → ℝ)
    (ha : ∀ i, 0 < a i) {L : ℝ} (hL : 0 < L) (p : ℝ) :
    (∫⁻ v in positiveSimplex (n + 1) L,
      ENNReal.ofReal ((∏ i, (v i) ^ (a i - 1)) * (∑ i, v i) ^ p)) < ⊤ ↔
        0 < (∑ i, a i) + p := by
  rw [lintegral_simplex_radial n a ha L p]
  have hC : 0 < (∏ i, Real.Gamma (a i)) / Real.Gamma (∑ i, a i) := div_pos
    (Finset.prod_pos fun i _ => Real.Gamma_pos_of_pos (ha i))
    (Real.Gamma_pos_of_pos (Finset.sum_pos (fun i _ => ha i) Finset.univ_nonempty))
  have hzero : ENNReal.ofReal ((∏ i, Real.Gamma (a i)) / Real.Gamma (∑ i, a i)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hC).ne'
  constructor
  · intro h
    have hfin : (∫⁻ s : ℝ in Ioo 0 L, ENNReal.ofReal (s ^ ((∑ i, a i) + p - 1))) < ⊤ := by
      rcases ENNReal.mul_lt_top_iff.mp h with h | h | h
      · exact h.2
      · exact False.elim (hzero h)
      · rw [h]; exact ENNReal.zero_lt_top
    have hrad := (lintegral_rpow_lt_top_iff hL).mp hfin
    linarith
  · intro h
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((lintegral_rpow_lt_top_iff hL).mpr (by linarith))

end CBetaE

end
