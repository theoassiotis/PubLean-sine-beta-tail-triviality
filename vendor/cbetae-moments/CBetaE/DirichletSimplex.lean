/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.BetaKernelIntegral
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Constructions.Pi

/-! # Positive simplices and their Dirichlet power kernels -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace CBetaE

/-- The free-coordinate simplex, with the final coordinate L-sum(x) eliminated. -/
def positiveSimplex (n : ℕ) (L : ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 < x i) ∧ ∑ i, x i < L}

/-- The nonnegative Dirichlet kernel on the simplex with last exponent b-1. -/
noncomputable def simplexPowerKernel {n : ℕ} (a : Fin n → ℝ) (b L : ℝ)
    (x : Fin n → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((∏ i, (x i) ^ (a i - 1)) * (L - ∑ i, x i) ^ (b - 1))

theorem isOpen_positiveSimplex (n : ℕ) (L : ℝ) : IsOpen (positiveSimplex n L) := by
  have he : positiveSimplex n L =
      (⋂ i : Fin n, {x | 0 < x i}) ∩ {x | (∑ i : Fin n, x i) < L} := by
    ext x; simp only [positiveSimplex, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [he]
  exact (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)).inter
    (isOpen_lt (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)

theorem measurable_simplexPowerKernel {n : ℕ} (a : Fin n → ℝ) (b L : ℝ) :
    Measurable (simplexPowerKernel a b L) := by
  unfold simplexPowerKernel
  fun_prop

theorem cons_mem_positiveSimplex {n : ℕ} {L t : ℝ} {x : Fin n → ℝ} :
    Fin.cons t x ∈ positiveSimplex (n + 1) L ↔
      t ∈ Ioo 0 L ∧ x ∈ positiveSimplex n (L - t) := by
  simp only [positiveSimplex, mem_ofPred_eq, Fin.forall_fin_succ, Fin.cons_zero,
    Fin.cons_succ, Fin.sum_univ_succ, mem_Ioo]
  constructor
  · rintro ⟨⟨ht, hx⟩, hs⟩
    have hn : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ => (hx i).le
    exact ⟨⟨ht, by linarith⟩, hx, by linarith⟩
  · rintro ⟨⟨ht, _⟩, hx, hs⟩
    exact ⟨⟨ht, hx⟩, by linarith⟩

theorem simplexPowerKernel_cons {n : ℕ} (a : Fin (n + 1) → ℝ) (b L : ℝ)
    {t : ℝ} (ht : 0 < t) (x : Fin n → ℝ) :
    simplexPowerKernel a b L (Fin.cons t x) =
      ENNReal.ofReal (t ^ (a 0 - 1)) * simplexPowerKernel (fun i => a i.succ) b (L - t) x := by
  simp only [simplexPowerKernel, Fin.sum_univ_succ, Fin.prod_univ_succ,
    Fin.cons_zero, Fin.cons_succ]
  rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos ht _).le]
  congr 1
  rw [show L - (t + ∑ i, x i) = L - t - ∑ i, x i by ring]
  ring

/-- Tonelli with the first coordinate separated from a finite real product. -/
theorem lintegral_fin_cons {n : ℕ} (f : (Fin (n + 1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x) = ∫⁻ t : ℝ, ∫⁻ x : Fin n → ℝ, f (Fin.cons t x) := by
  have h := ((measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => volume (α := ℝ)) 0).symm).lintegral_comp hf
  have hmeas : Measurable (fun p : ℝ × (Fin n → ℝ) => f (Fin.cons p.1 p.2)) := by
    apply hf.comp
    exact Measurable.of_eval fun i => Fin.cases measurable_fst
      (fun j => (measurable_pi_apply j).comp measurable_snd) i
  have he : (∫⁻ x, f x) = ∫⁻ p : ℝ × (Fin n → ℝ), f (Fin.cons p.1 p.2) := by
    rw [Measure.volume_eq_prod ℝ (Fin n → ℝ)]
    simpa only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
      Fin.insertNth_zero, Fin.zero_succAbove, cast_eq, Function.comp_def, ← volume_pi] using h.symm
  rw [he]
  exact lintegral_prod _ hmeas.aemeasurable

theorem simplex_indicator_cons {n : ℕ} (a : Fin (n + 1) → ℝ) (b L t : ℝ)
    (x : Fin n → ℝ) :
    (positiveSimplex (n + 1) L).indicator (simplexPowerKernel a b L) (Fin.cons t x) =
      (Ioo 0 L).indicator (fun t => ENNReal.ofReal (t ^ (a 0 - 1)) *
        (positiveSimplex n (L - t)).indicator
          (simplexPowerKernel (fun i => a i.succ) b (L - t)) x) t := by
  classical
  by_cases ht : t ∈ Ioo 0 L
  · rw [indicator_of_mem ht]
    by_cases hx : x ∈ positiveSimplex n (L - t)
    · rw [indicator_of_mem ((cons_mem_positiveSimplex).mpr ⟨ht, hx⟩), indicator_of_mem hx]
      exact simplexPowerKernel_cons a b L ht.1 x
    · rw [indicator_of_notMem (by
        intro h; exact hx ((cons_mem_positiveSimplex).mp h).2), indicator_of_notMem hx, mul_zero]
  · rw [indicator_of_notMem ht, indicator_of_notMem (by
      intro h; exact ht ((cons_mem_positiveSimplex).mp h).1)]

/-- Integrate the tail of a positive simplex before its first coordinate. -/
theorem lintegral_simplex_cons {n : ℕ} (a : Fin (n + 1) → ℝ) (b L : ℝ) :
    (∫⁻ x in positiveSimplex (n + 1) L, simplexPowerKernel a b L x) =
      ∫⁻ t in Ioo 0 L, ENNReal.ofReal (t ^ (a 0 - 1)) *
        ∫⁻ x in positiveSimplex n (L - t), simplexPowerKernel (fun i => a i.succ) b (L - t) x := by
  classical
  rw [← lintegral_indicator (isOpen_positiveSimplex (n + 1) L).measurableSet,
    lintegral_fin_cons _ ((measurable_simplexPowerKernel a b L).indicator
      (isOpen_positiveSimplex (n + 1) L).measurableSet),
    ← lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr
  intro t
  simp_rw [simplex_indicator_cons]
  by_cases ht : t ∈ Ioo 0 L
  · simp only [indicator_of_mem ht]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_indicator (isOpen_positiveSimplex n (L - t)).measurableSet]
  · simp only [indicator_of_notMem ht, lintegral_zero]

end CBetaE

end
