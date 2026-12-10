module

public import SineBetaMom.BrownianUniformMeshConvergence
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

/-- Probability convergence to zero is preserved under domination by a
common almost surely finite, possibly unrecorded, random multiplier. -/
theorem tendstoInMeasure_zero_of_ae_mul_majorant
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f g : ℕ → Ω → ℝ}
    (hf : ∀ n, AEMeasurable (f n) μ) (hg : ∀ n, AEMeasurable (g n) μ)
    (hG : TendstoInMeasure μ g atTop (fun _ => 0))
    (hB : ∀ᵐ ω ∂μ, ∃ R : ℝ, ∀ n, |f n ω| ≤ R * |g n ω|) :
    TendstoInMeasure μ f atTop (fun _ => 0) := by
  let R (m : ℕ) : ℝ := (m:ℝ)+1
  let bad (m : ℕ) : Set Ω := ⋃ n : ℕ, {ω | R m * |g n ω| < |f n ω|}
  have hBad (m : ℕ) (ω : Ω) : ω ∈ bad m ↔ ∃ n, R m*|g n ω| < |f n ω| := by
    simp only [bad,mem_iUnion,mem_ofPred_eq]
  have hMeas (m : ℕ) : NullMeasurableSet (bad m) μ :=
    NullMeasurableSet.iUnion fun n => nullMeasurableSet_lt
      ((continuous_abs.measurable.comp_aemeasurable (hg n)).const_mul (R m))
      (continuous_abs.measurable.comp_aemeasurable (hf n))
  have hAnti : Antitone bad := by
    intro m k hmk ω hω
    obtain ⟨n,hn⟩ := (hBad k ω).mp hω
    have hR : R m ≤ R k := add_le_add (Nat.cast_le.mpr hmk) le_rfl
    exact (hBad m ω).mpr ⟨n,(mul_le_mul_of_nonneg_right hR (abs_nonneg _)).trans_lt hn⟩
  have hNull : μ (⋂ m, bad m) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hB] with ω hω
    obtain ⟨C,hC⟩ := hω
    obtain ⟨m,hm⟩ := exists_nat_ge C
    intro hI
    obtain ⟨n,hn⟩ := (hBad m ω).mp (mem_iInter.mp hI m)
    have hR : C ≤ R m := hm.trans (by dsimp only [R]; linarith)
    exact (not_lt_of_ge ((hC n).trans (mul_le_mul_of_nonneg_right hR (abs_nonneg _)))) hn
  have hTail : Tendsto (fun m => μ (bad m)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := μ) (s := bad) hMeas hAnti ⟨0,measure_ne_top _ _⟩
    simpa only [Function.comp_def,hNull] using h
  rw [tendstoInMeasure_iff_norm] at hG ⊢
  simp only [sub_zero,Real.norm_eq_abs] at hG ⊢
  intro ε hε
  apply ENNReal.tendsto_atTop_zero.mpr
  intro η hη
  have hη₂ : 0 < η/2 := ENNReal.div_pos hη.ne' (by simp)
  obtain ⟨m,hm⟩ := ENNReal.tendsto_atTop_zero.mp hTail (η/2) hη₂
  have hRp : 0 < R m := by dsimp [R]; positivity
  obtain ⟨N,hN⟩ := ENNReal.tendsto_atTop_zero.mp (hG (ε/(R m)) (div_pos hε hRp)) (η/2) hη₂
  refine ⟨N,fun n hn => ?_⟩
  have hInc : {ω | ε ≤ |f n ω|} ⊆ {ω | ε / R m ≤ |g n ω|} ∪ bad m := by
    intro ω hω
    by_cases hωB : ω ∈ bad m
    · exact Or.inr hωB
    · have hLe : |f n ω| ≤ R m*|g n ω| :=
        le_of_not_gt fun h => hωB ((hBad m ω).mpr ⟨n,h⟩)
      apply Or.inl
      change ε / R m ≤ |g n ω|
      rw [div_le_iff₀ hRp,mul_comm]
      exact hω.trans hLe
  calc
    _ ≤ μ ({ω | ε / R m ≤ |g n ω|} ∪ bad m) := measure_mono hInc
    _ ≤ μ {ω | ε / R m ≤ |g n ω|} + μ (bad m) := measure_union_le _ _
    _ ≤ η/2 + η/2 := add_le_add (hN n hn) (hm m le_rfl)
    _ = η := ENNReal.add_halves η

end SineBetaMom

end
