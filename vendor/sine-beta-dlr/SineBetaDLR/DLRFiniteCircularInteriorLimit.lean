module

public import SineBetaDLR.DLRFiniteCircularDensity
public import SineBetaDLR.DLRWindowDescentNormalization
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! # Uniform interior log-sine correction on a fixed count fibre -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators Topology

namespace SineBetaDLR
noncomputable section

/-- The total logarithmic normalization over the unordered distinct pairs. -/
def finiteCircularPairShift (N j : ℕ) : ℝ :=
  ((j : ℝ) ^ 2 - (j : ℝ)) / 2 * periodicNormalization (N : ℝ)

private theorem periodicLogSineKernel_sub_logKernel (N : ℕ) (hN : 0 < N) {z : ℝ}
    (hz : z ≠ 0) (hSinc : 0 < Real.sinc (Real.pi * z / (N : ℝ))) :
    periodicLogSineKernel (N : ℝ) z - periodicNormalization (N : ℝ) - logKernel z =
      -Real.log (Real.sinc (Real.pi * z / (N : ℝ))) := by
  let t := Real.pi * z / (N : ℝ)
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have ht : t ≠ 0 := div_ne_zero (mul_ne_zero Real.pi_ne_zero hz) hn.ne'
  have hsin : Real.sin t = t * Real.sinc t := by
    rw [Real.sinc_of_ne_zero ht]
    field_simp
  have hChord : |2 * Real.sin t| = |z| * (2 * Real.pi / (N : ℝ)) * Real.sinc t := by
    rw [hsin, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hSinc]
    dsimp [t]
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hn]
    ring
  unfold periodicLogSineKernel periodicNormalization logKernel
  change -Real.log |2 * Real.sin t| - Real.log ((N : ℝ) / (2 * Real.pi)) -
    -Real.log |z| = -Real.log (Real.sinc t)
  rw [hChord,
    Real.log_mul (mul_ne_zero (abs_ne_zero.mpr hz) (div_ne_zero Real.two_pi_pos.ne' hn.ne')) hSinc.ne',
    Real.log_mul (abs_ne_zero.mpr hz) (div_ne_zero Real.two_pi_pos.ne' hn.ne'),
    Real.log_div Real.two_pi_pos.ne' hn.ne', Real.log_div hn.ne' Real.two_pi_pos.ne']
  ring

private theorem eventually_finiteCircular_sincError (D : ℝ)
    {a : ℝ} (ha : 0 < a) :
    ∀ᶠ N : ℕ in atTop, 0 < N ∧ ∀ z : ℝ, |z| ≤ D →
      0 < Real.sinc (Real.pi * z / (N : ℝ)) ∧
        |Real.log (Real.sinc (Real.pi * z / (N : ℝ)))| < a := by
  have h₁ : ContinuousAt Real.sinc 0 := Real.continuous_sinc.continuousAt
  have h₂ : ContinuousAt (fun t => Real.log (Real.sinc t)) 0 :=
    (Real.continuousAt_log (by simp : Real.sinc 0 ≠ 0)).comp h₁
  obtain ⟨δ₁, hδ₁, hD₁⟩ := Metric.continuousAt_iff.mp h₁ (1 / 2) (by norm_num)
  obtain ⟨δ₂, hδ₂, hD₂⟩ := Metric.continuousAt_iff.mp h₂ a ha
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.pi * D / δ)
  filter_upwards [eventually_ge_atTop (max 1 n)] with N hN
  have hN₀ : 0 < N := (le_max_left 1 n).trans hN
  have hRN : (0 : ℝ) < N := Nat.cast_pos.mpr hN₀
  refine ⟨hN₀, ?_⟩
  intro z hz
  have hNd : Real.pi * D < (N : ℝ) * δ :=
    ((div_lt_iff₀ hδ).mp hn).trans_le (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr ((le_max_right 1 n).trans hN)) hδ.le)
  have hdist : dist (Real.pi * z / (N : ℝ)) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hRN,
      div_lt_iff₀ hRN, mul_comm δ]
    exact (mul_le_mul_of_nonneg_left hz Real.pi_pos.le).trans_lt hNd
  have hSinc := hD₁ (hdist.trans_le (min_le_left _ _))
  have hLog := hD₂ (hdist.trans_le (min_le_right _ _))
  rw [Real.dist_eq, Real.sinc_zero] at hSinc
  refine ⟨by linarith [(abs_lt.mp hSinc).1], ?_⟩
  simpa [Real.dist_eq] using hLog

private theorem finiteCircular_ofTuple_injective_of_simple {j : ℕ} (u : Fin j → ℝ)
    (hu : (Configuration.ofTuple u).Simple) : Function.Injective u := by
  intro i k hik
  by_contra hne
  have hi : (Measure.dirac (u i) : Measure ℝ) {u i} = 1 :=
    Measure.dirac_apply_of_mem (mem_singleton (u i))
  have hk : (Measure.dirac (u k) : Measure ℝ) {u i} = 1 :=
    Measure.dirac_apply_of_mem (by simp [hik])
  have hle : (2 : ℝ≥0∞) ≤ (Configuration.ofTuple u).measure {u i} := calc
    _ = ∑ z ∈ ({i, k} : Finset (Fin j)), (Measure.dirac (u z) : Measure ℝ) {u i} := by
      rw [Finset.sum_insert (by simpa using hne), Finset.sum_singleton, hi, hk]
      norm_num
    _ ≤ ∑ z, (Measure.dirac (u z) : Measure ℝ) {u i} := by
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = _ := by rw [Configuration.ofTuple, Measure.finsetSum_apply]
  have : (2 : ℝ≥0∞) ≤ 1 := hle.trans (hu (u i))
  norm_num at this

private theorem finiteCircular_orderedDistinct_const (j : ℕ) (c : ℝ) :
    (∑ i : Fin j, ∑ k : Fin j, if i = k then 0 else c) = ((j : ℝ) ^ 2 - (j : ℝ)) * c := by
  have hrow (i : Fin j) : (∑ k : Fin j, if i = k then 0 else c) = (j : ℝ) * c - c := by
    calc
      _ = ∑ k : Fin j, (c - if i = k then c else 0) := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases hik : i = k <;> simp [hik]
      _ = _ := by rw [Finset.sum_sub_distrib]; simp [nsmul_eq_mul]
  simp_rw [hrow]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem finiteCircular_abs_doubleSum_le {j : ℕ} (f : Fin j → Fin j → ℝ) (b : ℝ)
    (hf : ∀ i k, |f i k| ≤ b) : |∑ i, ∑ k, f i k| ≤ (j : ℝ) ^ 2 * b := by
  calc
    _ ≤ ∑ i, |∑ k, f i k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ k, |f i k| := Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : Fin j, ∑ _k : Fin j, b :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun k _ => hf i k))
    _ = _ := by simp [nsmul_eq_mul, pow_two, mul_assoc]

/-- Interior log-sine energy, after the count-dependent constant is removed,
converges uniformly on the simple configurations of any fixed bounded fibre. -/
theorem finiteCircularHamiltonian_uniform_to_log (Λ : Window) (j : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ η ∈ Configuration.fibre Λ.carrier j, η.Simple →
        |finiteCircularHamiltonian N Λ η - finiteCircularPairShift N j -
          (interiorHamiltonian Λ η).toReal| < ε := by
  intro ε hε
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp Λ.bounded
  let b := ε / (1 + (j : ℝ) ^ 2)
  have hb : 0 < b := div_pos hε (by positivity)
  filter_upwards [eventually_finiteCircular_sincError (2 * |R|) hb] with N hN η hη hs
  obtain ⟨x, he⟩ := Configuration.exists_tuple_of_mem_fibre Λ.measurable hη
  let u : Fin j → ℝ := fun i => x i
  have hu : ∀ i, u i ∈ Λ.carrier := fun i => (x i).2
  have hi : Function.Injective u := finiteCircular_ofTuple_injective_of_simple u (he.symm ▸ hs)
  let c := periodicNormalization (N : ℝ)
  let err (i k : Fin j) := periodicLogSineKernel (N : ℝ) (u i - u k) -
    (if i = k then 0 else c) - logKernel (u i - u k)
  have hErr (i k : Fin j) : |err i k| ≤ b := by
    by_cases hik : i = k
    · subst k
      simp [err, logKernel, periodicLogSineKernel, hb.le]
    · have hz : u i - u k ≠ 0 := sub_ne_zero.mpr (fun h => hik (hi h))
      have hu' (i : Fin j) : |u i| ≤ R := by simpa [Real.norm_eq_abs] using hR (u i) (hu i)
      have hD : |u i - u k| ≤ 2 * |R| := by
        linarith [abs_sub (u i) (u k), hu' i, hu' k, le_abs_self R]
      obtain ⟨hp, ha⟩ := hN.2 _ hD
      simp only [err, hik, ite_false]
      rw [periodicLogSineKernel_sub_logKernel N hN.1 hz hp, abs_neg]
      exact ha.le
  have he' : Configuration.ofTuple u = η := he
  have hRestr : (Configuration.ofTuple u).measure.restrict Λ.carrier = (Configuration.ofTuple u).measure :=
    Measure.restrict_eq_self_of_ae_mem (ofTuple_mem_fibre u hu).1
  have hSimple : (Configuration.ofTuple u).Simple := he'.symm ▸ hs
  have hEnergy : finiteCircularHamiltonian N Λ η - finiteCircularPairShift N j -
      (interiorHamiltonian Λ η).toReal = (1 / 2 : ℝ) * (∑ i, ∑ k, err i k) := by
    rw [← he', finiteCircularHamiltonian, finiteCircularInteraction, interiorHamiltonian,
      ite_eq_left hSimple, EReal.toReal_coe, hRestr]
    simp_rw [Configuration.integral_ofTuple, err, Finset.sum_sub_distrib]
    rw [finiteCircular_orderedDistinct_const]
    unfold finiteCircularPairShift c
    ring
  have hSmall : (j : ℝ) ^ 2 * b < ε := by
    dsimp only [b]
    rw [← mul_div_assoc]
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  rw [hEnergy, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hSum := finiteCircular_abs_doubleSum_le err b hErr
  linarith [abs_nonneg (∑ i, ∑ k, err i k)]

end
end SineBetaDLR
end
