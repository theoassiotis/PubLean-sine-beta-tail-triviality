module

public import SineBetaDLR.DilationStatement

@[expose] public section

open MeasureTheory Set
open scoped Classical ENNReal BigOperators

namespace SineBetaDLR

noncomputable section

@[simp] theorem box_of_pos {L : ℝ} (hL : 0 < L) : box L = Icc 0 L :=
  ite_eq_left hL

theorem measurableSet_box (L : ℝ) : MeasurableSet (box L) := by
  unfold box
  split <;> simp

theorem isBounded_box (L : ℝ) : Bornology.IsBounded (box L) := by
  unfold box
  split
  · exact Metric.isBounded_Icc _ _
  · exact Bornology.isBounded_empty

theorem preimage_box_mul {a L : ℝ} (ha : 0 < a) (hL : 0 < L) :
    (fun x : ℝ => a * x) ⁻¹' box (a * L) = box L := by
  rw [box_of_pos (mul_pos ha hL), box_of_pos hL]
  ext x
  change (0 ≤ a * x ∧ a * x ≤ a * L) ↔ (0 ≤ x ∧ x ≤ L)
  exact and_congr (mul_nonneg_iff_of_pos_left ha) (mul_le_mul_iff_right₀ ha)

theorem Configuration.dilate_fibre {a L : ℝ} (ha : 0 < a) (hL : 0 < L)
    {ζ : Configuration} {n : ℕ} (hζ : ζ ∈ fibre (box L) n) :
    ζ.dilate a ha ∈ fibre (box (a * L)) n := by
  have hf : Measurable (fun x : ℝ => a * x) := measurable_id.const_mul a
  have he := preimage_box_mul ha hL
  rcases hζ with ⟨hInside, hn⟩
  change (ζ.measure.map (fun x => a * x)) (box (a * L))ᶜ = 0 ∧
    (ζ.measure.map (fun x => a * x)) (box (a * L)) = n
  rw [Measure.map_apply hf (measurableSet_box _).compl,
    Measure.map_apply hf (measurableSet_box _), preimage_compl, he]
  exact ⟨hInside, hn⟩

theorem Configuration.dilate_simple {a : ℝ} (ha : 0 < a)
    {ζ : Configuration} (hζ : ζ.Simple) : (ζ.dilate a ha).Simple := by
  intro y
  have hf : Measurable (fun x : ℝ => a * x) := measurable_id.const_mul a
  change (ζ.measure.map (fun x => a * x)) {y} ≤ 1
  rw [Measure.map_apply hf (measurableSet_singleton y)]
  have he : (fun x : ℝ => a * x) ⁻¹' {y} = {y / a} := by
    ext x
    change a * x = y ↔ x = y / a
    rw [mul_comm, eq_div_iff ha.ne']
  rw [he]
  exact hζ _

@[simp] theorem Configuration.empty_measure : Configuration.empty.measure = 0 := by
  simp [Configuration.empty, Configuration.ofTuple]

theorem Configuration.empty_inside (s : Set ℝ) : Configuration.empty ∈ Configuration.Inside s := by
  change Configuration.empty.measure sᶜ = 0
  simp

theorem Configuration.empty_simple : Configuration.empty.Simple := by
  intro x
  simp

theorem logKernel_zero : logKernel 0 = 0 := by
  simp [logKernel]

theorem logKernel_mul_of_ne_zero {a z : ℝ} (ha : 0 < a) (hz : z ≠ 0) :
    logKernel (a * z) = logKernel z - Real.log a := by
  rw [logKernel, abs_mul, abs_of_pos ha, Real.log_mul ha.ne' (abs_pos.mpr hz).ne', logKernel]
  ring

theorem integral_finset_dirac (X : Finset ℝ) (x : ℝ → ℝ) (f : ℝ → ℝ) :
    (∫ u, f u ∂(∑ i ∈ X, Measure.dirac (x i))) = ∑ i ∈ X, f (x i) := by
  rw [integral_finsetSum_measure]
  · simp only [integral_dirac]
  · exact fun _ _ => integrable_dirac (by simp)

theorem integral_finset_dirac_id (X : Finset ℝ) (f : ℝ → ℝ) :
    (∫ u, f u ∂(∑ i ∈ X, Measure.dirac i)) = ∑ i ∈ X, f i :=
  integral_finset_dirac X id f

theorem Configuration.dilate_measure_eq_finset_dirac {ζ : Configuration} {X : Finset ℝ}
    (hζ : ζ.measure = ∑ x ∈ X, Measure.dirac x) {a : ℝ} (ha : 0 < a) :
    (ζ.dilate a ha).measure = ∑ x ∈ X, Measure.dirac (a * x) := by
  have hf : Measurable (fun x : ℝ => a * x) := measurable_id.const_mul a
  change ζ.measure.map (fun x : ℝ => a * x) = _
  rw [hζ, Measure.map_finset_sum hf.aemeasurable]
  simp_rw [Measure.map_dirac' hf]

private theorem sum_logKernel_dilate {a : ℝ} (ha : 0 < a) {X : Finset ℝ} {x : ℝ}
    (hx : x ∈ X) :
    ∑ y ∈ X, logKernel (a * x - a * y) =
      (∑ y ∈ X, logKernel (x - y)) - ((X.card : ℝ) - 1) * Real.log a := by
  have hcard : 1 ≤ X.card := Finset.card_pos.mpr ⟨x, hx⟩
  have hleft : (∑ y ∈ X, logKernel (a * x - a * y)) =
      ∑ y ∈ X.erase x, logKernel (a * x - a * y) := by
    rw [← Finset.sum_erase_add _ (fun y => logKernel (a * x - a * y)) hx]
    simp [logKernel_zero]
  have hright : (∑ y ∈ X, logKernel (x - y)) =
      ∑ y ∈ X.erase x, logKernel (x - y) := by
    rw [← Finset.sum_erase_add _ (fun y => logKernel (x - y)) hx]
    simp [logKernel_zero]
  rw [hleft, hright]
  calc
    _ = ∑ y ∈ X.erase x, (logKernel (x - y) - Real.log a) := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [← mul_sub]
      exact logKernel_mul_of_ne_zero ha (sub_ne_zero.mpr (Finset.ne_of_mem_erase hy).symm)
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hx,
        Nat.cast_sub hcard]
      norm_num

/-- The scaling constant counts the ordered off-diagonal pairs. -/
theorem sum_pairs_logKernel_dilate {a : ℝ} (ha : 0 < a) (X : Finset ℝ) :
    ∑ x ∈ X, ∑ y ∈ X, logKernel (a * x - a * y) =
      (∑ x ∈ X, ∑ y ∈ X, logKernel (x - y)) -
        ((X.card : ℝ) ^ 2 - X.card) * Real.log a := by
  calc
    _ = ∑ x ∈ X, ((∑ y ∈ X, logKernel (x - y)) - ((X.card : ℝ) - 1) * Real.log a) := by
      exact Finset.sum_congr rfl (fun _ hx => sum_logKernel_dilate ha hx)
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      ring

end

end SineBetaDLR

end
