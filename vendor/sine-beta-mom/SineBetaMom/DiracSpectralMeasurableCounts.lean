module

public import SineBetaMom.CompactSpectrumStabilityZeros
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace SineBetaMom

/-- The real spectral points of a reciprocal list. Padding is excluded. -/
noncomputable def reciprocalSpectralPoints {ι : Type*} (r : ι → ℝ) : Set ℝ :=
  (fun i => (r i)⁻¹) '' {i | r i ≠ 0}

theorem normalizedReciprocalSecular_realZeroSet {ι : Type*} {r : ι → ℝ}
    (hSquare : Summable (fun i => (r i)^2)) (γ : ℝ) :
    {x : ℝ | normalizedReciprocalSecular r γ (x : ℂ) = 0} = reciprocalSpectralPoints r := by
  ext x
  rw [mem_ofPred_eq, normalizedReciprocalSecular_eq_zero_iff hSquare]
  constructor
  · rintro ⟨i, hi⟩
    have hProd : x * r i = 1 := Complex.ofReal_injective
      (by simpa only [Complex.ofReal_mul, Complex.ofReal_one] using hi)
    have hNe : r i ≠ 0 := fun h => by simp [h] at hProd
    refine ⟨i, hNe, (mul_right_cancel₀ hNe ?_)⟩
    change (r i)⁻¹ * r i = x * r i
    rw [inv_mul_cancel₀ hNe, hProd]
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ hi, Complex.ofReal_one]⟩

private theorem exists_first_reciprocalSlot {ι : Type*} [Encodable ι]
    (r : ι → ℝ) (i : ι) :
    ∃ j, r j = r i ∧ ∀ k, Encodable.encode k < Encodable.encode j → r k ≠ r j := by
  classical
  have hEx : ∃ n, ∃ j, Encodable.encode j = n ∧ r j = r i :=
    ⟨Encodable.encode i, i, rfl, rfl⟩
  obtain ⟨j, hj, hVal⟩ := Nat.find_spec hEx
  refine ⟨j, hVal, fun k hk he => ?_⟩
  have hMin := Nat.find_min' hEx (m := Encodable.encode k) ⟨k, rfl, he.trans hVal⟩
  exact (not_lt.mpr hMin) (hk.trans_le hj.le)

/-- The point count of a measurable reciprocal spectrum is measurable for
every Borel set. Each repeated nonzero value is counted once by using its
first slot in a fixed encoding. Zero padding never contributes. -/
theorem measurable_reciprocalSpectralPoints_encard
    {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] {r : Ω → ι → ℝ}
    (hr : ∀ i, Measurable (fun ω => r ω i)) {A : Set ℝ} (hA : MeasurableSet A) :
    Measurable (fun ω => (reciprocalSpectralPoints (r ω) ∩ A).encard.toENNReal) := by
  classical
  let : Encodable ι := Encodable.ofCountable ι
  let selected (ω : Ω) : Set ι :=
    {i | r ω i ≠ 0 ∧ (r ω i)⁻¹ ∈ A ∧
      ∀ j, Encodable.encode j < Encodable.encode i → r ω j ≠ r ω i}
  have hSelected (i : ι) : MeasurableSet {ω | i ∈ selected ω} := by
    have hFirst : MeasurableSet {ω | ∀ j, Encodable.encode j < Encodable.encode i →
        r ω j ≠ r ω i} := by
      rw [show {ω | ∀ j, Encodable.encode j < Encodable.encode i → r ω j ≠ r ω i} =
        ⋂ j : ι, {ω | Encodable.encode j < Encodable.encode i → r ω j ≠ r ω i} by
          ext ω
          simp]
      apply MeasurableSet.iInter
      intro j
      by_cases h : Encodable.encode j < Encodable.encode i
      · simp only [h, true_implies]
        exact (measurableSet_eq_fun (hr j) (hr i)).compl
      · simp [h]
    exact ((measurableSet_eq_fun (hr i) measurable_const).compl).inter
      ((hA.preimage (hr i).inv).inter hFirst)
  have hCount (ω : Ω) :
      (reciprocalSpectralPoints (r ω) ∩ A).encard.toENNReal =
        ∑' i, (selected ω).indicator (fun _ => (1 : ℝ≥0∞)) i := by
    have hImage : (fun i => (r ω i)⁻¹) '' selected ω = reciprocalSpectralPoints (r ω) ∩ A := by
      ext x
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, hi.1, rfl⟩, hi.2.1⟩
      · rintro ⟨⟨i, hi, rfl⟩, hMem⟩
        obtain ⟨j, hj, hFirst⟩ := exists_first_reciprocalSlot (r ω) i
        exact ⟨j, ⟨hj.trans_ne hi, hj ▸ hMem, hFirst⟩, congrArg Inv.inv hj⟩
    have hInj : Set.InjOn (fun i => (r ω i)⁻¹) (selected ω) := by
      intro i hi j hj hEq
      have hVal : r ω i = r ω j := inv_injective hEq
      rcases lt_trichotomy (Encodable.encode i) (Encodable.encode j) with h | h | h
      · exact (hj.2.2 i h hVal).elim
      · exact Encodable.encode_injective h
      · exact (hi.2.2 j h hVal.symm).elim
    rw [← hImage, hInj.encard_image, ← ENNReal.tsum_set_one]
    exact tsum_subtype (selected ω) (fun _ : ι => (1 : ℝ≥0∞))
  simp_rw [hCount]
  exact Measurable.tsum fun i => Measurable.ite (hSelected i) measurable_const measurable_const

/-- The point count of the real zeros of a normalized secular product is
measurable and uses the same extended-cardinal convention as `pointCount`. -/
theorem measurable_normalizedReciprocalSecular_realZeroCount
    {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] {r : Ω → ι → ℝ} {γ : Ω → ℝ}
    (hr : ∀ i, Measurable (fun ω => r ω i))
    (hSquare : ∀ ω, Summable (fun i => (r ω i)^2)) {A : Set ℝ} (hA : MeasurableSet A) :
    Measurable (fun ω =>
      ({x : ℝ | normalizedReciprocalSecular (r ω) (γ ω) (x : ℂ) = 0} ∩ A).encard.toENNReal) := by
  simp_rw [normalizedReciprocalSecular_realZeroSet (hSquare _)]
  exact measurable_reciprocalSpectralPoints_encard hr hA

end SineBetaMom

end
