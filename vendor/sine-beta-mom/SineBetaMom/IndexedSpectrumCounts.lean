module

public import SineBetaMom.CorrelationDensityLimit
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

public section

open MeasureTheory Set
open scoped Classical ENNReal

namespace SineBetaMom

/-- Coordinatewise measurable enumeration gives a measurable count on
each Borel set. For repeated values, only the first index is counted. -/
theorem measurable_range_encard_inter {Ω I : Type*} [MeasurableSpace Ω] [Encodable I]
    {f : Ω → I → ℝ} (hf : ∀ i, Measurable (fun ω => f ω i))
    {A : Set ℝ} (hA : MeasurableSet A) :
    Measurable (fun ω => (Set.range (f ω) ∩ A).encard.toENNReal) := by
  let first (ω : Ω) (i : I) :=
    ∀ j : I, Encodable.encode j < Encodable.encode i → f ω j ≠ f ω i
  let E (ω : Ω) : Set I := {i | f ω i ∈ A ∧ first ω i}
  have hMeas (i : I) : MeasurableSet {ω | i ∈ E ω} := by
    change MeasurableSet ({ω | f ω i ∈ A} ∩ {ω | first ω i})
    refine (hf i hA).inter ?_
    have hSet : {ω | first ω i} = ⋂ j : I, ⋂ _ : Encodable.encode j < Encodable.encode i,
        {ω | f ω j ≠ f ω i} := by
      ext ω
      simp [first]
    rw [hSet]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      (measurableSet_eq_fun (hf j) (hf i)).compl
  have hImage (ω : Ω) : f ω '' E ω = Set.range (f ω) ∩ A := by
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, rfl⟩, hi.1⟩
    · rintro ⟨⟨i, rfl⟩, hi⟩
      let Good (n : ℕ) := ∃ j : I, Encodable.encode j = n ∧ f ω j = f ω i
      have hExists : ∃ n, Good n := ⟨_, i, rfl, rfl⟩
      obtain ⟨j, hCode, hVal⟩ := Nat.find_spec hExists
      refine ⟨j, ⟨hVal ▸ hi, ?_⟩, hVal⟩
      intro k hk hEq
      have hGood : Good (Encodable.encode k) := ⟨k, rfl, hEq.trans hVal⟩
      exact (Nat.find_min' hExists hGood).not_gt (hk.trans_eq hCode)
  have hInjective (ω : Ω) : Set.InjOn (f ω) (E ω) := by
    intro i hi j hj he
    apply Encodable.encode_injective
    exact le_antisymm (le_of_not_gt fun h => hi.2 j h he.symm)
      (le_of_not_gt fun h => hj.2 i h he)
  have hSum (ω : Ω) : (∑' i : I, if i ∈ E ω then (1 : ℝ≥0∞) else 0) =
      (Set.range (f ω) ∩ A).encard.toENNReal := by
    let : MeasurableSpace I := ⊤
    let : MeasurableSingletonClass I := ⟨fun _ => trivial⟩
    have hE : MeasurableSet (E ω) := trivial
    calc
      (∑' i : I, if i ∈ E ω then (1 : ℝ≥0∞) else 0) =
          ∫⁻ i, (E ω).indicator (1 : I → ℝ≥0∞) i ∂Measure.count := by
        rw [lintegral_count]
        congr 1
        funext i
        simp [Set.indicator_apply]
      _ = (Set.range (f ω) ∩ A).encard.toENNReal := by
        rw [lintegral_indicator hE, show (1 : I → ℝ≥0∞) = (fun _ => 1) from rfl,
          lintegral_one, Measure.restrict_apply_univ, measure_count_eq_encard,
          ← (hInjective ω).encard_image, hImage]
  simp_rw [← hSum]
  exact Measurable.tsum fun i => Measurable.ite (hMeas i) measurable_const measurable_const

/-- A strictly ordered sequence cofinal at both ends gives a locally
finite real spectrum. -/
theorem locallyFinite_range_of_ordered {f : ℤ → ℝ} (hf : StrictMono f)
    (hLower : ∀ x : ℝ, ∃ k : ℤ, f k < x) (hUpper : ∀ x : ℝ, ∃ k : ℤ, x < f k)
    (R : ℝ) : (Set.range f ∩ Icc (-R) R).Finite := by
  obtain ⟨a, ha⟩ := hLower (-R)
  obtain ⟨b, hb⟩ := hUpper R
  refine ((finite_Icc a b).image f).subset ?_
  rintro x ⟨⟨k, rfl⟩, hx⟩
  exact ⟨k, ⟨hf.le_iff_le.mp (ha.le.trans hx.1), hf.le_iff_le.mp (hx.2.trans hb.le)⟩, rfl⟩

end SineBetaMom

end
