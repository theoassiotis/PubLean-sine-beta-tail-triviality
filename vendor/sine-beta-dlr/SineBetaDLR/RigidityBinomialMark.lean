module

public import SineBetaDLR.BinomialLaw
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

open MeasureTheory

namespace SineBetaDLR

noncomputable section

/-- For any enumeration into marked and complementary labels, the marked
tuple and the configuration of remaining points have their independent
uniform and binomial laws. This is the fixed-choice part of the ordered
marking identity in DHLM Theorem 3.7. -/
theorem map_binomial_mark_and_remainder (Λ : Window) {n m k : ℕ}
    (e : Fin n ⊕ Fin m ≃ Fin k) :
    (independentCoordinates k (uniformOn Λ.carrier)).map
      (fun u : Fin k → ℝ => (fun i => u (e (.inl i)),
        Configuration.ofTuple (fun j => u (e (.inr j))))) =
      (independentCoordinates n (uniformOn Λ.carrier)).prod (binomial Λ m) := by
  let ν := uniformOn Λ.carrier
  let _ : IsProbabilityMeasure ν := uniformOn_probability Λ
  let reindex := MeasurableEquiv.piCongrLeft (fun _ : Fin n ⊕ Fin m => ℝ) e.symm
  let split := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin m => ℝ)
  have hReindex : MeasurePreserving reindex (independentCoordinates k ν)
      (Measure.pi (fun _ : Fin n ⊕ Fin m => ν)) :=
    measurePreserving_piCongrLeft (fun _ => ν) e.symm
  have hSplit : MeasurePreserving split (Measure.pi (fun _ : Fin n ⊕ Fin m => ν))
      ((independentCoordinates n ν).prod (independentCoordinates m ν)) :=
    measurePreserving_sumPiEquivProdPi (fun _ => ν)
  have hEq : (fun u : Fin k → ℝ => (fun i => u (e (.inl i)),
        Configuration.ofTuple (fun j => u (e (.inr j))))) =
      (Prod.map id Configuration.ofTuple) ∘ (split ∘ reindex) := by
    funext u
    have hu (i : Fin n ⊕ Fin m) : reindex u i = u (e i) := by
      simpa only [reindex, Equiv.symm_apply_apply] using
        (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n ⊕ Fin m => ℝ)
          e.symm u (e i))
    change (fun i => u (e (.inl i)), Configuration.ofTuple (fun j => u (e (.inr j)))) =
      (fun i => reindex u (.inl i), Configuration.ofTuple (fun j => reindex u (.inr j)))
    simp only [hu]
  have hMap : Measurable (Prod.map (id : (Fin n → ℝ) → Fin n → ℝ)
      (Configuration.ofTuple (n := m))) :=
    measurable_id.prodMap (Configuration.measurable_ofTuple m)
  rw [hEq, ← Measure.map_map hMap (hSplit.comp hReindex).measurable,
    (hSplit.comp hReindex).map_eq]
  rw [← Measure.map_prod_map _ _ measurable_id (Configuration.measurable_ofTuple m),
    Measure.map_id]
  rfl

end
end SineBetaDLR
end
