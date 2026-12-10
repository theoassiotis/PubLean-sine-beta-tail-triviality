module

public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Prod

public section

open MeasureTheory ProbabilityTheory

namespace SineBetaMom

/-- Transpose the middle two coordinates of a product of four measures. -/
theorem measurePreserving_interleave
    {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (a : Measure A) (b : Measure B) (c : Measure C) (d : Measure D)
    [SFinite a] [SFinite b] [SFinite c] [SFinite d] :
    MeasurePreserving (fun p : (A × B) × (C × D) => ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      ((a.prod b).prod (c.prod d)) ((a.prod c).prod (b.prod d)) := by
  let h₁ := measurePreserving_prodAssoc a b (c.prod d)
  let h₂ := (MeasurePreserving.id a).prod
    (MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc b c d))
  let h₃ := (MeasurePreserving.id a).prod ((Measure.measurePreserving_swap (μ := b) (ν := c)).prod
    (MeasurePreserving.id d))
  let h₄ := (MeasurePreserving.id a).prod (measurePreserving_prodAssoc c b d)
  let h₅ := MeasurePreserving.symm MeasurableEquiv.prodAssoc
    (measurePreserving_prodAssoc a c (b.prod d))
  exact h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁)))

/-- Independent pairs on two probability spaces remain independent when
the first and second coordinates are collected on the product space. -/
theorem indepFun_prod_blocks
    {Ω Ξ A B C D : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Ω → A} {Y : Ω → B} {U : Ξ → C} {V : Ξ → D}
    (hX : Measurable X) (hY : Measurable Y) (hU : Measurable U) (hV : Measurable V)
    (hXY : IndepFun X Y μ) (hUV : IndepFun U V ν) :
    IndepFun (fun p => (X p.1, U p.2)) (fun p => (Y p.1, V p.2)) (μ.prod ν) := by
  let I (p : (A × B) × (C × D)) := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  have hXM : MeasurePreserving (fun ω => (X ω, Y ω)) μ ((μ.map X).prod (μ.map Y)) :=
    ⟨hX.prodMk hY, hXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable⟩
  have hUM : MeasurePreserving (fun ξ => (U ξ, V ξ)) ν ((ν.map U).prod (ν.map V)) :=
    ⟨hU.prodMk hV, hUV.map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable⟩
  have hI : MeasurePreserving I (((μ.map X).prod (μ.map Y)).prod ((ν.map U).prod (ν.map V)))
      (((μ.map X).prod (ν.map U)).prod ((μ.map Y).prod (ν.map V))) :=
    measurePreserving_interleave (μ.map X) (μ.map Y) (ν.map U) (ν.map V)
  apply (indepFun_iff_map_prod_eq_prod_map_map
    (((hX.comp measurable_fst).prodMk (hU.comp measurable_snd)).aemeasurable)
    (((hY.comp measurable_fst).prodMk (hV.comp measurable_snd)).aemeasurable)).2
  calc
    _ = ((μ.map X).prod (ν.map U)).prod ((μ.map Y).prod (ν.map V)) :=
      (hI.comp (hXM.prod hUM)).map_eq
    _ = _ := by rw [Measure.map_prod_map μ ν hX hU, Measure.map_prod_map μ ν hY hV]; rfl

end SineBetaMom

end
