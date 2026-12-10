module

public import CollisionNoncollision.ProjectiveKernelContent
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

                                                                   
                                                                 
                                                                
                                                               

                                                                      
                                                                          
                                                                              
                                                                                    

@[expose] public section

open Set Function MeasureTheory

namespace CollisionNoncollision.ProjectiveKernel

/-- A standard Borel state space has a measurable real code and a total measurable
decoder which is its inverse on the code image. -/
theorem exists_real_code_decoder (E : Type*) [MeasurableSpace E]
    [StandardBorelSpace E] [Nonempty E] :
    ∃ e : E → ℝ, ∃ d : ℝ → E, MeasurableEmbedding e ∧ Measurable d ∧
      ∀ x, d (e x) = x := by
  let e := embeddingReal E
  have he : MeasurableEmbedding e := measurableEmbedding_embeddingReal E
  obtain ⟨d, hd, hde⟩ := he.exists_measurable_extend (g := id) measurable_id
    (fun _ => inferInstance)
  exact ⟨e, d, he, hd, fun x => congrFun hde x⟩

/-- Kolmogorov extension for a probability projective family in any nonempty
standard Borel state space, with an arbitrary index set. -/
theorem exists_standardBorel_projectiveLimit
    {ι E : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    (P : (I : Finset ι) → Measure (I → E)) [∀ I, IsProbabilityMeasure (P I)]
    (hP : IsProjectiveMeasureFamily (α := fun _ : ι => E) P) :
    ∃ μ : Measure (ι → E), IsProbabilityMeasure μ ∧ IsProjectiveLimit μ P := by
  classical
  obtain ⟨e, d, he, hd, hde⟩ := exists_real_code_decoder E
  let encode := fun (I : Finset ι) (x : I → E) (i : I) => e (x i)
  let decode := fun (I : Finset ι) (x : I → ℝ) (i : I) => d (x i)
  have hencode (I : Finset ι) : Measurable (encode I) :=
    Measurable.of_eval fun i => he.measurable.comp (measurable_pi_apply i)
  have hdecode (I : Finset ι) : Measurable (decode I) :=
    Measurable.of_eval fun i => hd.comp (measurable_pi_apply i)
  let Q := fun I : Finset ι => (P I).map (encode I)
  let (I : Finset ι) : IsProbabilityMeasure (Q I) := by
    dsimp only [Q]
    infer_instance
  have hQ : IsProjectiveMeasureFamily (α := fun _ : ι => ℝ) Q := by
    intro I J hJI
    change (P J).map (encode J) = ((P I).map (encode I)).map
      (Finset.restrict₂ (π := fun _ : ι => ℝ) hJI)
    rw [hP I J hJI,
      Measure.map_map (hencode J) (Finset.measurable_restrict₂ (X := fun _ : ι => E) hJI),
      Measure.map_map (Finset.measurable_restrict₂ (X := fun _ : ι => ℝ) hJI) (hencode I)]
    rfl
  let R := realProjectiveLimit hQ
  have hR : IsProjectiveLimit R Q :=
    isProjectiveLimit_realProjectiveLimit hQ
  let decodeAll := fun (x : ι → ℝ) (i : ι) => d (x i)
  have hdecodeAll : Measurable decodeAll :=
    Measurable.of_eval fun i => hd.comp (measurable_pi_apply i)
  let μ := R.map decodeAll
  have hμ : IsProjectiveLimit μ P := by
    intro I
    change (R.map decodeAll).map I.restrict = P I
    rw [Measure.map_map (Finset.measurable_restrict I) hdecodeAll]
    calc
      _ = (R.map I.restrict).map (decode I) := by
        rw [Measure.map_map (hdecode I) (Finset.measurable_restrict I)]
        rfl
      _ = (Q I).map (decode I) := by rw [hR I]
      _ = P I := by
        change ((P I).map (encode I)).map (decode I) = P I
        rw [Measure.map_map (hdecode I) (hencode I)]
        have hcomp : decode I ∘ encode I = id := by
          funext x i
          exact hde (x i)
        rw [hcomp, Measure.map_id]
  exact ⟨μ, hμ.isProbabilityMeasure, hμ⟩


end CollisionNoncollision.ProjectiveKernel
