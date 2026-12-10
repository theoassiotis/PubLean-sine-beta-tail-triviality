module

public import SineBetaDLR.Configuration
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

open MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SineBetaDLR.Configuration

noncomputable section

@[ext] theorem ext_measure {γ η : Configuration} (h : γ.measure = η.measure) : γ = η := by
  cases γ
  cases η
  cases h
  rfl

theorem measurable_of_measure {α : Type*} [MeasurableSpace α] {f : α → Configuration}
    (hf : Measurable (fun x => (f x).measure)) : Measurable f :=
  measurable_comap_iff.mpr hf

theorem measurable_count {s : Set ℝ} (hs : MeasurableSet s) :
    Measurable (fun γ : Configuration => γ.count s) :=
  Nat.measurable_floor.comp ((measurable_apply hs).ennreal_toReal)

theorem measurableSet_inside {s : Set ℝ} (hs : MeasurableSet s) : MeasurableSet (Inside s) :=
  measurableSet_eq_fun (measurable_apply hs.compl) measurable_const

theorem measurableSet_fibre {s : Set ℝ} (hs : MeasurableSet s) (n : ℕ) :
    MeasurableSet (fibre s n) :=
  (measurableSet_inside hs).inter (measurableSet_eq_fun (measurable_apply hs) measurable_const)

theorem measurableSet_fibre_variable {α : Type*} [MeasurableSpace α]
    {s : Set ℝ} (hs : MeasurableSet s)
    {η : α → Configuration} (hη : Measurable η) {n : α → ℕ} (hn : Measurable n) :
    MeasurableSet {a : α | η a ∈ fibre s (n a)} := by
  rw [show {a : α | η a ∈ fibre s (n a)} =
      ⋃ j : ℕ, ({a : α | n a = j} ∩ η ⁻¹' fibre s j) from by
        ext a
        simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage]
        exact ⟨fun h => ⟨n a, rfl, h⟩, fun ⟨j, hj, h⟩ => hj ▸ h⟩]
  exact MeasurableSet.iUnion (fun j => (measurableSet_eq_fun hn measurable_const).inter
    ((measurableSet_fibre hs j).preimage hη))

theorem measurable_ofTuple (n : ℕ) : Measurable (@Configuration.ofTuple n) := by
  apply measurable_of_measure
  change Measurable (fun x : Fin n → ℝ => ∑ i, Measure.dirac (x i))
  exact Finset.measurable_fun_sum _ fun i _ => Measure.measurable_dirac.comp (measurable_pi_apply i)

theorem measurable_restrict {s : Set ℝ} (hs : MeasurableSet s) :
    Measurable (fun γ : Configuration => γ.restrict s hs) := by
  apply measurable_of_measure
  apply Measure.measurable_of_measurable_coe
  intro t ht
  simp_rw [Configuration.restrict, Measure.restrict_apply ht]
  exact measurable_apply (ht.inter hs)

theorem measurable_add : Measurable (fun p : Configuration × Configuration => p.1.add p.2) := by
  apply measurable_of_measure
  change Measurable (fun p : Configuration × Configuration => p.1.measure + p.2.measure)
  exact (measurable_measure.comp measurable_fst).add (measurable_measure.comp measurable_snd)

theorem measurable_translate (t : ℝ) : Measurable (Configuration.translate t) := by
  apply measurable_of_measure
  exact (Measure.measurable_map _ (measurable_id.sub_const t)).comp measurable_measure

theorem measure_ne_top_of_bounded (γ : Configuration) {s : Set ℝ}
    (hs : MeasurableSet s) (hb : Bornology.IsBounded s) : γ.measure s ≠ ⊤ := by
  rw [γ.measure_eq_count hs hb]
  simp

instance (γ : Configuration) : IsLocallyFiniteMeasure γ.measure where
  finiteAtNhds x := by
    refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one, ?_⟩
    exact (γ.measure_ne_top_of_bounded Metric.isOpen_ball.measurableSet Metric.isBounded_ball).lt_top

theorem restrict_inside (γ : Configuration) {s : Set ℝ} (hs : MeasurableSet s) :
    γ.restrict s hs ∈ Inside s := by
  change γ.measure.restrict s sᶜ = 0
  rw [Measure.restrict_apply hs.compl, compl_inter_self, measure_empty]

theorem restrict_fibre (γ : Configuration) {s : Set ℝ} (hs : MeasurableSet s)
    (hb : Bornology.IsBounded s) : γ.restrict s hs ∈ fibre s (γ.count s) := by
  refine ⟨γ.restrict_inside hs, ?_⟩
  change γ.measure.restrict s s = _
  rw [Measure.restrict_apply_self, γ.measure_eq_count hs hb]

theorem restrict_simple {γ : Configuration} (hγ : γ.Simple) {s : Set ℝ}
    (hs : MeasurableSet s) : (γ.restrict s hs).Simple :=
  fun x => (Measure.restrict_le_self (s := s) (μ := γ.measure) {x}).trans (hγ x)

end

end SineBetaDLR.Configuration

end
