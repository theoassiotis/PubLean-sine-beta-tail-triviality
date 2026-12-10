module

public import CollisionNoncollision.DeterministicMarkov
public import SineBetaTailTriviality.CollisionConsequences
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory Set
open scoped NNReal Topology

noncomputable section

open SineBetaTailTriviality

/- The embedding and kernel map come from the pinned TailPathHittingBridge. -/
def tailPathToCanonical (w : SineBetaTailTriviality.ConfigurationPath) : Path := by
  have hW : Continuous (fun t : Time => w.at t) :=
    (show C(Time, Configuration) from w).continuous
  have hC : Continuous (fun t : Time => Sum.inl (w.at t) : Time → State) :=
    continuous_inl.comp hW
  refine ⟨_, fun _ => hC.continuousWithinAt, hC.continuousOn, ?_⟩
  intro s t hst hdead
  exact (Sum.inl_ne_inr hdead).elim

theorem measurable_tailPathToCanonical : Measurable tailPathToCanonical := by
  apply measurable_comap_iff.mpr
  apply measurable_pi_iff.mpr
  intro t
  exact measurable_inl.comp (SineBetaTailTriviality.measurable_configurationPath_at t)

def tailPathKernelIntoReceiving {μ : Law} (Y : SineBetaTailTriviality.PaperDiffusion μ) :
    PathKernel :=
  Y.law.map tailPathToCanonical

/-- The empty configuration supplies a value on unused cemetery coordinates. -/
def cemeteryConfiguration : Configuration :=
  SineBetaDLR.Configuration.ofTuple (n := 0) Fin.elim0

def decodeState : State → Configuration :=
  Sum.elim id (fun _ => cemeteryConfiguration)

theorem continuous_decodeState : Continuous decodeState :=
  continuous_sum_dom.2 ⟨continuous_id, continuous_const⟩

theorem measurable_decodeState : Measurable decodeState :=
  measurable_id.sumElim measurable_const

theorem inl_decodeState {z : State} (hz : z ≠ cemetery) : Sum.inl (decodeState z) = z := by
  cases z with
  | inl γ => rfl
  | inr u => cases u; exact (hz rfl).elim

theorem measurableSet_liveState : MeasurableSet {z : State | z ≠ cemetery} := by
  rw [show {z : State | z ≠ cemetery} = range (Sum.inl : Configuration → State) by
    ext z
    cases z with
    | inl x => exact ⟨fun _ => mem_range_self x, fun _ => Sum.inl_ne_inr⟩
    | inr u => cases u; simp [cemetery]]
  exact measurableSet_range_inl

/-- A canonical path is living at every time if it is living at every integer time. -/
theorem livingCanonicalPath_iff_int (ω : Path) :
    (∀ t : Time, ω.val t ≠ cemetery) ↔ ∀ n : ℕ, ω.val n ≠ cemetery := by
  refine ⟨fun h n => h n, ?_⟩
  intro h t ht
  obtain ⟨n, hn⟩ := exists_nat_ge t
  exact h n (ω.property.2.2 t n hn ht)

theorem measurableSet_livingCanonicalPaths :
    MeasurableSet {ω : Path | ∀ t : Time, ω.val t ≠ cemetery} := by
  rw [show {ω : Path | ∀ t : Time, ω.val t ≠ cemetery} =
      ⋂ n : ℕ, {ω : Path | ω.val n ≠ cemetery} by
    ext ω
    simp only [mem_iInter, mem_ofPred_eq, livingCanonicalPath_iff_int]]
  exact .iInter fun n => measurable_pathEval n measurableSet_liveState

/-- On living paths forget the cemetery coordinate. The other paths are
mapped to a fixed constant continuous path. -/
def canonicalPathToTail (ω : Path) : ConfigurationPath := by
  classical
  refine ⟨fun t => if (∀ s : Time, ω.val s ≠ cemetery) then decodeState (ω.val t)
    else cemeteryConfiguration, ?_⟩
  by_cases h : ∀ t : Time, ω.val t ≠ cemetery
  · have hAll : {t | ω.val t ≠ cemetery} = univ := Set.eq_univ_of_forall h
    simp only [ite_eq_left h]
    change Continuous (decodeState ∘ ω.val)
    exact continuous_decodeState.comp (continuousOn_univ.mp (hAll ▸ ω.property.2.1))
  · simpa only [ite_eq_right h] using (continuous_const : Continuous fun _ : Time => cemeteryConfiguration)

theorem canonicalPathToTail_at (ω : Path) (h : ∀ t : Time, ω.val t ≠ cemetery) (t : Time) :
    (canonicalPathToTail ω).at t = decodeState (ω.val t) := by
  classical
  change (if (∀ s : Time, ω.val s ≠ cemetery) then decodeState (ω.val t) else cemeteryConfiguration) = _
  exact ite_eq_left h

theorem inl_canonicalPathToTail_at (ω : Path)
    (h : ∀ t : Time, ω.val t ≠ cemetery) (t : Time) :
    Sum.inl ((canonicalPathToTail ω).at t) = ω.val t := by
  rw [canonicalPathToTail_at ω h t]
  exact inl_decodeState (h t)

theorem tailPathToCanonical_canonicalPathToTail (ω : Path)
    (h : ∀ t : Time, ω.val t ≠ cemetery) :
    tailPathToCanonical (canonicalPathToTail ω) = ω :=
  Subtype.ext (funext fun t => inl_canonicalPathToTail_at ω h t)

theorem measurable_configurationPath_iff_at {A : Type*} [MeasurableSpace A]
    {f : A → ConfigurationPath} :
    Measurable f ↔ ∀ t : Time, Measurable (fun a => (f a).at t) := by
  let : RegularSpace Configuration :=
    (show Topology.IsInducing SineBetaDLR.Configuration.countCoordinates from
      ⟨SineBetaDLR.Configuration.vagueTopology_eq_induced_countCoordinates⟩).regularSpace
  exact ContinuousMap.measurable_iff_eval

theorem measurable_canonicalPathToTail : Measurable canonicalPathToTail := by
  classical
  rw [measurable_configurationPath_iff_at]
  intro t
  change Measurable (fun ω : Path => if (∀ s : Time, ω.val s ≠ cemetery) then decodeState (ω.val t)
    else cemeteryConfiguration)
  exact (measurable_decodeState.comp (measurable_pathEval t)).ite
    measurableSet_livingCanonicalPaths measurable_const

/-- The continuous living prefix at time `t`, kept constant after `t`.
It is a function of the history up to `t`, even on killed paths. -/
def canonicalPrefixToTail (t : Time) (ω : Path) : ConfigurationPath := by
  classical
  refine ⟨fun s => if ω.val t ≠ cemetery then decodeState (ω.val (min s t))
    else cemeteryConfiguration, ?_⟩
  by_cases h : ω.val t ≠ cemetery
  · simp only [ite_eq_left h]
    apply continuousOn_univ.mp
    apply continuous_decodeState.continuousOn.comp
        (ω.property.2.1.comp (continuous_id.min continuous_const).continuousOn ?_)
        (mapsTo_univ _ _)
    intro s _ hs
    exact h (ω.property.2.2 _ t (min_le_right _ _) hs)
  · simpa only [ite_eq_right h] using (continuous_const : Continuous fun _ : Time => cemeteryConfiguration)

theorem canonicalPrefixToTail_at (t : Time) (ω : Path) (h : ω.val t ≠ cemetery) (s : Time) :
    (canonicalPrefixToTail t ω).at s = decodeState (ω.val (min s t)) := by
  classical
  change (if ω.val t ≠ cemetery then decodeState (ω.val (min s t)) else cemeteryConfiguration) = _
  exact ite_eq_left h

theorem measurable_canonicalPrefixToTail (t : Time) :
    @Measurable Path ConfigurationPath (pathFiltration t) inferInstance
      (canonicalPrefixToTail t) := by
  classical
  let : MeasurableSpace Path := pathFiltration t
  rw [measurable_configurationPath_iff_at]
  intro s
  change Measurable (fun ω : Path => if ω.val t ≠ cemetery then decodeState (ω.val (min s t))
    else cemeteryConfiguration)
  exact (measurable_decodeState.comp (measurable_pathEval_of_le (min_le_right s t))).ite
    (measurableSet_past_coordinate (s := t) (t := t) le_rfl measurableSet_liveState)
    measurable_const

end

end CollisionNoncollision

end
