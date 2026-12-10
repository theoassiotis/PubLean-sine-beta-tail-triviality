module

public import SineBetaDLR.RigidityInsertionCost
public import SineBetaDLR.ExteriorUniform

/-! # Canonical moves and Hamiltonians on nested windows -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaDLR
noncomputable section

private theorem restrict_measure_eq_self_of_inside_subset {X : Configuration} {s t : Set ℝ}
    (hX : X ∈ Configuration.Inside s) (hst : s ⊆ t) : X.measure.restrict t = X.measure := by
  apply Measure.restrict_eq_self_of_ae_mem
  exact (show ∀ᵐ x ∂X.measure, x ∈ s from hX).mono (fun _ hx => hst hx)

private theorem restrict_measure_eq_zero_of_inside_disjoint {X : Configuration} {s t : Set ℝ}
    (hX : X ∈ Configuration.Inside s) (hst : Disjoint s t) : X.measure.restrict t = 0 := by
  apply Measure.restrict_eq_zero.mpr
  exact measure_mono_null (fun _ hx => Set.disjoint_left.mp hst.symm hx) hX

private theorem inside_mono_windowDescent {X : Configuration} {s t : Set ℝ}
    (hX : X ∈ Configuration.Inside s) (hst : s ⊆ t) : X ∈ Configuration.Inside t :=
  measure_mono_null (compl_subset_compl.mpr hst) hX

private theorem inside_add_windowDescent {A B : Configuration} {s : Set ℝ}
    (hA : A ∈ Configuration.Inside s) (hB : B ∈ Configuration.Inside s) :
    A.add B ∈ Configuration.Inside s := by
  change (A.measure + B.measure) sᶜ = 0
  rw [Measure.add_apply, show A.measure sᶜ = 0 from hA, show B.measure sᶜ = 0 from hB, add_zero]

/-- The count of the nested window and that of the intervening region add to
that of the enclosing window. -/
theorem windowDescent_add_mem_fibre {S U : Window} (hSU : S.carrier ⊆ U.carrier)
    {A B : Configuration} {j k : ℕ}
    (hA : A ∈ Configuration.fibre S.carrier j)
    (hB : B ∈ Configuration.fibre (U.carrier \ S.carrier) k) :
    A.add B ∈ Configuration.fibre U.carrier (j + k) := by
  have hAU := inside_mono_windowDescent hA.1 hSU
  have hBU := inside_mono_windowDescent hB.1 (sdiff_subset (s := U.carrier) (t := S.carrier))
  refine ⟨inside_add_windowDescent hAU hBU, ?_⟩
  have hMass (Z : Configuration) {s : Set ℝ} (hs : s ⊆ U.carrier)
      (hZ : Z ∈ Configuration.Inside s) : Z.measure U.carrier = Z.measure s := by
    calc
      Z.measure U.carrier = (Z.measure.restrict s) U.carrier :=
        congrArg (fun μ : Measure ℝ => μ U.carrier)
          (restrict_measure_eq_self_of_inside_subset hZ (Subset.rfl)).symm
      _ = Z.measure s := by rw [Measure.restrict_apply U.measurable, inter_eq_right.mpr hs]
  change (A.measure + B.measure) U.carrier = ↑(j + k)
  rw [Measure.add_apply, hMass A hSU hA.1, hMass B sdiff_subset hB.1, hA.2, hB.2, Nat.cast_add]

/-- A disjoint sum is simple when its two component configurations are simple. -/
theorem windowDescent_simple_add {A B : Configuration} {s t : Set ℝ} (hst : Disjoint s t)
    (hA : A ∈ Configuration.Inside s) (hB : B ∈ Configuration.Inside t)
    (hAs : A.Simple) (hBs : B.Simple) : (A.add B).Simple := by
  intro x
  change (A.measure + B.measure) {x} ≤ 1
  rw [Measure.add_apply]
  by_cases hx : x ∈ s
  · have hzero : B.measure {x} = 0 := measure_mono_null
      (singleton_subset_iff.mpr (fun ht => Set.disjoint_left.mp hst hx ht)) hB
    simpa only [hzero, add_zero] using hAs x
  · have hzero : A.measure {x} = 0 := measure_mono_null (singleton_subset_iff.mpr hx) hA
    simpa only [hzero, zero_add] using hBs x

/-- Restricting a glued split configuration returns its designated interior. -/
theorem windowDescent_restrict_add_inside {A B : Configuration} {s : Set ℝ}
    (hs : MeasurableSet s) (hA : A ∈ Configuration.Inside s)
    (hB : B ∈ Configuration.Inside sᶜ) : (A.add B).restrict s hs = A := by
  apply Configuration.ext_measure
  change (A.measure + B.measure).restrict s = A.measure
  rw [Measure.restrict_add, restrict_measure_eq_self_of_inside_subset hA (Subset.rfl),
    restrict_measure_eq_zero_of_inside_disjoint hB disjoint_compl_left, add_zero]

/-- The complementary restriction of a glued split returns its exterior. -/
theorem windowDescent_restrict_add_outside {A B : Configuration} {s : Set ℝ}
    (hs : MeasurableSet s) (hA : A ∈ Configuration.Inside s)
    (hB : B ∈ Configuration.Inside sᶜ) : (A.add B).restrict sᶜ hs.compl = B := by
  apply Configuration.ext_measure
  change (A.measure + B.measure).restrict sᶜ = B.measure
  rw [Measure.restrict_add, restrict_measure_eq_zero_of_inside_disjoint hA disjoint_compl_right,
    restrict_measure_eq_self_of_inside_subset hB (Subset.rfl), zero_add]

/-- The finite middle points have support in the smaller window's exterior. -/
theorem windowDescent_middle_add_exterior_inside {S U : Window} (hSU : S.carrier ⊆ U.carrier)
    {B ξ : Configuration}
    (hB : B ∈ Configuration.Inside (U.carrier \ S.carrier))
    (hξ : ξ ∈ Configuration.Inside U.carrierᶜ) :
    B.add ξ ∈ Configuration.Inside S.carrierᶜ :=
  inside_add_windowDescent (inside_mono_windowDescent hB (fun _ h => h.2))
    (inside_mono_windowDescent hξ (compl_subset_compl.mpr hSU))

private theorem insertionTailCutoff_eq_smallTruncatedMove {S U : Window}
    (hSU : S.carrier ⊆ U.carrier) (p : ℕ) {η X ζ : Configuration}
    (hη : η ∈ Configuration.Inside S.carrier) (hX : X ∈ Configuration.Inside S.carrier)
    (hζ : ζ ∈ Configuration.Inside S.carrierᶜ) :
    insertionTailCutoff U p η X ζ = truncatedMove S p η (X.add ζ) := by
  have hRest := congrArg Configuration.measure (windowDescent_restrict_add_inside S.measurable hX hζ)
  change (X.add ζ).measure.restrict S.carrier = X.measure at hRest
  have hηU := restrict_measure_eq_self_of_inside_subset hη hSU
  have hXU := restrict_measure_eq_self_of_inside_subset hX hSU
  have hηS := restrict_measure_eq_self_of_inside_subset hη (Subset.rfl)
  have hζSelf := restrict_measure_eq_self_of_inside_subset hζ (Subset.rfl)
  have hOut : (X.add ζ).measure.restrict (cutoff p \ S.carrier) = ζ.measure.restrict (cutoff p) := by
    change (X.measure + ζ.measure).restrict (cutoff p \ S.carrier) = _
    have hDis : Disjoint S.carrier (cutoff p \ S.carrier) := disjoint_sdiff_right
    rw [Measure.restrict_add, restrict_measure_eq_zero_of_inside_disjoint hX hDis, zero_add]
    conv_rhs => rw [← hζSelf]
    rw [Measure.restrict_restrict (show MeasurableSet (cutoff p) from measurableSet_Icc)]
    rfl
  unfold insertionTailCutoff insertionInteraction truncatedMove
  rw [hRest, hηU, hXU, hηS, hOut]

private theorem windowDescent_middle_interaction {U : Window} {η B ξ : Configuration}
    (hξ : ξ ∈ Configuration.Inside U.carrierᶜ) :
    insertionInteraction U U.carrier η (B.add ξ) = insertionInteraction U U.carrier η B := by
  unfold insertionInteraction
  rw [show (B.add ξ).measure.restrict U.carrier = B.measure.restrict U.carrier by
    change (B.measure + ξ.measure).restrict U.carrier = _
    rw [Measure.restrict_add, restrict_measure_eq_zero_of_inside_disjoint hξ disjoint_compl_left,
      add_zero]]

/-- The small-window move function adds the exact interaction with the middle
points to the difference of outer-window moves on their common fibre. -/
def windowDescentMove (U : Window) (M : Configuration → ℝ) (X B η : Configuration) : ℝ :=
  M (η.add B) - M (X.add B) +
    (insertionInteraction U U.carrier η B - insertionInteraction U U.carrier X B)

/-- Uniform convergence of the canonical move descends to every fixed inner
fibre, with its middle configuration and exterior held fixed. -/
theorem IsMoveLimit.windowDescent {S U : Window} {γ X B : Configuration}
    {M : Configuration → ℝ} {j k : ℕ} (hM : IsMoveLimit U γ M)
    (hSU : S.carrier ⊆ U.carrier) (hX : X ∈ Configuration.fibre S.carrier j)
    (hB : B ∈ Configuration.fibre (U.carrier \ S.carrier) k)
    (hn : j + k = γ.count U.carrier) :
    IsMoveLimit S (X.add (B.add (γ.restrict U.carrierᶜ U.measurable.compl)))
      (windowDescentMove U M X B) := by
  let ξ := γ.restrict U.carrierᶜ U.measurable.compl
  let ζ := B.add ξ
  have hξ : ξ ∈ Configuration.Inside U.carrierᶜ := γ.restrict_inside U.measurable.compl
  have hζ : ζ ∈ Configuration.Inside S.carrierᶜ :=
    windowDescent_middle_add_exterior_inside hSU hB.1 hξ
  have hBInsideU := inside_mono_windowDescent hB.1 (sdiff_subset (s := U.carrier) (t := S.carrier))
  have hζU : ζ.restrict U.carrier U.measurable = B :=
    windowDescent_restrict_add_inside U.measurable hBInsideU hξ
  have hζOut : ζ.restrict U.carrierᶜ U.measurable.compl = ξ :=
    windowDescent_restrict_add_outside U.measurable hBInsideU hξ
  have hCount : (X.add ζ).count S.carrier = j := count_glue_of_exterior hX hζ
  have hXF : X.add B ∈ Configuration.fibre U.carrier (γ.count U.carrier) :=
    hn ▸ windowDescent_add_mem_fibre hSU hX hB
  change IsMoveLimit S (X.add ζ) (windowDescentMove U M X B)
  intro ε hε
  filter_upwards [hM (ε / 2) (half_pos hε)] with p hp
  refine ⟨hp.1, hSU.trans hp.2.1, ?_⟩
  intro η hη
  rw [hCount] at hη
  have hηF : η.add B ∈ Configuration.fibre U.carrier (γ.count U.carrier) :=
    hn ▸ windowDescent_add_mem_fibre hSU hη hB
  have h := insertionTailCutoff_eq_truncatedMove_sub U p (X := η) (Y := X) hp.2.1 hζOut
  rw [hζU, insertionInteriorDifference, windowDescent_middle_interaction hξ,
    windowDescent_middle_interaction hξ] at h
  rw [← insertionTailCutoff_eq_smallTruncatedMove hSU p hη.1 hX.1 hζ, h, windowDescentMove]
  calc
    _ = |(truncatedMove U p (η.add B) γ - M (η.add B)) -
        (truncatedMove U p (X.add B) γ - M (X.add B))| := by congr 1; ring
    _ ≤ |truncatedMove U p (η.add B) γ - M (η.add B)| +
        |truncatedMove U p (X.add B) γ - M (X.add B)| := abs_sub _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hp.2.2 _ hηF) (hp.2.2 _ hXF)
    _ = ε := add_halves ε


/-- Restricting first to the large window splits into the inner and middle
restrictions. -/
theorem windowDescent_split_restrict {S U : Window} (hSU : S.carrier ⊆ U.carrier)
    (γ : Configuration) :
    (γ.restrict S.carrier S.measurable).add
        (γ.restrict (U.carrier \ S.carrier) (U.measurable.diff S.measurable)) =
      γ.restrict U.carrier U.measurable := by
  apply Configuration.ext_measure
  change γ.measure.restrict S.carrier + γ.measure.restrict (U.carrier \ S.carrier) =
    γ.measure.restrict U.carrier
  rw [← Measure.restrict_union disjoint_sdiff_right (U.measurable.diff S.measurable),
    union_sdiff_self, union_eq_right.mpr hSU]

/-- The two finite counts in a nested split sum to the full enclosing count. -/
theorem windowDescent_split_count {S U : Window} (hSU : S.carrier ⊆ U.carrier)
    (γ : Configuration) :
    γ.count S.carrier + γ.count (U.carrier \ S.carrier) = γ.count U.carrier := by
  have hF := windowDescent_add_mem_fibre hSU (γ.restrict_fibre S.measurable S.bounded)
    (γ.restrict_fibre (U.measurable.diff S.measurable) (U.bounded.subset sdiff_subset))
  rw [windowDescent_split_restrict hSU γ] at hF
  have hN := hF.2
  rw [(γ.restrict_fibre U.measurable U.bounded).2] at hN
  exact_mod_cast hN.symm

/-- The nested split and the exterior restriction together reconstruct the
original configuration. -/
theorem windowDescent_reconstruct {S U : Window} (hSU : S.carrier ⊆ U.carrier)
    (γ : Configuration) :
    (γ.restrict S.carrier S.measurable).add
      ((γ.restrict (U.carrier \ S.carrier) (U.measurable.diff S.measurable)).add
        (γ.restrict U.carrierᶜ U.measurable.compl)) = γ := by
  have h := congrArg Configuration.measure (windowDescent_split_restrict hSU γ)
  apply Configuration.ext_measure
  change γ.measure.restrict S.carrier + (γ.measure.restrict (U.carrier \ S.carrier) +
    γ.measure.restrict U.carrierᶜ) = γ.measure
  rw [← add_assoc]
  change γ.measure.restrict S.carrier + γ.measure.restrict (U.carrier \ S.carrier) =
    γ.measure.restrict U.carrier at h
  rw [h, Measure.restrict_add_restrict_compl U.measurable]

/-- At the original configuration, uniform convergence on the larger count
fibre gives uniform convergence on the smaller count fibre. -/
theorem IsMoveLimit.exists_windowDescent {S U : Window} {γ : Configuration}
    {M : Configuration → ℝ} (hM : IsMoveLimit U γ M) (hSU : S.carrier ⊆ U.carrier) :
    ∃ G, IsMoveLimit S γ G := by
  let X := γ.restrict S.carrier S.measurable
  let B := γ.restrict (U.carrier \ S.carrier) (U.measurable.diff S.measurable)
  have h := hM.windowDescent hSU (γ.restrict_fibre S.measurable S.bounded)
    (γ.restrict_fibre (U.measurable.diff S.measurable) (U.bounded.subset sdiff_subset))
    (windowDescent_split_count hSU γ)
  rw [windowDescent_reconstruct hSU γ] at h
  exact ⟨windowDescentMove U M X B, h⟩

private theorem interiorHamiltonian_eq_of_inside_small {S U : Window} {η : Configuration}
    (hSU : S.carrier ⊆ U.carrier) (hη : η ∈ Configuration.Inside S.carrier) :
    interiorHamiltonian U η = interiorHamiltonian S η := by
  unfold interiorHamiltonian
  rw [restrict_measure_eq_self_of_inside_subset hη hSU,
    restrict_measure_eq_self_of_inside_subset hη (Subset.rfl)]

/-- The factor of the enclosing Gibbs weight that depends only on the fixed
middle configuration and the reference for the inner count fibre. -/
def windowDescentWeightFactor (β : ℝ) (U : Window) (M : Configuration → ℝ)
    (X B : Configuration) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-β * ((interiorHamiltonian U B).toReal + M (X.add B) +
    insertionInteraction U U.carrier X B)))

theorem windowDescentWeightFactor_pos (β : ℝ) (U : Window) (M : Configuration → ℝ)
    (X B : Configuration) : 0 < windowDescentWeightFactor β U M X B :=
  ENNReal.ofReal_pos.mpr (Real.exp_pos _)

theorem windowDescentWeightFactor_ne_top (β : ℝ) (U : Window) (M : Configuration → ℝ)
    (X B : Configuration) : windowDescentWeightFactor β U M X B ≠ ⊤ :=
  ENNReal.ofReal_ne_top

/-- With the middle points and count fixed, the outer weight is proportional
to the canonical inner Gibbs weight. The cross interaction has coefficient one. -/
theorem windowDescent_gibbsWeight (β : ℝ) {S U : Window} (hSU : S.carrier ⊆ U.carrier)
    (M : Configuration → ℝ) (X : Configuration) {η B : Configuration}
    (hη : η ∈ Configuration.Inside S.carrier) (hηs : η.Simple)
    (hB : B ∈ Configuration.Inside (U.carrier \ S.carrier)) (hBs : B.Simple) :
    gibbsWeight β U M (η.add B) = windowDescentWeightFactor β U M X B *
      gibbsWeight β S (windowDescentMove U M X B) η := by
  have hAddS := windowDescent_simple_add disjoint_sdiff_right hη hB hηs hBs
  have hTop (V : Window) {A : Configuration} (hA : A.Simple) :
      interiorHamiltonian V A ≠ ⊤ := by
    rw [interiorHamiltonian, ite_eq_left hA]
    exact EReal.coe_ne_top _
  simp only [gibbsWeight, hTop U hAddS, hTop S hηs, ite_false]
  rw [interiorHamiltonian_add_toReal_eq U hηs hBs hAddS,
    interiorHamiltonian_eq_of_inside_small hSU hη]
  unfold windowDescentWeightFactor windowDescentMove
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 2
  ring

end
end SineBetaDLR
end
