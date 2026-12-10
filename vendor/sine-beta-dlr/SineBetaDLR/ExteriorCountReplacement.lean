module

public import SineBetaDLR.ExteriorCountConditional
public import SineBetaDLR.ReplacementLaw
public import SineBetaDLR.ExteriorUniform

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal

namespace SineBetaDLR

noncomputable section

/-- Circular resampling reads the observed count from the common conditioning datum. -/
def exteriorCountCircularKernel (β : ℝ) {L : ℝ} (hL : 0 < L) :
    Kernel ExteriorCount Configuration where
  toFun d := circularReplacement β L hL d.2
  measurable' := (measurable_of_countable (circularReplacement β L hL)).comp measurable_snd

theorem exteriorCountCircularKernel_markov {β L : ℝ} (hβ : 0 < β) (hL : 0 < L) :
    IsMarkovKernel (exteriorCountCircularKernel β hL) :=
  ⟨fun d => circularReplacement_probability hβ hL d.2⟩

def exteriorCountReplacementTriple (P : PointProcess) (β : ℝ) {L : ℝ} (hL : 0 < L)
    (r : ℕ → Configuration) : Measure (ExteriorCount × Configuration × Configuration) :=
  exteriorCountMarginal P (intervalWindow L hL) ⊗ₘ
    (exteriorCountGibbsKernel β (intervalWindow L hL) r ×ₖ exteriorCountCircularKernel β hL)

def exteriorCountSplit (Λ : Window) (p : Configuration × Configuration) :
    ExteriorCount × Configuration × Configuration :=
  (exteriorCountDatum Λ p.1, p.1.restrict Λ.carrier Λ.measurable, p.2)

theorem measurable_exteriorCountSplit (Λ : Window) : Measurable (exteriorCountSplit Λ) :=
  ((measurable_exteriorCountDatum Λ).comp measurable_fst).prodMk
    (((Configuration.measurable_restrict Λ.measurable).comp measurable_fst).prodMk measurable_snd)

def exteriorCountRecombine (p : ExteriorCount × Configuration × Configuration) :
    Configuration × Configuration :=
  (p.2.1.add p.1.1, p.2.2)

theorem measurable_exteriorCountRecombine : Measurable exteriorCountRecombine :=
  (Configuration.measurable_add.comp (measurable_snd.fst.prodMk measurable_fst.fst)).prodMk
    measurable_snd.snd

theorem exteriorCountRecombine_split (Λ : Window) (p : Configuration × Configuration) :
    exteriorCountRecombine (exteriorCountSplit Λ p) = p := by
  refine Prod.ext ?_ ?_
  · apply Configuration.ext_measure
    change p.1.measure.restrict Λ.carrier + p.1.measure.restrict Λ.carrierᶜ = p.1.measure
    exact Measure.restrict_add_restrict_compl Λ.measurable
  · rfl

/-- The marked triple represents the actual full-configuration replacement law. -/
theorem CanonicalDLR.circularReplacementJoint_map_exteriorCount {β L : ℝ} {P : PointProcess}
    (hP : CanonicalDLR β P) (hL : 0 < L) {r : ℕ → Configuration}
    (hr : ∀ j, r j ∈ Configuration.fibre (box L) j) :
    (circularReplacementJoint P β hL).map (exteriorCountSplit (intervalWindow L hL)) =
      exteriorCountReplacementTriple P β hL r := by
  let Λ := intervalWindow L hL
  let j := fun γ : Configuration =>
    (exteriorCountDatum Λ γ, γ.restrict Λ.carrier Λ.measurable)
  have hj : Measurable j := measurable_exteriorCountInterior Λ
  let R := exteriorCountCircularKernel β hL
  let K := exteriorCountGibbsKernel β Λ r
  have hR : IsMarkovKernel R := exteriorCountCircularKernel_markov hP.1 hL
  let R₀ := circularReplacementKernel β hL (fun γ => γ.count Λ.carrier)
    (Configuration.measurable_count Λ.measurable)
  have hR₀ : IsMarkovKernel R₀ :=
    circularReplacementKernel_markov hP.1 hL _ (Configuration.measurable_count Λ.measurable)
  change ((P : Measure Configuration) ⊗ₘ R₀).map (exteriorCountSplit Λ) =
    exteriorCountMarginal P Λ ⊗ₘ (K ×ₖ R)
  ext T hT
  let U : Set ((ExteriorCount × Configuration) × Configuration) :=
    (fun p : (ExteriorCount × Configuration) × Configuration => (p.1.1, p.1.2, p.2)) ⁻¹' T
  have hU : MeasurableSet U := hT.preimage
    (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  let G := fun p : ExteriorCount × Configuration => R p.1 (Prod.mk p ⁻¹' U)
  have hG : Measurable G :=
    (R.comap Prod.fst measurable_fst).measurable_kernel_prodMk_left hU
  rw [Measure.map_apply (measurable_exteriorCountSplit Λ) hT,
    Measure.compProd_apply (hT.preimage (measurable_exteriorCountSplit Λ)), Measure.compProd_apply hT]
  calc
    _ = ∫⁻ γ, G (j γ) ∂(P : Measure Configuration) := rfl
    _ = ∫⁻ p, G p ∂exteriorCountInteriorLaw P Λ := (lintegral_map hG hj).symm
    _ = ∫⁻ d, ∫⁻ X, G (d, X) ∂K d ∂exteriorCountMarginal P Λ := by
      rw [hP.exteriorCountInteriorLaw_eq_compProd Λ hr]
      exact Measure.lintegral_compProd hG
    _ = _ := by
      apply lintegral_congr
      intro d
      rw [Kernel.prod_apply' K R d (hT.preimage measurable_prodMk_left)]
      rfl

theorem CanonicalDLR.exteriorCountReplacementTriple_map_recombine {β L : ℝ} {P : PointProcess}
    (hP : CanonicalDLR β P) (hL : 0 < L) {r : ℕ → Configuration}
    (hr : ∀ j, r j ∈ Configuration.fibre (box L) j) :
    (exteriorCountReplacementTriple P β hL r).map exteriorCountRecombine =
      circularReplacementJoint P β hL := by
  rw [← hP.circularReplacementJoint_map_exteriorCount hL hr,
    Measure.map_map measurable_exteriorCountRecombine
      (measurable_exteriorCountSplit (intervalWindow L hL))]
  have hid : exteriorCountRecombine ∘ exteriorCountSplit (intervalWindow L hL) = id :=
    funext (exteriorCountRecombine_split (intervalWindow L hL))
  rw [hid, Measure.map_id]

/-- The Borel set where the entire marked fibre has a uniform move limit. -/
def exteriorCountUniformSet (Λ : Window) (r : ℕ → Configuration) : Set ExteriorCount :=
  {d | d.1 ∈ exteriorUniformSet Λ r (fun _ => d.2)}

theorem measurableSet_exteriorCountUniformSet (Λ : Window) (r : ℕ → Configuration) :
    MeasurableSet (exteriorCountUniformSet Λ r) := by
  have h : exteriorCountUniformSet Λ r =
      ⋃ j : ℕ, exteriorUniformSet Λ r (fun _ => j) ×ˢ ({j} : Set ℕ) := by
    ext d
    simp [exteriorCountUniformSet]
  rw [h]
  exact MeasurableSet.iUnion fun j =>
    (measurableSet_exteriorUniformSet Λ r measurable_const).prod (measurableSet_singleton j)

theorem IsMoveLimit.exteriorCountDatum_mem_uniformSet {Λ : Window}
    {γ : Configuration} {M : Configuration → ℝ} (hM : IsMoveLimit Λ γ M)
    (hΛ : IsCompact Λ.carrier) {r : ℕ → Configuration}
    (hr : ∀ j, r j ∈ Configuration.fibre Λ.carrier j) :
    exteriorCountDatum Λ γ ∈ exteriorCountUniformSet Λ r := by
  let ξ := (exteriorCountDatum Λ γ).1
  let n : Configuration → ℕ := fun _ => γ.count Λ.carrier
  change ξ ∈ exteriorUniformSet Λ r n
  apply (mem_exteriorUniformSet_iff Λ hΛ r n ξ (hr _)).mpr
  refine ⟨γ.restrict_inside Λ.measurable.compl, ?_⟩
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hM.uniform_exteriorPotentialCutoff hr
    (n := n) rfl (ε / 2) (half_pos hε))
  refine ⟨N, fun p hp q hq η hη => ?_⟩
  let a := M η - M (r (γ.count Λ.carrier))
  calc
    dist (exteriorPotentialCutoff Λ r n p ξ η) (exteriorPotentialCutoff Λ r n q ξ η) ≤
        dist (exteriorPotentialCutoff Λ r n p ξ η) a +
          dist a (exteriorPotentialCutoff Λ r n q ξ η) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by
      rw [dist_comm a, Real.dist_eq, Real.dist_eq]
      exact add_lt_add (hN p hp η hη) (hN q hq η hη)
    _ = ε := add_halves ε

theorem CanonicalDLR.ae_mem_exteriorCountUniformSet {β : ℝ} {P : PointProcess}
    (hP : CanonicalDLR β P) (Λ : Window) (hΛ : IsCompact Λ.carrier)
    {r : ℕ → Configuration} (hr : ∀ j, r j ∈ Configuration.fibre Λ.carrier j) :
    ∀ᵐ d ∂exteriorCountMarginal P Λ, d ∈ exteriorCountUniformSet Λ r := by
  unfold exteriorCountMarginal
  rw [ae_map_iff (p := fun d => d ∈ exteriorCountUniformSet Λ r)
    (measurable_exteriorCountDatum Λ).aemeasurable
    (measurableSet_exteriorCountUniformSet Λ r)]
  rcases hP.2 Λ with ⟨A, K, _hA, hPA, _hK, _hKm, hKA, _hDLR⟩
  filter_upwards [hPA] with γ hγ
  obtain ⟨M, hM, _hZ₀, _hZTop, _hKG⟩ := hKA γ hγ
  exact hM.exteriorCountDatum_mem_uniformSet hΛ hr

end

end SineBetaDLR

end
