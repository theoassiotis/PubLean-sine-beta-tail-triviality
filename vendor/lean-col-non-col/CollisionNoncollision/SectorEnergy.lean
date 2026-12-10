module

public import CollisionNoncollision.WindowSquareMeasurable

/-! The common-core window energy under sector disintegration in §3.1.
The factor 1/2 is in the square field and the factor 1/n! is solely in
the conditional law. -/

@[expose] public section

namespace CollisionNoncollision

open Filter MeasureTheory Set
open scoped Classical ENNReal Function

noncomputable section

theorem exteriorLaw_ae_outside (μ : Law) (r : ℝ) :
    ∀ᵐ η ∂(exteriorLaw μ r), η.measure (window r) = 0 := by
  have he : Measurable (exterior r) :=
    SineBetaDLR.Configuration.measurable_restrict (measurableSet_window r).compl
  have hset : MeasurableSet {η : Configuration | η.measure (window r) = 0} :=
    measurableSet_eq_fun (SineBetaDLR.Configuration.measurable_apply (measurableSet_window r))
      measurable_const
  unfold exteriorLaw
  apply (ae_map_iff he.aemeasurable hset).mpr
  exact Eventually.of_forall fun θ => by
    change θ.measure.restrict (window r)ᶜ (window r) = 0
    simp [Measure.restrict_apply (measurableSet_window r)]

theorem iUnion_insideSector (r : ℝ) :
    (⋃ n : ℕ, insideSector r n) = SineBetaDLR.Configuration.Inside (window r) := by
  ext ξ
  constructor
  · intro h
    obtain ⟨n, hn⟩ := mem_iUnion.mp h
    exact hn.1
  · intro h
    exact mem_iUnion.mpr ⟨ξ.count (window r), h,
      ξ.measure_eq_count (measurableSet_window r) (Metric.isBounded_Ioo (-r) r)⟩

theorem pairwiseDisjoint_insideSector (r : ℝ) :
    Pairwise (Disjoint on insideSector r) := by
  intro n m hnm
  apply disjoint_left.mpr
  intro ξ hn hm
  exact hnm (by exact_mod_cast hn.2.symm.trans hm.2 :
    n = m)

/-- Decompose the expectation of a nonnegative function on configurations
over all labelled sectors, using (1.9) once on each sector. -/
theorem lintegral_disintegrate_sectors {μ : Law} {r : ℝ} {p : SectorDensities}
    (hreg : ∀ n, IsSectorDensity μ r n (p r n)) {F : Configuration → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ θ, F θ ∂(μ : Measure Configuration)) =
      ∫⁻ η, (∑' n : ℕ, (↑(n.factorial) : ℝ≥0∞)⁻¹ *
        ∫⁻ x, (p r n (η, x) : ℝ≥0∞) * F (η.add (SineBetaDLR.Configuration.ofTuple x))
          ∂(windowVolume r n)) ∂(exteriorLaw μ r) := by
  let G (p : Configuration × Configuration) := F (p.1.add p.2)
  have hG : Measurable G := hF.comp SineBetaDLR.Configuration.measurable_add
  have he : ∀ᵐ η ∂(exteriorLaw μ r), ∀ n : ℕ,
      (∫⁻ ξ in insideSector r n, G (η, ξ) ∂(insideGivenOutside μ r η)) =
        (↑(n.factorial) : ℝ≥0∞)⁻¹ *
          ∫⁻ x, (p r n (η, x) : ℝ≥0∞) * F (η.add (SineBetaDLR.Configuration.ofTuple x))
            ∂(windowVolume r n) :=
    ae_all_iff.mpr fun n => (hreg n).ae_lintegral hG
  rw [lintegral_disintegrate μ r hF]
  apply lintegral_congr_ae
  filter_upwards [insideGivenOutside_ae_inside μ r, he] with η hη hsector
  calc
    _ = ∫⁻ ξ in ⋃ n : ℕ, insideSector r n, G (η, ξ) ∂(insideGivenOutside μ r η) := by
      rw [iUnion_insideSector, Measure.restrict_eq_self_of_ae_mem hη]
    _ = ∑' n : ℕ, ∫⁻ ξ in insideSector r n, G (η, ξ) ∂(insideGivenOutside μ r η) :=
      lintegral_iUnion (fun n => SineBetaDLR.Configuration.measurableSet_fibre (measurableSet_window r) n)
        (pairwiseDisjoint_insideSector r) _
    _ = _ := tsum_congr hsector

/-- Glue a chart to an exterior configuration carried outside the window. -/
theorem interior_exterior_add_tuple {r : ℝ} {η : Configuration}
    (hη : η.measure (window r) = 0) {n : ℕ} {x : Tuple n} (hx : x ∈ windowTuples r n) :
    let θ := η.add (SineBetaDLR.Configuration.ofTuple x)
    interior r θ = SineBetaDLR.Configuration.ofTuple x ∧ exterior r θ = η := by
  have hξ := (SineBetaDLR.ofTuple_mem_fibre x (fun i => hx i trivial)).1
  have hξ₀ : (SineBetaDLR.Configuration.ofTuple x).measure (window r)ᶜ = 0 := hξ
  have hη₀ : η.measure.restrict (window r) = 0 := Measure.restrict_eq_zero.mpr hη
  have hηc : η.measure.restrict (window r)ᶜ = η.measure := by
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (by simpa using hη))
  have hξi : (SineBetaDLR.Configuration.ofTuple x).measure.restrict (window r) =
      (SineBetaDLR.Configuration.ofTuple x).measure :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hξ₀)
  constructor <;> apply SineBetaDLR.Configuration.ext_measure
  · change (η.measure + (SineBetaDLR.Configuration.ofTuple x).measure).restrict (window r) = _
    rw [Measure.restrict_add, hη₀, hξi, zero_add]
  · change (η.measure + (SineBetaDLR.Configuration.ofTuple x).measure).restrict (window r)ᶜ = η.measure
    rw [Measure.restrict_add, hηc, Measure.restrict_eq_zero.mpr hξ₀, add_zero]

/-- Coordinate energy in one labelled sector, extended by zero off that chart. -/
def sectorEnergyDensity (r : ℝ) (f : Configuration → ℝ) {n : ℕ}
    (p : Configuration × Tuple n) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / 2 * ∑ i : Fin n, (sectorPartial r f i p) ^ 2)

theorem measurable_sectorEnergyDensity {f : Configuration → ℝ}
    (hf : IsLocalSmooth f) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    Measurable (sectorEnergyDensity r f (n := n)) :=
  (measurable_const.mul
    (Finset.measurable_sum _ fun i _ => (measurable_sectorPartial hf hr i).pow_const 2)).ennreal_ofReal

theorem windowSquare_eq_sectorEnergyDensity {f : Configuration → ℝ} (hf : IsLocalSmooth f)
    {r : ℝ} (hr : 0 < r) {η : Configuration} (hη : η.measure (window r) = 0)
    {n : ℕ} {x : Tuple n} (hx : x ∈ windowTuples r n) :
    windowSquare r f (η.add (SineBetaDLR.Configuration.ofTuple x)) =
      sectorEnergyDensity r f (η, x) := by
  have ⟨hinterior, hexterior⟩ := interior_exterior_add_tuple hη hx
  have hηext : exterior r η = η := by
    apply SineBetaDLR.Configuration.ext_measure
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (by simpa using hη))
  have he : sectorRep r (η.add (SineBetaDLR.Configuration.ofTuple x)) f (n := n) =
      sectorRep r η f (n := n) := by
    unfold sectorRep
    rw [hexterior, hηext]
  rw [windowSquare_eq_of_chart hf hr _ hx hinterior.symm]
  simp only [sectorEnergyDensity, sectorPartial, ite_eq_left hx, he]

/-- The paper's weighted decomposition of the finite-window energy on the
smooth core. The formula includes the zero-particle sector. -/
theorem lintegral_windowSquare_disintegrate {μ : Law} {p : SectorDensities} {r : ℝ}
    (hr : 0 < r) (hreg : ∀ n, IsSectorDensity μ r n (p r n))
    {f : Configuration → ℝ} (hf : IsLocalSmooth f) :
    (∫⁻ θ, windowSquare r f θ ∂(μ : Measure Configuration)) =
      ∫⁻ η, (∑' n : ℕ, (↑(n.factorial) : ℝ≥0∞)⁻¹ *
        ∫⁻ x, (p r n (η, x) : ℝ≥0∞) * sectorEnergyDensity r f (η, x)
          ∂(windowVolume r n)) ∂(exteriorLaw μ r) := by
  rw [lintegral_disintegrate_sectors hreg (measurable_windowSquare hf hr)]
  apply lintegral_congr_ae
  filter_upwards [exteriorLaw_ae_outside μ r] with η hη
  apply tsum_congr
  intro n
  congr 1
  apply lintegral_congr_ae
  have hm : MeasurableSet (windowTuples r n) :=
    MeasurableSet.univ_pi fun _ => measurableSet_window r
  filter_upwards [ae_restrict_mem hm] with x hx
  rw [windowSquare_eq_sectorEnergyDensity hf hr hη hx]

theorem windowSquare_le_squareField {f : Configuration → ℝ} (hf : IsLocalSmooth f)
    {r : ℝ} (hr : 0 < r) (θ : Configuration) : windowSquare r f θ ≤ squareField f θ := by
  obtain ⟨n, hn⟩ := exists_nat_gt r
  exact (windowSquare_mono hf hr (by linarith) θ).trans
    (le_iSup (fun k : ℕ => windowSquare ((k : ℝ) + 1) f θ) n)

end

end CollisionNoncollision

end
