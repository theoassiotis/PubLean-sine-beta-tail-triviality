module

public import SineBetaDLR.ConfigurationBorel
public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Topology.TietzeExtension
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped Classical ENNReal BoundedContinuousFunction

namespace SineBetaDLR.Configuration
noncomputable section

local instance instVagueTopologyMarked : TopologicalSpace Configuration := vagueTopology

                                                                                         
instance vague_regularSpace : RegularSpace Configuration := by
  change @RegularSpace Configuration (⨅ f : {f : ℝ → ℝ // Continuous f ∧ HasCompactSupport f},
    TopologicalSpace.induced (fun γ : Configuration => ∫ x, f.val x ∂γ.measure) inferInstance)
  exact regularSpace_iInf (fun _ => regularSpace_induced _)

/-- Second countability and separation metrize the existing vague topology. -/
instance vague_metrizableSpace : MetrizableSpace Configuration := inferInstance

/-- Normality is available for extension arguments without changing the topology. -/
instance vague_normalSpace : NormalSpace Configuration := inferInstance

/-- Configurations paired with an atom, including atoms with multiplicity. -/
def markedAtomLocus : Set (Configuration × ℝ) := {p | 0 < p.1.measure {p.2}}

private theorem exists_atomFree_test (γ : Configuration) {x : ℝ}
    (hx : γ.measure {x} = 0) :
    ∃ f : C(ℝ, ℝ), HasCompactSupport f ∧ (∀ y, 0 ≤ f y) ∧ f x = 1 ∧
      (∫ y, f y ∂γ.measure) = 0 := by
  have hxs : x ∉ γ.measure.support := by
    intro hs
    have h := γ.one_le_measure_singleton_of_mem_support hs
    simp [hx] at h
  obtain ⟨f,hf1,hfc,hfs,hfr⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    (isCompact_singleton : IsCompact ({x} : Set ℝ))
    (Measure.isOpen_compl_support (μ := γ.measure))
    (singleton_subset_iff.mpr hxs)
  refine ⟨f,hfc,fun y => (hfr y).1,by simpa using hf1 (mem_singleton x),?_⟩
  apply integral_eq_zero_of_ae
  filter_upwards [γ.measure.support_mem_ae] with y hy
  exact image_eq_zero_of_notMem_tsupport (fun hs => hfs hs hy)

private theorem value_le_integral_of_atom (η : Configuration) {y : ℝ}
    (hy : 0 < η.measure {y}) (f : C(ℝ, ℝ)) (hfc : HasCompactSupport f)
    (hf : ∀ z, 0 ≤ f z) : f y ≤ ∫ z, f z ∂η.measure := by
  obtain ⟨n,hn⟩ := η.naturalMass {y} (measurableSet_singleton y) (isCompact_singleton.isBounded : Bornology.IsBounded ({y} : Set ℝ))
  have hnpos : 0 < n := by exact_mod_cast (hn ▸ hy)
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hnpos
  have hi := setIntegral_le_integral (s := ({y} : Set ℝ))
    (f.continuous.integrable_of_hasCompactSupport hfc (μ := η.measure))
    (ae_of_all _ hf)
  rw [integral_singleton, measureReal_def, hn, ENNReal.toReal_natCast, smul_eq_mul] at hi
  exact (le_mul_of_one_le_left (hf y) hnr).trans hi

/-- The marked-atom locus is closed for the original vague configuration
and ordinary real topologies. A compact test separates a non-atom from all
nearby marked configurations. -/
theorem isClosed_markedAtomLocus : IsClosed markedAtomLocus := by
  rw [← isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨γ,x⟩ hx
  have hz : γ.measure {x} = 0 := by
    exact le_antisymm (le_of_not_gt hx) bot_le
  obtain ⟨f,hfc,hfn,hfx,hfi⟩ := exists_atomFree_test γ hz
  have hc : Continuous (fun p : Configuration × ℝ => ∫ y, f y ∂p.1.measure) :=
    (continuous_integral_test f f.continuous hfc).comp continuous_fst
  have hv : Continuous (fun p : Configuration × ℝ => f p.2) := f.continuous.comp continuous_snd
  have hi : ∀ᶠ p : Configuration × ℝ in 𝓝 (γ,x), (∫ y, f y ∂p.1.measure) < (1/2 : ℝ) :=
    hc.continuousAt.eventually (Iio_mem_nhds (by simp [hfi]))
  have hf : ∀ᶠ p : Configuration × ℝ in 𝓝 (γ,x), (1/2 : ℝ) < f p.2 :=
    hv.continuousAt.eventually (Ioi_mem_nhds (by simpa [hfx] using (show (1/2 : ℝ) < 1 by norm_num)))
  filter_upwards [hi,hf] with p hpI hpF
  intro hp
  exact (not_lt_of_ge (value_le_integral_of_atom p.1 hp f hfc hfn)) (hpI.trans hpF)

/-- Its Borel measurability uses the original evaluation sigma-field. -/
theorem measurableSet_markedAtomLocus : MeasurableSet markedAtomLocus :=
  isClosed_markedAtomLocus.measurableSet

/-- Real continuous statistics on marked configurations extend continuously
into the ambient configuration-mark product. -/
theorem exists_markedAtomLocus_extension (f : C(markedAtomLocus, ℝ)) :
    ∃ g : C(Configuration × ℝ, ℝ), g.restrict markedAtomLocus = f :=
  f.exists_restrict_eq isClosed_markedAtomLocus

/-- Bounded marked statistics admit an extension with the same supremum norm. -/
theorem exists_markedAtomLocus_bounded_extension (f : markedAtomLocus →ᵇ ℝ) :
    ∃ g : (Configuration × ℝ) →ᵇ ℝ, ‖g‖ = ‖f‖ ∧ g.domRestrict markedAtomLocus = f :=
  f.exists_norm_eq_domRestrict_eq_of_closed isClosed_markedAtomLocus

end
end SineBetaDLR.Configuration
end
