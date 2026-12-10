module

public import SineBetaDLR.BinomialLaw
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

@[expose] public section

open MeasureTheory Set Topology
open scoped Classical ENNReal BigOperators CompactlySupported

namespace SineBetaDLR.Configuration

noncomputable section

local instance : TopologicalSpace Configuration := Configuration.vagueTopology

theorem continuous_integral_test (f : ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) : Continuous (fun γ : Configuration => ∫ x, f x ∂γ.measure) := by
  let g : {f : ℝ → ℝ // Continuous f ∧ HasCompactSupport f} := ⟨f, hf, hc⟩
  apply continuous_iff_le_induced.mpr
  exact iInf_le _ g

theorem measurable_integral_test (f : ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) :
    Measurable (fun γ : Configuration => ∫ x, f x ∂γ.measure) := by
  simp_rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part
    (hf.integrable_of_hasCompactSupport hc)]
  exact ((Measure.measurable_lintegral (hf.measurable.ennreal_ofReal)).comp
    measurable_measure).ennreal_toReal.sub
    ((Measure.measurable_lintegral (hf.measurable.neg.ennreal_ofReal)).comp
      measurable_measure).ennreal_toReal

instance vague_t2Space : T2Space Configuration := by
  apply (t2Space_iff Configuration).mpr
  intro γ η hne
  obtain ⟨f, hdiff⟩ : ∃ f : ℝ →C_c ℝ, (∫ x, f x ∂γ.measure) ≠ ∫ x, f x ∂η.measure := by
    by_contra! h
    exact hne (ext_measure (Measure.ext_of_integral_eq_on_compactlySupported h))
  obtain ⟨U, V, hU, hV, hγ, hη, hUV⟩ := t2_separation hdiff
  let G := fun ζ : Configuration => ∫ x, f x ∂ζ.measure
  have hG : Continuous G := continuous_integral_test f f.continuous f.hasCompactSupport
  exact ⟨G ⁻¹' U, G ⁻¹' V, hU.preimage hG, hV.preimage hG, hγ, hη, hUV.preimage G⟩

theorem integral_ofTuple {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (x : Fin n → ℝ) (f : ℝ → E) :
    (∫ y, f y ∂(ofTuple x).measure) = ∑ i, f (x i) := by
  change (∫ y, f y ∂(∑ i, Measure.dirac (x i))) = _
  rw [integral_finsetSum_measure (fun i _ => integrable_dirac (by simp))]
  simp

theorem continuous_ofTuple (n : ℕ) : Continuous (@ofTuple n) := by
  apply continuous_iInf_rng.mpr
  intro f
  apply continuous_induced_rng.mpr
  simp_rw [Function.comp_def, integral_ofTuple]
  exact continuous_finsetSum _ (fun i _ => f.property.1.comp (continuous_apply i))

/-- A configuration in the fibre has a tuple representative, including when
several labels coincide. -/
theorem exists_tuple_of_mem_fibre {s : Set ℝ} {n : ℕ}
    (hs : MeasurableSet s) {γ : Configuration} (hγ : γ ∈ fibre s n) :
    ∃ x : Fin n → s, ofTuple (fun i => (x i : ℝ)) = γ := by
  obtain ⟨X, hXs, hNat, hRep⟩ :=
    γ.exists_finset_sum_smul_dirac_of_inside hs hγ.1 hγ.2
  choose k _hkpos hk using fun x : X => hNat x x.property
  have hRep' : γ.measure = ∑ x : X, (k x : ℝ≥0∞) • Measure.dirac (x : ℝ) := by
    calc
      γ.measure = ∑ x : X, γ.measure {(x : ℝ)} • Measure.dirac (x : ℝ) := by
        exact hRep.trans (Finset.sum_coe_sort X
          (fun x : ℝ => γ.measure {x} • Measure.dirac x)).symm
      _ = _ := Finset.sum_congr rfl fun x _ => by rw [hk x]
  have hMass : γ.measure univ = n := by
    rw [← measure_add_measure_compl hs, hγ.2, show γ.measure sᶜ = 0 from hγ.1, add_zero]
  have hCard : Fintype.card (Σ x : X, Fin (k x)) = n := by
    simp only [Fintype.card_sigma, Fintype.card_fin]
    have h := congrArg (fun μ : Measure ℝ => μ univ) hRep'
    simp only [hMass, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (mem_univ _), mul_one] at h
    exact_mod_cast h.symm
  let e : Fin n ≃ (Σ x : X, Fin (k x)) := (Fintype.equivFinOfCardEq hCard).symm
  refine ⟨fun i => ⟨(e i).1, hXs (e i).1.property⟩, ext_measure ?_⟩
  change (∑ i, Measure.dirac ((e i).1 : ℝ)) = γ.measure
  rw [hRep']
  calc
    (∑ i, Measure.dirac ((e i).1 : ℝ)) = ∑ a : (Σ x : X, Fin (k x)),
        Measure.dirac (a.1 : ℝ) :=
      e.sum_comp (fun a => Measure.dirac (a.1 : ℝ))
    _ = _ := by simp [Fintype.sum_sigma, Nat.cast_smul_eq_nsmul]

/-- Labelling the particles maps a compact tuple space continuously and
surjectively to the fixed-count fibre with its vague topology. -/
def fibreTuple {s : Set ℝ} {n : ℕ} (x : Fin n → s) : fibre s n :=
  ⟨ofTuple (fun i => x i), ofTuple_mem_fibre _ (fun i => (x i).property)⟩

theorem continuous_fibreTuple (s : Set ℝ) (n : ℕ) : Continuous (@fibreTuple s n) := by
  apply Continuous.subtype_mk
  exact (continuous_ofTuple n).comp
    (continuous_pi (fun i => continuous_subtype_val.comp (continuous_apply i)))

theorem surjective_fibreTuple {s : Set ℝ} (hs : MeasurableSet s) (n : ℕ) :
    Function.Surjective (@fibreTuple s n) := by
  intro γ
  obtain ⟨x, hx⟩ := exists_tuple_of_mem_fibre hs γ.property
  exact ⟨x, Subtype.ext hx⟩

theorem isQuotientMap_fibreTuple {s : Set ℝ} (hs : MeasurableSet s)
    (hc : IsCompact s) (n : ℕ) : IsQuotientMap (@fibreTuple s n) := by
  let _ : CompactSpace s := isCompact_iff_compactSpace.mp hc
  apply IsClosedMap.isQuotientMap _ (continuous_fibreTuple s n) (surjective_fibreTuple hs n)
  intro t ht
  exact (ht.isCompact.image (continuous_fibreTuple s n)).isClosed

end

end SineBetaDLR.Configuration

end
