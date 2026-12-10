module

public import SineBetaTailTriviality.CompactDeformation
public import SineBetaTailTriviality.ShiftJacobian
public import SineBetaTailTriviality.OrderedSector

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaTailTriviality

open SineBetaDLR

/-- The increasing deformation preserves its centered support window. -/
theorem deformationHomeomorph_image_window (D : CompactLipschitzDeformation) (a : ℝ)
    (ha : |a| * (D.lip : ℝ) < 1) :
    deformationHomeomorph D a ha '' (deformationWindow D).carrier = (deformationWindow D).carrier :=
  image_eq_self_of_fixed_compl _ (deformationHomeomorph_eq_id_on_window_compl D a ha)

/-- Apply the compactly supported scalar deformation to the configuration. -/
noncomputable def localizedDeformation (D : CompactLipschitzDeformation) (a : ℝ)
    (ha : |a| * (D.lip : ℝ) < 1) : Configuration → Configuration :=
  configurationPush (deformationHomeomorph D a ha)

theorem measurable_localizedDeformation (D : CompactLipschitzDeformation) (a : ℝ)
    (ha : |a| * (D.lip : ℝ) < 1) : Measurable (localizedDeformation D a ha) :=
  measurable_configurationPush _

/-- The exterior observation is unchanged by the deformation. -/
theorem exterior_localizedDeformation_eq (D : CompactLipschitzDeformation) (a : ℝ)
    (ha : |a| * (D.lip : ℝ) < 1) (γ : Configuration) :
    (deformationWindow D).exterior (localizedDeformation D a ha γ) =
      (deformationWindow D).exterior γ :=
  restrict_configurationPush_eq_of_eqOn (deformationHomeomorph D a ha)
    (deformationWindow D).measurable.compl (deformationHomeomorph_eq_id_on_window_compl D a ha) γ

theorem localizedDeformation_glueTuple (D : CompactLipschitzDeformation) (a : ℝ)
    (ha : |a| * (D.lip : ℝ) < 1) {η : Configuration}
    (hη : η ∈ Configuration.Inside (deformationWindow D).carrierᶜ)
    {n : ℕ} (x : Fin n → ℝ) :
    localizedDeformation D a ha (η.add (Configuration.ofTuple x)) =
      η.add (Configuration.ofTuple (tupleTransport (deformationHomeomorph D a ha) n x)) := by
  unfold localizedDeformation
  rw [configurationPush_add, configurationPush_ofTuple, configurationPush_eq_self_of_inside
    _ (deformationWindow D).measurable.compl
      (deformationHomeomorph_eq_id_on_window_compl D a ha) hη]
  rfl

/-- The Borel derivative set from one-dimensional Rademacher differentiation
supplies the labelled-sector Jacobian formula for every compact Lipschitz deformation. -/
theorem map_labelledInteriorVolume_withDensity_deformationJacobian
    (D : CompactLipschitzDeformation) (a : ℝ) (ha : |a| * (D.lip : ℝ) < 1) (n : ℕ) :
    ((labelledInteriorVolume (deformationWindow D) n).withDensity
      (tupleJacobian (deformationDerivative D a))).map
        (tupleTransport (deformationHomeomorph D a ha) n) =
          labelledInteriorVolume (deformationWindow D) n := by
  obtain ⟨S, hS, hFull, hDeriv⟩ := exists_borel_deformation_derivative_set D
  exact map_labelledInteriorVolume_withDensity_jacobian (deformationHomeomorph D a ha)
    (lipschitz_deformationHomeomorph D a ha) (deformationWindow D)
    (deformationHomeomorph_image_window D a ha) n (deformationDerivative D a) hS hFull (hDeriv a)

theorem tupleTransport_deformation_preimage_orderedTupleSet
    (D : CompactLipschitzDeformation) (a : ℝ) (ha : |a| * (D.lip : ℝ) < 1) (n : ℕ) :
    tupleTransport (deformationHomeomorph D a ha) n ⁻¹' orderedTupleSet n = orderedTupleSet n := by
  ext x
  change StrictMono (fun i => deformationHomeomorph D a ha (x i)) ↔ StrictMono x
  have he := strictMono_deformationHomeomorph D a ha
  exact ⟨fun hx i j hij => he.lt_iff_lt.mp (hx hij), he.comp⟩

/-- Restrict the labelled Jacobian identity to the invariant increasing chamber. -/
theorem map_orderedInteriorVolume_withDensity_deformationJacobian
    (D : CompactLipschitzDeformation) (a : ℝ) (ha : |a| * (D.lip : ℝ) < 1) (n : ℕ) :
    ((orderedInteriorVolume (deformationWindow D) n).withDensity
      (tupleJacobian (deformationDerivative D a))).map
        (tupleTransport (deformationHomeomorph D a ha) n) =
          orderedInteriorVolume (deformationWindow D) n :=
  map_restrict_withDensity_of_preimage_eq
    (map_labelledInteriorVolume_withDensity_deformationJacobian D a ha n)
    (measurableSet_orderedTupleSet n)
    (tupleTransport_deformation_preimage_orderedTupleSet D a ha n)

/-- Positivity of the scalar derivatives gives preservation of null sets on
ordered sectors, including the empty sector. -/
theorem quasiMeasurePreserving_tupleTransport_deformation
    (D : CompactLipschitzDeformation) (a : ℝ) (ha : |a| * (D.lip : ℝ) < 1) (n : ℕ) :
    QuasiMeasurePreserving (tupleTransport (deformationHomeomorph D a ha) n)
      (orderedInteriorVolume (deformationWindow D) n)
      (orderedInteriorVolume (deformationWindow D) n) :=
  quasiMeasurePreserving_of_withDensity_jacobian (tupleTransport _ _).measurable
    (measurable_tupleJacobian (measurable_deformationDerivative D a))
    (ae_of_all _ (tupleJacobian_ne_zero_of_pos (deformationDerivative_pos D ha)))
    (map_orderedInteriorVolume_withDensity_deformationJacobian D a ha n)

end SineBetaTailTriviality

end
