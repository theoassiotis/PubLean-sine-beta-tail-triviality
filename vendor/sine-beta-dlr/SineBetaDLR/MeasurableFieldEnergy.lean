module

public import SineBetaDLR.MeasurableLocalField
public import SineBetaDLR.PlanarCutoffComparison
public import SineBetaDLR.DiscreteEnergyRadii

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaDLR

noncomputable section

variable (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)]

abbrev ConfigFieldCode := Configuration × CompatibleLocalFieldCode q

def codedTruncatedField (ε : ℝ) (z : ConfigFieldCode q × Plane) : Plane :=
  truncatedField z.1.1 (fun X => borelLocalFieldRepresentative q (z.1.2, X)) ε z.2

theorem measurable_codedTruncatedField (ε : ℝ) : Measurable (codedTruncatedField q ε) := by
  apply Measurable.sub
  · exact (measurable_borelLocalFieldRepresentative q).comp (measurable_fst.snd.prodMk measurable_snd)
  · exact (measurable_cutoffCorrection ε).comp (measurable_fst.fst.prodMk measurable_snd)

def codedStripEnergy (ε R : ℝ) (z : ConfigFieldCode q) : EReal :=
  stripEnergy z.1 (fun X => borelLocalFieldRepresentative q (z.2, X)) ε R

theorem measurable_codedStripEnergy (ε R : ℝ) : Measurable (codedStripEnergy q ε R) := by
  let F := fun z : ConfigFieldCode q × Plane => ENNReal.ofReal (‖codedTruncatedField q ε z‖ ^ 2)
  have hF : Measurable F := (measurable_codedTruncatedField q ε).norm.pow_const _
    |>.ennreal_ofReal
  have hi := hF.lintegral_prod_right' (ν := (volume : Measure Plane).restrict (strip R))
  change Measurable (fun z => ((ENNReal.ofReal ((2 * R)⁻¹ * (2 * Real.pi)⁻¹) *
    (∫⁻ X in strip R, F (z, X)) : ℝ≥0∞) : EReal) + (Real.log ε : EReal))
  exact ((measurable_const.mul hi).coe_ereal_ennreal).add_const _

/-- Cutoff sequence tending to zero through positive radii. -/
def fieldCutoffSequence (k : ℕ) : ℝ := ((k : ℝ) + 2)⁻¹

theorem tendsto_fieldCutoffSequence : Tendsto fieldCutoffSequence atTop (𝓝[>] (0 : ℝ)) :=
  tendsto_inv_atTop_nhdsGT_zero.comp
    (tendsto_atTop_add_const_right _ 2 (tendsto_natCast_atTop_atTop (R := ℝ)))

/-- Both limiting operations here have countable indices, so this expression
is Borel on configurations paired with field codes. -/
def codedCutoffEnergy (ε : ℝ) (z : ConfigFieldCode q) : EReal :=
  limsup (fun n : ℕ => codedStripEnergy q ε n z) atTop

theorem measurable_codedCutoffEnergy (ε : ℝ) : Measurable (codedCutoffEnergy q ε) :=
  Measurable.limsup (f := fun (n : ℕ) z => codedStripEnergy q ε (n : ℝ) z)
    (fun n => measurable_codedStripEnergy q ε (n : ℝ))

def codedFieldEnergy (z : ConfigFieldCode q) : EReal :=
  liminf (fun k : ℕ => codedCutoffEnergy q (fieldCutoffSequence k) z) atTop

theorem measurable_codedFieldEnergy : Measurable (codedFieldEnergy q) :=
  Measurable.liminf (fun k : ℕ => measurable_codedCutoffEnergy q (fieldCutoffSequence k))

theorem codedCutoffEnergy_eq_cutoffEnergy (ε : ℝ) (z : ConfigFieldCode q) :
    codedCutoffEnergy q ε z =
      cutoffEnergy z.1 (fun X => borelLocalFieldRepresentative q (z.2, X)) ε :=
  (cutoffEnergy_eq_limsup_nat _ _ ε).symm

/-- On compatible fields the countable formula gives the exact ordered limits
in Definition 2.6. -/
theorem isFieldEnergy_codedFieldEnergy {z : ConfigFieldCode q}
    (hq : 1 ≤ q) (hq₂ : q < 2)
    (hD : DivergenceCompatible z.1 (fun X => borelLocalFieldRepresentative q (z.2, X))) :
    IsFieldEnergy z.1 (fun X => borelLocalFieldRepresentative q (z.2, X)) (codedFieldEnergy q z) := by
  have ht := hD.tendsto_cutoffEnergy (locallyLq_borelLocalFieldRepresentative q z.2) hq hq₂
  have he : Tendsto (fun k : ℕ => codedCutoffEnergy q (fieldCutoffSequence k) z) atTop
      (𝓝 (liminf (cutoffEnergy z.1 (fun X => borelLocalFieldRepresentative q (z.2, X)))
        (𝓝[>] (0 : ℝ)))) := (ht.comp tendsto_fieldCutoffSequence).congr (fun k => (codedCutoffEnergy_eq_cutoffEnergy q _ z).symm)
  rwa [codedFieldEnergy, he.liminf_eq]

end

end SineBetaDLR

end
