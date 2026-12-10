module

public import SineBetaDLR.FieldTranslations
public import SineBetaDLR.MeasurableFieldEnergy
public import SineBetaDLR.EnergyStrip
public import SineBetaDLR.SmearedDivergence
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open Filter MeasureTheory Set
open scoped Classical ENNReal NNReal Topology

namespace SineBetaDLR
noncomputable section

/-- Undoing the actual Coulomb truncation restores the point-charge divergence. -/
theorem SmearedDivergenceCompatible.original {γ : Configuration} {ε q : ℝ}
    {F : Plane → Plane} (hF : SmearedDivergenceCompatible ε γ F)
    (hL : LocallyLq q F) (hq : 1 ≤ q) (hq₂ : q < 2) (hε : 0 < ε) :
    DivergenceCompatible γ (fun X => F X + cutoffCorrection γ ε X) := by
  intro φ hφ hc
  have hd : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hi := integrable_divergencePairing hq hL hd hc
  have hC := integrable_divergencePairing hq
    (locallyLq_cutoffCorrection γ ε (zero_lt_one.trans_le hq) hq₂) hd hc
  simp only [map_add]
  rw [integral_add hi hC, hF φ hφ hc, integral_fderiv_cutoffCorrection γ hε hd hc]
  ring

theorem cutoffCorrection_translate_horizontal (γ : Configuration) (ε t : ℝ) (X : Plane) :
    cutoffCorrection (γ.translate t) ε X = cutoffCorrection γ ε (X + onAxis t) := by
  have h := truncatedField_translate γ (fun _ => 0) ε t X
  change 0 - cutoffCorrection (γ.translate t) ε X = 0 - cutoffCorrection γ ε (X + onAxis t) at h
  simpa only [zero_sub, neg_inj] using h

variable (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)]

/-- The law of an everywhere locally Lq, jointly Borel original field family. -/
def jointBorelFieldLaw (P : PointProcess) (E : Configuration × Plane → Plane)
    (hL : ∀ γ, LocallyLq q (fun X => E (γ,X))) : Measure (ConfigFieldCode q) :=
  (P : Measure Configuration).map (fun γ => (γ, codeLocalField q (fun X => E (γ,X)) (hL γ)))

theorem measurable_jointBorelFieldMap (E : Configuration × Plane → Plane) (hE : Measurable E)
    (hL : ∀ γ, LocallyLq q (fun X => E (γ,X))) :
    Measurable (fun γ => (γ, codeLocalField q (fun X => E (γ,X)) (hL γ))) :=
  measurable_id.prodMk (measurable_codeLocalField_family q E hE hL)

theorem jointBorelFieldLaw_probability (P : PointProcess) (E : Configuration × Plane → Plane)
    (hE : Measurable E) (hL : ∀ γ, LocallyLq q (fun X => E (γ,X))) :
    IsProbabilityMeasure (jointBorelFieldLaw q P E hL) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_jointBorelFieldMap q E hE hL).aemeasurable).mpr inferInstance

theorem jointBorelFieldLaw_fst (P : PointProcess) (E : Configuration × Plane → Plane)
    (hE : Measurable E) (hL : ∀ γ, LocallyLq q (fun X => E (γ,X))) :
    (jointBorelFieldLaw q P E hL).map Prod.fst = (P : Measure Configuration) := by
  rw [jointBorelFieldLaw, Measure.map_map measurable_fst (measurable_jointBorelFieldMap q E hE hL)]
  exact Measure.map_id

theorem ae_divergenceCompatible_jointBorelFieldLaw (P : PointProcess)
    (E : Configuration × Plane → Plane) (hE : Measurable E)
    (hL : ∀ γ, LocallyLq q (fun X => E (γ,X)))
    (hD : ∀ᵐ γ ∂(P : Measure Configuration), DivergenceCompatible γ (fun X => E (γ,X))) :
    ∀ᵐ z ∂jointBorelFieldLaw q P E hL,
      DivergenceCompatible z.1 (fun X => borelLocalFieldRepresentative q (z.2,X)) := by
  apply (ae_map_iff (measurable_jointBorelFieldMap q E hE hL).aemeasurable
    (measurableSet_divergenceCompatible_code q)).mpr
  filter_upwards [hD] with γ hγ
  exact hγ.congr_ae (borelLocalFieldRepresentative_code_ae q _ (hL γ)).symm

/-- Correct covariance of a Borel family gives stationarity of its coded joint law. -/
theorem jointBorelFieldLaw_stationary (P : PointProcess) (hP : IsStationary P)
    (E : Configuration × Plane → Plane) (hE : Measurable E)
    (hL : ∀ γ, LocallyLq q (fun X => E (γ,X)))
    (hCov : ∀ t : ℝ, ∀ᵐ γ ∂(P : Measure Configuration),
      (fun X => E (γ.translate t,X)) =ᵐ[volume] (fun X => E (γ,X + onAxis t))) :
    ∀ t : ℝ, (jointBorelFieldLaw q P E hL).map ((configFieldHorizontalAction q).act t) =
      jointBorelFieldLaw q P E hL := by
  intro t
  let g := fun γ => (γ, codeLocalField q (fun X => E (γ,X)) (hL γ))
  have hg : Measurable g := measurable_jointBorelFieldMap q E hE hL
  have heq : (fun γ => (configFieldHorizontalAction q).act t (g γ)) =ᵐ[(P : Measure Configuration)]
      (fun γ => g (γ.translate t)) := by
    filter_upwards [hCov t] with γ hγ
    apply Prod.ext
    · rfl
    · change translateLocalFieldCode q t (codeLocalField q (fun X => E (γ,X)) (hL γ)) = _
      rw [translateLocalFieldCode_code]
      exact (codeLocalField_eq_iff q _ _).mpr hγ.symm
  change ((P : Measure Configuration).map g).map ((configFieldHorizontalAction q).act t) = _
  rw [Measure.map_map ((configFieldHorizontalAction q).measurable_fixed t) hg]
  change (P : Measure Configuration).map (fun γ => (configFieldHorizontalAction q).act t (g γ)) = _
  rw [Measure.map_congr heq]
  have hm := Measure.map_map (μ := (P : Measure Configuration)) hg (Configuration.measurable_translate t)
  rw [hP t] at hm
  exact hm.symm

theorem lintegral_rawStrip_jointBorelFieldLaw (P : PointProcess)
    (E : Configuration × Plane → Plane) (hE : Measurable E)
    (hL : ∀ γ, LocallyLq q (fun X => E (γ,X))) (ε R : ℝ) :
    (∫⁻ z, (∫⁻ X in strip R, ENNReal.ofReal (‖codedTruncatedField q ε (z,X)‖ ^ 2))
      ∂jointBorelFieldLaw q P E hL) =
    ∫⁻ γ, (∫⁻ X in strip R, ENNReal.ofReal (‖truncatedField γ (fun Y => E (γ,Y)) ε X‖ ^ 2))
      ∂(P : Measure Configuration) := by
  have hm : Measurable (fun z : ConfigFieldCode q =>
      ∫⁻ X in strip R, ENNReal.ofReal (‖codedTruncatedField q ε (z,X)‖ ^ 2)) :=
    ((measurable_codedTruncatedField q ε).norm.pow_const 2).ennreal_ofReal.lintegral_prod_right'
  rw [jointBorelFieldLaw, lintegral_map hm (measurable_jointBorelFieldMap q E hE hL)]
  apply lintegral_congr
  intro γ
  apply lintegral_congr_ae
  have hae := truncatedField_congr_ae (borelLocalFieldRepresentative_code_ae q _ (hL γ)) γ ε
  filter_upwards [ae_restrict_of_ae hae] with X hX
  exact congrArg (fun V : Plane => ENNReal.ofReal (‖V‖ ^ 2)) hX

/-- The exact finite-energy good set is countably determined and Borel. -/
def FibreStripL2Good (F : Configuration × Plane → Plane) (γ : Configuration) : Prop :=
  ∀ n : ℕ, (∫⁻ X in strip ((n : ℝ) + 1), ENNReal.ofReal (‖F (γ,X)‖ ^ 2)) < ⊤

theorem measurableSet_fibreStripL2Good (F : Configuration × Plane → Plane) (hF : Measurable F) :
    MeasurableSet {γ | FibreStripL2Good F γ} := by
  have hm (n : ℕ) : Measurable (fun γ =>
      ∫⁻ X in strip ((n : ℝ) + 1), ENNReal.ofReal (‖F (γ,X)‖ ^ 2)) :=
    (hF.norm.pow_const 2).ennreal_ofReal.lintegral_prod_right'
  have heq : {γ | FibreStripL2Good F γ} =
      ⋂ n : ℕ, {γ | (∫⁻ X in strip ((n : ℝ)+1), ENNReal.ofReal (‖F (γ,X)‖^2)) < ⊤} := by
    ext γ
    simp only [FibreStripL2Good, mem_ofPred_eq, mem_iInter]
  rw [heq]
  exact MeasurableSet.iInter (fun n => measurableSet_lt (hm n) (measurable_const (a := (⊤ : ℝ≥0∞))))

theorem joint_memLp_two_raw_integral_lt_top (P : PointProcess)
    (F : Configuration × Plane → Plane) (hF : Measurable F) (R : ℝ)
    (hL : MemLp F 2 ((P : Measure Configuration).prod (volume.restrict (strip R)))) :
    (∫⁻ γ, (∫⁻ X in strip R, ENNReal.ofReal (‖F (γ,X)‖ ^ 2))
      ∂(P : Measure Configuration)) < ⊤ := by
  have hi := (memLp_two_iff_integrable_sq_norm hL.aestronglyMeasurable).mp hL
  have hf := hi.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_norm] at hf
  simp only [Real.norm_eq_abs, abs_pow, abs_norm] at hf
  rw [lintegral_prod _ (hF.norm.pow_const 2).ennreal_ofReal.aemeasurable] at hf
  exact hf

theorem ae_fibreStripL2Good (P : PointProcess) (F : Configuration × Plane → Plane) (hF : Measurable F)
    (hL : ∀ n : ℕ, MemLp F 2 ((P : Measure Configuration).prod (volume.restrict (strip ((n : ℝ)+1))))) :
    ∀ᵐ γ ∂(P : Measure Configuration), FibreStripL2Good F γ := by
  apply ae_all_iff.mpr
  intro n
  have hm : Measurable (fun γ =>
      ∫⁻ X in strip ((n : ℝ) + 1), ENNReal.ofReal (‖F (γ,X)‖ ^ 2)) :=
    (hF.norm.pow_const 2).ennreal_ofReal.lintegral_prod_right'
  exact ae_lt_top' hm.aemeasurable (joint_memLp_two_raw_integral_lt_top P F hF _ (hL n)).ne

omit [Fact (1 ≤ ENNReal.ofReal q)] in
theorem locallyLq_fibre_of_stripL2Good (F : Configuration × Plane → Plane) (hF : Measurable F)
    (hq₂ : q < 2) {γ : Configuration} (hγ : FibreStripL2Good F γ) :
    LocallyLq q (fun X => F (γ,X)) := by
  intro R hR
  obtain ⟨n, hn⟩ := exists_nat_gt R
  have hsubset : Metric.closedBall (0 : Plane) R ⊆ strip ((n : ℝ) + 1) :=
    closedBall_subset_strip (by linarith)
  let μ := (volume : Measure Plane).restrict (Metric.closedBall 0 R)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
  have hm : AEStronglyMeasurable (fun X : Plane => F (γ,X)) μ :=
    (hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have htwo : MemLp (fun X : Plane => F (γ,X)) 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm hm).mpr
    refine ⟨(continuous_id.pow 2).comp_aestronglyMeasurable hm.norm, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp only [Real.norm_eq_abs, abs_pow, abs_norm]
    exact (lintegral_mono' (Measure.restrict_mono_set (volume : Measure Plane) hsubset) le_rfl).trans_lt (hγ n)
  exact htwo.mono_exponent (by simpa using ENNReal.ofReal_le_ofReal hq₂.le)

/-- Recover the original field on the Borel good set and use zero elsewhere. -/
def recoveredTruncatedField (F : Configuration × Plane → Plane) (ε : ℝ)
    (p : Configuration × Plane) : Plane :=
  if FibreStripL2Good F p.1 then F p + cutoffCorrection p.1 ε p.2 else 0

theorem measurable_recoveredTruncatedField (F : Configuration × Plane → Plane) (hF : Measurable F)
    (ε : ℝ) : Measurable (recoveredTruncatedField F ε) :=
  Measurable.ite ((measurableSet_fibreStripL2Good F hF).preimage measurable_fst)
    (hF.add (measurable_cutoffCorrection ε)) measurable_const

omit [Fact (1 ≤ ENNReal.ofReal q)] in
theorem locallyLq_recoveredTruncatedField (F : Configuration × Plane → Plane) (hF : Measurable F)
    (hq : 1 ≤ q) (hq₂ : q < 2) (ε : ℝ) (γ : Configuration) :
    LocallyLq q (fun X => recoveredTruncatedField F ε (γ,X)) := by
  by_cases hγ : FibreStripL2Good F γ
  · intro R hR
    apply ((locallyLq_fibre_of_stripL2Good q F hF hq₂ hγ R hR).add
      (locallyLq_cutoffCorrection γ ε (zero_lt_one.trans_le hq) hq₂ R hR)).ae_eq
    apply ae_of_all
    intro X
    simp only [recoveredTruncatedField, ite_eq_left hγ]
    rfl
  · intro R _
    simpa only [recoveredTruncatedField, ite_eq_right hγ] using
      (MemLp.zero' : MemLp (fun _ : Plane => (0 : Plane)) (ENNReal.ofReal q)
        (volume.restrict (Metric.closedBall 0 R)))

omit [Fact (1 ≤ ENNReal.ofReal q)] in
theorem ae_divergenceCompatible_recoveredTruncatedField (P : PointProcess)
    (F : Configuration × Plane → Plane) (hF : Measurable F) (hq : 1 ≤ q) (hq₂ : q < 2)
    {ε : ℝ} (hε : 0 < ε)
    (hL : ∀ n : ℕ, MemLp F 2 ((P : Measure Configuration).prod (volume.restrict (strip ((n : ℝ)+1)))))
    (hD : ∀ᵐ γ ∂(P : Measure Configuration), SmearedDivergenceCompatible ε γ (fun X => F (γ,X))) :
    ∀ᵐ γ ∂(P : Measure Configuration),
      DivergenceCompatible γ (fun X => recoveredTruncatedField F ε (γ,X)) := by
  filter_upwards [ae_fibreStripL2Good P F hF hL, hD] with γ hγ hDγ
  simpa only [recoveredTruncatedField, ite_eq_left hγ] using
    hDγ.original (locallyLq_fibre_of_stripL2Good q F hF hq₂ hγ) hq hq₂ hε

theorem ae_covariant_recoveredTruncatedField (P : PointProcess) (hP : IsStationary P)
    (F : Configuration × Plane → Plane) (hF : Measurable F) (ε : ℝ)
    (hL : ∀ n : ℕ, MemLp F 2 ((P : Measure Configuration).prod (volume.restrict (strip ((n : ℝ)+1)))))
    (hCov : ∀ t : ℝ, ∀ᵐ p ∂(P : Measure Configuration).prod (volume : Measure Plane),
      F (p.1.translate t,p.2) = F (p.1,p.2 + onAxis t)) :
    ∀ t : ℝ, ∀ᵐ γ ∂(P : Measure Configuration),
      (fun X => recoveredTruncatedField F ε (γ.translate t,X)) =ᵐ[volume]
        (fun X => recoveredTruncatedField F ε (γ,X + onAxis t)) := by
  intro t
  have hGood := ae_fibreStripL2Good P F hF hL
  have hmp : MeasurePreserving (Configuration.translate t) (P : Measure Configuration) (P : Measure Configuration) :=
    ⟨Configuration.measurable_translate t, hP t⟩
  filter_upwards [Measure.ae_ae_of_ae_prod (hCov t), hGood, hmp.quasiMeasurePreserving.ae hGood]
    with γ hγ hG hGt
  filter_upwards [hγ] with X hX
  simp only [recoveredTruncatedField, ite_eq_left hG, ite_eq_left hGt, hX,
    cutoffCorrection_translate_horizontal]

theorem lintegral_rawStrip_recoveredTruncatedField_lt_top (P : PointProcess)
    (F : Configuration × Plane → Plane) (hF : Measurable F) {ε : ℝ}
    (hL : ∀ n : ℕ, MemLp F 2 ((P : Measure Configuration).prod (volume.restrict (strip ((n : ℝ)+1))))) :
    (∫⁻ γ, (∫⁻ X in strip 1,
      ENNReal.ofReal (‖truncatedField γ (fun Y => recoveredTruncatedField F ε (γ,Y)) ε X‖ ^ 2))
      ∂(P : Measure Configuration)) < ⊤ := by
  have hfinite := joint_memLp_two_raw_integral_lt_top P F hF 1 (by simpa using hL 0)
  apply lt_of_eq_of_lt _ hfinite
  apply lintegral_congr_ae
  filter_upwards [ae_fibreStripL2Good P F hF hL] with γ hγ
  apply lintegral_congr
  intro X
  have heq : truncatedField γ (fun Y => recoveredTruncatedField F ε (γ,Y)) ε X = F (γ,X) := by
    change (if FibreStripL2Good F γ then F (γ,X) + cutoffCorrection γ ε X else 0) - cutoffCorrection γ ε X = F (γ,X)
    rw [ite_eq_left hγ, add_sub_cancel_right]
  exact congrArg (fun V : Plane => ENNReal.ofReal (‖V‖ ^ 2)) heq

/-- Recovery preserves the expected raw strip mass exactly, so quantitative
energy budgets can also be transported through the coding step. -/
theorem lintegral_rawStrip_recoveredTruncatedField_eq (P : PointProcess)
    (F : Configuration × Plane → Plane) (hF : Measurable F) (ε R : ℝ)
    (hL : ∀ n : ℕ, MemLp F 2 ((P : Measure Configuration).prod (volume.restrict (strip ((n : ℝ)+1))))) :
    (∫⁻ γ, (∫⁻ X in strip R,
      ENNReal.ofReal (‖truncatedField γ (fun Y => recoveredTruncatedField F ε (γ,Y)) ε X‖ ^ 2))
      ∂(P : Measure Configuration)) =
    ∫⁻ γ, (∫⁻ X in strip R, ENNReal.ofReal (‖F (γ,X)‖ ^ 2)) ∂(P : Measure Configuration) := by
  apply lintegral_congr_ae
  filter_upwards [ae_fibreStripL2Good P F hF hL] with γ hγ
  apply lintegral_congr
  intro X
  have heq : truncatedField γ (fun Y => recoveredTruncatedField F ε (γ,Y)) ε X = F (γ,X) := by
    change (if FibreStripL2Good F γ then F (γ,X) + cutoffCorrection γ ε X else 0) - cutoffCorrection γ ε X = F (γ,X)
    rw [ite_eq_left hγ, add_sub_cancel_right]
  exact congrArg (fun V : Plane => ENNReal.ofReal (‖V‖ ^ 2)) heq

/-- Actual recovery of the input smeared field after coding the original field;
the null set is allowed to depend on the configuration. -/
theorem ae_truncated_coded_recoveredField_eq (P : PointProcess)
    (F : Configuration × Plane → Plane) (hF : Measurable F) (hq : 1 ≤ q) (hq₂ : q < 2)
    (ε : ℝ)
    (hL : ∀ n : ℕ, MemLp F 2 ((P : Measure Configuration).prod (volume.restrict (strip ((n : ℝ)+1))))) :
    ∀ᵐ γ ∂(P : Measure Configuration),
      (fun X => truncatedField γ
        (fun Y => borelLocalFieldRepresentative q
          (codeLocalField q (fun Z => recoveredTruncatedField F ε (γ,Z))
            (locallyLq_recoveredTruncatedField q F hF hq hq₂ ε γ),Y)) ε X) =ᵐ[volume]
      (fun X => F (γ,X)) := by
  filter_upwards [ae_fibreStripL2Good P F hF hL] with γ hγ
  have hrep := borelLocalFieldRepresentative_code_ae q _
    (locallyLq_recoveredTruncatedField q F hF hq hq₂ ε γ)
  filter_upwards [truncatedField_congr_ae hrep γ ε] with X hX
  rw [hX]
  change (if FibreStripL2Good F γ then F (γ,X) + cutoffCorrection γ ε X else 0) - cutoffCorrection γ ε X = F (γ,X)
  rw [ite_eq_left hγ, add_sub_cancel_right]

/-- The stationary joint law of the recovered original field. The covariance
uses `γ.translate t` together with `X+onAxis t`, equivalently invariance under
the simultaneous transformation `(γ,X) ↦ (γ.translate t,X-onAxis t)`. -/
theorem exists_stationary_truncatedField_lift (hq : 1 ≤ q) (hq₂ : q < 2)
    (P : PointProcess) (hP : IsStationary P) (F : Configuration × Plane → Plane)
    (hF : Measurable F) {ε : ℝ} (hε : 0 < ε)
    (hL : ∀ n : ℕ, MemLp F 2 ((P : Measure Configuration).prod (volume.restrict (strip ((n : ℝ)+1)))))
    (hD : ∀ᵐ γ ∂(P : Measure Configuration), SmearedDivergenceCompatible ε γ (fun X => F (γ,X)))
    (hCov : ∀ t : ℝ, ∀ᵐ p ∂(P : Measure Configuration).prod (volume : Measure Plane),
      F (p.1.translate t,p.2) = F (p.1,p.2 + onAxis t)) :
    ∃ Q : Measure (ConfigFieldCode q),
      IsProbabilityMeasure Q ∧ Q.map Prod.fst = (P : Measure Configuration) ∧
      (∀ᵐ z ∂Q, DivergenceCompatible z.1 (fun X => borelLocalFieldRepresentative q (z.2,X))) ∧
      (∀ t : ℝ, Q.map ((configFieldHorizontalAction q).act t) = Q) ∧
      (∫⁻ z, (∫⁻ X in strip 1, ENNReal.ofReal (‖codedTruncatedField q ε (z,X)‖ ^ 2)) ∂Q) < ⊤ := by
  let E := recoveredTruncatedField F ε
  have hEm : Measurable E := measurable_recoveredTruncatedField F hF ε
  have hEL : ∀ γ, LocallyLq q (fun X => E (γ,X)) :=
    locallyLq_recoveredTruncatedField q F hF hq hq₂ ε
  refine ⟨jointBorelFieldLaw q P E hEL, jointBorelFieldLaw_probability q P E hEm hEL,
    jointBorelFieldLaw_fst q P E hEm hEL, ?_, ?_, ?_⟩
  · exact ae_divergenceCompatible_jointBorelFieldLaw q P E hEm hEL
      (ae_divergenceCompatible_recoveredTruncatedField q P F hF hq hq₂ hε hL hD)
  · exact jointBorelFieldLaw_stationary q P hP E hEm hEL
      (ae_covariant_recoveredTruncatedField P hP F hF ε hL hCov)
  · rw [lintegral_rawStrip_jointBorelFieldLaw q P E hEm hEL ε 1]
    exact lintegral_rawStrip_recoveredTruncatedField_lt_top P F hF hL

/-- Finite expected raw squared mass also makes both signed parts of the exact
normalized strip energy finite. -/
theorem finite_codedStripEnergy_parts_of_raw
    (Q : Measure (ConfigFieldCode q)) [IsProbabilityMeasure Q] (ε R : ℝ)
    (hraw : (∫⁻ z, (∫⁻ X in strip R, ENNReal.ofReal (‖codedTruncatedField q ε (z,X)‖ ^ 2)) ∂Q) < ⊤) :
    (∫⁻ z, (codedStripEnergy q ε R z).toENNReal ∂Q) < ⊤ ∧
      (∫⁻ z, (-codedStripEnergy q ε R z).toENNReal ∂Q) < ⊤ := by
  let I := fun z : ConfigFieldCode q => ∫⁻ X in strip R, ENNReal.ofReal (‖codedTruncatedField q ε (z,X)‖ ^ 2)
  let c := ENNReal.ofReal ((2 * R)⁻¹ * (2 * Real.pi)⁻¹)
  have hI : Measurable I :=
    ((measurable_codedTruncatedField q ε).norm.pow_const 2).ennreal_ofReal.lintegral_prod_right'
  have hcI : Measurable (fun z => c * I z) := measurable_const.mul hI
  constructor
  · have hbound : (∫⁻ z, (codedStripEnergy q ε R z).toENNReal ∂Q) ≤
        c * (∫⁻ z, I z ∂Q) + ENNReal.ofReal (Real.log ε) := by
      calc
        _ ≤ ∫⁻ z, c * I z + ENNReal.ofReal (Real.log ε) ∂Q := by
          apply lintegral_mono
          intro z
          have h := EReal.toENNReal_add_le (x := ((c * I z : ℝ≥0∞) : EReal))
            (y := (Real.log ε : EReal))
          simpa only [codedStripEnergy, stripEnergy, codedTruncatedField, c, I,
            EReal.toENNReal_coe, EReal.real_coe_toENNReal] using h
        _ = _ := by
          rw [lintegral_add_left hcI, lintegral_const_mul _ hI]
          simp
    exact hbound.trans_lt (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hraw, ENNReal.ofReal_lt_top⟩)
  · exact negative_part_lintegral_lt_top_of_lower_bound Q (codedStripEnergy q ε R) (Real.log ε)
      (fun z => log_le_stripEnergy z.1 (fun X => borelLocalFieldRepresentative q (z.2,X)) ε R)

end
end SineBetaDLR

end
