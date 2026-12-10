module

public import SineBetaDLR.MeasurableLocalField
public import SineBetaDLR.MeasurableDivergence
public import SineBetaDLR.ConfigurationStandardBorel
public import SineBetaDLR.StationaryFieldAverages
public import SineBetaDLR.TruncatedField

@[expose] public section

open MeasureTheory Set Filter
open scoped Classical ENNReal NNReal BigOperators Topology

namespace SineBetaDLR
noncomputable section

/-- Horizontal field translation, matching `Configuration.translate t`, which
moves each particle from `x` to `x-t`. -/
def translateField (t : ℝ) (E : Plane → Plane) (X : Plane) : Plane := E (X + onAxis t)

private theorem onAxis_add (s t : ℝ) : onAxis (s + t) = onAxis s + onAxis t := by
  ext i
  fin_cases i <;> simp [onAxis]

private theorem onAxis_sub (s t : ℝ) : onAxis (s - t) = onAxis s - onAxis t := by
  ext i
  fin_cases i <;> simp [onAxis]

@[simp] theorem translateField_zero (E : Plane → Plane) : translateField 0 E = E := by
  have ha : onAxis 0 = 0 := by
    ext i
    fin_cases i <;> simp [onAxis]
  funext X
  simp only [translateField, ha, add_zero]

theorem translateField_add (s t : ℝ) (E : Plane → Plane) :
    translateField s (translateField t E) = translateField (s + t) E := by
  funext X
  simp only [translateField, onAxis_add, add_assoc]

/-- Local Lq regularity is invariant under horizontal translations. -/
theorem LocallyLq.translate_horizontal {q : ℝ} {E : Plane → Plane} (hE : LocallyLq q E) (t : ℝ) :
    LocallyLq q (translateField t E) := by
  intro r hr
  let R := r + |t|
  have hRp : 0 < R := add_pos_of_pos_of_nonneg hr (abs_nonneg t)
  have hmp := measurePreserving_add_right (volume : Measure Plane) (onAxis t)
  have hemb := (Homeomorph.addRight (onAxis t)).measurableEmbedding
  have hcomp := (hE R hRp).comp_measurePreserving
    (hmp.restrict_preimage_emb hemb (Metric.closedBall (0 : Plane) R))
  apply hcomp.mono_measure
  apply Measure.restrict_mono_set
  intro X hX
  change X + onAxis t ∈ Metric.closedBall (0 : Plane) R
  rw [Metric.mem_closedBall, dist_zero_right]
  have hx : ‖X‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_zero_right] using hX
  exact (norm_add_le _ _).trans (by rw [norm_onAxis]; exact add_le_add hx le_rfl)

/-- Translation preserves the exact weak charge/background divergence identity. -/
theorem DivergenceCompatible.translate_horizontal {γ : Configuration} {E : Plane → Plane}
    (hE : DivergenceCompatible γ E) (t : ℝ) :
    DivergenceCompatible (γ.translate t) (translateField t E) := by
  intro φ hφ hc
  let a := onAxis t
  let ψ : Plane → ℝ := fun Y => φ (Y - a)
  have hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ := hφ.comp (contDiff_id.sub contDiff_const)
  have hcψ : HasCompactSupport ψ := by
    have he : HasCompactSupport (fun Y => φ (Y + -a)) := hc.comp_homeomorph (Homeomorph.addRight (-a))
    simpa only [ψ, sub_eq_add_neg] using he
  have he := hE ψ hψ hcψ
  have hder (Y : Plane) : fderiv ℝ ψ Y = fderiv ℝ φ (Y - a) := by
    simpa only [ψ, sub_eq_add_neg] using (fderiv_comp_add_right (f := φ) (-a) (x := Y))
  simp_rw [hder] at he
  have hleft : (∫ Y, fderiv ℝ φ (Y - a) (E Y)) =
      ∫ X, fderiv ℝ φ X (translateField t E X) := by
    have hh := (measurePreserving_add_right (volume : Measure Plane) a).integral_comp
      (Homeomorph.addRight a).measurableEmbedding (fun Y => fderiv ℝ φ (Y - a) (E Y))
    simpa only [add_sub_cancel_right, translateField, a] using hh.symm
  have hparticle : (∫ x, ψ (onAxis x) ∂γ.measure) =
      ∫ x, φ (onAxis x) ∂(γ.translate t).measure := by
    change _ = ∫ x, φ (onAxis x) ∂γ.measure.map (fun x : ℝ => x - t)
    rw [integral_map (φ := fun x : ℝ => x - t) (f := fun x : ℝ => φ (onAxis x))
      (measurable_id.sub_const t).aemeasurable
      (hφ.continuous.measurable.comp continuous_onAxis.measurable).aestronglyMeasurable]
    simp only [ψ, onAxis_sub, a]
  have hbackground : (∫ x, ψ (onAxis x)) = ∫ x, φ (onAxis x) := by
    have hh := (measurePreserving_sub_right (volume : Measure ℝ) t).integral_comp
      (show MeasurableEmbedding (fun x : ℝ => x - t) from by
        have hh : MeasurableEmbedding (fun x : ℝ => x + -t) := (Homeomorph.addRight (-t)).measurableEmbedding
        simpa only [sub_eq_add_neg] using hh) (fun x => φ (onAxis x))
    simpa only [ψ, onAxis_sub, a] using hh
  rw [hleft, hparticle, hbackground] at he
  exact he

                                                                              
                                                                      
theorem truncatedField_translate (γ : Configuration) (E : Plane → Plane) (ε t : ℝ) (X : Plane) :
    truncatedField (γ.translate t) (translateField t E) ε X =
      truncatedField γ E ε (X + onAxis t) := by
  have hm : Measurable (fun x : ℝ => truncationGradient ε (X - onAxis x)) :=
    (measurable_truncationGradient ε).comp (measurable_const.sub continuous_onAxis.measurable)
  change E (X + onAxis t) - (∫ x, truncationGradient ε (X - onAxis x) ∂γ.measure.map (fun x : ℝ => x - t)) = _
  rw [integral_map (φ := fun x : ℝ => x - t)
    (f := fun x : ℝ => truncationGradient ε (X - onAxis x))
    (measurable_id.sub_const t).aemeasurable hm.aestronglyMeasurable]
  unfold truncatedField
  congr 1
  apply integral_congr_ae
  apply ae_of_all
  intro x
  change truncationGradient ε (X - onAxis (x - t)) = truncationGradient ε (X + onAxis t - onAxis x)
  rw [onAxis_sub]
  congr 1
  abel


variable (q : ℝ) [Fact (1 ≤ ENNReal.ofReal q)]

/-- The actual translation of a local field code, formed from the jointly
Borel representative and then recoded modulo plane-null sets. -/
def translateLocalFieldCode (t : ℝ) (ξ : CompatibleLocalFieldCode q) : CompatibleLocalFieldCode q :=
  codeLocalField q (translateField t (fun X => borelLocalFieldRepresentative q (ξ,X)))
    ((locallyLq_borelLocalFieldRepresentative q ξ).translate_horizontal t)

theorem borelRepresentative_translateLocalFieldCode_ae (t : ℝ) (ξ : CompatibleLocalFieldCode q) :
    (fun X => borelLocalFieldRepresentative q (translateLocalFieldCode q t ξ,X)) =ᵐ[volume]
      translateField t (fun X => borelLocalFieldRepresentative q (ξ,X)) :=
  borelLocalFieldRepresentative_code_ae q _ _

@[simp] theorem translateLocalFieldCode_zero (ξ : CompatibleLocalFieldCode q) :
    translateLocalFieldCode q 0 ξ = ξ := by
  unfold translateLocalFieldCode
  simp only [translateField_zero]
  exact code_borelLocalFieldRepresentative q ξ

theorem translateLocalFieldCode_add (s t : ℝ) (ξ : CompatibleLocalFieldCode q) :
    translateLocalFieldCode q s (translateLocalFieldCode q t ξ) = translateLocalFieldCode q (s+t) ξ := by
  apply (codeLocalField_eq_iff q _ _).mpr
  have he := (measurePreserving_add_right (volume : Measure Plane) (onAxis s)).quasiMeasurePreserving.ae
    (borelRepresentative_translateLocalFieldCode_ae q t ξ)
  filter_upwards [he] with X hX
  change borelLocalFieldRepresentative q (translateLocalFieldCode q t ξ, X + onAxis s) = _ at hX
  change borelLocalFieldRepresentative q (translateLocalFieldCode q t ξ, X + onAxis s) =
    translateField (s+t) (fun Y => borelLocalFieldRepresentative q (ξ,Y)) X
  rw [hX]
  exact congrFun (translateField_add s t (fun Y => borelLocalFieldRepresentative q (ξ,Y))) X

theorem translateLocalFieldCode_code (t : ℝ) (E : Plane → Plane) (hE : LocallyLq q E) :
    translateLocalFieldCode q t (codeLocalField q E hE) =
      codeLocalField q (translateField t E) (hE.translate_horizontal t) := by
  apply (codeLocalField_eq_iff q _ _).mpr
  exact (measurePreserving_add_right (volume : Measure Plane) (onAxis t)).quasiMeasurePreserving.ae
    (borelLocalFieldRepresentative_code_ae q E hE)

/-- Jointly Borel local-field families have Borel compatible codes. The proof
uses measurable Lp distances and countable dense approximations, without any
point-evaluation assertion for an Lp equivalence class. -/
theorem measurable_codeLocalField_family {Ω : Type*} [MeasurableSpace Ω]
    (F : Ω × Plane → Plane) (hF : Measurable F)
    (hL : ∀ ω, LocallyLq q (fun X => F (ω,X))) :
    Measurable (fun ω => codeLocalField q (fun X => F (ω,X)) (hL ω)) := by
  have hp0 : ENNReal.ofReal q ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one Fact.out)
  have hcoord (b : ℕ) : Measurable (fun ω => localFieldCoordinates q (fun X => F (ω,X)) (hL ω) b) := by
    let T := fun ω => localFieldCoordinates q (fun X => F (ω,X)) (hL ω) b
    let μ := volume.restrict (localFieldBall b)
    have hdist (i : ℕ) : Measurable (fun ω => dist (T ω) (localFieldDenseFamily q b i)) := by
      let g := localFieldDenseFamily q b i
      have hdiff : Measurable (fun p : Ω × Plane => F p - g p.2) :=
        hF.sub ((Lp.stronglyMeasurable g).measurable.comp measurable_snd)
      have hint : Measurable (fun ω => ∫⁻ X, ‖F (ω,X) - g X‖ₑ ^ (ENNReal.ofReal q).toReal ∂μ) :=
        (hdiff.enorm.pow_const _).lintegral_prod_right'
      have hn : Measurable (fun ω =>
          (∫⁻ X, ‖F (ω,X) - g X‖ₑ ^ (ENNReal.ofReal q).toReal ∂μ) ^ (1 / (ENNReal.ofReal q).toReal)) :=
        hint.pow_const _
      have he (ω : Ω) : edist (T ω) g =
          (∫⁻ X, ‖F (ω,X) - g X‖ₑ ^ (ENNReal.ofReal q).toReal ∂μ) ^ (1 / (ENNReal.ofReal q).toReal) := by
        rw [Lp.edist_def]
        change eLpNorm (fun X => T ω X - g X) (ENNReal.ofReal q) μ = _
        have hae : (fun X => T ω X - g X) =ᵐ[μ] (fun X => F (ω,X) - g X) :=
          (localFieldCoordinates_ae q _ (hL ω) b).sub Filter.EventuallyEq.rfl
        rw [eLpNorm_congr_ae hae]
        exact eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 ENNReal.ofReal_ne_top
          (((hL ω) ((b : ℝ)+1) (by positivity)).sub (Lp.memLp g)).aestronglyMeasurable
      have hed : Measurable (fun ω => edist (T ω) g) := by
        simp_rw [he]
        exact hn
      simpa only [dist_edist] using hed.ennreal_toReal
    have happrox (n : ℕ) : Measurable (fun ω => localFieldLpApprox q b (T ω) n) := by
      have hidx : Measurable (fun ω => localFieldApproxIndex q b (T ω) n) := by
        apply measurable_find (fun ω => exists_localFieldApprox q b (T ω) n)
        intro i
        exact measurableSet_lt (hdist i) measurable_const
      exact (measurable_of_countable (localFieldDenseFamily q b)).comp hidx
    have hmeas : Measurable (fun ω => limUnder atTop (fun n => localFieldLpApprox q b (T ω) n)) :=
      (StronglyMeasurable.limUnder (fun n => (happrox n).stronglyMeasurable)).measurable
    have he (ω : Ω) : limUnder atTop (fun n => localFieldLpApprox q b (T ω) n) = T ω :=
      (tendsto_localFieldLpApprox q b (T ω)).limUnder_eq
    simp_rw [he] at hmeas
    exact hmeas
  have hm : Measurable (fun ω => localFieldCoordinates q (fun X => F (ω,X)) (hL ω)) :=
    Measurable.of_eval hcoord
  exact hm.subtype_mk

/-- Joint Borel measurability of the actual horizontal action on field codes. -/
theorem measurable_translateLocalFieldCode :
    Measurable (fun p : ℝ × CompatibleLocalFieldCode q => translateLocalFieldCode q p.1 p.2) := by
  let F : (ℝ × CompatibleLocalFieldCode q) × Plane → Plane := fun p =>
    borelLocalFieldRepresentative q (p.1.2, p.2 + onAxis p.1.1)
  have hF : Measurable F := (measurable_borelLocalFieldRepresentative q).comp
    (measurable_fst.snd.prodMk (measurable_snd.add (continuous_onAxis.measurable.comp measurable_fst.fst)))
  exact measurable_codeLocalField_family q F hF (fun p =>
    (locallyLq_borelLocalFieldRepresentative q p.2).translate_horizontal p.1)

/-- The exact code action can be used directly by the stationary averaging API. -/
def localFieldCodeHorizontalAction : StationaryFieldAverages.HorizontalAction (CompatibleLocalFieldCode q) where
  act := translateLocalFieldCode q
  measurable_act := measurable_translateLocalFieldCode q
  zero_act := translateLocalFieldCode_zero q
  add_act := translateLocalFieldCode_add q


/-- Divergence compatibility is preserved by the actual code action, since the
selected representative of the translated code agrees with the translated
original representative on a single plane-null set. -/
theorem divergenceCompatible_translateLocalFieldCode {γ : Configuration}
    {ξ : CompatibleLocalFieldCode q}
    (hD : DivergenceCompatible γ (fun X => borelLocalFieldRepresentative q (ξ,X))) (t : ℝ) :
    DivergenceCompatible (γ.translate t)
      (fun X => borelLocalFieldRepresentative q (translateLocalFieldCode q t ξ,X)) :=
  (hD.translate_horizontal t).congr_ae (borelRepresentative_translateLocalFieldCode_ae q t ξ).symm

                                                                          
                                  
def configFieldHorizontalAction : StationaryFieldAverages.HorizontalAction
    (Configuration × CompatibleLocalFieldCode q) :=
  StationaryFieldAverages.HorizontalAction.configurationAction.prod (localFieldCodeHorizontalAction q)

/-- The subspace of actual local field codes with the prescribed divergence. -/
abbrev DivergenceCompatibleFieldCode :=
  {z : Configuration × CompatibleLocalFieldCode q //
    DivergenceCompatible z.1 (fun X => borelLocalFieldRepresentative q (z.2,X))}

/-- The configuration/field action restricts to a jointly measurable action on
the divergence-compatible pairs themselves. -/
def compatibleFieldHorizontalAction : StationaryFieldAverages.HorizontalAction (DivergenceCompatibleFieldCode q) where
  act t z := ⟨(configFieldHorizontalAction q).act t z.val,
    divergenceCompatible_translateLocalFieldCode q z.property t⟩
  measurable_act := ((configFieldHorizontalAction q).measurable_act.comp
    (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd))).subtype_mk
  zero_act z := Subtype.ext ((configFieldHorizontalAction q).zero_act z.val)
  add_act s t z := Subtype.ext ((configFieldHorizontalAction q).add_act s t z.val)

@[simp] theorem compatibleFieldHorizontalAction_configuration (t : ℝ) (z : DivergenceCompatibleFieldCode q) :
    ((compatibleFieldHorizontalAction q).act t z).val.1 = z.val.1.translate t := rfl

@[simp] theorem compatibleFieldHorizontalAction_field (t : ℝ) (z : DivergenceCompatibleFieldCode q) :
    ((compatibleFieldHorizontalAction q).act t z).val.2 = translateLocalFieldCode q t z.val.2 := rfl


instance divergenceCompatibleFieldCode_standardBorel : StandardBorelSpace (DivergenceCompatibleFieldCode q) :=
  (measurableSet_divergenceCompatible_code q).standardBorel

/-- The finite-cutoff coded field transforms by the actual spatial translation
almost everywhere; no jointly uniform representative null set is assumed. -/
theorem truncatedField_translateLocalFieldCode_ae (γ : Configuration)
    (ξ : CompatibleLocalFieldCode q) (ε t : ℝ) :
    truncatedField (γ.translate t) (fun X => borelLocalFieldRepresentative q (translateLocalFieldCode q t ξ,X)) ε =ᵐ[volume]
      translateField t (truncatedField γ (fun X => borelLocalFieldRepresentative q (ξ,X)) ε) := by
  filter_upwards [borelRepresentative_translateLocalFieldCode_ae q t ξ] with X hX
  calc
    _ = truncatedField (γ.translate t) (translateField t (fun Y => borelLocalFieldRepresentative q (ξ,Y))) ε X := by
      unfold truncatedField
      exact congrArg (fun V : Plane => V - ∫ x, truncationGradient ε (X - onAxis x) ∂(γ.translate t).measure) hX
    _ = _ := truncatedField_translate γ (fun Y => borelLocalFieldRepresentative q (ξ,Y)) ε t X

end
end SineBetaDLR
end
