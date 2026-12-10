module

public import SineBetaDLR.IntegerCompression
public import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

@[expose] public section

open Filter MeasureTheory Set
open scoped Classical ENNReal BigOperators Topology

namespace SineBetaDLR
noncomputable section

/-- The measurable bijection implementing integer compression. -/
def Configuration.compressionEquiv {m : ℕ} (hm : 0 < m) : Configuration ≃ᵐ Configuration where
  toFun := Configuration.compress m hm
  invFun := Configuration.dilate (m : ℝ) (Nat.cast_pos.mpr hm)
  left_inv := Configuration.expand_after_compress hm
  right_inv := Configuration.compress_after_expand hm
  measurable_toFun := Configuration.measurable_compress hm
  measurable_invFun := Configuration.measurable_dilate (Nat.cast_pos.mpr hm)

/-- Normalized Lebesgue measure on an arbitrary window transforms exactly. -/
theorem uniformOn_integerExpansion_map_compress {m : ℕ} (hm : 0 < m) (Λ : Window) :
    (uniformOn (Λ.integerExpansion m hm).carrier).map
      (fun x : ℝ => integerCompressionFactor m*x) = uniformOn Λ.carrier := by
  let a := integerCompressionFactor m
  have ha : 0 < a := integerCompressionFactor_pos hm
  have hf : Measurable (fun x : ℝ => a*x) := measurable_id.const_mul a
  have hv : volume (Λ.integerExpansion m hm).carrier =
      ENNReal.ofReal |a⁻¹| * volume Λ.carrier := by
    have he := congrArg (fun μ : Measure ℝ => μ Λ.carrier) (Real.map_volume_mul_left ha.ne')
    rw [Measure.map_apply hf Λ.measurable, Measure.smul_apply, smul_eq_mul] at he
    exact he
  have hmap := Measure.restrict_map (μ := volume) hf Λ.measurable
  change (uniformOn ((fun x : ℝ => a*x) ⁻¹' Λ.carrier)).map (fun x => a*x) = _
  rw [uniformOn, Measure.map_smul _ hf.aemeasurable, ← hmap,
    Real.map_volume_mul_left ha.ne', Measure.restrict_smul, smul_smul]
  change ((volume (Λ.integerExpansion m hm).carrier)⁻¹ * ENNReal.ofReal |a⁻¹|) •
    volume.restrict Λ.carrier = _
  rw [hv, ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr (abs_pos.mpr (inv_ne_zero ha.ne'))).ne')
    (Or.inl ENNReal.ofReal_ne_top)]
  rw [mul_comm (ENNReal.ofReal |a⁻¹|)⁻¹, mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (abs_pos.mpr (inv_ne_zero ha.ne'))).ne'
      ENNReal.ofReal_ne_top, mul_one]
  rfl

/-- Exact binomial change of variables, also in the zero sector. -/
theorem binomial_integerExpansion_map_compress {m : ℕ} (hm : 0 < m) (Λ : Window) (n : ℕ) :
    (binomial (Λ.integerExpansion m hm) n).map (Configuration.compress m hm) = binomial Λ n := by
  let μ := uniformOn (Λ.integerExpansion m hm).carrier
  let ν := uniformOn Λ.carrier
  let _ : IsProbabilityMeasure ν := uniformOn_probability Λ
  let f := fun x : Fin n → ℝ => fun i => integerCompressionFactor m * x i
  have hf : MeasurePreserving f (independentCoordinates n μ) (independentCoordinates n ν) :=
    measurePreserving_pi (fun _ => μ) (fun _ => ν) (fun _ =>
      ⟨measurable_id.const_mul _, uniformOn_integerExpansion_map_compress hm Λ⟩)
  change ((independentCoordinates n μ).map Configuration.ofTuple).map
    (Configuration.compress m hm) = (independentCoordinates n ν).map Configuration.ofTuple
  rw [← hf.map_eq, Measure.map_map (Configuration.measurable_compress hm)
    (Configuration.measurable_ofTuple n), Measure.map_map (Configuration.measurable_ofTuple n)
    hf.measurable]
  congr 1
  funext x
  exact Configuration.dilate_ofTuple (integerCompressionFactor_pos hm) x

/-- The common positive finite factor in a fixed count sector. -/
def compressionWeightFactor (β : ℝ) (m n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-β*((n.choose 2 : ℕ) : ℝ)*Real.log (m : ℝ)))

theorem compressionWeightFactor_pos (β : ℝ) (m n : ℕ) : 0 < compressionWeightFactor β m n :=
  ENNReal.ofReal_pos.mpr (Real.exp_pos _)

@[simp] theorem compressionWeightFactor_ne_top (β : ℝ) (m n : ℕ) :
    compressionWeightFactor β m n ≠ ⊤ := ENNReal.ofReal_ne_top

/-- The unnormalized density changes by its sector-wide Hamiltonian factor. -/
theorem gibbsWeight_compress {m : ℕ} (hm : 0 < m) (β : ℝ) (Λ : Window)
    (M : Configuration → ℝ) {η : Configuration} {n : ℕ}
    (hη : η ∈ Configuration.fibre (Λ.integerExpansion m hm).carrier n) :
    gibbsWeight β Λ (fun ζ => M (ζ.dilate (m : ℝ) (Nat.cast_pos.mpr hm))) (η.compress m hm) =
      compressionWeightFactor β m n * gibbsWeight β (Λ.integerExpansion m hm) M η := by
  rw [gibbsWeight, gibbsWeight, Configuration.expand_after_compress hm]
  have hH := interiorHamiltonian_compress hm Λ hη
  by_cases hs : η.Simple
  · have hsc := (Configuration.compress_simple_iff hm η).mpr hs
    have hfin : interiorHamiltonian (Λ.integerExpansion m hm) η ≠ ⊤ := by
      rw [interiorHamiltonian, ite_eq_left hs]
      exact EReal.coe_ne_top _
    have hfinc : interiorHamiltonian Λ (η.compress m hm) ≠ ⊤ := by
      rw [interiorHamiltonian, ite_eq_left hsc]
      exact EReal.coe_ne_top _
    simp only [hfinc, hfin, ite_false]
    rw [hH]
    have ht : (interiorHamiltonian (Λ.integerExpansion m hm) η +
        (((n.choose 2 : ℕ) : ℝ)*Real.log (m : ℝ) : ℝ)).toReal =
        (interiorHamiltonian (Λ.integerExpansion m hm) η).toReal +
          ((n.choose 2 : ℕ) : ℝ)*Real.log (m : ℝ) := by
      rw [interiorHamiltonian, ite_eq_left hs, ← EReal.coe_add]
      rfl
    rw [ht]
    rw [show -β * ((interiorHamiltonian (Λ.integerExpansion m hm) η).toReal +
          ((n.choose 2 : ℕ) : ℝ)*Real.log (m : ℝ) + M η) =
        -β*((n.choose 2 : ℕ) : ℝ)*Real.log (m : ℝ) +
        -β*((interiorHamiltonian (Λ.integerExpansion m hm) η).toReal + M η) by ring,
      Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]
    rfl
  · have hsc : ¬ (η.compress m hm).Simple := fun h => hs ((Configuration.compress_simple_iff hm η).mp h)
    simp [interiorHamiltonian, hs, hsc]


/-- The partition function picks up exactly the common sector factor. -/
theorem partition_compress {m : ℕ} (hm : 0 < m) (β : ℝ) (Λ : Window)
    (γ : Configuration) (M : Configuration → ℝ) :
    partition β Λ (γ.compress m hm)
        (fun ζ => M (ζ.dilate (m : ℝ) (Nat.cast_pos.mpr hm))) =
      compressionWeightFactor β m (γ.count (Λ.integerExpansion m hm).carrier) *
        partition β (Λ.integerExpansion m hm) γ M := by
  unfold partition
  rw [Configuration.compress_count hm γ Λ.measurable,
    ← binomial_integerExpansion_map_compress hm Λ]
  change (∫⁻ η, gibbsWeight β Λ
    (fun ζ => M (ζ.dilate (m : ℝ) (Nat.cast_pos.mpr hm))) η
      ∂(binomial (Λ.integerExpansion m hm) (γ.count (Λ.integerExpansion m hm).carrier)).map
        (Configuration.compressionEquiv hm)) = _
  rw [lintegral_map_equiv]
  have he := (ae_binomial_mem_fibre (Λ.integerExpansion m hm)
      (γ.count (Λ.integerExpansion m hm).carrier)).mono
    (fun η hη => gibbsWeight_compress hm β Λ M hη)
  have he' : (fun η => gibbsWeight β Λ
      (fun ζ => M (ζ.dilate (m : ℝ) (Nat.cast_pos.mpr hm)))
      ((Configuration.compressionEquiv hm) η)) =ᵐ[_] _ := he
  rw [lintegral_congr_ae he', lintegral_const_mul' _ _ (compressionWeightFactor_ne_top _ _ _)]

private theorem map_withDensity_comp_equiv {α δ : Type*} [MeasurableSpace α]
    [MeasurableSpace δ] (e : α ≃ᵐ δ) (μ : Measure α) (g : δ → ℝ≥0∞) :
    (μ.withDensity (g ∘ e)).map e = (μ.map e).withDensity g := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs, Measure.restrict_map e.measurable hs, lintegral_map_equiv]
  rfl

/-- The common partition factor cancels, with no measurability assumption
on the selected move potential beyond the DLR definition. -/
theorem canonicalGibbs_compress {m : ℕ} (hm : 0 < m) (β : ℝ) (Λ : Window)
    (γ : Configuration) (M : Configuration → ℝ) :
    canonicalGibbs β Λ (γ.compress m hm)
        (fun ζ => M (ζ.dilate (m : ℝ) (Nat.cast_pos.mpr hm))) =
      (canonicalGibbs β (Λ.integerExpansion m hm) γ M).map (Configuration.compress m hm) := by
  let n := γ.count (Λ.integerExpansion m hm).carrier
  let μ := binomial (Λ.integerExpansion m hm) n
  let w := gibbsWeight β (Λ.integerExpansion m hm) M
  let g := gibbsWeight β Λ (fun ζ => M (ζ.dilate (m : ℝ) (Nat.cast_pos.mpr hm)))
  let k := compressionWeightFactor β m n
  have hk : k ≠ 0 := (compressionWeightFactor_pos β m n).ne'
  have hkt : k ≠ ⊤ := compressionWeightFactor_ne_top β m n
  have he : (g ∘ Configuration.compressionEquiv hm) =ᵐ[μ] (k • w) :=
    (ae_binomial_mem_fibre (Λ.integerExpansion m hm) n).mono
      (fun η hη => gibbsWeight_compress hm β Λ M hη)
  have hμ : μ.map (Configuration.compressionEquiv hm) = binomial Λ n :=
    binomial_integerExpansion_map_compress hm Λ n
  have hd : (binomial Λ n).withDensity g = (k • μ.withDensity w).map
      (Configuration.compressionEquiv hm) := by
    rw [← hμ, ← map_withDensity_comp_equiv,
      withDensity_congr_ae he, withDensity_smul' k _ hkt]
  unfold canonicalGibbs
  rw [partition_compress hm β Λ γ M, Configuration.compress_count hm γ Λ.measurable]
  change (k * partition β (Λ.integerExpansion m hm) γ M)⁻¹ •
      (binomial Λ n).withDensity g =
    ((partition β (Λ.integerExpansion m hm) γ M)⁻¹ • μ.withDensity w).map
      (Configuration.compressionEquiv hm)
  rw [hd, Measure.map_smul _ (Configuration.compressionEquiv hm).measurable.aemeasurable,
    Measure.map_smul _ (Configuration.compressionEquiv hm).measurable.aemeasurable,
    smul_smul, ENNReal.mul_inv (Or.inl hk) (Or.inl hkt)]
  congr 1
  rw [mul_comm k⁻¹, mul_assoc, ENNReal.inv_mul_cancel hk hkt, mul_one]


private theorem bounded_preimage_mul {a : ℝ} (ha : 0 < a) {S : Set ℝ}
    (hS : Bornology.IsBounded S) : Bornology.IsBounded ((fun x : ℝ => a*x) ⁻¹' S) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hS
  refine isBounded_iff_forall_norm_le.mpr ⟨C/a, fun x hx => ?_⟩
  apply (le_div_iff₀ ha).mpr
  simpa only [norm_mul, Real.norm_eq_abs, abs_of_pos ha, mul_comm] using hC (a*x) hx

private theorem measurable_canonical_apply_exterior (Λ : Window) {B : Set ℝ}
    (hB : MeasurableSet B) (hb : Bornology.IsBounded B) (hsub : B ⊆ Λ.carrierᶜ) :
    @Measurable Configuration ℝ≥0∞ (canonicalSigma Λ) inferInstance
      (fun γ => γ.measure B) := by
  let i : {B : Set ℝ // MeasurableSet B ∧ Bornology.IsBounded B ∧ B ⊆ Λ.carrierᶜ} :=
    ⟨B, hB, hb, hsub⟩
  have h : @Measurable Configuration ℝ≥0∞ (exteriorSigma Λ.carrier) inferInstance
      (fun γ => γ.measure B) :=
    (comap_measurable (fun γ : Configuration => γ.measure B)).iSup' i
  exact h.sup_of_left

private theorem measurable_canonical_apply_count (Λ : Window) :
    @Measurable Configuration ℝ≥0∞ (canonicalSigma Λ) inferInstance
      (fun γ => γ.measure Λ.carrier) :=
  (comap_measurable (fun γ : Configuration => γ.measure Λ.carrier)).sup_of_right

/-- Expansion pulls the canonical conditioning field back to the compressed
conditioning field. -/
theorem measurable_expand_canonical {m : ℕ} (hm : 0 < m) (Λ : Window) :
    @Measurable Configuration Configuration (canonicalSigma Λ)
      (canonicalSigma (Λ.integerExpansion m hm))
      (Configuration.dilate (m : ℝ) (Nat.cast_pos.mpr hm)) := by
  let f := Configuration.dilate (m : ℝ) (Nat.cast_pos.mpr hm)
  have hf : Measurable (fun x : ℝ => (m : ℝ)*x) := measurable_id.const_mul _
  apply Measurable.of_comap_le
  rw [canonicalSigma, MeasurableSpace.comap_sup]
  apply sup_le
  · rw [exteriorSigma, MeasurableSpace.comap_iSup]
    apply iSup_le
    intro B
    apply Measurable.comap_le
    apply measurable_comap_iff.mpr
    have hsub : (fun x : ℝ => (m : ℝ)*x) ⁻¹' B.val ⊆ Λ.carrierᶜ := by
      intro x hx hxΛ
      have he : (m : ℝ)*x ∈ (Λ.integerExpansion m hm).carrier := by
        change integerCompressionFactor m*((m : ℝ)*x) ∈ Λ.carrier
        simpa only [integerCompressionFactor_mul_expand hm] using hxΛ
      exact B.property.2.2 hx he
    have h := measurable_canonical_apply_exterior Λ (B.property.1.preimage hf)
      (bounded_preimage_mul (Nat.cast_pos.mpr hm) B.property.2.1) hsub
    have he : (fun γ : Configuration => (f γ).measure B.val) =
        (fun γ : Configuration => γ.measure ((fun x : ℝ => (m : ℝ)*x) ⁻¹' B.val)) := by
      funext γ
      exact Measure.map_apply hf B.property.1
    have h' : @Measurable Configuration ℝ≥0∞ (canonicalSigma Λ) inferInstance
        (fun γ => (f γ).measure B.val) := he.symm ▸ h
    exact h'
  · apply Measurable.comap_le
    apply measurable_comap_iff.mpr
    have he : (fun γ : Configuration => (f γ).measure (Λ.integerExpansion m hm).carrier) =
        (fun γ : Configuration => γ.measure Λ.carrier) := by
      funext γ
      change γ.measure.map (fun x : ℝ => (m : ℝ)*x) (Λ.integerExpansion m hm).carrier = _
      rw [Measure.map_apply hf (Λ.integerExpansion m hm).measurable,
        preimage_expand_integerExpansion hm Λ]
    have h' : @Measurable Configuration ℝ≥0∞ (canonicalSigma Λ) inferInstance
        (fun γ => (f γ).measure (Λ.integerExpansion m hm).carrier) :=
      he.symm ▸ measurable_canonical_apply_count Λ
    exact h'

private theorem measurable_eventually_of_tendsto {α δ : Type*}
    (mα : MeasurableSpace α) (mδ : MeasurableSpace δ)
    (lα : Filter α) (lδ : Filter δ) [CountableInterFilter lα] [CountableInterFilter lδ]
    (f : α → δ) (h : @Measurable α δ mα mδ f) (hf : Tendsto f lα lδ) :
    @Measurable α δ (eventuallyMeasurableSpace mα lα)
      (eventuallyMeasurableSpace mδ lδ) f := by
  intro S ⟨T, hT, hST⟩
  exact ⟨f ⁻¹' T, h hT, hf.eventually hST⟩

/-- The compressed point process. -/
def compressProcess {m : ℕ} (hm : 0 < m) (P : PointProcess) : PointProcess :=
  P.map (Configuration.compress m hm)

@[simp] theorem compressProcess_toMeasure {m : ℕ} (hm : 0 < m) (P : PointProcess) :
    (compressProcess hm P : Measure Configuration) =
      (P : Measure Configuration).map (Configuration.compress m hm) := rfl

/-- The completed canonical conditioning fields also transport correctly. -/
theorem measurable_expand_completedCanonical {m : ℕ} (hm : 0 < m) (P : PointProcess)
    (Λ : Window) :
    @Measurable Configuration Configuration
      (completedSigma (compressProcess hm P) (canonicalSigma Λ) (canonicalSigma_le Λ))
      (completedSigma P (canonicalSigma (Λ.integerExpansion m hm))
        (canonicalSigma_le (Λ.integerExpansion m hm)))
      (Configuration.dilate (m : ℝ) (Nat.cast_pos.mpr hm)) :=
  measurable_eventually_of_tendsto (canonicalSigma Λ)
    (canonicalSigma (Λ.integerExpansion m hm))
    (ae ((P : Measure Configuration).map (Configuration.compressionEquiv hm)))
    (ae (P : Measure Configuration)) _ (measurable_expand_canonical hm Λ)
    ((Configuration.compressionEquiv hm).quasiMeasurePreserving_symm (P : Measure Configuration)).tendsto_ae


theorem Configuration.compress_add {m : ℕ} (hm : 0 < m) (η γ : Configuration) :
    (η.add γ).compress m hm = (η.compress m hm).add (γ.compress m hm) := by
  apply Configuration.ext_measure
  exact Measure.map_add _ _ (measurable_id.const_mul _)

theorem Configuration.compress_inside_iff {m : ℕ} (hm : 0 < m) (Λ : Window)
    (γ : Configuration) :
    γ.compress m hm ∈ Configuration.Inside Λ.carrier ↔
      γ ∈ Configuration.Inside (Λ.integerExpansion m hm).carrier := by
  change (γ.measure.map (fun x => integerCompressionFactor m*x)) Λ.carrierᶜ = 0 ↔ _
  have hf : Measurable (fun x : ℝ => integerCompressionFactor m*x) := measurable_id.const_mul _
  rw [Measure.map_apply hf Λ.measurable.compl, preimage_compl]
  rfl

theorem Configuration.compress_glue {m : ℕ} (hm : 0 < m) (Λ : Window)
    (η γ : Configuration) :
    (η.add (γ.restrict (Λ.integerExpansion m hm).carrierᶜ
      (Λ.integerExpansion m hm).measurable.compl)).compress m hm =
      (η.compress m hm).add ((γ.compress m hm).restrict Λ.carrierᶜ Λ.measurable.compl) := by
  rw [Configuration.compress_add, Configuration.compress_restrict hm γ Λ.measurable.compl]
  rfl

/-- Canonical DLR is preserved by positive integer compression. The proof
transports the binomial reference, the normalized conditional law, the full
uniform move limit, the completed conditioning field, and the DLR integral
identity. It makes no rigidity or finite-energy assumption. -/
theorem CanonicalDLR.compress {β : ℝ} {P : PointProcess} (hP : CanonicalDLR β P)
    {m : ℕ} (hm : 0 < m) : CanonicalDLR β (compressProcess hm P) := by
  refine ⟨hP.1, fun Λ => ?_⟩
  let Λ' := Λ.integerExpansion m hm
  let e := Configuration.compressionEquiv hm
  obtain ⟨A, K, hA, hAe, hKprob, hKmeas, hKgood, hDLR⟩ := hP.2 Λ'
  let A' := e.symm ⁻¹' A
  let K' := fun γ : Configuration => (K (e.symm γ)).map e
  refine ⟨A', K', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Q
    exact (hA (Q.map e.symm)).preimage (e.symm.measurable.quasiMeasurePreserving (Q : Measure Configuration))
  · exact (e.quasiMeasurePreserving_symm (P : Measure Configuration)).ae hAe
  · intro γ
    have : IsProbabilityMeasure (K (e.symm γ)) := (hKprob _).1
    refine ⟨inferInstance, ?_⟩
    change (K (e.symm γ)).map e (Configuration.Inside Λ.carrier)ᶜ = 0
    rw [Measure.map_apply e.measurable (Configuration.measurableSet_inside Λ.measurable).compl]
    have he : e ⁻¹' (Configuration.Inside Λ.carrier)ᶜ = (Configuration.Inside Λ'.carrier)ᶜ := by
      ext η
      exact not_congr (Configuration.compress_inside_iff hm Λ η)
    rw [he]
    exact (hKprob _).2
  · intro S hS
    have hmeas := (hKmeas (e ⁻¹' S) (e.measurable hS)).comp
      (measurable_expand_completedCanonical hm P Λ)
    have he : (fun γ => K' γ S) = (fun γ => K (e.symm γ) (e ⁻¹' S)) := by
      funext γ
      exact Measure.map_apply e.measurable hS
    exact he.symm ▸ hmeas
  · intro γ hγ
    obtain ⟨M, hM, hZpos, hZtop, hKM⟩ := hKgood (e.symm γ) hγ
    let M' := fun η : Configuration => M (η.dilate (m : ℝ) (Nat.cast_pos.mpr hm))
    have hc : (e.symm γ).compress m hm = γ := e.apply_symm_apply γ
    have hlim := hM.compress hm Λ
    rw [hc] at hlim
    have hZ := partition_compress hm β Λ (e.symm γ) M
    rw [hc] at hZ
    refine ⟨M', hlim, ?_, ?_, ?_⟩
    · rw [hZ]
      exact ENNReal.mul_pos_iff.mpr ⟨compressionWeightFactor_pos _ _ _, hZpos⟩
    · rw [hZ]
      exact ENNReal.mul_lt_top (compressionWeightFactor_ne_top _ _ _).lt_top hZtop
    · change (K (e.symm γ)).map e = _
      rw [hKM]
      have ht := canonicalGibbs_compress hm β Λ (e.symm γ) M
      rw [hc] at ht
      exact ht.symm
  · intro F hF hbF
    have hFC : Measurable (F ∘ e) := hF.comp e.measurable
    have hbFC : Bornology.IsBounded (range (F ∘ e)) :=
      hbF.subset (range_comp_subset_range e F)
    have hid := hDLR (F ∘ e) hFC hbFC
    change (∫ γ, F γ ∂(P : Measure Configuration).map e) =
      ∫ γ, (∫ η, F (η.add (γ.restrict Λ.carrierᶜ Λ.measurable.compl)) ∂K' γ)
        ∂(P : Measure Configuration).map e
    rw [integral_map_equiv, integral_map_equiv]
    calc
      (∫ γ, F (e γ) ∂(P : Measure Configuration)) =
          ∫ γ, (∫ η, F (e (η.add (γ.restrict Λ'.carrierᶜ Λ'.measurable.compl))) ∂K γ)
            ∂(P : Measure Configuration) := hid
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [] with γ
        change (∫ η, F (e (η.add (γ.restrict Λ'.carrierᶜ Λ'.measurable.compl))) ∂K γ) =
          ∫ η, F (η.add ((e γ).restrict Λ.carrierᶜ Λ.measurable.compl))
            ∂(K (e.symm (e γ))).map e
        rw [e.symm_apply_apply, integral_map_equiv]
        apply integral_congr_ae
        filter_upwards [] with η
        exact congrArg F (Configuration.compress_glue hm Λ η γ)

end
end SineBetaDLR
end
