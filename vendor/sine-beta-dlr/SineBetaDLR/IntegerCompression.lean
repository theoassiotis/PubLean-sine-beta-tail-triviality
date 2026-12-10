module

public import SineBetaDLR.DilationLaws
public import SineBetaDLR.FiniteConfigurations
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Data.EReal.Operations

@[expose] public section

open MeasureTheory Set Filter
open scoped Classical ENNReal BigOperators Topology

namespace SineBetaDLR
noncomputable section

def integerCompressionFactor (m : ℕ) : ℝ := (m : ℝ)⁻¹

theorem integerCompressionFactor_pos {m : ℕ} (hm : 0 < m) : 0 < integerCompressionFactor m :=
  inv_pos.mpr (Nat.cast_pos.mpr hm)

def Configuration.compress (m : ℕ) (hm : 0 < m) (γ : Configuration) : Configuration :=
  γ.dilate (integerCompressionFactor m) (integerCompressionFactor_pos hm)

theorem Configuration.measurable_compress {m : ℕ} (hm : 0 < m) :
    Measurable (Configuration.compress m hm) := Configuration.measurable_dilate (integerCompressionFactor_pos hm)

theorem Configuration.compress_after_expand {m : ℕ} (hm : 0 < m) (γ : Configuration) :
    (γ.dilate (m : ℝ) (Nat.cast_pos.mpr hm)).compress m hm = γ :=
  Configuration.dilate_inverse (Nat.cast_pos.mpr hm) γ

theorem Configuration.expand_after_compress {m : ℕ} (hm : 0 < m) (γ : Configuration) :
    (γ.compress m hm).dilate (m : ℝ) (Nat.cast_pos.mpr hm) = γ := by
  simpa only [Configuration.compress, integerCompressionFactor, inv_inv] using
    Configuration.dilate_inverse (integerCompressionFactor_pos hm) γ

/-- Every singleton multiplicity is retained by integer compression. -/
theorem Configuration.compress_singleton {m : ℕ} (hm : 0 < m) (γ : Configuration) (x : ℝ) :
    (γ.compress m hm).measure {integerCompressionFactor m*x} = γ.measure {x} := by
  have ha : integerCompressionFactor m ≠ 0 := (integerCompressionFactor_pos hm).ne'
  change (γ.measure.map (fun x => integerCompressionFactor m*x)) {integerCompressionFactor m*x} = _
  have hf : Measurable (fun x : ℝ => integerCompressionFactor m*x) := measurable_id.const_mul _
  rw [Measure.map_apply hf (measurableSet_singleton _)]
  congr 1
  ext y
  simp only [mem_preimage, mem_singleton_iff]
  exact ⟨fun h => mul_left_cancel₀ ha h, fun h => congrArg (fun t => integerCompressionFactor m*t) h⟩

theorem Configuration.compress_simple_iff {m : ℕ} (hm : 0 < m) (γ : Configuration) :
    (γ.compress m hm).Simple ↔ γ.Simple := by
  constructor
  · intro h
    have he := Configuration.dilate_simple (Nat.cast_pos.mpr hm) h
    rwa [Configuration.expand_after_compress hm] at he
  · exact Configuration.dilate_simple (integerCompressionFactor_pos hm)

/-- The cutoff index scales by the same positive integer. -/
theorem preimage_integerCompression_cutoff {m : ℕ} (hm : 0 < m) (p : ℕ) :
    (fun x : ℝ => integerCompressionFactor m*x) ⁻¹' cutoff p = cutoff (m*p) := by
  have hM : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  ext x
  simp only [cutoff, mem_preimage, mem_Icc, integerCompressionFactor, Nat.cast_mul]
  constructor
  · intro h
    constructor
    · have he := (mul_le_mul_iff_right₀ hM).2 h.1
      field_simp [hM.ne'] at he
      nlinarith
    · have he := (mul_le_mul_iff_right₀ hM).2 h.2
      field_simp [hM.ne'] at he
      nlinarith
  · intro h
    constructor
    · apply (mul_le_mul_iff_right₀ hM).mp
      field_simp [hM.ne']
      nlinarith [h.1]
    · apply (mul_le_mul_iff_right₀ hM).mp
      field_simp [hM.ne']
      nlinarith [h.2]

/-- The original window corresponding to a window after compression. -/
def Window.integerExpansion (m : ℕ) (hm : 0 < m) (Λ : Window) : Window where
  carrier := (fun x : ℝ => integerCompressionFactor m*x) ⁻¹' Λ.carrier
  measurable := Λ.measurable.preimage (measurable_id.const_mul _)
  bounded := by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp Λ.bounded
    refine isBounded_iff_forall_norm_le.mpr ⟨C / integerCompressionFactor m, fun x hx => ?_⟩
    have he := hC (integerCompressionFactor m*x) hx
    apply (le_div_iff₀ (integerCompressionFactor_pos hm)).mpr
    simpa only [norm_mul, Real.norm_eq_abs, abs_of_pos (integerCompressionFactor_pos hm), mul_comm] using he
  volume_pos := by
    have hf : Measurable (fun x : ℝ => integerCompressionFactor m*x) := measurable_id.const_mul _
    have he := congrArg (fun μ : Measure ℝ => μ Λ.carrier)
      (Real.map_volume_mul_left (integerCompressionFactor_pos hm).ne')
    rw [Measure.map_apply hf Λ.measurable, Measure.smul_apply, smul_eq_mul] at he
    rw [he]
    exact ENNReal.mul_pos_iff.mpr
      ⟨ENNReal.ofReal_pos.mpr (abs_pos.mpr (inv_ne_zero (integerCompressionFactor_pos hm).ne')), Λ.volume_pos⟩

theorem Configuration.dilate_fibre_preimage {a : ℝ} (ha : 0 < a) {s : Set ℝ}
    (hs : MeasurableSet s) {γ : Configuration} {n : ℕ}
    (hγ : γ ∈ Configuration.fibre ((fun x : ℝ => a*x) ⁻¹' s) n) :
    γ.dilate a ha ∈ Configuration.fibre s n := by
  have hf : Measurable (fun x : ℝ => a*x) := measurable_id.const_mul a
  change (γ.measure.map (fun x => a*x)) sᶜ = 0 ∧ (γ.measure.map (fun x => a*x)) s = n
  rw [Measure.map_apply hf hs.compl, Measure.map_apply hf hs, preimage_compl]
  exact hγ

/-- The full fixed-count fibre, including multiplicities and the empty fibre,
is carried to the compressed window. -/
theorem Configuration.compress_fibre {m : ℕ} (hm : 0 < m) (Λ : Window)
    {γ : Configuration} {n : ℕ} (hγ : γ ∈ Configuration.fibre (Λ.integerExpansion m hm).carrier n) :
    γ.compress m hm ∈ Configuration.fibre Λ.carrier n :=
  Configuration.dilate_fibre_preimage (integerCompressionFactor_pos hm) Λ.measurable hγ

theorem Configuration.compress_count {m : ℕ} (hm : 0 < m) (γ : Configuration) {s : Set ℝ}
    (hs : MeasurableSet s) :
    (γ.compress m hm).count s = γ.count ((fun x : ℝ => integerCompressionFactor m*x) ⁻¹' s) := by
  unfold Configuration.count
  change ⌊((γ.measure.map (fun x => integerCompressionFactor m*x)) s).toReal⌋₊ = _
  have hf : Measurable (fun x : ℝ => integerCompressionFactor m*x) := measurable_id.const_mul _
  rw [Measure.map_apply hf hs]


/-- Compression commutes with restriction to the pulled-back set. -/
theorem Configuration.compress_restrict {m : ℕ} (hm : 0 < m) (γ : Configuration)
    {s : Set ℝ} (hs : MeasurableSet s) :
    (γ.compress m hm).restrict s hs =
      (γ.restrict ((fun x : ℝ => integerCompressionFactor m*x) ⁻¹' s)
        (hs.preimage (measurable_id.const_mul _))).compress m hm := by
  apply Configuration.ext_measure
  change (γ.measure.map (fun x => integerCompressionFactor m*x)).restrict s =
    (γ.measure.restrict ((fun x : ℝ => integerCompressionFactor m*x) ⁻¹' s)).map
      (fun x => integerCompressionFactor m*x)
  have hf : Measurable (fun x : ℝ => integerCompressionFactor m*x) := measurable_id.const_mul _
  exact Measure.restrict_map hf hs

/-- The finite ordered interaction of two configurations. -/
def configurationLogInteraction (η ξ : Configuration) : ℝ :=
  ∫ x, ∫ y, logKernel (x-y) ∂ξ.measure ∂η.measure

/-- Disjoint finite counting configurations pick up their product of masses
times `log m`. No simplicity assumption is used. -/
theorem configurationLogInteraction_compress {m : ℕ} (hm : 0 < m)
    {S T : Set ℝ} (hS : MeasurableSet S) (hT : MeasurableSet T) (hdis : Disjoint S T)
    {η ξ : Configuration} {n k : ℕ} (hη : η ∈ Configuration.fibre S n)
    (hξ : ξ ∈ Configuration.fibre T k) :
    configurationLogInteraction (η.compress m hm) (ξ.compress m hm) =
      configurationLogInteraction η ξ + (n : ℝ)*k*Real.log (m : ℝ) := by
  obtain ⟨x, hx⟩ := Configuration.exists_tuple_of_mem_fibre hS hη
  obtain ⟨y, hy⟩ := Configuration.exists_tuple_of_mem_fibre hT hξ
  have hp (i : Fin n) (j : Fin k) :
      logKernel (integerCompressionFactor m*(x i : ℝ) - integerCompressionFactor m*(y j : ℝ)) =
      logKernel ((x i : ℝ)-y j) + Real.log (m : ℝ) := by
    have hxy : (x i : ℝ) ≠ (y j : ℝ) := by
      intro he
      have hxT : (x i : ℝ) ∈ T := by simpa only [he] using (y j).property
      exact (disjoint_left.mp hdis) (x i).property hxT
    rw [← mul_sub, logKernel_mul_of_ne_zero (integerCompressionFactor_pos hm) (sub_ne_zero.mpr hxy),
      integerCompressionFactor, Real.log_inv, sub_neg_eq_add]
  rw [← hx, ← hy, Configuration.compress, Configuration.compress,
    Configuration.dilate_ofTuple (integerCompressionFactor_pos hm),
    Configuration.dilate_ofTuple (integerCompressionFactor_pos hm)]
  simp only [configurationLogInteraction]
  simp_rw [Configuration.integral_ofTuple, hp]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring


@[simp] theorem integerCompressionFactor_mul_expand {m : ℕ} (hm : 0 < m) (x : ℝ) :
    integerCompressionFactor m*((m : ℝ)*x) = x := by
  rw [integerCompressionFactor, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_pos.mpr hm).ne', one_mul]

theorem preimage_expand_integerExpansion {m : ℕ} (hm : 0 < m) (Λ : Window) :
    (fun x : ℝ => (m : ℝ)*x) ⁻¹' (Λ.integerExpansion m hm).carrier = Λ.carrier := by
  ext x
  change integerCompressionFactor m*((m : ℝ)*x) ∈ Λ.carrier ↔ x ∈ Λ.carrier
  rw [integerCompressionFactor_mul_expand hm]

theorem Configuration.expand_fibre {m : ℕ} (hm : 0 < m) (Λ : Window)
    {γ : Configuration} {n : ℕ} (hγ : γ ∈ Configuration.fibre Λ.carrier n) :
    γ.dilate (m : ℝ) (Nat.cast_pos.mpr hm) ∈
      Configuration.fibre (Λ.integerExpansion m hm).carrier n := by
  apply Configuration.dilate_fibre_preimage (Nat.cast_pos.mpr hm) (Λ.integerExpansion m hm).measurable
  rw [preimage_expand_integerExpansion hm Λ]
  exact hγ

/-- Compression is a bijection on every fixed-count sector, without deleting
coincident labels or changing multiplicities. -/
theorem Configuration.compress_fibre_iff {m : ℕ} (hm : 0 < m) (Λ : Window)
    (γ : Configuration) (n : ℕ) :
    γ.compress m hm ∈ Configuration.fibre Λ.carrier n ↔
      γ ∈ Configuration.fibre (Λ.integerExpansion m hm).carrier n := by
  constructor
  · intro h
    have he := Configuration.expand_fibre hm Λ h
    rwa [Configuration.expand_after_compress hm] at he
  · exact Configuration.compress_fibre hm Λ

theorem integerExpansion_subset_cutoff_iff {m : ℕ} (hm : 0 < m) (Λ : Window) (p : ℕ) :
    (Λ.integerExpansion m hm).carrier ⊆ cutoff (m*p) ↔ Λ.carrier ⊆ cutoff p := by
  constructor
  · intro h x hx
    have hy : (m : ℝ)*x ∈ (Λ.integerExpansion m hm).carrier := by
      change integerCompressionFactor m*((m : ℝ)*x) ∈ Λ.carrier
      rwa [integerCompressionFactor_mul_expand hm]
    have he : (m : ℝ)*x ∈ (fun y : ℝ => integerCompressionFactor m*y) ⁻¹' cutoff p := by
      rw [preimage_integerCompression_cutoff hm p]
      exact h hy
    simpa only [mem_preimage, integerCompressionFactor_mul_expand hm] using he
  · intro h x hx
    rw [← preimage_integerCompression_cutoff hm p]
    exact h hx

/-- The truncated neutral move pulls back exactly at cutoff indices `m*p`.
The logarithmic constants cancel because the two interior masses agree. -/
theorem truncatedMove_compress {m : ℕ} (hm : 0 < m) (Λ : Window) (p : ℕ)
    (η γ : Configuration)
    (hη : η ∈ Configuration.fibre (Λ.integerExpansion m hm).carrier
      (γ.count (Λ.integerExpansion m hm).carrier)) :
    truncatedMove Λ p (η.compress m hm) (γ.compress m hm) =
      truncatedMove (Λ.integerExpansion m hm) (m*p) η γ := by
  let S := (Λ.integerExpansion m hm).carrier
  let T := cutoff (m*p) \ S
  let U := cutoff p \ Λ.carrier
  have hS : MeasurableSet S := (Λ.integerExpansion m hm).measurable
  have hbS : Bornology.IsBounded S := (Λ.integerExpansion m hm).bounded
  have hT : MeasurableSet T := measurableSet_Icc.diff hS
  have hbT : Bornology.IsBounded T := (Metric.isBounded_Icc _ _).subset sdiff_subset
  have hU : MeasurableSet U := measurableSet_Icc.diff Λ.measurable
  have hp : (fun x : ℝ => integerCompressionFactor m*x) ⁻¹' U = T := by
    rw [preimage_sdiff, preimage_integerCompression_cutoff hm p]
    rfl
  let ηS := η.restrict S hS
  let γS := γ.restrict S hS
  let ξ := γ.restrict T hT
  have hηS : ηS ∈ Configuration.fibre S (γ.count S) := by
    refine ⟨η.restrict_inside hS, ?_⟩
    change η.measure.restrict S S = γ.count S
    rw [Measure.restrict_apply_self]
    exact hη.2
  have hγS : γS ∈ Configuration.fibre S (γ.count S) := γ.restrict_fibre hS hbS
  have hξ : ξ ∈ Configuration.fibre T (γ.count T) := γ.restrict_fibre hT hbT
  have hd : Disjoint S T := disjoint_left.mpr (fun x hx hxt => hxt.2 hx)
  have hηI := configurationLogInteraction_compress hm hS hT hd hηS hξ
  have hγI := configurationLogInteraction_compress hm hS hT hd hγS hξ
  have hηmap : (η.compress m hm).restrict Λ.carrier Λ.measurable = ηS.compress m hm :=
    Configuration.compress_restrict hm η Λ.measurable
  have hγmap : (γ.compress m hm).restrict Λ.carrier Λ.measurable = γS.compress m hm :=
    Configuration.compress_restrict hm γ Λ.measurable
  have hξmap : (γ.compress m hm).restrict U hU = ξ.compress m hm := by
    have he := Configuration.compress_restrict hm γ hU
    simpa only [hp] using he
  change configurationLogInteraction ((η.compress m hm).restrict Λ.carrier Λ.measurable)
      ((γ.compress m hm).restrict U hU) -
    configurationLogInteraction ((γ.compress m hm).restrict Λ.carrier Λ.measurable)
      ((γ.compress m hm).restrict U hU) =
    configurationLogInteraction ηS ξ - configurationLogInteraction γS ξ
  rw [hηmap, hγmap, hξmap, hηI, hγI]
  ring

private theorem tendsto_integer_cutoff {m : ℕ} (hm : 0 < m) :
    Tendsto (fun p : ℕ => m*p) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop b] with p hp
  exact hp.trans (by simpa using Nat.mul_le_mul_right p hm)

/-- Uniform convergence of moves is inherited along the cofinal cutoff
subsequence `p ↦ m*p`, on the full compressed fibre. -/
theorem IsMoveLimit.compress {m : ℕ} (hm : 0 < m) (Λ : Window)
    {γ : Configuration} {M : Configuration → ℝ}
    (hM : IsMoveLimit (Λ.integerExpansion m hm) γ M) :
    IsMoveLimit Λ (γ.compress m hm)
      (fun η => M (η.dilate (m : ℝ) (Nat.cast_pos.mpr hm))) := by
  intro ε hε
  have he := (tendsto_integer_cutoff hm).eventually (hM ε hε)
  filter_upwards [he, eventually_ge_atTop (1 : ℕ)] with p hp hp1
  refine ⟨hp1, (integerExpansion_subset_cutoff_iff hm Λ p).mp hp.2.1, ?_⟩
  intro η hη
  let η' := η.dilate (m : ℝ) (Nat.cast_pos.mpr hm)
  have hcount : (γ.compress m hm).count Λ.carrier = γ.count (Λ.integerExpansion m hm).carrier :=
    Configuration.compress_count hm γ Λ.measurable
  have hη' : η' ∈ Configuration.fibre (Λ.integerExpansion m hm).carrier
      (γ.count (Λ.integerExpansion m hm).carrier) := by
    apply Configuration.expand_fibre hm Λ
    simpa only [hcount] using hη
  have hc : η'.compress m hm = η := Configuration.compress_after_expand hm η
  have ht := truncatedMove_compress hm Λ p η' γ hη'
  rw [hc] at ht
  rw [ht]
  exact hp.2.2 η' hη'


/-- The finite Hamiltonian gains `choose(n,2)*log m`. Nonsimple
configurations retain the value `+∞`. -/
theorem interiorHamiltonian_compress {m : ℕ} (hm : 0 < m) (Λ : Window)
    {η : Configuration} {n : ℕ}
    (hη : η ∈ Configuration.fibre (Λ.integerExpansion m hm).carrier n) :
    interiorHamiltonian Λ (η.compress m hm) =
      interiorHamiltonian (Λ.integerExpansion m hm) η +
        (((n.choose 2 : ℕ) : ℝ)*Real.log (m : ℝ) : ℝ) := by
  by_cases hs : η.Simple
  · have hsc : (η.compress m hm).Simple := (Configuration.compress_simple_iff hm η).mpr hs
    have hηc := Configuration.compress_fibre hm Λ hη
    have hr : η.measure.restrict (Λ.integerExpansion m hm).carrier = η.measure :=
      Measure.restrict_eq_self_of_ae_mem hη.1
    have hrc : (η.compress m hm).measure.restrict Λ.carrier = (η.compress m hm).measure :=
      Measure.restrict_eq_self_of_ae_mem hηc.1
    obtain ⟨X, hX, hcard, hmeasure⟩ := η.exists_finset_sum_dirac_of_inside
      (Λ.integerExpansion m hm).measurable hη.1 hη.2 hs
    have hcmeasure : (η.compress m hm).measure =
        ∑ x ∈ X, Measure.dirac (integerCompressionFactor m*x) :=
      Configuration.dilate_measure_eq_finset_dirac hmeasure (integerCompressionFactor_pos hm)
    have hp : (∫ x, ∫ y, logKernel (x-y) ∂(η.compress m hm).measure ∂(η.compress m hm).measure) =
        (∫ x, ∫ y, logKernel (x-y) ∂η.measure ∂η.measure) +
          ((n : ℝ)^2-n)*Real.log (m : ℝ) := by
      rw [hcmeasure, hmeasure]
      simp_rw [integral_finset_dirac_id, integral_finset_dirac]
      simpa only [hcard, integerCompressionFactor, Real.log_inv, mul_neg, sub_neg_eq_add] using
        sum_pairs_logKernel_dilate (integerCompressionFactor_pos hm) X
    rw [interiorHamiltonian, ite_eq_left hsc, interiorHamiltonian, ite_eq_left hs,
      hr, hrc, ← EReal.coe_add]
    congr 1
    rw [hp, Nat.cast_choose_two]
    ring
  · have hsc : ¬ (η.compress m hm).Simple := fun h => hs ((Configuration.compress_simple_iff hm η).mp h)
    rw [interiorHamiltonian, ite_eq_right hsc, interiorHamiltonian, ite_eq_right hs, EReal.top_add_coe]

end
end SineBetaDLR
end
