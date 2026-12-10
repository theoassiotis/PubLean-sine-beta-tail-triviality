module

public import SineBetaDLR.ConfigurationBorel
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.Metrizable.Urysohn

@[expose] public section

open MeasureTheory MeasurableSpace Set Filter Topology TopologicalSpace
open scoped Classical ENNReal

namespace SineBetaDLR.Configuration
noncomputable section

local instance : TopologicalSpace Configuration := vagueTopology

private def codingBox (n : ℕ) : Set ℝ := Icc (-(n : ℝ)) (n : ℝ)

private theorem measurableSet_codingBox (n : ℕ) : MeasurableSet (codingBox n) := measurableSet_Icc

private theorem codingBox_mono : Monotone codingBox := by
  intro n m h
  exact Icc_subset_Icc (neg_le_neg (Nat.cast_le.mpr h)) (Nat.cast_le.mpr h)

private theorem iUnion_codingBox : (⋃ n, codingBox n) = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨n, hn⟩ := exists_nat_gt |x|
  exact mem_iUnion.mpr ⟨n, abs_le.mp hn.le⟩

private instance codingFibre_compact (n k : ℕ) : CompactSpace (fibre (codingBox n) k) := by
  let : CompactSpace (codingBox n) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact Function.Surjective.compactSpace (continuous_fibreTuple (codingBox n) k)
    (surjective_fibreTuple measurableSet_Icc k)

private instance codingFibre_polish (n k : ℕ) : PolishSpace (fibre (codingBox n) k) := by
  let : MetricSpace (fibre (codingBox n) k) := metrizableSpaceMetric _
  infer_instance

private structure BoxCode (n : ℕ) where
  data : Σ k : ℕ, fibre (codingBox n) k

private instance (n : ℕ) : TopologicalSpace (BoxCode n) := .induced BoxCode.data inferInstance
private instance (n : ℕ) : MeasurableSpace (BoxCode n) := borel _
private instance (n : ℕ) : BorelSpace (BoxCode n) := ⟨rfl⟩
private instance (n : ℕ) : PolishSpace (BoxCode n) := by
  let e : BoxCode n ≃ (Σ k : ℕ, fibre (codingBox n) k) :=
    ⟨BoxCode.data, BoxCode.mk, by intro x; rfl, by intro x; rfl⟩
  exact e.polishSpace_induced

private def boxValue {n : ℕ} (x : BoxCode n) : Configuration := x.data.2.val

private theorem measurable_boxValue (n : ℕ) : Measurable (@boxValue n) := by
  apply Continuous.measurable
  have hc : Continuous (fun y : (Σ k : ℕ, fibre (codingBox n) k) => y.2.val) :=
    continuous_sigma (fun _ => continuous_subtype_val)
  exact hc.comp continuous_induced_dom

private def boxEncode (γ : Configuration) (n : ℕ) : BoxCode n :=
  ⟨⟨γ.count (codingBox n), γ.restrict (codingBox n) measurableSet_Icc,
    γ.restrict_fibre measurableSet_Icc (Metric.isBounded_Icc _ _)⟩⟩

private theorem measurable_boxEncode (n : ℕ) : Measurable (fun γ => boxEncode γ n) := by
  let t (k : ℕ) : Set Configuration := {γ | γ.count (codingBox n) = k}
  have ht (k : ℕ) : MeasurableSet (t k) :=
    measurableSet_eq_fun (measurable_count (measurableSet_codingBox n)) measurable_const
  let f (k : ℕ) (γ : t k) : BoxCode n :=
    ⟨⟨k, γ.val.restrict (codingBox n) measurableSet_Icc,
      by
        have hc : γ.val.count (codingBox n) = k := γ.property
        refine ⟨γ.val.restrict_inside measurableSet_Icc, ?_⟩
        change γ.val.measure.restrict (codingBox n) (codingBox n) = (k : ℝ≥0∞)
        rw [Measure.restrict_apply_self, γ.val.measure_eq_count (measurableSet_codingBox n) (Metric.isBounded_Icc _ _)]
        exact congrArg (fun j : ℕ => (j : ℝ≥0∞)) hc⟩⟩
  have hf (k : ℕ) : Measurable (f k) := by
    have hm : Measurable (fun x : fibre (codingBox n) k => (⟨⟨k, x⟩⟩ : BoxCode n)) := by
      apply Continuous.measurable
      apply continuous_induced_rng.mpr
      change Continuous (fun x : fibre (codingBox n) k => (⟨k,x⟩ : Σ k : ℕ, fibre (codingBox n) k))
      exact continuous_sigmaMk (σ := fun j : ℕ => fibre (codingBox n) j) (i := k)
    apply hm.comp
    exact ((measurable_restrict (measurableSet_codingBox n)).comp measurable_subtype_coe).subtype_mk
  have he (k : ℕ) (γ : t k) : f k γ = boxEncode γ.val n := by
    obtain ⟨γ, hγ⟩ := γ
    change γ.count (codingBox n) = k at hγ
    subst k
    rfl
  intro s hs
  have hp : (fun γ => boxEncode γ n) ⁻¹' s = ⋃ k, Subtype.val '' ((f k) ⁻¹' s) := by
    ext γ
    constructor
    · intro hγ
      refine mem_iUnion.mpr ⟨γ.count (codingBox n), ?_⟩
      refine ⟨⟨γ, rfl⟩, ?_, rfl⟩
      simpa only [mem_preimage, he] using hγ
    · intro hγ
      obtain ⟨k, x, hx, rfl⟩ := mem_iUnion.mp hγ
      simpa only [mem_preimage, he] using hx
  rw [hp]
  exact MeasurableSet.iUnion fun k => (ht k).subtype_image (hf k hs)

private abbrev ConfigurationCode := ∀ n : ℕ, BoxCode n

private def configurationEncode (γ : Configuration) : ConfigurationCode := boxEncode γ

private theorem measurable_configurationEncode : Measurable configurationEncode :=
  measurable_pi_iff.mpr measurable_boxEncode

private def CoherentCode (x : ConfigurationCode) : Prop :=
  ∀ n m : ℕ, n ≤ m → (boxValue (x m)).restrict (codingBox n) measurableSet_Icc = boxValue (x n)

private theorem measurableSet_coherentCode : MeasurableSet {x | CoherentCode x} := by
  have : MeasurableEq Configuration := inferInstance
  simp only [CoherentCode, ofPred_forall]
  apply MeasurableSet.iInter
  intro n
  apply MeasurableSet.iInter
  intro m
  apply MeasurableSet.iInter
  intro _hnm
  exact measurableSet_eq_fun
    ((measurable_restrict measurableSet_Icc).comp ((measurable_boxValue m).comp (measurable_pi_apply m)))
    ((measurable_boxValue n).comp (measurable_pi_apply n))

private def codingShell (n : ℕ) : Set ℝ := disjointed codingBox n

private theorem measurableSet_codingShell (n : ℕ) : MeasurableSet (codingShell n) :=
  MeasurableSet.disjointed (fun _ => measurableSet_Icc) n

private theorem boxValue_restrict_self {n : ℕ} (x : BoxCode n) :
    (boxValue x).measure.restrict (codingBox n) = (boxValue x).measure := by
  apply Measure.restrict_eq_self_of_ae_mem
  exact ae_iff.mpr x.data.2.property.1

private def assembledMeasure (x : ConfigurationCode) : Measure ℝ :=
  Measure.sum fun n => (boxValue (x n)).measure.restrict (codingShell n)

private theorem assembledMeasure_restrict (x : ConfigurationCode) (hx : CoherentCode x) (n : ℕ) :
    (assembledMeasure x).restrict (codingBox n) = (boxValue (x n)).measure := by
  have hterm (m : ℕ) :
      ((boxValue (x m)).measure.restrict (codingShell m)).restrict (codingBox n) =
        (boxValue (x n)).measure.restrict (codingShell m) := by
    by_cases hmn : m ≤ n
    · have hco : (boxValue (x n)).measure.restrict (codingBox m) = (boxValue (x m)).measure :=
        congrArg Configuration.measure (hx m n hmn)
      have hS : codingShell m ⊆ codingBox n :=
        (disjointed_subset codingBox m).trans (codingBox_mono hmn)
      rw [Measure.restrict_restrict (measurableSet_codingBox n)]
      rw [inter_eq_right.mpr hS]
      rw [← hco]
      exact Measure.restrict_restrict_of_subset (show codingShell m ⊆ codingBox m from disjointed_subset codingBox m)
    · have hnm : n < m := Nat.lt_of_not_ge hmn
      have hdis : Disjoint (codingShell m) (codingBox n) := by
        apply Set.disjoint_left.mpr
        intro z hz hzN
        rw [codingShell, disjointed_eq_inter_compl] at hz
        exact (mem_iInter.mp (mem_iInter.mp hz.2 n) hnm) hzN
      have hzero : codingShell m ∩ codingBox n = ∅ := Set.disjoint_iff_inter_eq_empty.mp hdis
      rw [Measure.restrict_restrict (measurableSet_codingBox n), inter_comm, hzero, Measure.restrict_empty]
      rw [← boxValue_restrict_self (x n), Measure.restrict_restrict (measurableSet_codingShell m), hzero, Measure.restrict_empty]
  unfold assembledMeasure
  rw [Measure.restrict_sum _ (measurableSet_codingBox n)]
  simp_rw [hterm]
  have hdis : Pairwise (fun i j => Disjoint (codingShell i) (codingShell j)) := disjoint_disjointed codingBox
  rw [← Measure.restrict_iUnion hdis measurableSet_codingShell,
    show (⋃ m, codingShell m) = univ by
      simpa only [codingShell, iUnion_disjointed] using iUnion_codingBox,
    Measure.restrict_univ]

private theorem exists_codingBox_of_bounded {s : Set ℝ} (hs : Bornology.IsBounded s) :
    ∃ n : ℕ, s ⊆ codingBox n := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hs
  obtain ⟨n, hn⟩ := exists_nat_gt R
  refine ⟨n, fun x hx => abs_le.mp ?_⟩
  have hxR : |x| ≤ R := by simpa only [Real.norm_eq_abs] using hR x hx
  exact hxR.trans hn.le

private def decodeCoherent (x : {x : ConfigurationCode | CoherentCode x}) : Configuration where
  measure := assembledMeasure x.val
  naturalMass s hs hb := by
    obtain ⟨n, hn⟩ := exists_codingBox_of_bounded hb
    obtain ⟨k, hk⟩ := (boxValue (x.val n)).naturalMass s hs hb
    refine ⟨k, ?_⟩
    rw [← assembledMeasure_restrict x.val x.property n, Measure.restrict_apply hs,
      inter_eq_left.mpr hn] at hk
    exact hk

private theorem coherent_configurationEncode (γ : Configuration) :
    CoherentCode (configurationEncode γ) := by
  intro n m hnm
  apply ext_measure
  exact Measure.restrict_restrict_of_subset (codingBox_mono hnm)

private theorem configurationEncode_injective : Function.Injective configurationEncode := by
  intro γ η h
  apply ext_measure
  have hr (n : ℕ) : γ.measure.restrict (codingBox n) = η.measure.restrict (codingBox n) :=
    congrArg (fun x : ConfigurationCode => (boxValue (x n)).measure) h
  have hU := Measure.restrict_iUnion_congr.mpr hr
  rwa [iUnion_codingBox, Measure.restrict_univ, Measure.restrict_univ] at hU

private theorem boxEncode_decodeCoherent (x : {x : ConfigurationCode | CoherentCode x}) :
    configurationEncode (decodeCoherent x) = x.val := by
  funext n
  have hinj : Function.Injective (@BoxCode.data n) := by
    rintro ⟨a⟩ ⟨b⟩ h
    cases h
    rfl
  apply hinj
  have hc : boxValue (boxEncode (decodeCoherent x) n) = boxValue (x.val n) := by
    apply ext_measure
    exact assembledMeasure_restrict x.val x.property n
  have hk : (decodeCoherent x).count (codingBox n) = (x.val n).data.1 := by
    have hm := congrArg (fun γ : Configuration => γ.measure (codingBox n)) hc
    change (decodeCoherent x).measure.restrict (codingBox n) (codingBox n) = _ at hm
    rw [Measure.restrict_apply_self,
      (decodeCoherent x).measure_eq_count (measurableSet_codingBox n) (Metric.isBounded_Icc _ _)] at hm
    change ((decodeCoherent x).count (codingBox n) : ℝ≥0∞) =
      (x.val n).data.2.val.measure (codingBox n) at hm
    rw [(x.val n).data.2.property.2] at hm
    exact_mod_cast hm
  apply Sigma.ext hk
  apply (Subtype.heq_iff_coe_eq (fun γ => ?_)).mpr hc
  change γ ∈ fibre (codingBox n) ((decodeCoherent x).count (codingBox n)) ↔ _
  rw [hk]

private theorem measurable_decodeCoherent : Measurable decodeCoherent := by
  apply measurable_of_measure
  apply Measure.measurable_of_measurable_coe
  intro s hs
  change Measurable (fun x : {x : ConfigurationCode | CoherentCode x} => assembledMeasure x.val s)
  simp only [assembledMeasure, Measure.sum_apply _ hs, Measure.restrict_apply hs]
  apply Measurable.tsum
  intro n
  exact (measurable_apply (hs.inter (measurableSet_codingShell n))).comp
    ((measurable_boxValue n).comp ((measurable_pi_apply n).comp measurable_subtype_coe))

private def coherentCodeEquiv : Configuration ≃ᵐ {x : ConfigurationCode | CoherentCode x} where
  toFun γ := ⟨configurationEncode γ, coherent_configurationEncode γ⟩
  invFun := decodeCoherent
  left_inv _γ := configurationEncode_injective (boxEncode_decodeCoherent _)
  right_inv x := Subtype.ext (boxEncode_decodeCoherent x)
  measurable_toFun := measurable_configurationEncode.subtype_mk
  measurable_invFun := measurable_decodeCoherent

/-- The existing evaluation sigma-field on configurations is standard Borel.
The coding uses compatible finite counting configurations on compact intervals;
labellings occur only in the compactness proof and allow multiplicities. -/
instance standardBorelSpace : StandardBorelSpace Configuration := by
  let : StandardBorelSpace {x : ConfigurationCode | CoherentCode x} :=
    measurableSet_coherentCode.standardBorel
  let u := upgradeStandardBorel {x : ConfigurationCode | CoherentCode x}
  let : TopologicalSpace {x : ConfigurationCode | CoherentCode x} := u.toTopologicalSpace
  let : BorelSpace {x : ConfigurationCode | CoherentCode x} := u.toBorelSpace
  let : PolishSpace {x : ConfigurationCode | CoherentCode x} := u.toPolishSpace
  let e := coherentCodeEquiv
  let : TopologicalSpace Configuration := TopologicalSpace.induced e inferInstance
  have : PolishSpace Configuration := e.toEquiv.polishSpace_induced
  have : BorelSpace Configuration := by
    constructor
    rw [borel_comap, ← BorelSpace.measurable_eq]
    exact e.measurableEmbedding.comap_eq.symm
  infer_instance

end
end SineBetaDLR.Configuration

end
