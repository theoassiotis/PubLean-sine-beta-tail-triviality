module

/- Factorial density and conditional-kernel comparisons
   between the Sineβ and collision/noncollision interfaces. -/

public import SineBetaMom.PhaseFactorialKernel
import all SineBetaMom.PhaseFactorialKernel
public import SineBetaTailTriviality.FactorialObservationTransfer
public import CollisionNoncollision.CorrelationDilation
public import CollisionNoncollision.MainTheorems
public import CollisionNoncollision.QuasiRegularity
public import CollisionNoncollision.SineCanonicalDensities
public import CollisionNoncollision.SineCorrelationReduction
public import SineBetaDLR.FiniteConfigurations

                                                                         
                                                                                      

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace CollisionNoncollision
noncomputable section

private theorem finiteOnCompacts_configuration (θ : Configuration) :
    IsFiniteMeasureOnCompacts θ.measure := by
  constructor
  intro K hK
  obtain ⟨n, hn⟩ := θ.naturalMass K hK.measurableSet hK.isBounded
  simp [hn]

private theorem countable_configuration_support (θ : Configuration) :
    θ.measure.support.Countable := by
  have :=  finiteOnCompacts_configuration θ
  have hc := Measure.countable_meas_level_set_pos (μ := θ.measure) measurable_id
  apply hc.mono
  intro x hx
  exact lt_of_lt_of_le zero_lt_one (θ.one_le_measure_singleton_of_mem_support hx)

private theorem simple_singleton_of_support (θ : Configuration) (hs : θ.Simple)
    {x : ℝ} (hx : x ∈ θ.measure.support) : θ.measure {x} = 1 :=
  le_antisymm (hs x) (θ.one_le_measure_singleton_of_mem_support hx)

                                                                                   
theorem measure_eq_count_restrict_support (θ : Configuration) (hs : θ.Simple) :
    θ.measure = (Measure.count : Measure ℝ).restrict θ.measure.support := by
  have hc := countable_configuration_support θ
  have hself : θ.measure.restrict θ.measure.support = θ.measure :=
    Measure.restrict_eq_self_of_ae_mem (Measure.support_mem_ae (μ := θ.measure))
  calc
    θ.measure = θ.measure.restrict θ.measure.support := hself.symm
    _ = (Measure.count : Measure ℝ).restrict θ.measure.support := by
      ext A hA
      rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
      have ht := tsum_measure_preimage_singleton (μ := θ.measure)
        (hc.mono (inter_subset_right : A ∩ θ.measure.support ⊆ _))
        (f := id) (fun x hx => measurableSet_singleton x)
      simp only [preimage_id] at ht
      rw [← ht, Measure.count_apply (hA.inter θ.measure.isClosed_support.measurableSet)]
      have hmass (x : ↥(A ∩ θ.measure.support)) : θ.measure {x.val} = 1 :=
        simple_singleton_of_support θ hs x.property.2
      simp only [hmass]
      simp

                                                                             
                                               
theorem observationFactorialKernel_eq_pi_restrict (θ : Configuration) (n : ℕ) :
    SineBetaMom.observationFactorialKernel n θ.measure =
      (Measure.pi (fun _ : Fin n => θ.measure)).restrict {x | Function.Injective x} := by
  have hp : SineBetaMom.observationPointKernel θ.measure = θ.measure := by
    apply SineBetaMom.observationPointKernel_apply
    intro m
    apply θ.naturalMass _ (SineBetaMom.measurableSet_phaseShell m)
    exact (Metric.isBounded_Icc _ _).subset (disjointed_subset SineBetaMom.phaseBall m)
  have :=  finiteOnCompacts_configuration θ
  have : SigmaFinite (SineBetaMom.observationPointKernel θ.measure) := hp.symm ▸ inferInstance
  have :=  SineBetaMom.observationPointKernel_isSFinite
  unfold SineBetaMom.observationFactorialKernel
  rw [Kernel.restrict_apply, SineBetaMom.phasePiKernel_apply, hp]

private theorem particle_position_mem_support (θ : Configuration) (p : Particle θ) :
    position p ∈ θ.measure.support := by
  by_contra hn
  have hz : θ.measure {position p} = 0 :=
    measure_mono_null (singleton_subset_iff.mpr hn) (Measure.measure_compl_support (μ := θ.measure))
  have hc := θ.measure_eq_count (measurableSet_singleton (position p))
    (Bornology.isBounded_singleton)
  rw [hz] at hc
  have hcount : θ.count {position p} = 0 := by exact_mod_cast hc.symm
  have hp := p.property
  change p.val.2 < θ.count {position p} at hp
  rw [hcount] at hp
  exact Nat.not_lt_zero _ hp

private theorem simple_count_support (θ : Configuration) (hs : θ.Simple)
    (x : θ.measure.support) : θ.count {x.val} = 1 := by
  simp [SineBetaDLR.Configuration.count, simple_singleton_of_support θ hs x.property]

private def particleSupportEquiv (θ : Configuration) (hs : θ.Simple) :
    Particle θ ≃ θ.measure.support where
  toFun p := ⟨position p, particle_position_mem_support θ p⟩
  invFun x := ⟨(x.val, 0), by change 0 < θ.count {x.val}; rw [simple_count_support θ hs x]; omega⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · have hp := p.property
      have hc := simple_count_support θ hs ⟨position p, particle_position_mem_support θ p⟩
      change θ.count {p.val.1} = 1 at hc
      rw [hc] at hp
      dsimp
      omega
  right_inv x := rfl

private def embeddingSupportTupleEquiv (B : Set ℝ) (n : ℕ) :
    (Fin n ↪ B) ≃ {x : Tuple n // Function.Injective x ∧ ∀ i, x i ∈ B} where
  toFun e := ⟨fun i => (e i).val,
    ⟨fun i j h => e.injective (Subtype.ext h), fun i => (e i).property⟩⟩
  invFun x := ⟨fun i => ⟨x.val i, x.property.2 i⟩,
    fun i j h => x.property.1 (congrArg Subtype.val h)⟩
  left_inv e := by ext i; rfl
  right_inv x := rfl

private theorem count_restrict_eq_sum_subtype {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (B : Set α) (hB : MeasurableSet B) :
    (Measure.count : Measure α).restrict B = Measure.sum (fun x : B => Measure.dirac x.val) := by
  classical
  ext A hA
  simp only [Measure.restrict_apply hA, Measure.count, Measure.sum_apply _ (hA.inter hB),
    Measure.sum_apply _ hA, Measure.dirac_apply' _ (hA.inter hB), Measure.dirac_apply' _ hA]
  rw [tsum_subtype]
  apply tsum_congr
  intro x
  by_cases hx : x ∈ B <;> simp [hx, Set.indicator_apply]

/-- For a simple configuration, our occurrence labels identify the factorial
measure with counting measure on supported injective tuples. -/
theorem factorialMeasure_eq_count_restrict (θ : Configuration) (hs : θ.Simple) (n : ℕ) :
    factorialMeasure θ n = (Measure.count : Measure (Tuple n)).restrict
      {x | Function.Injective x ∧ ∀ i, x i ∈ θ.measure.support} := by
  let e := ((Equiv.refl (Fin n)).embeddingCongr (particleSupportEquiv θ hs)).trans
    (embeddingSupportTupleEquiv θ.measure.support n)
  have hB : MeasurableSet {x : Tuple n | Function.Injective x ∧ ∀ i, x i ∈ θ.measure.support} := by
    convert (SineBetaMom.measurableSet_injectiveAngles n).inter
      (MeasurableSet.iInter fun i => (measurable_pi_apply i) θ.measure.isClosed_support.measurableSet) using 1
    ext x
    simp
  rw [count_restrict_eq_sum_subtype _ hB, factorialMeasure, ← Measure.sum_comp_equiv e]
  congr 1

                                                                           
                                                                                      
theorem observationFactorialKernel_eq_factorialMeasure (θ : Configuration)
    (hs : θ.Simple) (n : ℕ) :
    SineBetaMom.observationFactorialKernel n θ.measure = factorialMeasure θ n := by
  have := finiteOnCompacts_configuration θ
  have : SigmaFinite ((Measure.count : Measure ℝ).restrict θ.measure.support) :=
    (measure_eq_count_restrict_support θ hs) ▸ (inferInstance : SigmaFinite θ.measure)
  rw [observationFactorialKernel_eq_pi_restrict,
    measure_eq_count_restrict_support θ hs,
    SineBetaMom.pi_restrict_count_eq θ.measure.support,
    Measure.restrict_restrict (SineBetaMom.measurableSet_injectiveAngles n),
    factorialMeasure_eq_count_restrict θ hs]
  congr 1
  ext x
  simp

                                                                          
                                                                                 
theorem isCorrelation_of_observation_density {μ : Law} (n : ℕ)
    (hs : ∀ᵐ θ ∂(μ : Measure Configuration), θ.Simple)
    (ρ : Tuple n → ℝ) (hρ : Measurable ρ) (hρ₀ : ∀ x, 0 ≤ ρ x)
    (hSym : Symmetric ρ) (hBound : ∃ C : ℝ, ∀ x, |ρ x| ≤ C)
    (hDensity : (μ : Measure Configuration).bind
      (fun θ => SineBetaMom.observationFactorialKernel n θ.measure) =
      volume.withDensity (fun x => ENNReal.ofReal (ρ x))) :
    IsCorrelation μ n (fun x => (ρ x).toNNReal) := by
  refine ⟨hρ.real_toNNReal, ?_, ?_, ?_⟩
  · have hLoc : LocallyIntegrable ρ volume := by
      apply locallyIntegrable_iff.2
      intro K hK
      obtain ⟨C, hC⟩ := hBound
      apply IntegrableOn.of_bound hK.measure_lt_top hρ.aestronglyMeasurable C
      exact ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hC x
    simpa only [Real.coe_toNNReal _ (hρ₀ _)] using hLoc
  · intro σ x
    exact congrArg Real.toNNReal (hSym σ x)
  · intro f hf
    calc
      (∫⁻ θ, ∫⁻ x, f x ∂factorialMeasure θ n ∂(μ : Measure Configuration)) =
          ∫⁻ θ, ∫⁻ x, f x ∂SineBetaMom.observationFactorialKernel n θ.measure
            ∂(μ : Measure Configuration) := by
        apply lintegral_congr_ae
        filter_upwards [hs] with θ hθ
        rw [observationFactorialKernel_eq_factorialMeasure θ hθ n]
      _ = ∫⁻ x, f x * ((ρ x).toNNReal : ℝ≥0∞) := by
        simpa only [ENNReal.ofReal, mul_comm] using
          SineBetaTailTriviality.factorial_lintegral_of_observation_density
            (μ : Measure Configuration) n ρ hρ hDensity f hf

/-- The actual raw dilation of the pinned unit law is simple almost surely. -/
theorem sineBeta_raw_ae_simple (β : ℝ) (hβ : 0 < β) :
    ∀ᵐ θ ∂(((SineBetaTailTriviality.sineBetaLaw β hβ : Law) : Measure Configuration).map
      (fun θ => θ.dilate (2 * Real.pi) (by positivity))), θ.Simple := by
  rw [ae_map_iff (SineBetaDLR.Configuration.measurable_dilate (by positivity)).aemeasurable
    SineBetaDLR.Configuration.measurableSet_simple]
  filter_upwards [(SineBetaDLR.canonicalDLR_nativeHuaPickrell β hβ).ae_simple] with θ hθ
  exact SineBetaDLR.Configuration.dilate_simple (by positivity) hθ

                                                                            
                                                                          
                                                          
theorem exists_sineBeta_unit_correlation_family_of_phase (β : ℝ) (hβ : 0 < β)
    (S : SineBetaMom.PhaseModel) (hS : SineBetaMom.IsPhaseModel S β 0) :
    ∃ ρraw : ∀ n : ℕ, Tuple n → ℝ,
      (∀ n, Measurable (ρraw n)) ∧ (∀ n x, 0 ≤ ρraw n x) ∧
      (∀ n, ∃ C : ℝ, ∀ x, |ρraw n x| ≤ C) ∧
      SineBetaTailTriviality.LocalVandermondeBound β ρraw ∧
      ∀ n, 0 < n → IsCorrelation (SineBetaTailTriviality.sineBetaLaw β hβ) n
        (fun x => (NNReal.mk (2 * Real.pi) (by positivity)) ^ n *
          (ρraw n (tupleDilation (2 * Real.pi) x)).toNNReal) := by
  obtain ⟨ρ, hm, hpos, hb, hc, hr, hv, hfull⟩ :=
    SineBetaTailTriviality.exists_sineBeta_raw_repulsive_full_density_family β hβ S hS
  refine ⟨ρ, hm, hpos, hb, hv, ?_⟩
  intro n hn
  apply isCorrelation_of_dilate_pushforward (a := 2 * Real.pi)
    (ρraw := fun x => (ρ n x).toNNReal) (by positivity)
  apply isCorrelation_of_observation_density
    (μ := (SineBetaTailTriviality.sineBetaLaw β hβ).map
      (fun θ => θ.dilate (2 * Real.pi) (by positivity)))
    n (sineBeta_raw_ae_simple β hβ)
    (ρ n) (hm n) (hpos n) (hc n hn).2.2.1 (hb n)
  exact hfull n hn

/-- No phase-model premise remains: use the pinned checked phase existence
theorem and transport the corresponding full-density family. -/
theorem exists_native_sineBeta_unit_correlation_family (β : ℝ) (hβ : 0 < β) :
    ∃ ρraw : ∀ n : ℕ, Tuple n → ℝ,
      (∀ n, Measurable (ρraw n)) ∧ (∀ n x, 0 ≤ ρraw n x) ∧
      (∀ n, ∃ C : ℝ, ∀ x, |ρraw n x| ≤ C) ∧
      SineBetaTailTriviality.LocalVandermondeBound β ρraw ∧
      ∀ n, 0 < n → IsCorrelation (SineBetaTailTriviality.sineBetaLaw β hβ) n
        (fun x => (NNReal.mk (2 * Real.pi) (by positivity)) ^ n *
          (ρraw n (tupleDilation (2 * Real.pi) x)).toNNReal) := by
  obtain ⟨S, hS⟩ := SineBetaMom.phaseExistence_checked β 0 hβ le_rfl
  exact exists_sineBeta_unit_correlation_family_of_phase β hβ S hS

/-- Exact uniqueness transports the same source density witness to any law
satisfying the pinned `IsSineBeta` characterisation. -/
theorem exists_sineBeta_unit_correlation_family (β : ℝ) (μ : Law) (hβ : 0 < β)
    (hμ : SineBetaDLR.IsSineBeta β μ) :
    ∃ ρraw : ∀ n : ℕ, Tuple n → ℝ,
      (∀ n, Measurable (ρraw n)) ∧ (∀ n x, 0 ≤ ρraw n x) ∧
      (∀ n, ∃ C : ℝ, ∀ x, |ρraw n x| ≤ C) ∧
      SineBetaTailTriviality.LocalVandermondeBound β ρraw ∧
      ∀ n, 0 < n → IsCorrelation μ n
        (fun x => (NNReal.mk (2 * Real.pi) (by positivity)) ^ n *
          (ρraw n (tupleDilation (2 * Real.pi) x)).toNNReal) := by
  rw [hμ.unique (SineBetaDLR.isSineBeta_nativeHuaPickrell β hβ)]
  exact exists_native_sineBeta_unit_correlation_family β hβ

private theorem abs_le_max_abs_of_mem_Ioo {a b x : ℝ} (hx : x ∈ Ioo a b) :
    |x| ≤ max |a| |b| := by
  apply abs_le.mpr
  exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le a).trans hx.1.le),
    hx.2.le.trans ((le_abs_self b).trans (le_max_right _ _))⟩

private theorem dilated_gap_rpow {s : ℝ} (hs : 0 < s) (x y β : ℝ) :
    |s * x - s * y| ^ β = s ^ β * |x - y| ^ β := by
  rw [show s * x - s * y = s * (x - y) by ring, abs_mul, abs_of_pos hs,
    Real.mul_rpow hs.le (abs_nonneg _)]

/-- The checked Assiotis–Najnudel densities for the actual unit-intensity
law supply the pair and triple repulsion in Assumption 1.1, at β = 1 as well. -/
theorem sineBeta_assumption11 {β : ℝ} {μ : Law} (hβ : 1 ≤ β)
    (hμ : SineBetaDLR.IsSineBeta β μ) (hcl : Closable μ) : Assumption11 μ := by
  obtain ⟨ρ, _, hpos, _, hV, hρ⟩ :=
    exists_sineBeta_unit_correlation_family β μ (zero_lt_one.trans_le hβ) hμ
  let s := 2 * Real.pi
  have hs : 0 < s := by dsimp [s]; positivity
  have hbox {a b x : ℝ} (hx : x ∈ Ioo a b) : |s * x| ≤ s * max |a| |b| := by
    rw [abs_mul, abs_of_pos hs]
    exact mul_le_mul_of_nonneg_left (abs_le_max_abs_of_mem_Ioo hx) hs.le
  apply assumption11_of_vandermonde_majorants hβ hcl (hρ 2 (by decide)) (hρ 3 (by decide))
  · intro a b _
    obtain ⟨C, hC, hbound⟩ := hV 2 (by decide) (s * max |a| |b|)
    refine ⟨s ^ 2 * C * s ^ β, by positivity, fun x hx y hy => ?_⟩
    have ht : tupleDilation s (pairTuple x y) = pairTuple (s * x) (s * y) := by
      ext i
      fin_cases i <;> rfl
    have hT : ∀ i, |pairTuple (s * x) (s * y) i| ≤ s * max |a| |b| := by
      intro i
      fin_cases i
      · exact hbox hx
      · exact hbox hy
    have H := hbound _ hT
    rw [SineBetaTailTriviality.pairProduct_fin_two] at H
    change ρ 2 (pairTuple (s * x) (s * y)) ≤ C * |s * x - s * y| ^ β at H
    change (((NNReal.mk s hs.le) ^ 2 *
      (ρ 2 (tupleDilation s (pairTuple x y))).toNNReal : ℝ≥0) : ℝ) ≤ _
    rw [ht, NNReal.coe_mul, NNReal.coe_pow, Real.coe_toNNReal _ (hpos _ _)]
    have He := mul_le_mul_of_nonneg_left H (show 0 ≤ s ^ 2 by positivity)
    rw [dilated_gap_rpow hs] at He
    exact He.trans_eq (by ring)
  · intro a b _
    obtain ⟨C, hC, hbound⟩ := hV 3 (by decide) (s * max |a| |b|)
    refine ⟨s ^ 3 * C * (s ^ β) ^ 3, by positivity, fun x hx y hy z hz => ?_⟩
    have ht : tupleDilation s (tripleTuple x y z) = tripleTuple (s * x) (s * y) (s * z) := by
      ext i
      fin_cases i <;> rfl
    have hT : ∀ i, |tripleTuple (s * x) (s * y) (s * z) i| ≤ s * max |a| |b| := by
      intro i
      fin_cases i
      · exact hbox hx
      · exact hbox hy
      · exact hbox hz
    have H := hbound _ hT
    rw [SineBetaTailTriviality.pairProduct_fin_three] at H
    change ρ 3 (tripleTuple (s * x) (s * y) (s * z)) ≤
      C * (|s * x - s * y| ^ β * |s * x - s * z| ^ β * |s * y - s * z| ^ β) at H
    change (((NNReal.mk s hs.le) ^ 3 *
      (ρ 3 (tupleDilation s (tripleTuple x y z))).toNNReal : ℝ≥0) : ℝ) ≤ _
    rw [ht, NNReal.coe_mul, NNReal.coe_pow, Real.coe_toNNReal _ (hpos _ _)]
    have He := mul_le_mul_of_nonneg_left H (show 0 ≤ s ^ 3 by positivity)
    simp_rw [dilated_gap_rpow hs] at He
    exact He.trans_eq (by ring)

private theorem sineBeta_sectorInputs {β : ℝ} {μ : Law} (hβ : 0 < β)
    (hμ : SineBetaDLR.IsSineBeta β μ) :
    Closable μ ∧ (β < 1 → Assumption13 μ) :=
  ⟨closable_of_canonicalDLR (hμ.canonicalDLR hβ) (hμ.unitIntensity hβ) (hμ.numberRigid hβ),
    assumption13_of_canonicalDLR (hμ.canonicalDLR hβ) (hμ.unitIntensity hβ) (hμ.numberRigid hβ)⟩

/-- The full capacity dichotomy of Theorem 1.5 for the actual Sineβ law. -/
theorem sineBeta_collision_capacity_dichotomy {β : ℝ} {μ : Law} (hβ : 0 < β)
    (hμ : SineBetaDLR.IsSineBeta β μ) :
    (capacity μ collision = 0 ↔ 1 ≤ β) ∧ (β < 1 → 0 < capacity μ collision) := by
  obtain ⟨hcl, h13⟩ := sineBeta_sectorInputs hβ hμ
  have hpos (hsub : β < 1) := collision_capacity_pos_of_assumption13 (h13 hsub)
  refine ⟨⟨fun h => ?_, fun hb => collision_capacity_eq_zero (sineBeta_assumption11 hb hμ hcl)⟩, hpos⟩
  by_contra hb
  exact (hpos (lt_of_not_ge hb)).ne' h

/-- All Sineβ-specific inputs and quasi-regularity are discharged.
Association and the two hitting implications remain explicit inputs. -/
theorem theorem15_of_diffusion_results
    (hAssoc : ∀ μ : Law, Closable μ → QuasiRegular μ → Nonempty (ProperlyAssociatedDiffusion μ))
    (hPolar : ∀ μ : Law, Closable μ → QuasiRegular μ → ∀ X : ProperlyAssociatedDiffusion μ,
      capacity μ collision = 0 → QuasiEverywhere μ (fun γ => hitProbability X collision γ = 0))
    (hHit : ∀ μ : Law, Closable μ → QuasiRegular μ → ∀ X : ProperlyAssociatedDiffusion μ,
      0 < capacity μ collision → 0 < mixedHitProbability X collision) : Theorem15 :=
  theorem15_of_sine_form_assumptions_and_association
    (fun _ _ hβ hs =>
      let hcl := (sineBeta_sectorInputs hβ hs).1
      ⟨hcl, quasiRegular_of_closable hcl⟩)
    (fun _ _ hb hs hcl => sineBeta_assumption11 hb hs hcl)
    (fun _ _ hβ hb hs => (sineBeta_sectorInputs hβ hs).2 hb)
    hAssoc hPolar hHit

                                                                         
                                                                          
theorem theorem15_of_one_associated_diffusion
    (hSelect : ∀ (β : ℝ) (μ : Law), 0 < β → SineBetaDLR.IsSineBeta β μ →
      ∃ X : ProperlyAssociatedDiffusion μ,
        (1 ≤ β → QuasiEverywhere μ (fun θ => hitProbability X collision θ = 0)) ∧
        (β < 1 → 0 < mixedHitProbability X collision)) : Theorem15 := by
  intro β μ hβ hμ
  have hcl := (sineBeta_sectorInputs hβ hμ).1
  obtain ⟨hCapZero, hCapPos⟩ := sineBeta_collision_capacity_dichotomy hβ hμ
  obtain ⟨X, hZero, hPos⟩ := hSelect β μ hβ hμ
  refine ⟨hcl, quasiRegular_of_closable hcl, ⟨X⟩, hCapZero, hCapPos, fun Y => ?_⟩
  have hMixed := mixedHitProbability_eq_of_same_form hcl X Y collision
  have hYPos (hsub : β < 1) : 0 < mixedHitProbability Y collision := hMixed ▸ hPos hsub
  refine ⟨⟨fun h => ?_, fun hsuper => ?_⟩, hYPos⟩
  · by_contra hb
    exact (hYPos (lt_of_not_ge hb)).ne' (mixedHitProbability_collision_eq_zero_of_qe Y h)
  · exact (QuasiEverywhere.and hcl (quasiEverywhere_hitProbability_eq_of_same_form hcl Y X collision)
      (hZero hsuper)).mono fun _ h => h.1.trans h.2

theorem theorem15_of_proper_association
    (hAssoc : ∀ μ : Law, Closable μ → QuasiRegular μ → Nonempty (ProperlyAssociatedDiffusion μ)) :
    Theorem15 :=
  theorem15_of_one_associated_diffusion fun β μ hβ hμ => by
    have hcl := (sineBeta_sectorInputs hβ hμ).1
    obtain ⟨hZero, hPos⟩ := sineBeta_collision_capacity_dichotomy hβ hμ
    obtain ⟨X⟩ := hAssoc μ hcl (quasiRegular_of_closable hcl)
    have hOpen := openEquilibriumIdentity_of_properAssociation hcl X
    exact ⟨X, (fun h => quasiEverywhere_collision_polar_of_open_equilibrium hcl X hOpen (hZero.mpr h)),
      (fun h => mixedHitProbability_collision_pos_of_open_bounds hcl X
        (openHittingBounds_of_equilibriumIdentity X hOpen) (hPos h))⟩

/-- Theorem 1.5 for the compatible moment and DLR configuration laws. -/
theorem theorem15 : Theorem15 :=
  theorem15_of_proper_association fun _ hcl _ => exists_properlyAssociatedDiffusion_of_closable hcl

                                                                     
                                                               
theorem sineBeta_subcritical_hit_one_of_irreducible
    {β : ℝ} {μ : Law} (hβ : 0 < β) (hsub : β < 1) (hμ : SineBetaDLR.IsSineBeta β μ)
    (hIrr : Irreducible μ) (X : ProperlyAssociatedDiffusion μ) :
    0 < capacity μ collision ∧ QuasiEverywhere μ (fun γ => hitProbability X collision γ = 1) := by
  obtain ⟨hcl, hCap, hHit⟩ := theorem14 μ ((sineBeta_sectorInputs hβ hμ).2 hsub)
  exact ⟨hCap, ((hHit (quasiRegular_of_closable hcl)).2 X).2 hIrr⟩

example (μ : Law) (hμ : SineBetaDLR.IsSineBeta 1 μ) :
    capacity μ collision = 0 ∧
      ∀ X : ProperlyAssociatedDiffusion μ,
        QuasiEverywhere μ (fun γ => hitProbability X collision γ = 0) := by
  obtain ⟨_, _, _, hCap, _, hHit⟩ := theorem15 1 μ zero_lt_one hμ
  exact ⟨hCap.mpr le_rfl, fun X => (hHit X).1.mpr le_rfl⟩

end
end CollisionNoncollision
