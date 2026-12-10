module

public import CollisionNoncollision.SeparatingCore
public import CollisionNoncollision.CoreCalculus
public import CollisionNoncollision.CoreEnergyHilbert
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.PiSystem
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Density of the original finite-energy smooth core in configuration L².
Zero sets form a generating π-system and their indicators are L² limits
of smooth compositions of actual core functions. -/

@[expose] public section

namespace CollisionNoncollision

open MeasureTheory Set Filter Function
open scoped Classical ContDiff ENNReal NNReal Topology RealInnerProductSpace

noncomputable section

abbrev ConfigurationL2 (μ : Law) := Lp ℝ 2 (μ : Measure Configuration)

abbrev coreRepresentativeToL2 {μ : Law} (f : Core μ) : ConfigurationL2 μ :=
  coreToL2 μ (EnergyCore.ofCore f)

def coreL2Set (μ : Law) : Set (ConfigurationL2 μ) := range (coreRepresentativeToL2 (μ := μ))

def coreL2Submodule (μ : Law) : Submodule ℝ (ConfigurationL2 μ) where
  carrier := coreL2Set μ
  zero_mem' := by
    refine ⟨⟨0, isCore_zero μ⟩, ?_⟩
    simp [coreRepresentativeToL2, coreToL2, EnergyCore.ofCore]
  add_mem' := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    exact ⟨⟨f.val + g.val, f.property.add g.property⟩,
      f.property.2.1.toLp_add g.property.2.1⟩
  smul_mem' := by
    rintro c _ ⟨f, rfl⟩
    exact ⟨⟨c • f.val, f.property.smul c⟩, f.property.2.1.toLp_const_smul c⟩

private def coreZeroEvents (μ : Law) : Set (Set Configuration) :=
  {A | ∃ f : Core μ, A = {θ | f.val θ = 0}}

private theorem measurableSet_coreZeroEvent {μ : Law} {A : Set Configuration}
    (hA : A ∈ coreZeroEvents μ) : MeasurableSet A := by
  obtain ⟨f, rfl⟩ := hA
  exact measurableSet_eq_fun (measurable_of_isLocal f.property.1.1) measurable_const

private theorem coreZeroEvents_isPiSystem (μ : Law) : IsPiSystem (coreZeroEvents μ) := by
  rintro A ⟨f, rfl⟩ B ⟨g, rfl⟩ _
  refine ⟨⟨f.val * f.val + g.val * g.val,
    (f.property.mul f.property).add (g.property.mul g.property)⟩, ?_⟩
  ext θ
  simp only [mem_inter_iff, mem_ofPred_eq, Pi.add_apply, Pi.mul_apply]
  constructor
  · rintro ⟨hf, hg⟩
    simp [hf, hg]
  · intro h
    constructor <;> nlinarith [sq_nonneg (f.val θ), sq_nonneg (g.val θ)]

private theorem measurableSpace_eq_generate_coreZeroEvents (μ : Law) :
    (inferInstance : MeasurableSpace Configuration) = MeasurableSpace.generateFrom (coreZeroEvents μ) := by
  have hle : MeasurableSpace.generateFrom (coreZeroEvents μ) ≤
      (inferInstance : MeasurableSpace Configuration) :=
    MeasurableSpace.generateFrom_le fun _ hA => measurableSet_coreZeroEvent hA
  have hcore (f : Core μ) :
      @Measurable Configuration ℝ (MeasurableSpace.generateFrom (coreZeroEvents μ)) inferInstance f.val := by
    apply measurable_of_Iic
    intro a
    obtain ⟨M, _, hM⟩ := exists_smoothTransition_deriv_bound
    let F : Core μ := ⟨Real.smoothTransition ∘ (f.val - fun _ => a),
      (f.property.sub (isCore_const μ a)).comp Real.smoothTransition.contDiff hM⟩
    have he : f.val ⁻¹' Iic a = {θ | F.val θ = 0} := by
      ext θ
      simp [F, Real.smoothTransition.zero_iff_nonpos]
    rw [he]
    exact MeasurableSpace.measurableSet_generateFrom ⟨F, rfl⟩
  obtain ⟨g, hg, hsep⟩ := exists_countable_continuous_core_separating μ
  have hge : MeasurableSpace.comap (fun θ n => (g n).val θ) inferInstance ≤
      MeasurableSpace.generateFrom (coreZeroEvents μ) := by
    let : MeasurableSpace Configuration := MeasurableSpace.generateFrom (coreZeroEvents μ)
    have hm : Measurable (fun θ n => (g n).val θ) := measurable_pi_iff.mpr fun n => hcore (g n)
    exact hm.comap_le
  rw [core_coordinates_comap_eq g hg hsep] at hge
  exact le_antisymm hge hle

private def zeroDetector (n : ℕ) : ContDiffBump (0 : ℝ) where
  rIn := 1 / ((n : ℝ) + 1)
  rOut := 2 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := (div_lt_div_iff_of_pos_right (by positivity)).mpr (by norm_num)

private theorem zeroDetector_tendsto (t : ℝ) :
    Tendsto (fun n => zeroDetector n t) atTop (𝓝 (if t = 0 then 1 else 0)) := by
  by_cases ht : t = 0
  · subst t
    have hz (n : ℕ) : zeroDetector n 0 = 1 := by
      apply (zeroDetector n).one_of_mem_closedBall
      simp only [Metric.mem_closedBall, dist_self]
      exact (zeroDetector n).rIn_pos.le
    simpa only [hz, ite_true] using tendsto_const_nhds
  · simp only [ht, ite_false]
    have hp : 0 < |t| := abs_pos.mpr ht
    have hg : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    apply tendsto_const_nhds.congr'
    filter_upwards [hg.eventually (eventually_ge_atTop (2 / |t|))] with n hn
    symm
    apply (zeroDetector n).zero_of_le_dist
    change 2 / ((n : ℝ) + 1) ≤ dist t 0
    rw [Real.dist_eq, sub_zero]
    apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
    have hh := (div_le_iff₀ hp).mp hn
    nlinarith

private theorem compact_derivative_bound {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    ∃ M : ℝ, ∀ t, |deriv ψ t| ≤ M := by
  have hd : Continuous (deriv ψ) := hψ.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := hc.deriv.isCompact.exists_bound_of_continuousOn hd.continuousOn
  refine ⟨max C 0, fun t => ?_⟩
  by_cases ht : t ∈ tsupport (deriv ψ)
  · exact (hC t ht).trans (le_max_left _ _)
  · have he : deriv ψ t = 0 := notMem_support.mp (fun h => ht (subset_tsupport _ h))
    simp [he]

private def zeroDetectorCore {μ : Law} (f : Core μ) (n : ℕ) : Core μ :=
  ⟨zeroDetector n ∘ f.val, f.property.comp (zeroDetector n).contDiff
    (compact_derivative_bound (zeroDetector n).contDiff (zeroDetector n).hasCompactSupport).choose_spec⟩

private theorem zeroIndicator_mem_core_closure {μ : Law} (f : Core μ) :
    let A := {θ | f.val θ = 0}
    indicatorConstLp 2 (measurableSet_coreZeroEvent (μ := μ) (A := A) ⟨f, rfl⟩)
      (measure_ne_top _ _) (1 : ℝ) ∈ closure (coreL2Set μ) := by
  let A := {θ | f.val θ = 0}
  have hA : MeasurableSet A := measurableSet_coreZeroEvent ⟨f, rfl⟩
  let V : Configuration → ℝ := A.indicator (fun _ => 1)
  have hV : MemLp V 2 (μ : Measure Configuration) := (memLp_const (1 : ℝ)).indicator hA.nullMeasurableSet
  let F (n : ℕ) := (zeroDetectorCore f n).val
  have hBound (n : ℕ) (θ : Configuration) : |F n θ - V θ| ≤ 1 := by
    have h1 : 0 ≤ F n θ := (zeroDetector n).nonneg
    have h2 : F n θ ≤ 1 := (zeroDetector n).le_one
    have h3 : 0 ≤ V θ ∧ V θ ≤ 1 := by
      by_cases hθ : θ ∈ A <;> simp [V, hθ]
    rw [abs_le]
    constructor <;> linarith [h3.1, h3.2]
  have hSq : Tendsto (fun n => ∫ θ, (F n θ - V θ) ^ 2 ∂(μ : Measure Configuration)) atTop (𝓝 0) := by
    have hd := tendsto_integral_of_dominated_convergence (μ := (μ : Measure Configuration))
      (bound := fun _ => (1 : ℝ)) (f := fun _ => (0 : ℝ))
      (fun n => (((zeroDetectorCore f n).property.2.1.aestronglyMeasurable.sub
        hV.aestronglyMeasurable).pow 2)) (integrable_const (1 : ℝ))
      (fun n => Eventually.of_forall fun θ => ?_) (Eventually.of_forall fun θ => ?_)
    · simpa using hd
    · change |(F n θ - V θ) ^ 2| ≤ 1
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith [(abs_le.mp (hBound n θ)).1, (abs_le.mp (hBound n θ)).2]
    · have ht := zeroDetector_tendsto (f.val θ)
      change Tendsto (fun n => (F n θ - V θ) ^ 2) atTop (𝓝 (0 : ℝ))
      have he : (if f.val θ = 0 then (1 : ℝ) else 0) = V θ := by simp [V, A, Set.indicator_apply]
      have ht' : Tendsto (fun n => F n θ) atTop (𝓝 (V θ)) := by
        simpa only [he, F, zeroDetectorCore, Function.comp_apply] using ht
      simpa only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
        (ht'.sub (tendsto_const_nhds (x := V θ))).pow 2
  have hNormSq (n : ℕ) : ‖coreRepresentativeToL2 (zeroDetectorCore f n) - hV.toLp V‖ ^ 2 =
      ∫ θ, (F n θ - V θ) ^ 2 ∂(μ : Measure Configuration) := by
    change ‖(zeroDetectorCore f n).property.2.1.toLp (F n) - hV.toLp V‖ ^ 2 = _
    rw [← real_inner_self_eq_norm_sq, ← MemLp.toLp_sub, inner_toLp_eq_integral_mul]
    congr 1
    funext θ
    simp only [Pi.sub_apply, pow_two]
  have hT : Tendsto (fun n => coreRepresentativeToL2 (zeroDetectorCore f n)) atTop (𝓝 (hV.toLp V)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hSq
    simp_rw [← hNormSq] at hs
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero, dist_eq_norm] using hs
  have hmem : hV.toLp V ∈ closure (coreL2Set μ) :=
    mem_closure_of_tendsto hT (Eventually.of_forall fun n => mem_range_self (zeroDetectorCore f n))
  exact hmem

/-- The original smooth finite-energy core itself is dense in L² for every
reference probability law. No closability or intensity premise is needed. -/
theorem coreL2Set_dense (μ : Law) : Dense (coreL2Set μ) := by
  let C := (coreL2Submodule μ).topologicalClosure
  have hClosed : IsClosed (C : Set (ConfigurationL2 μ)) :=
    (coreL2Submodule μ).isClosed_topologicalClosure
  let : CompleteSpace C := hClosed.completeSpace_coe
  have hOrth : Cᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro f hf
    have hfInt : Integrable f (μ : Measure Configuration) := (Lp.memLp f).integrable (by norm_num)
    have hBasic : ∀ A ∈ coreZeroEvents μ, ∫ θ in A, f θ ∂(μ : Measure Configuration) = 0 := by
      rintro _ ⟨u, rfl⟩
      have hA : MeasurableSet {θ | u.val θ = 0} := measurableSet_coreZeroEvent ⟨u, rfl⟩
      have hMem : indicatorConstLp 2 hA (measure_ne_top _ _) (1 : ℝ) ∈ C := by
        change _ ∈ closure (coreL2Set μ)
        exact zeroIndicator_mem_core_closure u
      have hInner := (C.mem_orthogonal f).mp hf _ hMem
      rwa [L2.inner_indicatorConstLp_one] at hInner
    have hUniv : ∫ θ, f θ ∂(μ : Measure Configuration) = 0 := by
      have h := hBasic univ ⟨⟨0, isCore_zero μ⟩, by ext θ; simp⟩
      simpa using h
    have hAll : ∀ A, MeasurableSet A → ∫ θ in A, f θ ∂(μ : Measure Configuration) = 0 := by
      refine MeasurableSpace.induction_on_inter
        (m := (inferInstance : MeasurableSpace Configuration))
        (C := fun A _ => ∫ θ in A, f θ ∂(μ : Measure Configuration) = 0)
        (measurableSpace_eq_generate_coreZeroEvents μ) (coreZeroEvents_isPiSystem μ)
        ?_ ?_ ?_ ?_
      · simp
      · exact hBasic
      · intro A hA hZero
        have h := integral_add_compl hA hfInt
        rw [hZero, zero_add, hUniv] at h
        exact h
      · intro A hDisjoint hA hZero
        rw [integral_iUnion hA hDisjoint hfInt.integrableOn]
        simp only [hZero, tsum_zero]
    have hZero := hfInt.ae_eq_zero_of_forall_setIntegral_eq_zero (fun A hA _ => hAll A hA)
    apply Lp.ext
    exact hZero.trans (Lp.coeFn_zero _ _ _).symm
  have hTop : C = ⊤ := (C.orthogonal_eq_bot_iff).mp hOrth
  apply dense_iff_closure_eq.mpr
  have he := congrArg (fun K : Submodule ℝ (ConfigurationL2 μ) => (K : Set (ConfigurationL2 μ))) hTop
  change closure (coreL2Set μ) = univ at he
  exact he

/-- In particular the linear span is dense, with the same actual core. -/
theorem coreL2_span_dense (μ : Law) :
    Dense (Submodule.span ℝ (coreL2Set μ) : Set (ConfigurationL2 μ)) :=
  (coreL2Set_dense μ).mono Submodule.subset_span

/-- Sequential approximation by actual core representatives, with no
energy-Cauchy conclusion imposed on an arbitrary L² class. -/
theorem exists_core_L2_approximation (μ : Law) (f : ConfigurationL2 μ) :
    ∃ u : ℕ → Core μ, Tendsto (fun n => coreRepresentativeToL2 (u n)) atTop (𝓝 f) := by
  obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp (coreL2Set_dense μ f)
  choose v hv using hu
  refine ⟨v, ?_⟩
  convert ht using 1
  funext n
  exact hv n

end
end CollisionNoncollision

end
