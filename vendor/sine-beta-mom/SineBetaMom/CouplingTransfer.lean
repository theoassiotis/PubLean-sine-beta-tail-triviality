module

public import SineBetaMom.SpatialLimit
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Metrizable.ContinuousMap

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped MeasureTheory Topology

namespace SineBetaMom

theorem map_compProd_comap {A B W : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace W]
    {ν : Measure A} [SFinite ν] {Z : A → B} (hZ : Measurable Z)
    (κ : Kernel B W) [IsSFiniteKernel κ] :
    (ν ⊗ₘ κ.comap Z hZ).map (fun x => (Z x.1, x.2)) = (ν.map Z) ⊗ₘ κ := by
  ext s hs
  have hF : Measurable (fun x : A × W => (Z x.1, x.2)) :=
    (hZ.comp measurable_fst).prodMk measurable_snd
  rw [Measure.map_apply hF hs, Measure.compProd_apply (hF hs), Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hZ]
  rfl

/-- A standard-Borel reference space can be coupled to an arbitrary target
space by matching a measurable observation having the same law. -/
theorem exists_observationCoupling {A B W : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace W] [MeasurableEq B]
    [StandardBorelSpace W] [Nonempty W]
    (μ : Measure A) [SFinite μ] (ν : Measure W) [IsFiniteMeasure ν]
    {Z : A → B} {X : W → B} (hZ : Measurable Z) (hX : Measurable X)
    (hLaw : μ.map Z = ν.map X) :
    ∃ ρ : Measure (A × W), MeasurePreserving Prod.fst ρ μ ∧
      MeasurePreserving Prod.snd ρ ν ∧ ∀ᵐ p ∂ρ, Z p.1 = X p.2 := by
  let κ := condDistrib (id : W → W) X ν
  let ρ := μ ⊗ₘ κ.comap Z hZ
  let F (p : A × W) := (Z p.1, p.2)
  have hF : Measurable F := (hZ.comp measurable_fst).prodMk measurable_snd
  have hJoint : ρ.map F = ν.map (fun w => (X w, w)) := by
    rw [show ρ.map F = _ from map_compProd_comap hZ κ, hLaw]
    exact compProd_map_condDistrib hX.aemeasurable measurable_id.aemeasurable
  have hTarget : MeasurePreserving Prod.fst ρ μ :=
    ⟨measurable_fst, Measure.fst_compProd _ _⟩
  have hRef : MeasurePreserving Prod.snd ρ ν := by
    refine ⟨measurable_snd, ?_⟩
    calc
      _ = (ρ.map F).map Prod.snd := (Measure.map_map measurable_snd hF).symm
      _ = _ := by
        have hPair : Measurable (fun w => (X w, w)) := hX.prodMk measurable_id
        rw [hJoint, Measure.map_map measurable_snd hPair]
        exact Measure.map_id
  refine ⟨ρ, hTarget, hRef, ?_⟩
  have hE : MeasurableSet {z : B × W | z.1 = X z.2} :=
    measurableSet_eq_fun measurable_fst (hX.comp measurable_snd)
  have hEq : ∀ᵐ z ∂ν.map (fun w => (X w, w)), z.1 = X z.2 :=
    (ae_map_iff (hX.prodMk measurable_id).aemeasurable hE).mpr
      (Eventually.of_forall fun _ => rfl)
  rw [← hJoint] at hEq
  exact (ae_map_iff hF.aemeasurable hE).mp hEq

/-- A locally uniform limit is a random element of the compact-open function space
after choosing its continuous version on a measurable set of full measure. -/
theorem exists_measurable_continuousMap_version {A : Type*} [MeasurableSpace A]
    {ν : Measure A} {f : A → ℂ → ℂ} (hf : Measurable (Function.uncurry f))
    (hc : ∀ᵐ a ∂ν, Continuous (f a)) :
    ∃ F : A → C(ℂ, ℂ), Measurable F ∧ ∀ᵐ a ∂ν, (F a : ℂ → ℂ) = f a := by
  obtain ⟨s, hν, hs, hsub⟩ := hc.exists_measurable_mem
  classical
  let F (a : A) : C(ℂ, ℂ) := if ha : a ∈ s then ⟨f a, hsub a ha⟩ else 0
  refine ⟨F, ContinuousMap.measurable_iff_eval.mpr fun z => ?_, ?_⟩
  · have he : (fun a => F a z) = s.piecewise (fun a => f a z) (fun _ => 0) := by
      funext a
      by_cases ha : a ∈ s <;> simp [F, ha]
    rw [he]
    exact (hf.comp measurable_prodMk_right).piecewise hs measurable_const
  · filter_upwards [hν] with a ha
    simp [F, ha]

/-- The finite centred secular function as a compact-open random element. -/
noncomputable def centredQContinuous (N : ℕ) (θ : Angles N) : C(ℂ, ℂ) where
  toFun := centredQ θ
  continuous_toFun := by unfold centredQ scaledQ q; fun_prop

@[fun_prop]
theorem measurable_centredQContinuous (N : ℕ) : Measurable (centredQContinuous N) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro z
  change Measurable (fun θ : Angles N => centredQ θ z)
  unfold centredQ scaledQ q unitPoint
  fun_prop

/-- The convergence event is measurable in the joint law of the limiting function
and the sequence of finite angle configurations. -/
theorem measurableSet_centredQLocallyUniform :
    MeasurableSet {x : C(ℂ, ℂ) × ((N : ℕ) → Angles N) |
      TendstoLocallyUniformly (fun N : ℕ => centredQ (x.2 N)) x.1 atTop} := by
  simp_rw [← show ∀ x : C(ℂ, ℂ) × ((N : ℕ) → Angles N),
    Tendsto (fun N : ℕ => centredQContinuous N (x.2 N)) atTop (𝓝 x.1) ↔
      TendstoLocallyUniformly (fun N : ℕ => centredQ (x.2 N)) x.1 atTop from
    fun x => ContinuousMap.tendsto_iff_tendstoLocallyUniformly]
  exact measurableSet_tendsto_fun (fun N => (measurable_centredQContinuous N).comp
    ((measurable_pi_apply N).comp measurable_snd)) measurable_fst

/-- A reference Jacobi coupling can be transported to a prescribed phase realization
once its compact-open limiting law agrees with the law of the phase's product. -/
theorem jacobiZetaCoupling_of_limitLaw {A : Type} [MeasurableSpace A] (μ : Measure A)
    [IsProbabilityMeasure μ] {β δ : ℝ} {P : PhaseModel} {ζ : P.Sample → ℂ → ℂ}
    [IsProbabilityMeasure P.law] {X : A → C(ℂ, ℂ)} (hX : Measurable X)
    {Z : P.Sample → C(ℂ, ℂ)} (hZ : Measurable Z)
    (hZeq : ∀ᵐ ω ∂P.law, (Z ω : ℂ → ℂ) = ζ ω)
    (hLaw : P.law.map Z = μ.map X)
    (θ : (N : ℕ) → A → Angles N)
    (hθ : ∀ N, 0 < N → MeasurePreserving (θ N) μ (jacobiLaw β δ N))
    (hlim : ∀ᵐ a ∂μ, TendstoLocallyUniformly (fun N : ℕ => centredQ (θ N a)) (X a) atTop) :
    Nonempty (JacobiZetaCoupling β δ P ζ) := by
  let Y (a : A) (N : ℕ) := θ N a
  have hY : Measurable Y := by
    apply Measurable.of_eval
    intro N
    cases N with
    | zero => exact measurable_of_subsingleton_codomain _
    | succ N => exact (hθ _ (Nat.succ_pos N)).measurable
  let κ := condDistrib Y X μ
  let ν := P.law ⊗ₘ κ.comap Z hZ
  let F (x : P.Sample × ((N : ℕ) → Angles N)) := (Z x.1, x.2)
  have hF : Measurable F := (hZ.comp measurable_fst).prodMk measurable_snd
  have hJoint : ν.map F = μ.map (fun a => (X a, Y a)) := by
    rw [show ν.map F = _ from map_compProd_comap hZ κ, hLaw,
      compProd_map_condDistrib hX.aemeasurable hY.aemeasurable]
  have hPhase : MeasurePreserving Prod.fst ν P.law :=
    ⟨measurable_fst, Measure.fst_compProd _ _⟩
  refine ⟨{
    Sample := P.Sample × ((N : ℕ) → Angles N)
    space := inferInstance
    law := ν
    phaseSample := Prod.fst
    phaseLaw := hPhase
    angles := fun N x => x.2 N
    finiteLaw := ?_
    locallyUniform := ?_ }⟩
  · intro N hN
    have hEval : Measurable (fun x : C(ℂ, ℂ) × ((N : ℕ) → Angles N) => x.2 N) :=
      (measurable_pi_apply N).comp measurable_snd
    refine ⟨hEval.comp hF, ?_⟩
    rw [← show (ν.map F).map (fun x => x.2 N) = ν.map (fun x => x.2 N) from
      Measure.map_map hEval hF, hJoint, Measure.map_map hEval (hX.prodMk hY)]
    exact (hθ N hN).map_eq
  · have hGood := (ae_map_iff (hX.prodMk hY).aemeasurable measurableSet_centredQLocallyUniform).mpr hlim
    rw [← hJoint] at hGood
    have hL := (ae_map_iff hF.aemeasurable measurableSet_centredQLocallyUniform).mp hGood
    filter_upwards [hL, hPhase.quasiMeasurePreserving.ae hZeq] with x hx hxe
    simpa only [F, hxe] using hx

end SineBetaMom

end
