module

public import SineBetaMom.BrownianTiltPath
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

@[expose] public section

open Filter MeasureTheory MeasurableSpace ProbabilityTheory Set
open scoped ENNReal Topology

namespace SineBetaMom

/-- Continuous planar paths on the closed tilt horizon. -/
abbrev BrownianTiltPath (T : ℝ) := C(Icc (0 : ℝ) T, ℝ × ℝ)

/-- Take a function's continuous path when it has one, and the zero path on
the exceptional samples. -/
noncomputable def continuousBrownianTiltPathVersion {Ω : Type*} {T : ℝ}
    (f : Ω → Icc (0 : ℝ) T → ℝ × ℝ) (ω : Ω) : BrownianTiltPath T := by
  classical
  exact if h : Continuous (f ω) then ⟨f ω, h⟩ else 0

theorem coe_continuousBrownianTiltPathVersion {Ω : Type*} {T : ℝ}
    {f : Ω → Icc (0 : ℝ) T → ℝ × ℝ} {ω : Ω} (h : Continuous (f ω)) :
    ⇑(continuousBrownianTiltPathVersion f ω) = f ω := by
  classical
  simp [continuousBrownianTiltPathVersion, h]

theorem aemeasurable_brownianTiltPath_of_eval
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : ℝ}
    {f : Ω → BrownianTiltPath T}
    (hf : ∀ t, AEMeasurable (fun ω => f ω t) μ) :
    AEMeasurable f μ := by
  apply NullMeasurable.aemeasurable
  have h : @Measurable (NullMeasurableSpace Ω μ) (BrownianTiltPath T)
      NullMeasurableSpace.instMeasurableSpace _ f :=
    ContinuousMap.measurable_iff_eval.mpr fun t => (hf t).nullMeasurable.measurable'
  exact h

private theorem aemeasurable_brownianTiltPathVersion
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : ℝ}
    {f : Ω → Icc (0 : ℝ) T → ℝ × ℝ}
    (hCont : ∀ᵐ ω ∂μ, Continuous (f ω))
    (hf : ∀ t, AEMeasurable (fun ω => f ω t) μ) :
    AEMeasurable (continuousBrownianTiltPathVersion f) μ := by
  apply aemeasurable_brownianTiltPath_of_eval
  intro t
  apply (hf t).congr
  filter_upwards [hCont] with ω hω
  exact congrFun (coe_continuousBrownianTiltPathVersion hω).symm t

/-- Finite-dimensional laws determine probability laws of continuous planar
paths on the closed time interval. -/
theorem map_brownianTiltPath_eq_of_finite {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {T : ℝ}
    {F : Ω → BrownianTiltPath T} {G : Ω' → BrownianTiltPath T}
    (hF : AEMeasurable F μ) (hG : AEMeasurable G ν)
    (hFin : ∀ m (s : Fin m → Icc (0 : ℝ) T),
      μ.map (fun ω i => F ω (s i)) = ν.map (fun ω i => G ω (s i))) :
    μ.map F = ν.map G := by
  let I := Icc (0 : ℝ) T
  let E : BrownianTiltPath T → (I → ℝ × ℝ) := DFunLike.coe
  have hE : Measurable E := Measurable.of_eval ContinuousMap.measurable_eval
  have hComap : (inferInstance : MeasurableSpace (I → ℝ × ℝ)).comap E =
      (inferInstance : MeasurableSpace (BrownianTiltPath T)) := by
    calc
      _ = ⨆ t : I, (inferInstance : MeasurableSpace (ℝ × ℝ)).comap
          (fun p : BrownianTiltPath T => p t) := by
        change (MeasurableSpace.pi : MeasurableSpace (I → ℝ × ℝ)).comap E = _
        simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp,
          Function.comp_def, E]
      _ = _ := ContinuousMap.measurableSpace_eq_iSup_comap_eval.symm
  have hEF : AEMeasurable (E ∘ F) μ := hE.comp_aemeasurable hF
  have hEG : AEMeasurable (E ∘ G) ν := hE.comp_aemeasurable hG
  have hAll : μ.map (E ∘ F) = ν.map (E ∘ G) := by
    let : IsProbabilityMeasure (μ.map (E ∘ F)) :=
      (Measure.isProbabilityMeasure_map_iff hEF).mpr inferInstance
    let : IsProbabilityMeasure (ν.map (E ∘ G)) :=
      (Measure.isProbabilityMeasure_map_iff hEG).mpr inferInstance
    refine ext_of_generate_finite (measurableCylinders (fun _ : I => ℝ × ℝ))
      (generateFrom_measurableCylinders).symm isPiSystem_measurableCylinders ?_ (by simp)
    intro S hS
    obtain ⟨J, U, hU, rfl⟩ := (mem_measurableCylinders S).mp hS
    let s : Fin J.card → I := fun j => (J.equivFin.symm j : J)
    let R : (Fin J.card → ℝ × ℝ) → (J → ℝ × ℝ) := fun p j => p (J.equivFin j)
    have hR : Measurable R := Measurable.of_eval fun j => measurable_pi_apply (J.equivFin j)
    let EFin : BrownianTiltPath T → (Fin J.card → ℝ × ℝ) := fun p i => p (s i)
    have hEFin : Measurable EFin := Measurable.of_eval fun i => ContinuousMap.measurable_eval (s i)
    have hFF : AEMeasurable (EFin ∘ F) μ := hEFin.comp_aemeasurable hF
    have hGG : AEMeasurable (EFin ∘ G) ν := hEFin.comp_aemeasurable hG
    have hCon := congrArg (Measure.map R) (hFin J.card s)
    change (μ.map (EFin ∘ F)).map R = (ν.map (EFin ∘ G)).map R at hCon
    rw [hR.aemeasurable.map_map_of_aemeasurable hFF,
      hR.aemeasurable.map_map_of_aemeasurable hGG] at hCon
    have hL := congrArg (fun m : Measure (J → ℝ × ℝ) => m U) hCon
    change (μ.map (R ∘ (EFin ∘ F))) U = (ν.map (R ∘ (EFin ∘ G))) U at hL
    rw [Measure.map_apply_of_aemeasurable (hR.comp_aemeasurable hFF) hU,
      Measure.map_apply_of_aemeasurable (hR.comp_aemeasurable hGG) hU] at hL
    have hCylinderF : (R ∘ (EFin ∘ F)) ⁻¹' U = (E ∘ F) ⁻¹' cylinder J U := by
      ext ω
      change R (EFin (F ω)) ∈ U ↔ Finset.restrict J (E (F ω)) ∈ U
      simp only [R, EFin, E, Finset.restrict_def, s, Equiv.symm_apply_apply]
    have hCylinderG : (R ∘ (EFin ∘ G)) ⁻¹' U = (E ∘ G) ⁻¹' cylinder J U := by
      ext ω
      change R (EFin (G ω)) ∈ U ↔ Finset.restrict J (E (G ω)) ∈ U
      simp only [R, EFin, E, Finset.restrict_def, s, Equiv.symm_apply_apply]
    rw [hCylinderF, hCylinderG] at hL
    rwa [Measure.map_apply_of_aemeasurable hEF (hU.cylinder J),
      Measure.map_apply_of_aemeasurable hEG (hU.cylinder J)]
  refine Measure.ext fun S hS => ?_
  have hPre : @MeasurableSet _ ((inferInstance : MeasurableSpace (I → ℝ × ℝ)).comap E) S := by
    rwa [hComap]
  obtain ⟨U, hU, rfl⟩ := hPre
  rw [← Measure.map_apply hE hU, ← Measure.map_apply hE hU,
    hE.aemeasurable.map_map_of_aemeasurable hF, hE.aemeasurable.map_map_of_aemeasurable hG, hAll]

/-- The tilt-limit recentered driver has the original planar Brownian law
as a continuous random path on the entire closed horizon. -/
theorem hasLaw_recenteredBrownianUniformTilt_path {P : PhaseModel}
    [IsProbabilityMeasure P.law] (hP : IsBrownianNoise P)
    {T C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C) {θ : ℝ → P.Sample → ℝ × ℝ}
    (hθ : ∀ t ∈ Icc 0 T, @Measurable P.Sample (ℝ × ℝ) (noisePast P t) _ (θ t))
    (hCont : ∀ᵐ ω ∂P.law, ContinuousOn (fun t => θ t ω) (Icc 0 T))
    (hBound : ∀ t ∈ Icc 0 T, ∀ᵐ ω ∂P.law, (θ t ω).1^2 + (θ t ω).2^2 ≤ C)
    {D : P.Sample → ℝ} (hD : Measurable D) (hDPos : 0 ≤ᵐ[P.law] D)
    (hDen : TendstoInMeasure P.law (brownianUniformPredictableTiltRealDensity P T θ) atTop D) :
    HasLaw (continuousBrownianTiltPathVersion (T := T)
      (fun ω t => P.noise t ω - ∫ u in 0..(t : ℝ), θ u ω))
      (P.law.map (continuousBrownianTiltPathVersion (fun ω t => P.noise t ω)))
      (P.law.withDensity (fun ω => ENNReal.ofReal (D ω))) := by
  let μ := P.law.withDensity (fun ω => ENNReal.ofReal (D ω))
  let X (ω : P.Sample) (t : Icc (0 : ℝ) T) :=
    P.noise t ω - ∫ u in 0..(t : ℝ), θ u ω
  let Y (ω : P.Sample) (t : Icc (0 : ℝ) T) := P.noise t ω
  have hAbs : μ ≪ P.law := withDensity_absolutelyContinuous _ _
  have hXCont : ∀ᵐ ω ∂μ, Continuous (X ω) := (by
    filter_upwards [hP.2.1, hCont] with ω hω hθω
    exact (hω.1.comp continuous_subtype_val).sub (continuousOn_intervalPrimitive_zero hT hθω).domRestrict
    : ∀ᵐ ω ∂P.law, Continuous (X ω)).filter_mono hAbs.ae_le
  have hYCont : ∀ᵐ ω ∂P.law, Continuous (Y ω) := by
    filter_upwards [hP.2.1] with ω hω using hω.1.comp continuous_subtype_val
  have hFin (m : ℕ) (s : Fin m → Icc (0 : ℝ) T) :
      HasLaw (fun ω i => X ω (s i)) (P.law.map (fun ω i => Y ω (s i))) μ :=
    hasLaw_recenteredBrownianUniformTilt_finite hP hT hC hθ hCont hBound hD hDPos hDen
      (fun i => (s i).property)
  let : IsProbabilityMeasure μ :=
    isProbabilityMeasure_brownianUniformPredictableTilt_limit hP hT hC hθ hBound hD hDPos hDen
  have hXMeas (t : Icc (0 : ℝ) T) : AEMeasurable (fun ω => X ω t) μ :=
    (measurable_pi_apply (0 : Fin 1)).comp_aemeasurable (hFin 1 (fun _ => t)).aemeasurable
  have hF := aemeasurable_brownianTiltPathVersion hXCont hXMeas
  have hG := aemeasurable_brownianTiltPathVersion hYCont (fun t => (hP.1 t).aemeasurable)
  refine ⟨hF, map_brownianTiltPath_eq_of_finite hF hG ?_⟩
  intro m s
  have hFX : (fun ω i => (continuousBrownianTiltPathVersion X ω) (s i)) =ᵐ[μ] (fun ω i => X ω (s i)) := by
    filter_upwards [hXCont] with ω hω
    rw [coe_continuousBrownianTiltPathVersion hω]
  have hGY : (fun ω i => (continuousBrownianTiltPathVersion Y ω) (s i)) =ᵐ[P.law] (fun ω i => Y ω (s i)) := by
    filter_upwards [hYCont] with ω hω
    rw [coe_continuousBrownianTiltPathVersion hω]
  rw [Measure.map_congr hFX, Measure.map_congr hGY]
  exact (hFin m s).map_eq

end SineBetaMom

end
