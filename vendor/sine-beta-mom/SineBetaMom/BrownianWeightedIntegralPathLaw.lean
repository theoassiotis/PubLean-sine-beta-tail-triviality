module

public import SineBetaMom.BrownianWeightedIntegralEvaluations
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

open Filter MeasureTheory MeasurableSpace ProbabilityTheory Set
open scoped NNReal Topology

namespace SineBetaMom

private theorem jointPathLaw_eq_of_finite {D : Type*} [MeasurableSpace D]
    {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    {μ : Measure α} {ν : Measure γ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F : α → D × OneSidedRealPath} {G : γ → D × OneSidedRealPath}
    (hF : Measurable F) (hG : Measurable G)
    (hf : ∀ n (t : Fin (n+1) → ℝ≥0), Monotone t → t 0 = 0 →
      μ.map (fun p => ((F p).1, fun i => (F p).2 (t i))) =
        ν.map (fun p => ((G p).1, fun i => (G p).2 (t i)))) :
    μ.map F = ν.map G := by
  let E : D × OneSidedRealPath → D × (ℝ≥0 → ℝ) := Prod.map id DFunLike.coe
  have hE : Measurable E := measurable_fst.prodMk (Measurable.of_eval fun u =>
    (ContinuousMap.measurable_eval u).comp measurable_snd)
  have hComap : (inferInstance : MeasurableSpace (D × (ℝ≥0 → ℝ))).comap E = (inferInstance : MeasurableSpace (D × OneSidedRealPath)) := by
    change ((inferInstance : MeasurableSpace D).prod
      (inferInstance : MeasurableSpace (ℝ≥0 → ℝ))).comap (Prod.map id DFunLike.coe) =
      (inferInstance : MeasurableSpace D).prod (inferInstance : MeasurableSpace OneSidedRealPath)
    rw [MeasurableSpace.comap_prodMap, MeasurableSpace.comap_id]
    congr 1
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp,
      Function.comp_def]
  have hAll : μ.map (E ∘ F) = ν.map (E ∘ G) := by
    let C : Set (Set D) := {s | MeasurableSet s}
    let A := measurableCylinders (fun _ : ℝ≥0 => ℝ)
    have hGen : generateFrom (image2 (· ×ˢ ·) C A) =
        (inferInstance : MeasurableSpace (D × (ℝ≥0 → ℝ))) :=
      generateFrom_eq_prod generateFrom_measurableSet generateFrom_measurableCylinders
        isCountablySpanning_measurableSet
        ⟨fun _ => univ, fun _ => univ_mem_measurableCylinders _, Set.iUnion_const _⟩
    let : IsProbabilityMeasure (μ.map (E ∘ F)) :=
      (Measure.isProbabilityMeasure_map_iff (hE.comp hF).aemeasurable).2 inferInstance
    let : IsProbabilityMeasure (ν.map (E ∘ G)) :=
      (Measure.isProbabilityMeasure_map_iff (hE.comp hG).aemeasurable).2 inferInstance
    refine ext_of_generate_finite _ hGen.symm (isPiSystem_measurableSet.prod
      isPiSystem_measurableCylinders) ?_ (by simp)
    rintro _ ⟨S, hS, T, hT, rfl⟩
    obtain ⟨s, U, hU, rfl⟩ := (mem_measurableCylinders T).mp hT
    let u : Fin (s.card+1) → ℝ≥0 := Fin.cons 0 (fun j => ((s.equivFin.symm j : s) : ℝ≥0))
    let σ := Tuple.sort u
    let t := u ∘ σ
    have ht : Monotone t := Tuple.monotone_sort u
    have ht0 : t 0 = 0 := by
      apply le_antisymm _ zero_le
      have h := ht (Fin.zero_le (σ.symm 0))
      simpa [t, u] using h
    let P (z : D × (Fin (s.card+1) → ℝ)) :=
      (z.1, fun i : s => z.2 (σ.symm (s.equivFin i).succ))
    let πs (z : D × (ℝ≥0 → ℝ)) := (z.1, fun i : s => z.2 i.val)
    have hP : Measurable P := measurable_fst.prodMk (Measurable.of_eval fun i =>
      (measurable_pi_apply (σ.symm (s.equivFin i).succ)).comp measurable_snd)
    have hπs : Measurable πs := measurable_fst.prodMk (Measurable.of_eval fun i =>
      (measurable_pi_apply i.val).comp measurable_snd)
    have hFin : Measurable (fun z : D × OneSidedRealPath => (z.1, fun i => z.2 (t i))) :=
      measurable_fst.prodMk (Measurable.of_eval fun i =>
        (ContinuousMap.measurable_eval (t i)).comp measurable_snd)
    have hL := congrArg (Measure.map P) (hf s.card t ht ht0)
    have hFF : Measurable (fun p => ((F p).1, fun i => (F p).2 (t i))) := hFin.comp hF
    have hGG : Measurable (fun p => ((G p).1, fun i => (G p).2 (t i))) := hFin.comp hG
    rw [Measure.map_map hP hFF, Measure.map_map hP hGG] at hL
    have hR (z : D × OneSidedRealPath) : P (z.1, fun i => z.2 (t i)) = πs (E z) := by
      refine Prod.ext rfl (funext fun i => ?_)
      change z.2 (t (σ.symm (s.equivFin i).succ)) = z.2 i.val
      simp [t, u]
    have hRF : P ∘ (fun p => ((F p).1, fun i => (F p).2 (t i))) = πs ∘ (E ∘ F) :=
      funext fun p => hR (F p)
    have hRG : P ∘ (fun p => ((G p).1, fun i => (G p).2 (t i))) = πs ∘ (E ∘ G) :=
      funext fun p => hR (G p)
    rw [hRF, hRG, ← Measure.map_map hπs (hE.comp hF), ← Measure.map_map hπs (hE.comp hG)] at hL
    change MeasurableSet S at hS
    have hPre : πs ⁻¹' (S ×ˢ U) = S ×ˢ cylinder s U := rfl
    change μ.map (E ∘ F) (S ×ˢ cylinder s U) = ν.map (E ∘ G) (S ×ˢ cylinder s U)
    have hL' := congrArg (fun m : Measure (D × (s → ℝ)) => m (S ×ˢ U)) hL
    simpa only [Measure.map_apply hπs (hS.prod hU), hPre] using hL'
  refine Measure.ext fun s hs => ?_
  have hs' : @MeasurableSet _ ((inferInstance : MeasurableSpace (D × (ℝ≥0 → ℝ))).comap E) s := by
    rw [hComap]
    exact hs
  obtain ⟨U, hU, rfl⟩ := hs'
  rw [← Measure.map_apply hE hU, ← Measure.map_apply hE hU,
    Measure.map_map hE hF, Measure.map_map hE hG, hAll]

/-- The time-changed Brownian path associated with a continuous weighting function. -/
noncomputable def brownianWeightedClockPath (g : ℝ → ℝ) (hg : Continuous g)
    (p : OneSidedRealPath) : OneSidedRealPath where
  toFun u := p (brownianWeightedClock g (u : ℝ))
  continuous_toFun := p.continuous.comp (continuous_real_toNNReal.comp
    ((intervalIntegral.continuous_primitive
      (fun a b => (hg.pow 2).intervalIntegrable a b) 0).comp continuous_subtype_val))

@[simp] theorem brownianWeightedClockPath_apply (g : ℝ → ℝ) (hg : Continuous g)
    (p : OneSidedRealPath) (u : ℝ≥0) :
    brownianWeightedClockPath g hg p u = p (brownianWeightedClock g (u : ℝ)) := rfl

theorem measurable_brownianWeightedClockPath {D : Type*} [MeasurableSpace D]
    {g : D × ℝ → ℝ} (hG : Measurable g) (hC : ∀ d, Continuous (fun u => g (d,u))) :
    Measurable (fun p : D × OneSidedRealPath =>
      brownianWeightedClockPath (fun u => g (p.1,u)) (hC p.1) p.2) := by
  refine ContinuousMap.measurable_iff_eval.mpr fun u => ?_
  have hA : Measurable (fun d : D => brownianWeightedClock (fun v => g (d,v)) (u : ℝ)) := by
    unfold brownianWeightedClock
    apply continuous_real_toNNReal.measurable.comp
    simp only [intervalIntegral.integral_of_le (NNReal.coe_nonneg u)]
    exact ((hG.pow_const (2:ℕ)).stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure ℝ).restrict (Ioc 0 (u:ℝ)))).measurable
  have hE : Continuous (fun z : OneSidedRealPath × ℝ≥0 => z.1 z.2) := continuous_eval
  exact hE.measurable.comp (measurable_snd.prodMk (hA.comp measurable_fst))

/-- The joint continuous-path law of an independent weighted Brownian left-sum limit.
The weight environment is kept in the law. -/
theorem map_brownianUniformWeightedPath_eq_clock {D : Type*} [MeasurableSpace D]
    {η : Measure D} [IsProbabilityMeasure η] {μ ν : Measure OneSidedRealPath}
    (hμ : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μ)
    (hν : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) ν)
    {g : D × ℝ → ℝ} (hG : Measurable g) (hC : ∀ d, Continuous (fun u => g (d,u)))
    {X : D × OneSidedRealPath → OneSidedRealPath}
    (hX : Measurable X) (h0 : ∀ᵐ p ∂η.prod μ, X p 0 = 0)
    (hI : ∀ a b : ℝ≥0, a ≤ b → TendstoInMeasure (η.prod μ)
      (fun n (p : D × OneSidedRealPath) =>
        brownianUniformWeightedSum (fun u (q : OneSidedRealPath) => q u)
          (fun u => g (p.1,u)) (a : ℝ) (b : ℝ) n p.2)
      atTop (fun p => X p b - X p a)) :
    (η.prod μ).map (fun p : D × OneSidedRealPath => (p.1, X p)) =
    (η.prod ν).map (fun p : D × OneSidedRealPath => (p.1,
      brownianWeightedClockPath (fun u => g (p.1,u)) (hC p.1) p.2)) := by
  let : IsProbabilityMeasure μ := hμ.isGaussianProcess.isProbabilityMeasure
  let : IsProbabilityMeasure ν := hν.isGaussianProcess.isProbabilityMeasure
  apply jointPathLaw_eq_of_finite (measurable_fst.prodMk hX)
    (measurable_fst.prodMk (measurable_brownianWeightedClockPath hG hC))
  intro n t ht ht0
  exact map_brownianUniformWeightedEvaluations_eq_clock hμ hν hG (Eventually.of_forall hC)
    (fun u => (ContinuousMap.measurable_eval u).comp hX) h0 hI t ht ht0

/-- The continuous horizontal clock path for the real-tilt Li–Valkó diffusion. -/
noncomputable def hyperbolicHorizontalClockPath (δ : ℝ) (p q : OneSidedRealPath) :
    OneSidedRealPath :=
  brownianWeightedClockPath (hyperbolicHeight (δ+1/2) (extendOneSidedPath p))
    (continuous_hyperbolicHeight (continuous_extendOneSidedPath p) _) q

@[simp] theorem hyperbolicHorizontalClockPath_apply (δ : ℝ) (p q : OneSidedRealPath)
    (u : ℝ≥0) :
    hyperbolicHorizontalClockPath δ p q u =
      q (Real.toNNReal (hyperbolicClock (δ+1/2) (extendOneSidedPath p) (u : ℝ))) := rfl

/-- A continuous source Itô process satisfying the usual uniform left-sum limit
has the variance-clock law jointly with the entire vertical Brownian path. -/
theorem map_hyperbolicHorizontalPath_eq_clock {μ ν : Measure OneSidedRealPath}
    (hμ : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μ)
    (hν : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) ν)
    (δ : ℝ) {X : OneSidedRealPath × OneSidedRealPath → OneSidedRealPath}
    (hX : Measurable X) (h0 : ∀ᵐ p ∂μ.prod ν, X p 0 = 0)
    (hI : ∀ a b : ℝ≥0, a ≤ b → TendstoInMeasure (μ.prod ν)
      (fun n (p : OneSidedRealPath × OneSidedRealPath) =>
        brownianUniformWeightedSum (fun u (q : OneSidedRealPath) => q u)
          (hyperbolicHeight (δ+1/2) (extendOneSidedPath p.1)) (a : ℝ) (b : ℝ) n p.2)
      atTop (fun p => X p b - X p a)) :
    (μ.prod ν).map (fun p => (p.1, X p)) =
      (μ.prod ν).map (fun p => (p.1, hyperbolicHorizontalClockPath δ p.1 p.2)) := by
  let : IsProbabilityMeasure μ := hμ.isGaussianProcess.isProbabilityMeasure
  let g (p : OneSidedRealPath × ℝ) :=
    hyperbolicHeight (δ+1/2) (extendOneSidedPath p.1) p.2
  have hEval : Continuous (fun p : OneSidedRealPath × ℝ => p.1 p.2.toNNReal) :=
    continuous_fst.eval (continuous_real_toNNReal.comp continuous_snd)
  have hG : Measurable g :=
    (Real.continuous_exp.comp (hEval.sub (continuous_const.mul continuous_snd))).measurable
  have hC (p : OneSidedRealPath) : Continuous (fun u => g (p,u)) :=
    continuous_hyperbolicHeight (continuous_extendOneSidedPath p) _
  exact map_brownianUniformWeightedPath_eq_clock hν hν hG hC hX h0 hI

end SineBetaMom

end
