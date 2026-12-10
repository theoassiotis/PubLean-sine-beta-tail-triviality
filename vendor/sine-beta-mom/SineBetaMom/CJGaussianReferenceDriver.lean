module

public import SineBetaMom.BrownianWeightedIntegralMeshHyperbolic
public import SineBetaMom.CJGaussianPhysicalMeshIntegral
public import SineBetaMom.CJGaussianPrefixProbability
public import SineBetaMom.CouplingTransfer
public import SineBetaMom.HyperbolicBrownianMeasurable
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace SineBetaMom

private theorem measurable_cjGaussianReferenceWeight (δ : ℝ) :
    Measurable (fun a : OneSidedRealPath × ℝ =>
      hyperbolicHeight (δ+1/2) (extendOneSidedPath a.1) a.2) :=
  Real.continuous_exp.measurable.comp
    (measurable_extendOneSidedPath_joint.sub (measurable_snd.const_mul (δ+1/2)))

theorem measurable_hyperbolicHorizontalClockPath (δ : ℝ) :
    Measurable (fun a : OneSidedRealPath × OneSidedRealPath =>
      hyperbolicHorizontalClockPath δ a.1 a.2) :=
  measurable_brownianWeightedClockPath (measurable_cjGaussianReferenceWeight δ)
    (fun p => continuous_hyperbolicHeight (continuous_extendOneSidedPath p) (δ+1/2))

/-- The horizontal coordinate of the canonical reference is exactly its
continuous clock path evaluated at the physical Brownian time. -/
theorem hyperbolicBrownianDiracPath_x_eq_clockPath {β δ : ℝ} (hβ : 0 < β)
    (p : OneSidedRealPath × OneSidedRealPath) {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) :
    (hyperbolicBrownianDiracPath β δ p).x t =
      hyperbolicHorizontalClockPath δ p.1 p.2 (hyperbolicPhysicalTime β t).toNNReal := by
  rw [hyperbolicHorizontalClockPath_apply,
    Real.coe_toNNReal _ (hyperbolicPhysicalTime_nonneg hβ ht)]
  rfl

/-- Preserve the complete original sample law and the canonical reference
Brownian product law while identifying the whole vertical and horizontal
observations. The physical coordinate agreement holds simultaneously in time
on one event, for every positive β. -/
theorem exists_cjGaussianReferenceDriver_of_map_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {μB μW : Measure OneSidedRealPath} [IsProbabilityMeasure μB] [IsProbabilityMeasure μW]
    {p : Ω → OneSidedRealPath × OneSidedRealPath} (hp : MeasurePreserving p μ (μB.prod μW))
    (δ : ℝ) {X : OneSidedRealPath × OneSidedRealPath → OneSidedRealPath} (hX : Measurable X)
    (hLaw : (μB.prod μW).map (fun a => (a.1,X a)) = (μB.prod μW).map
      (fun a => (a.1,hyperbolicHorizontalClockPath δ a.1 a.2))) :
    ∃ ρ : Measure (Ω × (OneSidedRealPath × OneSidedRealPath)), IsProbabilityMeasure ρ ∧
      MeasurePreserving Prod.fst ρ μ ∧ MeasurePreserving Prod.snd ρ (μB.prod μW) ∧
      ∀ᵐ q ∂ρ,
        ((p q.1).1,X (p q.1)) = (q.2.1,hyperbolicHorizontalClockPath δ q.2.1 q.2.2) ∧
        ∀ β > 0, ∀ t ∈ Ico (0:ℝ) 1,
          (hyperbolicBrownianDiracPath β δ q.2).x t = X (p q.1) (hyperbolicPhysicalTime β t).toNNReal ∧
          (hyperbolicBrownianDiracPath β δ q.2).y t = hyperbolicHeight (δ+1/2)
            (extendOneSidedPath (p q.1).1) (hyperbolicPhysicalTime β t) := by
  let : PolishSpace OneSidedRealPath := {
    toSecondCountableTopology := inferInstance,
    toIsCompletelyMetrizableSpace := inferInstance }
  let L (a : OneSidedRealPath × OneSidedRealPath) := (a.1,X a)
  let R (a : OneSidedRealPath × OneSidedRealPath) := (a.1,hyperbolicHorizontalClockPath δ a.1 a.2)
  have hL : Measurable L := measurable_fst.prodMk hX
  have hR : Measurable R := measurable_fst.prodMk (measurable_hyperbolicHorizontalClockPath δ)
  have hEq : μ.map (L ∘ p) = (μB.prod μW).map R := by
    rw [← Measure.map_map hL hp.measurable, hp.map_eq]
    exact hLaw
  obtain ⟨ρ,hFst,hSnd,hObs⟩ := exists_observationCoupling μ (μB.prod μW)
    (hL.comp hp.measurable) hR hEq
  have hρ : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff
    hFst.measurable.aemeasurable).mp (hFst.map_eq.symm ▸ (inferInstance : IsProbabilityMeasure μ))
  refine ⟨ρ,hρ,hFst,hSnd,?_⟩
  filter_upwards [hObs] with q hq
  refine ⟨hq, fun β hβ t ht => ⟨?_, ?_⟩⟩
  · rw [hyperbolicBrownianDiracPath_x_eq_clockPath hβ q.2 ht]
    exact congrArg (fun y : OneSidedRealPath => y (hyperbolicPhysicalTime β t).toNNReal)
      (congrArg Prod.snd hq).symm
  · change hyperbolicHeight (δ+1/2) (extendOneSidedPath q.2.1) (hyperbolicPhysicalTime β t) = _
    rw [← congrArg Prod.fst hq]
    rfl

/-- Construct the continuous left-sum integral on the independent original
Brownian product space and couple its full path to the canonical Dirac
reference without changing the enlarged original sample law. -/
theorem exists_cjGaussianReferenceDriver {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μB)
    (hW : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μW)
    {p : Ω → OneSidedRealPath × OneSidedRealPath} (hp : MeasurePreserving p μ (μB.prod μW)) (δ : ℝ) :
    ∃ X : OneSidedRealPath × OneSidedRealPath → OneSidedRealPath, Measurable X ∧
      (∀ᵐ a ∂μB.prod μW, X a 0 = 0) ∧
      (∀ a b : ℝ≥0, a ≤ b → TendstoInMeasure (μB.prod μW)
        (fun m (a' : OneSidedRealPath × OneSidedRealPath) =>
          brownianUniformWeightedSum (fun u (w : OneSidedRealPath) => w u)
            (hyperbolicHeight (δ+1/2) (extendOneSidedPath a'.1)) (a : ℝ) (b : ℝ) m a'.2)
        atTop (fun a' => X a' b - X a' a)) ∧
      (∀ᵐ ω ∂μ, X (p ω) 0 = 0) ∧
      ∃ ρ : Measure (Ω × (OneSidedRealPath × OneSidedRealPath)), IsProbabilityMeasure ρ ∧
        MeasurePreserving Prod.fst ρ μ ∧ MeasurePreserving Prod.snd ρ (μB.prod μW) ∧
        ∀ᵐ q ∂ρ,
          ((p q.1).1,X (p q.1)) = (q.2.1,hyperbolicHorizontalClockPath δ q.2.1 q.2.2) ∧
          ∀ β > 0, ∀ t ∈ Ico (0:ℝ) 1,
            (hyperbolicBrownianDiracPath β δ q.2).x t = X (p q.1) (hyperbolicPhysicalTime β t).toNNReal ∧
            (hyperbolicBrownianDiracPath β δ q.2).y t = hyperbolicHeight (δ+1/2)
              (extendOneSidedPath (p q.1).1) (hyperbolicPhysicalTime β t) := by
  let : IsProbabilityMeasure μB := hB.isGaussianProcess.isProbabilityMeasure
  let : IsProbabilityMeasure μW := hW.isGaussianProcess.isProbabilityMeasure
  obtain ⟨X,hX,hX0,hI,hLaw,_⟩ := exists_hyperbolicHorizontalMeshApproximation hB hW δ
  exact ⟨X,hX,hX0,hI,hp.quasiMeasurePreserving.ae hX0,
    exists_cjGaussianReferenceDriver_of_map_eq hp δ hX hLaw⟩

/-- The exact interval left-sum limit persists on any space carrying the
original independent Brownian driver through a measure-preserving map. -/
theorem tendstoInMeasure_cjGaussianReferenceLeftSums {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {μB μW : Measure OneSidedRealPath}
    {p : Ω → OneSidedRealPath × OneSidedRealPath} (hp : MeasurePreserving p μ (μB.prod μW))
    (δ : ℝ) {X : OneSidedRealPath × OneSidedRealPath → OneSidedRealPath} (hX : Measurable X)
    {a b : ℝ≥0}
    (hI : TendstoInMeasure (μB.prod μW)
      (fun m (q : OneSidedRealPath × OneSidedRealPath) =>
        brownianUniformWeightedSum (fun u (w : OneSidedRealPath) => w u)
          (hyperbolicHeight (δ+1/2) (extendOneSidedPath q.1)) (a : ℝ) (b : ℝ) m q.2)
      atTop (fun q => X q b - X q a)) :
    TendstoInMeasure μ (fun m ω =>
      brownianUniformWeightedSum (fun u (w : OneSidedRealPath) => w u)
        (hyperbolicHeight (δ+1/2) (extendOneSidedPath (p ω).1)) (a : ℝ) (b : ℝ) m (p ω).2)
      atTop (fun ω => X (p ω) b - X (p ω) a) := by
  let S (m : ℕ) (q : OneSidedRealPath × OneSidedRealPath) :=
    brownianUniformWeightedSum (fun u (w : OneSidedRealPath) => w u)
      (hyperbolicHeight (δ+1/2) (extendOneSidedPath q.1)) (a : ℝ) (b : ℝ) m q.2
  have hS (m : ℕ) : Measurable (S m) := by
    unfold S
    simp_rw [brownianUniformWeightedSum_eq_sum_range]
    exact Finset.measurable_fun_sum _ fun j _ =>
      ((measurable_cjGaussianReferenceWeight δ).comp (measurable_fst.prodMk measurable_const)).mul
        (((ContinuousMap.measurable_eval _).comp measurable_snd).sub
          ((ContinuousMap.measurable_eval _).comp measurable_snd))
  have hEval : Measurable (fun q => X q b - X q a) :=
    ((ContinuousMap.measurable_eval b).comp hX).sub ((ContinuousMap.measurable_eval a).comp hX)
  have h : TendstoInMeasure (μB.prod μW) S atTop (fun q => X q b - X q a) := hI
  exact tendstoInMeasure_measurePreserving_comp (f := S) (g := fun q => X q b - X q a)
    hp (Eventually.of_forall hS) hEval h

/-- The measurable compact physical error for the reference Brownian
weighted integral also tends to zero after transporting the original drivers. -/
theorem tendstoInMeasure_cjGaussianReferenceIntegralError {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {μB μW : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μB)
    (hW : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μW)
    {p : Ω → OneSidedRealPath × OneSidedRealPath} (hp : MeasurePreserving p μ (μB.prod μW))
    (δ : ℝ) {X : OneSidedRealPath × OneSidedRealPath → OneSidedRealPath} (hX : Measurable X)
    (hI : ∀ a b : ℝ≥0, a ≤ b → TendstoInMeasure (μB.prod μW)
      (fun m (q : OneSidedRealPath × OneSidedRealPath) =>
        brownianUniformWeightedSum (fun u (w : OneSidedRealPath) => w u)
          (hyperbolicHeight (δ+1/2) (extendOneSidedPath q.1)) (a : ℝ) (b : ℝ) m q.2)
      atTop (fun q => X q b - X q a))
    {β T : ℝ} (hβ : 0 < β) (hT₀ : 0 ≤ T) (hT : T < 1) :
    TendstoInMeasure μ (fun n ω => cjGaussianPhysicalMeshIntegralError β n T
      (hyperbolicHeight (δ+1/2) (extendOneSidedPath (p ω).1)) (p ω).2 (X (p ω))) atTop 0 := by
  let : IsProbabilityMeasure μB := hB.isGaussianProcess.isProbabilityMeasure
  let g (q : OneSidedRealPath × ℝ) := hyperbolicHeight (δ+1/2) (extendOneSidedPath q.1) q.2
  have hG : Measurable g := measurable_cjGaussianReferenceWeight δ
  have hC : ∀ᵐ d ∂μB, Continuous (fun u => g (d,u)) := Eventually.of_forall fun d =>
    continuous_hyperbolicHeight (continuous_extendOneSidedPath d) (δ+1/2)
  let E (n : ℕ) (q : OneSidedRealPath × OneSidedRealPath) :=
    cjGaussianPhysicalMeshIntegralError β n T (fun u => g (q.1,u)) q.2 (X q)
  have hMeas (n : ℕ) : Measurable (E n) := measurable_cjGaussianPhysicalMeshIntegralError hβ hT₀ hT n hG hX
  have hTendsto : TendstoInMeasure (μB.prod μW) E atTop 0 :=
    tendstoInMeasure_cjGaussianPhysicalMeshIntegralError (η := μB) hW hG hC hX hI hβ hT₀ hT
  exact tendstoInMeasure_measurePreserving_comp (f := E) (g := fun _ => (0:ℝ))
    hp (Eventually.of_forall hMeas) measurable_const hTendsto

end SineBetaMom

end
