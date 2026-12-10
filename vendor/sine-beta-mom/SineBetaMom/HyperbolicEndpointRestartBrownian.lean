module

public import SineBetaMom.HyperbolicEndpointRestartClock
import Mathlib.MeasureTheory.Constructions.Projective

@[expose] public section

open Filter MeasureTheory MeasurableSpace ProbabilityTheory ProbabilityTheory.BrownianReal Set
open scoped NNReal Topology

namespace SineBetaMom

/-- Record the full Brownian past as a continuous path constant after the
stopping time. Here the time is simply an input, which will later be a
measurable function of the independent vertical path. -/
def oneSidedBrownianStop (t : ℝ≥0) (b : OneSidedRealPath) : OneSidedRealPath where
  toFun u := b (min u t)
  continuous_toFun := b.continuous.comp (continuous_id.min continuous_const)

@[simp] theorem oneSidedBrownianStop_apply (t : ℝ≥0) (b : OneSidedRealPath) (u : ℝ≥0) :
    oneSidedBrownianStop t b u = b (min u t) := rfl

theorem measurable_oneSidedBrownianStop_joint :
    Measurable (fun p : ℝ≥0 × OneSidedRealPath => oneSidedBrownianStop p.1 p.2) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  exact (continuous_snd.eval (continuous_const.min continuous_fst)).measurable

theorem measurable_oneSidedBrownianStop (t : ℝ≥0) : Measurable (oneSidedBrownianStop t) :=
  measurable_oneSidedBrownianStop_joint.comp measurable_prodMk_left

theorem measurable_oneSidedBrownianShift (t : ℝ≥0) : Measurable (oneSidedBrownianShift t) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  exact (ContinuousMap.measurable_eval (t+u)).sub (ContinuousMap.measurable_eval t)

private theorem oneSidedPath_comap_le_array {D ι : Type*} (Z : D → ι → ℝ) (F : D → OneSidedRealPath)
    (h : ∀ u, ∃ i, ∀ d, F d u = Z d i) :
    (inferInstance : MeasurableSpace OneSidedRealPath).comap F ≤
      (inferInstance : MeasurableSpace (ι → ℝ)).comap Z := by
  let : MeasurableSpace D := (inferInstance : MeasurableSpace (ι → ℝ)).comap Z
  apply Measurable.comap_le
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  obtain ⟨i,hi⟩ := h u
  simp_rw [hi]
  exact (measurable_pi_apply i).comp (Measurable.of_comap_le le_rfl)

/-- The complete stopped Brownian path is independent of the complete
restarted Brownian path. This transfers the checked weak Markov property
from coordinate arrays to compact-open path observations. -/
theorem indepFun_oneSidedBrownianStop_shift {μ : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (b : OneSidedRealPath) => b u) μ) (t : ℝ≥0) :
    IndepFun (oneSidedBrownianStop t) (oneSidedBrownianShift t) μ := by
  have hInd := (hB.indepFun_shift t).symm
  have hPast := oneSidedPath_comap_le_array (fun b (u : Iic t) => b u) (oneSidedBrownianStop t)
    (fun u => ⟨⟨min u t,min_le_right _ _⟩,fun _ => rfl⟩)
  have hFuture := oneSidedPath_comap_le_array (fun (b : OneSidedRealPath) u => b (t+u)-b t)
    (oneSidedBrownianShift t) (fun u => ⟨u,fun _ => rfl⟩)
  rw [IndepFun_iff_Indep] at hInd ⊢
  exact indep_of_indep_of_le_right (indep_of_indep_of_le_left hInd hPast) hFuture

/-- The finite Brownian laws determine the full compact-open path law. -/
theorem oneSidedBrownianPathLaw_eq {μ ν : Measure OneSidedRealPath}
    (hμ : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) μ)
    (hν : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) ν) : μ = ν := by
  let E (b : OneSidedRealPath) (u : ℝ≥0) := b u
  have hE : Measurable E := Measurable.of_eval fun u => ContinuousMap.measurable_eval u
  have hProj (m : Measure OneSidedRealPath)
      (hm : IsPreBrownianReal (fun u (p : OneSidedRealPath) => p u) m) :
      IsProjectiveLimit (m.map E) projectiveFamily := by
    intro I
    rw [Measure.map_map (Finset.measurable_restrict _) hE]
    exact (hm.hasLaw I).map_eq
  have hArray := (hProj μ hμ).unique (hProj ν hν)
  have hComap : (inferInstance : MeasurableSpace (ℝ≥0 → ℝ)).comap E =
      (inferInstance : MeasurableSpace OneSidedRealPath) := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp,
      Function.comp_def, E]
  refine Measure.ext fun s hs => ?_
  have hs' : @MeasurableSet _ ((inferInstance : MeasurableSpace (ℝ≥0 → ℝ)).comap E) s := by
    rw [hComap]
    exact hs
  obtain ⟨U,hU,rfl⟩ := hs'
  rw [← Measure.map_apply hE hU, ← Measure.map_apply hE hU, hArray]

/-- Restarting a path at a deterministic time preserves its full Brownian
law on compact-open continuous path space. -/
theorem measurePreserving_oneSidedBrownianShift {μ : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (b : OneSidedRealPath) => b u) μ) (t : ℝ≥0) :
    MeasurePreserving (oneSidedBrownianShift t) μ μ := by
  have hMeas := measurable_oneSidedBrownianShift t
  refine ⟨hMeas,oneSidedBrownianPathLaw_eq ?_ hB⟩
  refine ⟨fun I => ⟨(Measurable.of_eval fun u : I => ContinuousMap.measurable_eval u.val).aemeasurable,?_⟩⟩
  have hM : Measurable (fun b : OneSidedRealPath => I.restrict (fun u => b u)) :=
    Measurable.of_eval fun u : I => ContinuousMap.measurable_eval u.val
  rw [Measure.map_map hM hMeas]
  exact ((hB.shift t).hasLaw I).map_eq

/-- At deterministic ordered Brownian times, the entire past and the
increment through the later time have exactly the product Gaussian law. -/
theorem hasLaw_oneSidedBrownianStop_increment {μ : Measure OneSidedRealPath}
    (hB : IsPreBrownianReal (fun u (b : OneSidedRealPath) => b u) μ)
    {a b : ℝ≥0} (hab : a ≤ b) :
    HasLaw (fun w => (oneSidedBrownianStop a w,w b-w a))
      ((μ.map (oneSidedBrownianStop a)).prod (gaussianReal 0 (b-a))) μ := by
  let : IsProbabilityMeasure μ := hB.isGaussianProcess.isProbabilityMeasure
  have hS := measurable_oneSidedBrownianStop a
  have hW : Measurable (fun w : OneSidedRealPath => w b-w a) :=
    (ContinuousMap.measurable_eval b).sub (ContinuousMap.measurable_eval a)
  have hEq : (fun w : OneSidedRealPath => w b-w a) =
      (fun w => oneSidedBrownianShift a w (b-a)) := by
    funext w
    rw [oneSidedBrownianShift_apply, add_tsub_cancel_of_le hab]
  have hI : IndepFun (oneSidedBrownianStop a) (fun w => w b-w a) μ := by
    rw [hEq]
    exact (indepFun_oneSidedBrownianStop_shift hB a).comp measurable_id (ContinuousMap.measurable_eval _)
  have hL : HasLaw (fun w : OneSidedRealPath => w b-w a) (gaussianReal 0 (b-a)) μ := by
    rw [hEq]
    exact (hB.shift a).hasLaw_eval (b-a)
  refine ⟨(hS.prodMk hW).aemeasurable,?_⟩
  rw [hI.map_prod_eq_prod_map_map hS.aemeasurable hW.aemeasurable,hL.map_eq]

end SineBetaMom

end
