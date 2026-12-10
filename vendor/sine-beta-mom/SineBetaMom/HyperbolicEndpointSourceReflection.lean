module

public import SineBetaMom.HyperbolicEndpointSourceConditional
public import SineBetaMom.HyperbolicConditionedGeneratorRotation

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace SineBetaMom

/-- Stop a continuous position-height path at Brownian time `T`. -/
def hyperbolicEndpointGeometryStop (T : ℝ≥0) (G : HyperbolicEndpointGeometryPath) : HyperbolicEndpointGeometryPath where
  toFun u := G (min u T)
  continuous_toFun := G.continuous.comp (continuous_id.min continuous_const)

@[simp] theorem hyperbolicEndpointGeometryStop_apply (T : ℝ≥0) (G : HyperbolicEndpointGeometryPath) (u : ℝ≥0) :
    hyperbolicEndpointGeometryStop T G u = G (min u T) := rfl

theorem measurable_hyperbolicEndpointGeometryStop (T : ℝ≥0) : Measurable (hyperbolicEndpointGeometryStop T) :=
  ContinuousMap.measurable_iff_eval.mpr fun u => ContinuousMap.measurable_eval (min u T)

/-- The complete position-height path from the clock reference. The
vertical Brownian driver is the first input to the reference. -/
noncomputable def hyperbolicEndpointClockGeometry (δ : ℝ) (p : OneSidedRealPath × OneSidedRealPath) :
    HyperbolicEndpointGeometryPath where
  toFun u := (hyperbolicHorizontalClockPath δ p.1 p.2 u,
    hyperbolicHeight (δ+1/2) (extendOneSidedPath p.1) (u:ℝ))
  continuous_toFun := (hyperbolicHorizontalClockPath δ p.1 p.2).continuous.prodMk
    ((continuous_hyperbolicHeight (continuous_extendOneSidedPath p.1) _).comp continuous_subtype_val)

@[simp] theorem hyperbolicEndpointClockGeometry_apply (δ : ℝ) (p : OneSidedRealPath × OneSidedRealPath) (u : ℝ≥0) :
    hyperbolicEndpointClockGeometry δ p u =
      (hyperbolicHorizontalClockPath δ p.1 p.2 u,Real.exp (p.1 u-(δ+1/2)*(u:ℝ))) := by
  change (_,hyperbolicHeight (δ+1/2) (extendOneSidedPath p.1) (u:ℝ)) = _
  simp only [hyperbolicHeight,extendOneSidedPath,Real.toNNReal_coe]

theorem measurable_hyperbolicEndpointClockGeometry (δ : ℝ) : Measurable (hyperbolicEndpointClockGeometry δ) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  simp only [hyperbolicEndpointClockGeometry_apply]
  exact ((ContinuousMap.measurable_eval u).comp (measurable_hyperbolicHorizontalClockPath δ)).prodMk
    (Real.continuous_exp.measurable.comp (((ContinuousMap.measurable_eval u).comp measurable_fst).sub_const _))

@[simp] theorem hyperbolicEndpointGeometryStop_clock (δ : ℝ) (T : ℝ≥0) (p : OneSidedRealPath × OneSidedRealPath) :
    hyperbolicEndpointGeometryStop T (hyperbolicEndpointClockGeometry δ p) =
      hyperbolicEndpointClockStoppedGeometry δ T p := by
  ext1 u
  rfl

theorem hyperbolicEndpointClockGeometry_height_pos (δ : ℝ) (p : OneSidedRealPath × OneSidedRealPath) (u : ℝ≥0) :
    0 < (hyperbolicEndpointClockGeometry δ p u).2 := Real.exp_pos _

theorem hyperbolicEndpointStoppedGeometry_height_pos (δ : ℝ) (T : ℝ≥0)
    (p : OneSidedRealPath × OneSidedRealPath) (u : ℝ≥0) :
    0 < (hyperbolicEndpointStoppedGeometry δ T p u).2 := Real.exp_pos _

private theorem measurableSet_geometryPositiveHeight :
    MeasurableSet {G : HyperbolicEndpointGeometryPath | ∀ u, 0 < (G u).2} := by
  let A (n m : ℕ) : Set HyperbolicEndpointGeometryPath :=
    ⋂ u : {u : ℝ≥0 // u ≤ (n:ℝ≥0)}, {G | 1/(m+1:ℝ) ≤ (G u.val).2}
  have hA (n m : ℕ) : IsClosed (A n m) := by
    apply isClosed_iInter
    intro u
    exact isClosed_le continuous_const (continuous_snd.comp (continuous_eval_const u.val))
  have hEq : {G : HyperbolicEndpointGeometryPath | ∀ u, 0 < (G u).2} = ⋂ n : ℕ, ⋃ m : ℕ, A n m := by
    ext G
    simp only [A,mem_ofPred_eq,mem_iInter,mem_iUnion,Subtype.forall]
    constructor
    · intro h n
      have hC : Continuous (fun u : ℝ≥0 => (G u).2) := continuous_snd.comp G.continuous
      obtain ⟨u,_,hU⟩ := (isCompact_Icc : IsCompact (Icc 0 (n:ℝ≥0))).exists_isMinOn
        ⟨0,le_rfl,zero_le⟩ hC.continuousOn
      obtain ⟨m,hm⟩ := exists_nat_one_div_lt (h u)
      exact ⟨m,fun t ht => hm.le.trans ((isMinOn_iff.mp hU) t ⟨zero_le,ht⟩)⟩
    · intro h u
      obtain ⟨n,hn⟩ := exists_nat_ge u
      obtain ⟨m,hm⟩ := h n
      exact (show 0 < 1/(m+1:ℝ) by positivity).trans_le (hm u hn)
  rw [hEq]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m => (hA n m).measurableSet

/-- Reflect Li–Valkó's endpoint rotation (70) across the imaginary axis,
pointwise on a strictly positive-height geometry. A constant unit-height
path completes the observation on other continuous input paths. -/
noncomputable def hyperbolicEndpointReflectedGeometry (q : ℝ) (G : HyperbolicEndpointGeometryPath) :
    HyperbolicEndpointGeometryPath := by
  classical
  exact if h : ∀ u, 0 < (G u).2 then
    ⟨fun u => (hyperbolicReflectedRotationX q (G u).1 (G u).2,
      hyperbolicReflectedRotationY q (G u).1 (G u).2), by
        have hX : Continuous (fun u : ℝ≥0 => (G u).1) := continuous_fst.comp G.continuous
        have hY : Continuous (fun u : ℝ≥0 => (G u).2) := continuous_snd.comp G.continuous
        have hD : Continuous (fun u => hyperbolicEndpointRadiusSq q (G u).1 (G u).2) :=
          ((continuous_const.sub hX).pow 2).add (hY.pow 2)
        have hNZ (u : ℝ≥0) : hyperbolicEndpointRadiusSq q (G u).1 (G u).2 ≠ 0 :=
          (hyperbolicEndpointRadiusSq_pos q (G u).1 (h u)).ne'
        unfold hyperbolicReflectedRotationX hyperbolicReflectedRotationY
        exact (continuous_const.sub (((continuous_const.sub hX).const_mul _).div hD hNZ)).prodMk
          ((hY.const_mul _).div hD hNZ)⟩
    else ContinuousMap.const _ (0,1)

theorem hyperbolicEndpointReflectedGeometry_apply (q : ℝ) {G : HyperbolicEndpointGeometryPath}
    (h : ∀ u, 0 < (G u).2) (u : ℝ≥0) :
    hyperbolicEndpointReflectedGeometry q G u = (hyperbolicReflectedRotationX q (G u).1 (G u).2,
      hyperbolicReflectedRotationY q (G u).1 (G u).2) := by
  simp only [hyperbolicEndpointReflectedGeometry,dite_eq_left h,ContinuousMap.coe_mk]

/-- Joint measurability in the real endpoint and the entire compact-open
geometry, including the common measurable exceptional-path convention. -/
theorem measurable_hyperbolicEndpointReflectedGeometry :
    Measurable (Function.uncurry hyperbolicEndpointReflectedGeometry) := by
  classical
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  let K (z : ℝ × (ℝ × ℝ)) := (hyperbolicReflectedRotationX z.1 z.2.1 z.2.2,
    hyperbolicReflectedRotationY z.1 z.2.1 z.2.2)
  have hK : Measurable K := by
    unfold K hyperbolicReflectedRotationX hyperbolicReflectedRotationY hyperbolicEndpointRadiusSq
    fun_prop
  let M (p : ℝ × HyperbolicEndpointGeometryPath) := K (p.1,p.2 u)
  have hM : Measurable M := hK.comp (measurable_fst.prodMk ((ContinuousMap.measurable_eval u).comp measurable_snd))
  have hS : MeasurableSet {p : ℝ × HyperbolicEndpointGeometryPath | ∀ v, 0 < (p.2 v).2} :=
    measurableSet_geometryPositiveHeight.preimage measurable_snd
  have hEq : (fun p : ℝ × HyperbolicEndpointGeometryPath => hyperbolicEndpointReflectedGeometry p.1 p.2 u) =
      (fun p => if ∀ v, 0 < (p.2 v).2 then M p else (0,1)) := by
    funext p
    by_cases hp : ∀ v, 0 < (p.2 v).2
    · simp only [hyperbolicEndpointReflectedGeometry_apply p.1 hp,ite_eq_left hp, M,K]
    · simp only [hyperbolicEndpointReflectedGeometry,dite_eq_right hp,ContinuousMap.const_apply,ite_eq_right hp]
  change Measurable (fun p : ℝ × HyperbolicEndpointGeometryPath => hyperbolicEndpointReflectedGeometry p.1 p.2 u)
  rw [hEq]
  exact Measurable.ite hS hM measurable_const

/-- Reflection commutes with observing a stopped positive-height path. -/
theorem hyperbolicEndpointReflectedGeometry_stop (q : ℝ) (T : ℝ≥0) {G : HyperbolicEndpointGeometryPath}
    (h : ∀ u, 0 < (G u).2) :
    hyperbolicEndpointReflectedGeometry q (hyperbolicEndpointGeometryStop T G) =
      hyperbolicEndpointGeometryStop T (hyperbolicEndpointReflectedGeometry q G) := by
  ext1 u
  have hT : ∀ t, 0 < (hyperbolicEndpointGeometryStop T G t).2 := fun t => h (min t T)
  simp only [hyperbolicEndpointReflectedGeometry_apply q hT, hyperbolicEndpointGeometryStop_apply,
    hyperbolicEndpointReflectedGeometry_apply q h]

end SineBetaMom

end
