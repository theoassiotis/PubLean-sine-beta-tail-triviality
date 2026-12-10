module

public import SineBetaMom.Ensembles
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal

namespace SineBetaMom

theorem unitPoint_eq_circleExp (x : ℝ) : unitPoint x = (Circle.exp x : ℂ) := by
  simp [unitPoint, Circle.coe_exp, mul_comm]

@[fun_prop]
theorem continuous_unitPoint : Continuous unitPoint :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

@[simp]
theorem unitPoint_zero : unitPoint 0 = 1 := by simp [unitPoint]

theorem unitPoint_add (x y : ℝ) : unitPoint (x + y) = unitPoint x * unitPoint y := by
  simp only [unitPoint, Complex.ofReal_add, mul_add, Complex.exp_add]

theorem unitPoint_neg (x : ℝ) : unitPoint (-x) = (unitPoint x)⁻¹ := by
  simp [unitPoint, Complex.exp_neg]

@[simp]
theorem norm_unitPoint (x : ℝ) : ‖unitPoint x‖ = 1 := by
  rw [unitPoint_eq_circleExp]
  exact Circle.norm_coe _

theorem unitPoint_injOn : Set.InjOn unitPoint angleInterval := by
  intro x hx y hy h
  apply Circle.exp_injOn_Ico (a := -Real.pi) (b := Real.pi) (by ring_nf; exact le_rfl) hx hy
  exact Subtype.ext (by simpa only [unitPoint_eq_circleExp] using h)

@[fun_prop]
theorem continuous_characteristic (N : ℕ) :
    Continuous (fun p : Angles N × ℂ => characteristic p.1 p.2) := by
  unfold characteristic
  apply continuous_finsetProd
  intro j _
  fun_prop

theorem continuous_pairProduct {X : Type*} [TopologicalSpace X] {N : ℕ}
    {f : Fin N → Fin N → X → ℝ} (hf : ∀ i j, Continuous (f i j)) :
    Continuous fun x => pairProduct (fun i j => f i j x) := by
  unfold pairProduct
  apply continuous_finsetProd
  intro i _
  apply continuous_finsetProd
  intro j _
  split <;> first | exact hf i j | exact continuous_const

theorem pairProduct_nonneg {N : ℕ} {f : Fin N → Fin N → ℝ}
    (h : ∀ i j, i < j → 0 ≤ f i j) : 0 ≤ pairProduct f := by
  unfold pairProduct
  refine Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => ?_
  split <;> first | exact h i j (by assumption) | exact zero_le_one

theorem pairProduct_pos {N : ℕ} {f : Fin N → Fin N → ℝ}
    (h : ∀ i j, i < j → 0 < f i j) : 0 < pairProduct f := by
  unfold pairProduct
  refine Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => ?_
  split <;> first | exact h i j (by assumption) | exact zero_lt_one

theorem continuous_circularWeight {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) :
    Continuous (circularWeight (N := N) β) := by
  apply continuous_pairProduct
  intro i j
  apply Continuous.rpow_const
  · fun_prop
  · intro x
    exact Or.inr hβ

theorem circularWeight_nonneg {N : ℕ} (β : ℝ) (θ : Angles N) :
    0 ≤ circularWeight β θ :=
  pairProduct_nonneg (fun _ _ _ => Real.rpow_nonneg (norm_nonneg _) _)

theorem circularWeight_pos {N : ℕ} (β : ℝ) {θ : Angles N}
    (hθ : ∀ i, θ i ∈ angleInterval) (hinj : Function.Injective θ) :
    0 < circularWeight β θ := by
  refine pairProduct_pos fun i j hij => Real.rpow_pos_of_pos (norm_pos_iff.mpr ?_) _
  exact sub_ne_zero.mpr (fun h => hij.ne (hinj (unitPoint_injOn (hθ i) (hθ j) h)))

theorem continuous_jacobiWeight {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (N : ℕ) :
    Continuous (jacobiWeight (N := N) β δ) := by
  apply (continuous_circularWeight hβ N).mul
  apply Continuous.rpow_const
  · exact ((continuous_characteristic N).comp (continuous_id.prodMk continuous_const)).norm
  · intro x
    exact Or.inr (by positivity)

theorem jacobiWeight_nonneg {N : ℕ} (β δ : ℝ) (θ : Angles N) :
    0 ≤ jacobiWeight β δ θ :=
  mul_nonneg (circularWeight_nonneg _ _) (Real.rpow_nonneg (norm_nonneg _) _)

instance : IsFiniteMeasure angleVolume :=
  Real.isFiniteMeasure_restrict_Ico _ _

instance : NullSingletonClass angleVolume := by
  unfold angleVolume
  infer_instance

instance (N : ℕ) : IsFiniteMeasure (anglesVolume N) := by
  unfold anglesVolume
  infer_instance

theorem anglesVolume_eq_restrict (N : ℕ) :
    anglesVolume N = volume.restrict (Set.pi Set.univ fun _ : Fin N => angleInterval) := by
  rw [volume_pi, Measure.restrict_pi_pi]
  rfl

theorem integrable_anglesVolume_of_continuous {N : ℕ} {f : Angles N → ℝ}
    (hf : Continuous f) : Integrable f (anglesVolume N) := by
  rw [anglesVolume_eq_restrict]
  have hcompact : IsCompact (Set.pi Set.univ fun _ : Fin N => Icc (-Real.pi) Real.pi) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  exact (hf.continuousOn.integrableOn_compact (μ := volume) hcompact).mono_set
    (fun {_x} hx i hi => ⟨(hx i hi).1, (hx i hi).2.le⟩)

theorem integrable_circularWeight {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) :
    Integrable (circularWeight β) (anglesVolume N) :=
  integrable_anglesVolume_of_continuous (continuous_circularWeight hβ N)

theorem integrable_jacobiWeight {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (N : ℕ) :
    Integrable (jacobiWeight β δ) (anglesVolume N) :=
  integrable_anglesVolume_of_continuous (continuous_jacobiWeight hβ hδ N)

private theorem integral_pos_restrict_of_open {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [μ.IsOpenPosMeasure]
    {s u : Set X} (hu : IsOpen u) (hus : u ⊆ s) {f : X → ℝ}
    (hc : Continuous f) (hn : ∀ x, 0 ≤ f x) (hi : Integrable f (μ.restrict s)) {x : X}
    (hxu : x ∈ u) (hxf : 0 < f x) :
    0 < ∫ y, f y ∂μ.restrict s := by
  apply (integral_pos_iff_support_of_nonneg hn hi).2
  have hopen : IsOpen (u ∩ {y | 0 < f y}) := hu.inter (isOpen_lt continuous_const hc)
  have hpos : 0 < μ (u ∩ {y | 0 < f y}) := hopen.measure_pos μ ⟨x, hxu, hxf⟩
  have hwithin : (u ∩ {y | 0 < f y}) ⊆ s := fun _ hy => hus hy.1
  have hres : 0 < (μ.restrict s) (u ∩ {y | 0 < f y}) := by
    rw [Measure.restrict_apply hopen.measurableSet, inter_eq_left.mpr hwithin]
    exact hpos
  have hsub : (u ∩ {y | 0 < f y}) ⊆ Function.support f := fun _ hy => hy.2.ne'
  exact hres.trans_le (measure_mono hsub)

theorem integral_pos_angleVolume {f : ℝ → ℝ} (hc : Continuous f)
    (hn : ∀ x, 0 ≤ f x) (hi : Integrable f angleVolume) {x : ℝ}
    (hx : x ∈ Ioo (-Real.pi) Real.pi) (hp : 0 < f x) :
    0 < ∫ y, f y ∂angleVolume :=
  integral_pos_restrict_of_open volume isOpen_Ioo Ioo_subset_Ico_self hc hn hi hx hp

private theorem exists_injective_in_negative_half (N : ℕ) :
    ∃ θ : Angles N, (∀ j, θ j ∈ Ioo (-Real.pi) 0) ∧ Function.Injective θ := by
  let θ (j : Fin N) : ℝ := -Real.pi + Real.pi * ((j.val : ℝ) + 1) / ((N : ℝ) + 1)
  have hN : 0 < (N : ℝ) + 1 := by positivity
  refine ⟨θ, fun j => ⟨?_, ?_⟩, ?_⟩
  · apply lt_add_of_pos_right
    positivity
  · have hj : (j.val : ℝ) < N := by exact_mod_cast j.isLt
    have hlt : Real.pi * ((j.val : ℝ) + 1) / ((N : ℝ) + 1) < Real.pi :=
      (div_lt_iff₀ hN).2 (by
        simpa only [mul_comm ((N : ℝ) + 1) Real.pi] using
          mul_lt_mul_of_pos_left (show (j.val : ℝ) + 1 < (N : ℝ) + 1 by linarith)
            Real.pi_pos)
    dsimp [θ]
    linarith
  · intro i j h
    apply Fin.ext
    have hh : Real.pi * ((i.val : ℝ) + 1) / ((N : ℝ) + 1) =
        Real.pi * ((j.val : ℝ) + 1) / ((N : ℝ) + 1) := by
      dsimp [θ] at h
      linarith
    have := (div_left_inj' hN.ne').mp hh
    have := (mul_left_cancel₀ Real.pi_pos.ne' this)
    exact_mod_cast (show (i.val : ℝ) = j.val by linarith)

private theorem characteristic_one_ne_zero_of_chart {N : ℕ} {θ : Angles N}
    (hc : ∀ j, θ j ∈ angleInterval) (h : ∀ j, θ j ≠ 0) : characteristic θ 1 ≠ 0 := by
  unfold characteristic
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  have hj : unitPoint (θ j) ≠ 1 := by
    intro he
    apply h j
    exact unitPoint_injOn (hc j) (by constructor <;> linarith [Real.pi_pos]) (by simpa using he)
  rw [one_mul, unitPoint_neg]
  apply sub_ne_zero.mpr
  intro h
  exact hj (by simpa using congrArg Inv.inv h.symm)

theorem circularZ_pos {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) : 0 < circularZ β N := by
  obtain ⟨θ, hθ, hinj⟩ := exists_injective_in_negative_half N
  have hc (x : Angles N) (hx : ∀ j, x j ∈ Ioo (-Real.pi) 0) (j : Fin N) :
      x j ∈ angleInterval :=
    ⟨(hx j).1.le, (hx j).2.trans Real.pi_pos⟩
  have hsub : (Set.pi Set.univ fun _ : Fin N => Ioo (-Real.pi) 0) ⊆
      (Set.pi Set.univ fun _ : Fin N => angleInterval) := by
    intro x hx j _
    exact hc x (fun i => hx i (mem_univ i)) j
  have hi := integrable_circularWeight hβ N
  rw [anglesVolume_eq_restrict] at hi
  unfold circularZ
  rw [anglesVolume_eq_restrict]
  exact integral_pos_restrict_of_open volume
    (isOpen_set_pi (Set.toFinite _) fun _ _ => isOpen_Ioo)
    hsub
    (continuous_circularWeight hβ N) (circularWeight_nonneg β) hi
    (fun j _ => hθ j) (circularWeight_pos β (hc θ hθ) hinj)

theorem jacobiZ_pos {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (N : ℕ) : 0 < jacobiZ β δ N := by
  obtain ⟨θ, hθ, hinj⟩ := exists_injective_in_negative_half N
  have hc (x : Angles N) (hx : ∀ j, x j ∈ Ioo (-Real.pi) 0) (j : Fin N) :
      x j ∈ angleInterval :=
    ⟨(hx j).1.le, (hx j).2.trans Real.pi_pos⟩
  have hsub : (Set.pi Set.univ fun _ : Fin N => Ioo (-Real.pi) 0) ⊆
      (Set.pi Set.univ fun _ : Fin N => angleInterval) := by
    intro x hx j _
    exact hc x (fun i => hx i (mem_univ i)) j
  have hi := integrable_jacobiWeight hβ hδ N
  rw [anglesVolume_eq_restrict] at hi
  unfold jacobiZ
  rw [anglesVolume_eq_restrict]
  exact integral_pos_restrict_of_open volume
    (isOpen_set_pi (Set.toFinite _) fun _ _ => isOpen_Ioo)
    hsub
    (continuous_jacobiWeight hβ hδ N) (jacobiWeight_nonneg β δ) hi (fun j _ => hθ j)
    (mul_pos (circularWeight_pos β (hc θ hθ) hinj)
      (Real.rpow_pos_of_pos (norm_pos_iff.mpr
        (characteristic_one_ne_zero_of_chart (hc θ hθ) (fun j => (hθ j).2.ne))) _))

private theorem isProbabilityMeasure_normalized {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} (hi : Integrable f μ) (hn : ∀ x, 0 ≤ f x)
    (hp : 0 < ∫ x, f x ∂μ) :
    IsProbabilityMeasure (μ.withDensity fun x => ENNReal.ofReal (f x / ∫ y, f y ∂μ)) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hi.div_const _)
      (Eventually.of_forall fun x => div_nonneg (hn x) hp.le),
    integral_div, div_self hp.ne', ENNReal.ofReal_one]

theorem circularLaw_isProbabilityMeasure {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) :
    IsProbabilityMeasure (circularLaw β N) :=
  isProbabilityMeasure_normalized (integrable_circularWeight hβ N) (circularWeight_nonneg β)
    (circularZ_pos hβ N)

theorem jacobiLaw_isProbabilityMeasure {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (N : ℕ) :
    IsProbabilityMeasure (jacobiLaw β δ N) :=
  isProbabilityMeasure_normalized (integrable_jacobiWeight hβ hδ N) (jacobiWeight_nonneg β δ)
    (jacobiZ_pos hβ hδ N)

theorem circularLaw_ac (β : ℝ) (N : ℕ) : circularLaw β N ≪ anglesVolume N :=
  withDensity_absolutelyContinuous _ _

theorem jacobiLaw_ac (β δ : ℝ) (N : ℕ) : jacobiLaw β δ N ≪ anglesVolume N :=
  withDensity_absolutelyContinuous _ _

theorem characteristic_one_ne_zero_ae (N : ℕ) :
    ∀ᵐ θ ∂anglesVolume N, characteristic θ 1 ≠ 0 := by
  have hs : ∀ᵐ θ ∂anglesVolume N, θ ∈ (Set.pi Set.univ fun _ : Fin N => angleInterval) := by
    rw [anglesVolume_eq_restrict]
    exact ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ico)
  have hz : ∀ᵐ θ ∂anglesVolume N, ∀ j : Fin N, θ j ≠ 0 := by
    exact ae_all_iff.mpr fun j => Measure.ae_eval_ne (fun _ : Fin N => angleVolume) j 0
  filter_upwards [hs, hz] with θ hθ hzero
  exact characteristic_one_ne_zero_of_chart (fun j => hθ j (mem_univ j)) hzero

theorem integral_circularLaw {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) (f : Angles N → ℝ) :
    (∫ θ, f θ ∂circularLaw β N) =
      (∫ θ, circularWeight β θ * f θ ∂anglesVolume N) / circularZ β N := by
  unfold circularLaw
  rw [integral_withDensity_eq_integral_toReal_smul (by
    exact ((continuous_circularWeight hβ N).measurable.div_const _).ennreal_ofReal)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (div_nonneg (circularWeight_nonneg β _) (circularZ_pos hβ N).le),
    smul_eq_mul, div_mul_eq_mul_div]
  exact integral_div _ _

theorem integral_jacobiLaw {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (N : ℕ) (f : Angles N → ℝ) :
    (∫ θ, f θ ∂jacobiLaw β δ N) =
      (∫ θ, jacobiWeight β δ θ * f θ ∂anglesVolume N) / jacobiZ β δ N := by
  unfold jacobiLaw
  rw [integral_withDensity_eq_integral_toReal_smul (by
    exact ((continuous_jacobiWeight hβ hδ N).measurable.div_const _).ennreal_ofReal)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (div_nonneg (jacobiWeight_nonneg β δ _) (jacobiZ_pos hβ hδ N).le),
    smul_eq_mul, div_mul_eq_mul_div]
  exact integral_div _ _

end SineBetaMom

end
