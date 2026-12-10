module

public import SineBetaDLR.CyclicGapConvexPotential
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Tilted

@[expose] public section

open Set Filter MeasureTheory
open scoped Classical BigOperators Topology RealInnerProductSpace

namespace SineBetaDLR
noncomputable section

/-- The sum of coordinates as a continuous linear functional on Euclidean space. -/
def gapEuclideanSum (n : ℕ) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  ∑ i : Fin n, PiLp.proj 2 (fun _ : Fin n => ℝ) i

@[simp] theorem gapEuclideanSum_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    gapEuclideanSum n x = ∑ i : Fin n, x.ofLp i := by
  simp [gapEuclideanSum]

/-- The Euclidean tangent space of the affine hyperplane of circumference n. -/
def gapTangentSpace (n : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  (gapEuclideanSum n).ker

theorem isClosed_gapTangentSpace (n : ℕ) :
    IsClosed (gapTangentSpace n : Set (EuclideanSpace ℝ (Fin n))) :=
  (gapEuclideanSum n).isClosed_ker

@[simp] theorem gapTangentSpace_sum_zero {n : ℕ} (x : gapTangentSpace n) :
    ∑ i : Fin n, x.val.ofLp i = 0 := by
  have h : gapEuclideanSum n x.val = 0 := x.property
  simpa using h

/-- Translating by the all-one vector identifies the tangent space with the
affine hyperplane of total gap length n. -/
def gapAffine (n : ℕ) (x : gapTangentSpace n) : Fin n → ℝ :=
  fun i => x.val.ofLp i + 1

@[simp] theorem gapAffine_apply (n : ℕ) (x : gapTangentSpace n) (i : Fin n) :
    gapAffine n x i = x.val.ofLp i + 1 := rfl

@[simp] theorem gapAffine_sum (n : ℕ) (x : gapTangentSpace n) :
    ∑ i, gapAffine n x i = (n : ℝ) := by
  simp [gapAffine, Finset.sum_add_distrib]

theorem isClosedEmbedding_gapAffine (n : ℕ) : Topology.IsClosedEmbedding (gapAffine n) := by
  have h₁ := (isClosed_gapTangentSpace n).isClosedEmbedding_subtypeVal
  have h₂ := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).toHomeomorph.isClosedEmbedding
  have h₃ := (Homeomorph.addRight (1 : Fin n → ℝ)).isClosedEmbedding
  exact h₃.comp (h₂.comp h₁)

theorem continuous_gapAffine (n : ℕ) : Continuous (gapAffine n) :=
  (isClosedEmbedding_gapAffine n).continuous

theorem measurableEmbedding_gapAffine (n : ℕ) : MeasurableEmbedding (gapAffine n) :=
  (isClosedEmbedding_gapAffine n).measurableEmbedding

/-- The inverse affine chart on vectors of total gap length n. -/
def gapAffineInv {n : ℕ} (x : Fin n → ℝ) (hx : ∑ i, x i = (n : ℝ)) : gapTangentSpace n :=
  ⟨WithLp.toLp 2 (fun i => x i - 1), by
    change gapEuclideanSum n (WithLp.toLp 2 (fun i => x i - 1)) = 0
    simp [Finset.sum_sub_distrib, hx]⟩

@[simp] theorem gapAffine_gapAffineInv {n : ℕ} (x : Fin n → ℝ)
    (hx : ∑ i, x i = (n : ℝ)) : gapAffine n (gapAffineInv x hx) = x := by
  ext i
  simp [gapAffineInv]

theorem range_gapAffine (n : ℕ) : range (gapAffine n) = {x | ∑ i, x i = (n : ℝ)} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact gapAffine_sum n y
  · intro hx
    exact ⟨gapAffineInv x hx, gapAffine_gapAffineInv x hx⟩

/-- The open positive simplex in the translated Euclidean coordinates. -/
def affinePositiveGapSimplex (n : ℕ) : Set (gapTangentSpace n) :=
  gapAffine n ⁻¹' positiveGapSimplex n

/-- Compact closure container for the affine positive simplex. -/
def affineClosedGapSimplex (n : ℕ) : Set (gapTangentSpace n) :=
  gapAffine n ⁻¹' closedGapSimplex n

theorem isOpen_affinePositiveGapSimplex (n : ℕ) : IsOpen (affinePositiveGapSimplex n) := by
  have hSet : affinePositiveGapSimplex n = ⋂ i : Fin n, {x | 0 < gapAffine n x i} := by
    ext x
    change ((∀ i, 0 < gapAffine n x i) ∧ ∑ i, gapAffine n x i = (n : ℝ)) ↔ _
    simp only [gapAffine_sum, and_true, mem_iInter, mem_ofPred_eq]
  rw [hSet]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const ((continuous_apply i).comp (continuous_gapAffine n))

theorem zero_mem_affinePositiveGapSimplex (n : ℕ) : 0 ∈ affinePositiveGapSimplex n := by
  change gapAffine n 0 ∈ positiveGapSimplex n
  simp [positiveGapSimplex]

theorem isCompact_affineClosedGapSimplex (n : ℕ) : IsCompact (affineClosedGapSimplex n) :=
  (isClosedEmbedding_gapAffine n).isCompact_preimage (isCompact_closedGapSimplex n)

theorem volume_affinePositiveGapSimplex_ne_zero (n : ℕ) :
    volume (affinePositiveGapSimplex n) ≠ 0 :=
  ((isOpen_affinePositiveGapSimplex n).measure_pos volume ⟨0, zero_mem_affinePositiveGapSimplex n⟩).ne'

theorem volume_affinePositiveGapSimplex_lt_top (n : ℕ) :
    volume (affinePositiveGapSimplex n) < ⊤ :=
  lt_of_le_of_lt (measure_mono (preimage_mono (positiveGapSimplex_subset_closed n)))
    ((isCompact_affineClosedGapSimplex n).measure_lt_top (μ := volume))

theorem gapAffine_convexCombination {n : ℕ} (x y : gapTangentSpace n) {a b : ℝ}
    (hab : a + b = 1) :
    gapAffine n (a • x + b • y) = a • gapAffine n x + b • gapAffine n y := by
  ext i
  change a * x.val.ofLp i + b * y.val.ofLp i + 1 =
    a * (x.val.ofLp i + 1) + b * (y.val.ofLp i + 1)
  linarith only [hab]

/-- The cyclic interaction (69) in the Euclidean affine chart. -/
def affineGapEnergy {n : ℕ} [NeZero n] (β : ℝ) (x : gapTangentSpace n) : ℝ :=
  cyclicGapEnergy β (gapAffine n x)

/-- The +∞ extension at and outside the boundary in affine coordinates. -/
def affineGapEnergyExtended {n : ℕ} [NeZero n] (β : ℝ) (x : gapTangentSpace n) : EReal :=
  cyclicGapEnergyExtended β (gapAffine n x)

@[simp] theorem affineGapEnergyExtended_of_mem {n : ℕ} [NeZero n] (β : ℝ)
    {x : gapTangentSpace n} (hx : x ∈ affinePositiveGapSimplex n) :
    affineGapEnergyExtended β x = (affineGapEnergy β x : EReal) :=
  cyclicGapEnergyExtended_of_mem β hx

@[simp] theorem affineGapEnergyExtended_of_notMem {n : ℕ} [NeZero n] (β : ℝ)
    {x : gapTangentSpace n} (hx : x ∉ affinePositiveGapSimplex n) :
    affineGapEnergyExtended β x = ⊤ :=
  cyclicGapEnergyExtended_of_not_mem β hx

theorem affineGapEnergyExtended_finite_locus {n : ℕ} [NeZero n] (β : ℝ) :
    {x | affineGapEnergyExtended β x ≠ ⊤} = affinePositiveGapSimplex n := by
  ext x
  by_cases hx : x ∈ affinePositiveGapSimplex n <;> simp [hx]

theorem convexOn_affineGapEnergy {n : ℕ} [NeZero n] {β : ℝ} (hβ : 0 ≤ β) :
    ConvexOn ℝ (affinePositiveGapSimplex n) (affineGapEnergy β) := by
  have hConv := convexOn_cyclicGapEnergy (n := n) hβ
  constructor
  · intro x hx y hy a b ha hb hab
    change gapAffine n (a • x + b • y) ∈ positiveGapSimplex n
    rw [gapAffine_convexCombination x y hab]
    exact hConv.1 hx hy ha hb hab
  · intro x hx y hy a b ha hb hab
    simpa [affineGapEnergy, gapAffine_convexCombination x y hab] using hConv.2 hx hy ha hb hab

theorem convexOn_affineGapEnergyExtended_toReal {n : ℕ} [NeZero n] {β : ℝ} (hβ : 0 ≤ β) :
    ConvexOn ℝ {x : gapTangentSpace n | affineGapEnergyExtended β x ≠ ⊤}
      (fun x => (affineGapEnergyExtended β x).toReal) := by
  rw [affineGapEnergyExtended_finite_locus]
  exact (convexOn_affineGapEnergy hβ).congr fun x hx => by simp [hx]

theorem compactDomainPotential_affineGapEnergy {n : ℕ} [NeZero n]
    (hn : 2 ≤ n) {β : ℝ} (hβ : 0 < β) :
    CompactDomainPotential (@affineGapEnergyExtended n _ β) (affineClosedGapSimplex n)
      ((β/2) * (n : ℝ) * ((n-1 : ℕ) : ℝ) * (-Real.log 2)) := by
  have hP := compactDomainPotential_cyclicGapEnergyExtended (n := n) hn hβ
  refine ⟨isCompact_affineClosedGapSimplex n,
    hP.lowerSemicontinuous.comp (continuous_gapAffine n), fun x => hP.lower_bound (gapAffine n x),
    fun x hx => hP.outside (gapAffine n x) hx, ?_⟩
  exact ⟨0, affineGapEnergy β 0, affineGapEnergyExtended_of_mem β
    (zero_mem_affinePositiveGapSimplex n)⟩


/-- Linear part of the affine chart as a map into ordinary coordinate tuples. -/
def gapAffineLinear (n : ℕ) : gapTangentSpace n →L[ℝ] (Fin n → ℝ) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).toContinuousLinearMap.comp
    (gapTangentSpace n).subtypeL

theorem contDiff_gapAffine (n : ℕ) {k : WithTop ℕ∞} : ContDiff ℝ k (gapAffine n) := by
  change ContDiff ℝ k (fun x => gapAffineLinear n x + (1 : Fin n → ℝ))
  exact (gapAffineLinear n).contDiff.add contDiff_const

theorem measurable_affineGapEnergy {n : ℕ} [NeZero n] (β : ℝ) :
    Measurable (affineGapEnergy (n := n) β) := by
  have hm (i : Fin n) (k : ℕ) :
      Measurable (fun x : gapTangentSpace n => cyclicGapSum (gapAffine n x) i k) :=
    ((continuous_cyclicGapSum i k).comp (continuous_gapAffine n)).measurable
  have hterm (i : Fin n) (k : ℕ) :
      Measurable (fun x : gapTangentSpace n =>
        cyclicGapPotential n (cyclicGapSum (gapAffine n x) i k)) := by
    unfold cyclicGapPotential
    fun_prop
  exact (Finset.measurable_fun_sum _ (fun i _ =>
    Finset.measurable_fun_sum _ (fun k _ => hterm i k))).const_mul _

/-- The real-valued cyclic interaction is smooth on the open affine simplex. -/
theorem contDiffOn_affineGapEnergy {n : ℕ} [NeZero n] (β : ℝ) {r : ℕ∞} :
    ContDiffOn ℝ (r : WithTop ℕ∞) (affineGapEnergy β) (affinePositiveGapSimplex n) := by
  intro x hx
  have hPos := hx
  change gapAffine n x ∈ positiveGapSimplex n at hPos
  have hd (i : Fin n) (k : ℕ) (hk : k ∈ Finset.Icc 1 (n-1)) :
      ContDiffAt ℝ r (fun y : gapTangentSpace n =>
        cyclicGapPotential n (cyclicGapSum (gapAffine n y) i k)) x := by
    have hRange := Finset.mem_Icc.mp hk
    have hSin := cyclicGap_sin_pos (Nat.cast_pos.mpr (NeZero.pos n))
      (cyclicGapSum_mem_Ioo hPos.1 hPos.2 i (k := k) (by omega) (by omega))
    have hg : ContDiffAt ℝ r (fun y : gapTangentSpace n =>
        cyclicGapSum (gapAffine n y) i k) x := by
      unfold cyclicGapSum
      apply ContDiffAt.sum
      intro j hj
      exact (ContinuousLinearMap.proj (R := ℝ) (i+j)).contDiff.contDiffAt.comp x
        (contDiff_gapAffine n).contDiffAt
    have hTrig : ContDiffAt ℝ r (fun y : gapTangentSpace n =>
        2 * Real.sin ((Real.pi / n) * cyclicGapSum (gapAffine n y) i k)) x := by
      simpa only [smul_eq_mul] using ((hg.const_smul (Real.pi / n)).sin.const_smul (2 : ℝ))
    have hne : 2 * Real.sin ((Real.pi / n) * cyclicGapSum (gapAffine n x) i k) ≠ 0 :=
      (mul_pos (by norm_num) hSin).ne'
    exact ((hTrig.abs hne).log (abs_ne_zero.mpr hne)).neg
  exact ((ContDiffAt.sum (fun i (_ : i ∈ Finset.univ) =>
    ContDiffAt.sum (fun k hk => hd i k hk))).const_smul (β / 2)).contDiffWithinAt

/-- The gradient pairing on the affine tangent space is the paper's
directional derivative in the original gap coordinates. -/
theorem affineGapEnergy_gradient_pairing {n : ℕ} [NeZero n] (β : ℝ)
    {x : gapTangentSpace n} (hx : x ∈ affinePositiveGapSimplex n) (y : gapTangentSpace n) :
    ⟪gradient (affineGapEnergy β) x, y-x⟫ =
      cyclicGapEnergyDirectional β (gapAffine n x) (fun i => gapAffine n y i-gapAffine n x i) := by
  have hPos := hx
  change gapAffine n x ∈ positiveGapSimplex n at hPos
  have hD := ((contDiffOn_affineGapEnergy β (r := 1) x hx).contDiffAt
    ((isOpen_affinePositiveGapSimplex n).mem_nhds hx)).differentiableAt (by norm_num)
  have hlin : HasDerivAt (fun t : ℝ => x+t • (y-x)) (y-x) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (y-x)).const_add x
  have hD₁ := hD.hasGradientAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hlin (by simp)
  have hD₂ := hasDerivAt_cyclicGapEnergy_line β hPos.1 hPos.2
    (fun i => gapAffine n y i-gapAffine n x i)
  have hEq : (fun t : ℝ => affineGapEnergy β (x+t • (y-x))) =
      fun t : ℝ => cyclicGapEnergy β (fun i => gapAffine n x i+t*(gapAffine n y i-gapAffine n x i)) := by
    funext t
    unfold affineGapEnergy
    congr 1
    ext i
    change x.val.ofLp i + t * (y.val.ofLp i - x.val.ofLp i) + 1 =
      x.val.ofLp i + 1 + t * ((y.val.ofLp i + 1) - (x.val.ofLp i + 1))
    ring
  have hUniq := hD₁.unique (hEq.symm ▸ hD₂)
  simpa using hUniq

                                                                          
                                              
theorem affineGapEnergyBregman_eq_cyclicGapEnergyBregman {n : ℕ} [NeZero n] (β : ℝ)
    {x : gapTangentSpace n} (hx : x ∈ affinePositiveGapSimplex n) (y : gapTangentSpace n) :
    affineGapEnergy β y-affineGapEnergy β x-⟪gradient (affineGapEnergy β) x, y-x⟫ =
      cyclicGapEnergyBregman β (gapAffine n x) (gapAffine n y) := by
  rw [affineGapEnergy_gradient_pairing β hx y]
  rfl


/-- The affine-simplex Gibbs law in (70), as a probability tilt of its
intrinsic Lebesgue measure. -/
def affineGapGibbsLaw (β : ℝ) (n : ℕ) [NeZero n] : Measure (gapTangentSpace n) :=
  (volume.restrict (affinePositiveGapSimplex n)).tilted (fun z => -affineGapEnergy β z)

theorem integrable_affineGapGibbsWeight {n : ℕ} [NeZero n] {β : ℝ} (hβ : 0 ≤ β) :
    Integrable (fun z : gapTangentSpace n => Real.exp (-affineGapEnergy β z))
      (volume.restrict (affinePositiveGapSimplex n)) := by
  let _ : IsFiniteMeasure (volume.restrict (affinePositiveGapSimplex n)) :=
    isFiniteMeasure_restrict.mpr (volume_affinePositiveGapSimplex_lt_top n).ne
  let M := (β/2) * (n : ℝ) * ((n-1 : ℕ) : ℝ) * (-Real.log 2)
  refine (integrable_const (Real.exp (-M))).mono' (measurable_affineGapEnergy β).neg.exp.aestronglyMeasurable ?_
  exact ae_of_all _ fun z => by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (neg_le_neg (cyclicGapEnergy_global_lowerBound hβ (gapAffine n z)))

theorem affineGapGibbsLaw_isProbability {n : ℕ} [NeZero n] {β : ℝ} (hβ : 0 ≤ β) :
    IsProbabilityMeasure (affineGapGibbsLaw β n) := by
  let _ : NeZero (volume (affinePositiveGapSimplex n)) :=
    ⟨volume_affinePositiveGapSimplex_ne_zero n⟩
  exact isProbabilityMeasure_tilted (integrable_affineGapGibbsWeight hβ)

theorem ae_affineGapGibbsLaw_mem_positive {n : ℕ} [NeZero n] (β : ℝ) :
    ∀ᵐ z ∂affineGapGibbsLaw β n, z ∈ affinePositiveGapSimplex n :=
  (tilted_absolutelyContinuous _ _).ae_le
    (ae_restrict_mem (isOpen_affinePositiveGapSimplex n).measurableSet)

end
end SineBetaDLR
end
