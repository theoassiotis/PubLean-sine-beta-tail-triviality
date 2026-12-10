module

public import SineBetaTailTriviality.Mixing
public import SineBetaTailTriviality.CountClusterBridge
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaTailTriviality

open SineBetaDLR

/-- The count vector in a finite family of rational intervals. -/
noncomputable def rationalCountVector {p : ℕ} (I : Fin p → RationalInterval)
    (γ : Configuration) : Fin p → ℕ := fun i => γ.count (I i).carrier

theorem measurable_rationalCountVector {p : ℕ} (I : Fin p → RationalInterval) :
    Measurable (rationalCountVector I) :=
  measurable_pi_iff.mpr fun _ => Configuration.measurable_count measurableSet_Ico

/-- A prescribed simultaneous count in the intervals. -/
def rationalCountAtom {p : ℕ} (I : Fin p → RationalInterval) (a : Fin p → ℕ) : Set Configuration :=
  {γ | rationalCountVector I γ = a}

theorem measurableSet_rationalCountAtom {p : ℕ} (I : Fin p → RationalInterval)
    (a : Fin p → ℕ) : MeasurableSet (rationalCountAtom I a) :=
  measurable_rationalCountVector I (measurableSet_singleton a)

/-- Qualitative decoupling of finite count vectors. It suffices to check every
individual pair of count vectors and the simultaneous translation by `-t`. -/
def JointRationalCountAtomDecay (P : PointProcess) : Prop :=
  ∀ (p q : ℕ) (I : Fin p → RationalInterval) (J : Fin q → RationalInterval),
    Pairwise (fun i j => Disjoint (I i).carrier (I j).carrier) →
    Pairwise (fun i j => Disjoint (J i).carrier (J j).carrier) →
    ∀ (a : Fin p → ℕ) (b : Fin q → ℕ),
      Tendsto (fun t : ℝ => (P : Measure Configuration).real
        (rationalCountAtom I a ∩ translate (-t) ⁻¹' rationalCountAtom J b)) atTop
        (𝓝 ((P : Measure Configuration).real (rationalCountAtom I a) *
          (P : Measure Configuration).real (rationalCountAtom J b)))

/-- Probability-valued count-vector limits also give the real-valued
coefficient limit used by the finite truncation. -/
theorem jointRationalCountAtomDecay_of_ennreal {P : PointProcess}
    (hAtoms : ∀ (p q : ℕ) (I : Fin p → RationalInterval) (J : Fin q → RationalInterval),
      Pairwise (fun i j => Disjoint (I i).carrier (I j).carrier) →
      Pairwise (fun i j => Disjoint (J i).carrier (J j).carrier) →
      ∀ (a : Fin p → ℕ) (b : Fin q → ℕ),
        Tendsto (fun t : ℝ => (P : Measure Configuration)
          (rationalCountAtom I a ∩ translate (-t) ⁻¹' rationalCountAtom J b)) atTop
          (𝓝 ((P : Measure Configuration) (rationalCountAtom I a) *
            (P : Measure Configuration) (rationalCountAtom J b)))) : JointRationalCountAtomDecay P := by
  intro p q I J hI hJ a b
  have hFinite := ENNReal.mul_ne_top
    (measure_ne_top (P : Measure Configuration) (rationalCountAtom I a))
    (measure_ne_top (P : Measure Configuration) (rationalCountAtom J b))
  have h := (ENNReal.tendsto_toReal hFinite).comp (hAtoms p q I J hI hJ a b)
  simpa only [Function.comp_def, measureReal_def, ENNReal.toReal_mul] using h

/-- Configurations for which all of the chosen interval counts are below `m`. -/
def rationalCountVectorsBelow {p : ℕ} (I : Fin p → RationalInterval) (m : ℕ) : Set Configuration :=
  {γ | ∀ i, rationalCountVector I γ i < m}

private theorem measurableSet_rationalCountVectorsBelow {p : ℕ} (I : Fin p → RationalInterval) (m : ℕ) :
    MeasurableSet (rationalCountVectorsBelow I m) := by
  simp only [rationalCountVectorsBelow, ofPred_forall]
  exact .iInter fun i => measurableSet_lt
    ((measurable_pi_apply i).comp (measurable_rationalCountVector I)) measurable_const

/-- Keep the count product on the finite set of count vectors below `m`. -/
noncomputable def countProductTruncation {p : ℕ} (I : Fin p → RationalInterval) (m : ℕ) :
    Configuration → ℝ := (rationalCountVectorsBelow I m).indicator (countProduct I)

theorem measurable_countProductTruncation {p : ℕ} (I : Fin p → RationalInterval) (m : ℕ) :
    Measurable (countProductTruncation I m) :=
  (measurable_countProduct I).indicator (measurableSet_rationalCountVectorsBelow I m)

theorem countProductTruncation_memLp_two {P : PointProcess} (hMoment : LocalCountExponentialMoment P)
    {p : ℕ} (I : Fin p → RationalInterval)
    (hI : Pairwise (fun i j => Disjoint (I i).carrier (I j).carrier)) (m : ℕ) :
    MemLp (countProductTruncation I m) 2 (P : Measure Configuration) :=
  (countProduct_memLp_two hMoment I hI).indicator (measurableSet_rationalCountVectorsBelow I m).nullMeasurableSet

/-- The finite-vector truncations converge in L² under the same local moment
used in the correlation proof. -/
theorem countProductTruncation_tendsto_L2 {P : PointProcess} (hMoment : LocalCountExponentialMoment P)
    {p : ℕ} (I : Fin p → RationalInterval)
    (hI : Pairwise (fun i j => Disjoint (I i).carrier (I j).carrier)) :
    Tendsto (fun m => (countProductTruncation_memLp_two hMoment I hI m).toLp (countProductTruncation I m))
      atTop (𝓝 ((countProduct_memLp_two hMoment I hI).toLp (countProduct I))) := by
  let μ := (P : Measure Configuration)
  have hSq : Tendsto (fun m => ∫ γ, (countProductTruncation I m γ - countProduct I γ) ^ 2 ∂μ)
      atTop (𝓝 0) := by
    have hd := tendsto_integral_of_dominated_convergence
      (μ := μ) (bound := fun γ => (countProduct I γ) ^ 2) (f := fun _ => (0 : ℝ))
      (fun m => (((measurable_countProductTruncation I m).sub
        (measurable_countProduct I)).pow_const 2).aestronglyMeasurable)
      (countProduct_memLp_two hMoment I hI).integrable_sq
      (fun m => ae_of_all _ (fun γ => by
        change |(countProductTruncation I m γ - countProduct I γ) ^ 2| ≤ _
        rw [abs_of_nonneg (sq_nonneg _)]
        by_cases hγ : γ ∈ rationalCountVectorsBelow I m
        · simpa [countProductTruncation, hγ] using sq_nonneg (countProduct I γ)
        · simp [countProductTruncation, hγ])) ?_
    · simpa using hd
    · apply ae_of_all _
      intro γ
      have hBound : ∀ᶠ m in atTop, γ ∈ rationalCountVectorsBelow I m := by
        filter_upwards [eventually_ge_atTop ((∑ i, rationalCountVector I γ i) + 1)] with m hm
        intro i
        exact (lt_of_le_of_lt (Finset.single_le_sum (fun j _ => Nat.zero_le (rationalCountVector I γ j))
          (Finset.mem_univ i)) (Nat.lt_succ_self _)).trans_le hm
      apply tendsto_const_nhds.congr'
      filter_upwards [hBound] with m hm
      simp [countProductTruncation, hm]
  have hNormSq (m : ℕ) :
      ‖(countProductTruncation_memLp_two hMoment I hI m).toLp (countProductTruncation I m) -
        (countProduct_memLp_two hMoment I hI).toLp (countProduct I)‖ ^ 2 =
        ∫ γ, (countProductTruncation I m γ - countProduct I γ) ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, ← MemLp.toLp_sub, inner_toLp_eq_integral_mul]
    congr 1
    funext γ
    simp only [Pi.sub_apply, pow_two]
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hSq
  simp_rw [← hNormSq] at hs
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero, dist_eq_norm] using hs

private def underlyingCounts {p m : ℕ} (a : Fin p → Fin m) : Fin p → ℕ := fun i => (a i).val

private noncomputable def countVectorWeight {p m : ℕ} (a : Fin p → Fin m) : ℝ :=
  ∏ i, (underlyingCounts a i : ℝ)

private theorem underlyingCounts_injective (p m : ℕ) :
    Function.Injective (@underlyingCounts p m) := by
  intro a b h
  funext i
  exact Fin.ext (congrFun h i)

private theorem countProductTruncation_eq_atom_sum {p : ℕ} (I : Fin p → RationalInterval)
    (m : ℕ) (γ : Configuration) :
    countProductTruncation I m γ = ∑ a : Fin p → Fin m,
      (rationalCountAtom I (underlyingCounts a)).indicator (fun _ => countVectorWeight a) γ := by
  classical
  by_cases hγ : γ ∈ rationalCountVectorsBelow I m
  · let a : Fin p → Fin m := fun i => ⟨rationalCountVector I γ i, hγ i⟩
    have ha : γ ∈ rationalCountAtom I (underlyingCounts a) := rfl
    rw [countProductTruncation, indicator_of_mem hγ, Finset.sum_eq_single a,
      indicator_of_mem ha]
    · rfl
    · intro b _ hb
      apply indicator_of_notMem (s := rationalCountAtom I (underlyingCounts b))
      intro h
      exact hb (underlyingCounts_injective p m (h.symm.trans ha))
    · simp
  · rw [countProductTruncation, indicator_of_notMem hγ]
    symm
    apply Finset.sum_eq_zero
    intro a _
    apply indicator_of_notMem (s := rationalCountAtom I (underlyingCounts a))
    intro ha
    apply hγ
    intro i
    exact (congrFun ha i).symm ▸ (a i).isLt

private theorem integral_countProductTruncation_eq_atom_sum {P : PointProcess}
    {p : ℕ} (I : Fin p → RationalInterval) (m : ℕ) :
    (∫ γ, countProductTruncation I m γ ∂(P : Measure Configuration)) =
      ∑ a : Fin p → Fin m,
        countVectorWeight a * (P : Measure Configuration).real (rationalCountAtom I (underlyingCounts a)) := by
  simp_rw [countProductTruncation_eq_atom_sum I m]
  rw [integral_finsetSum _ (fun a _ => (integrable_const _).indicator
    (measurableSet_rationalCountAtom I (underlyingCounts a)))]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_indicator_const _ (measurableSet_rationalCountAtom I (underlyingCounts a)), smul_eq_mul, mul_comm]

private theorem integral_countProductTruncation_mul_eq_atom_sum {P : PointProcess}
    {p q : ℕ} (I : Fin p → RationalInterval) (J : Fin q → RationalInterval) (m : ℕ) (t : ℝ) :
    (∫ γ, countProductTruncation I m γ * countProductTruncation J m (translate (-t) γ)
      ∂(P : Measure Configuration)) =
      ∑ a : Fin p → Fin m, ∑ b : Fin q → Fin m, countVectorWeight a * countVectorWeight b *
        (P : Measure Configuration).real (rationalCountAtom I (underlyingCounts a) ∩
          translate (-t) ⁻¹' rationalCountAtom J (underlyingCounts b)) := by
  classical
  let A (a : Fin p → Fin m) := rationalCountAtom I (underlyingCounts a)
  let B (b : Fin q → Fin m) := translate (-t) ⁻¹' rationalCountAtom J (underlyingCounts b)
  let C (a : Fin p → Fin m) (b : Fin q → Fin m) := A a ∩ B b
  have hC (a : Fin p → Fin m) (b : Fin q → Fin m) : MeasurableSet (C a b) :=
    (measurableSet_rationalCountAtom I (underlyingCounts a)).inter
      ((Configuration.measurable_translate (-(-t))) (measurableSet_rationalCountAtom J (underlyingCounts b)))
  have hPoint (γ : Configuration) :
      countProductTruncation I m γ * countProductTruncation J m (translate (-t) γ) =
        ∑ a : Fin p → Fin m, ∑ b : Fin q → Fin m,
          (C a b).indicator (fun _ => countVectorWeight a * countVectorWeight b) γ := by
    rw [countProductTruncation_eq_atom_sum I m, countProductTruncation_eq_atom_sum J m, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    change (A a).indicator (fun _ => countVectorWeight a) γ *
      (rationalCountAtom J (underlyingCounts b)).indicator (fun _ => countVectorWeight b)
        (translate (-t) γ) = _
    by_cases ha : γ ∈ A a <;> by_cases hb : γ ∈ B b
      <;> have hb' : translate (-t) γ ∈ rationalCountAtom J (underlyingCounts b) ↔ γ ∈ B b := Iff.rfl
      <;> simp [ha, hb, C, hb']
  simp_rw [hPoint]
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ =>
    (integrable_const _).indicator (hC a b)))]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_finsetSum _ (fun b _ => (integrable_const _).indicator (hC a b))]
  apply Finset.sum_congr rfl
  intro b _
  rw [integral_indicator_const _ (hC a b), smul_eq_mul, mul_comm]

/-- Atomwise convergence gives the exact product limit for each finite truncation. -/
theorem countProductTruncation_cluster_of_joint_count_atoms {P : PointProcess}
    (hAtoms : JointRationalCountAtomDecay P) {p q : ℕ}
    (I : Fin p → RationalInterval) (J : Fin q → RationalInterval)
    (hI : Pairwise (fun i j => Disjoint (I i).carrier (I j).carrier))
    (hJ : Pairwise (fun i j => Disjoint (J i).carrier (J j).carrier)) (m : ℕ) :
    Tendsto (fun t : ℝ => ∫ γ, countProductTruncation I m γ *
      countProductTruncation J m (translate (-t) γ) ∂(P : Measure Configuration)) atTop
      (𝓝 ((∫ γ, countProductTruncation I m γ ∂(P : Measure Configuration)) *
        ∫ γ, countProductTruncation J m γ ∂(P : Measure Configuration))) := by
  simp_rw [integral_countProductTruncation_mul_eq_atom_sum, integral_countProductTruncation_eq_atom_sum]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  apply tendsto_finsetSum
  intro a _
  apply tendsto_finsetSum
  intro b _
  have h := (tendsto_const_nhds (x := countVectorWeight a * countVectorWeight b)).mul
    (hAtoms p q I J hI hJ (underlyingCounts a) (underlyingCounts b))
  convert h using 1
  congr 1
  ring

/-- Atomwise qualitative clustering suffices for the paper's count-product
clustering. The two truncated observables converge in L², and stationarity
makes the Cauchy--Schwarz coefficient error uniform in translation. -/
theorem countClusterDecay_of_joint_count_atoms {P : PointProcess} (hStationary : IsStationary P)
    (hMoment : LocalCountExponentialMoment P) (hAtoms : JointRationalCountAtomDecay P) :
    CountClusterDecay P := by
  intro p q I J hI hJ
  let f := (countProduct_memLp_two hMoment I hI).toLp (countProduct I)
  let g := (countProduct_memLp_two hMoment J hJ).toLp (countProduct J)
  let F (m : ℕ) := (countProductTruncation_memLp_two hMoment I hI m).toLp (countProductTruncation I m)
  let G (m : ℕ) := (countProductTruncation_memLp_two hMoment J hJ m).toLp (countProductTruncation J m)
  have hF : Tendsto F atTop (𝓝 f) := countProductTruncation_tendsto_L2 hMoment I hI
  have hG : Tendsto G atTop (𝓝 g) := countProductTruncation_tendsto_L2 hMoment J hJ
  have hLim : Tendsto (fun t : ℝ => inner ℝ f (l2Translate hStationary t g)) atTop
      (𝓝 (l2Mean f * l2Mean g)) := by
    apply (tendstoUniformly_l2_coefficients hStationary hF hG).tendsto_of_eventually_tendsto
      (L := fun m => l2Mean (F m) * l2Mean (G m))
    · apply Eventually.of_forall
      intro m
      simpa only [F, G, l2Translate_toLp_correlation, l2Mean_toLp] using
        countProductTruncation_cluster_of_joint_count_atoms hAtoms I J hI hJ m
    · exact (hF.inner (𝕜 := ℝ) tendsto_const_nhds).mul
        (hG.inner (𝕜 := ℝ) tendsto_const_nhds)
  simpa only [f, g, l2Translate_toLp_correlation, l2Mean_toLp] using hLim

/-- The same simultaneous count event for intervals with real endpoints. -/
def intervalCountAtom {p : ℕ} (I : Fin p → ClusterInterval) (a : Fin p → ℕ) : Set Configuration :=
  {γ | (fun i => γ.count (I i).carrier) = a}

theorem measurableSet_intervalCountAtom {p : ℕ} (I : Fin p → ClusterInterval)
    (a : Fin p → ℕ) : MeasurableSet (intervalCountAtom I a) :=
  (measurable_pi_iff.mpr fun i => Configuration.measurable_count (I i).measurableSet_carrier)
    (measurableSet_singleton a)

@[simp] theorem intervalCountAtom_ofRational {p : ℕ} (I : Fin p → RationalInterval) (a : Fin p → ℕ) :
    intervalCountAtom (fun i => ClusterInterval.ofRational (I i)) a = rationalCountAtom I a := rfl

theorem preimage_translate_intervalCountAtom {p : ℕ} (I : Fin p → ClusterInterval)
    (a : Fin p → ℕ) (s : ℝ) : Configuration.translate s ⁻¹' intervalCountAtom I a =
      intervalCountAtom (fun i => (I i).shift s) a := by
  ext γ
  simp only [mem_preimage, intervalCountAtom, mem_ofPred_eq, ClusterInterval.count_translate]

theorem preimage_dilate_intervalCountAtom {p : ℕ} (I : Fin p → ClusterInterval)
    (a : Fin p → ℕ) (c : ℝ) (hc : 0 < c) :
    Configuration.dilate c hc ⁻¹' intervalCountAtom (fun i => (I i).scale c hc) a =
      intervalCountAtom I a := by
  ext γ
  simp only [mem_preimage, intervalCountAtom, mem_ofPred_eq, ClusterInterval.count_dilate]

private theorem measureReal_preimage_translate {P : PointProcess} (hP : IsStationary P)
    (s : ℝ) {A : Set Configuration} (hA : MeasurableSet A) :
    (P : Measure Configuration).real (Configuration.translate s ⁻¹' A) =
      (P : Measure Configuration).real A := by
  simp only [measureReal_def]
  rw [← Measure.map_apply (Configuration.measurable_translate s) hA, hP s]

/-- The joint count probability with the right interval family displaced by `t`. -/
noncomputable def intervalJointCountAtomProbability (μ : Measure Configuration) {p q : ℕ}
    (I : Fin p → ClusterInterval) (J : Fin q → ClusterInterval) (a : Fin p → ℕ) (b : Fin q → ℕ)
    (t : ℝ) : ℝ :=
  μ.real (intervalCountAtom I a ∩ intervalCountAtom (fun j => (J j).shift t) b)

/-- A raw joint-atom limit only on opposite half-lines. The empty-vector
cases in the normalized formulation follow directly from stationarity. -/
def RawOppositeHalfLineJointCountAtomDecay (μ : Measure Configuration) : Prop :=
  ∀ (p q : ℕ), 0 < p → 0 < q →
    ∀ (I : Fin p → ClusterInterval) (J : Fin q → ClusterInterval),
      Pairwise (fun i j => Disjoint (I i).carrier (I j).carrier) →
      Pairwise (fun i j => Disjoint (J i).carrier (J j).carrier) →
      (∀ i, (I i).upper ≤ 0) → (∀ j, 0 ≤ (J j).lower) →
      ∀ (a : Fin p → ℕ) (b : Fin q → ℕ),
        Tendsto (intervalJointCountAtomProbability μ I J a b) atTop
          (𝓝 (μ.real (intervalCountAtom I a) * μ.real (intervalCountAtom J b)))

private theorem measureReal_intervalCountAtom_dilate (μ : Measure Configuration)
    {p : ℕ} (I : Fin p → ClusterInterval) (a : Fin p → ℕ) (c : ℝ) (hc : 0 < c) :
    (μ.map (Configuration.dilate c hc)).real (intervalCountAtom (fun i => (I i).scale c hc) a) =
      μ.real (intervalCountAtom I a) := by
  simp only [measureReal_def, Measure.map_apply (Configuration.measurable_dilate hc)
    (measurableSet_intervalCountAtom _ _), preimage_dilate_intervalCountAtom]

private theorem measureReal_intervalCountAtom_shift {P : PointProcess} (hP : IsStationary P)
    {p : ℕ} (I : Fin p → ClusterInterval) (a : Fin p → ℕ) (s : ℝ) :
    (P : Measure Configuration).real (intervalCountAtom (fun i => (I i).shift s) a) =
      (P : Measure Configuration).real (intervalCountAtom I a) := by
  rw [← preimage_translate_intervalCountAtom, measureReal_preimage_translate hP s
    (measurableSet_intervalCountAtom I a)]

theorem intervalJointCountAtomProbability_dilate (μ : Measure Configuration) {p q : ℕ}
    (I : Fin p → ClusterInterval) (J : Fin q → ClusterInterval) (a : Fin p → ℕ) (b : Fin q → ℕ)
    (c : ℝ) (hc : 0 < c) (t : ℝ) :
    intervalJointCountAtomProbability (μ.map (Configuration.dilate c hc))
      (fun i => (I i).scale c hc) (fun j => (J j).scale c hc) a b (c * t) =
        intervalJointCountAtomProbability μ I J a b t := by
  unfold intervalJointCountAtomProbability
  simp_rw [ClusterInterval.scale_shift]
  have hA := (measurableSet_intervalCountAtom (fun i => (I i).scale c hc) a).inter
    (measurableSet_intervalCountAtom (fun j => ((J j).shift t).scale c hc) b)
  simp only [measureReal_def, Measure.map_apply (Configuration.measurable_dilate hc) hA,
    preimage_inter, preimage_dilate_intervalCountAtom]

theorem intervalJointCountAtomProbability_shift_left_right {P : PointProcess} (hP : IsStationary P)
    {p q : ℕ} (I : Fin p → ClusterInterval) (J : Fin q → ClusterInterval)
    (a : Fin p → ℕ) (b : Fin q → ℕ) (s u t : ℝ) :
    intervalJointCountAtomProbability (P : Measure Configuration)
      (fun i => (I i).shift s) (fun j => (J j).shift u) a b t =
        intervalJointCountAtomProbability (P : Measure Configuration) I J a b (t + u - s) := by
  unfold intervalJointCountAtomProbability
  have he (j : Fin q) : ((J j).shift (t + u - s)).shift s = ((J j).shift u).shift t := by
    rw [ClusterInterval.shift_shift, ClusterInterval.shift_shift]
    congr 1
    ring
  have hA := (measurableSet_intervalCountAtom I a).inter
    (measurableSet_intervalCountAtom (fun j => (J j).shift (t + u - s)) b)
  have h := measureReal_preimage_translate hP s hA
  simpa only [preimage_inter, preimage_translate_intervalCountAtom, he] using h

/-- The affine displacement from the paper's normalization rearranges the
raw atom probability with no additional constants. -/
theorem raw_joint_count_atom_rearrangement {P : PointProcess} (hP : IsStationary P)
    {p q : ℕ} (I : Fin p → ClusterInterval) (J : Fin q → ClusterInterval)
    (a : Fin p → ℕ) (b : Fin q → ℕ) (c : ℝ) (hc : 0 < c) (R t : ℝ) :
    intervalJointCountAtomProbability ((P : Measure Configuration).map (Configuration.dilate c hc))
      (fun i => ((I i).shift (-R)).scale c hc) (fun j => ((J j).shift R).scale c hc) a b
        (c * (t - 2 * R)) = intervalJointCountAtomProbability (P : Measure Configuration) I J a b t := by
  rw [intervalJointCountAtomProbability_dilate, intervalJointCountAtomProbability_shift_left_right hP]
  congr 1
  ring

/-- Opposite-half-line clustering of raw count atoms at any positive scale
gives the normalized count-atom limit used by `CountClusterDecay`. -/
theorem jointRationalCountAtomDecay_of_raw_opposite_halfLine {P : PointProcess} (hP : IsStationary P)
    (c : ℝ) (hc : 0 < c)
    (hRaw : RawOppositeHalfLineJointCountAtomDecay
      ((P : Measure Configuration).map (Configuration.dilate c hc))) : JointRationalCountAtomDecay P := by
  intro p q I J hI hJ a b
  by_cases hp : p = 0
  · subst p
    have hA : rationalCountAtom I a = univ := by
      ext γ
      simp [rationalCountAtom, Subsingleton.elim (rationalCountVector I γ) a]
    have hOne : (P : Measure Configuration).real univ = 1 := by
      simp [measureReal_def]
    simp only [hA, univ_inter, translate, neg_neg, hOne, one_mul]
    simp_rw [measureReal_preimage_translate hP _ (measurableSet_rationalCountAtom J b)]
    exact tendsto_const_nhds
  by_cases hq : q = 0
  · subst q
    have hB : rationalCountAtom J b = univ := by
      ext γ
      simp [rationalCountAtom, Subsingleton.elim (rationalCountVector J γ) b]
    have hOne : (P : Measure Configuration).real univ = 1 := by
      simp [measureReal_def]
    simp only [hB, preimage_univ, inter_univ, hOne, mul_one]
    exact tendsto_const_nhds
  let I' : Fin p → ClusterInterval := fun i => ClusterInterval.ofRational (I i)
  let J' : Fin q → ClusterInterval := fun j => ClusterInterval.ofRational (J j)
  let A : ℝ := ∑ i, |(I' i).upper|
  let B : ℝ := ∑ j, |(J' j).lower|
  let R := 1 + A + B
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hLeft (i : Fin p) : (I' i).upper ≤ R := by
    have hh : |(I' i).upper| ≤ A := Finset.single_le_sum (f := fun i : Fin p => |(I' i).upper|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have hh' := le_abs_self (I' i).upper
    dsimp [R]
    linarith
  have hRight (j : Fin q) : -R ≤ (J' j).lower := by
    have hh : |(J' j).lower| ≤ B := Finset.single_le_sum (f := fun j : Fin q => |(J' j).lower|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have hh' := neg_abs_le (J' j).lower
    dsimp [R]
    linarith
  have hLimit := hRaw p q (Nat.pos_of_ne_zero hp) (Nat.pos_of_ne_zero hq)
    (fun i => ((I' i).shift (-R)).scale c hc) (fun j => ((J' j).shift R).scale c hc)
    (fun i j hij => ClusterInterval.disjoint_scale (ClusterInterval.disjoint_shift
      (I := I' i) (J := I' j) (hI hij) (-R)) c hc)
    (fun i j hij => ClusterInterval.disjoint_scale (ClusterInterval.disjoint_shift
      (I := J' i) (J := J' j) (hJ hij) R) c hc)
    (fun i => mul_nonpos_of_nonneg_of_nonpos hc.le (by
      dsimp [ClusterInterval.scale, ClusterInterval.shift]
      linarith [hLeft i]))
    (fun j => mul_nonneg hc.le (by
      dsimp [ClusterInterval.scale, ClusterInterval.shift]
      linarith [hRight j])) a b
  have h := hLimit.comp (raw_cluster_displacement_tendsto c hc R)
  simp only [Function.comp_def, raw_joint_count_atom_rearrangement hP,
    measureReal_intervalCountAtom_dilate, measureReal_intervalCountAtom_shift hP] at h
  simpa only [intervalJointCountAtomProbability, ← preimage_translate_intervalCountAtom,
    I', J', intervalCountAtom_ofRational, translate, neg_neg] using h

theorem countClusterDecay_of_raw_joint_count_atoms {P : PointProcess} (hP : IsStationary P)
    (hMoment : LocalCountExponentialMoment P) (c : ℝ) (hc : 0 < c)
    (hRaw : RawOppositeHalfLineJointCountAtomDecay
      ((P : Measure Configuration).map (Configuration.dilate c hc))) : CountClusterDecay P :=
  countClusterDecay_of_joint_count_atoms hP hMoment (jointRationalCountAtomDecay_of_raw_opposite_halfLine hP c hc hRaw)

end SineBetaTailTriviality

end
