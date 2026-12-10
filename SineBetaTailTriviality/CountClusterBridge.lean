module

public import SineBetaTailTriviality.ProofInputs
public import SineBetaDLR.DilationLaws
public import SineBetaDLR.VagueLocalConvergence
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SineBetaTailTriviality

open SineBetaDLR

/-- Real half-open intervals used for the raw-scale cluster estimate. -/
structure ClusterInterval where
  lower : ℝ
  upper : ℝ
  ordered : lower < upper

def ClusterInterval.carrier (I : ClusterInterval) : Set ℝ := Ico I.lower I.upper

def ClusterInterval.shift (I : ClusterInterval) (t : ℝ) : ClusterInterval :=
  ⟨I.lower+t, I.upper+t, by linarith [I.ordered]⟩

def ClusterInterval.scale (I : ClusterInterval) (c : ℝ) (hc : 0 < c) : ClusterInterval :=
  ⟨c*I.lower, c*I.upper, mul_lt_mul_of_pos_left I.ordered hc⟩

def ClusterInterval.ofRational (I : RationalInterval) : ClusterInterval :=
  ⟨I.lower, I.upper, by exact_mod_cast I.ordered⟩

@[simp] theorem ClusterInterval.ofRational_carrier (I : RationalInterval) :
    (ClusterInterval.ofRational I).carrier = I.carrier := rfl

theorem ClusterInterval.measurableSet_carrier (I : ClusterInterval) : MeasurableSet I.carrier :=
  measurableSet_Ico

theorem ClusterInterval.bounded_carrier (I : ClusterInterval) : Bornology.IsBounded I.carrier :=
  Metric.isBounded_Ico _ _

theorem ClusterInterval.count_translate (I : ClusterInterval) (t : ℝ) (γ : Configuration) :
    (γ.translate t).count I.carrier = γ.count (I.shift t).carrier := by
  unfold Configuration.count
  congr 2
  change (γ.measure.map (fun x : ℝ => x-t)) I.carrier = _
  have hf : Measurable (fun x : ℝ => x-t) := measurable_id.sub_const t
  rw [Measure.map_apply hf I.measurableSet_carrier]
  congr 1
  ext x
  change (I.lower ≤ x-t ∧ x-t < I.upper) ↔ (I.lower+t ≤ x ∧ x < I.upper+t)
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem ClusterInterval.count_dilate (I : ClusterInterval) (c : ℝ) (hc : 0 < c)
    (γ : Configuration) :
    (γ.dilate c hc).count (I.scale c hc).carrier = γ.count I.carrier := by
  unfold Configuration.count
  congr 2
  change (γ.measure.map (fun x : ℝ => c*x)) (I.scale c hc).carrier = _
  have hf : Measurable (fun x : ℝ => c*x) := measurable_id.const_mul c
  rw [Measure.map_apply hf (I.scale c hc).measurableSet_carrier]
  congr 1
  ext x
  exact and_congr (mul_le_mul_iff_right₀ hc) (mul_lt_mul_iff_right₀ hc)

noncomputable def intervalCountProduct {p : ℕ} (I : Fin p → ClusterInterval)
    (γ : Configuration) : ℝ := ∏ i, (γ.count (I i).carrier : ℝ)

theorem measurable_intervalCountProduct {p : ℕ} (I : Fin p → ClusterInterval) :
    Measurable (intervalCountProduct I) := by
  apply Finset.measurable_prod
  intro i _
  exact (measurable_of_countable (f := fun n : ℕ => (n : ℝ))).comp
    (Configuration.measurable_count (I i).measurableSet_carrier)

@[simp] theorem intervalCountProduct_ofRational {p : ℕ} (I : Fin p → RationalInterval)
    (γ : Configuration) : intervalCountProduct (fun i => ClusterInterval.ofRational (I i)) γ =
      countProduct I γ := rfl

theorem intervalCountProduct_translate {p : ℕ} (I : Fin p → ClusterInterval)
    (t : ℝ) (γ : Configuration) : intervalCountProduct I (γ.translate t) =
      intervalCountProduct (fun i => (I i).shift t) γ := by
  simp only [intervalCountProduct, ClusterInterval.count_translate]

theorem intervalCountProduct_dilate {p : ℕ} (I : Fin p → ClusterInterval)
    (c : ℝ) (hc : 0 < c) (γ : Configuration) :
    intervalCountProduct (fun i => (I i).scale c hc) (γ.dilate c hc) =
      intervalCountProduct I γ := by
  simp only [intervalCountProduct, ClusterInterval.count_dilate]

/-- Covariance of the two count products, with the right intervals moved by `t`. -/
noncomputable def intervalClusterCovariance (μ : Measure Configuration) {p q : ℕ}
    (I : Fin p → ClusterInterval) (J : Fin q → ClusterInterval) (t : ℝ) : ℝ :=
  (∫ γ, intervalCountProduct I γ * intervalCountProduct (fun j => (J j).shift t) γ ∂μ) -
    (∫ γ, intervalCountProduct I γ ∂μ) * (∫ γ, intervalCountProduct J γ ∂μ)

/-- Qualitative raw opposite-half-line count formulation. This is an explicit
premise until the factorial identity and Dumaz–Malvy bound are supplied. -/
def RawOppositeHalfLineCountClusterDecay (μ : Measure Configuration) : Prop :=
  ∀ (p q : ℕ), 0 < p → 0 < q →
    ∀ (I : Fin p → ClusterInterval) (J : Fin q → ClusterInterval),
      Pairwise (fun i j => Disjoint (I i).carrier (I j).carrier) →
      Pairwise (fun i j => Disjoint (J i).carrier (J j).carrier) →
      (∀ i, (I i).upper ≤ 0) → (∀ j, 0 ≤ (J j).lower) →
      Tendsto (intervalClusterCovariance μ I J) atTop (𝓝 0)

theorem ClusterInterval.shift_shift (I : ClusterInterval) (s t : ℝ) :
    (I.shift s).shift t = I.shift (s+t) := by
  cases I
  simp [shift, add_assoc]

theorem ClusterInterval.shift_shift_comm (I : ClusterInterval) (s t : ℝ) :
    (I.shift s).shift t = (I.shift t).shift s := by
  rw [I.shift_shift, I.shift_shift, add_comm s t]

theorem ClusterInterval.scale_shift (I : ClusterInterval) (c : ℝ) (hc : 0 < c) (t : ℝ) :
    (I.scale c hc).shift (c*t) = (I.shift t).scale c hc := by
  cases I
  simp [scale, shift, mul_add]

theorem ClusterInterval.disjoint_shift {I J : ClusterInterval} (h : Disjoint I.carrier J.carrier)
    (t : ℝ) : Disjoint (I.shift t).carrier (J.shift t).carrier := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  change I.lower+t ≤ x ∧ x < I.upper+t at hx
  change J.lower+t ≤ x ∧ x < J.upper+t at hy
  have hI : x-t ∈ I.carrier := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hJ : x-t ∈ J.carrier := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  exact Set.disjoint_left.mp h hI hJ

theorem ClusterInterval.disjoint_scale {I J : ClusterInterval} (h : Disjoint I.carrier J.carrier)
    (c : ℝ) (hc : 0 < c) : Disjoint (I.scale c hc).carrier (J.scale c hc).carrier := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  change c*I.lower ≤ x ∧ x < c*I.upper at hx
  change c*J.lower ≤ x ∧ x < c*J.upper at hy
  have hI : x/c ∈ I.carrier :=
    ⟨(le_div_iff₀ hc).mpr (by simpa [mul_comm] using hx.1),
      (div_lt_iff₀ hc).mpr (by simpa [mul_comm] using hx.2)⟩
  have hJ : x/c ∈ J.carrier :=
    ⟨(le_div_iff₀ hc).mpr (by simpa [mul_comm] using hy.1),
      (div_lt_iff₀ hc).mpr (by simpa [mul_comm] using hy.2)⟩
  exact Set.disjoint_left.mp h hI hJ

theorem intervalClusterCovariance_dilate (μ : Measure Configuration) {p q : ℕ}
    (I : Fin p → ClusterInterval) (J : Fin q → ClusterInterval) (c : ℝ) (hc : 0 < c) (t : ℝ) :
    intervalClusterCovariance (μ.map (Configuration.dilate c hc))
      (fun i => (I i).scale c hc) (fun j => (J j).scale c hc) (c*t) =
        intervalClusterCovariance μ I J t := by
  unfold intervalClusterCovariance
  simp_rw [ClusterInterval.scale_shift]
  have hJoint : Measurable (fun γ : Configuration =>
      intervalCountProduct (fun i => (I i).scale c hc) γ *
        intervalCountProduct (fun j => ((J j).shift t).scale c hc) γ) :=
    (measurable_intervalCountProduct _).mul (measurable_intervalCountProduct _)
  rw [integral_map (Configuration.measurable_dilate hc).aemeasurable hJoint.aestronglyMeasurable,
    integral_map (Configuration.measurable_dilate hc).aemeasurable
      (measurable_intervalCountProduct _).aestronglyMeasurable,
    integral_map (Configuration.measurable_dilate hc).aemeasurable
      (measurable_intervalCountProduct _).aestronglyMeasurable]
  simp only [intervalCountProduct_dilate]

theorem integral_comp_configuration_translate {P : PointProcess} (hP : IsStationary P)
    {f : Configuration → ℝ} (hf : Measurable f) (s : ℝ) :
    (∫ γ, f (γ.translate s) ∂(P : Measure Configuration)) = ∫ γ, f γ ∂(P : Measure Configuration) := by
  rw [← integral_map (Configuration.measurable_translate s).aemeasurable hf.aestronglyMeasurable, hP s]

theorem intervalClusterCovariance_shift_both {P : PointProcess} (hP : IsStationary P)
    {p q : ℕ} (I : Fin p → ClusterInterval) (J : Fin q → ClusterInterval) (s t : ℝ) :
    intervalClusterCovariance (P : Measure Configuration)
      (fun i => (I i).shift s) (fun j => (J j).shift s) t =
        intervalClusterCovariance (P : Measure Configuration) I J t := by
  have hJoint := integral_comp_configuration_translate hP
    ((measurable_intervalCountProduct I).mul
      (measurable_intervalCountProduct (fun j => (J j).shift t))) s
  have hI := integral_comp_configuration_translate hP (measurable_intervalCountProduct I) s
  have hJ := integral_comp_configuration_translate hP (measurable_intervalCountProduct J) s
  simp only [Pi.mul_apply, intervalCountProduct_translate] at hJoint hI hJ
  unfold intervalClusterCovariance
  rw [hI, hJ]
  congr 1
  simpa only [ClusterInterval.shift_shift_comm] using hJoint

theorem intervalClusterCovariance_shift_left_right {P : PointProcess} (hP : IsStationary P)
    {p q : ℕ} (I : Fin p → ClusterInterval) (J : Fin q → ClusterInterval) (s u t : ℝ) :
    intervalClusterCovariance (P : Measure Configuration)
      (fun i => (I i).shift s) (fun j => (J j).shift u) t =
        intervalClusterCovariance (P : Measure Configuration) I J (t+u-s) := by
  have hJoint := integral_comp_configuration_translate hP
    ((measurable_intervalCountProduct I).mul
      (measurable_intervalCountProduct (fun j => (J j).shift (t+u-s)))) s
  have hI := integral_comp_configuration_translate hP (measurable_intervalCountProduct I) s
  have hJ := integral_comp_configuration_translate hP (measurable_intervalCountProduct J) u
  simp only [Pi.mul_apply, intervalCountProduct_translate] at hJoint hI hJ
  have he (j : Fin q) : ((J j).shift (t+u-s)).shift s = ((J j).shift u).shift t := by
    rw [ClusterInterval.shift_shift, ClusterInterval.shift_shift]
    congr 1
    ring
  simp_rw [he] at hJoint
  unfold intervalClusterCovariance
  rw [hI, hJ, hJoint]

/-- The precise raw-coordinate rearrangement used in v1 pp. 16–17. -/
theorem raw_cluster_covariance_rearrangement {P : PointProcess} (hP : IsStationary P)
    {p q : ℕ} (I : Fin p → ClusterInterval) (J : Fin q → ClusterInterval)
    (c : ℝ) (hc : 0 < c) (R t : ℝ) :
    intervalClusterCovariance ((P : Measure Configuration).map (Configuration.dilate c hc))
      (fun i => ((I i).shift (-R)).scale c hc)
      (fun j => ((J j).shift R).scale c hc) (c * (t-2*R)) =
        intervalClusterCovariance (P : Measure Configuration) I J t := by
  rw [intervalClusterCovariance_dilate, intervalClusterCovariance_shift_left_right hP]
  congr 1
  ring

/-- Positive affine displacement tends to infinity; in the paper use `c=2π`. -/
theorem raw_cluster_displacement_tendsto (c : ℝ) (hc : 0 < c) (R : ℝ) :
    Tendsto (fun t : ℝ => c * (t-2*R)) atTop atTop := by
  apply Filter.Tendsto.const_mul_atTop hc
  simpa only [sub_eq_add_neg, id_eq] using tendsto_atTop_add_const_right atTop (-(2*R)) tendsto_id

                                                                          
                                                                 
theorem countClusterDecay_of_raw_opposite_halfLine {P : PointProcess} (hP : IsStationary P)
    (c : ℝ) (hc : 0 < c)
    (hRaw : RawOppositeHalfLineCountClusterDecay
      ((P : Measure Configuration).map (Configuration.dilate c hc))) : CountClusterDecay P := by
  intro p q I J hI hJ
  let I' : Fin p → ClusterInterval := fun i => ClusterInterval.ofRational (I i)
  let J' : Fin q → ClusterInterval := fun j => ClusterInterval.ofRational (J j)
  by_cases hp : p = 0
  · subst p
    have hConst (t : ℝ) :
        (∫ γ, countProduct I γ * countProduct J (translate (-t) γ) ∂(P : Measure Configuration)) =
          ∫ γ, countProduct J γ ∂(P : Measure Configuration) := by
      have hh := integral_comp_configuration_translate hP (measurable_intervalCountProduct J') t
      simpa [countProduct, intervalCountProduct, J', translate] using hh
    simp only [hConst]
    simp [countProduct]
  by_cases hq : q = 0
  · subst q
    simp [countProduct]
  let A : ℝ := ∑ i, |(I' i).upper|
  let B : ℝ := ∑ j, |(J' j).lower|
  let R := 1 + A + B
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hIbound (i : Fin p) : (I' i).upper ≤ R := by
    have hh : |(I' i).upper| ≤ A := Finset.single_le_sum (f := fun i : Fin p => |(I' i).upper|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have hh' := le_abs_self (I' i).upper
    dsimp [R]
    linarith
  have hJbound (j : Fin q) : -R ≤ (J' j).lower := by
    have hh : |(J' j).lower| ≤ B := Finset.single_le_sum (f := fun j : Fin q => |(J' j).lower|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have hh' := neg_abs_le (J' j).lower
    dsimp [R]
    linarith
  have hRawLimit := hRaw p q (Nat.pos_of_ne_zero hp) (Nat.pos_of_ne_zero hq)
    (fun i => ((I' i).shift (-R)).scale c hc) (fun j => ((J' j).shift R).scale c hc)
    (fun i j hij => ClusterInterval.disjoint_scale (ClusterInterval.disjoint_shift
      (I := I' i) (J := I' j) (hI hij) (-R)) c hc)
    (fun i j hij => ClusterInterval.disjoint_scale (ClusterInterval.disjoint_shift
      (I := J' i) (J := J' j) (hJ hij) R) c hc)
    (fun i => mul_nonpos_of_nonneg_of_nonpos hc.le (by dsimp [ClusterInterval.scale, ClusterInterval.shift]; linarith [hIbound i]))
    (fun j => mul_nonneg hc.le (by dsimp [ClusterInterval.scale, ClusterInterval.shift]; linarith [hJbound j]))
  have hCov := hRawLimit.comp (raw_cluster_displacement_tendsto c hc R)
  simp only [Function.comp_def, raw_cluster_covariance_rearrangement hP] at hCov
  have hLimit := hCov.add_const ((∫ γ, intervalCountProduct I' γ ∂(P : Measure Configuration)) *
    ∫ γ, intervalCountProduct J' γ ∂(P : Measure Configuration))
  simpa only [intervalClusterCovariance, ← intervalCountProduct_translate,
    intervalCountProduct_ofRational, I', J', translate, neg_neg, sub_add_cancel, zero_add] using hLimit

/-- The exact raw normalization used by Dumaz–Malvy is `x↦2πx`. -/
theorem countClusterDecay_of_raw_twoPi {P : PointProcess} (hP : IsStationary P)
    (hRaw : RawOppositeHalfLineCountClusterDecay ((P : Measure Configuration).map
      (Configuration.dilate (2*Real.pi) (by positivity)))) : CountClusterDecay P :=
  countClusterDecay_of_raw_opposite_halfLine hP (2*Real.pi) (by positivity) hRaw

/-- Ordered factorial coordinates with the right cluster translated by `r`. -/
def rawClusterRectangle {p q : ℕ} (I : Fin p → ClusterInterval)
    (J : Fin q → ClusterInterval) (r : ℝ) : Set (Fin (p+q) → ℝ) :=
  univ.pi (Fin.addCases (fun i => (I i).carrier) (fun j => ((J j).shift r).carrier))

theorem measurableSet_rawClusterRectangle {p q : ℕ} (I : Fin p → ClusterInterval)
    (J : Fin q → ClusterInterval) (r : ℝ) : MeasurableSet (rawClusterRectangle I J r) := by
  apply MeasurableSet.univ_pi
  intro k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simpa using (I i).measurableSet_carrier
  · simpa using ((J j).shift r).measurableSet_carrier

/-- The joint factorial density minus the product of its two cluster densities. -/
def rawFactorialClusterDifference (ρ : ∀ m : ℕ, (Fin m → ℝ) → ℝ)
    (p q : ℕ) (x : Fin (p+q) → ℝ) : ℝ :=
  ρ (p+q) x - ρ p (fun i => x (i.castAdd q)) * ρ q (fun j => x (j.natAdd p))

theorem measurable_rawFactorialClusterDifference (ρ : ∀ m : ℕ, (Fin m → ℝ) → ℝ)
    (hρ : ∀ m, Measurable (ρ m)) (p q : ℕ) :
    Measurable (rawFactorialClusterDifference ρ p q) := by
  have hLeft : Measurable (fun x : Fin (p+q) → ℝ => fun i : Fin p => x (i.castAdd q)) :=
    measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have hRight : Measurable (fun x : Fin (p+q) → ℝ => fun j : Fin q => x (j.natAdd p)) :=
    measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  exact (hρ _).sub (((hρ _).comp hLeft).mul ((hρ _).comp hRight))

/-- Translate only the right block of the ordered factorial coordinates. -/
def rawRightClusterShift (p q : ℕ) (r : ℝ) (x : Fin (p+q) → ℝ) : Fin (p+q) → ℝ :=
  x + Fin.addCases (fun _ : Fin p => (0 : ℝ)) (fun _ : Fin q => r)

theorem rawRightClusterShift_preimage_rectangle {p q : ℕ} (I : Fin p → ClusterInterval)
    (J : Fin q → ClusterInterval) (r : ℝ) :
    rawRightClusterShift p q r ⁻¹' rawClusterRectangle I J r = rawClusterRectangle I J 0 := by
  ext x
  simp only [rawClusterRectangle, mem_preimage, mem_univ_pi]
  apply forall_congr'
  intro k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp [rawRightClusterShift, ClusterInterval.shift, ClusterInterval.carrier]
  · simp [rawRightClusterShift, ClusterInterval.shift, ClusterInterval.carrier]

theorem raw_cluster_integral_eq_source_integral
    (ρ : ∀ m : ℕ, (Fin m → ℝ) → ℝ) (hρ : ∀ m, Measurable (ρ m))
    {p q : ℕ} (I : Fin p → ClusterInterval) (J : Fin q → ClusterInterval) (r : ℝ) :
    (∫ x in rawClusterRectangle I J r, rawFactorialClusterDifference ρ p q x) =
      ∫ x in rawClusterRectangle I J 0,
        rawFactorialClusterDifference ρ p q (rawRightClusterShift p q r x) := by
  have hPres : MeasurePreserving (rawRightClusterShift p q r)
      (volume : Measure (Fin (p+q) → ℝ)) volume := measurePreserving_add_right volume _
  have hMap := setIntegral_map (μ := (volume : Measure (Fin (p+q) → ℝ)))
    (measurableSet_rawClusterRectangle I J r)
    ((measurable_rawFactorialClusterDifference ρ hρ p q).aestronglyMeasurable)
    hPres.measurable.aemeasurable
  rw [hPres.map_eq, rawRightClusterShift_preimage_rectangle] at hMap
  exact hMap

/-- The factorial-law identity assumed of the raw
source process. It includes Borel nonnegative densities and the signed
rectangle covariance identity for separated ordered clusters. -/
def HasRawFactorialClusterIdentity (μ : Measure Configuration)
    (ρ : ∀ m : ℕ, (Fin m → ℝ) → ℝ) : Prop :=
  (∀ m, Measurable (ρ m)) ∧ (∀ m x, 0 ≤ ρ m x) ∧
  ∀ (p q : ℕ), 0 < p → 0 < q →
    ∀ (I : Fin p → ClusterInterval) (J : Fin q → ClusterInterval),
      Pairwise (fun i j => Disjoint (I i).carrier (I j).carrier) →
      Pairwise (fun i j => Disjoint (J i).carrier (J j).carrier) →
      (∀ i, (I i).upper ≤ 0) → (∀ j, 0 ≤ (J j).lower) →
      ∀ r : ℝ, 1 ≤ r → intervalClusterCovariance μ I J r =
        ∫ x in rawClusterRectangle I J r, rawFactorialClusterDifference ρ p q x

/-- A sufficient uniform-in-diameter consequence of Dumaz–Malvy Theorem 1.2.
`K` depends only on total order and interval-length bound; the exponent is
`cβ/(1+β²)`. The absolute value is outside the signed integral. -/
def DumazMalvyIntegratedFactorialDecay (β : ℝ)
    (ρ : ∀ m : ℕ, (Fin m → ℝ) → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (k : ℕ) (L : ℝ), 0 < L → ∃ K : ℝ, 0 ≤ K ∧
    ∀ (p q : ℕ), p+q = k → 0 < p → 0 < q →
      ∀ (I : Fin p → ClusterInterval) (J : Fin q → ClusterInterval),
        Pairwise (fun i j => Disjoint (I i).carrier (I j).carrier) →
        Pairwise (fun i j => Disjoint (J i).carrier (J j).carrier) →
        (∀ i, (I i).upper ≤ 0) → (∀ j, 0 ≤ (J j).lower) →
        (∀ i, (I i).upper - (I i).lower ≤ L) →
        (∀ j, (J j).upper - (J j).lower ≤ L) →
        ∀ r : ℝ, 1 ≤ r →
          IntegrableOn (rawFactorialClusterDifference ρ p q) (rawClusterRectangle I J r) ∧
          |∫ x in rawClusterRectangle I J r, rawFactorialClusterDifference ρ p q x| ≤
            K * r ^ (-(c*β/(1+β^2)))

/-- Diameter of the unshifted union in Theorem 1.2. -/
noncomputable def rawClusterDiameter {p q : ℕ} (I : Fin p → ClusterInterval)
    (J : Fin q → ClusterInterval) : ℝ :=
  Metric.diam ((⋃ i, (I i).carrier) ∪ ⋃ j, (J j).carrier)

/-- The exact two-branch prefactor in Dumaz–Malvy v1, equation (1.4). -/
noncomputable def dumazMalvyPrefactor (C : ℝ) (k : ℕ) (L : ℝ) : ℝ :=
  min (C * (k : ℝ)^3 * Real.exp (C*L)) (C^k * (k : ℝ)^((k : ℝ)/2))

                                                                          
                                                                      
                                                                                   
def DumazMalvyTheorem12Bound (β : ℝ) (ρ : ∀ m : ℕ, (Fin m → ℝ) → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ lambdaMax : ℝ, 0 < lambdaMax → ∃ C : ℝ, 0 < C ∧
    ∀ (p q : ℕ), 0 < p → 0 < q →
      ∀ (I : Fin p → ClusterInterval) (J : Fin q → ClusterInterval),
        Pairwise (fun i j => Disjoint (I i).carrier (I j).carrier) →
        Pairwise (fun i j => Disjoint (J i).carrier (J j).carrier) →
        (∀ i, (I i).upper ≤ 0) → (∀ j, 0 ≤ (J j).lower) →
        (∀ i, (I i).upper - (I i).lower ≤ lambdaMax) →
        (∀ j, (J j).upper - (J j).lower ≤ lambdaMax) →
        ∀ r : ℝ, 1 ≤ r →
          IntegrableOn (rawFactorialClusterDifference ρ p q) (rawClusterRectangle I J r) ∧
          |∫ x in rawClusterRectangle I J 0,
            rawFactorialClusterDifference ρ p q (rawRightClusterShift p q r x)| ≤
            dumazMalvyPrefactor C (p+q) (rawClusterDiameter I J) * r ^ (-(c*β/(1+β^2)))

/-- The second prefactor branch is uniformly bounded in the cluster diameter. -/
theorem dumazMalvyIntegratedFactorialDecay_of_theorem12 {β : ℝ}
    {ρ : ∀ m : ℕ, (Fin m → ℝ) → ℝ} (hρ : ∀ m, Measurable (ρ m))
    (h : DumazMalvyTheorem12Bound β ρ) :
    DumazMalvyIntegratedFactorialDecay β ρ := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc, fun k L hL => ?_⟩
  obtain ⟨C, hC, hBound⟩ := h L hL
  refine ⟨C^k * (k : ℝ)^((k : ℝ)/2), by positivity, ?_⟩
  intro p q hOrder hp hq I J hI hJ hLeft hRight hIL hJL r hr
  obtain ⟨hIntegrable, hEstimate⟩ := hBound p q hp hq I J hI hJ hLeft hRight hIL hJL r hr
  rw [← raw_cluster_integral_eq_source_integral ρ hρ I J r] at hEstimate
  refine ⟨hIntegrable, hEstimate.trans ?_⟩
  rw [hOrder]
  exact mul_le_mul_of_nonneg_right (min_le_right _ _ : dumazMalvyPrefactor C k
    (rawClusterDiameter I J) ≤ C^k * (k : ℝ)^((k : ℝ)/2))
      (Real.rpow_nonneg (zero_le_one.trans hr) _)

/-- A power bound with positive exponent implies qualitative decay. -/
theorem tendsto_zero_of_eventually_abs_le_rpow {f : ℝ → ℝ} {K α : ℝ}
    (hα : 0 < α) (hBound : ∀ᶠ r : ℝ in atTop, |f r| ≤ K * r ^ (-α)) :
    Tendsto f atTop (𝓝 0) := by
  have hLimit : Tendsto (fun r : ℝ => K * r ^ (-α)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hα).const_mul K
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hBound, hLimit.eventually (Iio_mem_nhds hε)] with r hr hSmall
  simpa only [Real.dist_eq, sub_zero] using hr.trans_lt hSmall

/-- The signed factorial rectangle identity plus the exact integrated
Dumaz–Malvy bound supplies the raw count-cluster formulation. -/
theorem rawCountClusterDecay_of_integrated_factorial_decay {β : ℝ} (hβ : 0 < β)
    (μ : Measure Configuration) (ρ : ∀ m : ℕ, (Fin m → ℝ) → ℝ)
    (hIdentity : HasRawFactorialClusterIdentity μ ρ)
    (hDecay : DumazMalvyIntegratedFactorialDecay β ρ) : RawOppositeHalfLineCountClusterDecay μ := by
  obtain ⟨c, hc, hDecay⟩ := hDecay
  intro p q hp hq I J hI hJ hLeft hRight
  let A : ℝ := ∑ i, ((I i).upper - (I i).lower)
  let B : ℝ := ∑ j, ((J j).upper - (J j).lower)
  let L := 1+A+B
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => (sub_pos.mpr (I i).ordered).le
  have hB : 0 ≤ B := Finset.sum_nonneg fun j _ => (sub_pos.mpr (J j).ordered).le
  have hL : 0 < L := by dsimp [L]; linarith
  obtain ⟨K, _, hK⟩ := hDecay (p+q) L hL
  have hIL (i : Fin p) : (I i).upper - (I i).lower ≤ L := by
    have hh : (I i).upper - (I i).lower ≤ A := Finset.single_le_sum
      (f := fun i : Fin p => (I i).upper - (I i).lower)
      (fun i _ => (sub_pos.mpr (I i).ordered).le) (Finset.mem_univ i)
    dsimp [L]
    linarith
  have hJL (j : Fin q) : (J j).upper - (J j).lower ≤ L := by
    have hh : (J j).upper - (J j).lower ≤ B := Finset.single_le_sum
      (f := fun j : Fin q => (J j).upper - (J j).lower)
      (fun j _ => (sub_pos.mpr (J j).ordered).le) (Finset.mem_univ j)
    dsimp [L]
    linarith
  apply tendsto_zero_of_eventually_abs_le_rpow (K := K) (α := c*β/(1+β^2)) (by positivity)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  rw [hIdentity.2.2 p q hp hq I J hI hJ hLeft hRight r hr]
  exact (hK p q rfl hp hq I J hI hJ hLeft hRight hIL hJL r hr).2

                                                                              
                                                                      
theorem countClusterDecay_of_dumazMalvy {β : ℝ} (hβ : 0 < β) {P : PointProcess}
    (hP : IsStationary P) (ρ : ∀ m : ℕ, (Fin m → ℝ) → ℝ)
    (hIdentity : HasRawFactorialClusterIdentity ((P : Measure Configuration).map
      (Configuration.dilate (2*Real.pi) (by positivity))) ρ)
    (hDecay : DumazMalvyIntegratedFactorialDecay β ρ) : CountClusterDecay P :=
  countClusterDecay_of_raw_twoPi hP
    (rawCountClusterDecay_of_integrated_factorial_decay hβ _ ρ hIdentity hDecay)

theorem sineBeta_countClusterDecay_of_dumazMalvy (β : ℝ) (hβ : 0 < β)
    (ρ : ∀ m : ℕ, (Fin m → ℝ) → ℝ)
    (hIdentity : HasRawFactorialClusterIdentity
      (((sineBetaLaw β hβ) : Measure Configuration).map
        (Configuration.dilate (2*Real.pi) (by positivity))) ρ)
    (hDecay : DumazMalvyIntegratedFactorialDecay β ρ) :
    CountClusterDecay (sineBetaLaw β hβ) :=
  countClusterDecay_of_dumazMalvy hβ ((isSineBeta_nativeHuaPickrell β hβ).isStationary hβ)
    ρ hIdentity hDecay

                                                                    
theorem sineBeta_countClusterDecay_of_dumazMalvy_theorem12 (β : ℝ) (hβ : 0 < β)
    (ρ : ∀ m : ℕ, (Fin m → ℝ) → ℝ)
    (hIdentity : HasRawFactorialClusterIdentity
      (((sineBetaLaw β hβ) : Measure Configuration).map
        (Configuration.dilate (2*Real.pi) (by positivity))) ρ)
    (hDecay : DumazMalvyTheorem12Bound β ρ) : CountClusterDecay (sineBetaLaw β hβ) :=
  sineBeta_countClusterDecay_of_dumazMalvy β hβ ρ hIdentity
    (dumazMalvyIntegratedFactorialDecay_of_theorem12 hIdentity.1 hDecay)

end SineBetaTailTriviality

end
