module

public import SineBetaMom.ReversedCanonicalPrimitive
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Normed.Operator.Basic

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace SineBetaMom

abbrev ReversedCanonicalPair := ℝ × ℝ

abbrev ReversedCanonicalCoefficient := ReversedCanonicalPair →L[ℝ] ReversedCanonicalPair

abbrev ReversedCanonicalPath (T : ℝ) := C(Icc (0:ℝ) T, ReversedCanonicalPair)

/-- The continuous extension by the nearest endpoint is used solely to
give literal real-domain integral functions. -/
noncomputable def reversedCanonicalExtend {T : ℝ} (hT : 0 ≤ T) (g : ReversedCanonicalPath T) (s : ℝ) :
    ReversedCanonicalPair := g (projIcc 0 T hT s)

theorem reversedCanonicalExtend_of_mem {T : ℝ} (hT : 0 ≤ T) (g : ReversedCanonicalPath T)
    {s : ℝ} (hs : s ∈ Icc 0 T) : reversedCanonicalExtend hT g s = g ⟨s,hs⟩ := by
  rw [reversedCanonicalExtend, projIcc_of_mem hT hs]

theorem continuous_reversedCanonicalExtend {T : ℝ} (hT : 0 ≤ T) (g : ReversedCanonicalPath T) :
    Continuous (reversedCanonicalExtend hT g) :=
  g.continuous.comp continuous_projIcc

noncomputable def reversedCanonicalForcing {T : ℝ} (hT : 0 ≤ T) (A : ℝ → ReversedCanonicalCoefficient)
    (g : ReversedCanonicalPath T) (s : ℝ) : ReversedCanonicalPair :=
  A s (reversedCanonicalExtend hT g s)

theorem norm_reversedCanonicalForcing_le {T : ℝ} (hT : 0 ≤ T) (A : ℝ → ReversedCanonicalCoefficient)
    (g : ReversedCanonicalPath T) (s : ℝ) :
    ‖reversedCanonicalForcing hT A g s‖ ≤ ‖A s‖ * ‖g‖ :=
  ((A s).le_opNorm _).trans (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm g _) (norm_nonneg _))

theorem intervalIntegrable_reversedCanonicalForcing {T : ℝ} (hT : 0 ≤ T)
    {A : ℝ → ReversedCanonicalCoefficient} (hA : IntervalIntegrable A volume 0 T) (g : ReversedCanonicalPath T) :
    IntervalIntegrable (reversedCanonicalForcing hT A g) volume 0 T := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp hA
  have hv : Continuous (fun p : ReversedCanonicalCoefficient × ReversedCanonicalPair => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  have hM := hv.comp_aestronglyMeasurable
    (hi.1.prodMk (continuous_reversedCanonicalExtend hT g).aestronglyMeasurable)
  exact (hi.norm.mul_const ‖g‖).mono' hM
    (Eventually.of_forall (norm_reversedCanonicalForcing_le hT A g))

theorem intervalIntegrable_reversedCanonicalFst {f : ℝ → ReversedCanonicalPair} {u v : ℝ}
    (hf : IntervalIntegrable f volume u v) : IntervalIntegrable (fun t => (f t).1) volume u v :=
  ⟨hf.1.fst, hf.2.fst⟩

theorem intervalIntegrable_reversedCanonicalSnd {f : ℝ → ReversedCanonicalPair} {u v : ℝ}
    (hf : IntervalIntegrable f volume u v) : IntervalIntegrable (fun t => (f t).2) volume u v :=
  ⟨hf.1.snd, hf.2.snd⟩

/-- The Volterra operator on the continuous weighted coordinates. The
primitive in the second coordinate has exponent a. -/
noncomputable def reversedCanonicalVolterraApply {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T)
    {A : ℝ → ReversedCanonicalCoefficient} (hA : IntervalIntegrable A volume 0 T)
    (g : ReversedCanonicalPath T) : ReversedCanonicalPath T where
  toFun t :=
    (reversedCanonicalPrimitive 0 (fun s => (reversedCanonicalForcing hT A g s).1) t,
      reversedCanonicalPrimitive a (fun s => (reversedCanonicalForcing hT A g s).2) t)
  continuous_toFun :=
    (continuousOn_iff_continuous_domRestrict.mp (continuousOn_reversedCanonicalPrimitive le_rfl hT
      (intervalIntegrable_reversedCanonicalFst (intervalIntegrable_reversedCanonicalForcing hT hA g)))).prodMk
    (continuousOn_iff_continuous_domRestrict.mp (continuousOn_reversedCanonicalPrimitive ha hT
      (intervalIntegrable_reversedCanonicalSnd (intervalIntegrable_reversedCanonicalForcing hT hA g))))

theorem reversedCanonicalVolterraApply_at {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T)
    {A : ℝ → ReversedCanonicalCoefficient} (hA : IntervalIntegrable A volume 0 T)
    (g : ReversedCanonicalPath T) (t : Icc (0:ℝ) T) :
    reversedCanonicalVolterraApply ha hT hA g t =
      ((∫ s in 0..(t:ℝ), (reversedCanonicalForcing hT A g s).1),
        reversedCanonicalPrimitive a (fun s => (reversedCanonicalForcing hT A g s).2) t) := by
  unfold reversedCanonicalVolterraApply
  simp only [ContinuousMap.coe_mk, reversedCanonicalPrimitive_zero_exponent]

theorem reversedCanonicalVolterraMass_nonneg {T : ℝ} (hT : 0 ≤ T) (A : ℝ → ReversedCanonicalCoefficient) :
    0 ≤ ∫ s in 0..T, ‖A s‖ :=
  intervalIntegral.integral_nonneg hT (fun s _ => norm_nonneg (A s))

theorem norm_reversedCanonicalVolterraApply_le {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T)
    {A : ℝ → ReversedCanonicalCoefficient} (hA : IntervalIntegrable A volume 0 T)
    (g : ReversedCanonicalPath T) :
    ‖reversedCanonicalVolterraApply ha hT hA g‖ ≤ (∫ s in 0..T, ‖A s‖) * ‖g‖ := by
  apply (ContinuousMap.norm_le _ (mul_nonneg (reversedCanonicalVolterraMass_nonneg hT A) (norm_nonneg g))).mpr
  intro t
  let F := reversedCanonicalForcing hT A g
  have hSub : uIcc (0:ℝ) (t:ℝ) ⊆ uIcc 0 T := by
    rw [uIcc_of_le t.2.1,uIcc_of_le hT]
    exact Icc_subset_Icc le_rfl t.2.2
  have hF := (intervalIntegrable_reversedCanonicalForcing hT hA g).mono_set hSub
  have hIA := hA.norm.mono_set hSub
  have hL {u : ℝ → ℝ} (hu : IntervalIntegrable u volume 0 (t:ℝ)) (h : ∀ s, ‖u s‖ ≤ ‖F s‖) :
      (∫ s in 0..(t:ℝ), ‖u s‖) ≤ (∫ s in 0..T, ‖A s‖) * ‖g‖ := by
    calc
      _ ≤ ∫ s in 0..(t:ℝ), ‖A s‖ * ‖g‖ := by
        apply intervalIntegral.integral_mono_on t.2.1 hu.norm (hIA.mul_const _)
        exact fun s _ => (h s).trans (norm_reversedCanonicalForcing_le hT A g s)
      _ = (∫ s in 0..(t:ℝ), ‖A s‖) * ‖g‖ := intervalIntegral.integral_mul_const _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (intervalIntegral.integral_mono_interval le_rfl t.2.1 t.2.2
        (Eventually.of_forall fun s => norm_nonneg (A s)) hA.norm) (norm_nonneg _)
  rw [reversedCanonicalVolterraApply_at, Prod.norm_def]
  apply max_le
  · exact (intervalIntegral.norm_integral_le_integral_norm t.2.1).trans
      (hL (intervalIntegrable_reversedCanonicalFst hF) (fun s => le_max_left _ _))
  · exact (norm_reversedCanonicalPrimitive_le ha t.2.1 (intervalIntegrable_reversedCanonicalSnd hF)).trans
      (hL (intervalIntegrable_reversedCanonicalSnd hF) (fun s => le_max_right _ _))

private theorem reversedCanonicalVolterraApply_add {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T)
    {A : ℝ → ReversedCanonicalCoefficient} (hA : IntervalIntegrable A volume 0 T)
    (f g : ReversedCanonicalPath T) :
    reversedCanonicalVolterraApply ha hT hA (f+g) =
      reversedCanonicalVolterraApply ha hT hA f + reversedCanonicalVolterraApply ha hT hA g := by
  apply ContinuousMap.ext
  intro t
  have hSub : uIcc (0:ℝ) (t:ℝ) ⊆ uIcc 0 T := by
    rw [uIcc_of_le t.2.1,uIcc_of_le hT]
    exact Icc_subset_Icc le_rfl t.2.2
  have hF := (intervalIntegrable_reversedCanonicalForcing hT hA f).mono_set hSub
  have hG := (intervalIntegrable_reversedCanonicalForcing hT hA g).mono_set hSub
  have hfg (s : ℝ) : reversedCanonicalForcing hT A (f+g) s =
      reversedCanonicalForcing hT A f s + reversedCanonicalForcing hT A g s := by
    simp [reversedCanonicalForcing,reversedCanonicalExtend]
  apply Prod.ext
  · simp only [ContinuousMap.add_apply, reversedCanonicalVolterraApply_at, hfg, Prod.fst_add]
    exact intervalIntegral.integral_add (intervalIntegrable_reversedCanonicalFst hF)
      (intervalIntegrable_reversedCanonicalFst hG)
  · simp only [ContinuousMap.add_apply, reversedCanonicalVolterraApply_at, hfg, Prod.snd_add]
    exact reversedCanonicalPrimitive_add ha t.2.1 (intervalIntegrable_reversedCanonicalSnd hF)
      (intervalIntegrable_reversedCanonicalSnd hG)

private theorem reversedCanonicalVolterraApply_smul {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T)
    {A : ℝ → ReversedCanonicalCoefficient} (hA : IntervalIntegrable A volume 0 T)
    (c : ℝ) (f : ReversedCanonicalPath T) :
    reversedCanonicalVolterraApply ha hT hA (c • f) =
      c • reversedCanonicalVolterraApply ha hT hA f := by
  apply ContinuousMap.ext
  intro t
  have hcf (s : ℝ) : reversedCanonicalForcing hT A (c • f) s = c • reversedCanonicalForcing hT A f s := by
    simp [reversedCanonicalForcing,reversedCanonicalExtend]
  apply Prod.ext
  · simp only [ContinuousMap.coe_smul, Pi.smul_apply, reversedCanonicalVolterraApply_at, hcf,
      Prod.smul_fst, smul_eq_mul]
    exact intervalIntegral.integral_const_mul _ _
  · simp only [ContinuousMap.coe_smul, Pi.smul_apply, reversedCanonicalVolterraApply_at, hcf,
      Prod.smul_snd, smul_eq_mul]
    exact reversedCanonicalPrimitive_const_mul _ _ _ _

/-- Bounded linear Volterra operator, with norm bounded by the L¹ mass of
the weighted canonical coefficient on the interval. -/
noncomputable def reversedCanonicalVolterra {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T)
    {A : ℝ → ReversedCanonicalCoefficient} (hA : IntervalIntegrable A volume 0 T) :
    ReversedCanonicalPath T →L[ℝ] ReversedCanonicalPath T :=
  ({ toFun := reversedCanonicalVolterraApply ha hT hA
     map_add' := by exact reversedCanonicalVolterraApply_add ha hT hA
     map_smul' := by exact reversedCanonicalVolterraApply_smul ha hT hA } :
      ReversedCanonicalPath T →ₗ[ℝ] ReversedCanonicalPath T).mkContinuous
    (∫ s in 0..T, ‖A s‖) (norm_reversedCanonicalVolterraApply_le ha hT hA)

theorem reversedCanonicalVolterra_apply {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T)
    {A : ℝ → ReversedCanonicalCoefficient} (hA : IntervalIntegrable A volume 0 T)
    (f : ReversedCanonicalPath T) :
    reversedCanonicalVolterra ha hT hA f = reversedCanonicalVolterraApply ha hT hA f := rfl

theorem norm_reversedCanonicalVolterra_le {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T)
    {A : ℝ → ReversedCanonicalCoefficient} (hA : IntervalIntegrable A volume 0 T) :
    ‖reversedCanonicalVolterra ha hT hA‖ ≤ ∫ s in 0..T, ‖A s‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (reversedCanonicalVolterraMass_nonneg hT A)
  exact norm_reversedCanonicalVolterraApply_le ha hT hA

end SineBetaMom

end
