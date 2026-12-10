module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace SineBetaTailTriviality

/-- The common anchor disappears exactly from the product distance. -/
theorem anchored_endpoint_distance_eq
    {A ι κ : Type*} [PseudoMetricSpace A] [Fintype ι] [Fintype κ]
    (a : A) (x x' : ι → ℝ) (y y' : κ → ℝ) :
    dist (a,x,y) (a,x',y') = max (dist x x') (dist y y') := by
  simp only [Prod.dist_eq, dist_self, max_eq_right (le_max_of_le_left dist_nonneg)]

/-- The product distance is at most the sum of all scalar endpoint errors,
including when one or both finite index types are empty. -/
theorem anchored_endpoint_distance_le_sum
    {A ι κ : Type*} [PseudoMetricSpace A] [Fintype ι] [Fintype κ]
    (a : A) (x x' : ι → ℝ) (y y' : κ → ℝ) :
    dist (a,x,y) (a,x',y') ≤ (∑ i, |x i-x' i|)+(∑ j, |y j-y' j|) := by
  classical
  have hX : 0 ≤ ∑ i, |x i-x' i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hY : 0 ≤ ∑ j, |y j-y' j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hDX : dist x x' ≤ ∑ i, |x i-x' i| := (dist_pi_le_iff hX).mpr fun i => by
    simpa only [Real.dist_eq] using Finset.single_le_sum (fun j _ => abs_nonneg (x j-x' j)) (Finset.mem_univ i)
  have hDY : dist y y' ≤ ∑ j, |y j-y' j| := (dist_pi_le_iff hY).mpr fun j => by
    simpa only [Real.dist_eq] using Finset.single_le_sum (fun k _ => abs_nonneg (y k-y' k)) (Finset.mem_univ j)
  rw [anchored_endpoint_distance_eq, max_le_iff]
  constructor <;> linarith

/-- A finite extended expectation of an absolute scalar difference provides
both Bochner integrability and the matching real expectation bound. -/
theorem integrable_abs_sub_and_integral_le_of_lintegral
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) {ε : ℝ} (hε : 0 ≤ ε)
    (hBound : (∫⁻ ω, ENNReal.ofReal |f ω-g ω| ∂μ) ≤ ENNReal.ofReal ε) :
    Integrable (fun ω => |f ω-g ω|) μ ∧ (∫ ω, |f ω-g ω| ∂μ) ≤ ε := by
  have hMeas : Measurable (fun ω => |f ω-g ω|) := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using (hf.sub hg).norm
  have hInt := (lintegral_ofReal_ne_top_iff_integrable hMeas.aestronglyMeasurable
    (ae_of_all _ fun ω => abs_nonneg (f ω-g ω))).mp
      ((hBound.trans_lt ENNReal.ofReal_lt_top).ne)
  refine ⟨hInt, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun ω => abs_nonneg (f ω-g ω))] at hBound
  exact (ENNReal.ofReal_le_ofReal_iff hε).mp hBound

/-- Componentwise L1 errors control the expected distance of two pairs of
finite endpoint vectors with an unchanged anchor. The anchor need not be measurable. -/
theorem integrable_anchored_endpoint_distance_and_integral_le
    {Ω A ι κ : Type*} [MeasurableSpace Ω] [PseudoMetricSpace A] [Fintype ι] [Fintype κ]
    {μ : Measure Ω} (anchor : Ω → A) (x x' : Ω → ι → ℝ) (y y' : Ω → κ → ℝ)
    (hx : ∀ i, Measurable (fun ω => x ω i)) (hx' : ∀ i, Measurable (fun ω => x' ω i))
    (hy : ∀ j, Measurable (fun ω => y ω j)) (hy' : ∀ j, Measurable (fun ω => y' ω j))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hX : ∀ i, (∫⁻ ω, ENNReal.ofReal |x ω i-x' ω i| ∂μ) ≤ ENNReal.ofReal ε)
    (hY : ∀ j, (∫⁻ ω, ENNReal.ofReal |y ω j-y' ω j| ∂μ) ≤ ENNReal.ofReal ε) :
    Integrable (fun ω => dist (anchor ω,x ω,y ω) (anchor ω,x' ω,y' ω)) μ ∧
      (∫ ω, dist (anchor ω,x ω,y ω) (anchor ω,x' ω,y' ω) ∂μ) ≤
        ((Fintype.card ι : ℝ)+(Fintype.card κ : ℝ))*ε := by
  classical
  have hXi (i : ι) := integrable_abs_sub_and_integral_le_of_lintegral (hx i) (hx' i) hε (hX i)
  have hYj (j : κ) := integrable_abs_sub_and_integral_le_of_lintegral (hy j) (hy' j) hε (hY j)
  have hIntX : Integrable (fun ω => ∑ i, |x ω i-x' ω i|) μ :=
    integrable_finsetSum _ fun i _ => (hXi i).1
  have hIntY : Integrable (fun ω => ∑ j, |y ω j-y' ω j|) μ :=
    integrable_finsetSum _ fun j _ => (hYj j).1
  have hMeas : Measurable (fun ω => dist (anchor ω,x ω,y ω) (anchor ω,x' ω,y' ω)) := by
    simp_rw [anchored_endpoint_distance_eq]
    exact ((measurable_pi_iff.mpr hx).dist (measurable_pi_iff.mpr hx')).max
      ((measurable_pi_iff.mpr hy).dist (measurable_pi_iff.mpr hy'))
  have hDistInt : Integrable (fun ω => dist (anchor ω,x ω,y ω) (anchor ω,x' ω,y' ω)) μ :=
    (hIntX.add hIntY).mono' hMeas.aestronglyMeasurable (ae_of_all _ fun ω => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg dist_nonneg, Pi.add_apply] using
        anchored_endpoint_distance_le_sum (anchor ω) (x ω) (x' ω) (y ω) (y' ω))
  refine ⟨hDistInt, ?_⟩
  calc
    _ ≤ ∫ ω, (∑ i, |x ω i-x' ω i|)+(∑ j, |y ω j-y' ω j|) ∂μ :=
      integral_mono hDistInt (hIntX.add hIntY) (fun ω => anchored_endpoint_distance_le_sum _ _ _ _ _)
    _ = (∑ i, ∫ ω, |x ω i-x' ω i| ∂μ)+(∑ j, ∫ ω, |y ω j-y' ω j| ∂μ) := by
      rw [integral_add hIntX hIntY, integral_finsetSum _ (fun i _ => (hXi i).1),
        integral_finsetSum _ (fun j _ => (hYj j).1)]
    _ ≤ (∑ _i : ι, ε)+(∑ _j : κ, ε) := add_le_add
      (Finset.sum_le_sum fun i _ => (hXi i).2) (Finset.sum_le_sum fun j _ => (hYj j).2)
    _ = _ := by simp [add_mul]

/-- Independent-product form: component error estimates on the marginals
transfer to the product sample without changing an arbitrary common anchor. -/
theorem integrable_anchored_product_endpoint_distance_and_integral_le
    {Ω Ω' A ι κ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [PseudoMetricSpace A] [Fintype ι] [Fintype κ]
    {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (anchor : Ω × Ω' → A) (x x' : Ω → ι → ℝ) (y y' : Ω' → κ → ℝ)
    (hx : ∀ i, Measurable (fun ω => x ω i)) (hx' : ∀ i, Measurable (fun ω => x' ω i))
    (hy : ∀ j, Measurable (fun ω => y ω j)) (hy' : ∀ j, Measurable (fun ω => y' ω j))
    {ε : ℝ} (hε : 0 ≤ ε)
    (hX : ∀ i, (∫⁻ ω, ENNReal.ofReal |x ω i-x' ω i| ∂μ) ≤ ENNReal.ofReal ε)
    (hY : ∀ j, (∫⁻ ω, ENNReal.ofReal |y ω j-y' ω j| ∂ν) ≤ ENNReal.ofReal ε) :
    Integrable (fun ω => dist (anchor ω,x ω.1,y ω.2) (anchor ω,x' ω.1,y' ω.2)) (μ.prod ν) ∧
      (∫ ω, dist (anchor ω,x ω.1,y ω.2) (anchor ω,x' ω.1,y' ω.2) ∂μ.prod ν) ≤
        ((Fintype.card ι : ℝ)+(Fintype.card κ : ℝ))*ε := by
  apply integrable_anchored_endpoint_distance_and_integral_le anchor
    (fun ω => x ω.1) (fun ω => x' ω.1) (fun ω => y ω.2) (fun ω => y' ω.2)
    (fun i => (hx i).comp measurable_fst) (fun i => (hx' i).comp measurable_fst)
    (fun j => (hy j).comp measurable_snd) (fun j => (hy' j).comp measurable_snd) hε
  · intro i
    have hm : Measurable (fun ω => ENNReal.ofReal |x ω i-x' ω i|) := by
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using ((hx i).sub (hx' i)).norm.ennreal_ofReal
    have hFst : MeasurePreserving (Prod.fst : Ω × Ω' → Ω) (μ.prod ν) μ := measurePreserving_fst
    exact (hFst.lintegral_comp hm).le.trans (hX i)
  · intro j
    have hm : Measurable (fun ω => ENNReal.ofReal |y ω j-y' ω j|) := by
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using ((hy j).sub (hy' j)).norm.ennreal_ofReal
    have hSnd : MeasurePreserving (Prod.snd : Ω × Ω' → Ω') (μ.prod ν) ν := measurePreserving_snd
    exact (hSnd.lintegral_comp hm).le.trans (hY j)

end SineBetaTailTriviality

end
