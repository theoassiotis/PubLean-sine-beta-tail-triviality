module

public import SineBetaDLR.ConfigurationVague
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section

open MeasureTheory Set
open scoped Classical BigOperators

namespace SineBetaDLR

noncomputable section

/-- Count of labelled interior points strictly before a spatial parameter. -/
def tupleCumulative {n : ℕ} (x : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ i, (Ioi (x i)).indicator (fun _ => (1 : ℝ)) t

private theorem intervalIntegral_indicator_Ioi {a b x : ℝ} (hax : a ≤ x)
    (hxb : x ≤ b) (f : ℝ → ℝ) :
    (∫ t in a..b, (Ioi x).indicator f t) = ∫ t in x..b, f t := by
  rw [intervalIntegral.integral_of_le (hax.trans hxb), intervalIntegral.integral_of_le hxb,
    integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
  congr 2
  ext t
  simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
  exact ⟨fun ⟨h₁, _, h₂⟩ => ⟨h₁, h₂⟩, fun ⟨h₁, h₂⟩ => ⟨h₁, hax.trans_lt h₁, h₂⟩⟩

theorem tupleCumulative_mul_eq_sum_indicator {n : ℕ} (x : Fin n → ℝ)
    (f : ℝ → ℝ) (t : ℝ) :
    tupleCumulative x t * f t = ∑ i, (Ioi (x i)).indicator f t := by
  rw [tupleCumulative, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases ht : t ∈ Ioi (x i) <;> simp [ht]

theorem intervalIntegrable_tupleCumulative_mul {n : ℕ} (x : Fin n → ℝ)
    {a b : ℝ} {f : ℝ → ℝ} (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun t => tupleCumulative x t * f t) volume a b := by
  have hs : ∀ i : Fin n, IntervalIntegrable ((Ioi (x i)).indicator f) volume a b :=
    fun i => ⟨Integrable.indicator hf.1 measurableSet_Ioi, Integrable.indicator hf.2 measurableSet_Ioi⟩
  have hFn : (∑ i : Fin n, (Ioi (x i)).indicator f) =
      (fun t => tupleCumulative x t * f t) := by
    funext t
    rw [tupleCumulative_mul_eq_sum_indicator, Finset.sum_apply]
  rw [← hFn]
  exact IntervalIntegrable.sum Finset.univ (fun i _ => hs i)

/-- Finite Stieltjes integration by parts for a labelled counting measure
minus a constant-density background on `[a,b]`. The cumulative count uses
a strict inequality at the running time and retains the endpoints of the
finite atomic charge. The boundary term is exactly its total mass. -/
theorem sum_sub_background_eq_cumulative {n : ℕ} (x : Fin n → ℝ)
    {a b c : ℝ} (hab : a ≤ b) (hx : ∀ i, x i ∈ Icc a b)
    {f df : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (hdf : ContinuousOn df (Icc a b))
    (hDeriv : ∀ t ∈ Ioo a b, HasDerivAt f (df t) t) :
    (∑ i, f (x i)) - c * (∫ t in a..b, f t) =
      f b * ((n : ℝ) - c * (b - a)) -
        ∫ t in a..b, (tupleCumulative x t - c * (t - a)) * df t := by
  have hdfInt : IntervalIntegrable df volume a b := ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hab] using hdf)
  have hfInt : IntervalIntegrable f volume a b := ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hab] using hf)
  have hSmooth (i : Fin n) :
      (∫ t in x i..b, df t) = f b - f (x i) := by
    have hSub : Icc (x i) b ⊆ Icc a b := Icc_subset_Icc_left (hx i).1
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (hx i).2 (hf.mono hSub)
    · exact fun t ht => hDeriv t ⟨(hx i).1.trans_lt ht.1, ht.2⟩
    · exact ContinuousOn.intervalIntegrable (by
        simpa only [uIcc_of_le (hx i).2] using hdf.mono hSub)
  have hStepInt (i : Fin n) :
      IntervalIntegrable ((Ioi (x i)).indicator df) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact Integrable.indicator hdfInt.1 measurableSet_Ioi
  have hAtom : (∫ t in a..b, tupleCumulative x t * df t) =
      (n : ℝ) * f b - ∑ i, f (x i) := by
    simp_rw [tupleCumulative_mul_eq_sum_indicator]
    rw [intervalIntegral.integral_finsetSum (fun i _ => hStepInt i)]
    simp_rw [fun i => intervalIntegral_indicator_Ioi (hx i).1 (hx i).2 df, hSmooth]
    simp [Finset.sum_sub_distrib, nsmul_eq_mul]
  have hProd : ContinuousOn (fun t => (t - a) * df t) (Icc a b) :=
    (continuous_id.sub continuous_const).continuousOn.mul hdf
  have hProdInt : IntervalIntegrable (fun t => (t - a) * df t) volume a b :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hab] using hProd)
  have hFTC : (∫ t in a..b, f t + (t - a) * df t) = (b - a) * f b := by
    have hCF : ContinuousOn (fun t => (t - a) * f t) (Icc a b) :=
      (continuous_id.sub continuous_const).continuousOn.mul hf
    have hGrad (t : ℝ) (ht : t ∈ Ioo a b) :
        HasDerivAt (fun t => (t - a) * f t) (f t + (t - a) * df t) t := by
      convert ((hasDerivAt_id t).sub_const a).mul (hDeriv t ht) using 1
      · funext y
        simp only [Pi.mul_apply, id_eq]
      · simp only [id_eq, one_mul]
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hCF
      hGrad (hfInt.add hProdInt)
  have hBG : (∫ t in a..b, (t - a) * df t) =
      (b - a) * f b - ∫ t in a..b, f t := by
    rw [intervalIntegral.integral_add hfInt hProdInt] at hFTC
    linarith
  have hAInt := intervalIntegrable_tupleCumulative_mul x hdfInt
  have hIntRep : (fun t => (tupleCumulative x t - c * (t - a)) * df t) =
      (fun t => tupleCumulative x t * df t - c * ((t - a) * df t)) := by
    funext t
    ring
  rw [hIntRep, intervalIntegral.integral_sub hAInt (hProdInt.const_mul c),
    intervalIntegral.integral_const_mul, hAtom, hBG]
  ring

end

end SineBetaDLR

end
