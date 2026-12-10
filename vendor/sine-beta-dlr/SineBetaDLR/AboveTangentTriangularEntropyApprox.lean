module

public import SineBetaDLR.AboveTangentTriangularInterval
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

open Filter InformationTheory MeasureTheory Set
open scoped ENNReal Topology

namespace SineBetaDLR

noncomputable section

private theorem abs_intervalClip_sub_le {a b z : ℝ} (hz : z ∈ Icc a b) (x : ℝ) :
    |intervalClip a b x - z| ≤ |x - z| := by
  have h : intervalClip a b z = z := by
    rw [intervalClip, min_eq_right hz.2, max_eq_right hz.1]
  rw [← h] at ⊢
  conv_rhs => rw [h]
  unfold intervalClip
  calc
    _ ≤ |min b x - min b z| := by
      simpa only [max_comm a] using abs_max_sub_max_le_abs (min b x) (min b z) a
    _ ≤ _ := by
      simpa only [sub_self, abs_zero, max_eq_right (abs_nonneg (x - z))] using
        abs_min_sub_min_le_max b x b z

private theorem exists_klFun_lipschitz_bound {a b : ℝ} (ha : 0 < a) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x y, x ∈ Icc a b → y ∈ Icc a b →
      |klFun x - klFun y| ≤ M * |x - y| := by
  have hc : ContinuousOn (fun z : ℝ => ‖Real.log z‖) (Icc a b) :=
    (Real.continuousOn_log.mono (t := Icc a b) fun z hz => (ha.trans_le hz.1).ne').norm
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hc
  refine ⟨max 1 M, (zero_le_one' ℝ).trans (le_max_left _ _), ?_⟩
  intro x y hx hy
  have hd (z : ℝ) (hz : z ∈ Icc a b) :
      HasDerivWithinAt klFun (Real.log z) (Icc a b) z :=
    (hasDerivAt_klFun (ha.trans_le hz.1).ne').hasDerivWithinAt
  have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := max 1 M) hd
    (fun z hz => (hM (mem_image_of_mem _ hz)).trans (le_max_right _ _)) hy hx
  simpa only [Real.norm_eq_abs] using h

private theorem klFun_intervalClip_le {a b x : ℝ} (ha : a ≤ 1) (hb : 1 ≤ b)
    (hx : 0 ≤ x) :
    klFun (intervalClip a b x) ≤ klFun x := by
  have h01 : (1 : ℝ) ∈ Ici 0 := zero_le_one
  have hn := klFun_nonneg hx
  by_cases h : x ≤ 1
  · have hMem : intervalClip a b x ∈ Icc x 1 := by
      rw [intervalClip, min_eq_right (h.trans hb)]
      exact ⟨le_max_right _ _, max_le ha h⟩
    simpa only [klFun_one, max_eq_left hn] using
      convexOn_klFun.le_max_of_mem_Icc hx h01 hMem
  · have h' := le_of_lt (lt_of_not_ge h)
    have hMem : intervalClip a b x ∈ Icc 1 x := by
      rw [intervalClip, max_eq_right (ha.trans (le_min hb h'))]
      exact ⟨le_min hb h', min_le_right _ _⟩
    simpa only [klFun_one, max_eq_right hn] using
      convexOn_klFun.le_max_of_mem_Icc h01 hx hMem

private theorem intervalClip_inv_nat_tendsto {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ => intervalClip (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) x)
      atTop (𝓝 x) := by
  have h₁ : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h₂ : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1))
      tendsto_natCast_atTop_atTop
  have h := h₁.max (tendsto_const_nhds (x := x) (f := (atTop : Filter ℕ)))
  rw [max_eq_right hx] at h
  apply h.congr'
  filter_upwards [h₂.eventually (eventually_ge_atTop x)] with n hn
  exact congrArg (max (1 / ((n : ℝ) + 1))) (min_eq_right hn).symm

/-- Approximate a nonnegative density in absolute first moment and entropy
by a continuous density with a positive lower bound and finite upper bound. -/
theorem exists_continuous_positive_entropyApprox {X : Type*} [TopologicalSpace X] [NormalSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] [μ.WeaklyRegular] {r : X → ℝ}
    (hr₀ : ∀ x, 0 ≤ r x) (hr : Integrable r μ)
    (hkr : Integrable (fun x => klFun (r x)) μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : X → ℝ, Continuous q ∧
      (∃ c C : ℝ, 0 < c ∧ ∀ x, q x ∈ Icc c C) ∧
      (∫ x, |q x - r x| ∂μ) < ε ∧
      |(∫ x, klFun (q x) ∂μ) - ∫ x, klFun (r x) ∂μ| < ε := by
  let a (n : ℕ) := 1 / ((n : ℝ) + 1)
  let b (n : ℕ) := (n : ℝ) + 1
  let k (n : ℕ) (x : X) := intervalClip (a n) (b n) (r x)
  have hab₀ (n : ℕ) : 0 < a n := by dsimp only [a]; positivity
  have hb (n : ℕ) : (1 : ℝ) ≤ b n := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have ha (n : ℕ) : a n ≤ 1 := by
    change 1 / b n ≤ 1
    exact (div_le_one (zero_lt_one.trans_le (hb n))).mpr (hb n)
  have hab (n : ℕ) : a n ≤ b n := (ha n).trans (hb n)
  have hk₀ (n : ℕ) (x : X) : k n x ∈ Icc (a n) (b n) :=
    ⟨le_max_left _ _, max_le (hab n) (min_le_left _ _)⟩
  have hkA (n : ℕ) : AEStronglyMeasurable (k n) μ :=
    (show Continuous (intervalClip (a n) (b n)) from
      continuous_const.max (continuous_const.min continuous_id)).comp_aestronglyMeasurable
        hr.aestronglyMeasurable
  have hkInt (n : ℕ) : Integrable (k n) μ := by
    refine (integrable_const (b n)).mono' (hkA n) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg ((hab₀ n).le.trans (hk₀ n x).1)]
    exact (hk₀ n x).2
  have hpoint (x : X) : Tendsto (fun n => k n x) atTop (𝓝 (r x)) :=
    intervalClip_inv_nat_tendsto (hr₀ x)
  have hkl (n : ℕ) (x : X) : klFun (k n x) ≤ klFun (r x) :=
    klFun_intervalClip_le (ha n) (hb n) (hr₀ x)
  have klInt (n : ℕ) : Integrable (fun x => klFun (k n x)) μ := by
    refine hkr.mono' (continuous_klFun.comp_aestronglyMeasurable (hkA n)) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (klFun_nonneg ((hab₀ n).le.trans (hk₀ n x).1))]
    exact hkl n x
  have hdom (n : ℕ) (x : X) : |k n x - r x| ≤ 1 + r x := by
    have hk : k n x ≤ 1 + r x := max_le
      ((ha n).trans (le_add_of_nonneg_right (hr₀ x)))
      ((min_le_right _ _).trans (le_add_of_nonneg_left zero_le_one))
    have hp := (hab₀ n).le.trans (hk₀ n x).1
    exact abs_le.mpr ⟨by linarith, by linarith [hr₀ x]⟩
  have hL1 : Tendsto (fun n => ∫ x, |k n x - r x| ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun (n : ℕ) x => |k n x - r x|) (f := fun _ => (0 : ℝ)) (fun x => 1 + r x)
      (fun n => continuous_abs.comp_aestronglyMeasurable ((hkA n).sub hr.aestronglyMeasurable)) ((integrable_const _).add hr)
      (fun n => ae_of_all _ fun x => by simpa only [Real.norm_eq_abs, abs_abs] using hdom n x)
      (ae_of_all _ fun x => by simpa only [sub_self, abs_zero] using
        ((hpoint x).sub (tendsto_const_nhds (x := r x))).abs)
    simpa only [integral_zero] using h
  have hKL : Tendsto (fun n => ∫ x, klFun (k n x) ∂μ) atTop
      (𝓝 (∫ x, klFun (r x) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => klFun (r x))
      (fun n => (klInt n).aestronglyMeasurable) hkr (fun n => ae_of_all _ fun x => ?_)
      (ae_of_all _ fun x => (continuous_klFun.continuousAt.tendsto).comp (hpoint x))
    rw [Real.norm_of_nonneg (klFun_nonneg ((hab₀ n).le.trans (hk₀ n x).1))]
    exact hkl n x
  have hhalf : 0 < ε / 2 := half_pos hε
  have hKL' : Tendsto (fun n => |(∫ x, klFun (k n x) ∂μ) - ∫ x, klFun (r x) ∂μ|)
      atTop (𝓝 0) := by
    simpa only [sub_self, abs_zero] using (hKL.sub (tendsto_const_nhds (x := ∫ x, klFun (r x) ∂μ))).abs
  obtain ⟨n, hL, hK⟩ := ((hL1.eventually (gt_mem_nhds hhalf)).and
    (hKL'.eventually (gt_mem_nhds hhalf))).exists
  obtain ⟨M, hM, hLip⟩ := exists_klFun_lipschitz_bound (b := b n) (hab₀ n)
  let η := ε / (2 * (M + 1))
  have hη : 0 < η := by dsimp only [η]; positivity
  have hηle : η ≤ ε / 2 := by
    dsimp only [η]
    exact div_le_div_of_nonneg_left hε.le (by norm_num) (by linarith)
  have hηM : M * η ≤ ε / 2 := by
    calc
      _ ≤ (M + 1) * η := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hη.le
      _ = _ := by
        dsimp only [η]
        field_simp [show M + 1 ≠ 0 by positivity]
  obtain ⟨u, hu, huInt⟩ := (hkInt n).exists_boundedContinuous_integral_sub_le hη
  let q (x : X) := intervalClip (a n) (b n) (u x)
  have hq : Continuous q := continuous_const.max (continuous_const.min u.continuous)
  have hqB (x : X) : q x ∈ Icc (a n) (b n) :=
    ⟨le_max_left _ _, max_le (hab n) (min_le_left _ _)⟩
  have hqI : Integrable q μ := by
    refine (integrable_const (b n)).mono' hq.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg ((hab₀ n).le.trans (hqB x).1)]
    exact (hqB x).2
  have hqKlI : Integrable (fun x => klFun (q x)) μ := by
    refine (integrable_const (M * (b n - a n) + klFun (a n))).mono'
      (continuous_klFun.comp hq).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    have h := hLip _ _ (hqB x) ⟨le_rfl, hab n⟩
    rw [abs_of_nonneg (sub_nonneg.mpr (hqB x).1)] at h
    have h₁ := le_abs_self (klFun (q x) - klFun (a n))
    have h₂ := mul_le_mul_of_nonneg_left (sub_le_sub_right (hqB x).2 (a n)) hM
    rw [Real.norm_of_nonneg (klFun_nonneg ((hab₀ n).le.trans (hqB x).1))]
    linarith
  have hdist (x : X) : |q x - k n x| ≤ |u x - k n x| :=
    abs_intervalClip_sub_le (hk₀ n x) _
  have hLnear : (∫ x, |q x - k n x| ∂μ) ≤ η := by
    refine (integral_mono (hqI.sub (hkInt n)).abs (huInt.sub (hkInt n)).abs hdist).trans ?_
    change (∫ x, |u x - k n x| ∂μ) ≤ η
    simp only [Real.norm_eq_abs] at hu
    simpa only [abs_sub_comm] using hu
  refine ⟨q, hq, ⟨a n, b n, hab₀ n, hqB⟩, ?_, ?_⟩
  · have h₁ : Integrable (fun x => |q x - k n x|) μ := (hqI.sub (hkInt n)).abs
    have h₂ : Integrable (fun x => |k n x - r x|) μ := ((hkInt n).sub hr).abs
    have h₃ : Integrable (fun x => |q x - r x|) μ := (hqI.sub hr).abs
    have h : (∫ x, |q x - r x| ∂μ) ≤ ∫ x, |q x - k n x| + |k n x - r x| ∂μ :=
      integral_mono h₃ (h₁.add h₂) (fun x => abs_sub_le (q x) (k n x) (r x))
    rw [integral_add h₁ h₂] at h
    exact lt_of_le_of_lt h (by linarith)
  · have hDiff : |(∫ x, klFun (q x) ∂μ) - ∫ x, klFun (k n x) ∂μ| ≤ M * η := by
      rw [← integral_sub hqKlI (klInt n), ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have h₁ : Integrable (fun x => ‖klFun (q x) - klFun (k n x)‖) μ :=
        (hqKlI.sub (klInt n)).norm
      have h₂ : Integrable (fun x => M * |q x - k n x|) μ :=
        ((hqI.sub (hkInt n)).abs).const_mul M
      have h := integral_mono h₁ h₂ (fun x => by
        change ‖klFun (q x) - klFun (k n x)‖ ≤ M * |q x - k n x|
        rw [Real.norm_eq_abs]
        exact hLip _ _ (hqB x) (hk₀ n x))
      rw [integral_const_mul] at h
      exact h.trans (mul_le_mul_of_nonneg_left hLnear hM)
    exact (abs_sub_le _ (∫ x, klFun (k n x) ∂μ) _).trans_lt (by linarith)

end

end SineBetaDLR

end
