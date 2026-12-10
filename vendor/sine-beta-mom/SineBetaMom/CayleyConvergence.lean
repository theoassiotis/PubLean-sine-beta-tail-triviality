module

public import SineBetaMom.CayleyPolynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Topology.UniformSpace.CompactConvergence

@[expose] public section

open Filter Set
open scoped Topology

namespace SineBetaMom

private theorem scaledDeriv_tendstoLocallyUniformly {f : ℂ → ℂ} {a : ℂ}
    (hDeriv : HasDerivAt f a 0) (hZero : f 0 = 0) :
    TendstoLocallyUniformly
      (fun (n : ℕ) z => (n : ℂ) * f (z / (2 * (n : ℂ)))) (fun z => a * (z / 2)) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
  let R := max 1 R₀
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have hRK (z : ℂ) (hz : z ∈ K) : ‖z‖ ≤ R := (hR₀ z hz).trans (le_max_right _ _)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hLocal := Asymptotics.isLittleO_iff.mp hDeriv.isLittleO (div_pos hε hR)
  obtain ⟨r, hr, hSmall⟩ := Metric.eventually_nhds_iff.mp hLocal
  have hTendsto : Tendsto (fun n : ℕ => R / (2 * (n : ℝ))) atTop (𝓝 0) := by
    simp_rw [← div_div]
    exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, hTendsto (gt_mem_nhds hr)] with n hn hnr
  intro z hz
  let w : ℂ := z / (2 * (n : ℂ))
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hw : ‖w‖ = ‖z‖ / (2 * (n : ℝ)) := by
    simp [w]
  have hwr : dist w 0 < r := by
    rw [dist_zero_right, hw]
    exact (div_le_div_of_nonneg_right (hRK z hz) (by positivity)).trans_lt hnr
  have hDiff : ‖f w - w * a‖ ≤ (ε / R) * ‖w‖ := by
    simpa only [hZero, sub_zero, smul_eq_mul] using hSmall hwr
  have hNZ : (n : ℂ) * (w * a) = a * (z / 2) := by
    unfold w
    field_simp
  rw [dist_comm, dist_eq_norm, ← hNZ, ← mul_sub, norm_mul, Complex.norm_natCast]
  calc
    (n : ℝ) * ‖f w - w * a‖ ≤ (n : ℝ) * ((ε / R) * ‖w‖) :=
      mul_le_mul_of_nonneg_left hDiff hnR.le
    _ ≤ (n : ℝ) * ((ε / R) * (R / (2 * (n : ℝ)))) := by
      rw [hw]
      gcongr
      exact hRK z hz
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

theorem cayleyRescaledArgument_tendstoLocallyUniformly :
    TendstoLocallyUniformly cayleyRescaledArgument (fun z => z / 2) atTop := by
  have hTan : HasDerivAt Complex.tan 1 0 := by
    simpa using Complex.hasDerivAt_tan (x := 0) (by simp)
  change TendstoLocallyUniformly (fun (n : ℕ) z => (n : ℂ) * Complex.tan (z / (2 * (n : ℂ)))) _ _
  simpa only [one_mul] using
    scaledDeriv_tendstoLocallyUniformly hTan Complex.tan_zero

private theorem norm_pow_sub_one_le (a : ℂ) (n : ℕ) :
    ‖a ^ n - 1‖ ≤ (1 + ‖a - 1‖) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hA : ‖a‖ ≤ 1 + ‖a - 1‖ := by
        calc
          ‖a‖ = ‖(1 : ℂ) + (a - 1)‖ := by congr 1; ring
          _ ≤ 1 + ‖a - 1‖ := by simpa using norm_add_le (1 : ℂ) (a - 1)
      have hNonneg : 0 ≤ (1 + ‖a - 1‖) ^ n - 1 := (norm_nonneg _).trans ih
      have hSplit : a ^ (n + 1) - 1 = (a ^ n - 1) * a + (a - 1) := by
        rw [pow_succ]
        ring
      rw [hSplit]
      calc
        _ ≤ ‖(a ^ n - 1) * a‖ + ‖a - 1‖ := norm_add_le _ _
        _ = ‖a ^ n - 1‖ * ‖a‖ + ‖a - 1‖ := by rw [norm_mul]
        _ ≤ ((1 + ‖a - 1‖) ^ n - 1) * (1 + ‖a - 1‖) + ‖a - 1‖ :=
          add_le_add_left (mul_le_mul ih hA (norm_nonneg _) hNonneg) _
        _ = _ := by rw [pow_succ]; ring

private theorem norm_pow_sub_one_le_exp (a : ℂ) (n : ℕ) :
    ‖a ^ n - 1‖ ≤ Real.exp ((n : ℝ) * ‖a - 1‖) - 1 := by
  apply (norm_pow_sub_one_le a n).trans
  rw [Real.exp_nat_mul]
  exact sub_le_sub_right (pow_le_pow_left₀ (by positivity)
    (by simpa only [add_comm] using Real.add_one_le_exp ‖a - 1‖) _) _

theorem cayleyCosPower_tendstoLocallyUniformly :
    TendstoLocallyUniformly
      (fun (n : ℕ) z => Complex.cos (z / (2 * (n : ℂ))) ^ n) (fun _ => 1) atTop := by
  have hCos : HasDerivAt (fun z : ℂ => Complex.cos z - 1) 0 0 := by
    simpa only [Complex.sin_zero, neg_zero] using (Complex.hasDerivAt_cos 0).sub_const 1
  have hL := scaledDeriv_tendstoLocallyUniformly hCos (by simp)
  rw [tendstoLocallyUniformly_iff_forall_isCompact] at hL ⊢
  intro K hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hExpZero : ContinuousAt Real.exp 0 := Real.continuous_exp.continuousAt
  obtain ⟨r, hr, hExp⟩ := Metric.continuousAt_iff.mp hExpZero ε hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (hL K hK)) r hr] with n hn
  intro z hz
  specialize hn z hz
  simp only [zero_mul, dist_zero_left, norm_mul, Complex.norm_natCast] at hn
  let b := (n : ℝ) * ‖Complex.cos (z / (2 * (n : ℂ))) - 1‖
  have hb : 0 ≤ b := by unfold b; positivity
  have hE := hExp (x := b) (by simpa [Real.dist_eq, abs_of_nonneg hb] using hn)
  rw [dist_comm, dist_eq_norm]
  exact (norm_pow_sub_one_le_exp _ _).trans_lt (by
    simpa [Real.dist_eq, Real.exp_zero, abs_of_nonneg
      (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hb))] using hE)

private theorem tendstoLocallyUniformly_comp_moving {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    {G : ℕ → ℂ → ℂ} {g : ℂ → ℂ} (hF : TendstoLocallyUniformly F f atTop)
    (hG : TendstoLocallyUniformly G g atTop) (hf : Continuous f) (hg : Continuous g) :
    TendstoLocallyUniformly (fun n z => F n (G n z)) (fun z => f (g z)) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact] at hF hG ⊢
  intro K hK
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp (hK.image hg).isBounded
  let B : Set ℂ := Metric.closedBall 0 (R + 1)
  have hB : IsCompact B := isCompact_closedBall _ _
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hε₂ : 0 < ε / 2 := by positivity
  obtain ⟨δ, hδ, hContinuity⟩ :=
    Metric.uniformContinuousOn_iff.mp (hB.uniformContinuousOn_of_continuous hf.continuousOn) (ε / 2) hε₂
  have hWidth : 0 < min 1 δ := lt_min zero_lt_one hδ
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (hG K hK)) _ hWidth,
    (Metric.tendstoUniformlyOn_iff.mp (hF B hB)) _ hε₂] with n hn hnF
  intro z hz
  have hgz : ‖g z‖ ≤ R := hR _ ⟨z, hz, rfl⟩
  have hD : dist (G n z) (g z) < min 1 δ := by simpa [dist_comm] using hn z hz
  have hgB : g z ∈ B := by
    change g z ∈ Metric.closedBall 0 (R + 1)
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hgz.trans (le_add_of_nonneg_right zero_le_one)
  have hGB : G n z ∈ B := by
    change G n z ∈ Metric.closedBall 0 (R + 1)
    rw [Metric.mem_closedBall, dist_zero_right]
    have hDif := hD.trans_le (min_le_left _ _)
    rw [dist_eq_norm] at hDif
    calc
      ‖G n z‖ = ‖(G n z - g z) + g z‖ := by rw [sub_add_cancel]
      _ ≤ ‖G n z - g z‖ + ‖g z‖ := norm_add_le _ _
      _ ≤ R + 1 := by linarith
  have hDf := hContinuity _ hGB _ hgB (hD.trans_le (min_le_right _ _))
  have hFn : dist (F n (G n z)) (f (G n z)) < ε / 2 := by
    simpa [dist_comm] using hnF _ hGB
  rw [dist_comm]
  exact (dist_triangle _ (f (G n z)) _).trans_lt (by linarith)

/-- Compact-open limits of the Cayley row polynomials give the required
centred secular limit with the exact factor of two in the argument. -/
theorem tendstoLocallyUniformly_centredQ_of_cayley {u : (N : ℕ) → Angles N} {f : ℂ → ℂ}
    (hf : Continuous f)
    (h : TendstoLocallyUniformly (fun N => cayleyScaledCharacteristic (u N)) f atTop) :
    TendstoLocallyUniformly
      (fun N => centredQ (fun j => principalAngle (cayleyAngle (u N j))))
      (fun z => f (z / 2)) atTop := by
  have hMove := tendstoLocallyUniformly_comp_moving h cayleyRescaledArgument_tendstoLocallyUniformly
    hf (continuous_id.div_const 2)
  have hProduct := cayleyCosPower_tendstoLocallyUniformly.mul₀ hMove continuous_const
    (hf.comp (continuous_id.div_const 2))
  have hProd : TendstoLocallyUniformly
      (fun (n : ℕ) z => Complex.cos (z / (2 * (n : ℂ))) ^ n *
        cayleyScaledCharacteristic (u n) (cayleyRescaledArgument n z)) (fun z => f (z / 2)) atTop := by
    change TendstoLocallyUniformly (fun (n : ℕ) z =>
      Complex.cos (z / (2 * (n : ℂ))) ^ n * cayleyScaledCharacteristic (u n) (cayleyRescaledArgument n z))
      (fun z => 1 * f (z / 2)) atTop at hProduct
    simpa only [one_mul] using hProduct
  rw [tendstoLocallyUniformly_iff_forall_isCompact] at hProd ⊢
  intro K hK
  have hCos := tendstoLocallyUniformly_iff_forall_isCompact.mp cayleyCosPower_tendstoLocallyUniformly K hK
  have hProdK := hProd K hK
  rw [Metric.tendstoUniformlyOn_iff] at hCos hProdK ⊢
  intro ε hε
  filter_upwards [eventually_gt_atTop 0, hCos 1 zero_lt_one, hProdK ε hε] with N hN hNear hP
  intro z hz
  have hNonzero : Complex.cos (z / (2 * (N : ℂ))) ≠ 0 := by
    intro hZero
    have hDist := hNear z hz
    rw [hZero, zero_pow hN.ne'] at hDist
    simp [dist_eq_norm] at hDist
  rw [centredQ_eq_cayleyScaledCharacteristic hN _ z hNonzero]
  exact hP z hz

end SineBetaMom

end
