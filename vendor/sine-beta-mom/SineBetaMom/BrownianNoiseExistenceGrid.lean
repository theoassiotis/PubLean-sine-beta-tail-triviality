module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter
open scoped NNReal Topology

namespace SineBetaMom

/-- Mesh points with spacing 32⁻ⁿ. The choice 32 makes a no-large-jump
estimate summable with quartic moments and threshold 2⁻ⁿ. -/
noncomputable def brownianGridPoint (n k : ℕ) : ℝ≥0 :=
  (k : ℝ≥0) * ((32 : ℝ≥0) ^ n)⁻¹

noncomputable def brownianGridIndex (n : ℕ) (t : ℝ≥0) : ℕ :=
  ⌊(t : ℝ) * (32 : ℝ)^n⌋₊

noncomputable def brownianGridApprox (n : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  brownianGridPoint n (brownianGridIndex n t)

private theorem brownianGridPoint_coe (n k : ℕ) :
    (brownianGridPoint n k : ℝ) = (k : ℝ) * ((32 : ℝ)^n)⁻¹ := by
  simp [brownianGridPoint]

theorem brownianGridPoint_step (n k : ℕ) :
    (brownianGridPoint n (k+1) : ℝ) - (brownianGridPoint n k : ℝ) =
      ((32 : ℝ)^n)⁻¹ := by
  simp only [brownianGridPoint_coe, Nat.cast_succ]
  ring

private theorem brownianGridPoint_refine (n k : ℕ) :
    brownianGridPoint (n+1) (32*k) = brownianGridPoint n k := by
  apply NNReal.coe_injective
  simp only [brownianGridPoint_coe, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
  field_simp

private theorem brownianGridIndex_le (n : ℕ) (t : ℝ≥0) :
    (brownianGridIndex n t : ℝ) ≤ (t : ℝ) * (32 : ℝ)^n :=
  Nat.floor_le (by positivity)

private theorem lt_brownianGridIndex_add_one (n : ℕ) (t : ℝ≥0) :
    (t : ℝ) * (32 : ℝ)^n < (brownianGridIndex n t : ℝ) + 1 :=
  Nat.lt_floor_add_one _

private theorem brownianGridIndex_le_of_le_nat (n M : ℕ) {t : ℝ≥0} (ht : t ≤ M) :
    brownianGridIndex n t ≤ M * 32^n := by
  have ht' : (t : ℝ) ≤ (M : ℝ) := by exact_mod_cast ht
  have h := (brownianGridIndex_le n t).trans (mul_le_mul_of_nonneg_right ht' (by positivity))
  exact_mod_cast h

private theorem brownianGridIndex_refine_le (n : ℕ) (t : ℝ≥0) :
    32 * brownianGridIndex n t ≤ brownianGridIndex (n+1) t ∧
      brownianGridIndex (n+1) t ≤ 32 * brownianGridIndex n t + 32 := by
  constructor
  · change 32 * brownianGridIndex n t ≤ ⌊(t : ℝ) * (32 : ℝ)^(n+1)⌋₊
    apply (Nat.le_floor_iff (by positivity)).mpr
    have h := mul_le_mul_of_nonneg_left (brownianGridIndex_le n t) (by norm_num : (0 : ℝ) ≤ 32)
    push_cast
    rwa [pow_succ, ← mul_assoc, mul_comm _ (32 : ℝ)]
  · have h₀ := mul_lt_mul_of_pos_left (lt_brownianGridIndex_add_one n t) (by norm_num : (0 : ℝ) < 32)
    have h₁ := brownianGridIndex_le (n+1) t
    rw [pow_succ] at h₁
    have h₂ : (brownianGridIndex (n+1) t : ℝ) ≤ 32 * (brownianGridIndex n t : ℝ) + 32 := by
      nlinarith
    exact_mod_cast h₂

private theorem brownianGridIndex_le_succ_of_close {n : ℕ} {s t : ℝ≥0} (hst : s ≤ t)
    (hClose : (t : ℝ) - (s : ℝ) < ((32 : ℝ)^n)⁻¹) :
    brownianGridIndex n s ≤ brownianGridIndex n t ∧
      brownianGridIndex n t ≤ brownianGridIndex n s + 1 := by
  constructor
  · exact Nat.floor_mono <| mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hst) (by positivity)
  · have hPos : 0 < (32 : ℝ)^n := by positivity
    have h₀ : ((t : ℝ) - (s : ℝ)) * (32 : ℝ)^n < 1 :=
      (lt_div_iff₀ hPos).mp (by simpa only [one_div] using hClose)
    have h₁ := brownianGridIndex_le n t
    have h₂ := lt_brownianGridIndex_add_one n s
    have h₃ : (brownianGridIndex n t : ℝ) < (brownianGridIndex n s : ℝ) + 2 := by
      nlinarith only [h₀, h₁, h₂]
    have h₄ : brownianGridIndex n t < brownianGridIndex n s + 2 := by exact_mod_cast h₃
    omega

theorem brownianGridApprox_le (n : ℕ) (t : ℝ≥0) : brownianGridApprox n t ≤ t := by
  apply NNReal.coe_le_coe.mp
  rw [brownianGridApprox, brownianGridPoint_coe, ← div_eq_mul_inv]
  exact (div_le_iff₀ (by positivity)).2 (brownianGridIndex_le n t)

theorem brownianGridApprox_sub_lt (n : ℕ) (t : ℝ≥0) :
    (t : ℝ) - (brownianGridApprox n t : ℝ) < ((32 : ℝ)^n)⁻¹ := by
  rw [brownianGridApprox, brownianGridPoint_coe, ← div_eq_mul_inv, ← one_div]
  have hPos : 0 < (32 : ℝ)^n := by positivity
  calc
    _ = ((t : ℝ) * (32 : ℝ)^n - brownianGridIndex n t) / (32 : ℝ)^n := by
      field_simp
    _ < _ := (div_lt_div_iff_of_pos_right hPos).2 (by
      linarith only [lt_brownianGridIndex_add_one n t])

private theorem grid_dist_le_mul {f : ℕ → ℝ} {i j : ℕ} (hij : i ≤ j) {e : ℝ}
    (hf : ∀ k < j, dist (f (k+1)) (f k) ≤ e) :
    dist (f j) (f i) ≤ (j-i : ℕ) * e := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have ih' := ih (fun k hk => hf k (hk.trans (Nat.lt_succ_self j)))
    have he := hf j (Nat.lt_succ_self j)
    calc
      _ ≤ dist (f (j+1)) (f j) + dist (f j) (f i) := dist_triangle _ _ _
      _ ≤ e + (j-i : ℕ) * e := add_le_add he ih'
      _ = _ := by rw [Nat.succ_sub hij, Nat.cast_succ]; ring

private theorem grid_approxDist_step {f : ℝ≥0 → ℝ} {M N : ℕ}
    (hGrid : ∀ n ≥ N, ∀ k < M * 32^n,
      dist (f (brownianGridPoint n (k+1))) (f (brownianGridPoint n k)) ≤ ((1 / 2 : ℝ)^n))
    {n : ℕ} (hn : N ≤ n) {t : ℝ≥0} (ht : t ≤ M) :
    dist (f (brownianGridApprox n t)) (f (brownianGridApprox (n+1) t)) ≤
      16 * (1 / 2 : ℝ)^n := by
  let i := 32 * brownianGridIndex n t
  let j := brownianGridIndex (n+1) t
  obtain ⟨hi, hj⟩ := brownianGridIndex_refine_le n t
  have hji : j-i ≤ 32 := by omega
  rw [dist_comm, brownianGridApprox, brownianGridApprox,
    ← brownianGridPoint_refine n (brownianGridIndex n t)]
  exact (grid_dist_le_mul (f := fun k => f (brownianGridPoint (n+1) k)) hi (fun k hk =>
    hGrid _ (hn.trans (Nat.le_succ n)) k (hk.trans_le (brownianGridIndex_le_of_le_nat _ _ ht)))).trans
    (calc
      ((j-i : ℕ) : ℝ) * (1 / 2 : ℝ)^(n+1) ≤ 32 * (1 / 2 : ℝ)^(n+1) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hji) (by positivity)
      _ = _ := by rw [pow_succ]; ring)

private theorem grid_approxDist_near {f : ℝ≥0 → ℝ} {M n : ℕ}
    (hGrid : ∀ k < M * 32^n,
      dist (f (brownianGridPoint n (k+1))) (f (brownianGridPoint n k)) ≤ (1 / 2 : ℝ)^n)
    {s t : ℝ≥0} (hs : s ≤ M) (ht : t ≤ M) (hClose : dist s t < ((32 : ℝ)^n)⁻¹) :
    dist (f (brownianGridApprox n s)) (f (brownianGridApprox n t)) ≤ (1 / 2 : ℝ)^n := by
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm]
    exact this ht hs (dist_comm s t ▸ hClose) (le_of_not_ge hst)
  have hClose' : (t : ℝ) - (s : ℝ) < ((32 : ℝ)^n)⁻¹ := by
    rwa [dist_comm, show dist t s = dist (t : ℝ) (s : ℝ) from rfl,
      Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))] at hClose
  obtain ⟨hi, hj⟩ := brownianGridIndex_le_succ_of_close hst hClose'
  have hn : brownianGridIndex n t - brownianGridIndex n s ≤ 1 := by omega
  rw [brownianGridApprox, brownianGridApprox, dist_comm]
  exact (grid_dist_le_mul (f := fun k => f (brownianGridPoint n k)) hi fun k hk =>
    hGrid k (hk.trans_le (brownianGridIndex_le_of_le_nat _ _ ht))).trans
      ((mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (show 0 ≤ (1 / 2 : ℝ)^n by positivity)).trans_eq
        (one_mul _))

/-- The limit recovered from the nested mesh evaluations. -/
noncomputable def brownianGridLimit (f : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  limUnder atTop (fun n => f (brownianGridApprox n t))

private theorem grid_shift_dist_le {f : ℝ≥0 → ℝ} {M N : ℕ}
    (hGrid : ∀ n ≥ N, ∀ k < M * 32^n,
      dist (f (brownianGridPoint n (k+1))) (f (brownianGridPoint n k)) ≤ (1 / 2 : ℝ)^n)
    {n : ℕ} (hn : N ≤ n) {t : ℝ≥0} (ht : t ≤ M) (j : ℕ) :
    dist ((fun i => f (brownianGridApprox (i+n) t)) j)
      ((fun i => f (brownianGridApprox (i+n) t)) (j+1)) ≤
        (16 * (1 / 2 : ℝ)^n) * (1 / 2 : ℝ)^j := by
  convert grid_approxDist_step hGrid (hn.trans (Nat.le_add_left n j)) ht using 1
  · simp [Nat.add_right_comm]
  · rw [pow_add]; ring

/-- A path with eventually small adjacent increments on every bounded
mesh has a continuous version reconstructed from its mesh evaluations. -/
theorem tendsto_brownianGridLimit_and_continuous {f : ℝ≥0 → ℝ}
    (hGrid : ∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ k < M * 32^n,
      dist (f (brownianGridPoint n (k+1))) (f (brownianGridPoint n k)) ≤ (1 / 2 : ℝ)^n) :
    (∀ t, Tendsto (fun n => f (brownianGridApprox n t)) atTop (𝓝 (brownianGridLimit f t))) ∧
      Continuous (brownianGridLimit f) := by
  have ht (t : ℝ≥0) : Tendsto (fun n => f (brownianGridApprox n t)) atTop (𝓝 (brownianGridLimit f t)) := by
    obtain ⟨M, hM⟩ := exists_nat_ge t
    obtain ⟨N, hN⟩ := hGrid M
    have hC := cauchySeq_of_le_geometric _ _ (by norm_num : (1 / 2 : ℝ) < 1)
      (grid_shift_dist_le hN le_rfl hM)
    have h := (tendsto_add_atTop_iff_nat (f := fun n => f (brownianGridApprox n t)) N).mp
      hC.tendsto_limUnder
    unfold brownianGridLimit
    rw [h.limUnder_eq]
    exact h
  refine ⟨ht, ?_⟩
  rw [Metric.continuous_iff]
  intro t ε hε
  obtain ⟨M, hM⟩ := exists_nat_ge (t + 1)
  obtain ⟨N, hN⟩ := hGrid M
  have hT : Tendsto (fun n : ℕ => 65 * (1 / 2 : ℝ)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul <|
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨n, hn, hSmall⟩ := (eventually_ge_atTop N |>.and (hT.eventually_lt_const hε)).exists
  refine ⟨min 1 (((32 : ℝ)^n)⁻¹), lt_min (by norm_num) (by positivity), ?_⟩
  intro s hClose
  have hClose₁ : dist s t < 1 := hClose.trans_le (min_le_left _ _)
  have hClose₂ : dist s t < ((32 : ℝ)^n)⁻¹ := hClose.trans_le (min_le_right _ _)
  have htM : t ≤ M := (le_add_of_nonneg_right (by norm_num : (0 : ℝ≥0) ≤ 1)).trans hM
  have hsM : s ≤ M := by
    apply NNReal.coe_le_coe.mp
    have he : (s : ℝ) - (t : ℝ) ≤ |(s : ℝ) - (t : ℝ)| := le_abs_self _
    have hMt : (t : ℝ) + 1 ≤ M := by exact_mod_cast hM
    change dist (s : ℝ) (t : ℝ) < 1 at hClose₁
    rw [Real.dist_eq] at hClose₁
    change (s : ℝ) ≤ (M : ℝ)
    linarith only [he, hClose₁, hMt]
  have hTail (u : ℝ≥0) (hu : u ≤ M) :
      dist (f (brownianGridApprox n u)) (brownianGridLimit f u) ≤ 32 * (1 / 2 : ℝ)^n := by
    have h := dist_le_of_le_geometric_of_tendsto₀ (1 / 2 : ℝ) (16 * (1 / 2 : ℝ)^n) (by norm_num)
      (grid_shift_dist_le hN hn hu)
      ((ht u).comp (tendsto_add_atTop_nat n))
    convert h using 1
    · simp only [zero_add]
    · ring
  have hNear := grid_approxDist_near (hN n hn) hsM htM hClose₂
  calc
    _ ≤ dist (brownianGridLimit f s) (f (brownianGridApprox n s)) +
          dist (f (brownianGridApprox n s)) (f (brownianGridApprox n t)) +
          dist (f (brownianGridApprox n t)) (brownianGridLimit f t) := dist_triangle4 _ _ _ _
    _ ≤ 65 * (1 / 2 : ℝ)^n := by
      rw [dist_comm (brownianGridLimit f s) (f (brownianGridApprox n s))]
      linarith only [hTail s hsM, hNear, hTail t htM]
    _ < ε := hSmall

end SineBetaMom

end
