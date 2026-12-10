module

public import SineBetaMom.BrownianNoiseExistenceGrid
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter Set
open scoped NNReal Topology

namespace SineBetaMom

private theorem gridPoint_coe (n k : ℕ) :
    (brownianGridPoint n k : ℝ) = (k : ℝ) / (32 : ℝ)^n := by
  simp [brownianGridPoint, div_eq_mul_inv]

private theorem gridApproximations_tendsto (t : ℝ≥0) :
    Tendsto (fun n => brownianGridApprox n t) atTop (𝓝 t) := by
  have hq : Tendsto (fun n : ℕ => ((32 : ℝ)^n)⁻¹) atTop (𝓝 0) := by
    simp only [← inv_pow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hq.eventually_lt_const hε] with n h
  have h₁ := brownianGridApprox_le n t
  have h₂ := brownianGridApprox_sub_lt n t
  rw [dist_comm]
  change dist (t : ℝ) (brownianGridApprox n t : ℝ) < ε
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h₁))]
  exact h₂.trans h

private theorem gridIndex_bounds (n : ℕ) (t : ℝ≥0) :
    (brownianGridIndex n t : ℝ) ≤ (t : ℝ) * (32 : ℝ)^n ∧
      (t : ℝ) * (32 : ℝ)^n < (brownianGridIndex n t : ℝ) + 1 :=
  ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩

private theorem gridIndex_le (n M : ℕ) {t : ℝ≥0} (ht : t ≤ M) :
    brownianGridIndex n t ≤ M * 32^n := by
  have h := (gridIndex_bounds n t).1.trans
    (mul_le_mul_of_nonneg_right (show (t : ℝ) ≤ (M : ℝ) by exact_mod_cast ht) (by positivity))
  exact_mod_cast h

private theorem gridPoint_refine (n k : ℕ) :
    brownianGridPoint (n+1) (32*k) = brownianGridPoint n k := by
  apply NNReal.coe_injective
  simp only [gridPoint_coe, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
  field_simp

private theorem gridIndex_refine (n : ℕ) (t : ℝ≥0) :
    32 * brownianGridIndex n t ≤ brownianGridIndex (n+1) t ∧
      brownianGridIndex (n+1) t ≤ 32 * brownianGridIndex n t + 32 := by
  constructor
  · change 32 * brownianGridIndex n t ≤ ⌊(t : ℝ) * (32 : ℝ)^(n+1)⌋₊
    apply (Nat.le_floor_iff (by positivity)).mpr
    have h := mul_le_mul_of_nonneg_left (gridIndex_bounds n t).1 (by norm_num : (0 : ℝ) ≤ 32)
    push_cast
    rwa [pow_succ, ← mul_assoc, mul_comm _ (32 : ℝ)]
  · have h₁ := mul_lt_mul_of_pos_left (gridIndex_bounds n t).2 (by norm_num : (0 : ℝ) < 32)
    have h₂ := (gridIndex_bounds (n+1) t).1
    rw [pow_succ] at h₂
    have h : (brownianGridIndex (n+1) t : ℝ) ≤ 32 * (brownianGridIndex n t : ℝ) + 32 := by
      nlinarith
    exact_mod_cast h

private theorem gridIndex_dist {n : ℕ} {s t : ℝ≥0} (hst : s ≤ t)
    (hClose : dist s t ≤ ((32 : ℝ)^n)⁻¹) :
    brownianGridIndex n s ≤ brownianGridIndex n t ∧
      brownianGridIndex n t ≤ brownianGridIndex n s + 1 := by
  have hst' : (s : ℝ) ≤ (t : ℝ) := hst
  constructor
  · exact Nat.floor_mono <| mul_le_mul_of_nonneg_right hst' (by positivity)
  · rw [dist_comm] at hClose
    change dist (t : ℝ) (s : ℝ) ≤ _ at hClose
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst')] at hClose
    have h₀ : ((t : ℝ) - (s : ℝ)) * (32 : ℝ)^n ≤ 1 :=
      (le_div_iff₀ (by positivity)).mp (by simpa only [one_div] using hClose)
    have h : (brownianGridIndex n t : ℝ) < (brownianGridIndex n s : ℝ) + 2 := by
      nlinarith only [h₀, (gridIndex_bounds n t).1, (gridIndex_bounds n s).2]
    have h' : brownianGridIndex n t < brownianGridIndex n s + 2 := by exact_mod_cast h
    omega

private theorem gridDist_le {f : ℕ → ℝ} {i j : ℕ} (hij : i ≤ j) {e : ℝ}
    (hf : ∀ k < j, dist (f (k+1)) (f k) ≤ e) :
    dist (f j) (f i) ≤ ((j-i : ℕ) : ℝ) * e := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    calc
      _ ≤ dist (f (j+1)) (f j) + dist (f j) (f i) := dist_triangle _ _ _
      _ ≤ e + (j-i : ℕ) * e := add_le_add (hf j (Nat.lt_succ_self j))
        (ih fun k hk => hf k (hk.trans (Nat.lt_succ_self j)))
      _ = _ := by rw [Nat.succ_sub hij, Nat.cast_succ]; ring

private theorem gridApproxDist_step {f : ℝ≥0 → ℝ} {M n : ℕ} {e : ℝ} (he : 0 ≤ e)
    (hGrid : ∀ k < M * 32^(n+1),
      dist (f (brownianGridPoint (n+1) (k+1))) (f (brownianGridPoint (n+1) k)) ≤ e)
    {t : ℝ≥0} (ht : t ≤ M) :
    dist (f (brownianGridApprox n t)) (f (brownianGridApprox (n+1) t)) ≤ 32 * e := by
  obtain ⟨hi, hj⟩ := gridIndex_refine n t
  have hji : brownianGridIndex (n+1) t - 32 * brownianGridIndex n t ≤ 32 := by omega
  rw [dist_comm, brownianGridApprox, brownianGridApprox, ← gridPoint_refine n (brownianGridIndex n t)]
  exact (gridDist_le (f := fun k => f (brownianGridPoint (n+1) k)) hi
    (fun k hk => hGrid k (hk.trans_le (gridIndex_le _ _ ht)))).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hji) he)

private theorem gridApproxDist_near {f : ℝ≥0 → ℝ} {M n : ℕ} {e : ℝ} (he : 0 ≤ e)
    (hGrid : ∀ k < M * 32^n,
      dist (f (brownianGridPoint n (k+1))) (f (brownianGridPoint n k)) ≤ e)
    {s t : ℝ≥0} (hs : s ≤ M) (ht : t ≤ M) (hClose : dist s t ≤ ((32 : ℝ)^n)⁻¹) :
    dist (f (brownianGridApprox n s)) (f (brownianGridApprox n t)) ≤ e := by
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm]
    exact this ht hs (dist_comm s t ▸ hClose) (le_of_not_ge hst)
  obtain ⟨hi, hj⟩ := gridIndex_dist hst hClose
  have hn : brownianGridIndex n t - brownianGridIndex n s ≤ 1 := by omega
  rw [brownianGridApprox, brownianGridApprox, dist_comm]
  exact (gridDist_le (f := fun k => f (brownianGridPoint n k)) hi fun k hk =>
    hGrid k (hk.trans_le (gridIndex_le _ _ ht))).trans
      ((mul_le_mul_of_nonneg_right (by exact_mod_cast hn) he).trans_eq (one_mul _))

private theorem gridApproxDist_limit {f : ℝ≥0 → ℝ} (hf : Continuous f) {M N : ℕ}
    {C r : ℝ} (hC : 0 ≤ C) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hGrid : ∀ n ≥ N, ∀ k < M * 32^n,
      dist (f (brownianGridPoint n (k+1))) (f (brownianGridPoint n k)) ≤ C * r^n)
    {n : ℕ} (hn : N ≤ n) {t : ℝ≥0} (ht : t ≤ M) :
    dist (f (brownianGridApprox n t)) (f t) ≤ (32 * C * r / (1-r)) * r^n := by
  have hStep (j : ℕ) :
      dist ((fun i => f (brownianGridApprox (i+n) t)) j)
        ((fun i => f (brownianGridApprox (i+n) t)) (j+1)) ≤ (32 * C * r * r^n) * r^j := by
    have hI : N ≤ j+n+1 := by omega
    change dist (f (brownianGridApprox (j+n) t)) (f (brownianGridApprox (j+1+n) t)) ≤ _
    rw [show j+1+n = j+n+1 by omega]
    calc
      _ ≤ 32 * (C * r^(j+n+1)) :=
        gridApproxDist_step (M := M) (n := j+n)
          (mul_nonneg hC (pow_nonneg hr₀ _)) (hGrid _ hI) ht
      _ = _ := by rw [pow_succ, pow_add]; ring
  have hLim : Tendsto (fun i : ℕ => f (brownianGridApprox (i+n) t)) atTop (𝓝 (f t)) :=
    ((hf.tendsto t).comp (gridApproximations_tendsto t)).comp (tendsto_add_atTop_nat n)
  have h := dist_le_of_le_geometric_of_tendsto₀ r (32 * C * r * r^n) hr₁ hStep hLim
  rw [zero_add] at h
  calc
    _ ≤ (32 * C * r * r^n) / (1-r) := h
    _ = _ := by ring

/-- Summable adjacent mesh increments control the supremum on a unit interval. -/
theorem brownianGrid_unit_sup_bound {f : ℝ≥0 → ℝ} (hf : Continuous f)
    {C : ℝ} (hC : 0 ≤ C)
    (hGrid : ∀ n : ℕ, ∀ k < 32^n,
      dist (f (brownianGridPoint n (k+1))) (f (brownianGridPoint n k)) ≤ C * (1/2 : ℝ)^n)
    {t : ℝ≥0} (ht : t ≤ 1) :
    dist (f t) (f 0) ≤ 33 * C := by
  have ht' : t ≤ ((1 : ℕ) : ℝ≥0) := by simpa using ht
  have hTail := gridApproxDist_limit hf (M := 1) (N := 0) hC
    (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num)
    (fun n _ k hk => hGrid n k (by simpa only [one_mul] using hk)) (n := 0) (by omega) ht'
  have hInd : brownianGridIndex 0 t ≤ 1 := by simpa using gridIndex_le 0 1 ht'
  have hApprox : dist (f (brownianGridApprox 0 t)) (f 0) ≤ C := by
    have hBad : brownianGridIndex 0 t = 0 ∨ brownianGridIndex 0 t = 1 := by omega
    rcases hBad with h | h
    · simp [brownianGridApprox, h, brownianGridPoint, hC]
    · have h1 : brownianGridPoint 0 1 = 1 := by simp [brownianGridPoint]
      have h0 : brownianGridPoint 0 0 = 0 := by simp [brownianGridPoint]
      simpa [brownianGridApprox, h, h1, h0] using hGrid 0 0 (by norm_num)
  have hD := dist_triangle (f t) (f (brownianGridApprox 0 t)) (f 0)
  rw [dist_comm (f t) (f (brownianGridApprox 0 t))] at hD
  norm_num at hTail
  linarith

/-- A geometric adjacent-grid bound gives a quantitative modulus for distances
smaller than the mesh. -/
theorem brownianGrid_near_bound {f : ℝ≥0 → ℝ} (hf : Continuous f) {M N : ℕ}
    {C r : ℝ} (hC : 0 ≤ C) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hGrid : ∀ n ≥ N, ∀ k < M * 32^n,
      dist (f (brownianGridPoint n (k+1))) (f (brownianGridPoint n k)) ≤ C * r^n)
    {n : ℕ} (hn : N ≤ n) {s t : ℝ≥0} (hs : s ≤ M) (ht : t ≤ M)
    (hClose : dist s t ≤ ((32 : ℝ)^n)⁻¹) :
    dist (f s) (f t) ≤ (64 * C * r / (1-r) + C) * r^n := by
  have hS := gridApproxDist_limit hf hC hr₀ hr₁ hGrid hn hs
  have hT := gridApproxDist_limit hf hC hr₀ hr₁ hGrid hn ht
  have hN := gridApproxDist_near (mul_nonneg hC (pow_nonneg hr₀ _)) (hGrid n hn) hs ht hClose
  rw [dist_comm] at hS
  refine (dist_triangle4 (f s) (f (brownianGridApprox n s)) (f (brownianGridApprox n t)) (f t)).trans ?_
  calc
    _ ≤ (32 * C * r / (1-r)) * r^n + C*r^n + (32 * C * r / (1-r)) * r^n :=
      add_le_add_three hS hN hT
    _ = _ := by ring

end SineBetaMom

end
