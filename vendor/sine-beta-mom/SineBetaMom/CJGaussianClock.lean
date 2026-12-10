module

public import SineBetaMom.CJVerticalDiffusionMoments
public import SineBetaMom.HyperbolicLimitPath
public import SineBetaMom.ModifiedVerblunskyTilt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter
open scoped BigOperators NNReal Topology

namespace SineBetaMom

/-- The exact Brownian mesh for a row with `n` disk coefficients and a
separate terminal coefficient. The mesh widths are twice the reciprocal
disk shapes. -/
noncomputable def cjGaussianClock (β : ℝ) (n k : ℕ) : ℝ :=
  (4/β) * ∑ j ∈ Finset.range k, 1 / ((n-j : ℕ) : ℝ)

theorem cjGaussianClock_zero (β : ℝ) (n : ℕ) : cjGaussianClock β n 0 = 0 := by
  simp [cjGaussianClock]

theorem cjGaussianClock_nonneg {β : ℝ} (hβ : 0 < β) (n k : ℕ) :
    0 ≤ cjGaussianClock β n k := by
  unfold cjGaussianClock
  positivity

theorem cjGaussianClock_succ_sub (β : ℝ) (n k : ℕ) :
    cjGaussianClock β n (k + 1) - cjGaussianClock β n k = 4 / β / ((n-k : ℕ) : ℝ) := by
  simp only [cjGaussianClock, Finset.sum_range_succ, one_div]
  ring

theorem finiteVerblunskyShape_castSucc (β : ℝ) {n : ℕ} (j : Fin n) :
    finiteVerblunskyShape β j.castSucc = β * ((n-j.val : ℕ) : ℝ) / 2 := by
  unfold finiteVerblunskyShape
  rfl

theorem cjGaussianClock_succ_sub_eq_shape (β : ℝ) {n : ℕ} (j : Fin n) :
    cjGaussianClock β n (j.val + 1) - cjGaussianClock β n j.val =
      2 / finiteVerblunskyShape β j.castSucc := by
  rw [cjGaussianClock_succ_sub, finiteVerblunskyShape_castSucc, div_div, div_div_eq_mul_div]
  norm_num

/-- The times as nonnegative inputs to the one-sided Brownian path. -/
noncomputable def cjGaussianGrid (β : ℝ) (n : ℕ) (k : Fin (n + 1)) : ℝ≥0 :=
  Real.toNNReal (cjGaussianClock β n k.val)

theorem coe_cjGaussianGrid {β : ℝ} (hβ : 0 < β) (n : ℕ) (k : Fin (n + 1)) :
    (cjGaussianGrid β n k : ℝ) = cjGaussianClock β n k.val :=
  Real.coe_toNNReal _ (cjGaussianClock_nonneg hβ n k.val)

theorem strictMono_cjGaussianGrid {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    StrictMono (cjGaussianGrid β n) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro j
  apply NNReal.coe_lt_coe.mp
  rw [coe_cjGaussianGrid hβ, coe_cjGaussianGrid hβ]
  change cjGaussianClock β n j.val < cjGaussianClock β n (j.val + 1)
  apply sub_pos.mp
  rw [cjGaussianClock_succ_sub]
  exact div_pos (div_pos (by norm_num) hβ) (by exact_mod_cast Nat.sub_pos_of_lt j.isLt)

theorem coe_cjGaussianGrid_width {β : ℝ} (hβ : 0 < β) {n : ℕ} (j : Fin n) :
    ((cjGaussianGrid β n j.succ - cjGaussianGrid β n j.castSucc : ℝ≥0) : ℝ) =
      2 / finiteVerblunskyShape β j.castSucc := by
  rw [NNReal.coe_sub ((strictMono_cjGaussianGrid hβ n).monotone (Fin.castSucc_le_succ j)),
    coe_cjGaussianGrid hβ, coe_cjGaussianGrid hβ]
  exact cjGaussianClock_succ_sub_eq_shape β j

private theorem cjGaussianClock_sub_physical {β : ℝ} {n k : ℕ} (hk : k ≤ n) :
    cjGaussianClock β n k - hyperbolicPhysicalTime β ((k : ℝ)/((n : ℝ)+1)) =
      (4/β) * (Real.eulerMascheroniSeq n - Real.eulerMascheroniSeq (n-k)) := by
  have hSum : (∑ j ∈ Finset.range k, 1 / ((n-j : ℕ) : ℝ)) =
      ∑ j ∈ Finset.range n \ Finset.range (n-k), 1 / ((j : ℝ)+1) := by
    rw [← sum_range_rev_shape_eq_suffix _ hk]
    apply Finset.sum_congr rfl
    intro j hj
    have hlt : j < k := Finset.mem_range.mp hj
    rw [← Nat.cast_succ, show (n - 1 - j).succ = n - j by omega]
  rw [cjGaussianClock, hyperbolicPhysicalTime, hSum, ← cjVerticalDiffusion_harmonic_exact hk]
  ring

theorem eventually_cjGaussianClock_remaining {T : ℝ} (hT : T < 1) (M : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ k ≤ n, (k : ℝ) / ((n : ℝ)+1) ≤ T → M ≤ n-k := by
  have hN : Tendsto (fun n : ℕ => ((n : ℝ)+1)*(1-T)) atTop atTop :=
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).atTop_mul_const (sub_pos.mpr hT)
  filter_upwards [hN.eventually_ge_atTop ((M : ℝ)+1)] with n hn k hk hkT
  have hK := (div_le_iff₀ (by positivity : (0:ℝ) < (n:ℝ)+1)).mp hkT
  have hReal : (M : ℝ) ≤ ((n-k : ℕ) : ℝ) := by
    rw [Nat.cast_sub hk]
    nlinarith
  exact_mod_cast hReal

/-- The Brownian clock agrees uniformly with the physical clock at all
finite mesh points in a compact initial interval. -/
theorem eventually_abs_cjGaussianClock_sub_physical_lt {β T ε : ℝ}
    (hβ : 0 < β) (hT : T < 1) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k ≤ n, (k : ℝ) / ((n : ℝ)+1) ≤ T →
      |cjGaussianClock β n k - hyperbolicPhysicalTime β ((k : ℝ)/((n : ℝ)+1))| < ε := by
  let c := 4/β
  have hc : 0 < c := div_pos (by norm_num) hβ
  let d := ε / (2*c)
  have hd : 0 < d := div_pos hε (by positivity)
  have hEvt := Metric.tendsto_nhds.mp Real.tendsto_eulerMascheroniSeq d hd
  obtain ⟨M, hM⟩ := eventually_atTop.mp hEvt
  filter_upwards [eventually_ge_atTop M, eventually_cjGaussianClock_remaining hT M] with n hn hRem k hk hkT
  have h1 : |Real.eulerMascheroniSeq n - Real.eulerMascheroniConstant| < d := by
    simpa only [Real.dist_eq] using hM n hn
  have h2 : |Real.eulerMascheroniSeq (n-k) - Real.eulerMascheroniConstant| < d := by
    simpa only [Real.dist_eq] using hM (n-k) (hRem k hk hkT)
  have hB : |Real.eulerMascheroniSeq n - Real.eulerMascheroniSeq (n-k)| < 2*d := by
    have hTriangle := abs_sub_le (Real.eulerMascheroniSeq n) Real.eulerMascheroniConstant
      (Real.eulerMascheroniSeq (n-k))
    rw [abs_sub_comm Real.eulerMascheroniConstant] at hTriangle
    linarith
  rw [cjGaussianClock_sub_physical hk, abs_mul]
  change |c| * _ < ε
  rw [abs_of_pos hc]
  calc
    _ < c * (2*d) := mul_lt_mul_of_pos_left hB hc
    _ = ε := by dsimp [d]; field_simp

end SineBetaMom

end
