module

public import SineBetaMom.CJGaussianClock
public import SineBetaMom.FiniteJacobiCanonicalRealL2
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators NNReal Topology

namespace SineBetaMom

/-- The Brownian grid point used by the finite Jacobi step path at physical time `s`. -/
noncomputable def cjGaussianPhysicalMeshTime (β : ℝ) (n : ℕ) (s : ℝ) : ℝ≥0 :=
  cjGaussianGrid β n ⟨finiteJacobiCellIndex (n+1) s,
    finiteJacobiCellIndex_lt (Nat.zero_lt_succ n) s⟩

theorem monotone_finiteJacobiCellIndex (N : ℕ) : Monotone (finiteJacobiCellIndex N) := by
  intro s t hst
  unfold finiteJacobiCellIndex
  exact min_le_min (Nat.floor_mono (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg _))) le_rfl

theorem monotone_cjGaussianPhysicalMeshTime {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    Monotone (cjGaussianPhysicalMeshTime β n) := by
  intro s t hst
  exact (strictMono_cjGaussianGrid hβ n).monotone
    (Fin.le_iff_val_le_val.mpr (monotone_finiteJacobiCellIndex (n+1) hst))

theorem measurable_cjGaussianPhysicalMeshTime (β : ℝ) (n : ℕ) :
    Measurable (cjGaussianPhysicalMeshTime β n) :=
  (measurable_of_countable (fun k : ℕ => (cjGaussianClock β n k).toNNReal)).comp
    (measurable_finiteJacobiCellIndex (n+1))

@[simp] theorem cjGaussianPhysicalMeshTime_zero (β : ℝ) (n : ℕ) :
    cjGaussianPhysicalMeshTime β n 0 = 0 := by
  simp [cjGaussianPhysicalMeshTime, finiteJacobiCellIndex, cjGaussianGrid, cjGaussianClock_zero]

theorem coe_cjGaussianPhysicalMeshTime {β : ℝ} (hβ : 0 < β) (n : ℕ) (s : ℝ) :
    (cjGaussianPhysicalMeshTime β n s : ℝ) = cjGaussianClock β n (finiteJacobiCellIndex (n+1) s) :=
  coe_cjGaussianGrid hβ _ _

theorem strictMonoOn_hyperbolicPhysicalTime {β : ℝ} (hβ : 0 < β) :
    StrictMonoOn (hyperbolicPhysicalTime β) (Iio (1:ℝ)) := by
  intro s hs t ht hst
  have hLog := Real.log_lt_log (sub_pos.mpr ht) (sub_lt_sub_left hst 1)
  exact mul_lt_mul_of_neg_left hLog (neg_neg_of_pos (div_pos (by norm_num) hβ))

theorem monotoneOn_hyperbolicPhysicalTime_toNNReal {β : ℝ} (hβ : 0 < β) :
    MonotoneOn (fun s => (hyperbolicPhysicalTime β s).toNNReal) (Iio (1:ℝ)) :=
  fun _ hs _ ht hst => Real.toNNReal_mono ((strictMonoOn_hyperbolicPhysicalTime hβ).monotoneOn hs ht hst)

private theorem uniformContinuousOn_hyperbolicPhysicalTime (β : ℝ) {T : ℝ} (hT : T < 1) :
    UniformContinuousOn (hyperbolicPhysicalTime β) (Icc (0:ℝ) T) := by
  apply isCompact_Icc.uniformContinuousOn_of_continuous
  intro s hs
  have hLog : ContinuousAt (fun t : ℝ => Real.log (1-t)) s :=
    (Real.continuousAt_log (sub_ne_zero.mpr (hs.2.trans_lt hT).ne')).comp
      (continuous_const.sub continuous_id).continuousAt
  exact (continuousAt_const.mul hLog).continuousWithinAt

/-- At physical time `s`, the chosen mesh point lies within one physical cell
of `s`, uniformly even at grid boundaries. -/
theorem finiteJacobiCellIndex_succ_rank_approx (n : ℕ) {s : ℝ} (hs : s ∈ Ico (0:ℝ) 1) :
    let u := (finiteJacobiCellIndex (n+1) s : ℝ) / ((n:ℝ)+1)
    0 ≤ u ∧ u ≤ s ∧ s-u < 1/((n:ℝ)+1) := by
  let k := finiteJacobiCellIndex (n+1) s
  have hCell := finiteJacobiCellIndex_mem_cell (Nat.zero_lt_succ n) hs
  have hf : s ∈ Ico ((k:ℝ)/((n:ℝ)+1)) (((k:ℝ)+1)/((n:ℝ)+1)) := by
    simpa only [Nat.cast_succ, Nat.cast_add, Nat.cast_one, k] using hCell
  refine ⟨by positivity, hf.1, ?_⟩
  change s - (k:ℝ)/((n:ℝ)+1) < _
  rw [sub_lt_iff_lt_add, add_comm, ← add_div]
  exact hf.2

/-- The actual finite Jacobi floor-step Brownian clock converges uniformly to
Li–Valkó's clock (27) on every compact initial interval. -/
theorem tendstoUniformlyOn_cjGaussianPhysicalMeshTime {β T : ℝ}
    (hβ : 0 < β) (hT : T < 1) :
    TendstoUniformlyOn (cjGaussianPhysicalMeshTime β)
      (fun s => (hyperbolicPhysicalTime β s).toNNReal) atTop (Icc 0 T) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hHalf : 0 < ε/2 := by positivity
  obtain ⟨d, hd, hD⟩ := Metric.uniformContinuousOn_iff.mp
    (uniformContinuousOn_hyperbolicPhysicalTime β hT) (ε/2) hHalf
  have hRate : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_abs_cjGaussianClock_sub_physical_lt hβ hT hHalf,
    hRate.eventually_lt_const hd] with n hClock hNear s hs
  have hs' : s ∈ Ico (0:ℝ) 1 := ⟨hs.1,hs.2.trans_lt hT⟩
  let k := finiteJacobiCellIndex (n+1) s
  let u := (k:ℝ)/((n:ℝ)+1)
  have hk : k ≤ n := Nat.le_of_lt_succ (finiteJacobiCellIndex_lt (Nat.zero_lt_succ n) s)
  obtain ⟨hu₀, huS, huGap⟩ := finiteJacobiCellIndex_succ_rank_approx n hs'
  have hu : u ∈ Icc (0:ℝ) T := ⟨hu₀,huS.trans hs.2⟩
  have hDist : dist u s < d := by
    rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr huS)]
    exact huGap.trans hNear
  have hA : dist (cjGaussianClock β n k) (hyperbolicPhysicalTime β u) < ε/2 := by
    rw [Real.dist_eq]
    exact hClock k hk hu.2
  have hB := hD u hu s hs hDist
  rw [dist_comm]
  change dist ((cjGaussianPhysicalMeshTime β n s : ℝ≥0):ℝ)
    (((hyperbolicPhysicalTime β s).toNNReal : ℝ≥0):ℝ) < ε
  rw [coe_cjGaussianPhysicalMeshTime hβ, Real.coe_toNNReal _ (hyperbolicPhysicalTime_nonneg hβ hs')]
  exact (dist_triangle (cjGaussianClock β n k) (hyperbolicPhysicalTime β u)
    (hyperbolicPhysicalTime β s)).trans_lt (by linarith)

/-- A deterministic upper bound on all Brownian clock values in a compact
initial physical interval, including for small matrix ranks. -/
noncomputable def cjGaussianPhysicalMeshBound (β T : ℝ) : ℝ≥0 :=
  ((4/β)*(T/(1-T))).toNNReal

theorem coe_cjGaussianGrid_le_compact {β T : ℝ} (hβ : 0 < β) (hT : T < 1)
    {n : ℕ} (k : Fin (n+1)) (hk : (k.val : ℝ)/((n:ℝ)+1) ≤ T) :
    (cjGaussianGrid β n k : ℝ) ≤ (4/β)*(T/(1-T)) := by
  have hN : 0 < (n:ℝ)+1 := by positivity
  have hkN : k.val ≤ n := Nat.le_of_lt_succ k.isLt
  let m := n+1-k.val
  have hm : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by dsimp [m]; omega)
  have hmEq : (m:ℝ) = (n:ℝ)+1 - (k.val:ℝ) := by
    unfold m
    rw [Nat.cast_sub (by omega : k.val ≤ n+1), Nat.cast_add, Nat.cast_one]
  have hQuot : (k.val : ℝ)/(m:ℝ) ≤ T/(1-T) := by
    rw [div_le_div_iff₀ hm (sub_pos.mpr hT), hmEq]
    have hU := (div_le_iff₀ hN).mp hk
    nlinarith
  have hTerms : (∑ j ∈ Finset.range k.val, 1/((n-j:ℕ):ℝ)) ≤ (k.val:ℝ)/(m:ℝ) := by
    calc
      _ ≤ ∑ _j ∈ Finset.range k.val, 1/(m:ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' := Finset.mem_range.mp hj
        have hSub : m ≤ n-j := by dsimp [m]; omega
        exact one_div_le_one_div_of_le hm (Nat.cast_le.mpr hSub)
      _ = _ := by simp [nsmul_eq_mul, div_eq_mul_inv]
  rw [coe_cjGaussianGrid hβ, cjGaussianClock]
  exact mul_le_mul_of_nonneg_left (hTerms.trans hQuot) (by positivity)

theorem cjGaussianGrid_le_compact_of_le_cellIndex {β T : ℝ} (hβ : 0 < β) (hT₀ : 0 ≤ T)
    (hT : T < 1) {n : ℕ} (k : Fin (n+1))
    (hk : k.val ≤ finiteJacobiCellIndex (n+1) T) :
    cjGaussianGrid β n k ≤ cjGaussianPhysicalMeshBound β T := by
  have hCell := (finiteJacobiCellIndex_succ_rank_approx n ⟨hT₀,hT⟩).2.1
  have hkT : (k.val:ℝ)/((n:ℝ)+1) ≤ T :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hk) (by positivity)).trans hCell
  apply NNReal.coe_le_coe.mp
  rw [cjGaussianPhysicalMeshBound, Real.coe_toNNReal _ (by positivity)]
  exact coe_cjGaussianGrid_le_compact hβ hT k hkT

theorem cjGaussianPhysicalMeshTime_le_compact {β T : ℝ} (hβ : 0 < β) (hT₀ : 0 ≤ T)
    (hT : T < 1) (n : ℕ) {s : ℝ} (hs : s ≤ T) :
    cjGaussianPhysicalMeshTime β n s ≤ cjGaussianPhysicalMeshBound β T :=
  cjGaussianGrid_le_compact_of_le_cellIndex hβ hT₀ hT _ (monotone_finiteJacobiCellIndex (n+1) hs)

theorem hyperbolicPhysicalTime_toNNReal_le_compact {β T : ℝ} (hβ : 0 < β) (hT : T < 1)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) T) :
    (hyperbolicPhysicalTime β s).toNNReal ≤ cjGaussianPhysicalMeshBound β T :=
  le_of_tendsto ((tendstoUniformlyOn_cjGaussianPhysicalMeshTime hβ hT).tendsto_at hs)
    (Eventually.of_forall fun n => cjGaussianPhysicalMeshTime_le_compact hβ (hs.1.trans hs.2) hT n hs.2)

end SineBetaMom

end
