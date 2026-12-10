module

public import SineBetaMom.CJGaussianPhysicalMesh

@[expose] public section

open Filter Set
open scoped BigOperators NNReal Topology

namespace SineBetaMom

/-- The Gaussian clock truncated at the last finite Jacobi mesh point at or
before physical time `T`. -/
noncomputable def cjGaussianPhysicalMeshGrid (β : ℝ) (n : ℕ) (T : ℝ) :
    Fin (finiteJacobiCellIndex (n+1) T + 1) → ℝ≥0 := fun j =>
  cjGaussianGrid β n ⟨j.val, j.isLt.trans_le (finiteJacobiCellIndex_lt (Nat.zero_lt_succ n) T)⟩

theorem strictMono_cjGaussianPhysicalMeshGrid {β : ℝ} (hβ : 0 < β) (n : ℕ) (T : ℝ) :
    StrictMono (cjGaussianPhysicalMeshGrid β n T) := by
  intro i j hij
  exact strictMono_cjGaussianGrid hβ n (Fin.lt_def.mpr (Fin.lt_def.mp hij))

@[simp] theorem cjGaussianPhysicalMeshGrid_zero (β : ℝ) (n : ℕ) (T : ℝ) :
    cjGaussianPhysicalMeshGrid β n T 0 = 0 := by
  simp [cjGaussianPhysicalMeshGrid, cjGaussianGrid, cjGaussianClock_zero]

theorem cjGaussianPhysicalMeshGrid_at {β T s : ℝ} (n : ℕ) (hs : s ≤ T) :
    cjGaussianPhysicalMeshGrid β n T ⟨finiteJacobiCellIndex (n+1) s,
      Nat.lt_succ_of_le (monotone_finiteJacobiCellIndex (n+1) hs)⟩ =
      cjGaussianPhysicalMeshTime β n s := rfl

@[simp] theorem cjGaussianPhysicalMeshGrid_last (β : ℝ) (n : ℕ) (T : ℝ) :
    cjGaussianPhysicalMeshGrid β n T (Fin.last (finiteJacobiCellIndex (n+1) T)) =
      cjGaussianPhysicalMeshTime β n T := rfl

theorem cjGaussianPhysicalMeshGrid_le_compact {β T : ℝ} (hβ : 0 < β) (hT₀ : 0 ≤ T)
    (hT : T < 1) (n : ℕ) (j : Fin (finiteJacobiCellIndex (n+1) T + 1)) :
    cjGaussianPhysicalMeshGrid β n T j ≤ cjGaussianPhysicalMeshBound β T := by
  apply cjGaussianGrid_le_compact_of_le_cellIndex hβ hT₀ hT
  exact Nat.le_of_lt_succ j.isLt

theorem tendsto_cjGaussianPhysicalMeshGrid_last {β T : ℝ} (hβ : 0 < β) (hT₀ : 0 ≤ T)
    (hT : T < 1) :
    Tendsto (fun n => cjGaussianPhysicalMeshGrid β n T (Fin.last (finiteJacobiCellIndex (n+1) T)))
      atTop (𝓝 ((hyperbolicPhysicalTime β T).toNNReal)) := by
  simpa only [cjGaussianPhysicalMeshGrid_last] using
    (tendstoUniformlyOn_cjGaussianPhysicalMeshTime hβ hT).tendsto_at (show T ∈ Icc 0 T from ⟨hT₀,le_rfl⟩)

theorem coe_cjGaussianPhysicalMeshGrid_width {β : ℝ} (hβ : 0 < β) (n : ℕ) (T : ℝ)
    (j : Fin (finiteJacobiCellIndex (n+1) T)) :
    ((cjGaussianPhysicalMeshGrid β n T j.succ - cjGaussianPhysicalMeshGrid β n T j.castSucc : ℝ≥0) : ℝ) =
      (4/β) / ((n-j.val:ℕ):ℝ) := by
  rw [NNReal.coe_sub ((strictMono_cjGaussianPhysicalMeshGrid hβ n T).monotone (Fin.castSucc_le_succ j)),
    cjGaussianPhysicalMeshGrid, cjGaussianPhysicalMeshGrid, coe_cjGaussianGrid hβ, coe_cjGaussianGrid hβ]
  exact cjGaussianClock_succ_sub β n j.val

/-- The actual maximum Brownian step size of the truncated grid, equal to
zero when the grid contains only its initial point. -/
noncomputable def cjGaussianPhysicalMeshMaxWidth (β : ℝ) (n : ℕ) (T : ℝ) : ℝ≥0 :=
  (Finset.univ : Finset (Fin (finiteJacobiCellIndex (n+1) T))).sup (fun j =>
    cjGaussianPhysicalMeshGrid β n T j.succ - cjGaussianPhysicalMeshGrid β n T j.castSucc)

theorem cjGaussianPhysicalMeshGrid_width_le_max {β : ℝ} (hβ : 0 < β) (n : ℕ) (T : ℝ)
    (j : Fin (finiteJacobiCellIndex (n+1) T)) :
    (cjGaussianPhysicalMeshGrid β n T j.succ : ℝ) - (cjGaussianPhysicalMeshGrid β n T j.castSucc : ℝ) ≤
      (cjGaussianPhysicalMeshMaxWidth β n T : ℝ) := by
  let w (i : Fin (finiteJacobiCellIndex (n+1) T)) : ℝ≥0 :=
    cjGaussianPhysicalMeshGrid β n T i.succ - cjGaussianPhysicalMeshGrid β n T i.castSucc
  have h : w j ≤ Finset.univ.sup w := Finset.le_sup (f := w) (Finset.mem_univ j)
  have hReal : (w j:ℝ) ≤ (cjGaussianPhysicalMeshMaxWidth β n T:ℝ) := NNReal.coe_le_coe.mpr h
  unfold w at hReal
  rwa [NNReal.coe_sub ((strictMono_cjGaussianPhysicalMeshGrid hβ n T).monotone
    (Fin.castSucc_le_succ j))] at hReal

/-- If a cell is retained, the final retained width is the maximum. This
identity retains the `n + 1` denominator of the physical rank convention. -/
theorem coe_cjGaussianPhysicalMeshMaxWidth {β : ℝ} (hβ : 0 < β) (n : ℕ) (T : ℝ) :
    (cjGaussianPhysicalMeshMaxWidth β n T : ℝ) =
      if finiteJacobiCellIndex (n+1) T = 0 then 0
      else (4/β) / ((n+1-finiteJacobiCellIndex (n+1) T:ℕ):ℝ) := by
  let K := finiteJacobiCellIndex (n+1) T
  have hK : K ≤ n := Nat.le_of_lt_succ (finiteJacobiCellIndex_lt (Nat.zero_lt_succ n) T)
  change (cjGaussianPhysicalMeshMaxWidth β n T : ℝ) = if K = 0 then 0 else (4/β)/((n+1-K:ℕ):ℝ)
  by_cases h0 : K = 0
  · rw [ite_eq_left h0]
    have hEmpty : (Finset.univ : Finset (Fin K)) = ∅ := by
      ext i
      exact False.elim (by have hi := i.isLt; omega)
    unfold cjGaussianPhysicalMeshMaxWidth
    rw [show (Finset.univ : Finset (Fin (finiteJacobiCellIndex (n+1) T))) = ∅ from hEmpty]
    simp
  · rw [ite_eq_right h0]
    let j : Fin K := ⟨K-1, by omega⟩
    let W (i : Fin K) := cjGaussianPhysicalMeshGrid β n T i.succ -
      cjGaussianPhysicalMeshGrid β n T i.castSucc
    have hW (i : Fin K) : (W i:ℝ) = (4/β) / ((n-i.val:ℕ):ℝ) :=
      coe_cjGaussianPhysicalMeshGrid_width hβ n T i
    have hJ (i : Fin K) : W i ≤ W j := by
      apply NNReal.coe_le_coe.mp
      rw [hW i, hW j]
      have hj : j.val = K-1 := rfl
      have hi : i.val < K := i.isLt
      have hDen : (0:ℝ) < ((n-j.val:ℕ):ℝ) := by exact_mod_cast (show 0 < n-j.val by omega)
      have hLe : ((n-j.val:ℕ):ℝ) ≤ ((n-i.val:ℕ):ℝ) := by
        exact_mod_cast (show n-j.val ≤ n-i.val by omega)
      exact div_le_div_of_nonneg_left (by positivity) hDen hLe
    have hSup : (Finset.univ : Finset (Fin K)).sup W = W j :=
      le_antisymm (Finset.sup_le fun i _ => hJ i) (Finset.le_sup (Finset.mem_univ j))
    change (((Finset.univ : Finset (Fin K)).sup W : ℝ≥0) : ℝ) = _
    rw [hSup, hW j, show n-j.val = n+1-K by dsimp [j]; omega]

theorem coe_cjGaussianPhysicalMeshMaxWidth_le {β T : ℝ} (hβ : 0 < β) (hT₀ : 0 ≤ T)
    (hT : T < 1) (n : ℕ) :
    (cjGaussianPhysicalMeshMaxWidth β n T : ℝ) ≤ (4/β) / (((n:ℝ)+1)*(1-T)) := by
  let K := finiteJacobiCellIndex (n+1) T
  have hK : K ≤ n := Nat.le_of_lt_succ (finiteJacobiCellIndex_lt (Nat.zero_lt_succ n) T)
  have hN : 0 < (n:ℝ)+1 := by positivity
  have hp : 0 < ((n:ℝ)+1)*(1-T) := mul_pos hN (sub_pos.mpr hT)
  have hk := (div_le_iff₀ hN).mp ((finiteJacobiCellIndex_succ_rank_approx n ⟨hT₀,hT⟩).2.1)
  have hDen : ((n:ℝ)+1)*(1-T) ≤ ((n+1-K:ℕ):ℝ) := by
    rw [Nat.cast_sub (hK.trans (Nat.le_succ n)), Nat.cast_succ]
    change (K:ℝ) ≤ T*((n:ℝ)+1) at hk
    nlinarith
  rw [coe_cjGaussianPhysicalMeshMaxWidth hβ]
  split_ifs
  · positivity
  · exact div_le_div_of_nonneg_left (by positivity) hp hDen

/-- The exact maximum mesh width vanishes on every compact initial physical
interval, including the degenerate interval with right endpoint zero. -/
theorem tendsto_cjGaussianPhysicalMeshMaxWidth {β T : ℝ} (hβ : 0 < β) (hT₀ : 0 ≤ T)
    (hT : T < 1) : Tendsto (fun n => (cjGaussianPhysicalMeshMaxWidth β n T : ℝ)) atTop (𝓝 0) := by
  have hInf : Tendsto (fun n : ℕ => ((n:ℝ)+1)*(1-T)) atTop atTop :=
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).atTop_mul_const (sub_pos.mpr hT)
  have hUpper : Tendsto (fun n : ℕ => (4/β)/(((n:ℝ)+1)*(1-T))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hInf
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper ?_ ?_
  · exact Eventually.of_forall fun n => NNReal.coe_nonneg (cjGaussianPhysicalMeshMaxWidth β n T)
  · exact Eventually.of_forall (coe_cjGaussianPhysicalMeshMaxWidth_le hβ hT₀ hT)

end SineBetaMom

end
