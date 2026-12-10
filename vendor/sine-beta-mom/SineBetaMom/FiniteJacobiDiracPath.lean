module

public import SineBetaMom.FiniteJacobiDiracODE
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Topology.LocallyFinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter Matrix Set
open scoped Topology

namespace SineBetaMom

/-- The cell of the step path at a real time. The cap assigns time one to
the last cell and keeps the singular terminal height out of the dynamics. -/
noncomputable def finiteJacobiCellIndex (N : ℕ) (t : ℝ) : ℕ :=
  min ⌊(N : ℝ) * t⌋₊ (N-1)

noncomputable def finiteJacobiCellInterval (N k : ℕ) : Set ℝ :=
  Icc ((k : ℝ)/(N : ℝ)) (((k+1 : ℕ) : ℝ)/(N : ℝ))

noncomputable def finiteJacobiPath (γ : ℕ → ℂ) (N : ℕ) (z : ℂ) (t : ℝ) : Fin 2 → ℂ :=
  finiteJacobiCellPath γ N (finiteJacobiCellIndex N t) z t

private theorem finiteJacobiCellIndex_eq_of_mem_Ico {N k : ℕ} {t : ℝ} (hN : 0 < N)
    (hk : k < N) (ht : t ∈ Ico ((k : ℝ)/(N : ℝ)) (((k+1 : ℕ) : ℝ)/(N : ℝ))) :
    finiteJacobiCellIndex N t = k := by
  have hNR : 0 < (N : ℝ) := by positivity
  have hLeft : (k : ℝ) ≤ (N : ℝ) * t := by
    rw [mul_comm]
    exact (div_le_iff₀ hNR).mp ht.1
  have hRight : (N : ℝ) * t < (k : ℝ) + 1 := by
    rw [mul_comm, ← Nat.cast_one, ← Nat.cast_add]
    exact (lt_div_iff₀ hNR).mp ht.2
  rw [finiteJacobiCellIndex, Nat.floor_eq_on_Ico k _ ⟨hLeft,hRight⟩,
    min_eq_left (by omega)]

@[simp] theorem finiteJacobiCellIndex_one (N : ℕ) :
    finiteJacobiCellIndex N 1 = N - 1 := by
  simp [finiteJacobiCellIndex]

private theorem finiteJacobiCell_left_lt_right {N : ℕ} (hN : 0 < N) (k : ℕ) :
    (k : ℝ)/(N : ℝ) < (((k+1 : ℕ):ℝ)/(N : ℝ)) := by
  apply div_lt_div_of_pos_right _ (by positivity)
  exact_mod_cast Nat.lt_succ_self k

private theorem finiteJacobiCell_last_right {N : ℕ} (hN : 0 < N) :
    (((N-1+1 : ℕ) : ℝ)/(N : ℝ)) = 1 := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [show N-1+1 = N by omega, div_self hNr]

/-- The global path restricts to the prescribed constant-cell solution on
each closed cell. Adjacent cells give the same value at shared endpoints. -/
theorem finiteJacobiPath_eq_cell {N : ℕ} (hN : 0 < N) (γ : ℕ → ℂ)
    (hDisk : ∀ k, k+1 < N → ‖γ k‖ < 1) {k : ℕ} (hk : k < N)
    (z : ℂ) {t : ℝ} (ht : t ∈ finiteJacobiCellInterval N k) :
    finiteJacobiPath γ N z t = finiteJacobiCellPath γ N k z t := by
  change (k:ℝ)/(N:ℝ) ≤ t ∧ t ≤ (((k+1:ℕ):ℝ)/(N:ℝ)) at ht
  rcases ht.2.lt_or_eq with hlt | rfl
  · rw [finiteJacobiPath, finiteJacobiCellIndex_eq_of_mem_Ico hN hk ⟨ht.1,hlt⟩]
  · by_cases hNext : k+1 < N
    · have hIndex : finiteJacobiCellIndex N (((k+1 : ℕ):ℝ)/(N:ℝ)) = k+1 :=
        finiteJacobiCellIndex_eq_of_mem_Ico hN hNext
          ⟨le_rfl, finiteJacobiCell_left_lt_right hN (k+1)⟩
      have hy : (finiteJacobiWalk γ (k+1)).2 ≠ 0 :=
        (finiteJacobiWalk_y_pos γ (fun j hj => hDisk j (by omega))).ne'
      rw [finiteJacobiPath, hIndex, finiteJacobiCellPath_left γ N (k+1) hy,
        finiteJacobiCellPath_right γ hN]
    · have hLast : N-1 = k := by omega
      have hRight : ((((k+1:ℕ):ℝ)/(N:ℝ))) = 1 := hLast ▸ finiteJacobiCell_last_right hN
      rw [finiteJacobiPath, hRight, finiteJacobiCellIndex_one, hLast]

private theorem iUnion_finiteJacobiCellInterval {N : ℕ} (hN : 0 < N) :
    (⋃ k : Fin N, finiteJacobiCellInterval N k.val) = Icc (0:ℝ) 1 := by
  ext t
  have hNR : 0 < (N:ℝ) := by positivity
  constructor
  · intro ht
    obtain ⟨k,hk⟩ := mem_iUnion.mp ht
    refine ⟨(div_nonneg (Nat.cast_nonneg _) hNR.le).trans hk.1, hk.2.trans ?_⟩
    apply (div_le_iff₀ hNR).mpr
    rw [one_mul]
    exact_mod_cast Nat.succ_le_of_lt k.isLt
  · intro ht
    rcases ht.2.lt_or_eq with hlt | rfl
    · let k := ⌊(N:ℝ)*t⌋₊
      have hNonneg : 0 ≤ (N:ℝ)*t := mul_nonneg hNR.le ht.1
      have hk : k < N := (Nat.floor_lt hNonneg).mpr (by
        simpa using mul_lt_mul_of_pos_left hlt hNR)
      have h1 : (k:ℝ) ≤ (N:ℝ)*t := Nat.floor_le hNonneg
      have h2 : (N:ℝ)*t < (((k+1:ℕ):ℝ)) := Nat.lt_succ_floor _
      refine mem_iUnion.mpr ⟨⟨k,hk⟩, ?_⟩
      change (k:ℝ)/(N:ℝ) ≤ t ∧ t ≤ (((k+1:ℕ):ℝ)/(N:ℝ))
      rw [div_le_iff₀ hNR, le_div_iff₀ hNR, mul_comm t (N:ℝ)]
      exact ⟨h1,h2.le⟩
    · have hk : N-1 < N := by omega
      refine mem_iUnion.mpr ⟨⟨N-1,hk⟩, ?_⟩
      change ((N-1:ℕ):ℝ)/(N:ℝ) ≤ 1 ∧ 1 ≤ (((N-1+1:ℕ):ℝ)/(N:ℝ))
      rw [finiteJacobiCell_last_right hN]
      refine ⟨(div_le_iff₀ hNR).mpr ?_, le_rfl⟩
      rw [one_mul]
      exact_mod_cast Nat.sub_le N 1

/-- The finite canonical-system trajectory is continuous on the whole
closed physical time interval, including the singular terminal boundary. -/
theorem continuousOn_finiteJacobiPath {N : ℕ} (hN : 0 < N) (γ : ℕ → ℂ)
    (hDisk : ∀ k, k+1 < N → ‖γ k‖ < 1) (z : ℂ) :
    ContinuousOn (finiteJacobiPath γ N z) (Icc (0:ℝ) 1) := by
  rw [← iUnion_finiteJacobiCellInterval hN]
  let D (k : Fin N) := finiteJacobiCellInterval N k.val
  have hD : LocallyFinite D := locallyFinite_of_finite D
  refine hD.continuousOn_iUnion (fun _ => isClosed_Icc) ?_
  intro k
  have hy : 0 < (finiteJacobiWalk γ k.val).2 :=
    finiteJacobiWalk_y_pos γ (fun j hj => hDisk j (by have := k.isLt; omega))
  have hCont : Continuous (finiteJacobiCellPath γ N k.val z) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (hasDerivAt_finiteJacobiCellSolution_real _ _ hy.ne' _ _ _ t).continuousAt
  exact hCont.continuousOn.congr fun t ht => finiteJacobiPath_eq_cell hN γ hDisk k.isLt z ht

theorem finiteJacobiPath_zero (N : ℕ) (γ : ℕ → ℂ) (z : ℂ) :
    finiteJacobiPath γ N z 0 = ![1,0] := by
  have hIndex : finiteJacobiCellIndex N 0 = 0 := by simp [finiteJacobiCellIndex]
  rw [finiteJacobiPath, hIndex]
  have h := finiteJacobiCellPath_left γ N 0 (by simp [finiteJacobiWalk]) z
  simpa [finiteJacobiDiracNode] using h

theorem finiteJacobiPath_one {N : ℕ} (hN : 0 < N) (γ : ℕ → ℂ) (z : ℂ) :
    finiteJacobiPath γ N z 1 = finiteJacobiDiracNode γ (z/(2*(N:ℂ))) N := by
  rw [finiteJacobiPath, finiteJacobiCellIndex_one]
  have hRight := finiteJacobiCellPath_right γ hN (N-1) z
  rw [finiteJacobiCell_last_right hN, show N-1+1 = N by omega] at hRight
  exact hRight

/-- On the interior of each cell the assembled path satisfies the exact
Dirac equation with the Hamiltonian of that cell. -/
theorem finiteJacobiPath_dirac_of_mem_cell_interior {N : ℕ} (hN : 0 < N) (γ : ℕ → ℂ)
    (hDisk : ∀ k, k+1 < N → ‖γ k‖ < 1) {k : ℕ} (hk : k < N) (z : ℂ)
    {t : ℝ} (ht : t ∈ Ioo ((k:ℝ)/(N:ℝ)) (((k+1:ℕ):ℝ)/(N:ℝ))) :
    finiteJacobiJ *ᵥ deriv (finiteJacobiPath γ N z) t =
      z • (finiteJacobiHamiltonian (finiteJacobiWalk γ k).1 (finiteJacobiWalk γ k).2 *ᵥ
        finiteJacobiPath γ N z t) := by
  have hy : 0 < (finiteJacobiWalk γ k).2 :=
    finiteJacobiWalk_y_pos γ (fun j hj => hDisk j (by omega))
  have hIoo : ∀ᶠ s in 𝓝 t, s ∈ Ioo ((k:ℝ)/(N:ℝ)) (((k+1:ℕ):ℝ)/(N:ℝ)) :=
    isOpen_Ioo.mem_nhds ht
  have hLocal : finiteJacobiPath γ N z =ᶠ[𝓝 t] finiteJacobiCellPath γ N k z :=
    hIoo.mono fun _ hs => finiteJacobiPath_eq_cell hN γ hDisk hk z (Ioo_subset_Icc_self hs)
  rw [hLocal.deriv_eq, hLocal.eq_of_nhds]
  exact finiteJacobiCellPath_dirac γ N k hy.ne' z t

theorem finiteJacobiSecular_eq_path_boundary_pairing {N : ℕ} (hN : 0 < N)
    (γ : ℕ → ℂ) (z : ℂ) :
    finiteJacobiSecular γ N z =
      finiteJacobiPath γ N z 1 ⬝ᵥ (finiteJacobiJ *ᵥ finiteJacobiRightBoundary (finiteJacobiWalk γ N).1) := by
  rw [finiteJacobiPath_one hN]
  exact finiteJacobiSecular_eq_rightBoundary_pairing γ N z

end SineBetaMom

end
