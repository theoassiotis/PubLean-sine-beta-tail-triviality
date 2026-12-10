/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.VandermondeScaling

/-! # Factoring the Vandermonde across two endpoint clusters -/

@[expose] public section

open Finset

namespace CBetaE

theorem absoluteVandermonde_append {m n : ℕ} (u : Fin m → ℝ) (v : Fin n → ℝ) :
    absoluteVandermonde (Fin.append u v) =
      absoluteVandermonde u * absoluteVandermonde v * ∏ i, ∏ j, |u i - v j| := by
  have hLL (i j : Fin m) : (Fin.castAdd n i < Fin.castAdd n j) ↔ i < j := Iff.rfl
  have hLR (i : Fin m) (j : Fin n) : Fin.castAdd n i < Fin.natAdd m j := by
    change i.val < m + j.val
    omega
  have hRL (i : Fin n) (j : Fin m) : ¬ Fin.natAdd m i < Fin.castAdd n j := by
    change ¬ m + i.val < j.val
    omega
  have hRR (i j : Fin n) : (Fin.natAdd m i < Fin.natAdd m j) ↔ i < j := by
    change (m + i.val < m + j.val) ↔ i.val < j.val
    omega
  unfold absoluteVandermonde
  simp_rw [Fin.prod_univ_add (a := m) (b := n)]
  simp only [hLL, hLR, hRL, hRR, Fin.append_left, Fin.append_right, ite_true, ite_false,
    Finset.prod_const_one, one_mul]
  rw [Finset.prod_mul_distrib]
  ring

/-- At separated endpoint clusters, the cross-block factors are bounded below
and above by positive constants; all singular powers remain within the clusters. -/
theorem endpoint_cross_bounds {q : ℕ} {u v : Fin q → ℝ} {eps : ℝ}
    (_he : 0 ≤ eps) (he' : eps < 1 / 2)
    (hu : ∀ i, 0 ≤ u i ∧ u i ≤ eps) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ eps) :
    (1 - 2 * eps) ^ (q * q) ≤ (∏ i, ∏ j, |(1 - u i) - v j|) ∧
      (∏ i, ∏ j, |(1 - u i) - v j|) ≤ 1 := by
  have hgap (i j : Fin q) : 1 - 2 * eps ≤ |(1 - u i) - v j| ∧ |(1 - u i) - v j| ≤ 1 := by
    have hpos : 0 ≤ (1 - u i) - v j := by linarith [(hu i).2, (hv j).2]
    rw [abs_of_nonneg hpos]
    constructor <;> linarith [(hu i).1, (hu i).2, (hv j).1, (hv j).2]
  constructor
  · calc
      _ = ∏ _i : Fin q, ∏ _j : Fin q, (1 - 2 * eps) := by simp [← pow_mul]
      _ ≤ _ := Finset.prod_le_prod₀
        (fun _ _ => Finset.prod_nonneg fun _ _ => by linarith)
        (fun i _ => Finset.prod_le_prod₀ (fun _ _ => by linarith) (fun j _ => (hgap i j).1))
  · calc
      _ ≤ ∏ _i : Fin q, ∏ _j : Fin q, (1 : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => abs_nonneg _)
          (fun i _ => Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => (hgap i j).2))
      _ = 1 := by simp

end CBetaE

end
