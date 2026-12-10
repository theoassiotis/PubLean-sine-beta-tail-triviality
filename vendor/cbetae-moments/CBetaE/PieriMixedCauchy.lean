/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.PieriCauchyVandermonde
public import CBetaE.PieriWeightedDeterminant
public import Mathlib.LinearAlgebra.Multilinear.Curry

/-! # Subset expansion in the pole columns of a Cauchy-Vandermonde matrix

The constant column is fixed. Multilinearity on the remaining columns gives
the exact expansion over arbitrary subsets of poles, without separation
conditions on the poles or evaluation nodes.
-/

@[expose] public section

open Finset Polynomial
open scoped Classical

namespace CBetaE

noncomputable def mixedCauchyVandermonde {F : Type*} [Field F] {n : ℕ}
    (x : Fin (n + 1) → F) (w v : Fin n → F) (t : F) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  Matrix.of (fun i => Fin.cons 1 (fun j => 1 / (x i - w j) + t * (1 / (x i - v j))))

theorem det_mixedCauchyVandermonde {F : Type*} [Field F] {n : ℕ}
    (x : Fin (n + 1) → F) (w v : Fin n → F) (t : F) :
    (mixedCauchyVandermonde x w v t).det =
      ∑ s : Finset (Fin n), t ^ s.card * (cauchyVandermonde x (s.piecewise v w)).det := by
  let f : MultilinearMap F (fun _ : Fin n => Fin (n + 1) → F) F :=
    Matrix.detRowAlternating.toMultilinearMap.curryLeft (fun _ => 1)
  have hmulti := f.map_add_univ
    (fun j i => t * (1 / (x i - v j))) (fun j i => 1 / (x i - w j))
  have hterm (s : Finset (Fin n)) :
      f (s.piecewise (fun j i => t * (1 / (x i - v j))) (fun j i => 1 / (x i - w j))) =
        t ^ s.card * (cauchyVandermonde x (s.piecewise v w)).det := by
    let m : Fin n → Fin (n + 1) → F := fun j i => 1 / (x i - s.piecewise v w j)
    have hm : s.piecewise (fun j i => t * (1 / (x i - v j))) (fun j i => 1 / (x i - w j)) =
        s.piecewise (fun j => t • m j) m := by
      funext j i
      by_cases hj : j ∈ s <;> simp [m, hj]
    rw [hm, MultilinearMap.map_piecewise_smul]
    simp only [Finset.prod_const, smul_eq_mul]
    congr 1
    rw [← Matrix.det_transpose (cauchyVandermonde x (s.piecewise v w))]
    change (Matrix.of (Fin.cons (fun _ : Fin (n + 1) => (1 : F)) m)).det = _
    congr 1
    ext j i
    refine Fin.cases ?_ (fun j => ?_) j <;> rfl
  simp_rw [hterm] at hmulti
  rw [← hmulti]
  change (mixedCauchyVandermonde x w v t).det =
    (Matrix.of (Fin.cons (fun _ : Fin (n + 1) => (1 : F))
        (fun j i => t * (1 / (x i - v j)) + 1 / (x i - w j)))).det
  rw [← Matrix.det_transpose (mixedCauchyVandermonde x w v t)]
  congr 1
  ext j i
  refine Fin.cases ?_ (fun j => ?_) j
  · rfl
  · exact add_comm _ _

end CBetaE

end
