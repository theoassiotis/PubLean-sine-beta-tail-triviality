/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CBetaE.FormalDifferentialSeedFactorization

/-! # The explicit second coefficient of the differential spectral seed -/

@[expose] public section

open Finset
open scoped Classical

namespace CBetaE

theorem coeff_spectralComplementPolynomial_top {n : ℕ} (delta : ℝ) (s : Finset (Fin n)) :
    (spectralComplementPolynomial delta s).coeff (n - s.card) = 1 := by
  rw [coeff_spectralComplementPolynomial delta s _ le_rfl, Nat.sub_self]
  simp only [powersetCard_zero, sum_singleton, prod_empty]

theorem coeff_spectralComplementPolynomial_pred {n : ℕ} (delta : ℝ) (s : Finset (Fin n))
    (hs : 1 ≤ n - s.card) :
    (spectralComplementPolynomial delta s).coeff (n - s.card - 1) =
      ∑ i ∈ univ \ s, MvPolynomial.C (delta * (n - 1 - i.val : ℕ)) := by
  rw [coeff_spectralComplementPolynomial delta s _ (by omega),
    show n - s.card - (n - s.card - 1) = 1 by omega, sum_prod_powersetCard_one]

theorem mixedPartial_singleton {n : ℕ} (i : Fin n) (p : MvPolynomial (Fin n) ℝ) :
    mixedPartial {i} p = MvPolynomial.pderiv i p := by
  have he := mixedPartial_insert (∅ : Finset (Fin n)) i (by simp) p
  simpa only [insert_empty, mixedPartial_empty] using he

theorem coordinateProduct_mixedPartial_pair {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (p : MvPolynomial (Fin n) ℝ) :
    (∏ k ∈ ({i, j} : Finset (Fin n)), MvPolynomial.X k) * mixedPartial {i, j} p =
      jackEuler i (jackEuler j p) := by
  rw [prod_pair hij, mixedPartial_insert {j} i (by simpa only [mem_singleton] using hij), mixedPartial_singleton]
  unfold jackEuler
  rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne hij.symm, zero_mul, zero_add]
  ring

theorem coeff_formalDifferentialSekiguchiSeed_second {n : ℕ} (hn : 2 ≤ n) (delta : ℝ)
    (p : MvPolynomial (Fin n) ℝ) :
    (formalDifferentialSekiguchiSeed delta p).coeff (n - 2) =
      (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ (n - 1 - i.val)) *
        (p * (∑ ij ∈ circularPairs n,
            MvPolynomial.C (delta * (n - 1 - ij.1.val : ℕ)) * MvPolynomial.C (delta * (n - 1 - ij.2.val : ℕ))) +
          (∑ i : Fin n, jackEuler i p * ∑ j ∈ univ \ {i}, MvPolynomial.C (delta * (n - 1 - j.val : ℕ))) +
          ∑ ij ∈ circularPairs n, jackEuler ij.1 (jackEuler ij.2 p)) := by
  rw [coeff_formalDifferentialSekiguchiSeed_factor]
  congr 1
  let f : Finset (Fin n) → MvPolynomial (Fin n) ℝ := fun s =>
    ((∏ i ∈ s, MvPolynomial.X i) * mixedPartial s p) * (spectralComplementPolynomial delta s).coeff (n - 2)
  change (∑ s : Finset (Fin n), f s) = _
  have hz (s : Finset (Fin n)) (hs : 2 < s.card) : f s = 0 := by
    have hc : s.card ≤ n := by simpa only [card_univ, Fintype.card_fin] using card_le_card (subset_univ s)
    dsimp only [f]
    rw [coeff_spectralComplementPolynomial_eq_zero delta s _ (by omega), mul_zero]
  rw [sum_allFinsets_le_two n f hz]
  have hzero : f ∅ = p * ∑ ij ∈ circularPairs n,
      MvPolynomial.C (delta * (n - 1 - ij.1.val : ℕ)) * MvPolynomial.C (delta * (n - 1 - ij.2.val : ℕ)) := by
    dsimp only [f]
    rw [prod_empty, mixedPartial_empty, one_mul, coeff_spectralComplementPolynomial delta ∅ _ (by simp only [card_empty, Nat.sub_zero]; omega)]
    simp only [card_empty, Nat.sub_zero, sdiff_empty]
    rw [show n - (n - 2) = 2 by omega, sum_powersetCard_two_univ]
    congr 1
    apply sum_congr rfl
    intro ij hij
    rw [prod_pair (ne_of_lt (mem_filter.mp hij).2)]
  have hone (i : Fin n) : f {i} = jackEuler i p * ∑ j ∈ univ \ {i},
      MvPolynomial.C (delta * (n - 1 - j.val : ℕ)) := by
    dsimp only [f]
    rw [prod_singleton, mixedPartial_singleton]
    change jackEuler i p * _ = _
    have he := coeff_spectralComplementPolynomial_pred delta {i} (by rw [card_singleton]; omega)
    have hd : n - ({i} : Finset (Fin n)).card - 1 = n - 2 := by rw [card_singleton]; omega
    rw [hd] at he
    rw [he]
  have htwo (ij : Fin n × Fin n) (hij : ij ∈ circularPairs n) : f {ij.1, ij.2} = jackEuler ij.1 (jackEuler ij.2 p) := by
    dsimp only [f]
    have he : n - ({ij.1, ij.2} : Finset (Fin n)).card = n - 2 := by rw [card_pair (ne_of_lt (mem_filter.mp hij).2)]
    rw [← he, coeff_spectralComplementPolynomial_top, mul_one,
      coordinateProduct_mixedPartial_pair _ _ (ne_of_lt (mem_filter.mp hij).2)]
  rw [hzero]
  simp_rw [hone]
  congr 1
  exact sum_congr rfl htwo

end CBetaE

end
