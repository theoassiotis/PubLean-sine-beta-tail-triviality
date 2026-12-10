module

public import CollisionNoncollision.Configuration
public import CollisionNoncollision.OrderedEnergyExpansion
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Pi

/-! The single-particle derivative of the finite ordered pair statistic.
This is the differentiation step before (2.8)–(2.11). -/

@[expose] public section

namespace CollisionNoncollision

open Filter Finset

noncomputable section

/-- Ordered pairs of distinct labels in a finite chart. -/
def finitePairSum {n : ℕ} (g : ℝ → ℝ → ℝ) (x : Tuple n) : ℝ :=
  ∑ p : Fin 2 ↪ Fin n, g (x (p 0)) (x (p 1))

set_option backward.isDefEq.respectTransparency false in
/-- For a symmetric pair weight, the two occurrences of the moving index
give identical derivative contributions. -/
theorem hasDerivAt_finitePairSum_update {n : ℕ} {g : ℝ → ℝ → ℝ} (x : Tuple n) (i : Fin n)
    (hsymm : ∀ a b, g a b = g b a)
    (hdiff : ∀ a b, DifferentiableAt ℝ (fun t => g t b) a) :
    HasDerivAt (fun t => finitePairSum g (Function.update x i t))
      (2 * ∑ j ∈ univ.erase i, deriv (fun t => g t (x j)) (x i)) (x i) := by
  let D (j : Fin n) := deriv (fun t => g t (x j)) (x i)
  let E (j k : Fin n) : ℝ := if j = i then D k else if k = i then D j else 0
  have hterm (j k : Fin n) (hjk : k ≠ j) :
      HasDerivAt (fun t => g (Function.update x i t j) (Function.update x i t k))
        (E j k) (x i) := by
    by_cases hj : j = i
    · subst j
      simpa [E, D, Function.update_of_ne hjk] using (hdiff (x i) (x k)).hasDerivAt
    by_cases hk : k = i
    · subst k
      simp only [E, ite_eq_right hj, Function.update_of_ne hj, Function.update_self, ite_true]
      exact ((hdiff (x i) (x j)).hasDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun t => hsymm (x j) t)
    · simpa [E, hj, hk, Function.update_of_ne hj, Function.update_of_ne hk] using
        (hasDerivAt_const (x i) (g (x j) (x k)))
  have hsum : HasDerivAt
      (fun t => ∑ j, ∑ k ∈ univ.erase j,
        g (Function.update x i t j) (Function.update x i t k))
      (∑ j, ∑ k ∈ univ.erase j, E j k) (x i) :=
    HasDerivAt.fun_sum fun j _ => HasDerivAt.fun_sum fun k hk => hterm j k (mem_erase.mp hk).1
  have hrow (j : Fin n) (hj : j ≠ i) : (∑ k ∈ univ.erase j, E j k) = D j := by
    simp only [E, ite_eq_right hj]
    rw [sum_eq_single i]
    · simp
    · intro k _ hk
      simp [hk]
    · intro hi
      exact (hi (mem_erase.mpr ⟨Ne.symm hj, mem_univ i⟩)).elim
  have hsumE : (∑ j, ∑ k ∈ univ.erase j, E j k) = 2 * ∑ j ∈ univ.erase i, D j := by
    rw [← sum_erase_add _ _ (mem_univ i)]
    have hrest : (∑ j ∈ univ.erase i, ∑ k ∈ univ.erase j, E j k) = ∑ j ∈ univ.erase i, D j :=
      sum_congr rfl fun j hj => hrow j (mem_erase.mp hj).1
    rw [hrest]
    simp [E, two_mul]
  rw [hsumE] at hsum
  have he : (fun t => finitePairSum g (Function.update x i t)) =
      fun t => ∑ j, ∑ k ∈ univ.erase j,
        g (Function.update x i t j) (Function.update x i t k) := by
    funext t
    exact sum_pair_embeddings (fun j k : Fin n =>
      g (Function.update x i t j) (Function.update x i t k))
  rw [he]
  exact hsum

set_option backward.isDefEq.respectTransparency false in
/-- The derivative of the ordered pair statistic in the source tangent
direction `Π.single i 1`. -/
theorem fderiv_finitePairSum_single {n : ℕ} {g : ℝ → ℝ → ℝ} (x : Tuple n) (i : Fin n)
    (hsymm : ∀ a b, g a b = g b a)
    (hdiff : ∀ a b, DifferentiableAt ℝ (fun t => g t b) a)
    (hfull : DifferentiableAt ℝ (finitePairSum g) x) :
    fderiv ℝ (finitePairSum g) x (Pi.single i 1) =
      2 * ∑ j ∈ univ.erase i, deriv (fun t => g t (x j)) (x i) := by
  have hcurve : HasDerivAt (fun t => Function.update x i t) (Pi.single i 1) (x i) :=
    hasDerivAt_update x i (x i)
  have hfull' : DifferentiableAt ℝ (finitePairSum g) (Function.update x i (x i)) := by
    simpa using hfull
  have hchain := hfull'.hasFDerivAt.comp_hasDerivAt (x i) hcurve
  simp only [Function.update_eq_self] at hchain
  rw [← hchain.deriv]
  exact (hasDerivAt_finitePairSum_update x i hsymm hdiff).deriv

set_option backward.isDefEq.respectTransparency false in
/-- The finite-chart inequality (2.8)–(2.11), before the factorial sums
are identified with their configuration integrals. -/
theorem finitePairCutoff_energy_le {n : ℕ} {g A : ℝ → ℝ → ℝ} {Φ : ℝ → ℝ} {C : ℝ}
    (x : Tuple n) (hsymm : ∀ a b, g a b = g b a)
    (hdiff : ∀ a b, DifferentiableAt ℝ (fun t => g t b) a)
    (hfull : DifferentiableAt ℝ (finitePairSum g) x) (hPhi : DifferentiableAt ℝ Φ (finitePairSum g x))
    (hPhiBound : |deriv Φ (finitePairSum g x)| ≤ C)
    (hA : ∀ a b, |deriv (fun t => g t b) a| ≤ A a b) :
    (1 / 2 : ℝ) * ∑ i, (fderiv ℝ (Φ ∘ finitePairSum g) x (Pi.single i 1)) ^ 2 ≤
      (1 / 2 : ℝ) * (2 * C) ^ 2 *
        ((∑ p : Fin 2 ↪ Fin n, (A (x (p 0)) (x (p 1))) ^ 2) +
          ∑ p : Fin 3 ↪ Fin n, A (x (p 0)) (x (p 1)) * A (x (p 0)) (x (p 2))) := by
  let B (i : Fin n) := ∑ j ∈ univ.erase i, A (x i) (x j)
  have hp (i : Fin n) : |fderiv ℝ (Φ ∘ finitePairSum g) x (Pi.single i 1)| ≤ 2 * C * B i := by
    have hf := (hPhi.hasDerivAt.comp_hasFDerivAt x hfull.hasFDerivAt).fderiv
    rw [hf]
    rw [smul_apply, smul_eq_mul, mul_comm (deriv Φ _),
      fderiv_finitePairSum_single x i hsymm hdiff hfull, abs_mul, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hb : |∑ j ∈ univ.erase i, deriv (fun t => g t (x j)) (x i)| ≤ B i :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => hA (x i) (x j))
    have htwo : (0 : ℝ) ≤ 2 := by norm_num
    have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hb htwo) hPhiBound (abs_nonneg _)
      (mul_nonneg htwo ((abs_nonneg _).trans hb))
    exact hprod.trans_eq (by ring)
  have hsq (i : Fin n) : (fderiv ℝ (Φ ∘ finitePairSum g) x (Pi.single i 1)) ^ 2 ≤
      (2 * C) ^ 2 * (B i) ^ 2 := by
    rw [← mul_pow]
    exact sq_le_sq.mpr ((hp i).trans (le_abs_self _))
  calc
    _ ≤ (1 / 2 : ℝ) * ∑ i, (2 * C) ^ 2 * (B i) ^ 2 := by
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hsq i) (by norm_num)
    _ = _ := by
      rw [← Finset.mul_sum, ← mul_assoc, orderedEnergyExpansion_embeddings (fun i j => A (x i) (x j))]


end

end CollisionNoncollision

end
