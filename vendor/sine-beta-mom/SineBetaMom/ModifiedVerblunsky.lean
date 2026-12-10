module

public import SineBetaMom.KillipNenciuTransport

@[expose] public section

open MeasureTheory Finset
open scoped BigOperators ComplexConjugate

namespace SineBetaMom

/-- Past coordinates of a finite row, extended by zero beyond the row. -/
def extendSzegoCoefficients {N : ℕ} (α : Fin N → ℂ) (k : ℕ) : ℂ :=
  if h : k < N then α ⟨k, h⟩ else 0

theorem measurable_extendSzegoCoefficients (N : ℕ) :
    Measurable (@extendSzegoCoefficients N) := by
  apply Measurable.of_eval
  intro j
  unfold extendSzegoCoefficients
  split
  · exact measurable_pi_apply _
  · exact measurable_const

private theorem szegoRev_one_eq_star (α : ℕ → ℂ) (j : ℕ) :
    szegoRev α j 1 = star (szegoPhi α j 1) := by
  rw [szegoPhi_eq_reversal_on_circle α (norm_one (α := ℂ)), one_pow, one_mul, star_star]

/-- Unit rotation for the deformed coefficient at a given prefix. The branch
at a vanishing value makes a total, always unit-modulus function. -/
noncomputable def modificationRotation (α : ℕ → ℂ) (j : ℕ) : ℂ :=
  if szegoPhi α j 1 = 0 then 1 else szegoRev α j 1 / szegoPhi α j 1

theorem norm_modificationRotation (α : ℕ → ℂ) (j : ℕ) :
    ‖modificationRotation α j‖ = 1 := by
  unfold modificationRotation
  split
  · exact norm_one
  · rw [norm_div, ← norm_szegoPhi_eq_rev_on_circle α (norm_one (α := ℂ)), div_self]
    exact norm_ne_zero_iff.mpr (by assumption)

theorem measurable_modificationRotation (j : ℕ) :
    Measurable (fun α : ℕ → ℂ => modificationRotation α j) := by
  have h := (measurable_szegoPair_past j 1).mono (verblunskyPast_le j) le_rfl
  exact Measurable.ite (measurableSet_eq_fun h.fst measurable_const) measurable_const (h.snd.div h.fst)

/-- Li–Valkó's deformed Verblunsky coefficient, equation (20). -/
noncomputable def modifiedVerblunsky (α : ℕ → ℂ) (j : ℕ) : ℂ :=
  star (α j) * modificationRotation α j

theorem norm_modifiedVerblunsky (α : ℕ → ℂ) (j : ℕ) :
    ‖modifiedVerblunsky α j‖ = ‖α j‖ := by
  rw [modifiedVerblunsky, norm_mul, norm_modificationRotation, mul_one, norm_star]

theorem measurable_modifiedVerblunsky (j : ℕ) :
    Measurable (fun α => modifiedVerblunsky α j) :=
  (continuous_star.measurable.comp (measurable_pi_apply j : Measurable (fun α : ℕ → ℂ => α j))).mul
    (measurable_modificationRotation j)

theorem szegoPhi_succ_one_factor (α : ℕ → ℂ) (j : ℕ) :
    szegoPhi α (j + 1) 1 = szegoPhi α j 1 * (1 - modifiedVerblunsky α j) := by
  rw [szegoPhi_succ, one_mul, modifiedVerblunsky, modificationRotation]
  split
  · rename_i h
    simp [h, szegoRev_one_eq_star]
  · rename_i h
    field_simp

theorem szegoPhi_one_eq_prod (α : ℕ → ℂ) (N : ℕ) :
    szegoPhi α N 1 = ∏ j ∈ range N, (1 - modifiedVerblunsky α j) := by
  induction N with
  | zero => simp
  | succ N h => rw [szegoPhi_succ_one_factor, h, Finset.prod_range_succ]

theorem modifiedVerblunsky_eq_recursive (α : ℕ → ℂ) (j : ℕ)
    (h : szegoPhi α j 1 ≠ 0) :
    modifiedVerblunsky α j = star (α j) *
      ∏ k ∈ range j, (1 - star (modifiedVerblunsky α k)) / (1 - modifiedVerblunsky α k) := by
  rw [modifiedVerblunsky, modificationRotation, ite_eq_right h, szegoRev_one_eq_star,
    szegoPhi_one_eq_prod, star_prod, ← Finset.prod_div_distrib]
  simp only [star_sub, star_one]

/-- The normalized two-polynomial recursion of Li–Valkó before its transfer
to real affine coordinates. -/
noncomputable def modifiedSzegoPair (γ : ℕ → ℂ) (z : ℂ) : ℕ → ℂ × ℂ
  | 0 => (1, 1)
  | n + 1 =>
    let (p, q) := modifiedSzegoPair γ z n
    ((z * p - γ n * q) / (1 - γ n),
      (q - z * star (γ n) * p) / (1 - star (γ n)))

theorem modifiedSzegoPair_eq_normalized (α : ℕ → ℂ) (z : ℂ) {n : ℕ}
    (h : ∀ j ≤ n, szegoPhi α j 1 ≠ 0) :
    modifiedSzegoPair (modifiedVerblunsky α) z n =
      (szegoPhi α n z / szegoPhi α n 1, szegoRev α n z / szegoRev α n 1) := by
  induction n with
  | zero => simp [modifiedSzegoPair]
  | succ n ih =>
      have hPrev : szegoPhi α n 1 ≠ 0 := h n (Nat.le_succ _)
      have hPrev' : szegoRev α n 1 ≠ 0 := by
        rw [szegoRev_one_eq_star]
        exact star_ne_zero.mpr hPrev
      have hNext := h (n+1) le_rfl
      have hSub : 1 - modifiedVerblunsky α n ≠ 0 := by
        rw [szegoPhi_succ_one_factor] at hNext
        exact (mul_ne_zero_iff.mp hNext).2
      have hSub' : 1 - star (modifiedVerblunsky α n) ≠ 0 := by
        rw [← star_one, ← star_sub]
        exact star_ne_zero.mpr hSub
      have hGamma : modifiedVerblunsky α n = star (α n) *
          (szegoRev α n 1 / szegoPhi α n 1) := by
        simp [modifiedVerblunsky, modificationRotation, hPrev]
      have hGamma' : star (modifiedVerblunsky α n) = α n *
          (szegoPhi α n 1 / szegoRev α n 1) := by
        rw [hGamma, star_mul, star_star, star_div₀, szegoRev_one_eq_star, star_star, mul_comm]
      have hRevNext : szegoRev α (n+1) 1 = szegoRev α n 1 *
          (1 - star (modifiedVerblunsky α n)) := by
        rw [szegoRev_one_eq_star, szegoPhi_succ_one_factor, star_mul, star_sub, star_one,
          szegoRev_one_eq_star, mul_comm]
      rw [modifiedSzegoPair, ih (fun j hj => h j (Nat.le_succ_of_le hj))]
      apply Prod.ext
      · simp only [szegoPhi_succ α n z, szegoPhi_succ_one_factor, hGamma]
        have hDen : 1 - star (α n) * (szegoRev α n 1 / szegoPhi α n 1) ≠ 0 := hGamma ▸ hSub
        field_simp
      · simp only [szegoRev_succ α n z, hRevNext, hGamma']
        have hDen : 1 - α n * (szegoPhi α n 1 / szegoRev α n 1) ≠ 0 := hGamma' ▸ hSub'
        field_simp

end SineBetaMom

end
