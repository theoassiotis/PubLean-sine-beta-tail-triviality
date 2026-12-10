module

public import SineBetaMom.CJVerticalGammaUniform
public import SineBetaMom.CJVerticalPathKappa
import Mathlib.Tactic.Positivity

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace SineBetaMom

/-- The decay rate in the exact Li–Valkó finite vertical envelopes. -/
noncomputable def cjVerticalDriftRate (β δ : ℝ) : ℝ := 2*(2*δ+1)/β

private theorem sum_cjVerticalPrefixIndices_eq_range {n k : ℕ} (hk : k ≤ n) (f : ℕ → ℝ) :
    (∑ j ∈ cjVerticalPrefixIndices n k, f j.val) = ∑ j ∈ Finset.range k, f j := by
  classical
  apply Finset.sum_bij (fun j _ => j.val)
  · intro j hj
    simpa [cjVerticalPrefixIndices] using hj
  · intro j _ i _ h
    exact Fin.ext h
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    refine ⟨⟨j, hj'.trans_le hk⟩, ?_, rfl⟩
    simp [cjVerticalPrefixIndices, hj']
  · simp

/-- Exact normalizing moments of all prefixes admit the stated uniform
power bound in Li–Valkó v1 Proposition 34, including the last disk step. -/
theorem exists_cjVerticalMomentProduct_le {β δ r : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ)
    (hr : |r| < β/2) : ∃ C ≥ 0, ∀ n k : ℕ, k ≤ n →
    cjVerticalMomentProduct (fun j : Fin n => cjVerticalSourceShape β n j)
      (fun j => cjVerticalSourceShape β n j+2*δ+1) r k ≤
      Real.exp C * cjVerticalSourceBase n k^(cjVerticalDriftRate β δ*r-(2/β)*r^2) := by
  let d := 2*δ+1
  obtain ⟨C, hC, hSum⟩ := exists_abs_sum_cjVerticalGammaLog_le hβ d r
  refine ⟨C, hC, fun n k hk => ?_⟩
  let s (j : Fin n) := cjVerticalSourceShape β n j
  let t (j : Fin n) := s j+2*δ+1
  have hs (j : Fin n) : 0 < s j := (by positivity : 0 < β/2).trans_le (cjVerticalSourceShape_ge hβ n j)
  have ht (j : Fin n) : 0 < t j := by have := hs j; dsimp [t,d]; linarith
  have hsr (j : Fin n) : -s j < r := by
    have hj := cjVerticalSourceShape_ge hβ n j
    have := (abs_lt.mp hr).1
    dsimp [s]
    linarith
  have htr (j : Fin n) : r < t j := by
    have hj := cjVerticalSourceShape_ge hβ n j
    have := (abs_lt.mp hr).2
    dsimp [t,s,d]
    linarith
  have hb := cjVerticalSourceBase_pos hk
  have hLog : cjVerticalGammaSum s t r k =
      ∑ j ∈ Finset.range k, cjVerticalGammaLog (β*((n-j:ℕ):ℝ)/2) d r := by
    unfold cjVerticalGammaSum
    rw [← sum_cjVerticalPrefixIndices_eq_range hk]
    apply Finset.sum_congr rfl
    intro j _
    change Real.log (Real.Gamma (s j+r)) + Real.log (Real.Gamma (t j-r)) -
      Real.log (Real.Gamma (s j)) - Real.log (Real.Gamma (t j)) = cjVerticalGammaLog (s j) d r
    rw [show t j = s j+d by dsimp [t,d]; ring]
    unfold cjVerticalGammaLog
    ring
  apply cjVerticalMomentProduct_bound_of_gammaSum hs ht hsr htr k hb
  rw [hLog]
  have hLe := (abs_le.mp (hSum n k hk)).2
  have hcoef : 2*r*(d-r)/β = cjVerticalDriftRate β δ*r-(2/β)*r^2 := by
    unfold cjVerticalDriftRate
    dsimp [d]
    ring
  rw [hcoef] at hLe
  have hBase : cjVerticalSourceBase n k = 1-(k:ℝ)/((n:ℝ)+1) := by
    simp [cjVerticalSourceBase]
  rw [hBase]
  linarith

/-- Finite vertical walk envelope at all `β>0` and `δ≥0`. The tilt is chosen
inside the moment domain of every disk step, uniformly over the rank. -/
theorem exists_cjVerticalPathBound {β δ ε : ℝ} (hβ : 0 < β) (hδ : 0 ≤ δ) (hε : 0 < ε) :
    ∃ lam : ℝ, 0 < lam ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ R : ℝ, 0 < R →
      Measure.pi (fun j : Fin n => cjBetaPrimeLaw (cjVerticalSourceShape β n j)
        (cjVerticalSourceShape β n j+2*δ+1))
      {x | ∃ k ≤ n, R * cjVerticalSourceBase n k^(cjVerticalDriftRate β δ-ε) ≤ cjVerticalY k x ∨
        R * cjVerticalSourceBase n k^(-cjVerticalDriftRate β δ-ε) ≤ (cjVerticalY k x)⁻¹} ≤
      (ENNReal.ofReal (R^lam/Real.exp C))⁻¹+(ENNReal.ofReal (R^lam/Real.exp C))⁻¹ := by
  let lam := min (β/4) (ε*β/4)
  have hlam : 0 < lam := lt_min (by positivity) (by positivity)
  have hsmall : (2/β)*lam ≤ ε := by
    have h : lam ≤ ε*β/4 := min_le_right _ _
    have hm := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2/β)
    have he : (2/β)*(ε*β/4) = ε/2 := by field_simp; ring
    rw [he] at hm
    linarith
  have hlam₂ : lam < β/2 := (min_le_left _ _).trans_lt (by linarith)
  have hL₁ : |lam| < β/2 := by rwa [abs_of_pos hlam]
  have hL₂ : |-lam| < β/2 := by rwa [abs_neg]
  obtain ⟨C₁, hC₁, h₁⟩ := exists_cjVerticalMomentProduct_le hβ hδ hL₁
  obtain ⟨C₂, _, h₂⟩ := exists_cjVerticalMomentProduct_le hβ hδ hL₂
  let C := max C₁ C₂
  refine ⟨lam, hlam, C, hC₁.trans (le_max_left _ _), fun n R hR => ?_⟩
  let s (j : Fin n) := cjVerticalSourceShape β n j
  let t (j : Fin n) := s j+2*δ+1
  have hs₀ (j : Fin n) : β/2 ≤ s j := cjVerticalSourceShape_ge hβ n j
  have hs (j : Fin n) : 0 < s j := (by positivity : 0 < β/2).trans_le (hs₀ j)
  have ht (j : Fin n) : 0 < t j := by have := hs j; dsimp [t]; linarith
  apply cjVertical_envelope_probability hs ht hlam hsmall hR
    (fun j => by have := hs j; linarith) (fun j => by have := hs₀ j; dsimp [t]; linarith)
    (fun j => by have := hs₀ j; linarith) (fun j => by have := ht j; linarith)
    (cjVerticalSourceBase n) (fun _ hk => (cjVerticalSourceBase_pos hk))
    (fun _ hk => (cjVerticalSourceBase_le_one _ _))
  · intro k hk
    exact (h₁ n k hk).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (le_max_left _ _)) (Real.rpow_nonneg (cjVerticalSourceBase_pos hk).le _))
  · intro k hk
    have hP := h₂ n k hk
    rw [show cjVerticalDriftRate β δ * -lam - 2/β*(-lam)^2 =
      -cjVerticalDriftRate β δ * lam - 2/β*lam^2 by ring] at hP
    exact hP.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (le_max_right _ _))
      (Real.rpow_nonneg (cjVerticalSourceBase_pos hk).le _))

end SineBetaMom

end
