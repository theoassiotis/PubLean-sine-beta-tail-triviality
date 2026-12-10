module

public import SineBetaMom.FiniteJacobiDiracZeros
public import SineBetaMom.CJHyperbolicCoefficientFinite
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace SineBetaMom

private theorem ae_jacobiGammaRaw_dirac_regular {β δ : ℝ}
    (hβ : 0 < β) (hδ : 0 ≤ δ) (n : ℕ) :
    ∀ᵐ p ∂jacobiGammaRawSourceLaw β δ n,
      (Function.Injective fun j => unitPoint (p.1 j)) ∧
        (∀ j, unitPoint (p.1 j) ≠ 1) ∧ (∀ j, 0 < p.2 j) := by
  let : IsProbabilityMeasure (jacobiLaw β δ (n+1)) := jacobiLaw_isProbabilityMeasure hβ.le hδ _
  let : IsProbabilityMeasure (spectralGammaRawWeightLaw (β/2) (n+1)) :=
    spectralGammaRawWeightLaw_isProbabilityMeasure (half_pos hβ) _
  have hF := measurePreserving_jacobiGammaRaw_angles (δ := δ) hβ n
  have hS : MeasurePreserving Prod.snd (jacobiGammaRawSourceLaw β δ n)
      (spectralGammaRawWeightLaw (β/2) (n+1)) := measurePreserving_snd
  have hAc := (jacobiLaw_ac β δ (n+1)).ae_le
  have hW : ∀ᵐ w ∂spectralGammaRawWeightLaw (β/2) (n+1), w ∈ spectralGammaPositiveWeightSet (n+1) := by
    rw [spectralGammaRawWeightLaw_eq_withDensity (half_pos hβ), spectralGammaRawWeightVolume_eq_restrict]
    exact (withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem (isOpen_spectralGammaPositiveWeightSet _).measurableSet)
  filter_upwards [hF.quasiMeasurePreserving.ae (hAc (ae_anglesVolume_open_chart (n+1))),
    hF.quasiMeasurePreserving.ae (hAc (ae_anglesVolume_distinct (n+1))),
    hF.quasiMeasurePreserving.ae (hAc (characteristic_one_ne_zero_ae (n+1))),
    hS.quasiMeasurePreserving.ae hW] with p hp hInj hChar hw
  have hθ (j : Fin (n+1)) : p.1 j ∈ angleInterval := ⟨(hp j).1.le, (hp j).2⟩
  have hInj' : Function.Injective (fun j => unitPoint (p.1 j)) :=
    fun i j h => hInj (unitPoint_injOn (hθ i) (hθ j) h)
  have hAtOne (j : Fin (n+1)) : unitPoint (p.1 j) ≠ 1 := by
    intro h
    apply hChar
    unfold characteristic
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [unitPoint_neg, h]
  exact ⟨hInj', hAtOne, fun j => hw j (mem_univ j)⟩

/-- The coefficient chart and the Jacobi angles on the same finite
probability space have identical secular evaluations at every complex
spectral parameter. -/
theorem ae_jacobiGammaRaw_finiteJacobiSecular_eq_centredQ {β δ : ℝ}
    (hβ : 0 < β) (hδ : 0 ≤ δ) (n : ℕ) :
    ∀ᵐ p ∂jacobiGammaRawSourceLaw β δ n, ∀ z : ℂ,
      finiteJacobiSecular (spectralRawModifiedVerblunsky p) (n+1) z = centredQ p.1 z := by
  filter_upwards [ae_jacobiGammaRaw_dirac_regular hβ hδ n] with p hp z
  exact finiteJacobiSecular_eq_centredQ (Nat.succ_pos _) p.1 hp.1 hp.2.1 p.2 hp.2.2 z

/-- The affine walk read directly from the independent chart coordinates
`(u,t) = (1+w,v/(2+w))`. It needs the row only through the current step. -/
noncomputable def finiteJacobiCoordinateWalk (ρ : ℕ → ℝ × ℝ) : ℕ → ℝ × ℝ
  | 0 => (0,1)
  | k+1 =>
    let p := finiteJacobiCoordinateWalk ρ k
    let r := ρ k
    (p.1 + ((1+r.1)*r.2)*p.2, r.1*p.2)

noncomputable def extendFiniteJacobiCoordinates {N : ℕ} (ρ : Fin N → ℝ × ℝ) (k : ℕ) : ℝ × ℝ :=
  if h : k < N then ρ ⟨k,h⟩ else (0,0)

theorem finiteJacobiWalk_eq_coordinates (γ : ℕ → ℂ) {n : ℕ}
    (hNonzero : ∀ k < n, 2 + finiteJacobiW (γ k) ≠ 0)
    (ρ : ℕ → ℝ × ℝ) (hRow : ∀ k < n, ρ k = cjHyperbolicCoordinates (γ k)) :
    finiteJacobiWalk γ n = finiteJacobiCoordinateWalk ρ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have h := hNonzero n n.lt_succ_self
      have hV : (1+(cjHyperbolicCoordinates (γ n)).1)*(cjHyperbolicCoordinates (γ n)).2 =
          finiteJacobiV (γ n) := by
        change (1+(1+finiteJacobiW (γ n))) *
            (finiteJacobiV (γ n)/(2+finiteJacobiW (γ n))) = _
        rw [show 1+(1+finiteJacobiW (γ n)) = 2+finiteJacobiW (γ n) by ring]
        rw [← mul_div_assoc]
        exact mul_div_cancel_left₀ _ h
      rw [finiteJacobiWalk, finiteJacobiCoordinateWalk,
        ih (fun k hk => hNonzero k (Nat.lt_succ_of_lt hk))
          (fun k hk => hRow k (Nat.lt_succ_of_lt hk)), hRow n n.lt_succ_self, hV]
      rfl

private theorem finiteJacobiWalk_regular_nonzero {n : ℕ} {p : SpectralGammaSource n}
    (hInj : Function.Injective (fun j => unitPoint (p.1 j))) (hAtOne : ∀ j, unitPoint (p.1 j) ≠ 1)
    (hw : ∀ j, 0 < p.2 j) {k : ℕ} (hk : k < n+1) :
    2 + finiteJacobiW (spectralRawModifiedVerblunsky p k) ≠ 0 := by
  let α := spectralRawVerblunsky p
  let γ := spectralRawModifiedVerblunsky p
  have hUnit (i : Fin (n+1)) : ‖unitPoint (p.1 i)‖ = 1 := norm_unitPoint _
  have hPhi : szegoPhi α (n+1) 1 ≠ 0 := by
    rw [show szegoPhi α (n+1) 1 =
      (finiteOPUCPolynomial (fun i => unitPoint (p.1 i)) p.2 (n+1)).eval 1 from
      (finiteOPUCPolynomial_eval _ _ _ _).symm,
      finiteOPUCPolynomial_terminal (Nat.succ_pos _) hUnit hInj hw]
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (hAtOne j).symm
  have hNorm : ‖γ k‖ ≤ 1 := by
    rw [show ‖γ k‖ = ‖α k‖ from norm_modifiedVerblunsky α k]
    by_cases hInterior : k+1 < n+1
    · exact (norm_finiteVerblunsky_lt_one hUnit hInj hw hInterior).le
    · have hEnd : k = n := by omega
      rw [hEnd]
      have h := norm_finiteVerblunsky_terminal (Nat.succ_pos _) hUnit hInj hw
      change ‖α (n+1-1)‖ = 1 at h
      rw [show n+1-1 = n by omega] at h
      exact h.le
  have hγ : γ k ≠ 1 := by
    intro h
    by_cases hInterior : k+1 < n+1
    · have hDisk := norm_finiteVerblunsky_lt_one hUnit hInj hw hInterior
      change ‖α k‖ < 1 at hDisk
      have he : ‖γ k‖ = ‖α k‖ := norm_modifiedVerblunsky α k
      rw [h, norm_one] at he
      rw [← he] at hDisk
      exact lt_irrefl _ hDisk
    · have hEnd : k+1 = n+1 := by omega
      have he := szegoPhi_succ_one_factor α k
      rw [hEnd, show modifiedVerblunsky α k = 1 from h, sub_self, mul_zero] at he
      exact hPhi he
  have hNonneg : 0 ≤ 1 + finiteJacobiW (γ k) := by
    rw [one_add_finiteJacobiW_eq _ hγ]
    exact div_nonneg (by nlinarith [norm_nonneg (γ k)]) (sq_nonneg _)
  exact (show 0 < 2 + finiteJacobiW (γ k) by linarith).ne'

/-- The finite Jacobi spectral row, its secular polynomial, and the walk
built from the independent beta-prime/Pearson chart use the same realization. -/
theorem ae_jacobiGammaRaw_walk_eq_coordinateWalk {β δ : ℝ}
    (hβ : 0 < β) (hδ : 0 ≤ δ) (n : ℕ) :
    ∀ᵐ p ∂jacobiGammaRawSourceLaw β δ n, ∀ k ≤ n+1,
      finiteJacobiWalk (spectralRawModifiedVerblunsky p) k =
        finiteJacobiCoordinateWalk
          (extendFiniteJacobiCoordinates (fun j : Fin (n+1) =>
            cjHyperbolicCoordinates (spectralRawModifiedVerblunsky p j.val))) k := by
  filter_upwards [ae_jacobiGammaRaw_dirac_regular hβ hδ n] with p hp k hk
  refine finiteJacobiWalk_eq_coordinates _ (fun j hj =>
    finiteJacobiWalk_regular_nonzero hp.1 hp.2.1 hp.2.2 (hj.trans_le hk)) _ ?_
  intro j hj
  exact dite_eq_left (hj.trans_le hk)

end SineBetaMom

end
